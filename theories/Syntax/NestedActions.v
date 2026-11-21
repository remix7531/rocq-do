(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

From ExtLib.Structures Require Import Monad.
From Ltac2 Require Import Ltac2.
From Do.Semantics Require ActionSequencing.
From Do.Syntax Require StatementOperands.

(* An action in a pure expression has no value before bind runs. The empty
   argument keeps the open term from typechecking until bind supplies a value. *)
Definition pending {M : Type -> Type} {A} (_ : M A) (hole : Empty_set) : A :=
  match hole with end.

Record OperandScope (M : Type -> Type) (occurrences : nat) := { actionHole : nat -> Empty_set }.
Arguments actionHole {M occurrences} _ _.

(* Each written operand claims one successor in the open count. Inferred
   arguments may copy its marker after that claim. *)
Local Ltac2 rec next_occurrence count index :=
  if Constr.is_evar count then (
    let successor := open_constr:(S _) in
    Std.unify count successor;
    index)
  else lazy_match! count with
  | S ?rest => next_occurrence rest constr:(S $index)
  end.

Local Ltac2 rec close_count count :=
  let count := Std.eval_hnf count in
  if Constr.is_evar count then Std.unify count constr:(O)
  else lazy_match! count with O => () | S ?rest => close_count rest end.

Local Ltac2 rec active_operand hypotheses :=
  match hypotheses with
  | [] => Control.zero Match_failure
  | (name, definition, ty) :: earlier =>
      match StatementOperands.block_mode definition with
      | Some true => Control.zero Match_failure
      | Some false => Control.zero (Invalid_argument (Some (Message.of_string
          "A nested action needs a monadic do block. Id.run do has a pure result.")))
      | None => lazy_match! ty with
      | OperandScope ?monad ?count => (monad, Control.hyp name, count)
      | _ => active_operand earlier
      end
      end
  end.

Local Ltac2 action_hole hypotheses :=
  let (_, scope, count) := active_operand hypotheses in
  let index := next_occurrence count constr:(O) in
  open_constr:(actionHole $scope $index).

Ltac2 result_application ty :=
  let decompose ty := lazy_match! ty with ?monad ?value => (monad, value) end in
  Control.plus (fun () => decompose ty) (fun _ => decompose (Std.eval_hnf ty)).

Declare Custom Entry do_nested_operand.

Notation "action" :=
  (pending (M := ltac2:(let (monad, _, _) := active_operand (List.rev (Control.hyps ())) in exact $monad))
    action ltac2:(let hole := action_hole (List.rev (Control.hyps ())) in exact $hole))
  (in custom do_nested_operand at level 0, action constr at level 200, only parsing).

Notation "( <- action )" := action
  (at level 0, action custom do_nested_operand at level 0, only parsing).

(* A nested block owns its action markers. Supply their holes locally during
   pretyping and require that lowering removes every reference to the scope. *)
Local Ltac2 with_action_scope monad lower :=
  let name := Fresh.in_goal @operandScope in
  let count := open_constr:(_ : nat) in
  let body := Constr.in_context name open_constr:(OperandScope $monad $count)
    (fun () =>
      let ready := lower (fun () => close_count count; Std.eval_hnf count) in
      if Constr.has_evar ready then (
        (* A user hole inherits the temporary scope in its context. Clearing
           that scope restricts the hole before it leaves the operand. *)
        let saved := Fresh.in_goal @lowered in
        Std.pose (Some saved) ready;
        Std.clear [name];
        let result := Control.hyp saved in exact $result)
      else exact $ready) in
  lazy_match! body with (fun _ : OperandScope _ _ => ?ready) => exact $ready end.

Local Ltac2 rec check_eager term :=
  lazy_match! term with
  | @pending => ()
  | @pending _ _ ?action _ => check_eager action
  | context [@pending] =>
      match Constr.Unsafe.kind term with
      | Constr.Unsafe.App fn args => check_eager fn; Array.iter check_eager args
      | Constr.Unsafe.Case _ (motive, _) invert_indices subject arms =>
          let pure_part part := lazy_match! part with
            | context [@pending] => Control.throw_invalid_argument
                "Nested actions require an eager application. Use an explicit let bind in the selected branch."
            | _ => ()
            end in
          pure_part motive;
          match invert_indices with
          | Constr.Unsafe.NoInvert => ()
          | Constr.Unsafe.CaseInvert indices => Array.iter pure_part indices
          end;
          Array.iter pure_part arms;
          check_eager subject
      | Constr.Unsafe.Cast value _ ty =>
          lazy_match! ty with
          | context [@pending] => Control.throw (Invalid_argument (Some
              (Message.of_string "A type cannot contain a nested action.")))
          | _ => check_eager value
          end
      | _ => Control.throw (Invalid_argument (Some
          (Message.of_string "Nested actions require an eager application. Use an explicit let bind in the selected branch.")))
      end
  | _ => ()
  end.

(* Gallina flattens a call on the value of a function-valued action. The
   first four arguments belong to the marker, followed by the call arguments. *)
Local Ltac2 marker_arguments term :=
  match Constr.Unsafe.kind term with
  | Constr.Unsafe.App fn args =>
      lazy_match! fn with
      | @pending => if Int.ge (Array.length args) 4 then Some args else None
      | _ => None
      end
  | _ => None
  end.

Local Ltac2 rec replace_occurrence hole value term :=
  lazy_match! term with
  | context [@pending] =>
    let recurse := replace_occurrence hole value in
    match marker_arguments term with
    | Some args =>
      if Constr.equal (Array.get args 3) hole then
        let extra := Int.sub (Array.length args) 4 in
        if Int.equal extra 0 then value
        else Constr.Unsafe.make (Constr.Unsafe.App value (Array.map recurse (Array.sub args 4 extra)))
      else Constr.Unsafe.map recurse term
    | None => Constr.Unsafe.map recurse term
    end
  | _ => term
  end.

(* The saved indices distinguish source calls even when inference copies
   one into an earlier implicit argument. *)
Local Ltac2 rec lift_actions lift term index count finish :=
  lazy_match! count with
  | O => finish term
  | S ?later =>
      let (ty, action, hole) := match! term with
      | context [?candidate] =>
          match marker_arguments candidate with
          | Some args =>
            let hole := Array.get args 3 in
            lazy_match! hole with
            | @actionHole _ _ _ ?occurrence =>
                if Constr.equal occurrence index then (Array.get args 1, Array.get args 2, hole)
                else Control.zero Match_failure
            end
          | None => Control.zero Match_failure
          end
      end in
      let name := Fresh.in_goal @result in
      let continuation := Constr.in_context name ty (fun () =>
        let remaining := replace_occurrence hole (Control.hyp name) term in
        let result := lift_actions lift remaining constr:(S $index) later finish in
        exact $result) in
      lift ty action continuation
  end.

Local Ltac2 bind_action monad action next := constr:(@bind $monad _ _ _ $action $next).

(* A proof indexed by an action result must be valid in the continuation,
   where the result is a variable. Keep the same proof hole for copied uses. *)
Local Ltac2 rec generalize_indexed_holes term :=
  match Constr.Unsafe.kind term with
  | Constr.Unsafe.Evar _ _ =>
    if Constr.Unsafe.is_closed term then
      let ty := Std.eval_hnf (Constr.type term) in
      lazy_match! ty with
      | context [@pending ?monad ?a ?action ?hole] =>
        let marker := constr:(@pending $monad $a $action $hole) in
        let abstracted := eval pattern $marker in $ty in
        lazy_match! abstracted with ?family _ =>
          let witness := open_constr:(_ : forall value : $a, $family value) in
          Std.unify term constr:($witness $marker);
          generalize_indexed_holes witness
        end
      | _ => ()
      end
    else ()
  | _ => Constr.Unsafe.iter generalize_indexed_holes term
  end.

Ltac2 elaborate_nested operand action := StatementOperands.with_frame (fun () =>
  let (monad, result) := result_application (Control.goal ()) in
  let expected := if action then Control.goal () else result in
  with_action_scope monad (fun close =>
    let term := Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
      (Constr.Pretype.expected_oftype expected) operand in
    let count := close () in
    lazy_match! term with
    | context [@pending] =>
        StatementOperands.require_monadic ();
        check_eager term;
        if Constr.has_evar term then generalize_indexed_holes term else ();
        let bind _ action next := bind_action monad action next in
        lift_actions bind term constr:(O) count (fun value =>
          if action then value else constr:(@ret $monad _ _ $value))
    end)).

Ltac2 elaborate_operand operand := elaborate_nested operand false.

Inductive ControlOperandScope (place : BlockExecution.Place) (State Result : Type) := controlScope.
Definition controlFrame {place State Result} (_ : ControlOperandScope place State Result) (cells : State) := cells.
Local Definition capturedExpression {A} (value : A) := value.

Local Ltac2 rec control_context hypotheses :=
  match hypotheses with
  | [] => Control.zero Match_failure
  | (name, definition, ty) :: earlier =>
      match StatementOperands.block_mode definition with
      | Some _ => Control.zero Match_failure
      | None => lazy_match! ty with
        | ControlOperandScope ?place ?state ?result => (Control.hyp name, place, state, result)
        | OperandScope _ _ => Control.zero Match_failure
        | _ => control_context earlier
        end
      end
  end.

Local Ltac2 restore_address scope hypothesis :=
  let (name, definition, _) := hypothesis in
  match definition with
  | Some value => lazy_match! value with
    | @LocalState.snapshotAt _ _ _ ?address (@controlFrame _ _ _ ?source _) _ =>
        if Constr.equal source scope then
          match Constr.Unsafe.kind address with
          | Constr.Unsafe.Var location =>
              let saved := Fresh.in_goal @snapshot in
              Std.rename [(name, saved)]; Std.rename [(location, name)]
          | _ => ()
          end
        else ()
    | _ => ()
    end
  | None => ()
  end.

Ltac2 capture_control operand :=
  let hyps := List.rev (Control.hyps ()) in
  let (scope, place, state, result) := control_context hyps in
  let value := Control.goal () in
  let action_type := constr:(fun A => BlockExecution.Command
    (BlockExecution.Binding (BlockExecution.jumpType $place) A) $state $result) in
  List.iter (restore_address scope) hyps;
  let expected := Std.eval_hnf open_constr:($action_type $value) in
  let body := Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
    (Constr.Pretype.expected_oftype expected) operand in
  let hole := action_hole hyps in
  exact (@pending $action_type $value $body $hole).

Notation "'capturedControl' body" := (ltac2:(capture_control body))
  (at level 1, body at level 0, only parsing).

(* Open the local reads introduced around the source. User lets and matches
   remain inside capturedExpression until eagerness has been checked. *)
Local Ltac2 rec open_snapshot term :=
  match Constr.Unsafe.kind term with
  | Constr.Unsafe.LetIn _ value body => open_snapshot (Constr.Unsafe.substnl [value] 0 body)
  | _ => lazy_match! term with @capturedExpression _ ?value => value end
  end.

Local Ltac2 abstract_frame name state term :=
  Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.make (Some name) state)
    (Constr.Unsafe.closenl [name] 1 term)).

(* Each action and the final expression get their own state parameter.
   An earlier control operand may have assigned to an enclosing local. *)
Local Ltac2 compile_initializer place state result source count :=
  let frame := Fresh.in_goal @cells in
  let compiled := Constr.in_context frame state (fun () =>
    let cells := Control.hyp frame in
    let expression := match Constr.Unsafe.kind source with
    | Constr.Unsafe.Lambda _ body => open_snapshot (Constr.Unsafe.substnl [cells] 0 body)
    | _ => Control.zero Match_failure
    end in
    check_eager expression;
    let abstract term := abstract_frame frame state term in
    let lift ty action next :=
      let body := lazy_match! (Constr.type action) with
      | BlockExecution.Command _ _ _ => abstract action
      | _ =>
          let read := abstract action in
          constr:(fun _ : $state => (ActionSequencing.terminal $read :
            BlockExecution.Command (BlockExecution.Binding (BlockExecution.jumpType $place) $ty) $state $result))
      end in
      constr:(@ActionSequencing.bindBlockInitializer $place $state $result _ _ $body $next) in
    let finish term :=
      let read := abstract term in
      constr:(@ActionSequencing.pureInitializer $place $state $result _ $read) in
    let plan := lift_actions lift expression constr:(O) count finish in
    let ready := eval cbv beta delta [controlFrame] in $plan in exact $ready) in
  lazy_match! compiled with (fun _ => ?ready) => exact $ready end.

Ltac2 elaborate_initializer_in_frame elaborate :=
  StatementOperands.require_monadic ();
  lazy_match! goal with
  | [ |- ActionSequencing.Initializer ?place ?state ?result ?value ] =>
    let (monad, _) := result_application result in
    with_action_scope monad (fun close =>
      let scope_name := Fresh.in_goal @controlScope in
      let scoped := Constr.in_context scope_name constr:(ControlOperandScope $place $state $result) (fun () =>
        let scope := Control.hyp scope_name in
        let frame := Fresh.in_goal @cells in
        let source := Constr.in_context frame state (fun () =>
          let cells := Control.hyp frame in
          StatementOperands.read_cells constr:(controlFrame $scope $cells);
          let expression := elaborate scope cells close Constr.Pretype.Flags.open_constr_flags_with_tc
            (Constr.Pretype.expected_oftype value) in
          let _ := close () in exact (capturedExpression $expression)) in
        compile_initializer place state result source (close ())) in
      lazy_match! scoped with (fun _ => ?ready) => ready end)
  end.

Ltac2 elaborate_control_initializer elaborate :=
  elaborate_initializer_in_frame (fun _ _ _ flags expected => elaborate flags expected).

Ltac2 restore_control_addresses () :=
  let hypotheses := List.rev (Control.hyps ()) in
  let (scope, _, _, _) := control_context hypotheses in
  List.iter (restore_address scope) hypotheses.

Ltac2 elaborate_initializer operand := elaborate_control_initializer (fun flags expected =>
  Constr.Pretype.pretype flags expected operand).

Ltac2 elaborate_proof_initializer elaborate :=
  StatementOperands.with_operand_error
    (fun () => apply ActionSequencing.pureInitializer; StatementOperands.with_frame (fun () =>
      let value := elaborate Constr.Pretype.Flags.constr_flags
        (Constr.Pretype.expected_oftype (Control.goal ())) in exact $value))
    (fun () => elaborate_control_initializer elaborate).

Ltac2 elaborate_action operand :=
  first [ StatementOperands.elaborate_operand operand | elaborate_nested operand true ].
