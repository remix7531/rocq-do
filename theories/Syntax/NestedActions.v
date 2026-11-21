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

Record OperandScope (occurrences : nat) := { actionHole : nat -> Empty_set }.
Arguments actionHole {occurrences} _ _.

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
  else lazy_match! count with S ?rest => close_count rest end.

Local Ltac2 rec action_hole hypotheses :=
  match hypotheses with
  | [] => Control.zero Match_failure
  | (name, definition, ty) :: earlier =>
      match StatementOperands.block_mode definition with
      | Some _ => Control.zero Match_failure
      | None => lazy_match! ty with
      | OperandScope ?count =>
          let scope := Control.hyp name in
          let index := next_occurrence count constr:(O) in
          open_constr:(actionHole $scope $index)
      | _ => action_hole earlier
      end
      end
  end.

Declare Custom Entry do_nested_operand.

Notation "action" :=
  (pending action ltac2:(let hole := action_hole (List.rev (Control.hyps ())) in exact $hole))
  (in custom do_nested_operand at level 0, action constr at level 200, only parsing).

Notation "( <- action )" := action
  (at level 0, action custom do_nested_operand at level 0, only parsing).

(* A nested block owns its action markers. Supply their holes locally during
   pretyping and require that lowering removes every reference to the scope. *)
Local Ltac2 with_action_scope lower :=
  let name := Fresh.in_goal @operandScope in
  let count := open_constr:(_ : nat) in
  let body := Constr.in_context name open_constr:(OperandScope $count)
    (fun () => lower (fun () => close_count count; Std.eval_hnf count)) in
  lazy_match! body with (fun _ : OperandScope _ => ?ready) => exact $ready end.

Local Ltac2 rec check_eager term :=
  lazy_match! term with
  | @pending _ _ ?action _ => check_eager action
  | context [@pending _ _ _ _] =>
      match Constr.Unsafe.kind term with
      | Constr.Unsafe.App fn args => check_eager fn; Array.iter check_eager args
      | Constr.Unsafe.Cast value _ ty =>
          lazy_match! ty with
          | context [@pending _ _ _ _] => Control.throw (Invalid_argument (Some
              (Message.of_string "A type cannot contain a nested action.")))
          | _ => check_eager value
          end
      | _ => Control.throw (Invalid_argument (Some
          (Message.of_string "Nested actions require an eager application.")))
      end
  | _ => ()
  end.

Local Ltac2 rec replace_occurrence hole value term :=
  lazy_match! term with
  | @pending _ _ _ ?occurrence =>
      if Constr.equal occurrence hole then value
      else Constr.Unsafe.map (replace_occurrence hole value) term
  | context [@pending _ _ _ _] => Constr.Unsafe.map (replace_occurrence hole value) term
  | _ => term
  end.

(* The saved indices distinguish source calls even when inference copies
   one into an earlier implicit argument. *)
Local Ltac2 rec lift_actions lift term index count finish :=
  lazy_match! count with
  | O => finish term
  | S ?later =>
      let (ty, action, hole) := match! term with
      | context [@pending _ ?ty ?action (@actionHole ?count ?scope ?occurrence)] =>
          if Constr.equal occurrence index
          then (ty, action, constr:(@actionHole $count $scope $occurrence))
          else Control.zero Match_failure
      end in
      let name := Fresh.in_goal @result in
      let continuation := Constr.in_context name ty (fun () =>
        let remaining := replace_occurrence hole (Control.hyp name) term in
        let result := lift_actions lift remaining constr:(S $index) later finish in
        exact $result) in
      lift action continuation
  end.

Local Ltac2 bind_action monad action next := constr:(@bind $monad _ _ _ $action $next).

Ltac2 elaborate_nested operand action := StatementOperands.with_frame (fun () =>
  lazy_match! goal with
  | [ |- ?monad ?result ] =>
      let expected := if action then Control.goal () else result in
      with_action_scope (fun close =>
        let term := Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
          (Constr.Pretype.expected_oftype expected) operand in
        let count := close () in
        lazy_match! term with
        | context [@pending _ _ _ _] =>
            StatementOperands.require_monadic ();
            check_eager term;
            let bind := bind_action monad in
            let ready := lift_actions bind term constr:(O) count (fun value =>
              if action then value else constr:(@ret $monad _ _ $value)) in
            exact $ready
        end)
  end).

Ltac2 elaborate_operand operand := elaborate_nested operand false.

Ltac2 elaborate_action operand :=
  first [ StatementOperands.elaborate_operand operand | elaborate_nested operand true ].

Ltac2 elaborate_operand_plan elaborate := StatementOperands.with_frame (fun () =>
  lazy_match! goal with
  | [ |- ActionSequencing.OperandPlan ?result ?value ] =>
      with_action_scope (fun close =>
        let operand := elaborate Constr.Pretype.Flags.open_constr_flags_with_tc
          (Constr.Pretype.expected_oftype value) in
        let count := close () in
        let pure value := constr:(@ActionSequencing.pureOperand $result _ $value) in
        let lowered := lazy_match! operand with
        | context [@pending _ _ _ _] =>
            StatementOperands.require_monadic ();
            check_eager operand;
            lazy_match! result with
            | ?monad ?result_value =>
                lift_actions (fun action next =>
                  constr:(@ActionSequencing.bindOperand $monad _ $result_value _ _ $action $next))
                  operand constr:(O) count pure
            end
        | _ => pure operand
        end in
        exact $lowered)
  end).
