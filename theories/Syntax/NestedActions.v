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

Record OperandScope := { actionHole : Empty_set }.

Local Ltac2 rec action_hole hypotheses :=
  match hypotheses with
  | [] => Control.zero Match_failure
  | (name, _, ty) :: earlier =>
      lazy_match! ty with
      | OperandScope => let scope := Control.hyp name in constr:(actionHole $scope)
      | BlockExecution.BlockStart => Control.zero Match_failure
      | BlockExecution.MonadicStart => Control.zero Match_failure
      | _ => action_hole earlier
      end
  end.

Notation "( <- action )" :=
  (pending action ltac2:(let hole := action_hole (List.rev (Control.hyps ())) in exact $hole))
  (at level 0, only parsing).

(* A nested block owns its action markers. Supply their holes locally during
   pretyping and require that lowering removes every reference to the scope. *)
Local Ltac2 with_action_scope lower :=
  let name := Fresh.in_goal @operandScope in
  let body := Constr.in_context name constr:(OperandScope) lower in
  lazy_match! body with (fun _ : OperandScope => ?ready) => exact $ready end.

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

(* Subterm search visits application arguments in order. Elaborate an action's
   own arguments before binding its result and resuming the enclosing call. *)
Local Ltac2 rec lift_actions bind_action lift term finish :=
  lazy_match! term with
  | context surrounding [@pending _ ?ty ?action _] =>
      lift_actions bind_action bind_action action (fun ready =>
        let name := Fresh.in_goal @result in
        let continuation := Constr.in_context name ty (fun () =>
          let remaining := Pattern.instantiate surrounding (Control.hyp name) in
          let result := lift_actions bind_action lift remaining finish in exact $result) in
        lift ready continuation)
  | _ => finish term
  end.

Local Ltac2 bind_action monad action next := constr:(@bind $monad _ _ _ $action $next).

Ltac2 elaborate_nested operand action := StatementOperands.with_frame (fun () =>
  lazy_match! goal with
  | [ |- ?monad ?result ] =>
      let expected := if action then Control.goal () else result in
      with_action_scope (fun () =>
        let term := Constr.Pretype.pretype Constr.Pretype.Flags.constr_flags
          (Constr.Pretype.expected_oftype expected) operand in
        lazy_match! term with
        | context [@pending _ _ _ _] =>
            StatementOperands.require_monadic ();
            check_eager term;
            let bind := bind_action monad in
            let ready := lift_actions bind bind term (fun value =>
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
      with_action_scope (fun () =>
        let operand := elaborate Constr.Pretype.Flags.constr_flags
          (Constr.Pretype.expected_oftype value) in
        let pure value := constr:(@ActionSequencing.pureOperand $result _ $value) in
        let lowered := lazy_match! operand with
        | context [@pending _ _ _ _] =>
            StatementOperands.require_monadic ();
            check_eager operand;
            lazy_match! result with
            | ?monad ?result_value =>
                lift_actions (bind_action monad) (fun action next =>
                  constr:(@ActionSequencing.bindOperand $monad _ $result_value _ _ $action $next))
                  operand pure
            end
        | _ => pure operand
        end in
        exact $lowered)
  end).
