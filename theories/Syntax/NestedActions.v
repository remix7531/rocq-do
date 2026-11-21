(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

From ExtLib.Structures Require Import Monad.
From Ltac2 Require Import Ltac2.
From Do.Syntax Require StatementOperands.

(* An action in a pure expression has no value before bind runs. The empty
   argument keeps the open term from typechecking until bind supplies a value. *)
Definition pending {M : Type -> Type} {A} (_ : M A) (hole : Empty_set) : A :=
  match hole with end.

Notation "( <- action )" := (pending action _) (at level 0, only parsing).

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
Local Ltac2 rec bind_actions monad term finish :=
  lazy_match! term with
  | context surrounding [@pending _ ?ty ?action _] =>
      bind_actions monad action (fun ready =>
        let name := Fresh.in_goal @result in
        let continuation := Constr.in_context name ty (fun () =>
          let remaining := Pattern.instantiate surrounding (Control.hyp name) in
          let result := bind_actions monad remaining finish in exact $result) in
        constr:(@bind $monad _ _ _ $ready $continuation))
  | _ => finish term
  end.

Ltac2 elaborate_nested operand action := StatementOperands.with_frame (fun () =>
  lazy_match! goal with
  | [ |- ?monad ?result ] =>
      let flags := Constr.Pretype.Flags.set_allow_evars true Constr.Pretype.Flags.constr_flags in
      let expected := if action then Control.goal () else result in
      let term := Constr.Pretype.pretype flags (Constr.Pretype.expected_oftype expected) operand in
      lazy_match! term with
      | context [@pending _ _ _ _] =>
          check_eager term;
          let ready := bind_actions monad term (fun value =>
            if action then value else constr:(@ret $monad _ _ $value)) in
          exact $ready
      end
  end).

Ltac2 elaborate_operand operand := elaborate_nested operand false.

Ltac2 elaborate_action operand :=
  first [ StatementOperands.elaborate_operand operand | elaborate_nested operand true ].
