(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

From Do.Semantics Require Import ActionSequencing.
From Do.Syntax Require Import Blocks StatementOperands ForwardedActions.
From Ltac2 Require Import Ltac2.

Declare Custom Entry do_action_tail.

Declare Custom Entry do_action_operand.

Notation "e" :=
  (ltac2:(StatementOperands.require_monadic (); NestedActions.elaborate_action e))
  (in custom do_action_operand at level 0, e constr at level 200, only parsing).

(* Lean forwards an unparenthesized nested action's return to the caller. *)
Notation "'do' '{' start body '}'" :=
  (ltac2:(Control.throw (Invalid_argument (Some (Message.of_string
    "Forwarding a bare do block after <- is unsupported. Parenthesize an independent action.")))))
  (in custom do_action_operand at level 0, start custom do_start at level 0,
   body custom do_statements at level 200, only parsing).

Notation "'let' x <- e ; rest" :=
  (ActionSequencing.bindLocal e (fun x => rest))
  (in custom do_statement at level 200, x constr at level 0 as name, e custom do_action_operand at level 0,
   rest custom do_statements at level 200, only parsing).

Notation "'let' 'mut' x <- e ; rest" :=
  (ActionSequencing.bindMutable e (fun x _ => rest))
  (in custom do_statement at level 200, x ident, e custom do_action_operand at level 0,
   rest custom do_statements at level 200, only parsing).

Notation "x <- e ; rest" := (ActionSequencing.bindAssign (localAddress x) e rest)
  (in custom do_statement at level 200, x constr at level 200, e custom do_action_operand at level 0,
   rest custom do_statements at level 200, only parsing).

Notation "" := ActionSequencing.actionWhole (in custom do_action_tail at level 0, only parsing).

Notation "rest" := (ActionSequencing.actionThen rest)
  (in custom do_action_tail at level 0, rest custom do_statement at level 200, only parsing).

Notation "e ; after" := (after (ltac2:(StatementOperands.require_monadic ();
  Control.plus
    (fun () => apply ActionSequencing.ordinary; NestedActions.elaborate_action e)
    (fun _ => apply ActionSequencing.forwarded; apply BlockExecution.forwardApplication; ForwardedActions.elaborate_wrapper e))))
  (in custom do_statement at level 200, e constr at level 200,
   after custom do_action_tail at level 0, only parsing).
