(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

From Do.Semantics Require Import ActionSequencing.
From Do.Syntax Require Import Blocks StatementOperands ForwardedActions NestedActions.
From Ltac2 Require Import Ltac2.

Declare Custom Entry do_action_tail.

Declare Custom Entry do_action_operand.

Local Set Warnings "-level-0-notation-not-closed".

Notation "e" := (ltac2:(StatementOperands.require_monadic (); first
  [ apply ActionSequencing.terminal; NestedActions.elaborate_action e
  | apply ActionSequencing.initializedTerminal; NestedActions.elaborate_initializer e ]))
  (in custom do_action_operand at level 0, e constr at level 200, only parsing).

Notation "'return' e" := (ltac2:(Blocks.elaborate_return_operand e))
  (in custom do_action_operand at level 0, e constr at level 200, only parsing).

Notation "'do' '{' body '}'" := body
  (in custom do_action_operand at level 0, body custom do_statements at level 200, only parsing).

Notation "'if' c 'then' yes 'else' no" :=
  (withOperand c (fun flag : bool => if flag then yes else no))
  (in custom do_action_operand at level 0, c constr at level 200,
   yes custom do_action_operand at level 0, no custom do_action_operand at level 0, only parsing).

Notation "'return' e" := (capturedControl (ltac2:(Blocks.elaborate_return_operand e)))
  (in custom do_nested_operand at level 0, e constr at level 200, only parsing).

Notation "'do' '{' body '}'" := (capturedControl body)
  (in custom do_nested_operand at level 0, body custom do_statements at level 200, only parsing).

Notation "'if' c 'then' yes 'else' no" :=
  (capturedControl (withOperand c (fun flag : bool => if flag then yes else no)))
  (in custom do_nested_operand at level 0, c constr at level 200,
   yes custom do_action_operand at level 0, no custom do_action_operand at level 0, only parsing).

Notation "'let' x <- e ; rest" :=
  (BlockExecution.bindBlock e (fun x => rest))
  (in custom do_statement at level 200, x constr at level 0 as name, e custom do_action_operand at level 0,
   rest custom do_statements at level 200, only parsing).

Notation "'let' 'mut' x <- e ; rest" :=
  (BlockExecution.bindBlock e (fun value => BlockExecution.allocate (fun _ => value) (ownedMutable x in rest)))
  (in custom do_statement at level 200, x ident, e custom do_action_operand at level 0,
   rest custom do_statements at level 200, only parsing).

Notation "x <- e ; rest" :=
  (BlockExecution.bindBlock e (fun value => BlockExecution.assign (localAddress x) (fun _ => value) rest))
  (in custom do_statement at level 200, x constr at level 200, e custom do_action_operand at level 0,
   rest custom do_statements at level 200, only parsing).

Notation "" := ActionSequencing.actionWhole (in custom do_action_tail at level 0, only parsing).

Notation "rest" := (ActionSequencing.actionThen rest)
  (in custom do_action_tail at level 0, rest custom do_statement at level 200, only parsing).

Notation "e ; after" := (after (ltac2:(StatementOperands.require_monadic ();
  first [ apply ActionSequencing.ordinary; NestedActions.elaborate_action e
        | apply ActionSequencing.forwarded; apply BlockExecution.forwardApplication; ForwardedActions.elaborate_wrapper e
        | apply ActionSequencing.forwarded; apply ActionSequencing.initializedTerminal;
          NestedActions.elaborate_initializer e ])))
  (in custom do_statement at level 200, e constr at level 200,
   after custom do_action_tail at level 0, only parsing).
