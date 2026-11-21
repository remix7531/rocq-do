(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

From Ltac2 Require Import Ltac2.
From Do.Semantics Require Import ActionSequencing.
From Do.Syntax Require Import Blocks ActionStatements LoopStatements BranchStatements ExceptionStatements NestedActions.

Declare Custom Entry do_implicit_return.

Local Notation "'implicitBody' body" :=
  (ltac2:(lazy_match! goal with
    | [ |- BlockExecution.Command _ _ ?result ] =>
      exact (let boundary := BlockExecution.monadicBoundary $result in $preterm:body)
    end))
  (at level 1, body at level 0, only parsing).

Notation "" := (ltac2:(Blocks.elaborate_empty_return ()))
  (in custom do_implicit_return at level 0, only parsing).

Notation "e" := (ltac2:(Blocks.elaborate_return_operand e))
  (in custom do_implicit_return at level 0, e constr at level 200, only parsing).

Notation "'return' body" := (ltac2:(Blocks.elaborate_block preterm:(BlockExecution.run) body))
  (at level 200, body custom do_implicit_return at level 0, only parsing).

Notation "'unless' e body" :=
  (BlockExecution.runMonadic BlockExecution.run (fun _ : BlockExecution.MonadicStart =>
    implicitBody (BlockExecution.followBranch (ActionSequencing.monadicGive (fun _ => tt))
      (withOperand e (fun flag : bool => if flag then BlockExecution.finish else body)))))
  (at level 200, e constr at level 0, body custom do_body at level 0, only parsing).

Notation "'for' loop" :=
  (BlockExecution.runMonadic BlockExecution.run (fun _ : BlockExecution.MonadicStart =>
    implicitBody (FiniteIteration.loopThen loop (ActionSequencing.monadicGive (fun _ => tt)))))
  (at level 200, loop custom do_loop at level 0, only parsing).

Notation "'try' '{' start body '}' clauses" :=
  (BlockExecution.runMonadic start (fun _ : BlockExecution.MonadicStart =>
    implicitBody (ExceptionHandling.tryWhole body clauses)))
  (at level 200, start custom do_start at level 0, body custom do_statements at level 200,
   clauses custom do_try_clauses at level 1, only parsing).

Local Set Warnings "-level-0-notation-not-closed".

Notation "'for' loop" := (FiniteIteration.loopThen loop (BlockExecution.yieldValue tt))
  (in custom do_action_operand at level 0, loop custom do_loop at level 0, only parsing).

Notation "'unless' e body" :=
  (BlockExecution.followBranch (BlockExecution.yieldValue tt)
    (withOperand e (fun flag : bool => if flag then BlockExecution.finish else body)))
  (in custom do_action_operand at level 0, e constr at level 0, body custom do_body at level 0, only parsing).

Notation "'try' '{' body '}' clauses" := (ExceptionHandling.tryWhole body clauses)
  (in custom do_action_operand at level 0, body custom do_statements at level 200,
   clauses custom do_try_clauses at level 1, only parsing).

Notation "'for' loop" := (capturedControl (FiniteIteration.loopThen loop (BlockExecution.yieldValue tt)))
  (in custom do_nested_operand at level 0, loop custom do_loop at level 0, only parsing).

Notation "'unless' e body" :=
  (capturedControl (BlockExecution.followBranch (BlockExecution.yieldValue tt)
    (withOperand e (fun flag : bool => if flag then BlockExecution.finish else body))))
  (in custom do_nested_operand at level 0, e constr at level 0, body custom do_body at level 0, only parsing).

Notation "'try' '{' body '}' clauses" := (capturedControl (ExceptionHandling.tryWhole body clauses))
  (in custom do_nested_operand at level 0, body custom do_statements at level 200,
   clauses custom do_try_clauses at level 1, only parsing).
