(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

From Ltac2 Require Import Ltac2.
From Do.Semantics Require Import ActionSequencing.
From Do.Syntax Require Import Blocks LoopStatements BranchStatements ExceptionStatements StatementOperands.

Declare Custom Entry do_implicit_return.

Notation "" := (ltac2:(Blocks.elaborate_return (fun () => exact (fun _ => tt))))
  (in custom do_implicit_return at level 0, only parsing).

Notation "e" := (ltac2:(Blocks.elaborate_return (fun () =>
  first [ StatementOperands.elaborate_operand e | NestedActions.elaborate_operand e ])))
  (in custom do_implicit_return at level 0, e constr at level 200, only parsing).

Notation "'return' body" := (BlockExecution.run (fun _ : BlockExecution.BlockStart => body))
  (at level 200, body custom do_implicit_return at level 0, only parsing).

Notation "'unless' e body" :=
  (BlockExecution.run (fun _ : BlockExecution.BlockStart =>
    BlockExecution.followBranch (ActionSequencing.monadicGive (fun _ => tt))
      (withOperand e (fun flag : bool => if flag then BlockExecution.finish else body))))
  (at level 200, e constr at level 0, body custom do_body at level 0, only parsing).

Notation "'for' loop" :=
  (BlockExecution.run (fun _ : BlockExecution.BlockStart =>
    FiniteIteration.loopThen loop (ActionSequencing.monadicGive (fun _ => tt))))
  (at level 200, loop custom do_loop at level 0, only parsing).

Notation "'try' '{' start body '}' clauses" :=
  (start (fun _ : BlockExecution.BlockStart => ExceptionHandling.tryWhole body clauses))
  (at level 200, start custom do_start at level 0, body custom do_statements at level 200,
   clauses custom do_try_clauses at level 1, only parsing).
