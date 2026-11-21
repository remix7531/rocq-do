(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

From Do.Semantics Require Import BranchSelection.
From Do.Syntax Require Import StatementOperands Blocks BranchStatements.
From Do.Semantics Require Export (hints) ExceptionHandling.
From Ltac2 Require Import Ltac2.

Declare Custom Entry do_try_clauses.

Declare Custom Entry do_later_clauses.

Declare Custom Entry do_try_tail.

Notation "" := ExceptionHandling.done
  (in custom do_later_clauses at level 0, only parsing).

Notation "clauses" := clauses
  (in custom do_later_clauses at level 0, clauses custom do_try_clauses at level 1, only parsing).

Notation "'catch' x => '{' handler '}' later" :=
  (ExceptionHandling.handleDefault (fun x => freshLocal (fun x : unit => tt) in handler) later)
  (in custom do_try_clauses at level 1, x name, handler custom do_statements at level 200,
   later custom do_later_clauses at level 0, only parsing).

Notation "'catch' x : T => '{' handler '}' later" :=
  (ExceptionHandling.handleAtEntry (readOperand T) (fun _ => _)
    (fun _ x => freshLocal (fun x : unit => tt) in handler) later)
  (in custom do_try_clauses at level 1, x name, T constr at level 200,
   handler custom do_statements at level 200, later custom do_later_clauses at level 0, only parsing).

Notation "'catch' '|' p => '{' handler '}' more later" :=
  (ExceptionHandling.handleDefault (exhaustive (MatchCases.firstMatch
    (fun error => patternScope match true, error with
     | true, p => patternBody (MatchCases.matched handler) | _, _ => None end) more)) later)
  (in custom do_try_clauses at level 1, p pattern at level 200, handler custom do_statements at level 200,
   more custom do_cases at level 1, later custom do_later_clauses at level 0, only parsing).

Notation "'finally' '{' body '}'" :=
  (ExceptionHandling.cleanupValue (let cleanupScope := ExceptionHandling.cleaned in body))
  (in custom do_try_clauses at level 0, body custom do_statements at level 200, only parsing).

Notation "" := ExceptionHandling.tryWhole (in custom do_try_tail at level 0, only parsing).

Notation "rest" := (ExceptionHandling.tryThen rest)
  (in custom do_try_tail at level 0, rest custom do_statement at level 200, only parsing).

Notation "'try' '{' body '}' clauses ; tail" :=
  (tail ltac2:(StatementOperands.require_monadic (); exact $preterm:body) clauses)
  (in custom do_statement at level 200, body custom do_statements at level 200,
   clauses custom do_try_clauses at level 1, tail custom do_try_tail at level 0, only parsing).
