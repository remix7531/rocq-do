(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

From Do.Semantics Require Import BranchSelection.
From Do.Syntax Require Import StatementOperands Blocks ActionStatements.
From Ltac2 Require Import Ltac2.
From Stdlib.Bool Require Bool.

Declare Custom Entry do_else.

Declare Custom Entry do_condition.

Declare Custom Entry do_branch_tail.

Declare Custom Entry do_cases.

Notation "" := (ltac2:(Blocks.elaborate_fallthrough ())) (in custom do_else at level 0, only parsing).

Notation "'else' '{' body '}'" := body
  (in custom do_else at level 0, body custom do_statements at level 200, only parsing).

Notation "'else' 'if' branch" := branch
  (in custom do_else at level 1, branch custom do_condition at level 200, only parsing).

(* At the end of a function every selected branch must supply its result.
   A branch with a following statement can instead fall through to it. *)
Notation "" := wholeBranch (in custom do_branch_tail at level 0, only parsing).

Notation "rest" := (BlockExecution.followBranch rest)
  (in custom do_branch_tail at level 0, rest custom do_statement at level 200, only parsing).

Notation "e 'then' '{' yes '}' no" :=
  (withOperand e (fun flag : bool => if flag then yes else no))
  (in custom do_condition at level 200, e constr at level 99,
   yes custom do_statements at level 200, no custom do_else at level 1, only parsing).

Local Ltac2 elaborate_named_condition operand :=
  NestedActions.elaborate_operand_plan (fun flags expected =>
    Control.plus (fun () =>
      let flag := Constr.Pretype.pretype flags
        (Constr.Pretype.expected_oftype constr:(bool)) operand in
      constr:($flag = true))
    (fun _ => Constr.Pretype.pretype flags expected operand)).

Notation "h : e 'then' '{' yes '}' no" :=
  (namedConditionWithOperand (ltac2:(elaborate_named_condition e))
    ltac2:(intros; first [ apply Bool.bool_dec | apply propositionDecision; typeclasses_eauto ])
    (fun _ _ h => yes) (fun _ _ h => no))
  (in custom do_condition at level 200, h constr at level 99 as name, e constr at level 200,
   yes custom do_statements at level 200, no custom do_else at level 1, only parsing).

(* The true discriminant leaves a fallback even when p is irrefutable. *)
Notation "'let' p := e 'then' '{' yes '}' no" :=
  (withOperand e
    (fun value => match true, value with true, p => yes | _, _ => no end))
  (in custom do_condition at level 200, p pattern at level 200, e constr at level 200,
   yes custom do_statements at level 200, no custom do_else at level 1, only parsing).

Notation "'let' p <- action 'then' '{' yes '}' no" :=
  (BlockExecution.bindBlock action
    (fun value => match true, value with true, p => yes | _, _ => no end))
  (in custom do_condition at level 200, p pattern at level 200,
   action custom do_action_operand at level 0, yes custom do_statements at level 200,
   no custom do_else at level 1, only parsing).

Notation "'if' branch ; next" := (next branch)
  (in custom do_statement at level 200, branch custom do_condition at level 200,
   next custom do_branch_tail at level 0, only parsing).

Notation "'unless' e body ; next" :=
  (next (withOperand e (fun flag : bool => if flag then ltac2:(Blocks.elaborate_fallthrough ()) else body)))
  (in custom do_statement at level 200, e constr at level 0, body custom do_body at level 0,
   next custom do_branch_tail at level 0, only parsing).

(* Checking every remaining constructor excludes a match without a result. *)
Local Ltac cover_cases :=
  cbv beta iota zeta delta [MatchCases.present MatchCases.firstMatch MatchCases.matched];
  first [exact I |
    match goal with
    | |- context[match ?v with _ => _ end] => is_var v; destruct v; cover_cases
    end].

Notation "'exhaustive' cases" :=
  (MatchCases.choose cases ltac2:(ltac1:(intro; cover_cases)))
  (at level 1, cases at level 0, only parsing).

Notation "" := (fun _ => None) (in custom do_cases at level 0, only parsing).

Notation "'|' p => '{' arm '}' more" :=
  (MatchCases.firstMatch
    (fun value => match true, value with true, p => MatchCases.matched arm | _, _ => None end) more)
  (in custom do_cases at level 1, p pattern at level 200, arm custom do_statements at level 200,
   more custom do_cases at level 1, only parsing).

Notation "'match' e 'with' cases ; next" :=
  (next (withOperand e (exhaustive cases)))
  (in custom do_statement at level 200, e constr at level 200, cases custom do_cases at level 1,
   next custom do_branch_tail at level 0, only parsing).

Notation "'|' p , q => '{' arm '}' more" :=
  (MatchCases.firstMatch
    (fun value => match true, value with true, (p, q) => MatchCases.matched arm | _, _ => None end) more)
  (in custom do_cases at level 1, p pattern at level 200, q pattern at level 200,
   arm custom do_statements at level 200, more custom do_cases at level 1, only parsing).

Notation "'match' e , f 'with' cases ; next" :=
  (next (withOperand (e, f) (exhaustive cases)))
  (in custom do_statement at level 200, e constr at level 200, f constr at level 200,
   cases custom do_cases at level 1, next custom do_branch_tail at level 0, only parsing).

Notation "'match' ( 'dependent' := 'true' ) e 'with' | p => '{' a '}' | q => '{' b '}' ; next" :=
  (next (match e with p => a | q => b end))
  (in custom do_statement at level 200, e constr at level 200, p pattern at level 200,
   q pattern at level 200, a custom do_statements at level 200, b custom do_statements at level 200,
   next custom do_branch_tail at level 0, only parsing).
