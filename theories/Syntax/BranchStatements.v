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
  (withOperand (conditionValue e) (fun flag : bool => if flag then yes else no))
  (in custom do_condition at level 200, e constr at level 99,
   yes custom do_statements at level 200, no custom do_else at level 1, only parsing).

Local Ltac2 elaborate_named_condition operand :=
  NestedActions.elaborate_proof_initializer (fun flags expected =>
    Control.plus (fun () =>
      let flag := Constr.Pretype.pretype flags
        (Constr.Pretype.expected_oftype constr:(bool)) operand in
      constr:($flag = true))
    (fun _ => Constr.Pretype.pretype flags expected operand)).

Notation "h : e 'then' '{' yes '}' no" :=
  (namedConditionWithInitializer (ltac2:(elaborate_named_condition e))
    ltac2:(intros; first [ apply Bool.bool_dec | apply propositionDecision; typeclasses_eauto ])
    (fun _ h => yes) (fun _ h => no))
  (in custom do_condition at level 200, h constr at level 99 as name, e constr at level 200,
   yes custom do_statements at level 200, no custom do_else at level 1, only parsing).

Notation "'let' p := e 'then' '{' yes '}' no" :=
  (withOperand e
    (fun value => patternScope match value with p => patternBody yes | _ => no end))
  (in custom do_condition at level 200, p pattern at level 200, e constr at level 200,
   yes custom do_statements at level 200, no custom do_else at level 1, only parsing).

Notation "'let' p <- action 'then' '{' yes '}' no" :=
  (BlockExecution.bindBlock action
    (fun value => patternScope match value with p => patternBody yes | _ => no end))
  (in custom do_condition at level 200, p pattern at level 200,
   action custom do_action_operand at level 0, yes custom do_statements at level 200,
   no custom do_else at level 1, only parsing).

Notation "'if' branch ; next" := (next branch)
  (in custom do_statement at level 200, branch custom do_condition at level 200,
   next custom do_branch_tail at level 0, only parsing).

Declare Custom Entry do_unless.

Declare Custom Entry do_unless_arguments.

Polymorphic Inductive TestValue {A : Type} (value : A) := knownTest.
Local Polymorphic Definition testValue {A} {value : A} (_ : TestValue value) := value.
Local Polymorphic Definition applyTest {Test place State Result}
    (test : Test) (resume : TestValue test -> BlockExecution.Command place State Result) := resume (knownTest test).
Arguments applyTest {Test place State Result} & test resume.

Notation "'do' '{' body '}'" :=
  (fun predicate => if conditionValue (testValue predicate) then ltac2:(Blocks.elaborate_fallthrough ()) else body)
  (in custom do_unless_arguments at level 0, body custom do_statements at level 200, only parsing).

Local Set Warnings "-level-0-notation-not-closed".
Notation "x tail" := (fun f => declareLocal arg := x in applyTest (testValue f arg) tail)
  (in custom do_unless_arguments at level 0, x constr at level 0, tail custom do_unless_arguments at level 0, only parsing).

Notation "test tail" := (declareLocal f := test in applyTest f tail)
  (in custom do_unless at level 1, test constr at level 0, tail custom do_unless_arguments at level 0, only parsing).

Notation "'unless' branch ; next" := (next branch)
  (in custom do_statement at level 200, branch custom do_unless at level 1,
   next custom do_branch_tail at level 0, only parsing).

Local Ltac mark_cases arms index :=
  lazymatch arms with
  | @MatchCases.firstMatch ?A ?B ?arm ?later =>
    let rest := mark_cases later (S index) in
    constr:(@MatchCases.firstMatch A B
      (fun x => match arm x with
                | Some v => Some (MatchCases.marked index v)
                | None => None end) rest)
  | _ => constr:(arms)
  end.

Local Ltac compile_cases choices :=
  let rec select choice :=
    let reduced := eval cbv beta iota zeta delta [MatchCases.firstMatch MatchCases.matched] in choice in
    lazymatch reduced with
    | Some ?result => exact result
    | None => fail "Nonexhaustive do match."
    | _ =>
      match reduced with
      | context[match ?value with _ => _ end] =>
        is_var value;
        let abstraction := eval pattern value in reduced in
        lazymatch abstraction with ?next _ =>
          let rec fields :=
            let field := fresh in intro field;
            lazymatch type of field with
            | value = ?constructor => select constr:(next constructor)
            | _ => fields
            end in
          case_eq value; fields
        end
      end
    end in
  let value := fresh "value" in intro value; select constr:(choices value).

Local Ltac validate_cases arms index result :=
  lazymatch arms with
  | @MatchCases.firstMatch _ _ _ ?later =>
    lazymatch result with
    | context[MatchCases.marked index _] => validate_cases later (S index) result
    | _ => let arm := constr:(S index) in fail "Redundant do match alternative" arm
    end
  | _ => idtac
  end.

Local Ltac elaborate_cases :=
  let arms := fresh "arms" in intro arms;
  let choices := eval unfold arms in arms in
  let numbered := mark_cases choices O in
  let goal := match goal with |- ?goal => goal end in
  let tree := constr:(ltac:(compile_cases numbered) : goal) in
  validate_cases choices O tree;
  let result := eval cbv beta iota zeta delta [MatchCases.marked] in tree in
  exact result.

Notation "'exhaustive' cases" := (MatchCases.compile cases ltac2:(ltac1:(elaborate_cases)))
  (at level 1, cases at level 0, only parsing).

Notation "" := (fun _ => None) (in custom do_cases at level 0, only parsing).

Notation "'|' p => '{' arm '}' more" :=
  (MatchCases.firstMatch
    (fun value => match true, value with true, p => MatchCases.matched arm | _, _ => None end) more)
  (in custom do_cases at level 1, p pattern at level 200, arm custom do_statements at level 200,
   more custom do_cases at level 1, only parsing).

Notation "'match' e 'with' | p => '{' arm '}' ; next" :=
  (next (withOperand e (fun value => match value with p => arm end)))
  (in custom do_statement at level 200, e constr at level 200, p pattern at level 200,
   arm custom do_statements at level 200, next custom do_branch_tail at level 0, only parsing).

Notation "'match' e 'with' | p => '{' first '}' | q => '{' second '}' more ; next" :=
  (next (withOperand e (exhaustive (MatchCases.firstMatch
    (fun value => match true, value with true, p => MatchCases.matched first | _, _ => None end)
    (MatchCases.firstMatch
      (fun value => match true, value with true, q => MatchCases.matched second | _, _ => None end) more)))))
  (in custom do_statement at level 200, e constr at level 200, p pattern at level 200,
   q pattern at level 200, first custom do_statements at level 200,
   second custom do_statements at level 200, more custom do_cases at level 1,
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
