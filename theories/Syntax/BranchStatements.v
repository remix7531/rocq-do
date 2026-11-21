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

Declare Custom Entry do_case_columns.

Declare Custom Entry do_scrutinees.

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
    Control.plus (fun () => Constr.Pretype.pretype flags expected operand) (fun _ =>
      let flag := Constr.Pretype.pretype flags
        (Constr.Pretype.expected_oftype constr:(bool)) operand in
      constr:($flag = true))).

Notation "h : e 'then' '{' yes '}' no" :=
  (namedConditionWithInitializer (ltac2:(elaborate_named_condition e))
    ltac2:(intros; first [ apply Bool.bool_dec | apply propositionDecision; typeclasses_eauto ])
    (fun _ h => yes) (fun _ h => no))
  (in custom do_condition at level 200, h constr at level 99 as name, e constr at level 200,
   yes custom do_statements at level 200, no custom do_else at level 1, only parsing).

Notation "'let' p := e 'then' '{' yes '}' no" :=
  (withOperand e
    (fun value => withFallback value (fun _ => no) (fun candidate fallback =>
      patternScope match candidate with p => patternBody yes | _ => fallback tt end)))
  (in custom do_condition at level 200, p pattern at level 200, e constr at level 200,
   yes custom do_statements at level 200, no custom do_else at level 1, only parsing).

Notation "'let' p <- action 'then' '{' yes '}' no" :=
  (BlockExecution.bindBlock action
    (fun value => withFallback value (fun _ => no) (fun candidate fallback =>
      patternScope match candidate with p => patternBody yes | _ => fallback tt end)))
  (in custom do_condition at level 200, p pattern at level 200,
   action custom do_action_operand at level 0, yes custom do_statements at level 200,
   no custom do_else at level 1, only parsing).

Notation "'if' branch ; next" := (next branch)
  (in custom do_statement at level 200, branch custom do_condition at level 200,
   next custom do_branch_tail at level 0, only parsing).

Inductive BranchEffects := alternatives (yes no : Blocks.StraightLine).
Inductive BranchTail := terminalBranch | continuedBranch.
Declare Scope native_branch_scope.
Delimit Scope native_branch_scope with native_branch.

Local Ltac2 inspect source expected :=
  constr:(let _ := Blocks.inspectStatements in ($preterm:source : $expected)).

Local Ltac2 rec returns flow :=
  lazy_match! (Std.eval_hnf flow) with
  | Blocks.straightLine => true
  | Blocks.writesLocal _ ?rest => returns rest
  | _ => false
  end.

Local Ltac2 scoped_condition operand yes no :=
  match Blocks.phase () with
  | Some true => exact (alternatives $preterm:yes $preterm:no)
  | Some false => eexact (if conditionValue $preterm:operand then $preterm:yes else $preterm:no)
  | None =>
    refine '(withOperand (conditionValue $preterm:operand) _);
    let name := Fresh.in_goal @flag in
    Std.intro (Some name) None;
    let flag := Control.hyp name in
    exact (if $flag then $preterm:yes else $preterm:no)
  end.
Local Notation "'scopedCondition' e yes no" := (ltac2:(scoped_condition e yes no))
  (at level 1, e at level 0, yes at level 0, no at level 0, only parsing).
Notation "e 'then' '{' yes '}' no" := (scopedCondition e (yes%native_statement) (no%native_statement))
  (in custom do_condition at level 200, e constr at level 99, yes custom do_statements at level 200,
   no custom do_else at level 1, only parsing) : native_branch_scope.
Notation "" := (ltac2:(Blocks.scoped_fallthrough ()))
  (in custom do_else at level 0, only parsing) : native_statement_scope.
Notation "'else' '{' body '}'" := body%native_statement
  (in custom do_else at level 0, body custom do_statements at level 200, only parsing) : native_statement_scope.

Local Ltac2 tail_value next :=
  lazy_match! goal with
  | [ |- BranchTail ] => exact continuedBranch
  | [ |- _ ] => Control.refine (fun () => Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
      (Constr.Pretype.expected_oftype (Control.goal ())) next)
  end.
Local Notation "'nativeTail' rest" := (ltac2:(tail_value rest))
  (at level 1, rest at level 0, only parsing).
Notation "rest" := (nativeTail rest%native_statement)
  (in custom do_branch_tail at level 0, rest custom do_statement at level 200, only parsing) : native_branch_scope.
Local Ltac2 tail_end () :=
  lazy_match! goal with
  | [ |- BranchTail ] => exact terminalBranch
  | [ |- _ ] => match Blocks.phase () with
    | Some true => exact Blocks.noContinuation
    | Some false => Blocks.end_of_branch ()
    | None => Control.throw Assertion_failure
    end
  end.
Notation "" := (ltac2:(tail_end ())) (in custom do_branch_tail at level 0, only parsing) : native_branch_scope.

Notation "" := wholeBranch
  (in custom do_branch_tail at level 0, only parsing) : native_statement_scope.
Notation "rest" := (BlockExecution.followBranch rest%native_statement)
  (in custom do_branch_tail at level 0, rest custom do_statement at level 200, only parsing) : native_statement_scope.

Local Ltac2 scoped_if branch next :=
  match Blocks.phase () with
  | None =>
    lazy_match! (Std.eval_hnf (Control.goal ())) with
    | BlockExecution.Command ?place ?state ?result =>
      lazy_match! constr:(($preterm:next : BranchTail)) with
      | terminalBranch => eexact (@wholeBranch $place $state $result $preterm:branch)
      | continuedBranch => eexact (@BlockExecution.followBranch $place $state $result $preterm:next $preterm:branch)
      end
    end
  | Some checking =>
    let shape := inspect branch constr:(BranchEffects) in
    lazy_match! (Std.eval_hnf shape) with
    | alternatives ?yes ?no =>
      if Bool.equal (returns yes) (returns no) then () else Control.zero Match_failure;
      if checking then (
        let tail := inspect next constr:(Blocks.StraightLine) in
        let result := if returns yes then constr:(Blocks.straightLine) else
          lazy_match! (Std.eval_hnf tail) with
          | Blocks.noContinuation => constr:(Blocks.fallsThrough) | _ => tail end in
        let names := List.rev (Blocks.written_locals no (Blocks.written_locals yes [])) in
        let flow := Blocks.write_summary names result in exact $flow)
      else if returns yes then eexact $preterm:branch
      else Blocks.join_values (Blocks.live_writes yes no) branch next
    end
  end.
Local Notation "'scopedIf' branch next" := (ltac2:(scoped_if branch next))
  (at level 1, branch at level 0, next at level 0, only parsing).
Notation "'if' branch ; next" := (scopedIf (branch%native_branch) (next%native_branch))
  (in custom do_statement at level 200, branch custom do_condition at level 200,
   next custom do_branch_tail at level 0, only parsing) : native_statement_scope.

Declare Custom Entry do_unless.

Declare Custom Entry do_unless_arguments.

Polymorphic Inductive TestValue {A : Type} (value : A) := knownTest.
Local Polymorphic Definition testValue {A} {value : A} (_ : TestValue value) := value.
Local Polymorphic Definition applyTest {Test place State Result}
    (test : Test) (resume : TestValue test -> BlockExecution.Command place State Result) := resume (knownTest test).
Arguments applyTest {Test place State Result} & test resume.

Local Ltac2 unless_condition () :=
  let predicate := StatementOperands.notation_binder 0 in
  with_operand_error (fun () => eexact (testValue $predicate : bool))
    (fun () => eexact (if propositionDecision (testValue $predicate) then true else false)).

Notation "'do' '{' body '}'" :=
  (fun _ => if ltac2:(unless_condition ()) then ltac2:(Blocks.elaborate_fallthrough ()) else body)
  (in custom do_unless_arguments at level 0, body custom do_statements at level 200, only parsing).

Local Set Warnings "-level-0-notation-not-closed".
Notation "x tail" := (fun f => declareLocal arg := x in applyTest (testValue f arg) tail)
  (in custom do_unless_arguments at level 0, x constr at level 0, tail custom do_unless_arguments at level 0, only parsing).

Notation "test tail" := (declareLocal f := test in applyTest f tail)
  (in custom do_unless at level 1, test constr at level 0, tail custom do_unless_arguments at level 0, only parsing).

Notation "'unless' branch ; next" := (next branch)
  (in custom do_statement at level 200, branch custom do_unless at level 1,
   next custom do_branch_tail at level 0, only parsing).

Local Definition remainingColumns {Fields Result} (fields : Fields) (check : Fields -> option Result) :=
  check fields.
Arguments remainingColumns {Fields Result} & fields check.

Local Ltac2 rec mark_cases arms index :=
  lazy_match! arms with
  | @MatchCases.firstMatch ?a ?b ?arm ?later =>
    let rest := mark_cases later constr:(S $index) in
    constr:(@MatchCases.firstMatch $a $b
      (fun x => match $arm x with
                | Some v => Some (MatchCases.marked $index v)
                | None => None end) $rest)
  | _ => arms
  end.

Local Ltac2 rec select_case choice :=
  let reduced := eval cbv beta iota zeta delta
    [MatchCases.firstMatch MatchCases.matched MatchCases.constructorCase remainingColumns] in $choice in
  lazy_match! reduced with
  | Some ?result => exact $result
  | None => Control.throw_invalid_argument "Nonexhaustive do match."
  | _ => match! reduced with
    | context [match ?value with _ => _ end] =>
      if Constr.is_var value then () else Control.zero Match_failure;
      let abstraction := Std.eval_pattern [(value, Std.AllOccurrences)] reduced in
      lazy_match! abstraction with
      | ?next _ =>
        let rec fields () :=
          let field := Fresh.in_goal @field in
          Std.intro (Some field) None;
          lazy_match! Constr.type (Control.hyp field) with
          | ?lhs = ?rhs =>
            if Constr.equal lhs value then select_case constr:($next $rhs) else fields ()
          | _ => fields ()
          end in
        Std.generalize [(constr:(eq_refl $value), Std.AllOccurrences, None)];
        Std.pattern [(value, Std.AllOccurrencesBut [1])] { Std.on_hyps := Some []; Std.on_concl := Std.AllOccurrences };
        Std.case false (value, Std.NoBindings);
        Control.enter fields
      end
    end
  end.

Local Ltac2 rec validate_cases arms index tree :=
  lazy_match! arms with
  | @MatchCases.firstMatch _ _ _ ?later =>
    Control.once_plus (fun () =>
      match! tree with
      | context [MatchCases.marked ?found _] =>
        if Constr.equal found index then () else Control.zero Match_failure
      end) (fun _ => Control.throw (Invalid_argument (Some (Message.concat
        (Message.of_string "Redundant do match alternative ") (Message.of_constr constr:(S $index))))));
    validate_cases later constr:(S $index) tree
  | _ => ()
  end.

Local Ltac2 elaborate_cases () :=
  let arms := Fresh.in_goal @arms in
  Std.intro (Some arms) None;
  let choices := Option.get (Control.hyp_value arms) in
  let numbered := mark_cases choices constr:(O) in
  match Constr.Unsafe.kind (Std.eval_hnf (Control.goal ())) with
  | Constr.Unsafe.Prod binder result =>
    let name := Fresh.in_goal @value in
    let tree := Constr.in_context name (Constr.Binder.type binder) (fun () =>
      let value := Control.hyp name in
      Std.unify (Control.goal ()) (Constr.Unsafe.substnl [value] 0 result);
      select_case constr:($numbered $value)) in
    validate_cases choices constr:(O) tree;
    let result := eval cbv beta iota zeta delta [MatchCases.marked] in $tree in
    exact $result
  | _ => Control.throw Assertion_failure
  end.

Notation "'exhaustive' cases" := (MatchCases.compile cases ltac2:(elaborate_cases ()))
  (at level 1, cases at level 0, only parsing).

Notation "" := (fun _ => None) (in custom do_cases at level 0, only parsing).

Notation "'|' p => '{' arm '}' more" :=
  (MatchCases.firstMatch
    (fun value => patternScope match true, value with true, p => patternBody (MatchCases.matched arm) | _, _ => None end) more)
  (in custom do_cases at level 1, p pattern at level 200, arm custom do_statements at level 200,
   more custom do_cases at level 1, only parsing).

Notation "'match' e 'with' | p => '{' arm '}' ; next" :=
  (next (withOperand e (fun value => patternScope match value with p => patternBody arm end)))
  (in custom do_statement at level 200, e constr at level 99, p pattern at level 200,
   arm custom do_statements at level 200, next custom do_branch_tail at level 0, only parsing).

Notation "'match' e 'with' | p | q => '{' arm '}' ; next" :=
  (next (withOperand e (fun value => patternScope match value with p => patternBody arm | q => patternBody arm end)))
  (in custom do_statement at level 200, e constr at level 99, p pattern at level 200,
   q pattern at level 200, arm custom do_statements at level 200,
   next custom do_branch_tail at level 0, only parsing).

Notation "'match' e 'with' | p => '{' first '}' | q => '{' second '}' ; next" :=
  (next (withOperand e (fun value => patternScope match value with
    | p => patternBody first | q => patternBody second end)))
  (in custom do_statement at level 200, e constr at level 99, p pattern at level 200,
   q pattern at level 200, first custom do_statements at level 200,
   second custom do_statements at level 200, next custom do_branch_tail at level 0, only parsing).

Notation "'match' e 'with' | p => '{' first '}' | q => '{' second '}' more ; next" :=
  (next (withOperand e (exhaustive (MatchCases.firstMatch
    (fun value => patternScope match true, value with true, p => patternBody (MatchCases.matched first) | _, _ => None end)
    (MatchCases.firstMatch
      (fun value => patternScope match true, value with true, q => patternBody (MatchCases.matched second) | _, _ => None end) more)))))
  (in custom do_statement at level 200, e constr at level 99, p pattern at level 200,
   q pattern at level 200, first custom do_statements at level 200,
   second custom do_statements at level 200, more custom do_cases at level 1,
   next custom do_branch_tail at level 0, only parsing).

Notation "p => '{' arm '}'" :=
  (fun values => let '(field, tt) := values in patternScope
    match true, field with true, p => patternBody (MatchCases.matched arm) | _, _ => None end)
  (in custom do_case_columns at level 1, p pattern at level 200,
   arm custom do_statements at level 200, only parsing).

Notation "p , rest" :=
  (fun values => let '(field, tail) := values in patternScope
    match true, field with true, p => patternBody (remainingColumns tail rest) | _, _ => None end)
  (in custom do_case_columns at level 1, p pattern at level 200,
   rest custom do_case_columns at level 1, only parsing).

Notation "'|' p , columns more" :=
  (MatchCases.firstMatch
    (fun values => let '(field, tail) := values in patternScope
      match true, field with true, p => patternBody (remainingColumns tail columns) | _, _ => None end) more)
  (in custom do_cases at level 1, p pattern at level 200, columns custom do_case_columns at level 1,
   more custom do_cases at level 1, only parsing).

Notation "e" := (e, tt)
  (in custom do_scrutinees at level 1, e constr at level 200, only parsing).
Notation "e , tail" := (e, tail)
  (in custom do_scrutinees at level 1, e constr at level 200, tail custom do_scrutinees at level 1, only parsing).

Notation "'match' e , f 'with' | p , q => '{' arm '}' ; next" :=
  (next (withOperand (e, f) (fun values => let '(firstValue, secondValue) := values in
    patternScope match firstValue, secondValue with p, q => patternBody arm end)))
  (in custom do_statement at level 200, e constr at level 99, f constr at level 200,
   p pattern at level 200, q pattern at level 200, arm custom do_statements at level 200,
   next custom do_branch_tail at level 0, only parsing).

Notation "'match' e , f 'with' | p , q => '{' a '}' | r , s => '{' b '}' ; next" :=
  (next (withOperand (e, f) (fun values => let '(firstValue, secondValue) := values in
    patternScope match firstValue, secondValue with p, q => patternBody a | r, s => patternBody b end)))
  (in custom do_statement at level 200, e constr at level 99, f constr at level 200,
   p pattern at level 200, q pattern at level 200, r pattern at level 200, s pattern at level 200,
   a custom do_statements at level 200, b custom do_statements at level 200,
   next custom do_branch_tail at level 0, only parsing).

Local Notation "'pairCase' p , q => a 'then' more" :=
  (MatchCases.firstMatch
    (fun values => let '(firstValue, (secondValue, tt)) := values in
      patternScope match true, firstValue, secondValue with
      | true, p, q => patternBody (MatchCases.matched a) | _, _, _ => None end) more)
  (at level 1, p pattern at level 200, q pattern at level 200, a at level 0, more at level 0, only parsing).

Notation "'match' e , f 'with' | p , q => '{' a '}' | r , s => '{' b '}' more ; next" :=
  (next (withOperand (e, (f, tt)) (exhaustive (pairCase p, q => a then (pairCase r, s => b then more)))))
  (in custom do_statement at level 200, e constr at level 99, f constr at level 200,
   p pattern at level 200, q pattern at level 200, r pattern at level 200, s pattern at level 200,
   a custom do_statements at level 200, b custom do_statements at level 200,
   more custom do_cases at level 1, next custom do_branch_tail at level 0, only parsing).

Notation "'match' e , f , tail 'with' cases ; next" :=
  (next (withOperand (e, (f, tail)) (exhaustive cases)))
  (in custom do_statement at level 200, e constr at level 99, f constr at level 200, tail custom do_scrutinees at level 1,
   cases custom do_cases at level 1, next custom do_branch_tail at level 0, only parsing).

Notation "'match' h : e 'with' | p => '{' a '}' | q => '{' b '}' ; next" :=
  (next (matchWithEquation (ltac2:(NestedActions.elaborate_proof_initializer
    (fun flags expected => Constr.Pretype.pretype flags expected e)))
    (fun input observed => patternScope match observed as value return equationBranch input value with
     | p => fun h => patternBody a | q => fun h => patternBody b end)))
  (in custom do_statement at level 200, h constr at level 99 as name, e constr at level 200,
   p pattern at level 200, q pattern at level 200, a custom do_statements at level 200,
   b custom do_statements at level 200, next custom do_branch_tail at level 0, only parsing).

Notation "'match' ( 'dependent' := 'false' ) e 'with' cases ; next" :=
  (next (withOperand e (exhaustive cases)))
  (in custom do_statement at level 200, e constr at level 200, cases custom do_cases at level 1,
   next custom do_branch_tail at level 0, only parsing).

Local Ltac2 motive_at motive :=
  let motive := Constr.pretype motive in
  let value := StatementOperands.notation_binder 0 in
  match Constr.Unsafe.kind (Std.eval_hnf motive) with
  | Constr.Unsafe.Prod binder result =>
    Std.unify (Constr.type value) (Constr.Binder.type binder);
    let result := Constr.Unsafe.substnl [value] 0 result in exact $result
  | _ => Control.throw_invalid_argument "The match motive must be a product over the scrutinee."
  end.

Local Notation "'motiveAt' motive" := (ltac2:(motive_at motive))
  (at level 1, motive at level 0, only parsing).

Notation "'match' ( 'dependent' := 'true' ) ( 'motive' := motive ) e 'with' | p => '{' a '}' | q => '{' b '}' ; next" :=
  (next (MatchCases.withContext (fun context =>
    patternScope match e as value return MatchCases.atResult context (motiveAt motive) with
    | p => patternBody a | q => patternBody b end)))
  (in custom do_statement at level 200, motive constr at level 200, e constr at level 200,
   p pattern at level 200, q pattern at level 200, a custom do_statements at level 200,
   b custom do_statements at level 200, next custom do_branch_tail at level 0, only parsing).

Notation "'match' ( 'dependent' := 'true' ) e 'with' | p => '{' a '}' | q => '{' b '}' ; next" :=
  (next (patternScope match e with p => patternBody a | q => patternBody b end))
  (in custom do_statement at level 200, e constr at level 200, p pattern at level 200,
   q pattern at level 200, a custom do_statements at level 200, b custom do_statements at level 200,
   next custom do_branch_tail at level 0, only parsing).
