(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

From Do.Semantics Require Import BranchSelection.
From Do.Syntax Require Import StatementOperands Blocks ActionStatements BranchStatements.
From Ltac2 Require Import Ltac2.

(* Elaborate a function body under its parameter binders. Its mutable reads use
   the snapshot from the declaration, including when the function is recursive. *)
Local Definition atDeclaration {State Value} (cells : State) (operand : State -> Value) :=
  operand cells.
Arguments atDeclaration {State Value} & cells operand.

Notation "'let' ( x , y ) := e ; rest" :=
  (withOperand e (fun pair => let '(x, y) := pair in rest))
  (in custom do_statement at level 200, x pattern at level 200, y pattern at level 200,
   e constr at level 200, rest custom do_statements at level 200, only parsing).

Declare Custom Entry do_pattern_exit.

Declare Custom Entry do_pattern_return.

Notation "" := (ltac2:(Blocks.elaborate_empty_return ()))
  (in custom do_pattern_return at level 0, only parsing).

Notation "e" := (ltac2:(Blocks.elaborate_return_operand e))
  (in custom do_pattern_return at level 0, e constr at level 200, only parsing).

Notation "'return' operand" := operand
  (in custom do_pattern_exit at level 200, operand custom do_pattern_return at level 0, only parsing).

Notation "'break'" := BlockExecution.breakLoop (in custom do_pattern_exit at level 0, only parsing).

Notation "'continue'" := BlockExecution.continueLoop (in custom do_pattern_exit at level 0, only parsing).

Notation "'let' ( p ) := e | fallback ; rest" :=
  (withOperand e
    (fun value => match true, value with true, p => rest | _, _ => fallback end))
  (in custom do_statement at level 200, p pattern at level 200, e constr at level 200,
   fallback custom do_pattern_exit at level 200, rest custom do_statements at level 200, only parsing).

Local Definition constructorCase {A Result Constructor Arm} (value : A) (constructor : Constructor)
    (select : let target := constructor in A -> Arm -> Result -> Result)
    (success : Arm) (failure : Result) : Result := select value success failure.
Arguments constructorCase {A Result Constructor Arm} & value constructor select success failure.

(* The declaration name and the constructor share the same grammar prefix.
   Generate a kernel match after resolving that name against the scrutinee. *)
Local Ltac constructor_case :=
  let target := fresh in intro target;
  let value := fresh in intro value;
  let success := fresh in intro success;
  let failure := fresh in intro failure;
  let head := eval unfold target in target in
  let rec check_constructor application :=
    lazymatch application with
    | ?prefix _ => check_constructor prefix
    | _ => tryif is_constructor application then idtac else fail 1 "Expected a constructor in let pattern."
    end in
  check_constructor head;
  let valueType := type of value in
  let resultType := type of failure in
  let rec replaceResult arguments result :=
    lazymatch arguments with
    | ?field -> ?rest =>
      let remaining := replaceResult rest result in constr:(field -> remaining)
    | _ => constr:(result)
    end in
  let constructorType := type of head in
  let expectedType := replaceResult constructorType valueType in unify constructorType expectedType;
  let arm := replaceResult constructorType resultType in
  let armType := type of success in unify arm armType;
  let rec applyFields term :=
    lazymatch term with
    | head => constr:(success)
    | ?prefix ?field => let partial := applyFields prefix in constr:(partial field)
    end in
  let tag := fresh in destruct value eqn:tag;
  lazymatch type of tag with _ = ?term =>
    first [let selected := applyFields term in exact selected | exact failure]
  end.

Local Notation "'selectConstructor' value ctor success failure" :=
  (constructorCase value ctor ltac2:(ltac1:(constructor_case)) success failure)
  (at level 1, value at level 0, ctor at level 0, success at level 0, failure at level 0, only parsing).

Notation "'let' ctor := e | fallback ; rest" :=
  (withOperand e (fun value => selectConstructor value ctor rest fallback))
  (in custom do_statement at level 200, ctor constr at level 0, e constr at level 200,
   fallback custom do_pattern_exit at level 200, rest custom do_statements at level 200, only parsing).

Notation "'let' ctor x .. y := e | fallback ; rest" :=
  (withOperand e (fun value => selectConstructor value ctor (fun x => .. (fun y => rest) ..) fallback))
  (in custom do_statement at level 200, ctor constr at level 0, x closed binder, y closed binder, e constr at level 200,
   fallback custom do_pattern_exit at level 200, rest custom do_statements at level 200, only parsing).

Notation "'let' ( x , y ) <- action ; rest" :=
  (BlockExecution.bindBlock action (fun pair => let '(x, y) := pair in rest))
  (in custom do_statement at level 200, x pattern at level 200, y pattern at level 200,
   action custom do_action_operand at level 0, rest custom do_statements at level 200, only parsing).

Notation "'let' ( p ) <- action | fallback ; rest" :=
  (BlockExecution.bindBlock action
    (fun value => match true, value with true, p => rest | _, _ => fallback end))
  (in custom do_statement at level 200, p pattern at level 200, action custom do_action_operand at level 0,
   fallback custom do_pattern_exit at level 200, rest custom do_statements at level 200, only parsing).

Notation "'let' ctor <- action | fallback ; rest" :=
  (BlockExecution.bindBlock action (fun value => selectConstructor value ctor rest fallback))
  (in custom do_statement at level 200, ctor constr at level 0, action custom do_action_operand at level 0,
   fallback custom do_pattern_exit at level 200, rest custom do_statements at level 200, only parsing).

Notation "'let' ctor x .. y <- action | fallback ; rest" :=
  (BlockExecution.bindBlock action (fun value => selectConstructor value ctor (fun x => .. (fun y => rest) ..) fallback))
  (in custom do_statement at level 200, ctor constr at level 0, x closed binder, y closed binder,
   action custom do_action_operand at level 0, fallback custom do_pattern_exit at level 200,
   rest custom do_statements at level 200, only parsing).

Notation "'let' f b .. c : U := e ; rest" :=
  (BlockExecution.pureLet (fun cells => fun b => .. (fun c => (atDeclaration cells (readOperand e) : U)) ..)
    (fun f => rest))
  (in custom do_statement at level 200, f constr at level 0 as name, b closed binder, c closed binder,
   U constr at level 200, e constr at level 200, rest custom do_statements at level 200, only parsing).

Notation "'let' 'rec' f ( x : T ) : U := e ; rest" :=
  (BlockExecution.pureLet (fun cells => fix f (x : T) : U := atDeclaration cells (readOperand e))
    (fun f => rest))
  (in custom do_statement at level 200, f ident, x ident, T constr at level 200,
   U constr at level 200, e constr at level 200, rest custom do_statements at level 200,
   only parsing).

Declare Custom Entry do_equations.

Notation "" := (fun _ => None) (in custom do_equations at level 0, only parsing).

Notation "'|' p => rhs more" :=
  (MatchCases.firstMatch
    (fun value => match true, value with true, p => MatchCases.matched (readOperand rhs) | _, _ => None end)
    more)
  (in custom do_equations at level 1, p pattern at level 200, rhs constr at level 200,
   more custom do_equations at level 1, only parsing).

(* Compile the clauses to a constructor tree. The guard checker then sees
   each recursive argument under the match that exposed its constructor. *)
Local Ltac compile_equations choices cells :=
  (* A later arm may already bind a smaller argument before an earlier arm
     tests its constructor. Keep that argument in the selected right side. *)
  let rec preserve_selected choice next :=
    match choice with
    | context scope [Some ?operand] =>
      tryif is_var operand then fail 0 else
      let selected := fresh "selected" in pose (selected := operand);
      let protected := context scope [Some selected] in
      preserve_selected protected next
    | _ => next choice
    end in
  let rec select choice :=
    let reduced := eval cbv beta iota zeta delta [MatchCases.firstMatch MatchCases.matched] in choice in
    match reduced with
    | Some ?operand => exact (operand cells)
    | None => fail 1 "Nonexhaustive recursive equations."
    | context[match ?value with _ => _ end] =>
      is_var value;
      let split protected :=
        let abstraction := eval pattern value in protected in
        lazymatch abstraction with ?next _ =>
          let rec fields :=
            let field := fresh in intro field;
            lazymatch type of field with
            | value = ?constructor => select constr:(next constructor)
            | _ => fields
            end in
          case_eq value; fields
        end in
      preserve_selected reduced split
    end in
  select choices.

(* Resolve clause identifiers before introducing the snapshot and fixpoint binders. *)
Local Definition recursiveEquations {State} (Arg Result : Type)
    (choices : (Arg -> Result) -> Arg -> option (State -> Result))
    (run : let arms := choices in State -> Arg -> Result) := run.
Arguments recursiveEquations {State} & Arg Result choices run.

Local Ltac fix_equations :=
  let arms := fresh "arms" in intro arms;
  let choices := eval unfold arms in arms in
  let cells := fresh "cells" in intro cells;
  let recurse := fresh "recurse" in fix recurse 1;
  let arg := fresh "arg" in intro arg;
  compile_equations constr:(choices recurse arg) cells.

Notation "'let' 'rec' f : T -> U equations ; rest" :=
  (BlockExecution.pureLet
    (recursiveEquations T U (fun f => equations) ltac2:(ltac1:(fix_equations)))
    (fun f => rest))
  (in custom do_statement at level 200, f ident, T constr at level 98, U constr at level 200,
   equations custom do_equations at level 1, rest custom do_statements at level 200, only parsing).

Notation "'let' 'rec' f ( x : T ) : U := a , g ( y : V ) : W := b ; rest" :=
  (BlockExecution.pureLet
    (fun cells =>
       (fix f (x : T) : U := atDeclaration cells (readOperand a)
        with g (y : V) : W := atDeclaration cells (readOperand b) for f,
        fix f (x : T) : U := atDeclaration cells (readOperand a)
        with g (y : V) : W := atDeclaration cells (readOperand b) for g))
    (fun functions => let '(f, g) := functions in rest))
  (in custom do_statement at level 200, f ident, g ident, x ident, y ident,
   T constr at level 200, U constr at level 200, V constr at level 200, W constr at level 200,
   a constr at level 200, b constr at level 200, rest custom do_statements at level 200, only parsing).

Notation "'return' ; tail" :=
  (ltac2:(Blocks.elaborate_empty_return ()))
  (in custom do_statement at level 200, tail custom do_statements at level 200, only parsing).

Declare Custom Entry do_nested_statement.

Notation "'do' '{' body '}' ;" := body
  (in custom do_nested_statement at level 0, body custom do_statements at level 200, only parsing).

Notation "body next" := (next body)
  (in custom do_statement at level 200, body custom do_nested_statement at level 0,
   next custom do_branch_tail at level 0, only parsing).
