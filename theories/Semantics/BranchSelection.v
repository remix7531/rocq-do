(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

Set Universe Polymorphism.
Unset Universe Minimization ToSet.

From Do.Semantics Require Import BlockExecution.
From Do.Semantics Require Import ActionSequencing.
From Stdlib.Classes Require Import DecidableClass.

Definition wholeBranch {place State Result} (body : BlockExecution.Command place State Result) := body.
Arguments wholeBranch {place State Result} & body.

Definition propositionDecision (P : Prop) {decision : Decidable P} : {P} + {~ P} :=
  match Decidable_witness as flag return Decidable_witness = flag -> {P} + {~ P} with
  | true => fun proof => left (@Decidable_sound P decision proof)
  | false => fun proof => right (@Decidable_complete_alt P decision proof)
  end eq_refl.

Definition namedConditionWithOperand {place State Result} (operand : State -> OperandPlan Result Prop)
    (decision : forall cells values,
      {operandValue (operand cells) values} + {~ operandValue (operand cells) values})
    (yes : forall cells values, operandValue (operand cells) values -> Command place State Result)
    (no : forall cells values, ~ operandValue (operand cells) values -> Command place State Result) :=
  command (fun cells target => runOperand (operand cells) (fun values => match decision cells values with
    | left proof => execute (yes cells values proof) cells target
    | right proof => execute (no cells values proof) cells target
    end)).
Arguments namedConditionWithOperand {place State Result} & operand decision yes no.

Definition namedConditionWithInitializer {place State Result} (source : Initializer place State Result Prop)
    (decision : forall input, {localValue source input} + {~ localValue source input})
    (yes : forall input, localValue source input -> Command place State Result)
    (no : forall input, ~ localValue source input -> Command place State Result) :=
  bindInitializer source (fun input => match decision input with
    | left proof => yes input proof
    | right proof => no input proof
    end).
Arguments namedConditionWithInitializer {place State Result} & source decision yes no.

Definition equationBranch {place State Result Value} {source : Initializer place State Result Value}
    (input : LocalInput place State Result Value source) (observed : Value) :=
  localValue source input = observed -> Command place State Result.

Definition matchWithEquation {place State Result Value} (source : Initializer place State Result Value)
    (arms : forall input observed, @equationBranch _ _ _ _ source input observed) :=
  bindInitializer source (fun input => arms input (localValue source input) eq_refl).
Arguments matchWithEquation {place State Result Value} & source arms.

Definition namedCondition {place State Result} (P : State -> Prop)
    (decision : forall cells, {P cells} + {~ P cells})
    (yes : forall cells, P cells -> Command place State Result)
    (no : forall cells, ~ P cells -> Command place State Result) :=
  namedConditionWithOperand (fun cells => pureOperand (P cells))
    (fun cells _ => decision cells) (fun cells _ => yes cells) (fun cells _ => no cells).
Arguments namedCondition {place State Result} & P decision yes no.

Module MatchCases.

  Inductive Context (place : Place) (State : Type) := context.
  Definition withContext {place State Result} (body : Context place State -> Command place State Result) :=
    body (context place State).
  Arguments withContext {place State Result} & body.
  Definition atResult {place State} (_ : Context place State) (Result : Type) :=
    Command place State Result.

  Definition matched {A} (value : A) := Some value.
  Arguments matched {A} & value.

  Definition constructorCase {A Result Constructor Arm} (value : A) (constructor : Constructor)
      (select : let target := constructor in A -> Arm -> Result -> Result)
      (success : Arm) (failure : Result) : Result := select value success failure.
  Arguments constructorCase {A Result Constructor Arm} & value constructor select success failure.

  Definition present {A} (choice : option A) : Prop :=
    match choice with Some _ => True | None => False end.

  Definition selected {A} (choice : option A) : present choice -> A :=
    match choice return present choice -> A with
    | Some value => fun _ => value
    | None => False_rect _
    end.

  Definition firstMatch {A B} (arm later : A -> option B) (value : A) : option B :=
    match arm value with Some result => Some result | None => later value end.
  Arguments firstMatch {A B} & arm later value.

  Definition choose {A B} (arms : A -> option B) (proof : forall value, present (arms value))
      (value : A) : B := selected (arms value) (proof value).
  Arguments choose {A B} & arms proof value.

  Definition marked {A} (arm : nat) (value : A) := value.
  Definition compile {A B} (choices : A -> option B)
      (select : let arms := choices in A -> B) := select.
  Arguments compile {A B} & choices select.
End MatchCases.
