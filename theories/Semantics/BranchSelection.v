(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

From Do.Semantics Require Import BlockExecution.
From Stdlib.Classes Require Import DecidableClass.

Definition wholeBranch {place State Result} (body : BlockExecution.Command place State Result) := body.
Arguments wholeBranch {place State Result} & body.

Definition propositionDecision (P : Prop) {decision : Decidable P} : {P} + {~ P} :=
  match Decidable_witness as flag return Decidable_witness = flag -> {P} + {~ P} with
  | true => fun proof => left (@Decidable_sound P decision proof)
  | false => fun proof => right (@Decidable_complete_alt P decision proof)
  end eq_refl.

Definition namedCondition {place State Result} (P : State -> Prop)
    (decision : forall cells, {P cells} + {~ P cells})
    (yes : forall cells, P cells -> BlockExecution.Command place State Result)
    (no : forall cells, ~ P cells -> BlockExecution.Command place State Result) :=
  BlockExecution.command (fun cells => match decision cells with
    | left proof => BlockExecution.execute (yes cells proof) cells
    | right proof => BlockExecution.execute (no cells proof) cells
    end).
Arguments namedCondition {place State Result} & P decision yes no.

Module MatchCases.

  Definition matched {A} (value : A) := Some value.
  Arguments matched {A} & value.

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
End MatchCases.
