(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

From Stdlib Require Import Program.
From ExtLib.Data.Monads Require Import OptionMonad.
From Do Require Import Notation.

Definition refined : nat.
Proof. refine (Id.run do { let n := 1; return n + _; }). exact 2. Defined.
Example refined_value : refined = 3 := eq_refl.

Definition refinedAction (action : option nat) : option nat.
Proof. refine (do { return ((<- action) + _); }). exact 2. Defined.
Example refined_action_hit : refinedAction (Some 1) = Some 3 := eq_refl.
Example refined_action_miss : refinedAction None = None := eq_refl.

Definition refinedWitness (P : nat -> Prop) (proof : forall n, P n)
    (action : option nat) : option {n : nat | P n}.
Proof. refine (do { return exist _ (<- action) _; }). apply proof. Defined.

#[local] Obligation Tactic := idtac.
Program Definition witnessed (P : nat -> Prop) (x : nat) (proof : P x) : {y : nat | P y} :=
  Id.run do { return exist _ x _; }.
Next Obligation. intros. assumption. Qed.

Program Definition programAction (P : nat -> Prop) (proof : forall n, P n)
    (action : option nat) : option {n : nat | P n} :=
  let witness : forall n, P n := _ in
  do { let n <- action; return exist _ n (witness n); }.
Next Obligation. intros. apply proof. Qed.

Set Universe Polymorphism.
Module Type Identity.
  Parameter identity@{u} : forall A : Type@{u}, A -> A.
End Identity.

Module ReturnedIdentity <: Identity.
  Definition identity@{u} (A : Type@{u}) (x : A) : A := Id.run do { return x; }.
End ReturnedIdentity.

Module LocalIdentity <: Identity.
  Definition identity@{u} (A : Type@{u}) (x : A) : A :=
    Id.run do { let mut cell := x; let observed := cell; cell := observed; return cell; }.
End LocalIdentity.

Module BoundIdentity <: Identity.
  Definition identity@{u} (A : Type@{u}) (x : A) : A :=
    Id.run do { let y <- x; return y; }.
End BoundIdentity.
