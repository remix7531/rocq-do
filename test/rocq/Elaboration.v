(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

From Stdlib Require Import Program.
From Do Require Import Notation.

Definition refined : nat.
Proof. refine (Id.run do { let n := 1; return n + _; }). exact 2. Defined.
Example refined_value : refined = 3 := eq_refl.

#[local] Obligation Tactic := idtac.
Program Definition witnessed (P : nat -> Prop) (x : nat) (proof : P x) : {y : nat | P y} :=
  Id.run do { return exist _ x _; }.
Next Obligation. intros. assumption. Qed.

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
