(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

From Do.Syntax Require Import Blocks StatementOperands.
From Do.Semantics Require FiniteIteration.
From Stdlib Require Import List PeanoNat.
From Ltac2 Require Import Ltac2.

(* Collection expressions are evaluated once, before the first iteration.
   Natural number scopes on range endpoints are independent of the caller's
   arithmetic scope. *)
Declare Custom Entry do_collection.

Local Definition listSource {A} (xs : list A) {F} (builder : FiniteIteration.CollectionBuilder F) :=
  FiniteIteration.buildList _ builder xs.

Local Definition rangeSource (first past : nat) {F} (builder : FiniteIteration.CollectionBuilder F) :=
  FiniteIteration.buildInterval _ builder first past.

Local Definition steppedSource (first past stride : nat) (positive : 0 < stride)
    {F} (builder : FiniteIteration.CollectionBuilder F) :=
  FiniteIteration.buildStepped _ builder first past stride positive.

Notation "xs" := (listSource xs) (in custom do_collection at level 0, xs constr at level 0, only parsing).

Notation "[ a : b ]" := (rangeSource a%nat b%nat)
  (in custom do_collection at level 0, a constr at level 99, b constr at level 99, only parsing).

Notation "[ : b ]" := (rangeSource 0 b%nat)
  (in custom do_collection at level 0, b constr at level 99, only parsing).

Notation "[ a : b : s ]" := (steppedSource a%nat b%nat s%nat ltac:(apply Nat.lt_0_succ))
  (in custom do_collection at level 0, a constr at level 99, b constr at level 99,
   s constr at level 200, only parsing).

Notation "[ : b : s ]" := (steppedSource 0 b%nat s%nat ltac:(apply Nat.lt_0_succ))
  (in custom do_collection at level 0, b constr at level 99, s constr at level 200, only parsing).

Declare Custom Entry do_loop.

(* A name at the beginning of a notation requires level zero. *)
Local Set Warnings "-level-0-notation-not-closed".

Notation "i 'in' xs body" :=
  (fun rest => withOperand (xs FiniteIteration.cursorBuilder)
    (fun items => FiniteIteration.forCursor items (fun i => body) rest))
  (in custom do_loop at level 0, i name, xs custom do_collection at level 0,
   body custom do_body at level 0, only parsing).

Notation "i 'in' xs , j 'in' ys body" :=
  (fun rest => withOperand (FiniteIteration.zipRightFirst (ys FiniteIteration.cursorBuilder)
      (xs FiniteIteration.cursorBuilder)) (fun items => FiniteIteration.forCursor items
     (fun pair => let (i, j) := pair in body) rest))
  (in custom do_loop at level 0, i name, j name, xs custom do_collection at level 0,
   ys custom do_collection at level 0, body custom do_body at level 0, only parsing).

Notation "h : i 'in' xs body" :=
  (fun rest => FiniteIteration.forMembersWithInitializer
    ltac2:(NestedActions.elaborate_proof_initializer (fun flags expected =>
      Constr.Pretype.pretype flags expected preterm:($preterm:xs FiniteIteration.listBuilder)))
    (fun _ i h => body) rest)
  (in custom do_loop at level 0, h name, i name, xs custom do_collection at level 0,
   body custom do_body at level 0, only parsing).

Notation "'for' loop ; rest" := (FiniteIteration.loopThen loop rest)
  (in custom do_statement at level 200, loop custom do_loop at level 0,
   rest custom do_statements at level 200, only parsing).
