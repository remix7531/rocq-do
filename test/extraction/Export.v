(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlChar NArith PeanoNat.
From Do Require Import Notation.
From ParitySum Require Import Example.
From Poly1305Parity Require Import Poly1305.

Definition listSum (xs : list nat) : nat := Id.run do {
  let mut total := 0;
  for x in xs do { total := total + x; };
  return total;
}.

Definition sharedInitializer (f : nat -> nat) (n : nat) : nat := Id.run do {
  let seed := f n;
  let mut total := seed;
  for i in [0:n] do { total := total + seed; };
  return total;
}.

Definition firstInRange (bound : nat) : nat := Id.run do {
  for i in [0:bound] do { return i; };
  return 9;
}.

Definition firstStepped (bound : nat) : nat := Id.run do {
  for i in [0:bound:2] do { return i; };
  return 9;
}.

Definition shortZip (bound : nat) : nat := Id.run do {
  let mut total := 0;
  for i in [0:bound], x in (cons 7 nil) do { total := total + i + x; };
  return total;
}.

Definition firstWitness (bound : nat) : nat := Id.run do {
  for present : i in [0:bound:2] do {
    let seen : List.In i (FiniteIteration.stepped 0 bound 2 (Nat.lt_0_succ 1)) := present;
    return i;
  };
  return 9;
}.

Set Extraction Output Directory ".".
Extraction "algorithms.ml" sumTo listSum readLE poly1305 rfc_key tagBytes sharedInitializer
  firstInRange firstStepped shortZip firstWitness.
