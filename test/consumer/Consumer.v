(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

From Do Require Import Notation.
From Do Require Import ListUpdate.

Definition triangular (n : nat) : nat := Id.run do {
  let mut total := 0;
  for i in [0:n] do {
    total := total + i;
  };
  return total;
}.

Example triangular_five : triangular 5 = 10.
Proof. reflexivity. Qed.

Example write_first : set (cons 1 nil) 0 2 = cons 2 nil := eq_refl.
