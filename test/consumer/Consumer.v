(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

Require Import Do.

Definition triangular (n : nat) : nat := do {
  let mut total := 0;
  for i in [0:n] do {
    total := total + i;
  };
  return total;
}.

Example triangular_five : triangular 5 = 10.
Proof. reflexivity. Qed.
