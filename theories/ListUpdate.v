(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

(* Lean's List.set uses zero-based indices and leaves the list unchanged
   when the index is out of bounds. *)
Fixpoint set {A} (values : list A) (index : nat) (value : A) : list A :=
  match values, index with
  | nil, _ => nil
  | cons _ remaining, O => cons value remaining
  | cons head remaining, S previous => cons head (set remaining previous value)
  end.
