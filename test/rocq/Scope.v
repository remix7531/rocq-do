(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

From Do Require Import Notation.

Definition nested (n : nat) := Id.run do {
  let mut cells := 0;
  let mut sum := 0;
  for i in [1:n] do {
    for j in [0:i] do {
      sum := sum + j;
      cells := cells + 1;
    };
    let snapshot := cells;
    cells := snapshot + 1;
  };
  return (sum, cells);
}.

Example nested_three : nested 3 = (1, 5).
Proof. reflexivity. Qed.

Example empty_range : nested 0 = (0, 0).
Proof. reflexivity. Qed.

Example index_uses_cell_bound : Id.run do {
  let mut i := 2;
  let mut rocq_do_state := 0;
  for j in [0:i] do {
    rocq_do_state := rocq_do_state + j;
  };
  return i + rocq_do_state;
} = 3.
Proof. reflexivity. Qed.

Definition captures (frame address : nat) : nat * nat := Id.run do {
  let mut frame := frame + 1;
  let mut address := address + frame;
  for i in [0:2] do {
    let mut current := address;
    current := current + i;
    address := current + 1;
  };
  return (frame, address);
}.

Example restored_outer_cell : captures 2 5 = (3, 11).
Proof. reflexivity. Qed.

Definition history (n : nat) : list nat * bool := Id.run do {
  let mut seen := @nil nat;
  let mut even := true;
  for i in [0:n] do {
    seen := cons i seen;
    even := negb even;
  };
  return (seen, even);
}.

Example mixed_cells : history 3 = (cons 2 (cons 1 (cons 0 nil)), false).
Proof. reflexivity. Qed.

Definition clearHistory : option (list nat) := Id.run do {
  let mut seen := cons 1 nil;
  let snapshot := seen;
  seen := nil;
  return Some (app seen snapshot);
}.

Example snapshot_keeps_value : clearHistory = Some (cons 1 nil).
Proof. reflexivity. Qed.

Example expected_return_type : (Id.run do { return None; } : option nat) = None.
Proof. reflexivity. Qed.

Example nested_operand : Id.run do {
  let mut x := 2;
  let y := Id.run do { let mut x := x + 1; x := x + 1; return x; };
  return (x, y);
} = (2, 4).
Proof. reflexivity. Qed.

Example ordinary_identifiers (do mut : nat) : do + mut = Nat.add do mut.
Proof. reflexivity. Qed.

Goal True.
Proof. do 1 constructor. Qed.

Fail Definition assign_immutable := Id.run do { let x := 0; x := 1; return x; }.
Fail Definition assign_parameter (x : nat) := Id.run do { x := 1; return x; }.
Fail Definition assign_external_address (outside : LocalState.Address unit nat) := Id.run do {
  let mut x := 0;
  outside := 99;
  return x;
}.
Fail Definition shadowed_cell := Id.run do {
  let mut x := 0;
  let x := 1;
  x := 2;
  return x;
}.
Fail Definition immutable_shadow : nat := Id.run do { let mut x := 0; let x := 2; return x; }.
Fail Definition mutable_shadow : nat := Id.run do { let mut x := 0; let mut x := 2; return x; }.
Fail Definition loop_shadow : nat := Id.run do { let mut x := 0; for x in [:2] do { return x; }; return x; }.
Fail Definition change_cell_type := Id.run do { let mut x := 0; x := true; return x; }.
Fail Definition assign_immutable_address (outside : LocalState.Address unit nat) : nat := Id.run do {
  let mut total := 1;
  let alias := outside;
  alias := 99;
  return total;
}.
Fail Definition borrowed_witness (outside : LocalState.Address unit nat)
    (provided : LocalState.Writable outside) : nat := Id.run do {
  let mut count := 1;
  have permission := provided;
  outside := 99;
  return count;
}.
Example marker_value : Id.run do {
  let mut x := 1;
  have marker := BlockExecution.monadicStart;
  return x + 1;
} = 2 := eq_refl.
Fail Definition missing_return : nat := Id.run do { let x := 0; }.
Fail Definition outside_break : nat := Id.run do { break; }.
Fail Definition outside_continue : nat := Id.run do { if true then { continue; }; return 0; }.

Definition runtime_stride (n : nat) : nat := Id.run do {
  let mut total := 0;
  for i in [0:10:1 + n] do { total := total + i; };
  return total;
}.
Example stride_of_three : runtime_stride 2 = 18 := eq_refl.
Example stride_of_one : runtime_stride 0 = 45 := eq_refl.
Fail Definition unknown_stride (n : nat) : nat := Id.run do {
  for _ in [0:10:n] do { };
  return 0;
}.

Definition nested_exits (stop : bool) : nat := Id.run do {
  let mut count : nat := 0;
  for _ in [0:3] do {
    for j in [0:4] do {
      if Nat.eqb j 0 then { continue; };
      count := count + 1;
      if stop then { return count; } else { break; };
    };
    count := count + 10;
  };
  return count;
}.
Example inner_break_leaves_outer_running : nested_exits false = 33 := eq_refl.
Example inner_return_exits_block : nested_exits true = 1 := eq_refl.
Example unconditional_return_skips_tail : (Id.run do { return 1; return 2; } : nat) = 1 := eq_refl.

Definition pattern_result (x : option (option nat)) : nat := Id.run do {
  match x with
  | Some (Some n) => { have y : nat := n + 1; return y; }
  | Some _ => { return 2; }
  | None => { return 0; };
}.
Example nested_pattern_binding : pattern_result (Some (Some 8)) = 9 := eq_refl.
Example second_pattern : pattern_result (Some None) = 2 := eq_refl.
Fail Definition missing_case (x : option nat) : nat := Id.run do {
  match x with | Some n => { return n; };
}.

(* A user variable may carry the name of any binder the notation introduces
   for itself. The marked type turns a captured name into a type error. *)
From ExtLib.Data.Monads Require Import OptionMonad EitherMonad.
Inductive Marked := marked (n : nat).
Definition unmark (m : Marked) := match m with marked n => n end.
Definition stop (n : nat) : nat + unit := inl n.

Definition internal_names_pure
    (boundary phase source signature flag target predicate value : Marked) : nat := Id.run do {
  let mut total := unmark boundary;
  let entry := unmark phase;
  for item in [0:2] do {
    if Nat.eqb item 5 then { break; };
    if Nat.eqb item 0 then { total := total + unmark flag; } else { total := total + unmark target; };
  };
  unless (Nat.eqb total 0) do { total := total + unmark predicate; };
  if Nat.eqb entry 0 then { total := 0; } else { total := total + unmark source; };
  have : nat := unmark signature;
  return total + this + unmark value;
}.
Example parameters_named_like_binders :
  internal_names_pure (marked 1) (marked 2) (marked 4) (marked 8) (marked 16) (marked 32)
    (marked 64) (marked 128) = 253 := eq_refl.

Definition internal_names_native (boundary phase source target : Marked) : nat := Id.run do {
  let mut total := unmark boundary;
  if Nat.eqb total 0 then { total := unmark target; } else { total := total + unmark target; };
  for item in [0:unmark source] do { total := total + unmark phase; };
  return total + unmark source;
}.
Example native_parameters_named_like_binders :
  internal_names_native (marked 1) (marked 2) (marked 3) (marked 8) = 18 := eq_refl.

Definition internal_names_loop (count : nat) : nat := Id.run do {
  let mut total := 0;
  for item in [0:count] do {
    let capturedInput := item + 1;
    let resume := capturedInput + 1;
    let entry := resume + 1;
    let mut captured := entry;
    captured := captured + 1;
    if Nat.eqb item 7 then { break; };
    have last : nat := captured;
    total := total + last;
  };
  return total;
}.
Example locals_named_like_fresh_names : internal_names_loop 3 = 15 := eq_refl.

Definition internal_names_action (boundary phase source flag target predicate : Marked) : option nat := do {
  let capturedInput <- Some (unmark boundary);
  let resume := capturedInput + unmark phase;
  let mut captured := resume;
  let entry := (<- Some captured) + unmark source;
  for item in [0:2] do { captured := captured + unmark flag; };
  have last : nat := unmark target;
  have : nat := unmark predicate;
  return captured + entry + last + this;
}.
Example action_names_like_binders :
  internal_names_action (marked 1) (marked 2) (marked 4) (marked 8) (marked 16) (marked 32) =
  Some 74 := eq_refl.

Definition internal_names_try (boundary source flag target : Marked) : nat + nat := do {
  let mut total := unmark boundary;
  try {
    total := total + unmark source;
    stop (unmark flag);
  } catch value => { total := total + value + unmark target; };
  return total;
}.
Example handler_names_like_binders :
  internal_names_try (marked 1) (marked 2) (marked 4) (marked 8) = inr 13 := eq_refl.

Print Assumptions nested_three.
