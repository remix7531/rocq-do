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

Print Assumptions nested_three.
