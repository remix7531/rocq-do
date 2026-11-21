(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

From Do Require Import Notation.
From Do.Syntax Require Import Blocks StatementOperands.

Declare Scope offsets_scope.
Delimit Scope offsets_scope with offsets.

Local Infix "<+>" := Nat.add (at level 50, left associativity) : offsets_scope.

Example scoped_operand : Id.run do { return (2 <+> 3 * 4)%offsets; } = 14 := eq_refl.

Local Notation "'increment' x ; rest" :=
  (BlockExecution.assign (localAddress (x%nat)) (readOperand (S x)) rest)
  (in custom do_statement at level 200, x ident,
   rest custom do_statements at level 200, only parsing).

Example increment_twice : Id.run do {
  let mut count := 3;
  increment count;
  increment count;
  return count;
} = 5 := eq_refl.

Fail Definition increment_immutable := Id.run do { let count := 0; increment count; return count; }.

Local Notation "'increment' x 'by' amount ; rest" :=
  (withOperand amount (fun delta =>
    BlockExecution.assign (localAddress (x%nat)) (readOperand (x + delta)) rest))
  (in custom do_statement at level 200, x ident, amount constr at level 200,
   rest custom do_statements at level 200, only parsing).

Definition increment_by_action (step : option nat) : option nat := do {
  let mut count := 3;
  increment count by (<- step);
  return count;
}.

Example increment_by_two : increment_by_action (Some 2) = Some 5 := eq_refl.
Example failed_increment : increment_by_action None = None := eq_refl.
