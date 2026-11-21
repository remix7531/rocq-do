SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
SPDX-License-Identifier: MIT

  $ rejects () {
  >   printf '%s\n' 'From Do Require Import Notation.' "$1" > Rejected.v
  >   rocq c -q -Q ../../theories Do Rejected.v > log 2>&1 && return 1
  >   grep -Fq "$2" log
  > }
  $ rejects 'Definition unbounded := do { for i in [0:] do { }; return 0; }.' 'Syntax error'
  $ rejects 'Definition unbounded := do { while true do { }; return 0; }.' 'reference while was not found'
  $ rejects 'Definition unbounded := do { repeat { }; return 0; }.' 'Syntax error'
  $ rejects 'From ExtLib.Data.Monads Require Import EitherMonad. Definition badCleanup : nat + nat := do { try { return 1; } finally { return 2; }; }.' 'A finally block cannot return from the enclosing do block.'
  $ rejects 'Definition missingMode : nat := do { return 3; }.' 'Use Id.run do for a pure result.'
  $ rejects 'Definition wrongWrite : nat := Id.run do { let mut x := 0; x := true; return x; }.' 'The term "true" has type "bool" while it is expected to have type "nat"'
  $ rejects 'From ExtLib.Data.Monads Require Import OptionMonad. Definition wrongReturn : option nat := do { return true; }.' 'The term "true" has type "bool" while it is expected to have type "nat"'
  $ rejects 'From Stdlib Require Import NArith. Open Scope N_scope. Definition wrongBound (n : N) : N := Id.run do { for _ in [0:n] do { }; return 0; }.' 'The term "n" has type "N" while it is expected to have type "nat"'
  $ rejects 'From Stdlib Require Import NArith. Open Scope N_scope. Definition wrongIndex : N := Id.run do { let mut x := 0; for i in [0:2] do { x := x + i; }; return x; }.' 'The term "i" has type "nat" while it is expected to have type "N"'
  $ rejects 'From Stdlib Require Import NArith. Open Scope N_scope. Definition wrongTest : N := Id.run do { for i in [0:2] do { if N.eqb i 1 then { return 1; }; }; return 0; }.' 'The term "i" has type "nat" while it is expected to have type "N"'
  $ rejects 'Definition zeroStep : nat := Id.run do { for _ in [0:3:0] do { }; return 3; }.' 'A finite range requires a provably positive nat stride.'
  $ rejects 'Definition premature : nat := Id.run do { for x in [1:2], y in (cons x nil) do { return y; }; return 0; }.' 'x was not found'
  $ rejects 'From ExtLib.Data.Monads Require Import OptionMonad. Definition lazyOperand (flag : bool) (action : option nat) : option nat := do { return (if flag then (<- action) else 0); }.' 'Use an explicit let bind in the selected branch.'
  $ rejects 'From ExtLib.Data.Monads Require Import OptionMonad. Definition missingArgument (action : option nat) : option nat := Id.run do { let answer := (do { return ((<- action) + _); } : option nat); return answer; }.' 'Cannot infer an instance of type "nat"'
  $ rejects 'Definition multiple (wrap : forall {A}, option A -> option A -> option A) : option nat := do { wrap (do<- { return 1; }) (do<- { return 2; }); }.' 'Only the last source argument may contain a do<- callback.'
  $ rejects 'Definition outside (wrap : (nat -> option nat) -> option nat) : option nat := do { return wrap (fun n => do<- { return n; }); }.' 'A do<- callback requires a wrapping application in statement position.'
  $ rejects 'Definition fixed (wrap : option nat -> option nat) : option nat := do { wrap (do<- { return 4; }); }.' 'A do<- wrapper must be polymorphic in the callback result.'
  $ rejects 'Definition misplaced (wrap : forall {A}, option A -> nat -> option A) : option nat := do { wrap (do<- { return 4; }) 5; }.' 'The do<- callback must be the last source argument.'
  $ rejects 'Definition dependentArgument (wrap : forall {A}, list A -> option A -> option A) : option nat := do { wrap nil (do<- { return 4; }); }.' 'An ordinary wrapper argument cannot depend on the do<- result type.'
  $ rejects 'Definition dependentInput (wrap : forall {A}, (A -> option A) -> option A) : option nat := do { wrap (fun _ => do<- { return 4; }); }.' 'A do<- callback parameter cannot depend on the wrapper result type.'
