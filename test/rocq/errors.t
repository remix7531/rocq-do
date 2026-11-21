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
