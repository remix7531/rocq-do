SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
SPDX-License-Identifier: MIT

  $ rejects () {
  >   printf '%s\n' 'Require Import Do.' "$1" > Rejected.v
  >   rocq c -q -Q ../../theories Do -Q ../../public '' Rejected.v > log 2>&1 && return 1
  >   grep -Fq "$2" log
  > }
  $ rejects 'Definition unbounded := do { for i in [0:] do { }; return 0; }.' 'Syntax error'
  $ rejects 'Definition unbounded := do { while true do { }; return 0; }.' 'reference while was not found'
  $ rejects 'Definition unbounded := do { repeat { }; return 0; }.' 'Syntax error'
