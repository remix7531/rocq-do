SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
SPDX-License-Identifier: MIT

  $ cat > Cost.v <<'EOF'
  > From Do Require Import Notation.
  > From ExtLib.Data.Monads Require Import OptionMonad.
  > From Ltac2 Require Import Ltac2.
  > Set Default Proof Mode "Classic".
  > Local Notation "'leaf'" := (ltac2:(Message.print (Message.of_string "VISIT"); exact (Some 0))) (at level 0, only parsing).
  > Local Notation "'before' inner" := (do { let result := (inner : option nat); let _ <- Some 1; return 2; })
  >   (at level 10, inner at level 0, only parsing).
  > Local Notation "'after' inner" := (do { let _ <- Some 1; let result := (inner : option nat); return 2; })
  >   (at level 10, inner at level 0, only parsing).
  > Ltac2 rec count_reads term :=
  >   let total := { contents := 0 } in
  >   Constr.Unsafe.iter (fun child => total.(contents) := Int.add (count_reads child) (total.(contents))) term;
  >   lazy_match! term with
  >   | @LocalState.snapshotAt _ _ _ _ _ _ => Int.add 1 (total.(contents))
  >   | _ => total.(contents)
  >   end.
  > EOF
  $ awk 'BEGIN {
  >   for (order = 0; order <= 1; order++) {
  >     expr = "leaf"
  >     position = order ? "after" : "before"
  >     for (i = 1; i <= 8; i++) {
  >       print "Goal True. ltac2:(Message.print (Message.of_string \"BEGIN " position " " i "\"); exact I). Qed."
  >       expr = position " (" expr ")"
  >       print "Definition " position i " : option nat := " expr "."
  >     }
  >   }
  >   for (count = 4; count <= 16; count += 4) {
  >     print "Definition cells" count " : option nat := do {"
  >     for (i = 1; i <= count; i++) print "let mut x" i " := 0;"
  >     print "return x1; }."
  >     print "Goal True. ltac2:(let t := eval unfold cells" count " in cells" count " in"
  >     print "  if Int.equal 1 (count_reads t) then exact I else Control.throw Assertion_failure). Qed."
  >   }
  > }' >> Cost.v
  $ rocq c -q -Q ../../theories Do Cost.v > output
  $ awk '/^BEGIN / { key = $0; groups++ } /^VISIT$/ { if (!visits[key]++) visited++ }
  > END { for (key in visits) if (visits[key] != 1) print key, visits[key]; if (visited != groups || groups != 16) print "Missing initializer visit" }' output
