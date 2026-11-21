SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
SPDX-License-Identifier: MIT

  $ mkdir 'package source' consumer
  $ cp ../../../dune-project ../../../rocq-do.opam ../../../rocq-do.opam.template 'package source/'
  $ cp -RL ../../../theories 'package source/'
  $ (cd 'package source' && dune build --root . @install && dune install --root . --prefix "$PWD/../installed prefix")
  $ cp Example.v consumer/
  $ (cd consumer && ROCQPATH="$PWD/../installed prefix/lib/coq/user-contrib:$ROCQPATH" rocq compile -q Example.v)
  Closed under the global context
  $ installed="$PWD/installed prefix/lib/coq/user-contrib"
  $ sh ../../consumer/check.sh "$installed"

  $ work=$(mktemp -d "${TMPDIR:-/tmp}/rocq-do-incremental.XXXXXXXX")
  $ trap 'rm -rf "$work"' EXIT
  $ ln -s "$installed" "$work/user-contrib"
  $ cp ../../consumer/Consumer.v "$work"
  $ cp ../../consumer/dune.in "$work/dune"
  $ cp ../../consumer/dune-project.in "$work/dune-project"
  $ export ROCQPATH="$work/user-contrib:$ROCQPATH"
  $ (cd "$work" && dune build --root . Consumer.vo)
  $ (cd "$installed" && printf '%s\n' 'Definition set {A} (values : list A) (index : nat) (value : A) := values.' > Do/ListUpdate.v && rocq compile -q -Q Do Do Do/ListUpdate.v)
  $ (cd "$work" && dune build --root . Consumer.vo > changed.log 2>&1)
  [1]
  $ grep -Fq 'set (1 :: nil) 0 2' "$work/changed.log"
