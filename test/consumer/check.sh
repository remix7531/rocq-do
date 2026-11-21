#!/bin/sh
# SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
# SPDX-License-Identifier: MIT

set -eu
sources=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
installed=$(CDPATH= cd -- "${1:?expected the installed user-contrib directory}" && pwd)
test -r "$installed/Do/Notation.v"
grep -Fxq 'FDo.Notation' "$installed/Do/Notation.glob"
test ! -e "$installed/Do.vo"
work=$(mktemp -d "${TMPDIR:-/tmp}/rocq-do-consumer.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir "$work/plain" "$work/dune"
cp "$sources/Consumer.v" "$work/plain/"
cp "$sources/Do.v" "$work/plain/"
cp "$sources/Consumer.v" "$work/dune/"
cp "$sources/dune.in" "$work/dune/dune"
cp "$sources/dune-project.in" "$work/dune/dune-project"
(
  cd "$work/plain"
  export ROCQPATH="$installed${ROCQPATH:+:$ROCQPATH}"
  rocq compile -q Do.v
  rocq compile -q Consumer.v
  printf '%s\n' 'Require Import Do.' 'Example own_module : consumer_value = 42 := eq_refl.' > OwnName.v
  rocq compile -q OwnName.v
)
# Dune splits escaped spaces in the dependency paths written by rocq dep.
ln -s "$installed" "$work/user-contrib"
(cd "$work/dune" && ROCQPATH="$work/user-contrib${ROCQPATH:+:$ROCQPATH}" dune build --root . Consumer.vo)
