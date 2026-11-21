#!/bin/sh
# SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
# SPDX-License-Identifier: MIT

set -eu
sources=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
ROCQ_DO_USER_CONTRIB=$(CDPATH= cd -- "${1:?expected the installed user-contrib directory}" && pwd)
export ROCQ_DO_USER_CONTRIB
export ROCQPATH="$ROCQ_DO_USER_CONTRIB${ROCQPATH:+:$ROCQPATH}"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/plain" "$work/dune"
cp "$sources/Consumer.v" "$work/plain/"
cp "$sources/Consumer.v" "$work/dune/"
cp "$sources/dune.in" "$work/dune/dune"
cp "$sources/dune-project.in" "$work/dune/dune-project"
(cd "$work/plain" && rocq compile -q Consumer.v)
(cd "$work/dune" && dune build --root . Consumer.vo)
