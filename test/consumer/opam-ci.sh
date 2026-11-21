#!/bin/sh
# SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
# SPDX-License-Identifier: MIT

set -eu
stdlib=${1:?expected the Stdlib version}
if command -v lean; then
  echo "The opam installation test requires a switch without Lean." >&2
  exit 1
fi
cp -R /source /tmp/package
cd /tmp/package
snapshot=8f7af33e85f18c3a765421b1c09a8e92e4282664
curl -fsSL "https://github.com/rocq-prover/opam/archive/$snapshot.tar.gz" -o /tmp/rocq-repository.tgz
tar -C /tmp -xzf /tmp/rocq-repository.tgz
opam repository set-url rocq-released "/tmp/opam-$snapshot/released"
opam pin add --yes --no-action dune 3.23.1
opam pin add --yes --no-action rocq-stdlib "$stdlib"
opam install --yes --with-test .
test "$(opam var rocq-stdlib:version)" = "$stdlib"
opam exec -- sh test/consumer/check.sh "$(opam var lib)/coq/user-contrib"
