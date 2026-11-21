SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
SPDX-License-Identifier: MIT

  $ mkdir package consumer
  $ cp ../../../dune-project ../../../rocq-do.opam ../../../rocq-do.opam.template package/
  $ cp -RL ../../../theories ../../../public package/
  $ (cd package && dune build --root . @install && dune install --root . --prefix "$PWD/../prefix")
  $ cp Example.v consumer/
  $ (cd consumer && ROCQPATH="$PWD/../prefix/lib/coq/user-contrib:$ROCQPATH" rocq compile -q Example.v)
  Closed under the global context
  $ sh ../../consumer/check.sh "$PWD/prefix/lib/coq/user-contrib"
