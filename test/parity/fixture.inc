; SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
; SPDX-License-Identifier: MIT

(rule
 (target Example.lean)
 (action
  (with-stdout-to %{target}
   (run awk -f %{dep:../wrap-fixture.awk} %{dep:Algorithm.body} %{dep:Example.lean.in}))))

(rule
 (target Example.v)
 (action
  (with-stdout-to %{target}
   (run awk -f %{dep:../wrap-fixture.awk} %{dep:Algorithm.body} %{dep:Example.v.in}))))

(alias
 (name runtest-rocq)
 (deps Example.vo))

(rule
 (alias runtest)
 (deps (alias runtest-rocq) ../../lean-toolchain)
 (action (run %{bin:lean} %{dep:Example.lean})))
