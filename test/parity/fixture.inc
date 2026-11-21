; SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
; SPDX-License-Identifier: MIT

(rule
 (target Example.lean)
 (deps (:bodies (glob_files *.body)))
 (action
  (with-stdout-to %{target}
   (run awk -f %{dep:../wrap-fixture.awk} %{bodies} %{dep:Example.lean.in}))))

(rule
 (target Example.v)
 (deps (:bodies (glob_files *.body)))
 (action
  (with-stdout-to %{target}
   (run awk -f %{dep:../wrap-fixture.awk} %{bodies} %{dep:Example.v.in}))))

(alias
 (name runtest-rocq)
 (deps Example.vo))

(rule
 (alias runtest)
 (deps (alias runtest-rocq) ../../lean-toolchain)
 (action (run sh %{dep:../check-lean.sh} %{bin:lean} %{dep:Example.lean})))
