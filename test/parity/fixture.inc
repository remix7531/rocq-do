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
 (deps (glob_files_rec ../../../theories/*.vo))
 (action
  (with-stdout-to Example.failed
   (pipe-outputs
    (with-stdin-from Example.v (run rocq repl -q -Q ../../../theories Do))
    (run awk -f %{dep:../../pinned-failures.awk})))))

(rule
 (alias runtest)
 (deps (alias runtest-rocq) ../../lean-toolchain)
 (action (run sh %{dep:../check-lean.sh} %{bin:lean} %{dep:Example.lean})))
