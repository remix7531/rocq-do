(lang dune 3.23)
; SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
; SPDX-License-Identifier: MIT

(using rocq 0.13)
(name rocq-do)
(generate_opam_files true)
(source (github remix7531/rocq-do))
(authors "remix7531 <remix7531@mailbox.org>")
(maintainers "remix7531 <remix7531@mailbox.org>")
(license MIT)

(package
 (name rocq-do)
 (synopsis "Finite do notation for Rocq")
 (description "The supported Rocq do blocks are source-compatible with Lean 4. They provide mutable locals, finite loops and monadic control flow.")
 (depends
  (rocq-core (and (>= 9.2.0) (< 9.3~)))
  (rocq-stdlib (>= 9.1.0))
  (coq-ext-lib (>= 0.13.2))))
