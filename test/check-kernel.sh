#!/bin/sh
# SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
# SPDX-License-Identifier: MIT

set -eu
report=$(mktemp)
trap 'rm -f "$report"' EXIT

# DoTests.Elaboration imports Stdlib.Program to test Program obligations.
# That library declares these axioms, and the checker lists every axiom in
# the modules it loads, so this module is audited against exactly this list.
program_module=DoTests.Elaboration
program_axioms='Stdlib.Logic.Eqdep.Eq_rect_eq.eq_rect_eq
Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep
Stdlib.Logic.ProofIrrelevance.proof_irrelevance'

modules="Do.Notation Do.ListUpdate Do.Semantics.Equations"
set -- -Q ../theories Do

add_theory() {
  directory=$1
  theory=$(awk '/\(rocq\.theory/ { declared = 1 } declared && /\(name / { gsub(/[()]/, ""); print $2; exit }' "$directory/dune")
  if [ -z "$theory" ]; then
    echo "No rocq.theory name in $directory/dune" >&2
    exit 1
  fi
  for object in "$directory"/*.vo; do
    if [ ! -e "$object" ]; then
      echo "No compiled module in $directory" >&2
      exit 1
    fi
    module="$theory.$(basename "$object" .vo)"
    if [ "$module" != "$program_module" ]; then
      modules="$modules $module"
    fi
  done
}

add_theory rocq
set -- "$@" -Q rocq "$theory"
for fixture in parity/*/dune; do
  add_theory "$(dirname "$fixture")"
  set -- "$@" -Q "$directory" "$theory"
done

audit() {
  expected=$1
  shift
  if ! rocq check -silent -o "$@" > "$report" 2>&1; then
    cat "$report" >&2
    exit 1
  fi
  axioms=$(awk '/^\* Axioms: <none>$/ { exit }
    /^\* Axioms:$/ { listed = 1; next }
    listed && /^ *$/ { exit }
    listed { gsub(/^ +| +$/, ""); print }' "$report" | sort)
  if ! grep -q '^\* Axioms:' "$report"; then
    cat "$report" >&2
    exit 1
  fi
  if [ "$axioms" != "$expected" ]; then
    cat "$report" >&2
    exit 1
  fi
  for heading in 'Constants/Inductives relying on type-in-type' \
    'Constants/Inductives relying on unsafe (co)fixpoints' 'Inductives whose positivity is assumed'
  do
    if ! grep -Fxq "* $heading: <none>" "$report"; then
      cat "$report" >&2
      exit 1
    fi
  done
}

# shellcheck disable=SC2086
audit '' "$@" $modules
audit "$program_axioms" "$@" "$program_module"
