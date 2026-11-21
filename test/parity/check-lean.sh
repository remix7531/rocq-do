#!/bin/sh
# SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
# SPDX-License-Identifier: MIT

set -eu
lean=${1:?expected the Lean compiler}
source=${2:?expected a Lean source file}

status=0
output=$("$lean" "$source" 2>&1) || status=$?
if [ -n "$output" ]; then
  printf '%s\n' "$output" >&2
fi
if [ "$status" -ne 0 ]; then
  exit "$status"
fi

# Lean only warns about sorry and exits 0, so an unproved statement would
# pass. The fixtures trip unrelated linters, which rules out warningAsError.
case $output in
*'declaration uses `sorry`'*)
  echo "$source uses sorry" >&2
  exit 1
  ;;
esac
