#!/bin/sh
# SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
# SPDX-License-Identifier: MIT

set -eu
# The glob below expands in collation order, which differs between a user
# locale and a build sandbox.
export LC_ALL=C
for messages in rocq/*.failed parity/*/*.failed; do
  if [ ! -e "$messages" ]; then
    echo "No Fail transcript matches $messages" >&2
    exit 1
  fi
  if [ -s "$messages" ]; then
    printf '== %s\n' "${messages%.failed}.v"
    cat "$messages"
  fi
done
