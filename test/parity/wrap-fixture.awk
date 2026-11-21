# SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
# SPDX-License-Identifier: MIT

FILENAME == ARGV[1] {
    snippet = snippet $0 ORS
    next
}

$0 == "@BODY@" || $0 == "@DECLARATION@" {
    substitutions++
    printf "%s", snippet
    next
}

{ print }

END {
    if (snippet == "" || substitutions != 1) {
        print "Expected a nonempty snippet and a single placeholder in the host wrapper" > "/dev/stderr"
        exit 1
    }
}
