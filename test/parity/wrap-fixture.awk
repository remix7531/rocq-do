# SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
# SPDX-License-Identifier: MIT

BEGIN {
    for (i = 1; i < ARGC - 1; i++) {
        name = ARGV[i]
        sub(/^.*\//, "", name)
        sub(/\.body$/, "", name)
        marker = name == "Algorithm" ? "@BODY@" : "@" name "@"
        expected[marker] = ARGV[i]
        markers[ARGV[i]] = marker
    }
}

FILENAME in markers {
    body[markers[FILENAME]] = body[markers[FILENAME]] $0 ORS
    next
}

$0 in expected {
    uses[$0]++
    printf "%s", body[$0]
    next
}

{ print }

END {
    for (marker in expected) {
        if (body[marker] == "" || uses[marker] != 1) {
            print "Expected nonempty " expected[marker] " and one " marker " in " ARGV[ARGC-1] > "/dev/stderr"
            exit 1
        }
    }
}
