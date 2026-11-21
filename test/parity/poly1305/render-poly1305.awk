# SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
# SPDX-License-Identifier: MIT

FILENAME != ARGV[3] {
    body[FILENAME] = body[FILENAME] $0 ORS
    next
}

$0 == "@README_BEGIN@" { in_example = 1; starts++; next }
$0 == "@README_END@" { in_example = 0; ends++; next }

{
    source = $0 ORS
    if ($0 == "@READ_LE@" || $0 == "@POLY1305@") {
        source = body[$0 == "@READ_LE@" ? ARGV[1] : ARGV[2]]
        uses[$0]++
    }
    printf "%s", source
    if (in_example) printf "%s", source > example
}

END {
    if (in_example || starts != 1 || ends != 1 || uses["@READ_LE@"] != 1 || uses["@POLY1305@"] != 1) {
        print "Expected one documented example containing readLE and poly1305" > "/dev/stderr"
        exit 1
    }
}
