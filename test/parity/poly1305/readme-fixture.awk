# SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
# SPDX-License-Identifier: MIT

$0 == "```" language { in_fence = 1; starts++; next }
$0 == "```" && in_fence { in_fence = 0; next }
in_fence { print }

END {
    if (starts != 1 || in_fence) {
        print "Expected one complete " language " code fence in README.md" > "/dev/stderr"
        exit 1
    }
}
