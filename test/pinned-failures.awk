# SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
# SPDX-License-Identifier: MIT

# Reads a toplevel transcript with both output streams merged and prints, on
# one line each, every message reported by Fail without its hypotheses. A
# prompt opens the line that follows each command, so it also closes the
# message before it. The hypotheses carry generated names, and the rest of
# the message says why the command was rejected.

function finish(    i, hypotheses, quoted, sentence) {
    if (!collecting) return
    collecting = 0
    hypotheses = 0
    quoted = 0
    sentence = ""
    for (i = 1; i <= count; i++) {
        if (lines[i] == "In environment") { hypotheses = 1; continue }
        if (hypotheses && (lines[i] ~ /^ / || lines[i] ~ /^[A-Za-z_][A-Za-z_0-9']* :=?( |$)/)) continue
        hypotheses = 0
        # These two messages quote the whole elaborated term.
        if (lines[i] == "Recursive definition is:") break
        if (quoted && lines[i] ~ /^ /) continue
        quoted = lines[i] == "The following term contains unresolved implicit arguments:"
        if (lines[i] ~ /(^| )environment:$/) hypotheses = 1
        gsub(/^ +| +$/, "", lines[i])
        if (lines[i] != "") sentence = sentence (sentence == "" ? "" : " ") lines[i]
    }
    if (sentence == "") {
        print "Empty Fail message" > "/dev/stderr"
        broken = 1
    }
    print sentence
}

{
    if (sub(/^([A-Za-z_][A-Za-z_0-9']* < )+/, "")) finish()
    if ($0 == "The command has indeed failed with message:") {
        finish()
        collecting = 1
        count = 0
        next
    }
    if (collecting) lines[++count] = $0
}

END {
    finish()
    exit broken
}
