<!-- SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
SPDX-License-Identifier: MIT -->

# Limitations

| Area | Limitation |
|---|---|
| [Notations around nested actions](#notations-around-nested-actions) | a Rocq notation can run an action twice or out of order |
| [Layout](#layout) | braces and semicolons are required, and two line breaks mean different things in Lean and Rocq |
| [Iteration](#iteration) | finite only |
| [Bind arrow](#bind-arrow) | ASCII `<-` only |
| [Local functions with implicit parameters](#local-functions-with-implicit-parameters) | no named implicit argument at the call |
| [Reserved words](#reserved-words) | importing the notation takes 13 keywords |
| [Long monadic blocks](#long-monadic-blocks) | elaboration time grows faster than the block |
| [Shared subset](#shared-subset) | expressions must make sense in both hosts |

## Notations around nested actions

Rocq parsing notations can erase, copy or reorder arguments before the frontend sees their nested actions.

| Written | Effect |
|---|---|
| `return dup (<- tick);` where `dup x` expands to `x + x` | can run `tick` twice |
| `let n <- tick; return dup n;` | runs `tick` once |

For an operator that changes argument order, bind each action in source order before using the operator.

## Layout

Shared blocks require braces and semicolons.

With Lean 4.35.0, keep a valued return and the start of its operand on one line.

```
do {
  return
    (<- tick);
}
```

| Host | Reading of the block above |
|---|---|
| Lean | returns unit and skips `tick` |
| Rocq | treats the indented expression as the return operand and runs `tick` |

After a pattern fallback, start the next statement on a fresh line aligned with the original binding. In `let (some _) := input | return u; tick;`, Lean treats `tick` as part of the fallback. Rocq treats it as the continuation.

[Layout examples and results in both hosts](../test/parity/layout)

## Iteration

Iteration must be finite. Open-ended ranges, `while` and `repeat` are unsupported.

## Bind arrow

Write the bind arrow as ASCII `<-`. The Lean arrow `←` is a lexer error in Rocq.

## Local functions with implicit parameters

Rocq 9.2 rejects a named implicit argument at a notation-bound local name.

| Call | Result |
|---|---|
| `identity (T := Count) 1` | rejected by Rocq 9.2 |
| `identity (1 : Count)` | accepted, for a local function declared with a dependent implicit parameter |
| `identity Count 1` | accepted in both hosts, after declaring `let identity (T : Type) (x : T) : T := x;` |

[Local function fixture](../test/parity/local-declarations/ImplicitFunction.body)

## Reserved words

Importing `Do.Notation` reserves the words below. None of them can then name a definition or a variable.

| Kind | Words |
|---|---|
| Statement keywords | `have`, `unless`, `break`, `continue`, `catch`, `try` |
| Helper keywords | `withOperand`, `conditionValue`, `declareLocal`, `ownedMutable`, `freshSourceName`, `capturedControl`, `exhaustive` |
| Still available as definition names | `do`, `run`, `this`, `set`, `mut`, `finally` |

`Id.run` becomes a single token, so a module of your own named `Id` cannot expose a `run` member.

A file that loads the theory with `From Do Require Notation.` and does not import it keeps every one of these names.

[Reserved word checks](../test/rocq/errors.t)

## Long monadic blocks

Elaborating a monadic block costs more per statement as the block grows, because each statement pays for the statements after it. Split a long monadic block into helper actions.

Time of `rocq c` with Rocq 9.2.0 on the development machine, for a block of assignments to one `let mut` local:

| Assignments | `do` | `Id.run do` |
|---|---|---|
| 25 | about 0.5 s | |
| 50 | about 0.8 s | |
| 100 | about 1.9 s | |
| 200 | about 8 s | about 1.5 s |

## Shared subset

Expressions and helper names must make sense in both hosts. Lean metaprogramming, debugger statements and verification syntax are outside the shared subset.

[Shared syntax coverage](../test/parity/Coverage.md)
