<!-- SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
SPDX-License-Identifier: MIT -->

# Shared programming notation

The parser names below come from the pinned Lean release. A fixture name identifies a shared source body compiled by both provers under `dune runtest`. [Lean 4.35.0 do parser](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Parser/Do.lean)

| Lean parser | Shared form exercised | Fixture |
| --- | --- | --- |
| `doSeqBracketed`, `do` | Braces and semicolons, including `Id.run do` in a declaration | [Sum](sum/Algorithm.body) |
| `doLet`, `doReassign` | Immutable and mutable identifier bindings, type annotations and reassignment | [Grid search](grid-search/Algorithm.body), [Elevation](elevation/Algorithm.body) |
| `doReassign`, `nestedAction` | Indexed list writes with an effectful index and value, including failed actions and out-of-bounds updates | [Indexed assignment](indexed-assignment/Algorithm.body) |
| `doHave` | Typed local value declaration | [Elevation](elevation/Algorithm.body) |
| `doLet`, `doLetElse`, `doLetRec` | Pair destructuring, a parenthesized pattern with a `return` fallback, a function with grouped typed parameters and a structurally recursive function with one typed parameter | [Local declarations](local-declarations/Algorithm.body) |
| `doLetRec`, `doLetElse` | Constructor equations, two mutually recursive local functions, a captured mutable local and unparenthesized constructor bindings with zero or one field and a fallback | [Recursive clauses](recursive-clauses/Algorithm.body) |
| `doIf`, `doLet` | A tree traversal with a zero-height test and two recursive calls on a smaller height, using a well-founded declaration in each host | [Tree recursion](tree-recursion/Algorithm.body) |
| `doIf`, `doUnless` | Boolean tests, `else if`, optional `else`, pure `if let` constructor patterns with and without `else`, and `unless` | [Grid search](grid-search/Algorithm.body), [Elevation](elevation/Algorithm.body) |
| `doIf` | `if let` with an action result from `<-` | [Monadic sequencing](monad/Algorithm.body) |
| `doMatch` | A single scrutinee and two constructor arms with braced bodies | [Elevation](elevation/Algorithm.body) |
| `doIf`, `doMatch` | A condition proof used in each branch, a match on two scrutinees and a dependent match returning different types in its arms | [Dependent branches](dependent-branches/Algorithm.body) |
| `doFor` | Half-open natural number ranges and nested loops | [Sum](sum/Algorithm.body), [Grid search](grid-search/Algorithm.body) |
| `doFor` | Iterating over a list of readings | [Elevation](elevation/Algorithm.body) |
| `doFor` | A stepped range zipped with a list until the shorter input ends, and a list membership binder | [Weighted samples](weighted-samples/Algorithm.body) |
| `doReturn`, `doBreak`, `doContinue` | A result from inside two loops, an inner loop exit and a skipped iteration | [Grid search](grid-search/Algorithm.body) |
| `doNested`, `doReturn` | A standalone braced block can update enclosing locals or return from its function. A bare `return` supplies unit | [Local declarations](local-declarations/Algorithm.body) |
| `doLetArrow`, `doReassignArrow`, `doExpr` | `<-` bindings, mutable action assignments, standalone and final actions, and a parenthesized `do` action on the right of `<-` | [Monadic sequencing](monad/Algorithm.body) |
| `doLetArrow`, `doReturn` | A successful optional result before or after a bind, an early return from a loop, and a failed bind | [Monadic returns](monad-returns/Algorithm.body) |
| `nestedAction`, `doReturn` | An independent inner block returns the result of a call with an action argument. The outer block can keep the inner failure as a value and continue | [Nested actions](nested-actions/Algorithm.body) |
| `nestedAction` | Actions in initializers, reassignment, conditions, a range bound, a collection with a membership proof, calls, binds and return arguments. Traces check effect order and failure. Named conditions and membership proofs keep their original values across reassignment | [Statement operands](statement-operands/Algorithm.body) |
| `doLetArrow` | Pair destructuring, an empty list pattern and constructor patterns with an early `return` on mismatch, including an unparenthesized constructor with two fields. Failure of the action propagates separately | [Pattern bindings](pattern-bindings/Algorithm.body) |
| `doTry` | `try`, a named `catch` binder and `finally`. Traces cover early return, handler and cleanup errors, and a failure after the protected region | [Exceptions](exceptions/Algorithm.body) |
| `doCatchMatch` | Constructor patterns in a handler, explicit rethrow of an unmatched exception, and cleanup on each path | [Catch patterns](catch-patterns/Algorithm.body) |
| `doForward` | A wrapper replays its `do<-` argument and a second wrapper calls a two-parameter callback with different arguments. The checks distinguish local state, effect order and early return | [Forwarding](forwarding/Algorithm.body) |
| `termUnless`, `termFor`, `termTry`, `termReturn` | Implicit blocks used as arguments. The fixture checks a finite loop, a skipped effect, a caught error and both bare and valued returns | [Implicit blocks](implicit/Algorithm.body) |

- Each local `let rec` function takes one structural argument. Named conditions accept booleans or decidable propositions. Their proofs refer to the state when the test ran. A dependent match takes one immutable scrutinee and two exhaustive arms.
- When Rocq elaborates a bind, returns throughout that block are monadic, including returns in earlier branches. In an effect-free Rocq block, a return that already fits the declared result type is pure. For a result of type `option (option nat)`, `return None;` gives `None` in that case. Annotating the operand as `return (None : option nat);` gives `Some None`.
- Nested actions run left to right in the elaborated Gallina application. Shared syntax supports positional arguments and casts around values.
- `ExceptionHandling.MonadFinally` supplies cleanup for `sum E` and `state S` and lifts it through `eitherT`. The exceptions fixture checks that cleanup runs when the lower layer raises an error.
