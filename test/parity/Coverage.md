<!-- SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
SPDX-License-Identifier: MIT -->

# Shared programming notation

The parser names below come from the pinned Lean release. A fixture name identifies a shared source body compiled by both provers under `dune runtest`. [Lean 4.35.0 do parser](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Parser/Do.lean)

| Lean parser | Shared form exercised | Fixture |
| --- | --- | --- |
| `doSeqBracketed` | Braces and semicolons, including `Id.run do` in a declaration | [Sum](sum/Algorithm.body) |
| `doLet`, `doReassign` | Immutable and mutable identifier bindings, type annotations and reassignment | [Grid search](grid-search/Algorithm.body), [Elevation](elevation/Algorithm.body) |
| `doLetArrow`, `doReassignArrow`, `doHave` | Typed immutable and mutable action bindings, typed reassignment, identity binds and the `this` name introduced by anonymous `have` | [Typed bindings](typed-locals/Algorithm.body), [Identity binds](typed-locals/IdentityBind.body), [Anonymous have](typed-locals/AnonymousHave.body) |
| `doLet`, `doLetArrow`, `doReassign`, `doReassignArrow` | Mutable constructor and tuple fields and simultaneous assignment. All target values come from the same right side | [Mutable patterns](mutable-patterns/Algorithm.body), [Constructor fields](mutable-patterns/MixedConstructor.body), [Three-way rotation](mutable-patterns/ThreeAssignments.body) |
| `doReassign`, `nestedAction` | Indexed list writes with an effectful index and value, including failed actions and out-of-bounds updates | [Indexed assignment](indexed-assignment/Algorithm.body) |
| `doHave` | Typed local value declaration | [Elevation](elevation/Algorithm.body) |
| `doLet`, `doLetElse`, `doLetRec` | Pair destructuring, a parenthesized pattern with a `return` fallback, a function with grouped typed parameters and a structurally recursive function with one typed parameter | [Local declarations](local-declarations/Algorithm.body) |
| `doLetRec`, `doLetElse` | Constructor equations, two mutually recursive local functions, a captured mutable local and unparenthesized constructor bindings with zero or one field and a fallback | [Recursive clauses](recursive-clauses/Algorithm.body) |
| `doLet`, `doLetRec`, `doMatch` | An inferred local function result, overlapping structural equations and a list recursion through a statement match | [Inferred function](local-declarations/InferredFunction.body), [Overlapping clauses](recursive-clauses/OverlappingRecursive.body), [List recursion](structural-match/Algorithm.body) |
| `doIf`, `doLet` | A tree traversal with a zero-height test and two recursive calls on a smaller height, using a well-founded declaration in each host | [Tree recursion](tree-recursion/Algorithm.body) |
| `doIf`, `doUnless` | Boolean tests, `else if`, optional `else`, pure `if let` constructor patterns with and without `else`, and `unless` | [Grid search](grid-search/Algorithm.body), [Elevation](elevation/Algorithm.body) |
| `doIfLetBind` | `if let` with an action result from `<-` | [Monadic sequencing](monad/Algorithm.body) |
| `doMatch` | A single scrutinee and two constructor arms with braced bodies | [Elevation](elevation/Algorithm.body) |
| `doIf`, `doMatch` | A condition proof used in each branch, a match on two scrutinees and a dependent match returning different types in its arms | [Dependent branches](dependent-branches/Algorithm.body) |
| `doMatch` | A named discriminant, multiple scrutinees, grouped alternatives, an explicit motive and both values of the dependent flag | [Match forms](structural-match/ReviewedForms.body) |
| `doFor` | Half-open natural number ranges and nested loops | [Sum](sum/Algorithm.body), [Grid search](grid-search/Algorithm.body) |
| `doFor` | Iterating over a list of readings | [Elevation](elevation/Algorithm.body) |
| `doFor` | A stepped range zipped with a list until the shorter input ends, and a list membership binder | [Weighted samples](weighted-samples/Algorithm.body) |
| `doFor` | Positive strides and empty ranges. Secondary collections initialize in source order before the primary collection. The loop stops at the shortest input | [Stepped range](stepped-range/Algorithm.body), [Both producers fail](zip-order/Algorithm.body), [Four collections](zip-order/FourCollections.body), [Membership proof](zip-order/MemberZip.body) |
| `doFor` | An inclusive bounded range and irrefutable pair and constructor patterns over list literals | [Closed range and loop patterns](stepped-range/ClosedAndPatterns.body) |
| `doReturn`, `doBreak`, `doContinue` | A result from inside two loops, an inner loop exit and a skipped iteration | [Grid search](grid-search/Algorithm.body) |
| `doNested`, `doReturn` | A standalone braced block can update enclosing locals or return from its function. An independent `Id.run do` inside it uses a bare unit return | [Local declarations](local-declarations/Algorithm.body) |
| `doLetArrow`, `doReassignArrow`, `doExpr` | `<-` bindings, mutable action assignments, standalone and final actions, and a parenthesized `do` action on the right of `<-` | [Monadic sequencing](monad/Algorithm.body) |
| `doLetArrow`, `doReturn` | A successful optional result before or after a bind, an early return from a loop, and a failed bind | [Monadic returns](monad-returns/Algorithm.body) |
| `doLetArrow`, `nestedAction`, `doReturn` | A return in a bare bind operand exits the surrounding block. Parentheses around the returning computation give it an independent target | [Conditional bind](bind-return/Algorithm.body), [Nested return](bind-return/NestedReturn.body), [Independent action](bind-return/Independent.body) |
| `nestedAction`, `doReturn` | One binding runs an independent block whose call argument is an action. A second binding pairs an action result with another independent block | [Nested actions](nested-actions/Algorithm.body) |
| `nestedAction` | Actions in initializers, reassignment, conditions, a range bound, a collection with a membership proof, calls, binds and return arguments. Traces check effect order and failure. Named conditions and membership proofs keep their original values across reassignment | [Statement operands](statement-operands/Algorithm.body) |
| `nestedAction` | Each written action executes once, including when its result appears in an inferred index. Named conditions and membership proofs can use a producer nested inside another producer | [Inferred indices](operand-occurrences/Algorithm.body), [Proof operands](proof-operands/Algorithm.body) |
| `doLetArrow` | Pair destructuring, an empty list pattern and constructor patterns with an early `return` on mismatch, including an unparenthesized constructor with two fields. Failure of the action propagates separately | [Pattern bindings](pattern-bindings/Algorithm.body) |
| `doLetElse`, `doLetArrow` | Literal and nested constructor patterns test the full value. A fallback can return unit, run an action or enter a block | [Literal pattern](pattern-bindings/Literal.body), [Nested fields](pattern-bindings/NestedFields.body), [Unit fallback](fallback-bind-unit/Algorithm.body), [Action fallback](mutable-patterns/ActionFallback.body), [Block fallback](mutable-patterns/Algorithm.body) |
| `doTry` | `try`, a named `catch` binder and `finally`. Traces cover early return, handler and cleanup errors, and a failure after the protected region | [Exceptions](exceptions/Algorithm.body) |
| `doCatchMatch` | Constructor patterns in a handler, explicit rethrow of an unmatched exception, and cleanup on each path | [Catch patterns](catch-patterns/Algorithm.body) |
| `doTry`, `doBreak`, `doContinue` | Break and continue through cleanup. Typed catches select a layer from the try entry values. Finalization covers state rollback, error precedence and a discarded terminal value | [Protected jumps](try-in-loop/Algorithm.body), [Typed catch](catch-selection/Algorithm.body), [State rollback](transformer-cleanup/Algorithm.body), [Cleanup result](exceptions/DiscardCleanupValue.body) |
| `doForward` | Wrappers replay callbacks, accept eager arguments and permit a trailing inferred dictionary. The checks cover producer failure, wrapper failure before callback entry, and mutable values read when the callback runs. The callback must be the last written argument and the wrapper must remain polymorphic in its result | [Forwarding](forwarding/Algorithm.body), [eager wrapper](forwarding/EagerWrapper.body), [mutable input](forwarding/EagerMutable.body) |
| `termUnless`, `termFor`, `termTry`, `termReturn` | Implicit blocks used as arguments. The fixture checks a finite loop, a skipped effect, a caught error and both bare and valued returns | [Implicit blocks](implicit/Algorithm.body) |

- Each local `let rec` function takes one structural argument. A condition may use a Boolean or a decidable proposition. A named condition also provides a proof about its value when the test ran.
- Bare `do` uses the enclosing monad. `Id.run do` returns its pure value. The choice applies from the first statement and is independent of later binds. [Monadic returns](monad-returns)
- Shared operands support eager positional applications and casts around values. Use an explicit `let value <- action;` in the selected branch for an action under a conditional or a function binder.
- A block expecting unit may fall through after an assignment, branch, loop or bind. [Fallthrough cases](unit-fallthrough)
- ExtLib identity, state, sum and the either, reader and state transformers have cleanup instances. Untyped catch uses the default error class. Typed catch selects the requested error type. [Catch selection](catch-selection), [Transformer cleanup](transformer-cleanup)
