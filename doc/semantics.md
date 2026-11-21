<!-- SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
SPDX-License-Identifier: MIT -->

# Semantics

## Using the notation in Rocq

### Pure and monadic blocks

| Opening | Use it for | `return None;` at type `option (option nat)` |
|---|---|---|
| `Id.run do` | a pure declaration | `None` |
| `do` | an action in the surrounding monad | `Some None` |

ExtLib supplies `Monad` for sequencing and `MonadExc` for catching an error of a chosen type. A `finally` clause requires `ExceptionHandling.MonadFinally`.

[Monadic return tests](../test/parity/monad-returns), [Exception instances](../theories/Semantics/ExceptionHandling.v)

### Binds and returns

Each written `(<- action)` in an eager application runs once. An implicit index that refers to the result reuses that value.

A bare return on the right of a bind exits the enclosing block. A parenthesized operand has its own return target.

| Block | Lean | Rocq |
|---|---|---|
| `do { let x <- return 1; return x + 3; }` | `some 1` | `Some 1` |
| `do { let x := (<- (return 1)); return x + 3; }` | `some 4` | `Some 4` |

[Action occurrences](../test/parity/operand-occurrences/Algorithm.body), [Bare return](../test/parity/bind-return/BareOption.body), [Parenthesized return](../test/parity/bind-return/IndependentOption.body)

### Local names

- An immutable `let` exposes its initializer during elaboration.
- `have` introduces a local hypothesis. `this` refers to the most recent anonymous `have`.
- A mutable name belongs to its source binding and cannot be shadowed within the block.
- A simultaneous assignment such as `(x, y) := (y, x);` reads the tuple before either write.

[Transparent let](../test/parity/transparent-let/Algorithm.body), [Anonymous have](../test/parity/typed-locals/AnonymousHave.body), [Tuple assignment](../test/parity/mutable-patterns/ThreeAssignments.body)

### Instance search on mutable locals

In a pure block built from the native forms, instance search can use the value assigned to a mutable identifier. The native forms are:

- identifier lets, assignments and returns in straight-line code
- an ordinary conditional whose arms both return or both fall through
- a loop over a single collection with an identifier binder and a fallthrough body

These forms compose. A local assigned in a branch or loop becomes an abstract parameter at the join. An outer local that a loop does not touch stays available.

[Assignment](../test/parity/transparent-let/MutableValue.body), [Conditional join](../test/parity/transparent-let/UntouchedJoin.body), [Loop join](../test/parity/transparent-let/LoopTypes.body)

Any other statement sends the whole pure block to opaque cells, with no diagnostic. These statements all do this:

- a `break`
- an early return in one arm of a conditional
- a statement `match`
- a tuple assignment

Rocq then sees the state parameter for every mutable local of the block, including one assigned in straight-line code before the statement. Lean still sees the value. The same difference appears after a protected action or a forwarded callback.

| Checked example | Lean selects | Rocq selects |
|---|---|---|
| [A loop with a `break`, flag known to be true](../test/parity/transparent-let/FallbackTypes.body) | the instance for true | the generic instance |
| [A protected action, flag stays true](../test/parity/transparent-let/HandlerTypes.body) | the instance for true | the generic instance |
| [A replayed callback, flag stays true](../test/parity/transparent-let/CallbackTypes.body) | the instance for true | the generic instance |

When an instance depends on a value, bind it with an immutable `let` before the mutable declaration. Both hosts then select the specialized instance. Each example above checks this as well.

### Cleanup with `finally`

An instance of `MonadFinally` runs the body once and then runs cleanup once.

| Body | Cleanup receives | If cleanup succeeds | If cleanup fails |
|---|---|---|---|
| succeeds with `value` | `Some value` | the two results as a pair | the cleanup error |
| fails | `None` | the body error | the cleanup error |

The notation discards the cleanup result.

Instances cover ExtLib identity, sum, state, and the either, state and reader transformers. A state transformer passes the updated state to cleanup after success and the entry state after a base error. ExtLib's state transformer needs its monad instance enabled:

```coq
#[local] Existing Instance Monad_stateT.
```

[Transformer tests](../test/parity/transformer-cleanup/Algorithm.body)

### Catch

A bare or patterned catch uses `ExceptionHandling.DefaultException`.

| Monad | Default exception |
|---|---|
| either transformer | its outer exception type |
| state and reader transformers | inherited from the base monad |
| any other monad | an available `MonadExc` instance, or a default it declares itself when several error types are available |

A typed catch uses its annotation to select a `MonadExc` instance, including one lifted through an either transformer.

Mutable locals around a `try`:

- In the annotation of a typed catch, a mutable name denotes its value at try entry.
- Inside `catch` and `finally`, a mutable local holds its value at try entry.
- A handler's writes reach the code after the `try`.
- A cleanup's writes are discarded.

[Catch selection tests](../test/parity/catch-selection), [Locals in handler and cleanup](../test/parity/exceptions/Algorithm.body)

### Indexed list writes

The shared statement is `xs := set xs i value;`. Indices start at zero. An out-of-bounds write returns the original list.

| Host | Setup |
|---|---|
| Rocq | `From Do Require Import ListUpdate.` |
| Lean | `open List (set)` |

[Indexed writes in both provers](../test/parity/indexed-assignment/Algorithm.body)

### Ranges and zip

| Range | Last element |
|---|---|
| `[first:past]` | excludes `past` |
| `(first...=last)` | includes `last` |

- Bounds and strides use Rocq `nat`, including inside a block computing on binary naturals under `N_scope`. Convert a binary bound explicitly, for example with `N.to_nat`.
- Use a closed positive stride in shared stepped ranges. Lean checks positivity with `by decide`. Rocq also accepts `1 + n` for a runtime `n`.
- A zipped loop initializes the secondary collections in source order, then evaluates the primary collection. It stops at the shortest input.

[Range fixtures](../test/parity/stepped-range), [Effectful zip](../test/parity/zip-order)

### Recursion on tree height

The shared body can test `height = 0` and visit both children at `height - 1`. Each host supplies the termination argument.

| Host | Termination | Recursive call |
|---|---|---|
| Rocq | `Program Fixpoint` with measure `N.to_nat height` | a local `descend` notation carrying the decrease proof |
| Lean | `termination_by height` and `decreasing_by all_goals omega` | its own `descend` macro |

Rocq also needs a `Decidable` instance for the named condition.

[Shared traversal](../test/parity/tree-recursion/Algorithm.body), [Rocq declaration](../test/parity/tree-recursion/Example.v.in), [Lean declaration](../test/parity/tree-recursion/Example.lean.in)

### Proving properties

The executable definitions live under `Do.Semantics`. Import `From Do.Semantics Require Import Equations.` for rewrite lemmas about sequencing, assignment and finite loops.

| Lemma | What it states |
|---|---|
| `FiniteIteration.countFrom_fold` | a range loop whose body always falls through equals a `List.fold_left` |
| `ExceptionHandling.cleanup_before_loop_exit`, `ExceptionHandling.cleanup_after_return` | protected exits for the sum monad |
| `ExceptionHandling.finalize_eitherT_state` | the finalizer argument, final state and error precedence for arbitrary actions |
| `Equations.execute_loop_step` | the first iteration, its updated cells and the continuation selected by fallthrough, break or continue |

The sum fixture proves its specification and checks its kernel assumptions.

[Sum proof](../test/parity/sum/Example.v.in), [Cleanup equations](../theories/Semantics/ExceptionHandling.v), [Command equations](../theories/Semantics/Equations.v)

### Kernel audit and extraction

| Command | What it does |
|---|---|
| `dune build @check-kernel` | audits the notation, the equations, every parity fixture and the Rocq tests for axioms and unsafe declarations |
| `dune build @test/extraction/runtest-rocq` | in the development shell, extracts the list sum, `readLE` and Poly1305, compiles the OCaml output and runs the reference vectors |

The audit has one named exception: the proof construction test imports `Program` and with it three axioms of the standard library. Rocq extraction accepts the Gallina definitions that the notation produces.

[Extraction declarations](../test/extraction/Export.v), [Executable checks](../test/extraction/check_extraction.ml)

### Proof holes

- With `refine`, a hole in an action-bearing return becomes a proof goal.
- A witness indexed by `(<- action)` can be supplied as a function of the bound value.
- `Program` recognizes obligations in a direct pure `Id.run do { return e; }` operand.
- Rocq 9.2's Ltac2 pretyping interface does not mark a hole inside a monadic operand as a Program obligation. For a monadic block, place the hole in a native Gallina binding before the block:

  ```coq
  let witness : forall n, P n := _ in do { let n <- action; return exist _ n (witness n); }
  ```

[Proof construction tests](../test/rocq/Elaboration.v)

## Extending the notation in Rocq

### A new operator

An expression such as `return (2 <+> 3 * 4)%offsets;` uses the ordinary Gallina term grammar. Declare `<+>` as a left associative infix at level 50 in `offsets_scope`. Multiplication binds more tightly, and the scope delimiter makes the operator available inside the parentheses.

### A new statement

1. Also import `From Do.Syntax Require Import Blocks StatementOperands.`.
2. Declare the notation in the custom entry `do_statement` at level 200.
3. Parse the variable as an identifier and the continuation in `do_statements` at level 200.

The example uses `localAddress` for the assignment target and `readOperand` for its current value. Its `increment count by (<- step);` variant passes the amount through `withOperand`, so a failed action propagates before assignment.

[Compiled extension examples](../test/rocq/Extensions.v)
