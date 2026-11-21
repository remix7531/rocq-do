<!-- SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
SPDX-License-Identifier: MIT -->

# rocq-do

`rocq-do` lets [Lean](https://lean-lang.org/) and [Rocq](https://rocq-prover.org/) share the body of an algorithm written with `do` or `Id.run do`. Each prover supplies its own declaration, imports, and proofs. A pure Rocq function returns an ordinary Gallina value. See the [Lean language reference for `do` notation](https://lean-lang.org/doc/reference/latest/Functors___-Monads-and--do--Notation/Syntax/).

> [!WARNING]
> **Help wanted on custom notation in Rocq.** We would like to derive the notation from an abstract syntax tree and give it meaning in Gallina. Then we could focus on feature parity with Lean 4 by porting its extensible `do` elaborator for blocks such as `Id.run do`, and its `Std.Do` weakest precondition rules for proofs. [Lean elaborator](https://github.com/leanprover/lean4/tree/v4.35.0/src/Lean/Elab/Do), [Std.Do](https://github.com/leanprover/lean4/blob/v4.35.0/src/Std/Do.lean)

## Example

Poly1305 authenticates a message in blocks of up to 16 bytes. `readLE` decodes each block in little-endian order and sets the bit just above its last byte. It reads the two halves of the key without padding. Both implementations update the accumulator modulo `2^130 - 5` using arbitrary-precision natural numbers, `Nat` in Lean and `N` in Rocq. Both produce the RFC test tag `a8061dc1305136c6c22b8baf0c0127a9`. [Executable example](test/parity/poly1305), [RFC 8439 test vector](https://www.rfc-editor.org/rfc/rfc8439.html#section-2.5.2)

<table><tr><td valign="top">

**Lean**

```lean4
def readLE (data : Bytes) (padded : Bool) : Nat := Id.run do {
  let mut value := 0;
  let mut place := 1;
  for i in [0:byteCount data] do {
    value := value + place * byteAt data i;
    place := place * 256;
  };
  return if padded then value + place else value;
}

def poly1305 (key : Key) (msg : Bytes) : Bytes := Id.run do {
  let raw := keyBytes key;
  let r := clamp (readLE (take 16 raw) false);
  let s := readLE (drop 16 raw) false;
  let mut acc := 0;
  let mut rest := msg;
  for _ in [0:blocks16 msg] do {
    let n := readLE (take 16 rest) true;
    acc := reduce1305 ((acc + n) * r);
    rest := drop 16 rest;
  };
  return tagBytes (acc + s);
}
```

</td><td valign="top">

**Rocq**

```coq
Definition readLE (data : Bytes) (padded : bool) : N := Id.run do {
  let mut value := 0;
  let mut place := 1;
  for i in [0:byteCount data] do {
    value := value + place * byteAt data i;
    place := place * 256;
  };
  return if padded then value + place else value;
}.

Definition poly1305 (key : Key) (msg : Bytes) : Bytes := Id.run do {
  let raw := keyBytes key;
  let r := clamp (readLE (take 16 raw) false);
  let s := readLE (drop 16 raw) false;
  let mut acc := 0;
  let mut rest := msg;
  for _ in [0:blocks16 msg] do {
    let n := readLE (take 16 rest) true;
    acc := reduce1305 ((acc + n) * r);
    rest := drop 16 rest;
  };
  return tagBytes (acc + s);
}.
```

</td></tr></table>

## Installation

In an opam switch with Rocq 9.2 and the Rocq released repository, install from a checkout with `opam install .`. Add `--with-test` to compile the Rocq fixtures. The default Nix package is available with `nix build`.

Load the installed theory with `From Do Require Import Notation.`. Migrate existing `Require Import Do.` declarations to this import. A consumer can then use a top-level module named `Do` of its own. For a custom Dune installation prefix, add its `lib/coq/user-contrib` directory to `ROCQPATH`. With a path containing spaces, point Dune at a space-free symlink to that directory. Plain Rocq accepts the original path.

Dune 3.23.1 consumers declare `(theories Do Stdlib Ltac2 ExtLib)`. With separate Nix store prefixes, `(theories Do)` alone leaves `ExtLib.Structures.Monad` off the compiler load path. Transitive installed theory discovery remains an outstanding packaging item. [Installed Dune consumer](test/consumer/dune.in)

## Using the notation in Rocq

Use `Id.run do` for a pure declaration. Use bare `do` for an action in the surrounding monad. At type `option (option nat)`, `Id.run do { return None; }` yields `None`, and `do { return None; }` yields `Some None`. ExtLib supplies `Monad` for sequencing and `MonadExc` for catching an error of a chosen type. A `finally` clause requires `ExceptionHandling.MonadFinally`. [Monadic return tests](test/parity/monad-returns), [Exception instances](theories/Semantics/ExceptionHandling.v)

Each written `(<- action)` in an eager application runs once. An implicit index that refers to the result reuses that value. A bare return on the right of a bind exits the enclosing block, so `do { let x <- return 1; return x + 3; }` gives `some 1` in Lean. Parenthesizing the operand gives it an independent return target and the result is `some 4`. On the Rocq side the corresponding results are `Some 1` and `Some 4`. [Action occurrences](test/parity/operand-occurrences/Algorithm.body), [Bind operands](test/parity/bind-return)

An immutable `let` exposes its initializer during elaboration. Use `have` to introduce a local hypothesis, and `this` to refer to the most recent anonymous `have`. Mutable names belong to their source bindings and cannot be shadowed within the block. A simultaneous assignment such as `(x, y) := (y, x);` reads the tuple before either write. [Transparent let](test/parity/transparent-let/Algorithm.body), [Anonymous have](test/parity/typed-locals/AnonymousHave.body), [Tuple assignment](test/parity/mutable-patterns/ThreeAssignments.body)

An instance of `MonadFinally` runs the body once and then runs cleanup once. Cleanup receives `Some value` after success and `None` after an error. A cleanup error takes precedence. If cleanup succeeds, a body error propagates and two successful results form a pair. The notation discards the cleanup result. Instances cover ExtLib identity, sum, state, and the either, state and reader transformers. A state transformer passes the updated state to cleanup after success and the entry state after a base error. When using ExtLib's state transformer, enable its monad instance with `#[local] Existing Instance Monad_stateT.`. [Transformer tests](test/parity/transformer-cleanup/Algorithm.body)

A bare or patterned catch uses `ExceptionHandling.DefaultException`. The default for an either transformer is its outer exception type. State and reader transformers inherit the default from the base monad. Other monads can use an available `MonadExc` instance or declare their own default when several error types are available. A typed catch uses its annotation to select a `MonadExc` instance, including one lifted through an either transformer. Mutable names in the annotation denote their values at try entry. [Catch selection tests](test/parity/catch-selection)

For indexed list writes, import `From Do Require Import ListUpdate.` in Rocq and use `open List (set)` in Lean. The shared statement is `xs := set xs i value;`. Indices start at zero. An out-of-bounds write returns the original list. [Indexed writes in both provers](test/parity/indexed-assignment/Algorithm.body)

Finite range bounds and strides use Rocq `nat`, including inside a block computing on binary naturals under `N_scope`. Use an explicit conversion such as `N.to_nat` for a binary bound. The range `[first:past]` excludes `past`. The range `(first...=last)` includes `last`. Use a closed positive stride in shared stepped ranges. Lean checks positivity with `by decide`. Rocq also accepts `1 + n` for a runtime `n`. A zipped loop initializes the secondary collections in source order, then evaluates the primary collection. It stops at the shortest input. [Range fixtures](test/parity/stepped-range), [Effectful zip](test/parity/zip-order)

For recursion on tree height, the shared body can test `height = 0` and visit both children at `height - 1`. Rocq uses a `Decidable` instance for the named condition, a `Program Fixpoint` with measure `N.to_nat height`, and a local `descend` notation carrying the decrease proof. Lean supplies its own `descend` macro, `termination_by height` and `decreasing_by all_goals omega`. [Shared traversal](test/parity/tree-recursion/Algorithm.body), [Rocq declaration](test/parity/tree-recursion/Example.v.in), [Lean declaration](test/parity/tree-recursion/Example.lean.in)

The executable definitions live under `Do.Semantics`. For a range loop whose body always falls through, `FiniteIteration.countFrom_fold` gives an equation with `List.fold_left`. In `ExceptionHandling`, `cleanup_before_loop_exit` and `cleanup_after_return` describe protected exits for the sum monad. The equation `finalize_eitherT_state` describes the finalizer argument, final state and error precedence for arbitrary actions. The sum fixture proves its specification and checks its kernel assumptions. Rocq extraction accepts the resulting Gallina definitions. [Sum proof](test/parity/sum/Example.v.in) [Cleanup equations](theories/Semantics/ExceptionHandling.v)

Import `From Do.Semantics Require Import Equations.` for rewrite lemmas about sequencing, assignment and finite loops. `execute_loop_step` exposes the first iteration, its updated cells and the continuation selected by fallthrough, break or continue. Run `dune build @check-kernel` to audit the notation, equations and proof fixtures for axioms and unsafe declarations. [Command equations](theories/Semantics/Equations.v)

Run `dune build @test/extraction/runtest-rocq` in the development shell to extract the list sum, `readLE` and Poly1305, compile the OCaml output and run the reference vectors. [Extraction declarations](test/extraction/Export.v), [Executable checks](test/extraction/check_extraction.ml)

With `refine`, a hole in an action-bearing return becomes a proof goal. A witness indexed by `(<- action)` can be supplied as a function of the bound value. `Program` recognizes obligations in a direct pure `Id.run do { return e; }` operand. For a monadic block, place a proof hole in a native Gallina binding before the block, for example `let witness : forall n, P n := _ in do { let n <- action; return exist _ n (witness n); }`. Rocq 9.2's Ltac2 pretyping interface does not mark a hole inside the monadic operand as a Program obligation. [Proof construction tests](test/rocq/Elaboration.v)

## Extending the notation in Rocq

An expression such as `return (2 <+> 3 * 4)%offsets;` uses the ordinary Gallina term grammar. Declare `<+>` as a left associative infix at level 50 in `offsets_scope`. Multiplication binds more tightly, and the scope delimiter makes the operator available inside the parentheses.

For a new statement, also import `From Do.Syntax Require Import Blocks StatementOperands.`. Declare the notation in the custom entry `do_statement` at level 200. Parse the variable as an identifier and the continuation in `do_statements` at level 200. The example uses `localAddress` for the assignment target and `readOperand` for its current value. Its `increment count by (<- step);` variant passes the amount through `withOperand`, so a failed action propagates before assignment. [Compiled extension examples](test/rocq/Extensions.v)

## Limitations

- Rocq parsing notations can erase, copy or reorder arguments before the frontend sees their nested actions. For example, if `dup x` expands to `x + x`, `return dup (<- tick);` can run `tick` twice. Write `let n <- tick; return dup n;` to run it once. For an operator that changes argument order, bind each action in source order before using the operator.
- Shared blocks require braces and semicolons. With Lean 4.35.0, keep a valued return and the start of its operand on one line. In the following block Lean returns unit and skips `tick`. Rocq treats the indented expression as the return operand and runs `tick`.

  ```
  do {
    return
      (<- tick);
  }
  ```
- After a pattern fallback, start the next statement on a fresh line aligned with the original binding. In `let (some _) := input | return done; tick;`, Lean treats `tick` as part of the fallback. Rocq treats it as the continuation. [Layout examples and results in both hosts](test/parity/layout)
- Iteration must be finite. Open-ended ranges, `while` and `repeat` are unsupported.
- Write the bind arrow as ASCII `<-`. The Lean arrow `←` is a lexer error in Rocq.
- Expressions and helper names must make sense in both hosts. Lean metaprogramming, debugger statements and verification syntax are outside the shared subset. [Shared syntax coverage](test/parity/Coverage.md)

## Build and test

The Nix build closure includes Lean 4.35.0. The full suite runs both provers with that compiler. The opam package uses `@runtest-rocq` in a switch without Lean.

```sh
nix develop -c dune build
nix develop -c dune runtest
nix develop -c dune build @install
```
