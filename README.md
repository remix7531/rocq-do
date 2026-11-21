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

## Using the notation in Rocq

In Rocq, load the notation with `Require Import Do.` The executable Gallina definitions live under `Do.Semantics`. The grammar and elaboration live under `Do.Syntax`.

The main Rocq dependency is [ExtLib](https://github.com/rocq-community/coq-ext-lib), packaged as `coq-ext-lib`. Monadic blocks use its `Monad` class to sequence actions and its `MonadExc` class to raise and catch exceptions.

Dune consumers declare the `Do` theory and map the installed `user-contrib` directory to the empty logical prefix for both compilation and dependency discovery. [Installed Dune consumer](test/consumer/dune.in)

For indexed list writes, import `From Do Require Import ListUpdate.` in Rocq and use `open List (set)` in Lean. The shared statement is `xs := set xs i value;`. Indices start at zero. An out-of-bounds write returns the original list. [Indexed writes in both provers](test/parity/indexed-assignment/Algorithm.body)

For recursion on tree height, the shared body can test `height = 0` and visit both children at `height - 1`. The Rocq declaration uses `Program Fixpoint` with measure `N.to_nat height`. A local `descend` notation supplies the decrease proof at the call site. Lean uses `termination_by height`. [Shared tree traversal](test/parity/tree-recursion/Algorithm.body), [Rocq declaration](test/parity/tree-recursion/Example.v.in), [Lean declaration](test/parity/tree-recursion/Example.lean.in)

## Extending the notation in Rocq

An expression such as `return (2 <+> 3 * 4)%offsets;` uses the ordinary Gallina term grammar. Declare `<+>` as a left associative infix at level 50 in `offsets_scope`. Multiplication binds more tightly, and the scope delimiter makes the operator available inside the parentheses.

A statement such as `increment count;` goes in the custom entry `do_statement` at level 200. Parse the variable as an identifier and the rest of the block in `do_statements` at level 200. The example uses `BlockExecution.assign` with `localAddress` and `readOperand`, so incrementing a mutable local updates its current value and incrementing an immutable local fails. Both notation declarations are local to the example file. [Compiled extension examples](test/rocq/Extensions.v)

## Limitations

- Shared blocks require braces and semicolons.
- Iteration must be finite. Open-ended ranges, `while` and `repeat` are unsupported.
- Write the bind arrow as ASCII `<-`. The Lean arrow `←` is a lexer error in Rocq.
- Compatibility covers programming syntax only. Expressions and helper names must make sense in both hosts. [Shared syntax coverage](test/parity/Coverage.md)

## Build and test

The full suite checks the shared bodies in both Rocq and Lean. The opam package uses `@runtest-rocq` to check the Rocq side of the same fixtures in a switch without Lean.

```sh
nix develop -c dune build
nix develop -c dune runtest
nix develop -c dune build @install
```
