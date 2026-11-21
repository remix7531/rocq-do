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

In an opam switch with Rocq 9.2 and the Rocq released repository, install from a checkout with `opam install .`. Add `--with-test` to compile the Rocq fixtures. The default Nix package is available with `nix build`. Load the installed theory with `From Do Require Import Notation.`.

Dune consumers declare `(theories Do Stdlib Ltac2 ExtLib)`, because with separate Nix store prefixes `(theories Do)` alone leaves ExtLib off the load path. For a custom installation prefix, add its `lib/coq/user-contrib` directory to `ROCQPATH`. [Installed Dune consumer](test/consumer/dune.in)

## Usage

[Semantics](doc/semantics.md) explains when to write `Id.run do` or bare `do`, and covers binding, mutation, iteration, indexed list writes, exceptions, cleanup, proofs, extraction and custom statements.

## Limitations

- Shared blocks need braces, semicolons and the ASCII bind arrow `<-`.
- Iteration must be finite.
- A Rocq notation around a nested action can run it twice or out of order.
- Importing the notation reserves 13 keywords.
- Long monadic blocks elaborate slowly.

[Limitations](doc/limitations.md) gives the details, examples and workarounds.

## Build and test

The Nix development shell includes Lean 4.35.0, and `dune runtest` there runs both provers. `nix build` and the opam package run the Rocq tests only, through `@runtest-rocq`, so neither needs Lean.

```sh
nix develop -c dune build
nix develop -c dune runtest
nix develop -c dune build @install
```
