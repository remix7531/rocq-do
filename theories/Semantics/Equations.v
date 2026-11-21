(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

From ExtLib.Structures Require Import Monad.
From Do.Semantics Require Import BlockExecution ActionSequencing FiniteIteration.

Set Universe Polymorphism.
Unset Universe Minimization ToSet.

Lemma execute_bind {M} {operations : Monad M} {place State Value Result}
    (action : State -> M Value) (rest : Value -> Command place State (M Result)) cells target :
  execute (bindLocal action rest) cells target =
  bind (action cells) (fun value => execute (rest value) cells target).
Proof. reflexivity. Qed.

Lemma execute_sequence {M} {operations : Monad M} {place State Result}
    (action : State -> M unit) (rest : Command place State (M Result)) cells target :
  execute (sequence action rest) cells target =
  bind (action cells) (fun _ => execute rest cells target).
Proof. reflexivity. Qed.

Lemma execute_assign {place Tail Value State Result} (cell : Address Tail Value)
    (slot : Slot Tail Value State) (value : State -> Value) (rest : Command place State Result) cells target :
  execute (assign cell value (slot := slot) rest) cells target =
  execute rest (@store _ _ _ slot (value cells) cells) target.
Proof. reflexivity. Qed.

Section Cursor.
  Context {place State Result Index} (body : Index -> Command Iterating State Result)
    (rest : Command place State Result).

  Lemma execute_empty_loop cells target :
    execute (forCursor exhausted body rest) cells target = execute rest cells target.
  Proof. reflexivity. Qed.

  Lemma execute_loop_step index tail cells target :
    execute (forCursor (yieldItem index tail) body rest) cells target =
    execute (body index) cells (fun jump =>
      match jump with
      | Some Break => fun updated => execute rest updated target
      | None | Some Continue => fun updated => execute (forCursor (tail tt) body rest) updated target
      end).
  Proof. reflexivity. Qed.
End Cursor.
