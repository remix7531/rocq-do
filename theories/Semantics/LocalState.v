(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

(* A cell is identified by its value type and the stack below it at allocation.
   Extending the stack preserves the address, even when the new local has the
   same type or source name as an older one. *)
Inductive Address (Tail Value : Type) := address.

(* Only an allocation introduces a witness for its source binder. An immutable
   local holding an address is still an ordinary value. *)
Inductive Writable {Tail Value} (cell : Address Tail Value) : Prop := writable.
Arguments writable {Tail Value} cell.

Class Slot (Tail Value State : Type) := {
  load : State -> Value;
  store : Value -> State -> State
}.
#[export] Hint Mode Slot + + + : typeclass_instances.
#[export] Instance newestSlot Tail Value : Slot Tail Value (Value * Tail) | 1 :=
  {| load := fst; store := fun value cells => (value, snd cells) |}.
#[export] Instance earlierSlot Tail Value State New (slot : Slot Tail Value State)
    : Slot Tail Value (New * State) | 5 :=
  {| load := fun cells => @load _ _ _ slot (snd cells);
     store := fun value cells => (fst cells, @store _ _ _ slot value (snd cells)) |}.

Definition read {Tail Value State} (_ : Address Tail Value)
    {slot : Slot Tail Value State} (cells : State) : Value :=
  @load _ _ _ slot cells.
