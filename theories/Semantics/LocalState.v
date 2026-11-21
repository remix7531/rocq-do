(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

Set Universe Polymorphism.
Unset Universe Minimization ToSet.

(* A cell is identified by its value type and the stack below it at allocation.
   Extending the stack preserves the address, even when the new local has the
   same type or source name as an older one. *)
Inductive Address (Tail Value : Type) := address.

(* Only an allocation introduces a witness for its source binder. An immutable
   local holding an address is still an ordinary value. *)
Inductive Writable {Tail Value} (cell : Address Tail Value) : Prop := writable.
Arguments writable {Tail Value} cell.

Definition register {Tail Value} (cell : Address Tail Value) (_ : unit -> unit) := writable cell.

Class Slot (Tail Value State : Type) := {
  load : State -> Value;
  store : Value -> State -> State
}.
(* The stack shape selects the slot. A later assignment can still determine
   a type parameter of the stored value. *)
#[export] Hint Mode Slot ! - ! : typeclass_instances.
#[export] Instance newestSlot Tail Value : Slot Tail Value (Value * Tail) | 1 :=
  {| load := fun '(value, _) => value;
     store := fun value cells => (value, let '(_, tail) := cells in tail) |}.
#[export] Instance earlierSlot Tail Value State New (slot : Slot Tail Value State)
    : Slot Tail Value (New * State) | 5 :=
  {| load := fun cells => @load _ _ _ slot (let '(_, tail) := cells in tail);
     store := fun value cells => (let '(head, _) := cells in head,
       @store _ _ _ slot value (let '(_, tail) := cells in tail)) |}.

Definition read {Tail Value State} (_ : Address Tail Value)
    {slot : Slot Tail Value State} (cells : State) : Value :=
  @load _ _ _ slot cells.

Definition cellValue {Value Tail} (cells : Value * Tail) := let '(value, _) := cells in value.
Definition olderCells {Value Tail} (cells : Value * Tail) := let '(_, tail) := cells in tail.

(* The address and frame identify the snapshot when a forwarded callback
   restores its writable names. *)
Definition snapshotAt {Tail Value State} (_ : Address Tail Value) (_ : State) (value : Value) := value.
