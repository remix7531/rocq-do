(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

From Stdlib Require Import List PeanoNat.
From Do.Semantics Require Import BlockExecution.
From Do.Semantics Require Import ActionSequencing.

(* The tail and the code after the loop are separate continuations. Break picks
   the latter immediately. Return can discard both, including in nested loops. *)
Fixpoint traverse {Index State Result}
    (body : Index -> State -> (State -> Result) -> (State -> Result) -> Result)
    (indices : list Index) (cells : State) (after : State -> Result) : Result :=
  match indices with
  | nil => after cells
  | cons index remaining => body index cells
      (fun updated => traverse body remaining updated after) after
  end.

Lemma traverse_fold {Index State Result}
    (body : Index -> State -> (State -> Result) -> (State -> Result) -> Result)
    (step : State -> Index -> State)
    (falls_through : forall i cells next leave, body i cells next leave = next (step cells i))
    (indices : list Index) (initial : State) (after : State -> Result) :
  traverse body indices initial after = after (List.fold_left step indices initial).
Proof.
  revert initial. induction indices as [|i remaining IH]; intro cells.
  - reflexivity.
  - cbn. rewrite falls_through. apply IH.
Qed.

Definition forEach {place State Result Index} (values : State -> list Index)
    (body : Index -> Command Iterating State Result) (rest : Command place State Result)
    : Command place State Result :=
  command (fun initial target =>
    let step i cells next leave := execute (body i) cells (fun jump =>
      match jump with Some Break => leave | None | Some Continue => next end) in
    traverse step (values initial) initial (fun cells => execute rest cells target)).
Arguments forEach {place State Result Index} & values body rest.

Definition loopThen {place State Result}
    (loop : Command place State Result -> Command place State Result)
    (rest : Command place State Result) : Command place State Result := loop rest.
Arguments loopThen {place State Result} & loop rest.

Definition interval (first past : nat) := List.seq first (past - first).

Definition stepped (first past stride : nat) (_ : 0 < stride) : list nat :=
  let count := (past - first + (stride - 1)) / stride in
  List.map (fun i => first + i * stride) (List.seq 0 count).

(* The witness refers to the collection evaluated at loop entry. Updates to a
   local used in that expression cannot change which collection it belongs to. *)
Local Fixpoint members {A} (whole remaining : list A) :
    incl remaining whole -> list {x : A | In x whole} :=
  match remaining with
  | nil => fun _ => nil
  | cons x tail => fun included =>
      cons (exist _ x (included x (or_introl eq_refl)))
        (members whole tail (fun y proof => included y (or_intror proof)))
  end.

Definition forMembersWithOperand {place State Result A} (operand : State -> OperandPlan Result (list A))
    (body : forall initial values x,
      In x (operandValue (operand initial) values) -> Command Iterating State Result)
    (rest : Command place State Result) : Command place State Result :=
  command (fun initial target =>
    let plan := operand initial in
    runOperand plan (fun values =>
      let xs := operandValue plan values in
      let items := members xs xs (incl_refl xs) in
      execute (forEach (fun _ => items)
        (fun item => body initial values (proj1_sig item) (proj2_sig item)) rest) initial target)).
Arguments forMembersWithOperand {place State Result A} & operand body rest.

Definition forMembers {place State Result A} (values : State -> list A)
    (body : forall initial x, In x (values initial) -> Command Iterating State Result)
    (rest : Command place State Result) : Command place State Result :=
  forMembersWithOperand (fun initial => pureOperand (values initial))
    (fun initial _ => body initial) rest.
Arguments forMembers {place State Result A} & values body rest.
