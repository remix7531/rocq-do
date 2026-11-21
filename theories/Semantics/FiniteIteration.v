(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

Set Universe Polymorphism.
Unset Universe Minimization ToSet.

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

(* A strict extracted program must enter the body before computing the tail. *)
Inductive Cursor (A : Type) :=
| exhausted
| yieldItem (value : A) (next : unit -> Cursor A).
Arguments exhausted {A}.
Arguments yieldItem {A} value next.

Fixpoint listCursor {A} (xs : list A) : Cursor A :=
  match xs with
  | nil => exhausted
  | cons x remaining => yieldItem x (fun _ => listCursor remaining)
  end.

Fixpoint countFrom (count first : nat) : Cursor nat :=
  match count with
  | O => exhausted
  | S remaining => yieldItem first (fun _ => countFrom remaining (S first))
  end.

Fixpoint strideFrom (fuel first past stride : nat) : Cursor nat :=
  match fuel with
  | O => exhausted
  | S remaining =>
      if first <? past then
        yieldItem first (fun _ => strideFrom remaining (first + stride) past stride)
      else exhausted
  end.

Fixpoint zipCursors {A B} (left : Cursor A) (right : Cursor B) {struct left} : Cursor (A * B) :=
  match left, right with
  | yieldItem x moreLeft, yieldItem y moreRight =>
      yieldItem (x, y) (fun _ => zipCursors (moreLeft tt) (moreRight tt))
  | _, _ => exhausted
  end.

Definition zipRightFirst {A B} (right : Cursor B) (left : Cursor A) :=
  zipCursors left right.

Fixpoint traverseCursor {Index State Result}
    (body : Index -> State -> (State -> Result) -> (State -> Result) -> Result)
    (items : Cursor Index) (cells : State) (after : State -> Result) : Result :=
  match items with
  | exhausted => after cells
  | yieldItem i more => body i cells
      (fun updated => traverseCursor body (more tt) updated after) after
  end.

Lemma countFrom_fold {State Result}
    (body : nat -> State -> (State -> Result) -> (State -> Result) -> Result)
    (step : State -> nat -> State)
    (falls_through : forall i cells next leave, body i cells next leave = next (step cells i))
    count first cells after :
  traverseCursor body (countFrom count first) cells after =
    after (List.fold_left step (List.seq first count) cells).
Proof.
  revert first cells. induction count as [|remaining IH]; intros first cells.
  - reflexivity.
  - cbn. rewrite falls_through. apply IH.
Qed.

Definition forCursor {place State Result Index} (items : Cursor Index)
    (body : Index -> Command Iterating State Result) (rest : Command place State Result)
    : Command place State Result :=
  command (fun initial target =>
    traverseCursor (fun i cells next leave => execute (body i) cells (fun jump =>
      match jump with Some Break => leave | None | Some Continue => next end))
      items initial (fun cells => execute rest cells target)).
Arguments forCursor {place State Result Index} & items body rest.

Record CollectionBuilder (F : Type -> Type) := {
  buildList : forall {A}, list A -> F A;
  buildInterval : nat -> nat -> F nat;
  buildStepped : forall (first past stride : nat), 0 < stride -> F nat
}.

Definition listBuilder : CollectionBuilder list :=
  {| buildList := fun _ xs => xs; buildInterval := interval; buildStepped := stepped |}.

Definition cursorBuilder : CollectionBuilder Cursor :=
  {| buildList := @listCursor; buildInterval := fun first past => countFrom (past - first) first;
     buildStepped := fun first past stride _ => strideFrom (past - first) first past stride |}.

Definition listSource {A} (xs : list A) {F} (builder : CollectionBuilder F) :=
  buildList _ builder xs.

Definition rangeSource (first past : nat) {F} (builder : CollectionBuilder F) :=
  buildInterval _ builder first past.

Definition steppedSource (first past stride : nat) (positive : 0 < stride)
    {F} (builder : CollectionBuilder F) :=
  buildStepped _ builder first past stride positive.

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

Definition forMembersWithInitializer {place State Result A} (source : Initializer place State Result (list A))
    (body : forall input x, In x (localValue source input) -> Command Iterating State Result)
    (rest : Command place State Result) : Command place State Result :=
  bindInitializer source (fun input =>
    let xs := localValue source input in
    let items := members xs xs (incl_refl xs) in
    forEach (fun _ => items) (fun item => body input (proj1_sig item) (proj2_sig item)) rest).
Arguments forMembersWithInitializer {place State Result A} & source body rest.

Definition forMembers {place State Result A} (values : State -> list A)
    (body : forall initial x, In x (values initial) -> Command Iterating State Result)
    (rest : Command place State Result) : Command place State Result :=
  forMembersWithOperand (fun initial => pureOperand (values initial))
    (fun initial _ => body initial) rest.
Arguments forMembers {place State Result A} & values body rest.
