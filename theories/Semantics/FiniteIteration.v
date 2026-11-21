(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

Set Universe Polymorphism.
Unset Universe Minimization ToSet.

From Stdlib Require Import List PeanoNat Lia.
From Do.Semantics Require Import BlockExecution.
From Do.Semantics Require Import ActionSequencing.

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

(* The tail and the code after the loop are separate continuations. Break picks
   the latter immediately. Return can discard both, including in nested loops. *)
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

Inductive CollectionDelimiter := loopBody | nextBinder.

Record Delimited (delimiter : CollectionDelimiter) (A : Type) := endCollection { collectionValue : A }.
Arguments endCollection delimiter {A} collectionValue.
Arguments collectionValue delimiter {A} _.

Definition delimitedSource {Builder Result} (delimiter : CollectionDelimiter)
    (build : Builder -> Result) (builder : Builder) :=
  endCollection delimiter (build builder).

Definition listEnding {A F} (delimiter : CollectionDelimiter) (xs : list A)
    (builder : CollectionBuilder F) := endCollection delimiter (listSource xs builder).

Record ClosedRange := closedRange { rangeStart : nat; rangeLast : nat }.

Definition closedEnding {F} (delimiter : CollectionDelimiter) (bounds : ClosedRange)
    (builder : CollectionBuilder F) :=
  endCollection delimiter (rangeSource (rangeStart bounds) (S (rangeLast bounds)) builder).

Definition applyCollection {A B} (head : A) (arguments : A -> B) := arguments head.
Arguments applyCollection {A B} & head arguments.

Definition collectionArgument {A B C} (arg : A) (more : B -> C) (fn : A -> B) :=
  more (fn arg).

(* The witness refers to the collection evaluated at loop entry. Updates to a
   local used in that expression cannot change which collection it belongs to. *)
Local Fixpoint members {A} (whole remaining : list A) :
    incl remaining whole -> Cursor {x : A | In x whole} :=
  match remaining with
  | nil => fun _ => exhausted
  | cons x tail => fun included =>
      yieldItem (exist _ x (included x (or_introl eq_refl)))
        (fun _ => members whole tail (fun y proof => included y (or_intror proof)))
  end.

Fixpoint allItems {A} (P : A -> Prop) (items : Cursor A) : Prop :=
  match items with
  | exhausted => True
  | yieldItem x next => P x /\ allItems P (next tt)
  end.

Local Fixpoint withEvidence {A} (P : A -> Prop) (items : Cursor A) :
    allItems P items -> Cursor {x : A | P x} :=
  match items with
  | exhausted => fun _ => exhausted
  | yieldItem x next => fun proofs =>
      yieldItem (exist _ x (proj1 proofs)) (fun _ => withEvidence P (next tt) (proj2 proofs))
  end.

Local Lemma all_countFrom P count first :
  (forall i, first <= i < first + count -> P i) -> allItems P (countFrom count first).
Proof.
  revert first. induction count as [|count IH]; intros first holds; cbn.
  - exact I.
  - split. apply holds. lia. apply IH. intros i bound. apply holds. lia.
Qed.

Local Lemma all_strideFrom P fuel first past stride :
  (forall k, first + k * stride < past -> P (first + k * stride)) ->
  allItems P (strideFrom fuel first past stride).
Proof.
  revert first. induction fuel as [|fuel IH]; intros first holds.
  - exact I.
  - cbn -[Nat.ltb]. destruct (first <? past) eqn:below; [apply Nat.ltb_lt in below | exact I].
    split.
    + specialize (holds 0). cbn in holds. rewrite Nat.add_0_r in holds. apply holds, below.
    + apply IH. intros k bound. replace (first + stride + k * stride) with (first + S k * stride) in * by lia.
      apply holds, bound.
Qed.

Record Witnessed (A : Type) := witnessed {
  enumeration : unit -> list A;
  memberCursor : Cursor {x : A | In x (enumeration tt)}
}.
Arguments witnessed {A} enumeration memberCursor.
Arguments enumeration {A} _ _.
Arguments memberCursor {A} _.

Local Definition witnessedInterval (first past : nat) : Witnessed nat.
Proof.
  refine (witnessed (fun _ => interval first past) (withEvidence _ (countFrom (past - first) first) _)).
  apply all_countFrom. intros i bounds. apply in_seq, bounds.
Defined.

Local Definition witnessedStepped (first past stride : nat) (positive : 0 < stride) : Witnessed nat.
Proof.
  refine (witnessed (fun _ => stepped first past stride positive)
    (withEvidence _ (strideFrom (past - first) first past stride) _)).
  apply all_strideFrom. intros k bound. apply in_map_iff. exists k. split; [reflexivity |].
  apply in_seq. split; [lia |].
  cbn. apply Nat.div_le_lower_bound; nia.
Defined.

Definition witnessBuilder : CollectionBuilder Witnessed :=
  {| buildList := fun _ xs => witnessed (fun _ => xs) (members xs xs (incl_refl xs));
     buildInterval := witnessedInterval; buildStepped := witnessedStepped |}.

Definition forWitnessed {place State Result A}
    (source : Initializer place State Result (Witnessed A))
    (body : forall input x, In x (enumeration (localValue source input) tt) -> Command Iterating State Result)
    (rest : Command place State Result) : Command place State Result :=
  bindInitializer source (fun input =>
    forCursor (memberCursor (localValue source input))
      (fun item => body input (proj1_sig item) (proj2_sig item)) rest).
Arguments forWitnessed {place State Result A} & source body rest.

Definition forWitnessedZip {place State Result A B} (secondary : Cursor B)
    (source : Initializer place State Result (Witnessed A))
    (body : forall input x, In x (enumeration (localValue source input) tt) -> B -> Command Iterating State Result)
    (rest : Command place State Result) : Command place State Result :=
  bindInitializer source (fun input =>
    forCursor (zipCursors (memberCursor (localValue source input)) secondary)
      (fun pair => body input (proj1_sig (fst pair)) (proj2_sig (fst pair)) (snd pair)) rest).
Arguments forWitnessedZip {place State Result A B} & secondary source body rest.

Definition forMembersWithInitializer {place State Result A} (source : Initializer place State Result (list A))
    (body : forall input x, In x (localValue source input) -> Command Iterating State Result)
    (rest : Command place State Result) : Command place State Result :=
  bindInitializer source (fun input =>
    let xs := localValue source input in
    let items := members xs xs (incl_refl xs) in
    forCursor items (fun item => body input (proj1_sig item) (proj2_sig item)) rest).
Arguments forMembersWithInitializer {place State Result A} & source body rest.
