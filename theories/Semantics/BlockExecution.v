(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

Set Universe Polymorphism.
Unset Universe Minimization ToSet.

From Do.Semantics Require Export LocalState.

Module Id.
  Definition run {A : Type} (value : A) := value.
  Arguments run {A} & value.
End Id.

Inductive LoopExit := Break | Continue.
Monomorphic Inductive Place := Returning | Body (Jump : Type) | Binding (Jump Value : Type).
Definition Iterating := Body LoopExit.

(* A block must produce its result. A statement body can also fall through
   with its updated cells, or jump to an enclosing loop when one exists. *)
Definition Targets (place : Place) (State Result : Type) : Type :=
  match place with
  | Returning => unit
  | Body Jump => option Jump -> State -> Result
  | Binding Jump Value => Value + Jump -> State -> Result
  end.

Record Command (place : Place) (State Result : Type) := command {
  execute : State -> Targets place State Result -> Result
}.
Arguments command {place State Result} & execute.
Arguments execute {place State Result} _ _ _.

Record ForwardScope (place : Place) (State Result : Type) := forwardScope {
  forwardCells : State;
  forwardTargets : Targets place State Result
}.
Arguments forwardScope {place State Result} _ _.

Definition invokeForwarded {place State Result} (scope : ForwardScope place State Result)
    (body : Command place State Result) :=
  execute body (forwardCells _ _ _ scope) (forwardTargets _ _ _ scope).
Arguments invokeForwarded {place State Result} & scope body.

Definition forwardApplication {place State Result}
    (application : ForwardScope place State Result -> Result) : Command place State Result :=
  command (fun initial target => application (forwardScope initial target)).
Arguments forwardApplication {place State Result} & application.

(* Operand elaboration reads only addresses introduced inside this block. *)
Inductive BlockStart : Set := blockStart.

Inductive MonadicStart : Set := monadicStart.

Definition monadicBoundary (_ : Type) := monadicStart.

Definition run {Result} (body : BlockStart -> Command Returning unit Result) : Result :=
  execute (body blockStart) tt tt.

Definition runWith {Result Output} (start : (BlockStart -> Command Returning unit Result) -> Output)
    (body : BlockStart -> Command Returning unit Result) : Output :=
  start body.

Definition runMonadic {Result Output} (start : (BlockStart -> Command Returning unit Result) -> Output)
    (body : MonadicStart -> Command Returning unit Result) : Output :=
  start (fun _ => body monadicStart).

Definition finish {Jump State Result} : Command (Body Jump) State Result :=
  command (fun cells target => target None cells).

Definition breakLoop {State Result} : Command Iterating State Result :=
  command (fun cells target => target (Some Break) cells).

Definition continueLoop {State Result} : Command Iterating State Result :=
  command (fun cells target => target (Some Continue) cells).

Definition give {place State Result} (value : State -> Result)
    : Command place State Result := command (fun cells _ => value cells).

Definition pureLet {place State Value Result} (value : State -> Value)
    (rest : Value -> Command place State Result) : Command place State Result :=
  command (fun cells => execute (rest (value cells)) cells).

Definition leaveScope {Value State Result} (place : Place) :
    Targets place State Result -> Targets place (Value * State) Result :=
  match place with
  | Returning => fun _ => tt
  | Body _ => fun target jump '(_, tail) => target jump tail
  | Binding _ _ => fun target exit '(_, tail) => target exit tail
  end.

Definition allocate {place State Value Result} (initial : State -> Value)
    (body : forall cell : Address State Value, Writable cell -> Command place (Value * State) Result)
    : Command place State Result :=
  command (fun cells target =>
    let cell := address State Value in
    execute (body cell (writable cell)) (initial cells, cells)
      (@leaveScope Value State Result place target)).

Definition assign {place Tail Value State Result} (_ : Address Tail Value)
    (value : State -> Value) {slot : Slot Tail Value State}
    (rest : Command place State Result) : Command place State Result :=
  command (fun cells => execute rest (@store _ _ _ slot (value cells) cells)).

Definition writeCell {place Tail Value State Result} (cell : Address Tail Value) {slot : Slot Tail Value State}
    (value : Value) (rest : Command place State Result) :=
  assign cell (fun _ => value) rest.
Arguments writeCell {place Tail Value State Result} & cell {slot} value rest.

Definition writePair {place State Result A B}
    (left : A -> Command place State Result -> Command place State Result)
    (right : B -> Command place State Result -> Command place State Result)
    (values : A * B) (rest : Command place State Result) :=
  left (fst values) (right (snd values) rest).
Arguments writePair {place State Result A B} & left right values rest.

Definition assignTargets {place State Result Value}
    (write : Value -> Command place State Result -> Command place State Result)
    (source : (Value -> Command place State Result) -> Command place State Result)
    (rest : Command place State Result) := source (fun values => write values rest).
Arguments assignTargets {place State Result Value} & write source rest.

Definition jumpType (place : Place) : Type :=
  match place with Returning => Empty_set | Body Jump | Binding Jump _ => Jump end.

Definition branchPlace (place : Place) := Body (jumpType place).

Definition branchTargets {State Result} (place : Place) :
    (State -> Result) -> Targets place State Result -> Targets (branchPlace place) State Result :=
  match place with
  | Returning => fun rest _ jump cells =>
      match jump with None => rest cells | Some impossible => match impossible with end end
  | Body _ => fun rest target jump cells =>
      match jump with None => rest cells | Some _ => target jump cells end
  | Binding _ _ => fun rest target jump cells =>
      match jump with None => rest cells | Some exit => target (inr exit) cells end
  end.

Definition forwardJump {State Result} (place : Place) :
    Targets place State Result -> jumpType place -> State -> Result :=
  match place with
  | Returning => fun _ impossible => match impossible with end
  | Body _ => fun target jump => target (Some jump)
  | Binding _ _ => fun target jump => target (inr jump)
  end.

(* A value produced by the operand resumes the bind at its updated state.
   A return uses the enclosing result directly and skips this target. *)
Definition bindBlock {place State Result Value}
    (body : Command (Binding (jumpType place) Value) State Result)
    (rest : Value -> Command place State Result) : Command place State Result :=
  command (fun cells target => execute body cells (fun exit updated =>
    match exit with
    | inl value => execute (rest value) updated target
    | inr jump => forwardJump place target jump updated
    end)).
Arguments bindBlock {place State Result Value} & body rest.

Definition bindAtType {place State Result} (valueType : State -> Type)
    (body : forall cells, Command (Binding (jumpType place) (valueType cells)) State Result)
    (rest : forall cells, valueType cells -> Command place State Result) : Command place State Result :=
  command (fun cells => execute (bindBlock (body cells) (rest cells)) cells).
Arguments bindAtType {place State Result} & valueType body rest.

Definition yieldValue {Jump State Result Value} (value : Value) : Command (Binding Jump Value) State Result :=
  command (fun cells target => target (inl value) cells).

Definition followBranch {place State Result} (rest : Command place State Result)
    (body : Command (branchPlace place) State Result) : Command place State Result :=
  command (fun cells target => execute body cells
    (branchTargets place (fun updated => execute rest updated target) target)).

(* Resolve the surrounding state and result type before elaborating operands.
   This lets an operand use the current cells and the expected Gallina type. *)
Arguments run {Result} & body.
Arguments runWith {Result Output} & start body.
Arguments runMonadic {Result Output} & start body.
Arguments give {place State Result} & value.
Arguments pureLet {place State Value Result} & value rest.
Arguments allocate {place State Value Result} & initial body.
Arguments assign {place Tail Value State Result} & _ value {slot} rest.
Arguments followBranch {place State Result} & rest body.
