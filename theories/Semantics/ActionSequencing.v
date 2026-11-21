(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

Set Universe Polymorphism.
Unset Universe Minimization ToSet.

From ExtLib.Structures Require Import Monad.
From ExtLib.Data.Monads Require OptionMonad.
From Do.Semantics Require Import BlockExecution.
From Do.Semantics Require ExceptionHandling.

Definition monadicGive {M} {operations : Monad M} {place State Value}
    (value : State -> Value) : Command place State (M Value) :=
  BlockExecution.give (fun cells => ret (value cells)).

Definition bindLocal {M} {operations : Monad M} {place State Value Result}
    (action : State -> M Value) (rest : Value -> Command place State (M Result))
    : Command place State (M Result) :=
  command (fun cells target => bind (action cells) (fun value => execute (rest value) cells target)).

Definition withBinding {place State Value Result}
    (binding : (Value -> Command place State Result) -> Command place State Result)
    (rest : Value -> Command place State Result) : Command place State Result :=
  binding rest.
Arguments withBinding {place State Value Result} & binding rest.

(* Proof-bearing statements need the operand's expression instantiated with
   the action results, so the witness retains the expression's structure. *)
Record OperandPlan (Result Value : Type) := {
  OperandBindings : Type;
  operandValue : OperandBindings -> Value;
  runOperand : (OperandBindings -> Result) -> Result
}.
Arguments OperandBindings {Result Value} _.
Arguments operandValue {Result Value} _ _.
Arguments runOperand {Result Value} _ _.

Definition pureOperand {Result Value} (value : Value) : OperandPlan Result Value :=
  {| OperandBindings := unit;
     operandValue := fun _ => value;
     runOperand := fun next => next tt |}.

Record Initializer (place : Place) (State Result Value : Type) := {
  LocalInput : Type;
  localValue : LocalInput -> Value;
  bindInitializer : (LocalInput -> Command place State Result) -> Command place State Result
}.
Arguments localValue {place State Result Value} _ _.
Arguments bindInitializer {place State Result Value} & _ _.

Definition pureInitializer {place State Result Value} (value : State -> Value)
    : Initializer place State Result Value :=
  {| LocalInput := State;
     localValue := value;
     bindInitializer := fun rest => command (fun cells => execute (rest cells) cells) |}.

Definition actionInitializer {M} {operations : Monad M} {place State Result Value}
    (action : State -> M Value) : Initializer place State (M Result) Value :=
  {| LocalInput := Value; localValue := fun v => v; bindInitializer := bindLocal action |}.

Definition bindBlockInitializer {place State Result A Value}
    (body : State -> Command (Binding (jumpType place) A) State Result)
    (later : A -> Initializer place State Result Value) : Initializer place State Result Value :=
  {| LocalInput := {a : A & LocalInput _ _ _ _ (later a)};
     localValue := fun values => localValue (later (projT1 values)) (projT2 values);
     bindInitializer := fun rest =>
       bindBlock (command (fun cells => execute (body cells) cells)) (fun a =>
         bindInitializer (later a) (fun input => rest (existT _ a input))) |}.

Definition withInitializer {place State Result Value} (source : Initializer place State Result Value)
    (rest : Value -> Command place State Result) :=
  bindInitializer source (fun input => rest (localValue source input)).
Arguments withInitializer {place State Result Value} & source rest.

Definition returnInitializer {M} {operations : Monad M} {place State Result}
    (source : Initializer place State (M Result) Result) : Command place State (M Result) :=
  withInitializer source (fun value => monadicGive (fun _ => value)).
Arguments returnInitializer {M operations place State Result} & source.

Record LocalArgument {place State Result Value} (source : Initializer place State Result Value) :=
  captured { capturedInput : LocalInput _ _ _ _ source }.
Arguments captured {place State Result Value source} _.

Definition capturedValue {place State Result Value} {source : Initializer place State Result Value}
    (argument : LocalArgument source) := localValue source (capturedInput source argument).

Definition declareLocal {place State Result Value} (source : Initializer place State Result Value)
    (rest : LocalArgument source -> Command place State Result) :=
  bindInitializer source (fun input => rest (captured input)).
Arguments declareLocal {place State Result Value} & source rest.

(* The address fixes the operand type before polymorphic values such as nil
   are elaborated. The binding may evaluate nested actions before the write. *)
Definition assignWith {place Tail Value State Result}
    (location : Address Tail Value) {slot : Slot Tail Value State}
    (binding : (Value -> Command place State Result) -> Command place State Result)
    (rest : Command place State Result) : Command place State Result :=
  binding (fun value => @assign _ _ _ _ _ location (fun _ => value) slot rest).
Arguments assignWith {place Tail Value State Result} & location {slot} binding rest.

Definition bindMutable {M} {operations : Monad M} {place State Value Result}
    (action : State -> M Value)
    (body : forall cell : Address State Value, Writable cell -> Command place (Value * State) (M Result))
    : Command place State (M Result) :=
  bindLocal action (fun value => allocate (fun _ => value) body).

Definition bindAssign {M} {operations : Monad M} {place Tail Value State Result}
    (location : Address Tail Value) (action : State -> M Value) {slot : Slot Tail Value State}
    (rest : Command place State (M Result)) : Command place State (M Result) :=
  bindLocal action (fun value => @assign _ _ _ _ _ location (fun _ => value) slot rest).

Definition sequence {M} {operations : Monad M} {place State Result}
    (action : State -> M unit) (rest : Command place State (M Result))
    : Command place State (M Result) :=
  bindLocal action (fun _ => rest).

Definition TerminalValue (place : Place) (Result : Type) : Type :=
  match place with Returning => Result | Body _ => unit | Binding _ Value => Value end.

Definition pureTerminal {place State Result} :
    (State -> TerminalValue place Result) -> Command place State Result :=
  match place as p return (State -> TerminalValue p Result) -> Command p State Result with
  | Returning => give
  | Body _ => fun value => pureLet value (fun _ => finish)
  | Binding _ _ => fun value => pureLet value yieldValue
  end.
Arguments pureTerminal {place State Result} & _.

Definition terminal {M} {operations : Monad M} {State Result} {place : Place} :
    (State -> M (TerminalValue place Result)) -> Command place State (M Result) :=
  match place as p return (State -> M (TerminalValue p Result)) -> Command p State (M Result) with
  | Returning => fun action => BlockExecution.give action
  | Body _ => fun action => sequence action finish
  | Binding _ _ => fun action => bindLocal action yieldValue
  end.

Arguments monadicGive {M operations place State Value} & value.
Arguments bindLocal {M operations place State Value Result} & action rest.
Arguments bindMutable {M operations place State Value Result} & action body.
Arguments bindAssign {M operations place Tail Value State Result} & location action {slot} rest.
Arguments sequence {M operations place State Result} & action rest.
Arguments terminal {M operations State Result place} & _.

Definition initializedTerminal {M} {operations : Monad M} {State Result place}
    (source : Initializer place State (M Result) (M (TerminalValue place Result))) :=
  withInitializer source (fun action => terminal (fun _ => action)).
Arguments initializedTerminal {M operations State Result place} & source.

Inductive StatementAction (place : Place) (State : Type) (M : Type -> Type) (Result Value : Type) :=
| ordinary (action : State -> M Value)
| forwarded (body : Command place State (M Result)).

Arguments ordinary {place State M Result Value} & action.
Arguments forwarded {place State M Result Value} & body.

Definition actionThen {M} {operations : Monad M} {place State Result}
    (rest : Command place State (M Result))
    (statement : StatementAction (branchPlace place) State M (ExceptionHandling.Deferred (M Result)) unit)
    : Command place State (M Result) :=
  match statement with
  | ordinary action => sequence action rest
  | forwarded body => ExceptionHandling.tryThen rest body ExceptionHandling.done
  end.
Arguments actionThen {M operations place State Result} & rest statement.

Definition actionWhole {M} {operations : Monad M} {place State Result}
    (statement : StatementAction place State M (ExceptionHandling.WholeResult place M Result) (TerminalValue place Result))
    : Command place State (M Result) :=
  match statement with
  | ordinary action => terminal action
  | forwarded body => ExceptionHandling.tryWhole body ExceptionHandling.done
  end.
Arguments actionWhole {M operations place State Result} & statement.
