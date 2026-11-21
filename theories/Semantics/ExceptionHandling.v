(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

From ExtLib.Structures Require Import Monad MonadExc.
From ExtLib.Data.Monads Require Import StateMonad EitherMonad.
From Do.Semantics Require Import BlockExecution.

(* The downstream command is run after catch and finally have completed. *)
Inductive Deferred (Action : Type) := defer (resume : unit -> Action).

Arguments defer {Action} resume.

Definition resume {Action} (saved : Deferred Action) :=
  match saved with defer next => next tt end.

Definition delay {M} {operations : Monad M} {Result} (next : unit -> M Result)
    : M (Deferred (M Result)) := ret (defer next).

Definition returnFromTry {M} {operations : Monad M} {place State Result}
    (inner : Command Returning State (M Result)) : Command place State (M (Deferred (M Result))) :=
  command (fun cells _ =>
    bind (execute inner cells tt) (fun value => delay (fun _ => ret value))).

Definition protectedTargets {M} {operations : Monad M} {State Result} (place : Place) :
    Targets place State (M Result) -> Targets place State (M (Deferred (M Result))) :=
  match place with
  | Returning => fun _ => tt
  | Body _ => fun target jump cells => delay (fun _ => target jump cells)
  end.

Record Clauses (place : Place) (State : Type) (M : Type -> Type) (Result : Type) := clauses {
  protect : State -> Targets place State (M Result) -> M Result -> M Result
}.

Arguments clauses {place State M Result} & protect.

Arguments protect {place State M Result} _ _ _ _.

Definition done {place State M Result} : Clauses place State M Result :=
  clauses (fun _ _ action => action).

Definition handle {M E} {errors : MonadExc E M} {place State Result}
    (handler : E -> Command place State (M Result)) (later : Clauses place State M Result)
    : Clauses place State M Result :=
  clauses (fun initial target action =>
    protect later initial target (catch action (fun error => execute (handler error) initial target))).

(* A catch handles one error type. Finalization must also run on failures
   from lower transformer layers. *)
Class MonadFinally (M : Type -> Type) := {
  finalizeBoth : forall {A B}, M A -> (option A -> M B) -> M (A * B)%type
}.

#[export] Hint Mode MonadFinally ! : typeclass_instances.

Definition combineOutcomes {E A B} (body : E + A) (cleanup : E + B) : E + (A * B) :=
  match body, cleanup with
  | _, inl error => inl error
  | inl error, inr _ => inl error
  | inr a, inr b => inr (a, b)
  end.

#[export] Instance finallyEither E : MonadFinally (sum E) :=
  {| finalizeBoth := fun A B body cleanup =>
       combineOutcomes body (cleanup (match body with inl _ => None | inr a => Some a end)) |}.

#[export] Instance finallyState S : MonadFinally (state S) :=
  {| finalizeBoth := fun A B body cleanup =>
       mkState (fun initial =>
         let '(a, updated) := runState body initial in
         let '(b, final) := runState (cleanup (Some a)) updated in
         ((a, b), final)) |}.

#[export] Instance finallyEitherT E M {operations : Monad M} {base : MonadFinally M}
    : MonadFinally (eitherT E M) :=
  {| finalizeBoth := fun A B body cleanup =>
       mkEitherT (bind
         (finalizeBoth (unEitherT body) (fun result =>
           unEitherT (cleanup (match result with Some (inr a) => Some a | _ => None end))))
         (fun outcomes => ret (combineOutcomes (fst outcomes) (snd outcomes)))) |}.

Inductive CleanupExit := cleaned.

(* The finalizer receives the cells at try entry. Its own mutations are
   visible to later cleanup statements and discarded before resumption. *)
Definition cleanup {M} {operations : Monad M} {finalization : MonadFinally M}
    {place State Result} (finalizer : Command (Body Empty_set) State (M CleanupExit))
    : Clauses place State M Result :=
  clauses (fun initial _ action =>
    bind (finalizeBoth action (fun _ => execute finalizer initial (fun _ _ => ret cleaned)))
      (fun outcomes => ret (fst outcomes))).

Definition tryThen {M} {operations : Monad M} {place State Result}
    (rest : Command place State (M Result))
    (body : Command (branchPlace place) State (M (Deferred (M Result))))
    (handlers : Clauses (branchPlace place) State M (Deferred (M Result)))
    : Command place State (M Result) :=
  command (fun initial target =>
    let protected := branchTargets place
      (fun updated => delay (fun _ => execute rest updated target)) (protectedTargets place target) in
    bind (protect handlers initial protected (execute body initial protected)) resume).

Definition WholeResult (place : Place) (M : Type -> Type) (Result : Type) :=
  match place with Returning => Result | Body _ => Deferred (M Result) end.

Definition tryWhole {M} {operations : Monad M} {place State Result} :
    Command place State (M (WholeResult place M Result)) ->
    Clauses place State M (WholeResult place M Result) -> Command place State (M Result) :=
  match place as p return Command p State (M (WholeResult p M Result)) ->
      Clauses p State M (WholeResult p M Result) -> Command p State (M Result) with
  | Returning => fun body handlers => command (fun initial _ =>
      protect handlers initial tt (execute body initial tt))
  | Body jumpType => fun body handlers => command (fun initial target =>
      let protected := protectedTargets (Body jumpType) target in
      bind (protect handlers initial protected (execute body initial protected)) resume)
  end.

Arguments returnFromTry {M operations place State Result} & inner.

Arguments handle {M E errors place State Result} & handler later.

Arguments cleanup {M operations finalization place State Result} & finalizer.

Arguments tryThen {M operations place State Result} & rest body handlers.

Arguments tryWhole {M operations place State Result} & _ _.
