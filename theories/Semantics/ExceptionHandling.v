(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

Set Universe Polymorphism.
Unset Universe Minimization ToSet.

From ExtLib.Structures Require Import Monad MonadExc.
From ExtLib.Data.Monads Require Import StateMonad EitherMonad IdentityMonad ReaderMonad.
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
  | Binding _ _ => fun target exit cells => delay (fun _ => target exit cells)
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

Class DefaultException (M : Type -> Type) := {
  defaultError : Type;
  defaultOperations : MonadExc defaultError M
}.

#[export] Hint Mode DefaultException ! : typeclass_instances.

#[export] Instance defaultEitherT E M {operations : Monad M}
    : DefaultException (eitherT E M) | 1 :=
  {| defaultError := E; defaultOperations := @Exception_eitherT E M operations |}.

#[export] Instance defaultStateT S M {operations : Monad M} {base : DefaultException M}
    : DefaultException (stateT S M) | 2 :=
  {| defaultError := defaultError; defaultOperations := @Exc_stateT S M operations _ defaultOperations |}.

#[export] Instance defaultReaderT Environment M {operations : Monad M} {base : DefaultException M}
    : DefaultException (readerT Environment M) | 2 :=
  {| defaultError := defaultError; defaultOperations := @MonadExc_readerT Environment M _ defaultOperations |}.

#[export] Instance defaultFromMonadExc E M {errors : MonadExc E M} : DefaultException M | 100 :=
  {| defaultError := E; defaultOperations := errors |}.

#[export] Instance liftedEitherTException Outer E M {errors : MonadExc E M}
    : MonadExc E (eitherT Outer M) | 20 :=
  {| raise := fun A error => mkEitherT (raise error);
     MonadExc.catch := fun A action handler =>
       mkEitherT (MonadExc.catch (unEitherT action) (fun error => unEitherT (handler error))) |}.

Definition handleDefault {M} {default : DefaultException M} {place State Result}
    (handler : @defaultError M default -> Command place State (M Result)) (later : Clauses place State M Result) :=
  @handle M _ (@defaultOperations M default) place State Result handler later.

Definition handleAtEntry {M place State Result} (errorAt : State -> Type)
    (errors : forall initial, MonadExc (errorAt initial) M)
    (handler : forall initial, errorAt initial -> Command place State (M Result))
    (later : Clauses place State M Result) : Clauses place State M Result :=
  clauses (fun initial target action =>
    protect (@handle M _ (errors initial) _ _ _ (handler initial) later) initial target action).

(* A catch handles one error type. Finalization must also run on failures
   from lower transformer layers. *)
Class MonadFinally (M : Type -> Type) := {
  finalizeBoth : forall {A B}, M A -> (option A -> M B) -> M (A * B)%type
}.

#[export] Hint Mode MonadFinally ! : typeclass_instances.

#[export] Instance finallyIdentity : MonadFinally ident :=
  {| finalizeBoth := fun A B body cleanup =>
       let a := unIdent body in mkIdent (a, unIdent (cleanup (Some a))) |}.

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

#[export] Instance finallyStateT S M {operations : Monad M} {base : MonadFinally M}
    : MonadFinally (stateT S M) :=
  {| finalizeBoth := fun A B body cleanup =>
       mkStateT (fun initial =>
         bind (finalizeBoth (runStateT body initial) (fun result =>
           match result with
           | Some (a, updated) => runStateT (cleanup (Some a)) updated
           | None => runStateT (cleanup None) initial
           end))
           (fun outcomes => let '((a, _), (b, final)) := outcomes in ret ((a, b), final))) |}.

#[export] Instance finallyReaderT Environment M {base : MonadFinally M}
    : MonadFinally (readerT Environment M) :=
  {| finalizeBoth := fun A B body cleanup =>
       mkReaderT (fun env => finalizeBoth (runReaderT body env)
         (fun result => runReaderT (cleanup result) env)) |}.

Inductive CleanupExit := cleaned.

(* The finalizer receives the cells at try entry. Its own mutations are
   visible to later cleanup statements and discarded before resumption. *)
Definition finalizeAtEntry {M} {operations : Monad M} {finalization : MonadFinally M}
    {place State Result Value} (actionAt : State -> M Value) : Clauses place State M Result :=
  clauses (fun initial _ action =>
    bind (finalizeBoth action (fun _ => actionAt initial)) (fun outcomes => ret (fst outcomes))).

Definition cleanup {M} {operations : Monad M} {finalization : MonadFinally M}
    {place State Result} (finalizer : Command (Body Empty_set) State (M CleanupExit))
    : Clauses place State M Result :=
  finalizeAtEntry (fun initial => execute finalizer initial (fun _ _ => ret cleaned)).

Definition cleanupValue {M} {operations : Monad M} {finalization : MonadFinally M}
    {place State Result Value} (finalizer : Command Returning State (M Value))
    : Clauses place State M Result :=
  finalizeAtEntry (fun initial => execute finalizer initial tt).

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
  match place with Returning => Result | Body _ | Binding _ _ => Deferred (M Result) end.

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
  | Binding jumpType valueType => fun body handlers => command (fun initial target =>
      let protected := protectedTargets (Binding jumpType valueType) target in
      bind (protect handlers initial protected (execute body initial protected)) resume)
  end.

Arguments returnFromTry {M operations place State Result} & inner.

Arguments handle {M E errors place State Result} & handler later.

Arguments handleDefault {M default place State Result} & handler later.

Arguments handleAtEntry {M place State Result} & errorAt errors handler later.

Arguments cleanup {M operations finalization place State Result} & finalizer.

Arguments cleanupValue {M operations finalization place State Result Value} & finalizer.

Arguments tryThen {M operations place State Result} & rest body handlers.

Arguments tryWhole {M operations place State Result} & _ _.

Theorem finalize_eitherT_state {E S A B : Type}
    (body : eitherT E (state S) A) (finalizer : option A -> eitherT E (state S) B) (initial : S) :
  runState (unEitherT (finalizeBoth body finalizer)) initial =
    let '(outcome, updated) := runState (unEitherT body) initial in
    let witness := match outcome with inl _ => None | inr a => Some a end in
    let '(cleanupOutcome, final) := runState (unEitherT (finalizer witness)) updated in
    (combineOutcomes outcome cleanupOutcome, final).
Proof.
  destruct body as [[action]]. cbn.
  destruct (action initial) as [[error|a] updated]; cbn.
  - destruct (unEitherT (finalizer None)) as [finish]. cbn.
    destruct (finish updated) as [outcome final]. reflexivity.
  - destruct (unEitherT (finalizer (Some a))) as [finish]. cbn.
    destruct (finish updated) as [outcome final]. reflexivity.
Qed.

Theorem cleanup_before_loop_exit {E State Answer Value : Type}
    (rest : Command Iterating State (E + Answer))
    (finalizer : Command Returning State (E + Value))
    (initial : State) (jump : LoopExit) (target : option LoopExit -> State -> E + Answer) :
  execute (tryThen rest (match jump with Break => breakLoop | Continue => continueLoop end)
    (cleanupValue finalizer)) initial target =
    match execute finalizer initial tt with
    | inl error => inl error
    | inr _ => target (Some jump) initial
    end.
Proof.
  destruct jump; cbn; destruct (execute finalizer initial tt); reflexivity.
Qed.

Theorem cleanup_after_return {E State Answer Value : Type} {place}
    (rest : Command place State (E + Answer)) (value : State -> Answer)
    (finalizer : Command Returning State (E + Value))
    (initial : State) (target : Targets place State (E + Answer)) :
  execute (tryThen rest (returnFromTry (give (fun cells => inr (value cells))))
    (cleanupValue finalizer)) initial target =
    match execute finalizer initial tt with
    | inl error => inl error
    | inr _ => inr (value initial)
    end.
Proof.
  cbn. destruct (execute finalizer initial tt); reflexivity.
Qed.
