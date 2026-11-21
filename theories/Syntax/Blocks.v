(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

From Do.Semantics Require Export (hints) BlockExecution ActionSequencing.
From Do.Semantics Require FiniteIteration BranchSelection.
From Ltac2 Require Import Ltac2.
From Do.Syntax Require Import StatementOperands.
From Do.Syntax Require Export (notations) NestedActions.

Module Id := BlockExecution.Id.

Declare Custom Entry do_statements.

Declare Custom Entry do_statement.

Declare Custom Entry do_start.

Declare Custom Entry do_body.

(* Ordinary expressions retain their pure reduction rule, including in monadic
   blocks. A nested action instead sequences its binds before the statement. *)
(* A failed effectful interpretation must preserve the Gallina diagnostic for
   the original operand and its expected type. *)
Local Ltac2 with_operand_error ordinary alternative :=
  Control.once (fun () => Control.plus
    ordinary (fun error => Control.plus alternative (fun _ => Control.zero error))).

Local Ltac2 elaborate_binding operand :=
  with_operand_error (fun () => apply BlockExecution.pureLet; StatementOperands.elaborate_operand operand)
    (fun () => first [ apply ActionSequencing.bindLocal; NestedActions.elaborate_operand operand
                     | apply ActionSequencing.withInitializer; NestedActions.elaborate_initializer operand ]).

Local Notation "'bindingFor' e" := (ltac2:(elaborate_binding e))
  (at level 1, e at level 0, only parsing).

Notation "'withOperand' e k" := (ActionSequencing.withBinding (bindingFor e) k)
  (at level 1, e at level 0, k at level 0, only parsing).

Notation "'conditionValue' e" :=
  (ltac2:(with_operand_error (fun () => eexact ($preterm:e : bool))
    (fun () => eexact (if BranchSelection.propositionDecision $preterm:e then true else false))))
  (at level 1, e at level 0, only parsing).

(* Level zero keeps do available as an ordinary identifier. Two entries between
   the braces keep Rocq from treating them as a notation metavariable wrapper. *)
Notation "" := BlockExecution.run (in custom do_start at level 0, only parsing).

Ltac2 elaborate_block start body :=
  let expected := Control.goal () in
  match Constr.Unsafe.kind (Std.eval_hnf expected) with
  | Constr.Unsafe.Ind _ _ => Control.throw_invalid_argument
      "A bare do block needs a monadic result. Use Id.run do for a pure result."
  | _ => ()
  end;
  exact (BlockExecution.runMonadic $preterm:start
    (fun _ : BlockExecution.MonadicStart => let boundary := BlockExecution.monadicBoundary $expected in $preterm:body)).

Local Polymorphic Definition atCurrentTarget {place State Result}
    (body : (BlockExecution.Command place State Result -> Result) -> Result) :
    BlockExecution.Command place State Result :=
  BlockExecution.command (fun cells target => body (fun next => BlockExecution.execute next cells target)).
Arguments atCurrentTarget {place State Result} & body.

(* Specialize the frontend operations to their inferred state and result types.
   The user's functions and the structural iteration remain available to rewrite. *)
Local Ltac2 rec keep_source_lets term :=
  match Constr.Unsafe.kind term with
  | Constr.Unsafe.LetIn _ value body =>
      lazy_match! value with
      | @ActionSequencing.capturedValue _ _ _ _ _ _ => Constr.Unsafe.map keep_source_lets term
      | _ => keep_source_lets (Constr.Unsafe.substnl [value] 0 body)
      end
  | _ => Constr.Unsafe.map keep_source_lets term
  end.

Local Ltac2 rec specialize_command term :=
  let reduced := eval cbv beta iota delta [
    atCurrentTarget BlockExecution.runWith BlockExecution.run BlockExecution.execute BlockExecution.Targets
    BlockExecution.pureLet BlockExecution.give BlockExecution.allocate BlockExecution.assign
    BlockExecution.writeCell BlockExecution.writePair BlockExecution.assignTargets
    BlockExecution.bindAtType BlockExecution.bindBlock BlockExecution.yieldValue ActionSequencing.pureTerminal
    BlockExecution.finish BlockExecution.breakLoop BlockExecution.continueLoop
    BlockExecution.leaveScope BlockExecution.followBranch BlockExecution.branchTargets
    BlockExecution.branchPlace BlockExecution.jumpType BlockExecution.Iterating
    ActionSequencing.withBinding ActionSequencing.assignWith ActionSequencing.declareLocal
    ActionSequencing.pureInitializer ActionSequencing.bindInitializer ActionSequencing.withInitializer
    ActionSequencing.capturedInput ActionSequencing.localValue
    LocalState.snapshotAt LocalState.cellValue LocalState.olderCells
    LocalState.read LocalState.load LocalState.store LocalState.earlierSlot LocalState.newestSlot
    FiniteIteration.loopThen FiniteIteration.forCursor
    FiniteIteration.buildList FiniteIteration.buildStepped FiniteIteration.buildInterval
    FiniteIteration.listSource FiniteIteration.rangeSource FiniteIteration.steppedSource
    FiniteIteration.delimitedSource FiniteIteration.listEnding FiniteIteration.collectionValue
    FiniteIteration.applyCollection FiniteIteration.collectionArgument
    FiniteIteration.cursorBuilder BranchSelection.wholeBranch
    BranchSelection.namedConditionWithInitializer
    fst snd
  ] in $term in
  let ready := keep_source_lets reduced in
  if Constr.equal ready reduced then ready else specialize_command ready.

Local Ltac2 specialize_pure start body := Control.refine (fun () =>
  let ready := specialize_command (Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
    (Constr.Pretype.expected_oftype (Control.goal ())) preterm:(
      BlockExecution.runWith $preterm:start (fun _ : BlockExecution.BlockStart =>
        let boundary := BlockExecution.blockStart in $preterm:body))) in
  eval cbv beta iota delta [ActionSequencing.capturedValue ActionSequencing.capturedInput
    ActionSequencing.localValue] in $ready).

Notation "'Id.run' 'do' '{' start body '}'" :=
  (ltac2:(specialize_pure start body))
  (at level 0, start custom do_start at level 0, body custom do_statements at level 200,
   only parsing).

Notation "'do' '{' start body '}'" := (ltac2:(elaborate_block start body))
  (at level 0, start custom do_start at level 0, body custom do_statements at level 200,
   only parsing).

(* Program must see holes in a Gallina return operand during pretyping. *)
Notation "'Id.run' 'do' '{' 'return' e ; tail '}'" :=
  (let boundary := BlockExecution.blockStart in e)
  (at level 0, e constr at level 200, tail custom do_statements at level 200, only parsing).
Notation "'Id.run' 'do' '{' 'return' ; tail '}'" := tt
  (at level 0, tail custom do_statements at level 200, only parsing).

Local Ltac2 elaborate_statement body :=
  Control.refine (fun () =>
    let term := Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
      (Constr.Pretype.expected_oftype (Control.goal ())) body in
    if StatementOperands.monadic_block () then term else specialize_command term).

Notation "body" := (ltac2:(elaborate_statement body))
  (in custom do_statements at level 0, body custom do_statement at level 200, only parsing).

(* The expected result supplies the element type of polymorphic values such as
   None or nil. Without an expected result, the operand determines a pure type. *)
Ltac2 Type return_scope := [ PureReturn | MonadicReturn (constr) | CleanupReturn ].

Local Ltac2 rec return_scope_of hypotheses :=
  match hypotheses with
  | [] => Control.throw_invalid_argument "Missing return scope."
  | (_, definition, _) :: earlier =>
      match definition with
      | Some value => lazy_match! value with
        | BlockExecution.monadicBoundary ?result => MonadicReturn result
        | BlockExecution.blockStart => PureReturn
        | ExceptionHandling.cleaned => CleanupReturn
        | _ => return_scope_of earlier
        end
      | None => return_scope_of earlier
      end
  end.

Local Ltac2 rec deferred_depth result :=
  let depth application :=
    lazy_match! application with
    | _ ?element => lazy_match! (Std.eval_hnf element) with
      | ExceptionHandling.Deferred ?next => Int.add 1 (deferred_depth next)
      | _ => 0
      end
    | _ => 0
    end in
  let direct := depth result in
  if Int.gt direct 0 then direct else depth (Std.eval_hnf result).

Local Ltac2 elaborate_return_with operand nested initialized :=
  let monadic () :=
    Control.plus (fun () => apply BlockExecution.give; nested ())
      (fun _ => with_operand_error (fun () => apply ActionSequencing.monadicGive; operand ())
        (fun () => apply ActionSequencing.returnInitializer; initialized ())) in
  match return_scope_of (List.rev (Control.hyps ())) with
  | PureReturn => apply BlockExecution.give; operand ()
  | CleanupReturn => Control.throw_invalid_argument "A finally block cannot return from the enclosing do block."
  | MonadicReturn expected =>
    let rec unwrap () := lazy_match! goal with
      | [ |- BlockExecution.Command _ _ ?result ] =>
        if Int.gt (deferred_depth result) (deferred_depth expected) then
          (apply ExceptionHandling.returnFromTry; unwrap ())
        else monadic ()
      end in
    unwrap ()
  end.

Ltac2 elaborate_return operand :=
  let unavailable () := Control.zero Match_failure in
  elaborate_return_with operand unavailable unavailable.

Ltac2 elaborate_return_operand operand :=
  elaborate_return_with (fun () => StatementOperands.elaborate_operand operand)
    (fun () => NestedActions.elaborate_operand operand)
    (fun () => NestedActions.elaborate_initializer operand).

Ltac2 elaborate_empty_return () :=
  elaborate_return (fun () => exact (fun _ => tt)).

Ltac2 elaborate_fallthrough () :=
  lazy_match! goal with
  | [ |- BlockExecution.Command ?place _ _ ] =>
    lazy_match! (Std.eval_hnf place) with
    | BlockExecution.Returning => match return_scope_of (List.rev (Control.hyps ())) with
      | CleanupReturn => apply ActionSequencing.monadicGive; exact (fun _ => tt)
      | _ => elaborate_empty_return ()
      end
    | BlockExecution.Body _ => exact BlockExecution.finish
    | BlockExecution.Binding _ _ => exact (BlockExecution.yieldValue tt)
    end
  end.

Notation "" := (ltac2:(elaborate_fallthrough ()))
  (in custom do_statements at level 0, only parsing).

Notation "'return' e ; tail" := (ltac2:(elaborate_return_operand e))
  (in custom do_statement at level 200, e constr at level 200,
   tail custom do_statements at level 200, only parsing).

Notation "'break' ; tail" := BlockExecution.breakLoop
  (in custom do_statement at level 200, tail custom do_statements at level 200, only parsing).

Notation "'continue' ; tail" := BlockExecution.continueLoop
  (in custom do_statement at level 200, tail custom do_statements at level 200, only parsing).

Notation "'ownedMutable' x 'in' rest" :=
  (fun x _ => freshLocal (fun x : unit => tt) in
    let registration := LocalState.register x (fun x : unit => x) in rest)
  (at level 200, x ident, rest at level 200, only parsing).

Notation "'let' 'mut' x := e ; rest" :=
  (withOperand e (fun value => BlockExecution.allocate (fun _ => value) (ownedMutable x in rest)))
  (in custom do_statement at level 200, x ident, e constr at level 200,
   rest custom do_statements at level 200, only parsing).

Notation "'let' 'mut' x : T := e ; rest" :=
  (withOperand (e : T) (fun value => BlockExecution.allocate (fun _ => value) (ownedMutable x in rest)))
  (in custom do_statement at level 200, x ident, T constr at level 200, e constr at level 200,
   rest custom do_statements at level 200, only parsing).

(* A local definition exposes its initializer to conversion and typeclass search
   while the rest of the block is being elaborated. *)
Notation "'declareLocal' x := e 'in' rest" :=
  (ActionSequencing.declareLocal ltac2:(with_operand_error
    (fun () => apply ActionSequencing.pureInitializer; StatementOperands.elaborate_operand e)
    (fun () => first [ apply ActionSequencing.actionInitializer; NestedActions.elaborate_operand e
                     | NestedActions.elaborate_initializer e ]))
    (fun argument => atCurrentTarget (fun resume =>
      let x := ActionSequencing.capturedValue argument in resume rest)))
  (at level 200, x name, e at level 200, rest at level 200, only parsing).

Notation "'let' x := e ; rest" :=
  (freshLocal (fun x : unit => tt) in declareLocal x := e in rest)
  (in custom do_statement at level 200, x constr at level 0 as name, e constr at level 200,
   rest custom do_statements at level 200, only parsing).

Notation "'let' x : T := e ; rest" :=
  (freshLocal (fun x : unit => tt) in declareLocal x := (e : T) in rest)
  (in custom do_statement at level 200, x constr at level 0 as name, T constr at level 200, e constr at level 200,
   rest custom do_statements at level 200, only parsing).

Notation "'have' x := e ; rest" :=
  (freshLocal (fun x : unit => tt) in withOperand e (fun x => rest))
  (in custom do_statement at level 200, x ident, e constr at level 200,
   rest custom do_statements at level 200, only parsing).

Notation "'have' x : T := e ; rest" :=
  (freshLocal (fun x : unit => tt) in withOperand (e : T) (fun x => rest))
  (in custom do_statement at level 200, x ident, T constr at level 200, e constr at level 200,
   rest custom do_statements at level 200, only parsing).

Notation "x := e ; rest" :=
  (BlockExecution.assignTargets ltac2:(StatementOperands.assignment_targets x) (bindingFor e) rest)
  (in custom do_statement at level 200, x constr at level 99, e constr at level 200,
   rest custom do_statements at level 200, only parsing).

Notation "'do' '{' body '}'" := body
  (in custom do_body at level 0, body custom do_statements at level 200, only parsing).
