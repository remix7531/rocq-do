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
  Control.unshelve (fun () => Control.refine (fun () =>
    Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
      (Constr.Pretype.expected_oftype expected) preterm:(BlockExecution.runMonadic $preterm:start
        (fun _ : BlockExecution.MonadicStart => let _ := BlockExecution.monadicBoundary $expected in $preterm:body)))).

Local Polymorphic Definition atCurrentTarget {place State Result}
    (body : (BlockExecution.Command place State Result -> Result) -> Result) :
    BlockExecution.Command place State Result :=
  BlockExecution.command (fun cells target => body (fun next => BlockExecution.execute next cells target)).
Arguments atCurrentTarget {place State Result} & body.

Local Polymorphic Definition sourceValue {A : Type} (value : A) := value.
Polymorphic Inductive Immediate (A : Type) := immediate (value : A).
Arguments immediate {A} value.
Local Polymorphic Definition immediateValue {A} (v : Immediate A) := match v with immediate x => x end.
Polymorphic Inductive DirectBinding (Binding : Type) := directBinding (binding : Binding).
Arguments directBinding {Binding} binding.
Local Polymorphic Definition bindingOf {Binding} (direct : DirectBinding Binding) :=
  match direct with directBinding binding => binding end.

Inductive DeclarationMarker : Set := statementContext | delayedName.
Local Polymorphic Definition declarationContext (_ : BlockExecution.Place) (_ _ : Type) := statementContext.

Local Ltac2 rec current_declaration hypotheses :=
  match hypotheses with
  | [] => Control.throw_invalid_argument "Missing declaration context."
  | (_, Some value, _) :: earlier => lazy_match! value with
      | declarationContext ?place ?state ?result => (place, state, result)
      | _ => current_declaration earlier
      end
  | _ :: earlier => current_declaration earlier
  end.

Local Ltac2 snapshot_initializer place state result operand :=
  let name := Fresh.in_goal @cells in
  let reader := Constr.in_context name state (fun () =>
    StatementOperands.read_cells (Control.hyp name);
    let value := Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
      Constr.Pretype.expected_without_type_constraint operand in
    exact $value) in
  let reader := StatementOperands.referenced_frame_reads reader in
  match Constr.Unsafe.kind (Constr.type reader) with
  | Constr.Unsafe.Prod _ value_type =>
    if Constr.Unsafe.noccurn 1 value_type then
      open_constr:(@ActionSequencing.pureInitializer $place $state $result _ $reader)
    else reader
  | _ => Control.throw Assertion_failure
  end.

Ltac2 prepare_local operand :=
  if Bool.or (StatementOperands.monadic_block ()) (StatementOperands.has_cells ()) then
    let (place, state, result) := current_declaration (List.rev (Control.hyps ())) in
    with_operand_error
      (fun () => Control.refine (fun () => snapshot_initializer place state result operand))
      (fun () => Control.refine (fun () => open_constr:((ltac2:(first
        [ apply ActionSequencing.actionInitializer; NestedActions.elaborate_operand operand
        | NestedActions.elaborate_initializer operand ]))
        : ActionSequencing.Initializer $place $state $result _)))
  else Control.refine (fun () =>
    let value := Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
      Constr.Pretype.expected_without_type_constraint operand in constr:(immediate $value)).

Ltac2 initial_value () :=
  let source := StatementOperands.notation_binder 0 in
  lazy_match! Constr.type source with
  | Immediate _ => exact (sourceValue (immediateValue $source))
  | _ => exact delayedName
  end.

Local Ltac2 take_pending_name () :=
  let name := match List.rev (Control.hyps ()) with
    | (id, Some value, _) :: _ => lazy_match! value with delayedName => id end
    | _ => Control.throw_invalid_argument "Missing initializer binding."
    end in
  Std.rename [(name, Fresh.in_goal @pendingBinding)];
  name.

Ltac2 finish_local rest :=
  let source := StatementOperands.notation_binder 1 in
  lazy_match! Constr.type source with
  | Immediate _ => Control.refine (fun () => Constr.Pretype.pretype
      Constr.Pretype.Flags.open_constr_flags_with_tc (Constr.Pretype.expected_oftype (Control.goal ())) rest)
  | forall _ : _, _ =>
      let name := take_pending_name () in
      apply BlockExecution.forwardApplication;
      let entry := StatementOperands.fresh_beside name @entry in
      Std.intro (Some entry) None;
      let scope := Control.hyp entry in
      Std.pose (Some name) constr:(sourceValue ($source (BlockExecution.forwardCells _ _ _ $scope)));
      apply (BlockExecution.invokeForwarded $scope);
      Control.refine (fun () => Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
        (Constr.Pretype.expected_oftype (Control.goal ())) rest)
  | ActionSequencing.Initializer ?place ?state ?result _ =>
      (* The bound value takes the source name when its initializer resumes. *)
      let name := take_pending_name () in
      let input_name := StatementOperands.fresh_beside name @capturedInput in
      let next := Constr.in_context input_name constr:(ActionSequencing.LocalArgument $source) (fun () =>
        let input := Control.hyp input_name in
        let work := open_constr:((ltac2:(
          apply atCurrentTarget;
          let run_name := StatementOperands.fresh_beside name @resume in
          Std.intro (Some run_name) None;
          Std.pose (Some name) constr:(sourceValue (ActionSequencing.capturedValue $input));
          let run := Control.hyp run_name in Control.refine (fun () => open_constr:($run $preterm:rest))))
          : BlockExecution.Command $place $state $result) in exact $work) in
      exact (ActionSequencing.declareLocal $source $next)
  end.

(* Moving a source let outside a match or application lets reduction reach the
   command constructor while keeping its initializer shared. *)
Local Ltac2 float_source_let term :=
  match Constr.Unsafe.kind term with
  | Constr.Unsafe.Case _ _ _ subject _ => match Constr.Unsafe.kind subject with
      | Constr.Unsafe.LetIn binder value body =>
          match Constr.Unsafe.kind (Constr.Unsafe.liftn 1 1 term) with
          | Constr.Unsafe.Case case result invert _ arms =>
              let inner := Constr.Unsafe.make (Constr.Unsafe.Case case result invert body arms) in
              Constr.Unsafe.make (Constr.Unsafe.LetIn binder value inner)
          | _ => Control.throw Assertion_failure
          end
      | _ => term
      end
  | Constr.Unsafe.App fn args => match Constr.Unsafe.kind fn with
      | Constr.Unsafe.LetIn binder value body =>
          let arguments := Array.map (Constr.Unsafe.liftn 1 1) args in
          let inner := Constr.Unsafe.make (Constr.Unsafe.App body arguments) in
          Constr.Unsafe.make (Constr.Unsafe.LetIn binder value inner)
      | _ => term
      end
  | _ => term
  end.

Local Ltac2 rec keep_source_lets term :=
  match Constr.Unsafe.kind term with
  | Constr.Unsafe.LetIn _ value body =>
      lazy_match! value with
      | @sourceValue _ _ => Constr.Unsafe.map keep_source_lets term
      | _ => keep_source_lets (Constr.Unsafe.substnl [value] 0 body)
      end
  | _ => float_source_let (Constr.Unsafe.map keep_source_lets term)
  end.

Local Ltac2 rec specialize_command term :=
  let reduced := eval cbv beta iota delta [
    immediateValue bindingOf atCurrentTarget BlockExecution.runWith BlockExecution.run BlockExecution.execute BlockExecution.Targets
    BlockExecution.pureLet BlockExecution.give BlockExecution.allocate BlockExecution.assign
    BlockExecution.writeCell BlockExecution.writePair BlockExecution.assignTargets
    BlockExecution.bindAtType BlockExecution.bindBlock BlockExecution.yieldValue ActionSequencing.pureTerminal
    BlockExecution.finish BlockExecution.breakLoop BlockExecution.continueLoop
    BlockExecution.leaveScope BlockExecution.followBranch BlockExecution.branchTargets
    BlockExecution.branchPlace BlockExecution.jumpType BlockExecution.Iterating
    ActionSequencing.withBinding ActionSequencing.assignWith ActionSequencing.declareLocal
    ActionSequencing.pureInitializer ActionSequencing.bindInitializer ActionSequencing.withInitializer
    ActionSequencing.capturedValue ActionSequencing.capturedInput ActionSequencing.localValue
    LocalState.snapshotAt LocalState.cellValue LocalState.olderCells
    LocalState.read LocalState.load LocalState.store LocalState.earlierSlot LocalState.newestSlot
    FiniteIteration.loopThen FiniteIteration.forCursor
    FiniteIteration.forWitnessed FiniteIteration.forWitnessedZip FiniteIteration.memberCursor
    FiniteIteration.witnessBuilder FiniteIteration.witnessedInterval FiniteIteration.witnessedStepped
    FiniteIteration.buildList FiniteIteration.buildStepped FiniteIteration.buildInterval
    FiniteIteration.listSource FiniteIteration.rangeSource FiniteIteration.steppedSource
    FiniteIteration.delimitedSource FiniteIteration.listEnding FiniteIteration.collectionValue
    FiniteIteration.closedEnding FiniteIteration.rangeStart FiniteIteration.rangeLast
    FiniteIteration.applyCollection FiniteIteration.collectionArgument
    FiniteIteration.cursorBuilder BranchSelection.wholeBranch BranchSelection.withFallback
    BranchSelection.namedConditionWithInitializer
    fst snd
  ] in $term in
  let ready := keep_source_lets reduced in
  if Constr.equal ready reduced then ready else specialize_command ready.

Local Ltac2 specialize_pure start body := Control.refine (fun () =>
  let ready := specialize_command (Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
    (Constr.Pretype.expected_oftype (Control.goal ())) preterm:(
      BlockExecution.runWith $preterm:start (fun _ : BlockExecution.BlockStart =>
        let _ := BlockExecution.blockStart in $preterm:body))) in
  eval cbv beta iota delta [sourceValue] in $ready).

Inductive StraightLinePhase := inspectStatements | emitStatements.
Inductive StraightLine :=
| straightLine
| fallsThrough
| noContinuation
| writesLocal (name : unit -> unit) (tail : StraightLine).
Inductive BranchResult := collectLocals (writes : StraightLine).
Local Polymorphic Definition nativeOwner {A} (_ : A) (_ : unit -> unit) := tt.

Local Ltac2 rec straight_phase hypotheses :=
  match hypotheses with
  | [] => None
  | (_, Some term, _) :: earlier =>
    lazy_match! term with
    | inspectStatements => Some true
    | emitStatements => Some false
    | BlockExecution.blockStart => None
    | BlockExecution.monadicBoundary _ => None
    | _ => straight_phase earlier
    end
  | _ :: earlier => straight_phase earlier
  end.
Ltac2 phase () := straight_phase (List.rev (Control.hyps ())).

Local Ltac2 rec native_owner name hypotheses :=
  match hypotheses with
  | [] => false
  | (_,Some term,_) :: earlier =>
    lazy_match! term with
    | emitStatements => false
    | @nativeOwner _ _ ?token =>
      match Constr.Unsafe.kind token with
      | Constr.Unsafe.Lambda binder _ =>
        if Option.equal Ident.equal (Some name) (Constr.Binder.name binder) then true else native_owner name earlier
      | _ => Control.throw Assertion_failure
      end
    | _ => native_owner name earlier
    end
  | _ :: earlier => native_owner name earlier
  end.

Ltac2 rec written_locals flow names :=
  lazy_match! (Std.eval_hnf flow) with
  | writesLocal ?token ?rest =>
    match Constr.Unsafe.kind token with
    | Constr.Unsafe.Lambda binder _ =>
      let name := Option.get (Constr.Binder.name binder) in
      let names := if List.mem Ident.equal name names then names else name :: names in
      written_locals rest names
    | _ => Control.throw Assertion_failure
    end
  | _ => names
  end.

Ltac2 write_summary names tail :=
  List.fold_right (fun name rest =>
    let binder := Constr.Binder.make (Some name) constr:(unit) in
    let token := Constr.Unsafe.make (Constr.Unsafe.Lambda binder (Constr.Unsafe.make (Constr.Unsafe.Rel 1))) in
    constr:(writesLocal $token $rest)) names tail.

Ltac2 live_writes left right :=
  let names := List.rev (written_locals right (written_locals left [])) in
  List.filter (fun name => native_owner name (List.rev (Control.hyps ()))) names.

Ltac2 rec untouched_owner changed hypotheses :=
  match hypotheses with
  | [] => false
  | (_,Some term,_) :: earlier =>
    lazy_match! term with
    | BlockExecution.blockStart => false
    | BlockExecution.monadicBoundary _ => false
    | @nativeOwner _ _ ?token => match Constr.Unsafe.kind token with
      | Constr.Unsafe.Lambda binder _ =>
        if List.mem Ident.equal (Option.get (Constr.Binder.name binder)) changed
        then untouched_owner changed earlier else true
      | _ => Control.throw Assertion_failure end
    | _ => untouched_owner changed earlier
    end
  | _ :: earlier => untouched_owner changed earlier
  end.

Ltac2 rec branch_outputs hs :=
  match hs with
  | [] => []
  | (_,Some term,_) :: earlier => lazy_match! term with
      | collectLocals ?flow => List.rev (written_locals flow [])
      | emitStatements => []
      | _ => branch_outputs earlier
      end
  | _ :: earlier => branch_outputs earlier
  end.

Ltac2 missing_return () :=
  Control.zero (Invalid_argument (Some (Message.of_string
    "A do block that ends without a return needs a unit result."))).

Ltac2 end_of_branch () :=
  match phase () with
  | Some true => exact fallsThrough
  | Some false =>
    let names := branch_outputs (List.rev (Control.hyps ())) in
    let values := List.fold_right (fun name rest =>
       let value := Control.hyp name in constr:(($value, $rest))) names constr:(tt) in
    Control.once (fun () => Control.plus (fun () => exact $values) (fun error =>
      (* Only the end of the block itself yields no local. *)
      match names with [] => missing_return () | _ => Control.zero error end))
  | None => Control.zero Match_failure
  end.

Ltac2 rec restore_join names values :=
  match names with
  | [] => ()
  | name :: rest =>
    Std.rename [(name, Fresh.in_goal @previous)];
    Std.pose (Some name) constr:(fst $values);
    restore_join rest constr:(snd $values)
  end.

(* A control region returns only the locals it writes. Those names become
   parameters of its continuation, including when all exit values coincide. *)
Ltac2 join_values names region next :=
  let values_type := List.fold_right (fun name tail =>
    let ty := Constr.type (Control.hyp name) in constr:(($ty * $tail)%type)) names constr:(unit) in
  let writes := write_summary names constr:(fallsThrough) in
  let selected := open_constr:((let _ := collectLocals $writes in $preterm:region) : $values_type) in
  let expected := Control.goal () in
  let param := Fresh.in_goal @joined in
  let k := Constr.in_context param values_type (fun () =>
    Std.unify (Control.goal ()) expected;
    restore_join names (Control.hyp param);
    Control.refine (fun () => Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
      (Constr.Pretype.expected_oftype (Control.goal ())) next)) in
  exact ($k $selected).

Local Ltac2 rec drop_unused_lets term :=
  match Constr.Unsafe.kind term with
  | Constr.Unsafe.LetIn binder value body =>
    let body := drop_unused_lets body in
    if Constr.Unsafe.noccurn 1 body then Constr.Unsafe.substnl [value] 0 body
    else Constr.Unsafe.make (Constr.Unsafe.LetIn binder (drop_unused_lets value) body)
  | _ => Constr.Unsafe.map drop_unused_lets term
  end.

Declare Scope native_statement_scope.
Delimit Scope native_statement_scope with native_statement.

Local Ltac2 pure_block start body :=
  (* Inspecting the statement forms substitutes unit for each initializer.
     Only the selected implementation elaborates the written operands. *)
  let direct := Control.once (fun () => Control.plus
    (fun () => let _ := constr:(let _ := BlockExecution.blockStart in
      let _ := inspectStatements in ($preterm:body : StraightLine)) in true)
    (fun _ => false)) in
  if direct then Control.refine (fun () =>
    let term := Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
      (Constr.Pretype.expected_oftype (Control.goal ())) preterm:(
        let _ := BlockExecution.blockStart in let _ := emitStatements in $preterm:body) in
    drop_unused_lets (eval cbv beta iota delta [immediateValue sourceValue] in $term))
  else specialize_pure start body.

Local Notation "'pureBlock' start body" := (ltac2:(pure_block start body))
  (at level 1, start at level 0, body at level 0, only parsing).
Notation "'Id.run' 'do' '{' start body '}'" :=
  (pureBlock start body%native_statement)
  (at level 0, start custom do_start at level 0, body custom do_statements at level 200,
   only parsing).

Notation "'do' '{' start body '}'" := (ltac2:(elaborate_block start body))
  (at level 0, start custom do_start at level 0, body custom do_statements at level 200,
   only parsing).

(* Program must see holes in a Gallina return operand during pretyping. *)
Notation "'Id.run' 'do' '{' 'return' e ; tail '}'" :=
  (let _ := BlockExecution.blockStart in e)
  (at level 0, e constr at level 200, tail custom do_statements at level 200, only parsing).
Notation "'Id.run' 'do' '{' 'return' ; tail '}'" := tt
  (at level 0, tail custom do_statements at level 200, only parsing).

Local Ltac2 elaborate_statement body :=
  lazy_match! goal with
  | [ |- BlockExecution.Command ?place ?state ?result ] =>
      Std.pose (Some (Fresh.in_goal @statement)) constr:(declarationContext $place $state $result)
  | [ |- _ ] => ()
  end;
  Control.refine (fun () =>
    let term := Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
      (Constr.Pretype.expected_oftype (Control.goal ())) body in
    if StatementOperands.monadic_block () then term else specialize_command term).

Notation "body" := (ltac2:(elaborate_statement body))
  (in custom do_statements at level 0, body custom do_statement at level 200, only parsing).

Local Ltac2 scoped_statement body :=
  match phase () with
  | None => elaborate_statement body
  | Some _ => Control.refine (fun () =>
      Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
        (Constr.Pretype.expected_oftype (Std.eval_hnf (Control.goal ()))) body)
  end.
Local Notation "'scopedStatement' body" := (ltac2:(scoped_statement body))
  (at level 1, body at level 0, only parsing).
Notation "body" := (scopedStatement body%native_statement)
  (in custom do_statements at level 0, body custom do_statement at level 200, only parsing) : native_statement_scope.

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
      | _ => Control.once (fun () => Control.plus elaborate_empty_return (fun _ => missing_return ()))
      end
    | BlockExecution.Body _ => exact BlockExecution.finish
    | BlockExecution.Binding _ _ => exact (BlockExecution.yieldValue tt)
    end
  end.

Notation "" := (ltac2:(elaborate_fallthrough ()))
  (in custom do_statements at level 0, only parsing).

Ltac2 scoped_fallthrough () :=
  match phase () with None => elaborate_fallthrough () | _ => end_of_branch () end.
Notation "" := (ltac2:(scoped_fallthrough ()))
  (in custom do_statements at level 0, only parsing) : native_statement_scope.

Notation "'return' e ; tail" := (ltac2:(elaborate_return_operand e))
  (in custom do_statement at level 200, e constr at level 200,
   tail custom do_statements at level 200, only parsing).

Ltac2 loop_exit command statement :=
  Control.once (fun () => Control.plus (fun () => exact $preterm:command)
    (fun _ => Control.zero (Invalid_argument (Some (Message.concat (Message.of_string statement)
      (Message.of_string " needs an enclosing for loop.")))))).

Notation "'break' ; tail" := (ltac2:(loop_exit preterm:(BlockExecution.breakLoop) "A break"))
  (in custom do_statement at level 200, tail custom do_statements at level 200, only parsing).

Notation "'continue' ; tail" := (ltac2:(loop_exit preterm:(BlockExecution.continueLoop) "A continue"))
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
Local Notation "'finishLocal' rest" := (ltac2:(finish_local rest))
  (at level 1, rest at level 0, only parsing).
Notation "'declareLocal' x := e 'in' rest" :=
  (ActionSequencing.declareLocal ltac2:(with_operand_error
    (fun () => apply ActionSequencing.pureInitializer; StatementOperands.elaborate_operand e)
    (fun () => first [ apply ActionSequencing.actionInitializer; NestedActions.elaborate_operand e
                     | NestedActions.elaborate_initializer e ]))
    (fun argument => atCurrentTarget (fun resume =>
      let x := sourceValue (ActionSequencing.capturedValue argument) in resume rest)))
  (at level 200, x name, e at level 200, rest at level 200, only parsing).
Local Notation "'declareSourceLocal' x := e 'in' rest" :=
  (let _ := ltac2:(prepare_local e) in
   let x := ltac2:(initial_value ()) in finishLocal rest)
  (at level 200, x name, e at level 200, rest at level 200, only parsing).

Notation "'let' x := e ; rest" :=
  (freshLocal (fun x : unit => tt) in declareSourceLocal x := e in rest)
  (in custom do_statement at level 200, x constr at level 0 as name, e constr at level 200,
   rest custom do_statements at level 200, only parsing).

Notation "'let' x : T := e ; rest" :=
  (freshLocal (fun x : unit => tt) in declareSourceLocal x := (e : T) in rest)
  (in custom do_statement at level 200, x constr at level 0 as name, T constr at level 200, e constr at level 200,
   rest custom do_statements at level 200, only parsing).

(* A have binds an opaque value. When its type mentions a mutable local the
   value type depends on the cell frame, and only the snapshot initializer of
   a source let can carry that type. *)
Ltac2 have_initializer operand :=
  (* A native block keeps a have opaque by leaving it to the command form. *)
  match phase () with Some _ => Control.zero Match_failure | None => () end;
  let (place, state, result) := current_declaration (List.rev (Control.hyps ())) in
  with_operand_error
    (fun () => Control.refine (fun () => open_constr:(directBinding ((bindingFor $preterm:operand) :
      (_ -> BlockExecution.Command $place $state $result) -> BlockExecution.Command $place $state $result))))
    (fun () => prepare_local operand).

Ltac2 finish_have rest :=
  let source := StatementOperands.notation_binder 1 in
  lazy_match! Constr.type source with
  | DirectBinding _ =>
      let name := take_pending_name () in
      apply (bindingOf $source);
      Std.intro (Some name) None;
      Control.refine (fun () => Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
        (Constr.Pretype.expected_oftype (Control.goal ())) rest)
  | _ => finish_local rest
  end.

Local Notation "'finishHave' rest" := (ltac2:(finish_have rest))
  (at level 1, rest at level 0, only parsing).

Notation "'have' x := e ; rest" :=
  (freshLocal (fun x : unit => tt) in
   let _ := ltac2:(have_initializer e) in
   let x := ltac2:(initial_value ()) in finishHave rest)
  (in custom do_statement at level 200, x ident, e constr at level 200,
   rest custom do_statements at level 200, only parsing).

Notation "'have' x : T := e ; rest" :=
  (freshLocal (fun x : unit => tt) in
   let _ := ltac2:(have_initializer preterm:($preterm:e : $preterm:T)) in
   let x := ltac2:(initial_value ()) in finishHave rest)
  (in custom do_statement at level 200, x ident, T constr at level 200, e constr at level 200,
   rest custom do_statements at level 200, only parsing).

Notation "x := e ; rest" :=
  (BlockExecution.assignTargets ltac2:(StatementOperands.assignment_targets x) (bindingFor e) rest)
  (in custom do_statement at level 200, x constr at level 99, e constr at level 200,
   rest custom do_statements at level 200, only parsing).

Notation "'do' '{' body '}'" := body
  (in custom do_body at level 0, body custom do_statements at level 200, only parsing).

Local Polymorphic Definition checkNativeName (token : unit -> unit) (_ : let hint := token in unit) := tt.
Arguments checkNativeName & token _.

Local Ltac2 check_native_name () :=
  match phase () with
  | Some false =>
    let hint := Fresh.in_goal @name in Std.intro (Some hint) None;
    match Constr.Unsafe.kind (Option.get (Control.hyp_value hint)) with
    | Constr.Unsafe.Lambda binder _ =>
      match Constr.Binder.name binder with
      | Some name => if native_owner name (List.rev (Control.hyps ())) then
          Control.throw_invalid_argument "Cannot shadow mutable local in this block." else ()
      | None => ()
      end
    | _ => Control.throw Assertion_failure
    end
  | _ => ()
  end; exact tt.

Notation "'freshSourceName' token 'in' body" := (freshLocal token in
  let _ := checkNativeName token ltac2:(check_native_name ()) in body)
  (at level 200, token at level 0, body at level 200, only parsing).

Local Ltac2 prepare_scoped operand :=
  match phase () with Some true => exact (immediate tt) | _ => prepare_local operand end.
Local Ltac2 finish_mutable body :=
  let name := match List.rev (Control.hyps ()) with
    | (name,Some _,_) :: _ => name
    | _ => Control.throw_invalid_argument "Missing mutable declaration."
    end in
  let rest () := Control.refine (fun () => Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
    (Constr.Pretype.expected_oftype (Control.goal ())) body) in
  let binder := Constr.Binder.make (Some name) constr:(unit) in
  let token := Constr.Unsafe.make (Constr.Unsafe.Lambda binder (Constr.Unsafe.make (Constr.Unsafe.Rel 1))) in
  match phase () with
  | Some _ =>
    let value := Control.hyp name in Std.pose None constr:(nativeOwner $value $token); rest ()
  | None =>
    let source := StatementOperands.notation_binder 1 in
    let saved := Fresh.in_goal @initial in Std.rename [(name,saved)];
    let allocate initial :=
      apply (BlockExecution.allocate (fun _ => $initial));
      Std.intro (Some name) None; Std.intro None None;
      let addr := Control.hyp name in Std.pose None constr:(LocalState.register $addr $token);
      rest () in
    lazy_match! Constr.type source with
    | Immediate _ => allocate (Control.hyp saved)
    | forall _ : _, _ =>
      apply BlockExecution.forwardApplication;
      let entry := StatementOperands.fresh_beside name @entry in Std.intro (Some entry) None;
      let scope := Control.hyp entry in
      apply (BlockExecution.invokeForwarded $scope);
      allocate constr:($source (BlockExecution.forwardCells _ _ _ $scope))
    | ActionSequencing.Initializer _ _ _ _ =>
      apply (ActionSequencing.bindInitializer $source);
      let arg := StatementOperands.fresh_beside name @captured in Std.intro (Some arg) None;
      let input := Control.hyp arg in allocate constr:(ActionSequencing.localValue $source $input)
    end
  end.

Local Notation "'finishMutable' rest" := (ltac2:(finish_mutable rest))
  (at level 1, rest at level 0, only parsing).

Local Notation "'scopedLocal' x := e 'in' rest" :=
  (freshSourceName (fun x : unit => tt) in
   let _ := ltac2:(prepare_scoped e) in
   let x := ltac2:(initial_value ()) in finishLocal rest)
  (at level 200, x name, e at level 200, rest at level 200, only parsing).
Local Notation "'scopedMutable' x := e 'in' rest" :=
  (freshSourceName (fun x : unit => tt) in
   let _ := ltac2:(prepare_scoped e) in
   let x := ltac2:(initial_value ()) in finishMutable rest)
  (at level 200, x ident, e at level 200, rest at level 200, only parsing).

Notation "'let' 'mut' x := e ; rest" := (scopedMutable x := e in rest%native_statement)
  (in custom do_statement at level 200, x ident, e constr at level 200,
   rest custom do_statements at level 200, only parsing) : native_statement_scope.
Notation "'let' 'mut' x : T := e ; rest" := (scopedMutable x := (e : T) in rest%native_statement)
  (in custom do_statement at level 200, x ident, T constr at level 200, e constr at level 200,
   rest custom do_statements at level 200, only parsing) : native_statement_scope.
Notation "'let' x := e ; rest" := (scopedLocal x := e in rest%native_statement)
  (in custom do_statement at level 200, x constr at level 0 as name, e constr at level 200,
   rest custom do_statements at level 200, only parsing) : native_statement_scope.
Notation "'let' x : T := e ; rest" := (scopedLocal x := (e : T) in rest%native_statement)
  (in custom do_statement at level 200, x constr at level 0 as name, T constr at level 200, e constr at level 200,
   rest custom do_statements at level 200, only parsing) : native_statement_scope.

Local Ltac2 scoped_return operand :=
  match phase () with
  | Some true => exact straightLine
  | Some false => Control.refine (fun () => Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
      (Constr.Pretype.expected_oftype (Control.goal ())) operand)
  | None => elaborate_return_operand operand
  end.
Notation "'return' e ; tail" := (ltac2:(scoped_return e))
  (in custom do_statement at level 200, e constr at level 200,
   tail custom do_statements at level 200, only parsing) : native_statement_scope.

Local Ltac2 scoped_assign target source rest :=
  match phase () with
  | Some checking =>
    let cell := Constr.pretype target in
    match Constr.Unsafe.kind cell with
    | Constr.Unsafe.Var name =>
      if checking then (
        let tail := Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
          (Constr.Pretype.expected_oftype constr:(StraightLine)) rest in
        let flow := write_summary [name] tail in exact $flow)
      else (
        if native_owner name (List.rev (Control.hyps ())) then ()
        else Control.throw_invalid_argument "Assignment needs a mutable local in this block.";
        let value := Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
          (Constr.Pretype.expected_oftype (Std.eval_hnf (Constr.type cell))) source in
        let updated := Fresh.in_goal @updated in Std.pose (Some updated) value;
        Std.rename [(name, Fresh.in_goal @previous)]; Std.rename [(updated,name)];
        Control.refine (fun () => Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
          (Constr.Pretype.expected_oftype (Control.goal ())) rest))
    | _ => Control.zero Match_failure
    end
  | None => exact (BlockExecution.assignTargets ltac2:(StatementOperands.assignment_targets target)
      (bindingFor $preterm:source) $preterm:rest)
  end.
Local Notation "'scopedAssign' x e rest" := (ltac2:(scoped_assign x e rest))
  (at level 1, x at level 0, e at level 0, rest at level 0, only parsing).
Notation "x := e ; rest" := (scopedAssign x e rest%native_statement)
  (in custom do_statement at level 200, x constr at level 99, e constr at level 200,
   rest custom do_statements at level 200, only parsing) : native_statement_scope.
