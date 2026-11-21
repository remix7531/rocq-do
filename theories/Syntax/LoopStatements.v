(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

Set Universe Polymorphism.
Unset Universe Minimization ToSet.

From Do.Syntax Require Import Blocks StatementOperands.
From Do.Semantics Require Import FiniteIteration.
From Stdlib Require Import List PeanoNat.
From Ltac2 Require Import Ltac2.

(* Collection expressions are evaluated once, before the first iteration.
   Natural number scopes on range endpoints are independent of the caller's
   arithmetic scope. *)
Declare Custom Entry do_collection.
Declare Custom Entry do_collection_arguments.
Declare Custom Entry do_collection_delimiter.

Declare Scope do_collection_scope.
Delimit Scope do_collection_scope with do_collection.
Notation "first '...=' last" := (closedRange first%nat last%nat)
  (at level 70, only parsing) : do_collection_scope.

Notation "'do'" := loopBody (in custom do_collection_delimiter at level 0, only parsing).
Notation "," := nextBinder (in custom do_collection_delimiter at level 0, only parsing).

Local Notation "'collectionEnding' delimiter" :=
  (ltac2:(let source := StatementOperands.notation_binder 0 in
    lazy_match! Constr.type source with
    | ClosedRange => Control.refine (fun () => open_constr:(closedEnding $preterm:delimiter $source))
    | _ => Control.refine (fun () => open_constr:(listEnding $preterm:delimiter $source))
    end))
  (at level 1, delimiter at level 0, only parsing).

Notation "'do'" := (fun _ => collectionEnding loopBody)
  (in custom do_collection_arguments at level 0, only parsing).
Notation "," := (fun _ => collectionEnding nextBinder)
  (in custom do_collection_arguments at level 0, only parsing).

Local Set Warnings "-level-0-notation-not-closed".
Local Set Warnings "-postfix-notation-not-level-1".
Notation "arg more" := (collectionArgument arg more)
  (in custom do_collection_arguments at level 0, arg constr at level 0,
   more custom do_collection_arguments at level 0, only parsing).

Notation "xs args" := (applyCollection xs%do_collection args)
  (in custom do_collection at level 0, xs constr at level 0,
   args custom do_collection_arguments at level 0, only parsing).

Notation "[ ] sep" := (delimitedSource sep (listSource nil))
  (in custom do_collection at level 0, sep custom do_collection_delimiter at level 0, only parsing).

Notation "[ x , .. , y ] sep" := (delimitedSource sep (listSource (cons x .. (cons y nil) ..)))
  (in custom do_collection at level 0, x constr at level 99, y constr at level 99,
   sep custom do_collection_delimiter at level 0, only parsing).

Notation "[ a : b ] sep" := (delimitedSource sep (rangeSource a%nat b%nat))
  (in custom do_collection at level 0, a constr at level 99, b constr at level 99,
   sep custom do_collection_delimiter at level 0, only parsing).

Notation "[ : b ] sep" := (delimitedSource sep (rangeSource 0 b%nat))
  (in custom do_collection at level 0, b constr at level 99,
   sep custom do_collection_delimiter at level 0, only parsing).

Local Ltac2 positive_stride () :=
  first [ apply Nat.lt_0_succ | Control.throw_invalid_argument "A finite range requires a provably positive nat stride." ].

Notation "[ a : b : s ] sep" := (delimitedSource sep (steppedSource a%nat b%nat s%nat ltac2:(positive_stride ())))
  (in custom do_collection at level 0, a constr at level 99, b constr at level 99,
   s constr at level 200, sep custom do_collection_delimiter at level 0, only parsing).

Notation "[ : b : s ] sep" := (delimitedSource sep (steppedSource 0 b%nat s%nat ltac2:(positive_stride ())))
  (in custom do_collection at level 0, b constr at level 99, s constr at level 200,
   sep custom do_collection_delimiter at level 0, only parsing).

Declare Custom Entry do_loop.
Declare Custom Entry do_zip_tail.

Notation "i 'in' xs '{' body '}'" :=
  (fun rest => withOperand (collectionValue loopBody (xs FiniteIteration.cursorBuilder))
    (fun items => FiniteIteration.forCursor items (fun i => freshLocal (fun i : unit => tt) in body) rest))
  (in custom do_loop at level 0, i name, xs custom do_collection at level 0,
   body custom do_statements at level 200, only parsing).

Notation "( p , q ) 'in' xs '{' body '}'" :=
  (fun rest => withOperand (collectionValue loopBody (xs cursorBuilder))
    (fun items => forCursor items (fun item => patternScope
      match item with (p, q) => patternBody body end) rest))
  (in custom do_loop at level 0, p pattern at level 200, q pattern at level 200,
   xs custom do_collection at level 0, body custom do_statements at level 200, only parsing).

Notation "( p ) 'in' xs '{' body '}'" :=
  (fun rest => withOperand (collectionValue loopBody (xs cursorBuilder))
    (fun items => forCursor items (fun item => patternScope match item with p => patternBody body end) rest))
  (in custom do_loop at level 0, p pattern at level 200, xs custom do_collection at level 0,
   body custom do_statements at level 200, only parsing).

Inductive Columns (place : BlockExecution.Place) (State Result : Type) : Type :=
| lastColumn {A} (source : ActionSequencing.Initializer place State Result (Cursor A))
    (body : A -> BlockExecution.Command BlockExecution.Iterating State Result)
| moreColumns {A} (source : ActionSequencing.Initializer place State Result (Cursor A))
    (tail : A -> Columns place State Result).
Arguments lastColumn {place State Result A} & source body.
Arguments moreColumns {place State Result A} & source tail.

Polymorphic Inductive OuterBinding := missingBinding | savedBinding {A : Type} (value : A).
Inductive ColumnBoundary : Set := columnBoundary.
Local Polymorphic Definition columnScope {A} (_ : A) (_ : OuterBinding) := columnBoundary.

Local Ltac2 rec restore_outer_bindings hypotheses :=
  match hypotheses with
  | [] => ()
  | (_, Some definition, _) :: rest => lazy_match! definition with
    | @columnScope _ ?binder ?previous =>
        match Constr.Unsafe.kind binder with
        | Constr.Unsafe.Var name =>
            let saved := Std.eval_hnf previous in
            Std.rename [(name, Fresh.in_goal @iterationValue)];
            lazy_match! saved with
            | @savedBinding _ ?value => Std.pose (Some name) value
            | missingBinding => ()
            end
        | _ => Control.throw Assertion_failure
        end;
        restore_outer_bindings rest
    | _ => restore_outer_bindings rest
    end
  | _ :: rest => restore_outer_bindings rest
  end.

Local Polymorphic Definition captureOuter (hint : unit -> unit)
    (capture : let name := hint in OuterBinding) := capture.
Arguments captureOuter & hint capture.

Local Ltac2 save_outer_binding () :=
  let hint := Fresh.in_goal @columnName in
  Std.intro (Some hint) None;
  let name := match Constr.Unsafe.kind (Option.get (Control.hyp_value hint)) with
    | Constr.Unsafe.Lambda binder _ => Constr.Binder.name binder
    | _ => Control.throw Assertion_failure
    end in
  restore_outer_bindings (List.rev (Control.hyps ()));
  match name with
  | None => exact missingBinding
  | Some id =>
      match List.find_opt (fun h => let (name, _, _) := h in Ident.equal id name) (Control.hyps ()) with
      | Some _ => let value := Control.hyp id in exact (savedBinding $value)
      | None => match Env.get [id] with
        | Some reference => let value := Env.instantiate reference in exact (savedBinding $value)
        | None => exact missingBinding
        end
      end
  end.

Local Notation "'outerBinding' hint" := (captureOuter hint ltac2:(save_outer_binding ()))
  (at level 1, hint at level 0, only parsing).

Local Notation "'bindColumn' x 'in' tail" :=
  (let previous := outerBinding (fun x : unit => tt) in
   fun x => freshLocal (fun x : unit => tt) in let scope := columnScope x previous in tail)
  (at level 200, x name, tail at level 200, only parsing).

Local Notation "'columnOf' delimiter xs" :=
  (ltac2:(restore_outer_bindings (List.rev (Control.hyps ()));
    NestedActions.elaborate_proof_initializer (fun flags expected =>
    Constr.Pretype.pretype flags expected preterm:(collectionValue $preterm:delimiter ($preterm:xs FiniteIteration.cursorBuilder)))))
  (at level 1, delimiter at level 0, xs at level 0, only parsing).

Notation "j 'in' ys '{' body '}'" :=
  (lastColumn (columnOf loopBody ys) (fun j => freshLocal (fun j : unit => tt) in body))
  (in custom do_zip_tail at level 0, j name, ys custom do_collection at level 0,
   body custom do_statements at level 200, only parsing).

Notation "j 'in' ys tail" :=
  (moreColumns (columnOf nextBinder ys) (bindColumn j in tail))
  (in custom do_zip_tail at level 0, j name, ys custom do_collection at level 0,
   tail custom do_zip_tail at level 0, only parsing).

Local Definition ZipCommand {place State Result}
    (rest : BlockExecution.Command place State Result) (columns : Columns place State Result) :=
  BlockExecution.Command place State Result.

Local Ltac2 rec lambda_parts fn :=
  match Constr.Unsafe.kind fn with
  | Constr.Unsafe.Lambda binder body => (binder, body)
  | Constr.Unsafe.LetIn _ value body => lambda_parts (Constr.Unsafe.substnl [value] 0 body)
  | _ => Control.throw Assertion_failure
  end.

(* The source of a later collection is outside every earlier iteration binder. *)
Local Ltac2 independent_source source :=
  if Constr.Unsafe.is_closed source then source
  else Control.throw_invalid_argument "A zipped collection cannot use an earlier iteration binder.".

Local Ltac2 rec split_columns columns :=
  match Constr.Unsafe.kind columns with
  | Constr.Unsafe.LetIn _ value body => split_columns (Constr.Unsafe.substnl [value] 0 body)
  | _ => lazy_match! columns with
    | @lastColumn _ _ _ _ ?source ?body => ([independent_source source], body)
    | @moreColumns _ _ _ _ ?source ?tail =>
        let (binder, inner) := lambda_parts tail in
        let (sources, body) := split_columns inner in
        (independent_source source :: sources, Constr.Unsafe.make (Constr.Unsafe.Lambda binder body))
    end
  end.

Local Ltac2 rec initialize_columns sources ready :=
  match sources with
  | [] => ready []
  | source :: later =>
      lazy_match! Constr.type source with
      | ActionSequencing.Initializer _ _ _ ?value =>
          let name := Fresh.in_goal @collection in
          let next := Constr.in_context name value (fun () =>
            let program := initialize_columns later (fun values => ready (Control.hyp name :: values)) in
            exact $program) in
          constr:(ActionSequencing.withInitializer $source $next)
      end
  end.

Local Ltac2 rec zipped_cursor values :=
  match values with
  | [] => Control.throw Assertion_failure
  | head :: tail => match tail with
      | [] => head
      | _ => let later := zipped_cursor tail in constr:(zipCursors $head $later)
      end
  end.

Local Ltac2 rec apply_row body values row :=
  match values with
  | [] => Control.throw Assertion_failure
  | _ :: tail => match tail with
      | [] => constr:($body $row)
      | _ => apply_row constr:($body (fst $row)) tail constr:(snd $row)
      end
  end.

Local Ltac2 row_function cursor body values :=
  lazy_match! Constr.type cursor with
  | Cursor ?item =>
    let name := Fresh.in_goal @row in
    Constr.in_context name item (fun () =>
      let program := apply_row body values (Control.hyp name) in exact $program)
  end.

Local Ltac2 rec member_row_function cursor body values remaining :=
  if Int.equal remaining 0 then row_function cursor body values
  else match Constr.Unsafe.kind (Std.eval_hnf (Constr.type body)) with
    | Constr.Unsafe.Prod binder _ =>
        let name := Fresh.in_goal @argument in
        Constr.in_context name (Constr.Binder.type binder) (fun () =>
          let value := Control.hyp name in
          let work := member_row_function cursor constr:($body $value) values (Int.sub remaining 1) in
          exact $work)
    | _ => Control.throw Assertion_failure
    end.

Local Ltac2 compile_zip () :=
  lazy_match! goal with
  | [ |- @ZipCommand _ _ _ ?rest ?columns ] =>
      let (sources, body) := split_columns columns in
      match sources with
      | [] => Control.throw Assertion_failure
      | first :: later =>
        let program := initialize_columns (List.append later [first]) (fun collected =>
          let values := List.last collected :: List.removelast collected in
          let cursor := zipped_cursor values in
          let next := row_function cursor body values in
          constr:(forCursor $cursor $next $rest)) in
        exact $program
      end
  end.

Notation "i 'in' xs tail" :=
  (fun rest => (ltac2:(compile_zip ()) :
    ZipCommand rest (moreColumns (columnOf nextBinder xs) (bindColumn i in tail))))
  (in custom do_loop at level 0, i name, xs custom do_collection at level 0,
   tail custom do_zip_tail at level 0, only parsing).

Notation "h : i 'in' xs '{' body '}'" :=
  (fun rest => FiniteIteration.forWitnessed
    ltac2:(NestedActions.elaborate_proof_initializer (fun flags expected =>
      Constr.Pretype.pretype flags expected preterm:(collectionValue loopBody ($preterm:xs FiniteIteration.witnessBuilder))))
    (fun _ i h => freshLocal (fun i : unit => tt) in freshLocal (fun h : unit => tt) in body) rest)
  (in custom do_loop at level 0, h name, i name, xs custom do_collection at level 0,
   body custom do_statements at level 200, only parsing).

Local Definition MemberZipCommand {place State Result A}
    (rest : BlockExecution.Command place State Result)
    (source : ActionSequencing.Initializer place State Result (Witnessed A))
    (columns : forall input x, In x (enumeration (ActionSequencing.localValue source input) tt) ->
       Columns place State Result) :=
  BlockExecution.Command place State Result.

Local Ltac2 compile_member_zip () :=
  lazy_match! goal with
  | [ |- @MemberZipCommand _ _ _ _ ?rest ?source ?columns ] =>
    let (input, tail) := lambda_parts columns in
    let (item, tail) := lambda_parts tail in
    let (proof, inner) := lambda_parts tail in
    let (sources, body) := split_columns inner in
    let wrap binder body := Constr.Unsafe.make (Constr.Unsafe.Lambda binder body) in
    let body := wrap input (wrap item (wrap proof body)) in
    let program := initialize_columns sources (fun values =>
      let cursor := zipped_cursor values in
      let consume := member_row_function cursor body values 3 in
      constr:(forWitnessedZip $cursor $source $consume $rest)) in
    exact $program
  end.

Notation "h : i 'in' xs tail" :=
  (fun rest => (ltac2:(compile_member_zip ()) : MemberZipCommand rest
    ltac2:(NestedActions.elaborate_proof_initializer (fun flags expected =>
      Constr.Pretype.pretype flags expected preterm:(collectionValue nextBinder ($preterm:xs FiniteIteration.witnessBuilder))))
    (fun _ =>
      let outerItem := outerBinding (fun i : unit => tt) in
      let outerProof := outerBinding (fun h : unit => tt) in
      fun i h => freshLocal (fun i : unit => tt) in freshLocal (fun h : unit => tt) in
        let itemScope := columnScope i outerItem in
        let proofScope := columnScope h outerProof in tail)))
  (in custom do_loop at level 0, h name, i name, xs custom do_collection at level 0,
   tail custom do_zip_tail at level 0, only parsing).

Notation "'for' loop ; rest" := (FiniteIteration.loopThen loop rest)
  (in custom do_statement at level 200, loop custom do_loop at level 0,
   rest custom do_statements at level 200, only parsing).

Declare Scope native_loop_scope.
Delimit Scope native_loop_scope with native_loop.
Local Definition loopContext (_ : BlockExecution.Place) (_ _ : Type) := tt.
Local Ltac2 rec loop_context hypotheses :=
  match hypotheses with
  | [] => Control.throw_invalid_argument "Missing loop context."
  | (_,Some term,_) :: earlier =>
    lazy_match! term with
    | loopContext ?place ?state ?result => (place,state,result)
    | _ => loop_context earlier end
  | _ :: earlier => loop_context earlier
  end.

Local Ltac2 prepare_cursor operand :=
  match Blocks.phase () with
  | Some true => exact tt
  | Some false => Control.refine (fun () =>
      Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
        Constr.Pretype.expected_without_type_constraint operand)
  | None =>
    let (place,state,result) := loop_context (List.rev (Control.hyps ())) in
    eexact ((ltac2:(NestedActions.elaborate_proof_initializer (fun flags expected =>
      Constr.Pretype.pretype flags expected operand))) : ActionSequencing.Initializer $place $state $result (Cursor _))
  end.

Local Ltac2 compile_row body :=
  let index := match List.rev (Control.hyps ()) with
    | (name,Some _,_) :: _ => name
    | _ => Control.throw_invalid_argument "Missing loop binder."
    end in
  match Blocks.phase () with
  | Some true => eexact $preterm:body
  | Some false =>
    let cursor := StatementOperands.notation_binder 1 in
    lazy_match! (Std.eval_hnf (Constr.type cursor)) with
    | Cursor ?element =>
      let names := Blocks.branch_outputs (List.rev (Control.hyps ())) in
      let initial := List.fold_right (fun name tail => let v := Control.hyp name in constr:(($v,$tail)))
        names constr:(tt) in
      let state := Constr.type initial in
      Std.rename [(index,Fresh.in_goal @pendingIndex)];
      let step := Constr.in_context index element (fun () =>
        let frame := Fresh.in_goal @carried in
        let row := Constr.in_context frame state (fun () =>
          Std.unify (Control.goal ()) state;
          Blocks.restore_join names (Control.hyp frame);
          Control.refine (fun () => Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
            (Constr.Pretype.expected_oftype (Control.goal ())) body)) in
        exact $row) in
      exact (@traverseCursor $element $state $state (fun item carried next _ => next ($step item carried))
        $cursor $initial (fun final => final))
    end
  | None =>
    let source := StatementOperands.notation_binder 1 in
    lazy_match! Constr.type source with
    | ActionSequencing.Initializer _ ?state ?result (Cursor ?element) =>
      Std.rename [(index,Fresh.in_goal @pendingIndex)];
      let row := Constr.in_context index element (fun () =>
        Std.unify (Control.goal ()) constr:(BlockExecution.Command BlockExecution.Iterating $state $result);
        Control.refine (fun () => Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
          (Constr.Pretype.expected_oftype (Control.goal ())) body)) in
      eexact (fun rest => ActionSequencing.withInitializer $source (fun cursor => forCursor cursor $row rest))
    end
  end.

Local Notation "'prepareCursor' value" := (ltac2:(prepare_cursor value))
  (at level 1, value at level 0, only parsing).
Local Notation "'compileRow' body" := (ltac2:(compile_row body))
  (at level 1, body at level 0, only parsing).
Notation "i 'in' xs '{' body '}'" :=
  (freshSourceName (fun i : unit => tt) in
   let _ := prepareCursor (collectionValue loopBody (xs cursorBuilder)) in
   let i := tt in compileRow body%native_statement)
  (in custom do_loop at level 0, i name, xs custom do_collection at level 0,
   body custom do_statements at level 200, only parsing) : native_loop_scope.

Local Ltac2 rec simple_iteration flow :=
  lazy_match! (Std.eval_hnf flow) with
  | Blocks.writesLocal _ ?rest => simple_iteration rest
  | Blocks.fallsThrough => ()
  | _ => Control.zero Match_failure
  end.

Local Ltac2 scoped_loop loop rest :=
  match Blocks.phase () with
  | None => lazy_match! (Std.eval_hnf (Control.goal ())) with
    | BlockExecution.Command ?place ?state ?result =>
      eexact (@loopThen $place $state $result
        (let _ := loopContext $place $state $result in $preterm:loop) $preterm:rest)
    end
  | Some checking =>
    let flow := constr:(let _ := Blocks.inspectStatements in ($preterm:loop : Blocks.StraightLine)) in
    simple_iteration flow;
    let changed := Blocks.written_locals flow [] in
    if Blocks.untouched_owner changed (List.rev (Control.hyps ())) then () else Control.zero Match_failure;
    if checking then (
      let tail := constr:(($preterm:rest : Blocks.StraightLine)) in
      let shape := Blocks.write_summary (List.rev changed) tail in exact $shape)
    else Blocks.join_values (Blocks.live_writes flow constr:(Blocks.fallsThrough)) loop rest
  end.
Local Notation "'scopedLoop' loop rest" := (ltac2:(scoped_loop loop rest))
  (at level 1, loop at level 0, rest at level 0, only parsing).
Notation "'for' loop ; rest" := (scopedLoop (loop%native_loop) (rest%native_statement))
  (in custom do_statement at level 200, loop custom do_loop at level 0,
   rest custom do_statements at level 200, only parsing) : native_statement_scope.
