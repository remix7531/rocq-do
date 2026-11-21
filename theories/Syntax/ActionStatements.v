(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

From Do.Semantics Require Import ActionSequencing.
From Do.Syntax Require Import Blocks StatementOperands ForwardedActions NestedActions.
From Ltac2 Require Import Ltac2.

Declare Custom Entry do_action_tail.

Declare Custom Entry do_action_operand.

Local Set Warnings "-level-0-notation-not-closed".

Local Ltac2 needs_monad result :=
  if Constr.is_evar (Std.eval_hnf result) then true
  else let (monad, _) := NestedActions.result_application result in
       Constr.is_evar (Std.eval_hnf monad).

(* A concrete action determines the monad even when the caller supplied no
   result type. Its element and the enclosing return type may differ. *)
Local Ltac2 infer_monad_from_action state result operand :=
  let frame := Fresh.in_goal @frame in
  let reader := Constr.in_context frame state (fun () =>
    StatementOperands.read_cells (Control.hyp frame);
    let action := Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
      Constr.Pretype.expected_without_type_constraint operand in exact $action) in
  lazy_match! (Constr.type reader) with
  | _ -> ?action =>
    let (monad, _) := NestedActions.result_application action in
    let output := open_constr:(_ : Type) in
    Std.unify result open_constr:($monad $output);
    (monad, output, reader)
  end.

Local Ltac2 elaborate_bound_action operand :=
  lazy_match! goal with
  | [ |- BlockExecution.Command ?place ?state ?result ] =>
    if needs_monad result then
      let (monad, output, reader) := infer_monad_from_action state result operand in
      exact (@ActionSequencing.terminal $monad _ $state $output $place $reader)
    else first [ apply ActionSequencing.terminal; NestedActions.elaborate_action operand
               | apply ActionSequencing.initializedTerminal; NestedActions.elaborate_initializer operand ]
  end.

Notation "e" := (ltac2:(if StatementOperands.monadic_block () then elaborate_bound_action e
  else exact (ActionSequencing.pureTerminal (readOperand $preterm:e))))
  (in custom do_action_operand at level 0, e constr at level 200, only parsing).

Notation "'return' e" := (ltac2:(Blocks.elaborate_return_operand e))
  (in custom do_action_operand at level 0, e constr at level 200, only parsing).

Notation "'do' '{' body '}'" := body
  (in custom do_action_operand at level 0, body custom do_statements at level 200, only parsing).

Declare Custom Entry do_operand_branch.

Notation "'{' body '}'" := body
  (in custom do_operand_branch at level 0, body custom do_statements at level 200, only parsing).

Notation "action" := action
  (in custom do_operand_branch at level 0, action custom do_action_operand at level 0, only parsing).

Notation "'if' c 'then' yes 'else' no" :=
  (withOperand (conditionValue c) (fun flag : bool => if flag then yes else no))
  (in custom do_action_operand at level 0, c constr at level 200,
   yes custom do_operand_branch at level 0, no custom do_operand_branch at level 0, only parsing).

Notation "'return' e" := (capturedControl (ltac2:(Blocks.elaborate_return_operand e)))
  (in custom do_nested_operand at level 0, e constr at level 200, only parsing).

Notation "'do' '{' body '}'" := (capturedControl body)
  (in custom do_nested_operand at level 0, body custom do_statements at level 200, only parsing).

Notation "'if' c 'then' yes 'else' no" :=
  (capturedControl (withOperand (conditionValue c) (fun flag : bool => if flag then yes else no)))
  (in custom do_nested_operand at level 0, c constr at level 200,
   yes custom do_operand_branch at level 0, no custom do_operand_branch at level 0, only parsing).

Notation "'let' x <- e ; rest" :=
  (BlockExecution.bindBlock e (fun x => freshLocal (fun x : unit => tt) in rest))
  (in custom do_statement at level 200, x constr at level 0 as name, e custom do_action_operand at level 0,
   rest custom do_statements at level 200, only parsing).

Notation "'let' x := <- e ; rest" :=
  (BlockExecution.bindBlock e (fun x => freshLocal (fun x : unit => tt) in rest))
  (in custom do_statement at level 200, x constr at level 0 as name, e custom do_action_operand at level 0,
   rest custom do_statements at level 200, only parsing).

Notation "'return' <- e ; tail" := (ltac2:(Blocks.elaborate_return_operand e))
  (in custom do_statement at level 200, e custom do_nested_operand at level 0,
   tail custom do_statements at level 200, only parsing).

Notation "'let' 'mut' x <- e ; rest" :=
  (BlockExecution.bindBlock e (fun value => BlockExecution.allocate (fun _ => value) (ownedMutable x in rest)))
  (in custom do_statement at level 200, x ident, e custom do_action_operand at level 0,
   rest custom do_statements at level 200, only parsing).

Notation "x <- e ; rest" :=
  (BlockExecution.assignTargets ltac2:(StatementOperands.assignment_targets x) (BlockExecution.bindBlock e) rest)
  (in custom do_statement at level 200, x constr at level 99, e custom do_action_operand at level 0,
   rest custom do_statements at level 200, only parsing).

Declare Custom Entry do_direct_return.

Notation "" := (ltac2:(Blocks.elaborate_empty_return ()))
  (in custom do_direct_return at level 0, only parsing).

Notation "e" := (ltac2:(Blocks.elaborate_return_operand e))
  (in custom do_direct_return at level 0, e constr at level 200, only parsing).

(* An unconditional return ends the control region. Its unused binder has no
   element type and its tail may contain names that Lean never resolves. *)
Notation "'let' x <- 'return' exit ; rest" :=
  (freshLocal (fun x : unit => tt) in exit)
  (in custom do_statement at level 200, x constr at level 0 as name, exit custom do_direct_return at level 0,
   rest custom do_statements at level 200, only parsing).

Notation "'let' 'mut' x <- 'return' exit ; rest" :=
  (freshLocal (fun x : unit => tt) in exit)
  (in custom do_statement at level 200, x ident, exit custom do_direct_return at level 0,
   rest custom do_statements at level 200, only parsing).

Notation "x <- 'return' exit ; rest" :=
  (ltac2:(let command := Control.goal () in
    let _ := constr:(ltac2:(StatementOperands.assignment_targets x) : _ -> $command -> $command) in
    exact $preterm:exit))
  (in custom do_statement at level 200, x constr at level 99, exit custom do_direct_return at level 0,
   rest custom do_statements at level 200, only parsing).

Notation "" := None (in custom do_action_tail at level 0, only parsing).

Notation "rest" := (ltac2:(lazy_match! goal with
  | [ |- option ?target ] => exact (@Some $target $preterm:rest)
  end))
  (in custom do_action_tail at level 0, rest custom do_statement at level 200, only parsing).

(* The operand is an action of the block monad whose result is not unit when
   it is rejected as a statement and accepted at an open result type. *)
Local Ltac2 discards_result operand :=
  Control.once (fun () => Control.plus (fun () =>
    lazy_match! goal with
    | [ |- ActionSequencing.StatementAction _ ?state ?monad _ ?expected ] =>
      lazy_match! (Std.eval_hnf expected) with unit => () end;
      let frame := Fresh.in_goal @frame in
      let value := open_constr:(_ : Type) in
      let _ := Constr.in_context frame state (fun () =>
        StatementOperands.read_cells (Control.hyp frame);
        let action := Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
          (Constr.Pretype.expected_oftype constr:($monad $value)) operand in exact $action) in
      true
    end) (fun _ => false)).

Local Ltac2 statement_action operand :=
  StatementOperands.require_monadic ();
  Control.once (fun () => Control.plus (fun () =>
    first [ apply ActionSequencing.ordinary; NestedActions.elaborate_action operand
          | apply ActionSequencing.forwarded; apply ActionSequencing.initializedTerminal;
            NestedActions.elaborate_initializer operand
          | apply ActionSequencing.forwarded; ForwardedActions.elaborate_wrapper operand ])
    (fun error =>
      if discards_result operand then Control.zero (Invalid_argument (Some (Message.of_string
        "A statement action must return unit. Discard another result with let _ <- action.")))
      else Control.zero error)).

Local Ltac2 elaborate_statement operand after :=
  let target := Control.goal () in
  lazy_match! target with
  | BlockExecution.Command ?place ?state ?result =>
    let reader := if needs_monad result then
      Control.plus (fun () => let (_, _, reader) := infer_monad_from_action state result operand in Some reader)
                   (fun _ => None)
      else None in
    let tail := Constr.Pretype.pretype Constr.Pretype.Flags.constr_flags
      (Constr.Pretype.expected_oftype constr:(option $target)) after in
    let (monad, value) := NestedActions.result_application result in
    let statement () := match reader with
      | None => statement_action operand
      | Some reader => exact (ActionSequencing.ordinary $reader)
      end in
    lazy_match! tail with
    | None => exact (@ActionSequencing.actionWhole $monad _ $place $state $value ltac2:(statement ()))
    | Some ?rest => exact (@ActionSequencing.actionThen $monad _ $place $state $value $rest ltac2:(statement ()))
    end
  end.

Notation "e ; after" := (ltac2:(elaborate_statement e after))
  (in custom do_statement at level 200, e constr at level 99,
   after custom do_action_tail at level 0, only parsing).

Notation "e : T ; after" := (ltac2:(elaborate_statement preterm:($preterm:e : $preterm:T) after))
  (in custom do_statement at level 200, e constr at level 99, T constr at level 200,
   after custom do_action_tail at level 0, only parsing).
