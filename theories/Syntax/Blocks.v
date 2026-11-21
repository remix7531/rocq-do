(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

From Do.Semantics Require Export (hints) BlockExecution ActionSequencing.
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
Local Notation "'bindingFor' e" :=
  (ltac2:(first
    [ apply BlockExecution.pureLet; StatementOperands.elaborate_operand e
    | apply ActionSequencing.bindLocal; NestedActions.elaborate_operand e ]))
  (at level 1, e at level 0, only parsing).

Notation "'withOperand' e k" := (ActionSequencing.withBinding (bindingFor e) k)
  (at level 1, e at level 0, k at level 0, only parsing).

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
    (fun _ : BlockExecution.MonadicStart => let boundary := BlockExecution.monadicStart in $preterm:body)).

Notation "'Id.run' 'do' '{' start body '}'" :=
  (BlockExecution.runWith start (fun _ : BlockExecution.BlockStart => let boundary := BlockExecution.blockStart in body))
  (at level 0, start custom do_start at level 0, body custom do_statements at level 200,
   only parsing).

Notation "'do' '{' start body '}'" := (ltac2:(elaborate_block start body))
  (at level 0, start custom do_start at level 0, body custom do_statements at level 200,
   only parsing).

Notation "body" := body
  (in custom do_statements at level 0, body custom do_statement at level 200, only parsing).

(* The expected result supplies the element type of polymorphic values such as
   None or nil. Without an expected result, the operand determines a pure type. *)
Local Ltac2 rec elaborate_return_with operand nested :=
  let ordinary () :=
    if StatementOperands.monadic_block () then
      Control.plus
        (fun () => apply BlockExecution.give; nested ())
        (fun _ => apply ActionSequencing.monadicGive; operand ())
    else (apply BlockExecution.give; operand ()) in
  lazy_match! goal with
  | [ |- BlockExecution.Command _ _ (_ ?element) ] =>
      lazy_match! (Std.eval_hnf element) with
      | ExceptionHandling.Deferred _ => apply ExceptionHandling.returnFromTry; elaborate_return_with operand nested
      | ExceptionHandling.CleanupExit =>
          Control.throw (Invalid_argument (Some (Message.of_string
            "A finally block cannot return from the enclosing do block.")))
      | _ => ordinary ()
      end
  | [ |- _ ] => ordinary ()
  end.

Ltac2 elaborate_return operand :=
  elaborate_return_with operand (fun () => Control.zero Match_failure).

Ltac2 elaborate_return_operand operand :=
  elaborate_return_with (fun () => StatementOperands.elaborate_operand operand)
    (fun () => NestedActions.elaborate_operand operand).

Ltac2 elaborate_empty_return () :=
  elaborate_return (fun () => exact (fun _ => tt)).

Ltac2 elaborate_fallthrough () :=
  lazy_match! goal with
  | [ |- BlockExecution.Command ?place _ _ ] =>
    lazy_match! (Std.eval_hnf place) with
    | BlockExecution.Returning => elaborate_empty_return ()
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
  (fun x _ => let registration := LocalState.writable x in rest)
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
Local Notation "'declareLocal' x := e 'in' rest" :=
  (ActionSequencing.declareLocal ltac2:(first
    [ apply ActionSequencing.pureInitializer; StatementOperands.elaborate_operand e
    | apply ActionSequencing.actionInitializer; NestedActions.elaborate_operand e ])
    (fun argument => let x := ActionSequencing.capturedValue argument in rest))
  (at level 200, x name, e at level 200, rest at level 200, only parsing).

Notation "'let' x := e ; rest" :=
  (declareLocal x := e in rest)
  (in custom do_statement at level 200, x constr at level 0 as name, e constr at level 200,
   rest custom do_statements at level 200, only parsing).

Notation "'let' x : T := e ; rest" :=
  (declareLocal x := (e : T) in rest)
  (in custom do_statement at level 200, x constr at level 0 as name, T constr at level 200, e constr at level 200,
   rest custom do_statements at level 200, only parsing).

Notation "'have' x := e ; rest" :=
  (withOperand e (fun x => rest))
  (in custom do_statement at level 200, x ident, e constr at level 200,
   rest custom do_statements at level 200, only parsing).

Notation "'have' x : T := e ; rest" :=
  (withOperand (e : T) (fun x => rest))
  (in custom do_statement at level 200, x ident, T constr at level 200, e constr at level 200,
   rest custom do_statements at level 200, only parsing).

Notation "x := e ; rest" :=
  (ActionSequencing.assignWith (localAddress x) (bindingFor e) rest)
  (in custom do_statement at level 200, x constr at level 200, e constr at level 200,
   rest custom do_statements at level 200, only parsing).

Notation "'do' '{' body '}'" := body
  (in custom do_body at level 0, body custom do_statements at level 200, only parsing).
