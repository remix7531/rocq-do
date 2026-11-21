(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

From Ltac2 Require Import Ltac2.
From Do.Syntax Require Import Blocks StatementOperands.

Local Ltac2 rec check_callback scope argument :=
  match Constr.Unsafe.kind argument with
  | Constr.Unsafe.Lambda _ body => check_callback scope body
  | _ =>
      lazy_match! argument with
      | @BlockExecution.invokeForwarded _ _ _ ?source _ =>
          if Constr.equal source scope then () else Control.zero Match_failure
      | _ => Control.zero Match_failure
      end
  end.

Local Ltac2 rec check_wrapper_argument scope argument :=
  if Constr.equal scope argument then Control.zero Match_failure
  else Constr.Unsafe.iter (check_wrapper_argument scope) argument.

Ltac2 elaborate_wrapper operand :=
  let name := Fresh.in_goal @forwardScope in
  Std.intro (Some name) None;
  let scope := Control.hyp name in
  let cells := constr:(BlockExecution.forwardCells _ _ _ $scope) in
  StatementOperands.read_cells cells;
  let application := Constr.Pretype.pretype Constr.Pretype.Flags.constr_flags
    (Constr.Pretype.expected_oftype (Control.goal ())) operand in
  match Constr.Unsafe.kind application with
  | Constr.Unsafe.App wrapper arguments =>
      let last := Int.sub (Array.length arguments) 1 in
      check_callback scope (Array.get arguments last);
      check_wrapper_argument scope wrapper;
      Array.iter (check_wrapper_argument scope) (Array.sub arguments 0 last);
      exact $application
  | _ => Control.zero Match_failure
  end.

(* The wrapper's arguments read snapshots. Inside its callback the same
   source names must again denote the addresses the callback can update. *)
Local Ltac2 rec restore_callback_addresses scope hyps :=
  match hyps with
  | [] => ()
  | (name, definition, _) :: earlier =>
      match definition with
      | Some value =>
          lazy_match! value with
          | @LocalState.read _ _ _ ?address _ (BlockExecution.forwardCells _ _ _ ?source) =>
              if Constr.equal scope source then
                match Constr.Unsafe.kind address with
                | Constr.Unsafe.Var location =>
                    let snapshot := Fresh.in_goal @snapshot in
                    Std.rename [(name, snapshot)]; Std.rename [(location, name)]
                | _ => ()
                end
              else ()
          | _ => ()
          end
      | None => ()
      end;
      restore_callback_addresses scope earlier
  end.

Local Ltac2 rec active_wrapper hypotheses :=
  match hypotheses with
  | [] => Control.zero Match_failure
  | (name, definition, ty) :: earlier =>
      lazy_match! ty with
      | BlockExecution.BlockStart => Control.zero Match_failure
      | BlockExecution.MonadicStart => Control.zero Match_failure
      | BlockExecution.ForwardScope _ _ _ =>
          match definition with
          | None => Control.hyp name
          | Some _ => Control.zero Match_failure
          end
      | _ => active_wrapper earlier
      end
  end.

Ltac2 elaborate_callback body :=
  let hypotheses := List.rev (Control.hyps ()) in
  let scope := active_wrapper hypotheses in
  restore_callback_addresses scope hypotheses;
  apply (BlockExecution.invokeForwarded $scope);
  (* The callback body needs a new wrapper to forward another action. *)
  Std.pose None scope;
  exact $preterm:body.

Notation "'do' <- '{' start body '}'" := (ltac2:(elaborate_callback body))
  (at level 0, start custom do_start at level 0, body custom do_statements at level 200, only parsing).
