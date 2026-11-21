(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

Set Universe Polymorphism.
Unset Universe Minimization ToSet.

From Ltac2 Require Import Ltac2.
From Do.Syntax Require Import Blocks StatementOperands NestedActions.

Record CallbackScope (place : BlockExecution.Place) (State Actual Abstract : Type) := callbackScope {
  callbackEntry : BlockExecution.ForwardScope place State Actual;
  callbackResult : Actual -> Abstract
}.
Arguments callbackScope {place State Actual Abstract} _ _.

Local Definition invokeCallback {place State Actual Abstract} (scope : CallbackScope place State Actual Abstract)
    (body : BlockExecution.Command place State Actual) :=
  callbackResult _ _ _ _ scope (BlockExecution.invokeForwarded (callbackEntry _ _ _ _ scope) body).
Arguments invokeCallback {place State Actual Abstract} & scope body.

Local Definition forwardInitialized {place State Result}
    (source : BlockExecution.Targets place State Result -> ActionSequencing.Initializer place State Result Result) :=
  BlockExecution.command (fun cells target => BlockExecution.execute
    (ActionSequencing.withInitializer (source target) (fun action => BlockExecution.give (fun _ => action)))
    cells target).
Arguments forwardInitialized {place State Result} & source.

Local Ltac2 rec check_independent variable term :=
  if Constr.equal variable term then Control.zero Match_failure
  else Constr.Unsafe.iter (check_independent variable) term.

Local Ltac2 rec check_callback scope abstract argument :=
  match Constr.Unsafe.kind argument with
  | Constr.Unsafe.Lambda binder body =>
      Control.plus (fun () => check_independent abstract (Constr.Binder.type binder))
        (fun _ => Control.throw_invalid_argument "A do<- callback parameter cannot depend on the wrapper result type.");
      check_callback scope abstract body
  | _ =>
      lazy_match! argument with
      | @invokeCallback _ _ _ _ ?source _ =>
          if Constr.equal source scope then () else Control.zero Match_failure
      | _ => Control.zero Match_failure
      end
  end.

Local Ltac2 resolve_argument argument :=
  Std.resolve_tc argument;
  if Constr.is_evar argument then Control.zero Match_failure else ().

(* Typeclass search is delayed so a trailing dictionary is still an evar
   when the last source argument is checked. *)
Local Ltac2 rec last_callback scope abstract arguments index :=
  if Int.lt index 0 then Control.zero Match_failure else
  let argument := Array.get arguments index in
  if Constr.is_evar argument then (
    resolve_argument argument;
    last_callback scope abstract arguments (Int.sub index 1))
  else (check_callback scope abstract argument; index).

Local Ltac2 validate_wrapper scope abstract application :=
  lazy_match! application with
  | context [@invokeCallback _ _ _ _ _ _] => ()
  end;
  match Constr.Unsafe.kind application with
  | Constr.Unsafe.App wrapper arguments =>
      let last := Control.plus (fun () => last_callback scope abstract arguments (Int.sub (Array.length arguments) 1))
        (fun _ => Control.throw_invalid_argument "The do<- callback must be the last source argument.") in
      check_independent scope wrapper;
      Array.iter (fun earlier =>
        Control.plus (fun () => check_independent scope earlier)
          (fun _ => Control.throw_invalid_argument "Only the last source argument may contain a do<- callback.");
        if Constr.is_evar earlier then resolve_argument earlier
        else Control.plus (fun () => check_independent abstract (Constr.type earlier))
          (fun _ => Control.throw_invalid_argument "An ordinary wrapper argument cannot depend on the do<- result type."))
        (Array.sub arguments 0 last)
  | _ => Control.zero Match_failure
  end.

(* The wrapper has to work for an arbitrary callback result. Substitute the
   actual return type and its identity adapter only after checking the call. *)
Local Ltac2 wrapper_in_frame place state result target cells close operand :=
  let (monad, real_type) := NestedActions.result_application result in
  let real_type := Std.eval_hnf real_type in
  let abstract_name := Fresh.in_goal @callbackResultType in
  let polymorphic () := Constr.in_context abstract_name constr:(Type) (fun () =>
    let abstract := Control.hyp abstract_name in
    let scope_name := Fresh.in_goal @wrapperScope in
    let body := Constr.in_context scope_name constr:(CallbackScope $place $state $result ($monad $abstract)) (fun () =>
      let scope := Control.hyp scope_name in
      let application := Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_no_tc
        (Constr.Pretype.expected_oftype constr:($monad $abstract)) operand in
      validate_wrapper scope abstract application;
      let _ := close () in
      Std.resolve_tc application;
      exact $application) in
    exact $body) in
  let generic := Control.plus polymorphic (fun original =>
    let scope_name := Fresh.in_goal @wrapperScope in
    let recognized := Control.plus (fun () =>
      let _ := Constr.in_context scope_name constr:(CallbackScope $place $state $result $result) (fun () =>
        let app := Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_no_tc
          Constr.Pretype.expected_without_type_constraint operand in
        lazy_match! app with context [@invokeCallback _ _ _ _ _ _] => exact tt end) in true)
      (fun _ => false) in
    if recognized then Control.throw_invalid_argument "A do<- wrapper must be polymorphic in the callback result."
    else Control.zero original) in
  let scope := constr:(callbackScope (@BlockExecution.forwardScope $place $state $result $cells $target)
                        (fun value => value)) in
  let _ := constr:($generic $real_type $scope) in
  match Constr.Unsafe.kind generic with
  | Constr.Unsafe.Lambda _ body =>
      match Constr.Unsafe.kind (Constr.Unsafe.substnl [real_type] 0 body) with
      | Constr.Unsafe.Lambda _ application => Constr.Unsafe.substnl [scope] 0 application
      | _ => Control.zero Match_failure
      end
  | _ => Control.zero Match_failure
  end.

Ltac2 elaborate_wrapper operand :=
  lazy_match! goal with
  | [ |- BlockExecution.Command ?place ?state ?result ] =>
    apply forwardInitialized;
    let target_name := Fresh.in_goal @forwardTarget in
    Std.intro (Some target_name) None;
    let target := Control.hyp target_name in
    NestedActions.elaborate_initializer_in_frame (fun _ cells close _ _ =>
      wrapper_in_frame place state result target cells close operand)
  end.

Local Ltac2 missing_wrapper () :=
  Control.zero (Invalid_argument (Some (Message.of_string
    "A do<- callback requires a wrapping application in statement position."))).

Local Ltac2 rec active_wrapper hypotheses :=
  match hypotheses with
  | [] => missing_wrapper ()
  | (name, definition, ty) :: earlier =>
      match StatementOperands.block_mode definition with
      | Some _ => missing_wrapper ()
      | None => lazy_match! ty with
      | CallbackScope _ _ _ _ =>
          match definition with
          | None => Control.hyp name
          | Some _ => Control.zero Match_failure
          end
      | _ => active_wrapper earlier
      end
      end
  end.

Ltac2 elaborate_callback body :=
  let hypotheses := List.rev (Control.hyps ()) in
  let scope := active_wrapper hypotheses in
  NestedActions.restore_control_addresses ();
  apply (invokeCallback $scope);
  (* The callback body needs a new wrapper to forward another action. *)
  Std.pose None scope;
  exact $preterm:body.

Notation "'do' <- '{' start body '}'" := (ltac2:(elaborate_callback body))
  (at level 0, start custom do_start at level 0, body custom do_statements at level 200, only parsing).
