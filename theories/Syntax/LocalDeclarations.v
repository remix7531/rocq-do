(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

Set Universe Polymorphism.
Unset Universe Minimization ToSet.

From Do.Semantics Require Import BranchSelection.
From Do.Syntax Require Import StatementOperands Blocks ActionStatements BranchStatements.
From Ltac2 Require Import Ltac2.

(* The parameter types, result and body share the state at declaration. The
   continuation can then use the function after writing different values. *)
Local Notation "'withSnapshot' build" := (BlockExecution.pureLet (fun cells => cells) build)
  (at level 1, build at level 0, only parsing).

Local Definition snapshotAt {State Result} (cells : State) (value : let frame := cells in Result) := value.
Arguments snapshotAt {State Result} & cells value.

Local Ltac2 declaration_value value :=
  let name := Fresh.in_goal @declarationState in
  Std.intro (Some name) None;
  StatementOperands.read_cells (Option.get (Control.hyp_value name));
  Control.refine (fun () => Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
    (Constr.Pretype.expected_oftype (Control.goal ())) value).

Local Notation "'inSnapshot' cells value" := (snapshotAt cells ltac2:(declaration_value value))
  (at level 1, cells at level 0, value at level 0, only parsing).

Notation "'let' x : T <- action ; rest" :=
  (BlockExecution.bindAtType (readOperand T) (fun _ => action)
    (fun _ x => freshLocal (fun x : unit => tt) in rest))
  (in custom do_statement at level 200, x constr at level 0 as name, T constr at level 200,
   action custom do_action_operand at level 0, rest custom do_statements at level 200, only parsing).

Notation "'let' 'mut' x : T <- action ; rest" :=
  (BlockExecution.bindAtType (readOperand T) (fun _ => action)
    (fun _ value => BlockExecution.allocate (fun _ => value) (ownedMutable x in rest)))
  (in custom do_statement at level 200, x ident, T constr at level 200,
   action custom do_action_operand at level 0, rest custom do_statements at level 200, only parsing).

Notation "x : T <- action ; rest" :=
  (BlockExecution.bindAtType (readOperand T) (fun _ => action)
    (fun _ value => BlockExecution.assign (localAddress x) (fun _ => value) rest))
  (in custom do_statement at level 200, x constr at level 99, T constr at level 200,
   action custom do_action_operand at level 0, rest custom do_statements at level 200, only parsing).

Notation "x : T := e ; rest" :=
  (withOperand (e : T) (fun value => BlockExecution.assign (localAddress x) (fun _ => value) rest))
  (in custom do_statement at level 200, x constr at level 99, T constr at level 200,
   e constr at level 200, rest custom do_statements at level 200, only parsing).

Local Definition anonymousHave {A : Type} (value : A) := value.

Local Ltac2 rec last_have hypotheses :=
  match hypotheses with
  | [] => Control.throw_invalid_argument "No anonymous have is in scope."
  | (_, definition, _) :: earlier =>
    match definition with
    | Some term => lazy_match! term with
      | @anonymousHave _ ?value => exact $value
      | _ => last_have earlier
      end
    | None => last_have earlier
    end
  end.

Abbreviation this := (ltac2:(last_have (List.rev (Control.hyps ())))) (only parsing).

Local Ltac2 mark_have () :=
  let value := StatementOperands.notation_binder 0 in exact (anonymousHave $value).

Local Notation "'finishHave' rest" := (ltac2:(Blocks.finish_have rest))
  (at level 1, rest at level 0, only parsing).

Notation "'have' : T := e ; rest" :=
  (freshLocal (fun this : unit => tt) in
    let _ := ltac2:(Blocks.have_initializer preterm:($preterm:e : $preterm:T)) in
    let value := ltac2:(Blocks.initial_value ()) in
    finishHave (let _ := ltac2:(mark_have ()) in rest))
  (in custom do_statement at level 200, T constr at level 200, e constr at level 200,
   rest custom do_statements at level 200, only parsing).

Notation "'let' ( x , y ) := e ; rest" :=
  (withOperand e (fun pair => patternScope let '(x, y) := pair in patternBody rest))
  (in custom do_statement at level 200, x pattern at level 200, y pattern at level 200,
   e constr at level 200, rest custom do_statements at level 200, only parsing).

Declare Custom Entry do_pattern_exit.

Declare Custom Entry do_pattern_return.

Notation "" := (ltac2:(Blocks.elaborate_empty_return ()))
  (in custom do_pattern_return at level 0, only parsing).

Notation "e" := (ltac2:(Blocks.elaborate_return_operand e))
  (in custom do_pattern_return at level 0, e constr at level 200, only parsing).

Notation "'return' operand" := operand
  (in custom do_pattern_exit at level 200, operand custom do_pattern_return at level 0, only parsing).

Notation "'break'" := (ltac2:(Blocks.loop_exit preterm:(BlockExecution.breakLoop) "A break"))
  (in custom do_pattern_exit at level 0, only parsing).

Notation "'continue'" := (ltac2:(Blocks.loop_exit preterm:(BlockExecution.continueLoop) "A continue"))
  (in custom do_pattern_exit at level 0, only parsing).

Notation "action" := action
  (in custom do_pattern_exit at level 200, action custom do_action_operand at level 0, only parsing).

Notation "'let' ( p ) := e | fallback ; rest" :=
  (withOperand e
    (fun value => patternScope match value with p => patternBody rest | _ => fallback end))
  (in custom do_statement at level 200, p pattern at level 200, e constr at level 200,
   fallback custom do_pattern_exit at level 200, rest custom do_statements at level 200, only parsing).

(* The declaration name and the constructor share the same grammar prefix.
   Generate a kernel match after resolving that name against the scrutinee. *)
Local Ltac2 introduce_named hint :=
  let name := Fresh.in_goal hint in Std.intro (Some name) None; name.

Local Ltac2 with_result arguments result :=
  let rec replace arguments depth :=
    match Constr.Unsafe.kind arguments with
    | Constr.Unsafe.Prod binder rest =>
      Constr.Unsafe.make (Constr.Unsafe.Prod binder (replace rest (Int.add depth 1)))
    | _ => Constr.Unsafe.liftn depth 1 result
    end in
  replace arguments 0.

Local Ltac2 constructor_case () :=
  let head := Option.get (Control.hyp_value (introduce_named @constructor)) in
  let value := introduce_named @value in
  let success := Control.hyp (introduce_named @success) in
  let failure := Control.hyp (introduce_named @failure) in
  let fn := match Constr.Unsafe.kind head with
    | Constr.Unsafe.App fn _ => fn | _ => head end in
  match Constr.Unsafe.kind fn with
  | Constr.Unsafe.Constructor _ _ => ()
  | _ => Control.throw_invalid_argument "Expected a constructor in let pattern."
  end;
  let constructor_type := Constr.type head in
  Std.unify constructor_type (with_result constructor_type (Constr.type (Control.hyp value)));
  Std.unify (Constr.type success) (with_result constructor_type (Constr.type failure));
  let rec apply_fields term :=
    if Constr.equal term head then success else
      lazy_match! term with
      | ?prefix ?field => let partial := apply_fields prefix in constr:($partial $field)
      end in
  let tag := Fresh.in_goal @tag in
  Std.destruct false [{ Std.indcl_arg := Std.ElimOnIdent value;
    Std.indcl_eqn := Some (Std.IntroIdentifier tag); Std.indcl_as := None; Std.indcl_in := None }] None;
  Control.enter (fun () => lazy_match! (Constr.type (Control.hyp tag)) with
    | _ = ?term => first [ let selected := apply_fields term in exact $selected | exact $failure ]
    end).

Local Notation "'selectConstructor' value ctor success failure" :=
  (MatchCases.constructorCase value ctor ltac2:(constructor_case ()) success failure)
  (at level 1, value at level 0, ctor at level 0, success at level 0, failure at level 0, only parsing).

Notation "'let' p := e | fallback ; rest" :=
  (withOperand e (fun value => patternScope match value with p => patternBody rest | _ => fallback end))
  (in custom do_statement at level 200, p constr at level 0 as pattern, e constr at level 200,
   fallback custom do_pattern_exit at level 200, rest custom do_statements at level 200, only parsing).

Notation "'let' ( x , y ) <- action ; rest" :=
  (BlockExecution.bindBlock action (fun pair => patternScope let '(x, y) := pair in patternBody rest))
  (in custom do_statement at level 200, x pattern at level 200, y pattern at level 200,
   action custom do_action_operand at level 0, rest custom do_statements at level 200, only parsing).

Notation "'let' ( p ) <- action | fallback ; rest" :=
  (BlockExecution.bindBlock action
    (fun value => patternScope match value with p => patternBody rest | _ => fallback end))
  (in custom do_statement at level 200, p pattern at level 200, action custom do_action_operand at level 0,
   fallback custom do_pattern_exit at level 200, rest custom do_statements at level 200, only parsing).

Notation "'let' p <- action | fallback ; rest" :=
  (BlockExecution.bindBlock action (fun value => patternScope match value with p => patternBody rest | _ => fallback end))
  (in custom do_statement at level 200, p constr at level 0 as pattern, action custom do_action_operand at level 0,
   fallback custom do_pattern_exit at level 200, rest custom do_statements at level 200, only parsing).

Declare Custom Entry do_pattern_source.

Notation ":= e" := (fun rest => withOperand e rest)
  (in custom do_pattern_source at level 200, e constr at level 200, only parsing).
Notation "<- action" := (BlockExecution.bindBlock action)
  (in custom do_pattern_source at level 200, action custom do_action_operand at level 0, only parsing).

Local Ltac2 rec allocate_fields names rest :=
  match names with
  | [] => exact $preterm:rest
  | name :: more =>
    let saved := Fresh.in_goal @fieldValue in
    Std.rename [(name, saved)];
    let value := Control.hyp saved in
    apply (BlockExecution.allocate (fun _ => $value));
    Std.intro (Some name) None;
    Std.intro None None;
    let address := Control.hyp name in
    let binder := Constr.Binder.make (Some name) constr:(unit) in
    let token := Constr.Unsafe.make (Constr.Unsafe.Lambda binder (Constr.Unsafe.make (Constr.Unsafe.Rel 1))) in
    Std.pose None constr:(LocalState.register $address $token);
    allocate_fields more rest
  end.

Local Ltac2 mutable_fields rest :=
  let rec collect hypotheses fields :=
    match hypotheses with
    | [] => Control.throw_invalid_argument "Missing mutable pattern boundary."
    | (name, definition, _) :: earlier =>
      match definition with
      | None => collect earlier (name :: fields)
      | Some term =>
        if Constr.equal term constr:(StatementOperands.patternBoundary) then allocate_fields fields rest
        else collect earlier fields
      end
    end in
  collect (List.rev (Control.hyps ())) [].

Notation "'let' 'mut' ( x , y ) source ; rest" :=
  (ActionSequencing.withBinding source (fun value => patternScope
    match value with (x, y) => patternBody ltac2:(mutable_fields rest) end))
  (in custom do_statement at level 200, x pattern at level 200, y pattern at level 200,
   source custom do_pattern_source at level 200, rest custom do_statements at level 200, only parsing).

Notation "'let' 'mut' ( p ) source | fallback ; rest" :=
  (ActionSequencing.withBinding source (fun value => patternScope
    match value with p => patternBody ltac2:(mutable_fields rest) | _ => fallback end))
  (in custom do_statement at level 200, p pattern at level 200, source custom do_pattern_source at level 200,
   fallback custom do_pattern_exit at level 200, rest custom do_statements at level 200, only parsing).

Notation "'let' 'mut' ( p ) source ; rest" :=
  (ActionSequencing.withBinding source (fun value => patternScope
    match value with p => patternBody ltac2:(mutable_fields rest) end))
  (in custom do_statement at level 200, p pattern at level 200, source custom do_pattern_source at level 200,
   rest custom do_statements at level 200, only parsing).

Notation "'let' ( p ) := e ; rest" :=
  (withOperand e (fun value => patternScope match value with p => patternBody rest end))
  (in custom do_statement at level 200, p pattern at level 200, e constr at level 200,
   rest custom do_statements at level 200, only parsing).

Notation "'let' ( p ) <- action ; rest" :=
  (BlockExecution.bindBlock action (fun value => patternScope match value with p => patternBody rest end))
  (in custom do_statement at level 200, p pattern at level 200, action custom do_action_operand at level 0,
   rest custom do_statements at level 200, only parsing).

Local Notation "'fieldPattern' p => body" :=
  (fun field => patternScope match true, field with
   | true, p => patternBody body | _, _ => ltac2:(intros; exact None) end)
  (at level 200, p constr at level 0 as pattern, body at level 200, only parsing).

Local Notation "'patternResult' value => selected 'otherwise' fallback" :=
  (exhaustive (MatchCases.firstMatch (fun value => selected)
    (MatchCases.firstMatch (fun _ => MatchCases.matched fallback) (fun _ => None))))
  (at level 200, value name, selected at level 0, fallback at level 200, only parsing).

Notation "'let' ctor x .. y := e | fallback ; rest" :=
  (withOperand e (patternResult value =>
    (selectConstructor value ctor (fieldPattern x => .. (fieldPattern y => MatchCases.matched rest) ..) None)
      otherwise fallback))
  (in custom do_statement at level 200, ctor constr at level 0, x constr at level 0 as pattern,
   y constr at level 0 as pattern, e constr at level 200,
   fallback custom do_pattern_exit at level 200, rest custom do_statements at level 200, only parsing).

Notation "'let' ctor x .. y <- action | fallback ; rest" :=
  (BlockExecution.bindBlock action (patternResult value =>
    (selectConstructor value ctor (fieldPattern x => .. (fieldPattern y => MatchCases.matched rest) ..) None)
      otherwise fallback))
  (in custom do_statement at level 200, ctor constr at level 0, x constr at level 0 as pattern,
   y constr at level 0 as pattern, action custom do_action_operand at level 0,
   fallback custom do_pattern_exit at level 200, rest custom do_statements at level 200, only parsing).

Notation "'let' ctor ( x , y ) source | fallback ; rest" :=
  (ActionSequencing.withBinding source (patternResult value =>
    (selectConstructor value ctor (fieldPattern (x, y) => MatchCases.matched rest) None)
      otherwise fallback))
  (in custom do_statement at level 200, ctor constr at level 0,
   x constr at level 0 as pattern, y pattern at level 200, source custom do_pattern_source at level 200,
   fallback custom do_pattern_exit at level 200, rest custom do_statements at level 200, only parsing).

Notation "'let' ctor ( nested x .. y ) := e | fallback ; rest" :=
  (withOperand e (patternResult value =>
    (selectConstructor value ctor (fun field =>
      selectConstructor field nested (fieldPattern x => .. (fieldPattern y => MatchCases.matched rest) ..) None) None)
      otherwise fallback))
  (in custom do_statement at level 200, ctor constr at level 0, nested constr at level 0,
   x constr at level 0 as pattern, y constr at level 0 as pattern,
   e constr at level 200, fallback custom do_pattern_exit at level 200,
   rest custom do_statements at level 200, only parsing).

Notation "'let' ctor ( nested x .. y ) <- action | fallback ; rest" :=
  (BlockExecution.bindBlock action (patternResult value =>
    (selectConstructor value ctor (fun field =>
      selectConstructor field nested (fieldPattern x => .. (fieldPattern y => MatchCases.matched rest) ..) None) None)
      otherwise fallback))
  (in custom do_statement at level 200, ctor constr at level 0, nested constr at level 0,
   x constr at level 0 as pattern, y constr at level 0 as pattern,
   action custom do_action_operand at level 0, fallback custom do_pattern_exit at level 200,
   rest custom do_statements at level 200, only parsing).

Notation "'let' ctor ( nested x .. y ) a .. b source | fallback ; rest" :=
  (ActionSequencing.withBinding source (patternResult value =>
    (selectConstructor value ctor (fun field => fieldPattern a => .. (fieldPattern b =>
      selectConstructor field nested (fieldPattern x => .. (fieldPattern y => MatchCases.matched rest) ..) None) ..) None)
      otherwise fallback))
  (in custom do_statement at level 200, ctor constr at level 0, nested constr at level 0,
   x constr at level 0 as pattern, y constr at level 0 as pattern,
   a constr at level 0 as pattern, b constr at level 0 as pattern,
   source custom do_pattern_source at level 200, fallback custom do_pattern_exit at level 200,
   rest custom do_statements at level 200, only parsing).

Notation "'let' f b .. c : U := e ; rest" :=
  (withSnapshot (fun cells => let f := fun b => .. (fun c =>
    (inSnapshot cells e : inSnapshot cells U)) .. in rest))
  (in custom do_statement at level 200, f constr at level 0 as name, b constr at level 0 as pattern,
   c constr at level 0 as pattern,
   U constr at level 200, e constr at level 200, rest custom do_statements at level 200, only parsing).

Notation "'let' f b .. c := e ; rest" :=
  (freshLocal (fun f : unit => tt) in withSnapshot (fun cells =>
    let f := fun b => .. (fun c => inSnapshot cells e) .. in rest))
  (in custom do_statement at level 200, f constr at level 0 as name, b constr at level 0 as pattern,
   c constr at level 0 as pattern, e constr at level 200, rest custom do_statements at level 200, only parsing).

Local Definition parameter {R} (T : Type) (body : T -> R) := body.

Declare Custom Entry do_function_result.

Notation ": U := e" := (e : U)
  (in custom do_function_result at level 200, U constr at level 200, e constr at level 200, only parsing).

Notation ":= e" := e
  (in custom do_function_result at level 200, e constr at level 200, only parsing).

Notation "b .. c : U := e" :=
  (fun b => .. (fun c => (e : U)) ..)
  (in custom do_function_result at level 200, b closed binder, c closed binder,
   U constr at level 200, e constr at level 200, only parsing).

Notation "b .. c := e" :=
  (fun b => .. (fun c => e) ..)
  (in custom do_function_result at level 200, b closed binder, c closed binder,
   e constr at level 200, only parsing).

Notation "'let' f ( x : T ) result ; rest" :=
  (withSnapshot (fun cells => let f := fun x : inSnapshot cells T => inSnapshot cells result in rest))
  (in custom do_statement at level 200, f constr at level 0 as name, x constr at level 0 as name,
   T constr at level 200, result custom do_function_result at level 200,
   rest custom do_statements at level 200, only parsing).

Polymorphic Record ImplicitFunction (ParameterType : Type) (Input : ParameterType -> Type)
    (Output : forall parameter, Input parameter -> Type) :=
  implicitFunction { invoke : forall parameter value, Output parameter value }.
Arguments implicitFunction {ParameterType Input Output} & invoke.

(* A notation-bound local has no implicit argument declaration in Rocq. The
   coercion introduces the inferred parameter separately at each call. *)
Polymorphic Definition inferParameter {ParameterType Input Output} {parameter : ParameterType}
    (f : ImplicitFunction ParameterType Input Output) :=
  @invoke ParameterType Input Output f parameter.
#[warnings="-uniform-inheritance"] Coercion inferParameter : ImplicitFunction >-> Funclass.

Notation "'let' f { x : T } result ; rest" :=
  (freshLocal (fun f : unit => tt) in withSnapshot (fun cells =>
    let f := implicitFunction (fun x : inSnapshot cells T => inSnapshot cells result) in rest))
  (in custom do_statement at level 200, f constr at level 0 as name, x constr at level 0 as name,
   T constr at level 200, result custom do_function_result at level 200,
   rest custom do_statements at level 200, only parsing).

Notation "'let' f ( h x .. y : T ) result ; rest" :=
  (withSnapshot (fun cells => let domain := inSnapshot cells T in
    let f := fun h : domain => parameter domain (fun x => ..
      (parameter domain (fun y => inSnapshot cells result)) ..) in rest))
  (in custom do_statement at level 200, f constr at level 0 as name, h constr at level 0 as name,
   x constr at level 0 as name, y constr at level 0 as name,
   T constr at level 200, result custom do_function_result at level 200,
   rest custom do_statements at level 200, only parsing).

Notation "'let' 'rec' f ( x : T ) : U := e ; rest" :=
  (withSnapshot (fun cells =>
    let f := fix f (x : inSnapshot cells T) : inSnapshot cells U := inSnapshot cells e in rest))
  (in custom do_statement at level 200, f ident, x ident, T constr at level 200,
   U constr at level 200, e constr at level 200, rest custom do_statements at level 200,
   only parsing).

Declare Custom Entry do_equations.

Notation "" := (fun _ => None) (in custom do_equations at level 0, only parsing).

Notation "'|' p => rhs more" :=
  (MatchCases.firstMatch
    (fun value => patternScope match true, value with
     | true, p => patternBody (MatchCases.matched rhs) | _, _ => None end)
    more)
  (in custom do_equations at level 1, p pattern at level 200, rhs constr at level 200,
   more custom do_equations at level 1, only parsing).

(* Compile the clauses to a constructor tree. The guard checker then sees
   each recursive argument under the match that exposed its constructor. *)
(* A later arm may bind a smaller argument before an earlier arm tests its
   constructor. Keep that argument in the selected right side. *)
Local Ltac2 rec preserve_selected choice :=
  match! choice with
  | context surrounding [Some ?operand] =>
    if Constr.is_var operand then Control.zero Match_failure else
      let name := Fresh.in_goal @selected in
      Std.pose (Some name) operand;
      let selected := Control.hyp name in
      preserve_selected (Pattern.instantiate surrounding constr:(Some $selected))
  | _ => choice
  end.

Local Ltac2 rec compile_equations choices :=
  let reduced := eval cbv beta iota zeta delta [MatchCases.firstMatch MatchCases.matched snapshotAt] in $choices in
  match! reduced with
  | Some ?operand => exact $operand
  | None => Control.throw_invalid_argument "Nonexhaustive recursive equations."
  | context [match ?value with _ => _ end] =>
    if Constr.is_var value then () else Control.zero Match_failure;
    let protected := preserve_selected reduced in
    let abstracted := eval pattern $value in $protected in
    lazy_match! abstracted with ?next _ =>
      let rec fields () :=
        let field := Control.hyp (introduce_named @field) in
        lazy_match! (Constr.type field) with
        | ?left = ?constructor =>
          if Constr.equal left value then compile_equations constr:($next $constructor) else fields ()
        | _ => fields ()
        end in
      generalize (eq_refl $value);
      pattern $value at -1;
      Std.case false (value, Std.NoBindings);
      Control.enter fields
    end
  end.

Local Definition recursiveEquations (Arg Result : Type)
    (choices : (Arg -> Result) -> Arg -> option Result)
    (run : let arms := choices in Arg -> Result) := run.
Arguments recursiveEquations & Arg Result choices run.

Local Ltac2 fix_equations () :=
  let choices := Option.get (Control.hyp_value (introduce_named @arms)) in
  let name := Fresh.in_goal @recurse in
  Std.fix_ name 1;
  let recurse := Control.hyp name in
  let arg := Control.hyp (introduce_named @arg) in
  compile_equations constr:($choices $recurse $arg).

Notation "'let' 'rec' f : T -> U equations ; rest" :=
  (withSnapshot (fun cells =>
    let f := recursiveEquations (inSnapshot cells T) (inSnapshot cells U)
      (fun f => inSnapshot cells equations) ltac2:(fix_equations ()) in rest))
  (in custom do_statement at level 200, f ident, T constr at level 98, U constr at level 200,
   equations custom do_equations at level 1, rest custom do_statements at level 200, only parsing).

Notation "'let' 'rec' f ( x : T ) : U := a , g ( y : V ) : W := b ; rest" :=
  (withSnapshot (fun cells =>
     let '(f, g) :=
       (fix f (x : inSnapshot cells T) : inSnapshot cells U := inSnapshot cells a
        with g (y : inSnapshot cells V) : inSnapshot cells W := inSnapshot cells b for f,
        fix f (x : inSnapshot cells T) : inSnapshot cells U := inSnapshot cells a
        with g (y : inSnapshot cells V) : inSnapshot cells W := inSnapshot cells b for g) in rest))
  (in custom do_statement at level 200, f ident, g ident, x ident, y ident,
   T constr at level 200, U constr at level 200, V constr at level 200, W constr at level 200,
   a constr at level 200, b constr at level 200, rest custom do_statements at level 200, only parsing).

Notation "'return' ; tail" :=
  (ltac2:(Blocks.elaborate_empty_return ()))
  (in custom do_statement at level 200, tail custom do_statements at level 200, only parsing).

Declare Custom Entry do_nested_statement.

Notation "'do' '{' body '}' ;" := body
  (in custom do_nested_statement at level 0, body custom do_statements at level 200, only parsing).

Notation "body next" := (next body)
  (in custom do_statement at level 200, body custom do_nested_statement at level 0,
   next custom do_branch_tail at level 0, only parsing).
