(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

From Do.Semantics Require BlockExecution.
From Ltac2 Require Import Ltac2.

Ltac2 block_mode definition :=
  match definition with
  | None => None
  | Some value => lazy_match! value with
    | BlockExecution.blockStart => Some false
    | BlockExecution.monadicBoundary _ => Some true
    | _ => None
    end
  end.

(* Only the local definition emitted at allocation registers a source cell.
   A Writable argument can also come from ordinary Gallina code. *)
Local Ltac2 rec block_cells hypotheses cells :=
  match hypotheses with
  | [] => Control.throw (Invalid_argument (Some (Message.of_string "Missing do block scope.")))
  | (_, definition, _) :: earlier =>
      match block_mode definition with
      | Some _ => cells
      | None => match definition with
        | Some value => lazy_match! value with
          | @LocalState.register _ _ ?cell ?token =>
            match Constr.Unsafe.kind cell, Constr.Unsafe.kind token with
            | Constr.Unsafe.Var address, Constr.Unsafe.Lambda binder _ =>
              block_cells earlier ((address, Option.get (Constr.Binder.name binder)) :: cells)
            | _, _ => Control.throw_invalid_argument "Invalid mutable cell registration."
            end
          | _ => block_cells earlier cells
          end
        | None => block_cells earlier cells
        end
      end
  end.

Local Ltac2 block_addresses () :=
  List.map (fun (address, _) => address) (block_cells (List.rev (Control.hyps ())) []).

Local Definition checkName (hint : unit -> unit) (_ : let name := hint in unit) := tt.
Arguments checkName & hint _.

Ltac2 check_binder () :=
  let id := Fresh.in_goal @candidate in
  Std.intro (Some id) None;
  match Constr.Unsafe.kind (Option.get (Control.hyp_value id)) with
  | Constr.Unsafe.Lambda binder _ =>
    match Constr.Binder.name binder with
    | None => ()
    | Some name =>
      if List.exist (fun (_, source) => Ident.equal name source)
        (block_cells (List.rev (Control.hyps ())) []) then
        Control.throw (Invalid_argument (Some (Message.concat
          (Message.of_string "Cannot shadow mutable local ") (Message.of_ident name))))
      else ()
    end
  | _ => Control.throw Assertion_failure
  end;
  exact tt.

Notation "'freshLocal' hint 'in' body" :=
  (let _ := checkName hint ltac2:(check_binder ()) in body)
  (at level 200, hint at level 0, body at level 200, only parsing).

Inductive PatternBoundary := patternBoundary.

Local Ltac2 check_pattern_scope () :=
  let hypotheses := List.rev (Control.hyps ()) in
  let cells := block_cells hypotheses [] in
  let rec check recent :=
    match recent with
    | [] => Control.throw_invalid_argument "Missing pattern boundary."
    | (name, definition, _) :: earlier =>
      let boundary := match definition with
        | Some value => Constr.equal value constr:(patternBoundary)
        | None => false
        end in
      if boundary then () else
        if List.exist (fun (_, cell) => Ident.equal name cell) cells then
          Control.throw (Invalid_argument (Some (Message.concat
            (Message.of_string "Cannot shadow mutable local ") (Message.of_ident name))))
        else check earlier
    end in
  check hypotheses; exact tt.

Notation "'patternScope' body" := (let boundary := patternBoundary in body)
  (at level 200, body at level 200, only parsing).
Notation "'patternBody' body" := (let _ := (ltac2:(check_pattern_scope ()) : unit) in body)
  (at level 200, body at level 200, only parsing).

Local Ltac2 rec monadic_scope hypotheses :=
  match hypotheses with
  | [] => Control.throw (Invalid_argument (Some (Message.of_string "Missing do block scope.")))
  | (_, definition, _) :: earlier =>
      match block_mode definition with
      | Some monadic => monadic
      | None => monadic_scope earlier
      end
  end.

Ltac2 monadic_block () := monadic_scope (List.rev (Control.hyps ())).

Ltac2 require_monadic () :=
  if monadic_block () then () else Control.zero Match_failure.

(* Keep the address under a fresh name and give the source name to its loaded value. *)
Local Ltac2 read_local frame name :=
  let saved := Fresh.in_goal @location in
  Std.rename [(name, saved)];
  let address := Control.hyp saved in
  let value := constr:(LocalState.read $address $frame) in
  Std.pose (Some name) value.

Ltac2 read_cells frame :=
  let addresses := block_addresses () in
  List.iter (read_local frame) addresses.

Ltac2 with_frame elaborate :=
  let name := Fresh.in_goal @frame in
  Std.intro (Some name) None;
  let frame := Control.hyp name in
  read_cells frame;
  elaborate ().

Ltac2 elaborate_operand operand := with_frame (fun () =>
  Control.refine (fun () => Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
    (Constr.Pretype.expected_oftype (Control.goal ())) operand)).

Notation "'readOperand' e" := (ltac2:(elaborate_operand e))
  (at level 1, e at level 0, only parsing).

(* Reassignment needs the address itself and must never evaluate its left side. *)
Local Ltac2 local_address operand :=
  let value := Constr.pretype operand in
  match Constr.Unsafe.kind value with
  | Constr.Unsafe.Var name =>
      if List.mem Ident.equal name (block_addresses ()) then
        exact $value
      else Control.throw (Invalid_argument (Some (Message.of_string "Assignment needs a mutable local in this block.")))
  | _ => Control.throw (Invalid_argument (Some (Message.of_string "Assignment needs a local name.")))
  end.

Notation "'localAddress' x" := (ltac2:(local_address x))
  (at level 1, x at level 0, only parsing).

Ltac2 assignment_targets operand :=
  let seen := { contents := [] } in
  let rec value_type target :=
    lazy_match! target with
    | (?left, ?right) =>
      let a := value_type left in let b := value_type right in constr:(($a * $b)%type)
    | _ => lazy_match! (Constr.type target) with
      | LocalState.Address _ ?value => value
      | _ => Control.throw_invalid_argument "Assignment needs a mutable local in this block."
      end
    end in
  let rec build target :=
    lazy_match! target with
    | (?left, ?right) =>
      let a := value_type left in let b := value_type right in
      refine '(@BlockExecution.writePair _ _ _ $a $b _ _);
      Control.dispatch [(fun () => build left); (fun () => build right)]
    | _ =>
      if List.mem Constr.equal target (seen.(contents)) then
        Control.throw_invalid_argument "A simultaneous assignment requires distinct targets."
      else ();
      seen.(contents) := target :: seen.(contents);
      exact (BlockExecution.writeCell (localAddress $target))
    end in
  build (Constr.pretype operand).
