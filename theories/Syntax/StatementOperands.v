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
Local Ltac2 rec block_addresses hypotheses addresses :=
  match hypotheses with
  | [] => Control.throw (Invalid_argument (Some (Message.of_string "Missing do block scope.")))
  | (_, definition, _) :: earlier =>
      match block_mode definition with
      | Some _ => addresses
      | None => match definition with
        | Some value => lazy_match! value with
          | @LocalState.writable _ _ ?cell =>
            match Constr.Unsafe.kind cell with
            | Constr.Unsafe.Var name => block_addresses earlier (name :: addresses)
            | _ => block_addresses earlier addresses
            end
          | _ => block_addresses earlier addresses
          end
        | None => block_addresses earlier addresses
        end
      end
  end.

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
  let addresses := block_addresses (List.rev (Control.hyps ())) [] in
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
      if List.mem Ident.equal name (block_addresses (List.rev (Control.hyps ())) []) then
        exact $value
      else Control.throw (Invalid_argument (Some (Message.of_string "Assignment needs a mutable local in this block.")))
  | _ => Control.throw (Invalid_argument (Some (Message.of_string "Assignment needs a local name.")))
  end.

Notation "'localAddress' x" := (ltac2:(local_address x))
  (at level 1, x at level 0, only parsing).
