(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

(* The syntax modules share the command type from BlockExecution, so a return
   inside a branch or handler can exit the enclosing block. *)
From Do.Syntax Require Export Blocks LoopStatements BranchStatements ActionStatements
  LocalDeclarations ExceptionStatements ForwardedActions ImplicitBlocks.
