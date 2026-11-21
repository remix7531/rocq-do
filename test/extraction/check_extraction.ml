(* SPDX-FileCopyrightText: 2026 remix7531 <remix7531@mailbox.org>
   SPDX-License-Identifier: MIT *)

let bytes hex =
  List.init (String.length hex / 2) (fun i ->
    Char.chr (int_of_string ("0x" ^ String.sub hex (2 * i) 2)))

(* The author generated the 66 vectors in vectors.tsv. The one published
   tag is the RFC vector asserted below. *)
let check_vector line =
  match String.split_on_char '\t' line with
  | [key; message; tag] when String.length key = 64 && String.length tag = 32
      && String.length message mod 2 = 0 ->
      if Algorithms.poly1305 (bytes key) (bytes message) <> bytes tag then
        failwith ("Poly1305 tag mismatch for key " ^ key ^ " and message " ^ message)
  | _ -> failwith "Expected a 32-byte key, a whole-byte message and a 16-byte tag"

let check_early_exit f expected =
  let allocated limit =
    Gc.full_major ();
    let before = Gc.allocated_bytes () in
    let answer = f (Sys.opaque_identity limit) in
    if answer <> expected then failwith "Wrong range result";
    Gc.allocated_bytes () -. before
  in
  let small = allocated 10 in
  let large = allocated 500_000 in
  if large > small +. 4096. then failwith "Early exit allocated in proportion to the range"

let () =
  assert (Algorithms.sumTo 5 = 10);
  assert (Algorithms.listSum [] = 0);
  assert (Algorithms.listSum [3; 1; 2] = 6);
  let calls = ref 0 in
  let initialize n = incr calls; n + 1 in
  assert (Algorithms.sharedInitializer initialize 3 = 16);
  assert (!calls = 1);
  assert (Algorithms.tagBytes (Algorithms.readLE (bytes "80ff") true) =
    bytes "80ff0100000000000000000000000000");
  assert (Algorithms.tagBytes (Algorithms.readLE (bytes "80ff") false) =
    bytes "80ff0000000000000000000000000000");
  let message = List.of_seq (String.to_seq "Cryptographic Forum Research Group") in
  assert (Algorithms.poly1305 Algorithms.rfc_key message = bytes "a8061dc1305136c6c22b8baf0c0127a9");
  check_early_exit Algorithms.firstInRange 0;
  check_early_exit Algorithms.firstStepped 0;
  check_early_exit Algorithms.shortZip 7;
  check_early_exit Algorithms.firstWitness 0;
  let input = open_in Sys.argv.(1) in
  let rec check_all count =
    match input_line input with
    | line -> check_vector line; check_all (count + 1)
    | exception End_of_file -> count
  in
  let count = Fun.protect ~finally:(fun () -> close_in input) (fun () -> check_all 0) in
  if count <> 66 then failwith (Printf.sprintf "Expected 66 reference vectors, read %d" count)
