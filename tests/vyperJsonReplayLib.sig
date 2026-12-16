signature vyperJsonReplayLib = sig
  (* Concrete logical trace lists, with same-file fixture dependencies applied. *)
  val prepare_file : string -> (string * Term.term) list
  (* The case name, encoded run_test argument and kernel replay theorem. *)
  val replay_file : string -> (string * Term.term * Thm.thm) list
end
