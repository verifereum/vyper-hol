Theory dftCreateReadingsAppendTexts
Ancestors
  cfgNormSupplySim frameRel fnBlockBodySteps codegenSymRel asmSymBridge

(* Each relation naming a walked state between stage 8 and the assembly
   start, at its own left-hand side, implying itself with the same pad
   appended to the GAS readings of every state it relates. *)
fun vs_pad v = ``^v with vs_gas_readings := (^v).vs_gas_readings ++ (pad:bytes32 list)``;
fun as_pad v = ``^v with as_gas_readings := (^v).as_gas_readings ++ (pad:bytes32 list)``;
fun ss_pad v =
  ``^v with sym_base := (^v).sym_base with
      as_gas_readings := (^v).sym_base.as_gas_readings ++ (pad:bytes32 list)``;

fun append_text def pads =
  let
    val l = lhs (snd (strip_forall (concl def)))
    fun var n = valOf (List.find (fn v => fst (dest_var v) = n) (free_vars l))
  in mk_imp (l, subst (map (fn (n, f) => var n |-> f (var n)) pads) l) end;

val append_texts =
  [("supply_state_agree", append_text supply_state_agree_def
      [("st", vs_pad), ("st'", vs_pad)]),
   ("fn_frame_inv", append_text fn_frame_inv_def [("vs", vs_pad), ("as", as_pad)]),
   ("body_plan_inv_reloc", append_text body_plan_inv_reloc_def
      [("vs", vs_pad), ("as", as_pad)]),
   ("asm_sym_rel_own", append_text asm_sym_rel_own_def [("cs", as_pad), ("ss", ss_pad)]),
   ("sym_frame_inv_own", append_text sym_frame_inv_own_def
      [("cs", as_pad), ("ss", ss_pad)])];

val () = List.app (fn (n, t) =>
  (print ("\n=== " ^ n ^ " under appended readings ===\n"); print_term t; print "\n"))
  append_texts;
