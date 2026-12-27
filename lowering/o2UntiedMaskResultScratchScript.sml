(*
 * Scratch definitions: the two O2 result relations of o2UntiedResult that name
 * gas_readings_rel, over gas_readings_mask_rel.  Each is made from the landed
 * definition's own equation by replacing constants, so the landed text is not
 * written a second time.
 *)
Theory o2UntiedMaskResultScratch
Ancestors
  o2UntiedResult gasReadingsMaskScratch e2eDefs

(* The landed equation def with the constants old replaced by new and the
   defined constant by name. *)
fun mask_twin name def old new =
  let
    val eq = concl def
    val landed = fst (strip_comb (lhs (snd (strip_forall eq))))
    val _ = free_in old eq orelse raise Fail (name ^ ": constant not found")
  in
    new_definition (name ^ "_def",
      Term.subst [old |-> new, landed |-> mk_var (name, type_of landed)] eq)
  end;

(* call_result_rel_mods_o2_untied over gas_readings_mask_rel. *)
val call_result_rel_mods_o2_untied_mask_def =
  mask_twin "call_result_rel_mods_o2_untied_mask"
    call_result_rel_mods_o2_untied_def
    ``gas_readings_rel : bytes32 list -> (bytes32 list -> bool) -> bool``
    ``gas_readings_mask_rel : bytes32 list -> (bytes32 list -> bool) -> bool``;

(* calldata_result_rel_mods_o2_untied over the twin above. *)
val calldata_result_rel_mods_o2_untied_mask_def =
  mask_twin "calldata_result_rel_mods_o2_untied_mask"
    calldata_result_rel_mods_o2_untied_def
    ``call_result_rel_mods_o2_untied``
    ``call_result_rel_mods_o2_untied_mask``;
