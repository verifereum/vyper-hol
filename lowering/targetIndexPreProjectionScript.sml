Theory targetIndexPreProjection
Ancestors targetPlaceSim targetPlaceSimCasesBase supportedExprs exprSimHypsDefs

(* A target's recursive precondition supplies the precondition at each
   index, at whichever well-formed source state has reached that index. *)
Theorem target_indices_pre_mods_index:
  !bt mods cenv cx env.
    target_indices_pre_mods mods cenv cx env bt ==>
    !e es. MEM e (target_indices bt) /\ expr_sim_inv_mods mods cenv cx env es ==>
           expr_body_pre_mods mods cenv cx env e es
Proof
  recInduct base_assignment_target_induct >>
  simp[target_indices_pre_mods_def,target_indices_def] >>
  metis_tac[]
QED
