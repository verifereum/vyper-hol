Theory makeSsaCurrentPrefixCompatibility
Ancestors
  makeSsaCurrentPrefixMaps makeSsaDefs venomInst finite_map

(* Both original PHIs can collapse to one external source.  Their endpoint
   owners are the two distinct original output variables, not src's owner. *)
Theorem current_prefix_cleanup_shared_source_probe:
  simplify_current_phi
    (mk_inst 0 PHI [Label "left"; Var "src"; Label "right"; Var "src"] ["dst1"]) =
    mk_inst 0 ASSIGN [Var "src"] ["dst1"] /\
  simplify_current_phi
    (mk_inst 1 PHI [Label "left"; Var "src"; Label "right"; Var "src"] ["dst2"]) =
    mk_inst 1 ASSIGN [Var "src"] ["dst2"]
Proof
  simp[current_prefix_back_def, current_prefix_pull_def, mk_inst_def] >> EVAL_TAC
QED
