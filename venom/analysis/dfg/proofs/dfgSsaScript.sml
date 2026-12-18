Theory dfgSsa
Ancestors
  dfgDefs venomInst venomWf list finite_map pred_set

Theorem dfg_add_uses_defs[local]:
  !vs dfg inst. (dfg_add_uses dfg vs inst).dfg_defs = dfg.dfg_defs
Proof
  Induct >> rw[dfg_add_uses_def, dfg_add_use_def]
QED

Theorem dfg_add_defs_fresh[local]:
  !vs dfg inst.
    ALL_DISTINCT vs /\ DISJOINT (FDOM dfg.dfg_defs) (set vs) ==>
    dfg_add_defs dfg vs inst = FOLDL (\g v. dfg_set_def g v inst) dfg vs
Proof
  Induct >> simp[dfg_add_defs_def] >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`dfg_set_def dfg h inst`, `inst`] mp_tac) >>
  fs[dfg_set_def_def]
QED

Theorem dfg_fold_set_defs_fdom[local]:
  !vs dfg inst.
    FDOM (FOLDL (\g v. dfg_set_def g v inst) dfg vs).dfg_defs =
    set vs UNION FDOM dfg.dfg_defs
Proof
  Induct >> simp[] >> simp[dfg_set_def_def, EXTENSION] >> metis_tac[]
QED

Theorem dfg_build_insts_rev_ssa[local]:
  !insts dfg.
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) insts)) /\
    DISJOINT (FDOM dfg.dfg_defs) (set (FLAT (MAP (\i. i.inst_outputs) insts))) ==>
    dfg_build_insts_rev dfg insts =
    FOLDL
      (\g inst.
        dfg_set_inst_by_id
          (FOLDL (\g v. dfg_set_def g v inst)
            (dfg_add_uses g (operand_vars inst.inst_operands) inst)
            inst.inst_outputs) inst)
      dfg insts
Proof
  Induct >> simp[dfg_build_insts_rev_def, ALL_DISTINCT_APPEND', DISJOINT_UNION'] >>
  rpt gen_tac >> strip_tac >>
  `dfg_add_inst dfg h =
   dfg_set_inst_by_id
     (FOLDL (\g v. dfg_set_def g v h)
       (dfg_add_uses dfg (operand_vars h.inst_operands) h) h.inst_outputs) h` by
    simp[dfg_add_inst_def, dfg_set_inst_by_id_def, dfg_add_defs_fresh,
         dfg_add_uses_defs] >>
  asm_rewrite_tac[] >>
  first_x_assum irule >>
  simp[dfg_set_inst_by_id_def, dfg_fold_set_defs_fdom, dfg_add_uses_defs,
       DISJOINT_UNION]
QED

(* On SSA inputs the overwrite fold gives the same graph. *)
Theorem dfg_build_function_ssa:
  ssa_form fn ==>
  dfg_build_function fn =
  FOLDL
    (\g inst.
      dfg_set_inst_by_id
        (FOLDL (\g v. dfg_set_def g v inst)
          (dfg_add_uses g (operand_vars inst.inst_operands) inst)
          inst.inst_outputs) inst)
    dfg_empty (REVERSE (fn_insts fn))
Proof
  simp[dfg_build_function_def, dfg_build_insts_def, ssa_form_def] >>
  strip_tac >> irule dfg_build_insts_rev_ssa >>
  simp[dfg_empty_def, MAP_REVERSE]
QED
