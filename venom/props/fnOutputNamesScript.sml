Theory fnOutputNames
Ancestors
  cfgTransform cfgTransformProps cfgWf list venomInst venomFnInstsProofs
  venomWf venomWfProps

Theorem fn_all_vars_every_of_outputs:
  !P fn.
    all_reachable fn /\ fn_defs_reach_uses fn /\
    EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
    EVERY (\i. EVERY P i.inst_outputs) (fn_insts fn) ==>
    EVERY P (cfgTransform$fn_all_vars fn)
Proof
  simp[fn_all_vars_in, inst_vars_in_operands, EVERY_MEM] >>
  rpt strip_tac
  >- metis_tac[] >>
  rename1 `MEM opnd inst.inst_operands` >>
  Cases_on `opnd` >> simp[] >>
  rename1 `MEM (Var name) inst.inst_operands` >>
  `inst.inst_opcode <> PHI` by metis_tac[] >>
  qpat_x_assum `MEM inst (fn_insts fn)`
    (strip_assume_tac o SIMP_RULE (srw_ss())
      [fn_insts_def, fn_insts_blocks_flat, MEM_FLAT, MEM_MAP, PULL_EXISTS]) >>
  rename1 `MEM inst bb.bb_instructions` >>
  `def_on_all_paths fn bb (SOME inst) name` by
    metis_tac[fn_defs_reach_uses_def] >>
  `fn_reachable fn bb.bb_label` by fs[all_reachable_def] >>
  drule_all_then (qx_choosel_then [`def_bb`,`def_inst`] strip_assume_tac)
    def_on_all_paths_first_witness >>
  `MEM def_inst (fn_insts fn)` by
    (simp[fn_insts_def, fn_insts_blocks_flat, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
     qexists_tac `def_bb` >> simp[]) >>
  metis_tac[]
QED
