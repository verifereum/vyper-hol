Theory o2OpcodeAbsenceEarly
Ancestors
  venomInst unitShapeDefs ctxLookupAgreeHelpers
  o2ScfgDjumpSccp sccpDefs sccpProofsBase dfAnalyzeDefs passSharedDefs
  phiTransform assignElimDefs assignElimStructure
  affineFoldingDefs affineFoldingProofs
  simplifyCfgInvariant singleUseExpansionSupplySim
  list indexedLists option sorting

Overload opcode_absent[local] = ``\op is. EVERY (\i. i.inst_opcode <> op) is``

Theorem o2_opcode_absence_simplify:
  (op = MEMTOP \/ op = DJMP \/ op = ALLOCA) /\ opcode_absent op (fn_insts fn) ==>
  opcode_absent op (fn_insts (FST (simplify_cfg_fn_with_labels fn)))
Proof
  mp_tac (Q.INST [`f` |-> `fn`, `R` |-> `\opc. opc <> op`]
    simplify_cfg_fn_with_labels_opcodes) >> rw[] >> res_tac
QED

Theorem o2_opcode_absence_sue:
  (op = MEMTOP \/ op = DJMP \/ op = ALLOCA) /\ opcode_absent op (fn_insts fn) /\
  sue_expand_function_supply s fn = (fn',s') ==>
  opcode_absent op (fn_insts fn')
Proof
  mp_tac (Q.INST [`P` |-> `\opc. opc <> op`] sue_expand_function_supply_opcodes) >>
  rw[] >> res_tac
QED

Triviality o2_af_inst_opcode_absence:
  (op = MEMTOP \/ op = DJMP \/ op = ALLOCA) /\ i.inst_opcode <> op ==>
  (af_transform_inst dfg vi i).inst_opcode <> op
Proof
  rw[MEM] >> simp[af_transform_inst_def] >>
  IF_CASES_TAC >> simp[] >> IF_CASES_TAC >> simp[] >>
  CASE_TAC >> simp[] >>
  drule af_rewrite_inst_cases >> strip_tac >> simp[]
QED

Theorem o2_opcode_absence_affine:
  (op = MEMTOP \/ op = DJMP \/ op = ALLOCA) /\ opcode_absent op (fn_insts fn) ==>
  opcode_absent op (fn_insts (af_transform_function fn))
Proof
  simp[fn_insts_def, fn_insts_EVERY_block, af_transform_function_def,
       af_transform_block_def, EVERY_MAP, combinTheory.o_DEF] >> simp[EVERY_MEM] >>
  fs[fn_insts_def, fn_insts_EVERY_block, EVERY_MEM] >>
  metis_tac[o2_af_inst_opcode_absence]
QED

Triviality o2_sccp_inst_opcode_absence:
  (op = MEMTOP \/ op = DJMP \/ op = ALLOCA) /\ i.inst_opcode <> op ==>
  (sccp_inst vals i).inst_opcode <> op
Proof
  rw[MEM] >> simp[sccp_inst_def] >>
  rpt IF_CASES_TAC >> simp[] >>
  rpt CASE_TAC >> simp[mk_nop_inst_def]
QED

Theorem o2_opcode_absence_sccp:
  (op = MEMTOP \/ op = DJMP \/ op = ALLOCA) /\ opcode_absent op (fn_insts f) /\
  sccp_function f = SOME g ==> opcode_absent op (fn_insts g)
Proof
  strip_tac >> drule scfg_sccp_blocks >> strip_tac >>
  simp[fn_insts_def, fn_insts_EVERY_block, EVERY_MAP, combinTheory.o_DEF,
       scfg_sccp_block_image] >>
  simp[EVERY_MEM, MEM_MAPi, PULL_EXISTS] >>
  rpt strip_tac >>
  `opcode_absent op x.bb_instructions` by metis_tac[EVERY_fn_block] >>
  `(EL n x.bb_instructions).inst_opcode <> op` by fs[EVERY_EL] >>
  Cases_on `(df_at sccp_bottom (sccp_df_analyze f) x.bb_label n).sl_executable` >>
  fs[o2_sccp_inst_opcode_absence] >> metis_tac[o2_sccp_inst_opcode_absence]
QED
