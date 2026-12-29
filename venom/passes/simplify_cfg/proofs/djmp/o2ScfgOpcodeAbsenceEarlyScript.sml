Theory o2ScfgOpcodeAbsenceEarly
Ancestors
  venomInst unitShapeDefs ctxLookupAgreeHelpers
  o2ScfgDjumpSccp sccpDefs sccpProofsBase dfAnalyzeDefs passSharedDefs
  phiTransform assignElimDefs assignElimStructure
  affineFoldingDefs affineFoldingProofs
  simplifyCfgInvariant singleUseExpansionSupplySim
  list indexedLists option sorting

Overload opcode_absent[local] = ``\op is. EVERY (\i. i.inst_opcode <> op) is``

Theorem scfg_opcode_absence_simplify:
  (op = MEMTOP \/ op = DJMP) /\ opcode_absent op (fn_insts fn) ==>
  opcode_absent op (fn_insts (FST (simplify_cfg_fn_with_labels fn)))
Proof
  mp_tac (Q.INST [`f` |-> `fn`, `R` |-> `\opc. opc <> op`]
    simplify_cfg_fn_with_labels_opcodes) >> rw[] >> res_tac
QED

Theorem scfg_opcode_absence_sue:
  (op = MEMTOP \/ op = DJMP) /\ opcode_absent op (fn_insts fn) /\
  sue_expand_function_supply s fn = (fn',s') ==>
  opcode_absent op (fn_insts fn')
Proof
  mp_tac (Q.INST [`P` |-> `\opc. opc <> op`] sue_expand_function_supply_opcodes) >>
  rw[] >> res_tac
QED

Triviality phi_inst_opcode_absence:
  (op = MEMTOP \/ op = DJMP \/ op = ALLOCA) /\ i.inst_opcode <> op ==>
  (phiTransform$transform_inst dfg i).inst_opcode <> op
Proof
  Cases_on `phi_single_origin dfg i` >> rw[phiTransformTheory.transform_inst_def]
QED

Theorem scfg_opcode_absence_phi_elim:
  MEM op [MEMTOP; DJMP; ALLOCA] /\ opcode_absent op (fn_insts fn) ==>
  opcode_absent op (fn_insts (phiTransform$transform_function fn))
Proof
  simp[fn_insts_def, fn_insts_EVERY_block, phiTransformTheory.transform_function_def,
       EVERY_MAP, combinTheory.o_DEF] >> simp[EVERY_MEM] >>
  rpt strip_tac >> rename1 `MEM bb fn.fn_blocks` >>
  Cases_on `cfg_reachable_of (cfg_analyze fn) bb.bb_label` >>
  gvs[phiTransformTheory.transform_block_def, phiTransformTheory.transform_insts_def,
      phi_partition_insts_def, MEM_FILTER, MEM_MAP] >>
  fs[] >> metis_tac[phi_inst_opcode_absence]
QED

Theorem scfg_opcode_absence_assign_elim:
  opcode_absent op (fn_insts fn) ==> opcode_absent op (fn_insts (assign_elim_function fn))
Proof
  simp[fn_insts_def, MEM_fn_insts_blocks_iff, EVERY_MEM,
       pin_block_mem, pin_list_mem, PULL_EXISTS, pin_kept_fields] >> metis_tac[]
QED

Triviality af_inst_opcode_absence:
  (op = MEMTOP \/ op = DJMP \/ op = ALLOCA) /\ i.inst_opcode <> op ==>
  (af_transform_inst dfg vi i).inst_opcode <> op
Proof
  rw[MEM] >> simp[af_transform_inst_def] >>
  IF_CASES_TAC >> simp[] >> IF_CASES_TAC >> simp[] >>
  CASE_TAC >> simp[] >>
  drule af_rewrite_inst_cases >> strip_tac >> simp[]
QED

Theorem scfg_opcode_absence_affine:
  MEM op [MEMTOP; DJMP; ALLOCA] /\ opcode_absent op (fn_insts fn) ==>
  opcode_absent op (fn_insts (af_transform_function fn))
Proof
  strip_tac >>
  irule (BETA_RULE (Q.SPEC `\g. opcode_absent op (fn_insts g)`
    af_transform_function_preserves)) >>
  asm_rewrite_tac[] >> simp[fn_insts_def, fn_insts_EVERY_block] >>
  rpt strip_tac >>
  `b < LENGTH cur.fn_blocks /\ i < LENGTH (EL b cur.fn_blocks).bb_instructions` by
    (qpat_x_assum `MAP (\bb. (bb.bb_label, LENGTH bb.bb_instructions)) cur.fn_blocks = _`
       (mp_tac o Q.AP_TERM `\xs. (LENGTH xs, SND (EL b xs))`) >>
     simp[] >> strip_tac >>
     `b < LENGTH cur.fn_blocks` by metis_tac[] >>
     qpat_x_assum `SND _ = SND _` mp_tac >> simp[EL_MAP]) >>
  qpat_x_assum `EL i (EL b cur.fn_blocks).bb_instructions = _` (SUBST1_TAC o SYM) >>
  irule IMP_EVERY_LUPDATE >> asm_rewrite_tac[] >> simp[] >>
  irule IMP_EVERY_LUPDATE >>
  fs[EVERY_EL] >> metis_tac[af_inst_opcode_absence]
QED

Triviality sccp_inst_opcode_absence:
  (op = MEMTOP \/ op = DJMP \/ op = ALLOCA) /\ i.inst_opcode <> op ==>
  (sccp_inst vals i).inst_opcode <> op
Proof
  rw[MEM] >> simp[sccp_inst_def] >>
  rpt IF_CASES_TAC >> simp[] >>
  rpt CASE_TAC >> simp[mk_nop_inst_def]
QED

Theorem scfg_opcode_absence_sccp:
  MEM op [MEMTOP; DJMP; ALLOCA] /\ opcode_absent op (fn_insts f) /\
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
  fs[sccp_inst_opcode_absence] >> metis_tac[sccp_inst_opcode_absence]
QED
