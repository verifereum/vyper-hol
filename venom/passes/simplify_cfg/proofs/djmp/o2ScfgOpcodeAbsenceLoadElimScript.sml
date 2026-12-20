Theory o2ScfgOpcodeAbsenceLoadElim
Ancestors
  loadElimRoundStructure loadElimOriginHelpers loadElimDefs
  ctxLookupAgreeHelpers passSharedDefs venomInst list pair

Triviality load_elim_inst_opcode_absence:
  excluded <> ASSIGN /\ excluded <> NOP /\ inst.inst_opcode <> excluded ==>
  (load_elim_inst ctx actions ll inst).inst_opcode <> excluded
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `load_elim_inst ctx actions ll inst = inst` >- simp[] >>
  drule_at (Pat `transformed <> inst`) load_elim_inst_changed >>
  disch_then (qspecl_then [`ll`, `ctx`, `actions`] mp_tac) >>
  simp[] >> strip_tac >>
  gvs[mk_assign_inst_def, mk_nop_inst_def]
QED

Triviality load_elim_round_opcode_absence:
  excluded <> PHI /\ excluded <> ASSIGN /\ excluded <> NOP /\
  EVERY (\i. i.inst_opcode <> excluded) (fn_insts fn) ==>
  EVERY (\i. i.inst_opcode <> excluded)
    (fn_insts (FST (load_elim_one su ctx g result original fn)))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `collected = collect_phi_actions su
    (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) ctx g result original fn` >>
  PairCases_on `collected` >> fs[markerTheory.Abbrev_def] >>
  qpat_x_assum `_ = collect_phi_actions _ _ _ _ _ _ _`
    (mp_tac o MATCH_MP le_round_blocks o SYM) >>
  fs[fn_insts_def, fn_insts_EVERY_block] >> strip_tac >>
  fs[EVERY_MEM] >> rpt strip_tac >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >> gvs[] >>
  qpat_x_assum `!bb. MEM bb _ ==> _` drule >> strip_tac
  >- (drule phis_for_block_member >> strip_tac >> gvs[]) >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >> gvs[] >>
  metis_tac[GEN_ALL load_elim_inst_opcode_absence]
QED

Theorem scfg_opcode_absence_load_elim:
  (excluded = MEMTOP \/ excluded = DJMP) /\
  EVERY (\i. i.inst_opcode <> excluded) (fn_insts fn) ==>
  EVERY (\i. i.inst_opcode <> excluded)
    (fn_insts (FST (load_elim_function_supplied su fn)))
Proof
  strip_tac >>
  PURE_REWRITE_TAC [load_elim_function_supplied_def, LET_THM, pairTheory.UNCURRY] >>
  BETA_TAC >>
  ntac 5 (irule load_elim_round_opcode_absence >> simp[]) >>
  gvs[]
QED
