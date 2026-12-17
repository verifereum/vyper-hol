Theory ghostSitePlacement
Ancestors
  ptrDiscipline runtimeProvenanceSources ctxLookupAgreeHelpers
  ptrSafeRun venomExecSemantics venomState venomInst venomMemDefs
  venomMemProps finite_map list words

Theorem ghost_sites_placed_empty[simp]:
  ghost_sites_placed ctx FEMPTY s
Proof
  simp[ghost_sites_placed_def]
QED

Theorem ghost_sites_placed_mono:
  ghost_sites_placed ctx G s /\ s.vs_alloca_next <= t.vs_alloca_next /\
  t.vs_initial_fmp = s.vs_initial_fmp ==>
  ghost_sites_placed ctx G t
Proof
  rw[ghost_sites_placed_def] >>
  metis_tac[arithmeticTheory.LESS_EQ_TRANS]
QED

Theorem ghost_sites_placed_inst_idx[simp]:
  ghost_sites_placed ctx G (s with vs_inst_idx := k) <=>
  ghost_sites_placed ctx G s
Proof
  simp[ghost_sites_placed_def]
QED

Theorem ghost_sites_placed_set_prov:
  ghost_sites_placed ctx G s /\
  (!b sz. p = SOME (b,sz) ==> b + sz <= s.vs_alloca_next \/
     (ctx_has_dalloca ctx /\ w2n s.vs_initial_fmp <= b)) ==>
  ghost_sites_placed ctx (set_prov G outs p) s
Proof
  rw[ghost_sites_placed_def] >>
  drule_then strip_assume_tac set_prov_source >> res_tac >> gvs[]
QED

Theorem ghost_sites_placed_params:
  ghost_sites_placed ctx G s /\ setup_callee callee args s = SOME t /\
  MEM (SOME (b,sz)) (MAP (op_prov G) ops) ==>
  b + sz <= t.vs_alloca_next \/
  (ctx_has_dalloca ctx /\ w2n t.vs_initial_fmp <= b)
Proof
  rw[setup_callee_def, AllCaseEqs()] >>
  fs[MEM_MAP, ghost_sites_placed_def] >>
  rename1 `SOME (b,sz) = op_prov G opnd` >>
  Cases_on `opnd` >> gvs[op_prov_def] >> metis_tac[]
QED

Theorem ghost_sites_placed_step_prov:
  ghost_sites_placed ctx G s /\ alloca_inv s /\
  step_inst fuel ctx inst s = OK t /\
  (inst.inst_opcode = DALLOCA ==>
     ctx_has_dalloca ctx /\ allocas_below_fmp s) /\
  (!b sz. MEM (SOME (b,sz)) PG ==> b + sz <= s.vs_alloca_next \/
     (ctx_has_dalloca ctx /\ w2n s.vs_initial_fmp <= b)) ==>
  ghost_sites_placed ctx (step_prov PG G inst t) t
Proof
  strip_tac >>
  drule_all step_inst_alloca_frontier >> strip_tac >>
  drule_then assume_tac step_inst_initial_fmp >>
  `ghost_sites_placed ctx G t` by metis_tac[ghost_sites_placed_mono] >>
  Cases_on `inst.inst_opcode = DALLOCA`
  >- (simp[step_prov_def] >> irule ghost_sites_placed_set_prov >> simp[] >>
      gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs(),
          out_prov_def, update_var_def, lookup_var_def, FLOOKUP_UPDATE,
          allocas_below_fmp_def]) >>
  `alloca_next_valid t` by metis_tac[alloca_inv_step_inst, alloca_inv_def] >>
  rw[ghost_sites_placed_def] >>
  drule_all_then strip_assume_tac step_prov_source >>
  fs[ghost_sites_placed_def, alloca_next_valid_def] >>
  metis_tac[EL_MEM, arithmeticTheory.LESS_EQ_TRANS]
QED

Theorem ghost_sites_placed_entry_prov:
  ghost_sites_placed ctx G s ==>
  ghost_sites_placed ctx (entry_prov fn curr G) s
Proof
  Cases_on `lookup_block curr.vs_current_bb fn.fn_blocks` >>
  rw[entry_prov_def, ghost_sites_placed_def] >>
  drule_then strip_assume_tac phis_prov_source
  >- (res_tac >> gvs[]) >>
  rename1 `op_prov G opnd = SOME (b,sz)` >>
  Cases_on `opnd` >> gvs[op_prov_def] >> res_tac >> gvs[]
QED

Theorem ghost_sites_placed_restrict:
  ghost_sites_placed ctx G s ==> ghost_sites_placed ctx (DRESTRICT G dom) s
Proof
  rw[ghost_sites_placed_def] >>
  fs[FLOOKUP_DRESTRICT, AllCaseEqs()] >> metis_tac[]
QED
