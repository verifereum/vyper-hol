Theory o2ScfgOpcodeAbsenceFrame
Ancestors
  concretizeAllocationFree
  venomInst unitShapeDefs ctxLookupAgreeHelpers list rich_list pair option finite_map
  concretizeMemLocDefs passSharedDefs passTransform mem2varDefs
  venomPassDispatcher fmpLowerDefs fmpLowerProps fmpPruneDefs fmpStepLayout
  fmpStepRewrite fmpStepPredicateTransport fmpEntryRootPhase fmpRestoreErase

Overload opcode_absent[local] = ``\excluded is. EVERY (\i. i.inst_opcode <> excluded) is``
Overload blocks_opcode_absent[local] = ``\excluded bbs. EVERY (\bb. opcode_absent excluded bb.bb_instructions) bbs``

Theorem scfg_opcode_absence_concretize:
  (excluded = MEMTOP \/ excluded = DJMP) /\
  opcode_absent excluded (fn_insts f) /\
  concretize_function_fuel_in_context fuel ctx reserved f = SOME g ==>
  opcode_absent excluded (fn_insts g)
Proof
  mp_tac (Q.INST [`fn` |-> `f`, `fn'` |-> `g`,
    `P` |-> `\opc. opc <> excluded`] concretize_function_in_context_opcode_property) >>
  simp[EVERY_MEM] >> rw[] >> metis_tac[]
QED

Triviality m2v_promote_opcode_absence:
  i.inst_opcode <> excluded /\ (excluded = MEMTOP \/ excluded = DJMP) ==>
  opcode_absent excluded (m2v_promote_inst v a sz i)
Proof
  rw[m2v_promote_inst_def] >> rpt CASE_TAC >> gvs[]
QED

Triviality m2v_rewrite_inst_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP) /\
  i.inst_opcode <> excluded ==> opcode_absent excluded (FST (m2v_rewrite_inst_supply p s i))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  simp[m2v_rewrite_inst_supply_def, m2v_promote_inst_supply_def] >>
  rpt CASE_TAC >> gvs[] >>
  rename1 `m2v_promote_inst v a sz i = _` >>
  drule m2v_promote_opcode_absence >>
  disch_then (qspecl_then [`v`, `sz`, `a`] mp_tac) >> fs[]
QED

Triviality m2v_rewrite_insts_opcode_absence:
  !is s. (excluded = MEMTOP \/ excluded = DJMP) /\ opcode_absent excluded is ==> opcode_absent excluded (FST (m2v_rewrite_insts_supply p s is))
Proof
  Induct >> simp[m2v_rewrite_insts_supply_def] >> rpt strip_tac >>
  Cases_on `m2v_rewrite_inst_supply p s h` >>
  rename1 `m2v_rewrite_inst_supply p s h = (out,s1)` >>
  Cases_on `m2v_rewrite_insts_supply p s1 is` >>
  fs[EVERY_APPEND] >> metis_tac[m2v_rewrite_inst_opcode_absence, FST]
QED

Triviality m2v_rewrite_blocks_opcode_absence:
  !bbs s. (excluded = MEMTOP \/ excluded = DJMP) /\ blocks_opcode_absent excluded bbs ==> blocks_opcode_absent excluded (FST (m2v_rewrite_blocks_supply p s bbs))
Proof
  Induct >> simp[m2v_rewrite_blocks_supply_def] >> rpt strip_tac >>
  Cases_on `m2v_rewrite_insts_supply p s h.bb_instructions` >>
  rename1 `m2v_rewrite_insts_supply p s h.bb_instructions = (is,s1)` >>
  Cases_on `m2v_rewrite_blocks_supply p s1 bbs` >>
  fs[] >> metis_tac[m2v_rewrite_insts_opcode_absence, FST]
QED

Theorem scfg_opcode_absence_mem2var:
  (excluded = MEMTOP \/ excluded = DJMP) /\
  opcode_absent excluded (fn_insts f) /\ m2v_transform_function_supply s f = SOME (g,s') ==>
  opcode_absent excluded (fn_insts g)
Proof
  simp[m2v_transform_function_supply_def, m2v_transform_function_supply_checked_def,
       m2v_transform_function_supply_raw_def, AllCaseEqs()] >> rpt strip_tac >>
  gvs[fn_insts_def, fn_insts_EVERY_block] >>
  metis_tac[m2v_rewrite_blocks_opcode_absence, FST]
QED

Triviality fmp_prune_delete_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP) /\
  opcode_absent excluded (fn_insts f) ==> opcode_absent excluded (fn_insts (fmp_prune_delete f param eliminated))
Proof
  Cases_on `f.fn_blocks` >> simp[fmp_prune_delete_def, fn_insts_def, fn_insts_EVERY_block,
                                 EVERY_MAP, combinTheory.o_DEF] >>
  simp[EVERY_MEM, MEM_FILTER, set_param_index_def] >>
  rpt strip_tac >> Cases_on `inst.inst_opcode = RETPC_PARAM` >> fs[] >> metis_tac[]
QED

Theorem scfg_opcode_absence_fmp_prune:
  (excluded = MEMTOP \/ excluded = DJMP) /\
  opcode_absent excluded (fn_insts f) /\ fmp_prune_function f = SOME g ==> opcode_absent excluded (fn_insts g)
Proof
  simp[fmp_prune_function_def, AllCaseEqs()] >> rpt strip_tac >>
  gvs[fn_insts_def] >> metis_tac[fmp_prune_delete_opcode_absence, fn_insts_def]
QED

Triviality fmp_inst_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  i.inst_opcode <> excluded /\ fmp_lower_inst infos ctx runner s i = SOME (out,s') ==>
  opcode_absent excluded out
Proof
  simp[fmp_lower_inst_def, AllCaseEqs()] >> rpt strip_tac >> gvs[mk_inst_def]
QED

Triviality fmp_root_layout_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  fmp_make_root_layout ctx f info runner s = SOME (FmpRootLayout n root newpc s') ==>
  opcode_absent excluded (OPTION_TO_LIST root) /\ opcode_absent excluded (OPTION_TO_LIST newpc)
Proof
  simp[fmp_make_root_layout_def, AllCaseEqs()] >> rpt strip_tac >>
  imp_res_tac split_fmp_entry_retpc_opcode >>
  gvs[callLayoutDefsTheory.OPTION_TO_LIST_def, mk_inst_def, set_param_index_def] >>
  TRY (Cases_on `newpc`) >> gvs[callLayoutDefsTheory.OPTION_TO_LIST_def] >>
  drule_then (fn th => simp[th]) split_fmp_entry_retpc_opcode
QED

Triviality fmp_lower_function_opcode_absence:
  (excluded = MEMTOP \/ excluded = DJMP \/ excluded = ALLOCA) /\
  opcode_absent excluded (fn_insts f) /\ fmp_lower_function ctx s f = SOME (g,s') ==>
  opcode_absent excluded (fn_insts g)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule fmp_lower_function_every >>
  disch_then (qspec_then `\i. i.inst_opcode <> excluded` mp_tac) >>
  (impl_tac >- (
     rpt conj_tac
     >- simp[]
     >- (rpt strip_tac >> irule fmp_inst_opcode_absence >>
         fs[EVERY_MEM] >> metis_tac[])
     >- (rpt strip_tac >> irule (MP_CANON fmp_emit_restores_every) >>
         goal_assum (drule_at Any) >> rw[mk_inst_def] >> gvs[])
     >- metis_tac[fmp_root_layout_opcode_absence]
     >> rpt strip_tac >> drule_all fmp_make_entry_roots_bound >>
     disch_then (qspec_then `0` strip_assume_tac) >> gvs[])) >>
  simp[]
QED

Theorem scfg_opcode_absence_fmp_lower:
  MEM excluded [MEMTOP; DJMP; ALLOCA] /\
  opcode_absent excluded (fn_insts f) /\ fmp_lower_function_with_restores ctx s f = SOME (g,s') ==>
  opcode_absent excluded (fn_insts g)
Proof
  strip_tac >> drule fmp_lower_function_with_restores_strip >> strip_tac >>
  `opcode_absent excluded (fn_insts (strip_dalloca_restores f))` by
    (fs[strip_dalloca_restores_def, fn_insts_def, fn_insts_EVERY_block,
        combinTheory.o_DEF, EVERY_MEM, MEM_fn_insts_blocks_iff, MEM_MAP, MEM_FILTER] >>
     rpt strip_tac >> gvs[MEM_FILTER] >> metis_tac[]) >>
  irule fmp_lower_function_opcode_absence >> fs[] >> metis_tac[]
QED
