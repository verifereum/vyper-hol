Theory o2LateFmp
Ancestors
  o2DynRootsDefs
  o2LateRow o2LateRowShared fmpLowerDefs fmpLowerProps fmpStepRewriteOrigin
  fmpStepPredicateTransport fmpStepLayout fmpEntryRootPhase
  fmpRestoreEraseProps fmpRestoreEraseShape fmpRestoreCheck venomPassDispatcher
  fmpStepOpaque fmpStepRewriteSupply fmpReclaimProps fmpAliasProps
  irSupply venomFnScheduleRunner lowerDloadPtrStatic pointerClosure
  pointerConfinedDefs ptrDiscipline o1PassContract venomInst callLayoutDefs
  pred_set finite_map list rich_list
  venomWf venomFnInstsProofs o2PassContract fmpStepMakeSsa fmpStepBridge passSimulationProofs makeSsaCurrentCfg
  readonlyMemoryArgsOrigin invokeCopyFwdCommonDefs venomFnScheduleRunnerProps

Theorem fmp_late_inst_image[local]:
  pre_fmp_opcode i.inst_opcode /\
  fmp_lower_inst infos ctx runner s i = SOME (out,s') /\ MEM j out ==>
  j = i \/
  (i.inst_opcode = DALLOCA /\ ?size old.
     i.inst_operands = [size] /\ i.inst_outputs = [old] /\
     ((j.inst_opcode = BUMP /\ j.inst_outputs = [old;runner]) \/
      (j.inst_opcode = ADD /\ j.inst_operands = [size;Lit 31w]))) \/
  MEM j.inst_opcode [INVOKE; NOT; AND]
Proof
  rpt strip_tac >>
  gvs[fmp_lower_inst_def, pre_fmp_opcode_def, AllCaseEqs(), mk_inst_def] >>
  metis_tac[]
QED

Theorem fmp_install_root_origin[local]:
  fmp_install_root ctx fn (FmpRootLayout n root pc s) blocks = SOME (out,s') /\
  MEM j (fn_insts_blocks out) ==>
  MEM j (fn_insts_blocks blocks) \/
  MEM j (OPTION_TO_LIST root) \/ MEM j (OPTION_TO_LIST pc)
Proof
  Cases_on `blocks` >> simp[fmp_install_root_def] >>
  rpt strip_tac >> Cases_on `fn_is_context_entry ctx fn` >>
  gvs[fn_insts_blocks_def, MEM_APPEND] >>
  metis_tac[MEM_TAKE, MEM_DROP_IMP]
QED

Theorem fmp_entry_install_origin[local]:
  MEM j (fn_insts_blocks (fmp_install_entry_roots entry roots blocks)) ==>
  MEM j (fn_insts_blocks blocks) \/ ?lbl. FLOOKUP roots lbl = SOME j
Proof
  simp[fmp_install_entry_roots_def, fn_insts_blocks_MEM, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> rename1 `MEM bb blocks` >>
  Cases_on `FLOOKUP roots bb.bb_label` >> gvs[MEM_APPEND] >>
  metis_tac[MEM_TAKE, MEM_DROP_IMP]
QED

Theorem fmp_root_layout_inserted_opcodes[local]:
  fmp_make_root_layout ctx fn info runner s = SOME (FmpRootLayout n root pc s') ==>
  EVERY (\i. i.inst_opcode = FMP_PARAM) (OPTION_TO_LIST root) /\
  EVERY (\i. i.inst_opcode = RETPC_PARAM) (OPTION_TO_LIST pc)
Proof
  Cases_on `split_fmp_entry fn` >> simp[fmp_make_root_layout_def] >>
  Cases_on `x` >> rename1 `split_fmp_entry fn = SOME (FmpEntryLayout users oldpc suffix)` >>
  Cases_on `oldpc` >> gvs[fmp_make_root_layout_def, AllCaseEqs(),
    OPTION_TO_LIST_def, set_param_index_def, mk_inst_def] >>
  rpt strip_tac >> gvs[OPTION_TO_LIST_def, set_param_index_def, mk_inst_def] >>
  drule fmpLowerPropsTheory.split_fmp_entry_retpc_opcode >> simp[]
QED

Theorem fmp_late_function_image[local]:
  (!i. MEM i (fn_insts fn) ==> pre_fmp_opcode i.inst_opcode) /\
  fmp_lower_function_with_info infos ctx s fn = SOME (fn',s') /\
  runner = FST (fresh_ir_var s) /\ MEM j (fn_insts fn') ==>
  MEM j (fn_insts fn) \/
  (?i. MEM i (fn_insts fn) /\ i.inst_opcode = DALLOCA /\ ?size old.
     i.inst_operands = [size] /\ i.inst_outputs = [old] /\
     ((j.inst_opcode = BUMP /\ j.inst_outputs = [old;runner]) \/
      (j.inst_opcode = ADD /\ j.inst_operands = [size;Lit 31w]))) \/
  (j.inst_opcode = ASSIGN /\ j.inst_outputs = [runner]) \/
  MEM j.inst_opcode [INVOKE; NOT; AND; FMP_PARAM; RETPC_PARAM; INITIAL_FMP]
Proof
  strip_tac >>
  qpat_x_assum `fmp_lower_function_with_info _ _ _ _ = _` mp_tac >>
  simp[NoAsms, fmp_lower_function_with_info_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  drule fmp_checked_seal_some >> strip_tac >> gvs[fmp_seal_def, fn_insts_def] >>
  (drule fmp_entry_install_origin >> strip_tac
  >- (drule_all fmp_install_root_origin >> strip_tac
      >- (fs[fn_insts_blocks_MEM] >>
          drule_all fmp_lower_blocks_origin >> strip_tac
          >- (`pre_fmp_opcode i.inst_opcode` by metis_tac[] >>
              drule_all fmp_late_inst_image >> simp[] >> metis_tac[])
          >> gvs[mk_inst_def]) >>
      drule fmp_root_layout_inserted_opcodes >> simp[EVERY_MEM] >> metis_tac[]) >>
  Cases_on `fn_is_context_entry ctx fn /\ info.fi_needs_fmp` >>
  gvs[AllCaseEqs(), FLOOKUP_EMPTY] >>
  drule_all fmp_make_entry_roots_bound >> disch_then (qspec_then `0` strip_assume_tac) >> simp[])
QED

val runner_operand_ok = ``\runner i.
  MEM (Var runner) i.inst_operands ==>
  (i.inst_opcode = BUMP /\
   ?size. i.inst_operands = [Var runner; size] /\ size <> Var runner) \/
  (i.inst_opcode = INVOKE /\
   ?front. i.inst_operands = front ++ [Var runner] /\ ~MEM (Var runner) front)``

Triviality fmp_runner_inst_use:
  fmp_lower_inst infos ctx runner s inst = SOME (out,s') /\
  pre_fmp_opcode inst.inst_opcode /\ MEM runner s.irs_used_vars /\
  ~MEM (Var runner) inst.inst_operands /\ MEM i out ==>
  ^runner_operand_ok runner i
Proof
  Cases_on `inst.inst_opcode = DALLOCA`
  >- (rpt strip_tac >> gvs[fmp_lower_inst_def, mk_inst_def, AllCaseEqs()] >>
      imp_res_tac fresh_ir_var_contract >> gvs[] >> metis_tac[]) >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- (rpt strip_tac >> gvs[fmp_lower_inst_def, AllCaseEqs()] >>
      drule fmp_resolve_invoke_some >> strip_tac >>
      Cases_on `(fmp_info_of_signature sig).fi_needs_fmp` >>
      gvs[MEM_APPEND] >> metis_tac[APPEND]) >>
  rpt strip_tac >> gvs[pre_fmp_opcode_def, fmp_lower_inst_def, AllCaseEqs()]
QED

Triviality fmp_indexed_runner_use:
  fmp_lower_indexed infos ctx runner lbl k s restores insts = SOME (out,left,s') /\
  ir_supply_inst_ok s /\ MEM runner s.irs_used_vars /\
  (!p. ~MEM (p,runner) restores) /\
  EVERY (\i. pre_fmp_opcode i.inst_opcode /\ ~MEM (Var runner) i.inst_operands) insts ==>
  EVERY (^runner_operand_ok runner) out
Proof
  map_every qid_spec_tac [`s'`, `left`, `out`, `restores`, `s`, `k`] >>
  Induct_on `insts` >- simp[fmp_lower_indexed_def] >>
  simp[fmpLowerIndexedPropsTheory.fmp_lower_indexed_cons, AllCaseEqs()] >>
  rpt strip_tac >> gvs[EVERY_APPEND] >>
  drule_all fmp_emit_restores_supply >> strip_tac >>
  drule_all fmp_lower_inst_supply >> strip_tac >>
  drule fmpLowerIndexedPropsTheory.fmp_select_point_restores_once >> strip_tac >>
  fs[dretDesugarProofsTheory.dret_supply_extends_def] >>
  rpt conj_tac
  >- (simp[EVERY_MEM] >> rpt strip_tac >>
      drule fmp_emit_restores_assign_origin >> disch_then drule >>
      strip_tac >> gvs[mk_inst_def] >> metis_tac[])
  >- (simp[EVERY_MEM] >> rpt strip_tac >>
      `MEM runner s0.irs_used_vars` by simp[MEM_APPEND] >>
      drule_all (BETA_RULE fmp_runner_inst_use) >> simp[]) >>
  first_x_assum irule >> metis_tac[MEM_APPEND]
QED

Triviality fmp_blocks_runner_use:
  fmp_lower_blocks infos ctx runner s restores bbs = SOME (FmpBlocksResult out left s') /\
  ir_supply_inst_ok s /\ MEM runner s.irs_used_vars /\
  (!p. ~MEM (p,runner) restores) /\
  EVERY (\i. pre_fmp_opcode i.inst_opcode /\ ~MEM (Var runner) i.inst_operands)
    (fn_insts_blocks bbs) ==>
  EVERY (^runner_operand_ok runner) (fn_insts_blocks out)
Proof
  map_every qid_spec_tac [`s'`, `left`, `out`, `restores`, `s`] >>
  Induct_on `bbs` >- simp[fmp_lower_blocks_def, fn_insts_blocks_def] >>
  simp[fmp_lower_blocks_def, fn_insts_blocks_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[fn_insts_blocks_def, EVERY_APPEND] >>
  drule_all fmp_lower_indexed_supply >> strip_tac >>
  fs[dretDesugarProofsTheory.dret_supply_extends_def] >>
  conj_tac >- (drule_all (BETA_RULE fmp_indexed_runner_use) >> simp[]) >>
  first_x_assum irule >> metis_tac[MEM_APPEND, fmpLowerIndexedPropsTheory.fmp_lower_indexed_leftover]
QED

Triviality fmp_runner_restore_vars:
  !infos ctx fn plan restore_point base_var. analyze_fmp_reclaims infos ctx fn = SOME plan /\
  MEM (restore_point,base_var) (fmp_plan_to_alist fn plan) ==> MEM base_var (fn_ir_vars fn)
Proof
  rpt gen_tac >> simp[fmpLowerPropsTheory.MEM_fmp_plan_to_alist] >> strip_tac >>
  drule_all analyze_fmp_reclaims_target_checked >> strip_tac >>
  Cases_on `fmp_dalloca_query (fn_insts fn) env base_var` >>
  gvs[fmpReclaimDefsTheory.fmp_restore_target_ok_def, fmpReclaimDefsTheory.fmp_mark_dead_def,
      fmp_dalloca_query_exact] >>
  `?i. MEM i (fn_insts fn) /\ fmp_base_output i = SOME base_var` by metis_tac[fmp_base_analyze_origin, MEM] >>
  gvs[fn_ir_vars_def, block_ir_vars_def, inst_ir_vars_def,
      fn_insts_def, fn_insts_blocks_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  metis_tac[fmp_base_output_member]
QED

Triviality fmp_entry_roots_var_supply:
  fmp_make_entry_roots cfg ends runner s labels = SOME (roots,t) ==>
  t.irs_used_vars = s.irs_used_vars /\ (ir_supply_inst_ok s ==> ir_supply_inst_ok t)
Proof
  map_every qid_spec_tac [`t`, `roots`, `s`] >>
  Induct_on `labels` >> simp[fmp_make_entry_roots_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >> first_x_assum drule >> strip_tac >>
  imp_res_tac fresh_inst_id_contract >> gvs[fresh_inst_id_def]
QED

Theorem fmp_lower_function_runner_use:
  fmp_lower_function ctx s fn = SOME (fn',s') /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  EVERY (\i. pre_fmp_opcode i.inst_opcode) (fn_insts fn) /\
  runner = FST (fresh_ir_var s) ==>
  !i. MEM i (fn_insts fn') /\ MEM (Var runner) i.inst_operands ==>
      (i.inst_opcode = BUMP /\
       ?size. i.inst_operands = [Var runner; size] /\ size <> Var runner) \/
      (i.inst_opcode = INVOKE /\
       ?front. i.inst_operands = front ++ [Var runner] /\
               ~MEM (Var runner) front)
Proof
  strip_tac >> Cases_on `fresh_ir_var s` >> gvs[] >>
  rename1 `fresh_ir_var s = (runner,start)` >>
  drule_all dretDesugarProofsTheory.fresh_var_extends_ok >> strip_tac >>
  `~MEM runner (fn_ir_vars fn) /\ MEM runner start.irs_used_vars` by
    (drule fresh_ir_var_contract >>
     fs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM] >> metis_tac[]) >>
  `!i. MEM i (fn_insts fn) ==> ~MEM (Var runner) i.inst_operands` by metis_tac[fn_ir_vars_operand] >>
  qpat_x_assum `fmp_lower_function _ _ _ = _` mp_tac >>
  simp[NoAsms, fmp_lower_function_def, fmp_lower_function_with_info_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  imp_res_tac fmp_checked_seal_some >> gvs[fmp_seal_def, fn_insts_def] >>
  rpt strip_tac >> res_tac >> gvs[] >>
  drule fmp_make_root_layout_used_vars >> strip_tac >>
  drule_all fmp_make_root_layout_inst_ok >> strip_tac >>
  rename1 `fmp_lower_blocks infos ctx runner walk _ _ = SOME _` >>
  `MEM runner walk.irs_used_vars /\ ir_supply_inst_ok walk` by
    (Cases_on `fn_is_context_entry ctx fn /\ info.fi_needs_fmp` >>
     gvs[AllCaseEqs()] >> drule fmp_entry_roots_var_supply >> simp[]) >>
  `EVERY (^runner_operand_ok runner) (fn_insts_blocks blocks)` by
    (drule (BETA_RULE fmp_blocks_runner_use) >> simp[EVERY_MEM] >>
     impl_tac >- (conj_tac >- metis_tac[fmp_runner_restore_vars] >> fs[EVERY_MEM]) >>
     simp[]) >>
  (drule fmp_entry_install_origin >> strip_tac
   >- (drule_all fmp_install_root_origin >> strip_tac
       >- (fs[EVERY_MEM] >> res_tac) >>
       `?users oldpc suffix. split_fmp_entry fn = SOME (FmpEntryLayout users oldpc suffix)` by
         (qpat_x_assum `fmp_make_root_layout _ _ _ _ _ = _` mp_tac >>
          Cases_on `split_fmp_entry fn` >> simp[fmp_make_root_layout_def] >>
          Cases_on `x` >> simp[]) >>
       `MEM i (OPTION_TO_LIST oldpc)` by metis_tac[fmp_make_root_layout_operand_origin] >>
       Cases_on `oldpc` >> gvs[OPTION_TO_LIST_def] >>
       drule fmpStepRestrictionClosureTheory.split_fmp_entry_retpc_operands >> strip_tac >> gvs[]) >>
   Cases_on `fn_is_context_entry ctx fn /\ info.fi_needs_fmp` >>
   gvs[AllCaseEqs(), FLOOKUP_EMPTY] >>
   drule_all fmp_make_entry_roots_bound >> disch_then (qspec_then `0` strip_assume_tac) >> gvs[])
QED

Triviality fmp_inst_fresh_output_count:
  fmp_lower_inst infos ctx runner s i = SOME (out,t) /\
  ~MEM v i.inst_outputs /\ v <> runner ==>
  LENGTH (FILTER (\j. MEM v j.inst_outputs) out) <=
    if ~MEM v s.irs_used_vars /\ MEM v t.irs_used_vars then 1 else 0
Proof
  Cases_on `i.inst_opcode = DALLOCA`
  >- (rpt strip_tac >> gvs[fmp_lower_inst_def, AllCaseEqs(), mk_inst_def] >>
      rpt (dxrule fresh_ir_var_contract >> strip_tac) >>
      gvs[fresh_inst_id_def] >> rw[] >> gvs[]) >>
  rpt strip_tac >> gvs[fmp_lower_inst_def, AllCaseEqs(), MEM_APPEND] >> rw[] >> gvs[]
QED

Triviality fmp_indexed_fresh_output_count:
  fmp_lower_indexed infos ctx runner lbl k s restores code = SOME (out,left,t) /\
  ir_supply_inst_ok s /\ v <> runner /\ EVERY (\i. ~MEM v i.inst_outputs) code ==>
  LENGTH (FILTER (\i. MEM v i.inst_outputs) out) <=
    if ~MEM v s.irs_used_vars /\ MEM v t.irs_used_vars then 1 else 0
Proof
  map_every qid_spec_tac [`t`,`left`,`out`,`restores`,`s`,`k`] >>
  Induct_on `code` >- simp[fmp_lower_indexed_def] >>
  simp[fmpLowerIndexedPropsTheory.fmp_lower_indexed_cons, FILTER_APPEND] >>
  rpt strip_tac >> gvs[FILTER_APPEND] >>
  drule_all fmp_emit_restores_supply >> strip_tac >>
  drule_all fmp_lower_inst_supply >> strip_tac >>
  drule_all fmp_lower_indexed_supply >> strip_tac >>
  `FILTER (\i. MEM v i.inst_outputs) prefix = []` by
    (simp[FILTER_EQ_NIL, EVERY_MEM] >> rpt strip_tac >>
     drule fmp_emit_restores_assign_origin >> disch_then drule >> strip_tac >> gvs[mk_inst_def]) >>
  drule_all fmp_inst_fresh_output_count >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  Cases_on `MEM v s.irs_used_vars` >> Cases_on `MEM v s0.irs_used_vars` >>
  Cases_on `MEM v s1.irs_used_vars` >> Cases_on `MEM v t.irs_used_vars` >>
  gvs[dretDesugarProofsTheory.dret_supply_extends_def, MEM_APPEND] >> decide_tac
QED

Triviality fmp_blocks_fresh_output_count:
  fmp_lower_blocks infos ctx runner s restores bbs = SOME (FmpBlocksResult out left t) /\
  ir_supply_inst_ok s /\ v <> runner /\
  EVERY (\i. ~MEM v i.inst_outputs) (fn_insts_blocks bbs) ==>
  LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts_blocks out)) <=
    if ~MEM v s.irs_used_vars /\ MEM v t.irs_used_vars then 1 else 0
Proof
  map_every qid_spec_tac [`t`,`left`,`out`,`restores`,`s`] >>
  Induct_on `bbs` >- simp[fmp_lower_blocks_def, fn_insts_blocks_def] >>
  simp[fmp_lower_blocks_def, AllCaseEqs(), fn_insts_blocks_def] >>
  rpt strip_tac >> gvs[fn_insts_blocks_def, FILTER_APPEND, EVERY_APPEND] >>
  drule_all fmp_lower_indexed_supply >> strip_tac >>
  drule_all fmp_lower_blocks_supply >> strip_tac >>
  drule_all fmp_indexed_fresh_output_count >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  rename1 `fmp_lower_blocks infos ctx runner next_supply later bbs = _` >>
  Cases_on `MEM v s.irs_used_vars` >> Cases_on `MEM v next_supply.irs_used_vars` >>
  Cases_on `MEM v t.irs_used_vars` >>
  gvs[dretDesugarProofsTheory.dret_supply_extends_def, MEM_APPEND] >> decide_tac
QED

Triviality fmp_layout_output_origin:
  fmp_make_root_layout ctx fn info runner s = SOME (FmpRootLayout n root pc t) /\
  (MEM j (OPTION_TO_LIST root) \/ MEM j (OPTION_TO_LIST pc)) ==>
  j.inst_outputs = [runner] \/
  ?i. MEM i (fn_insts fn) /\ j.inst_outputs = i.inst_outputs
Proof
  Cases_on `split_fmp_entry fn` >> simp[fmp_make_root_layout_def] >>
  Cases_on `x` >> rename1 `split_fmp_entry fn = SOME (FmpEntryLayout users oldpc tail)` >>
  drule split_fmp_entry_reconstruct >> strip_tac >>
  Cases_on `oldpc` >>
  gvs[fmp_make_root_layout_def, AllCaseEqs(), OPTION_TO_LIST_def, mk_inst_def,
      set_param_index_def, fn_insts_def, fn_insts_blocks_def, MEM_APPEND] >>
  rpt strip_tac >> gvs[OPTION_TO_LIST_def, mk_inst_def, set_param_index_def] >> metis_tac[]
QED

Triviality fmp_root_filter_count:
  fmp_install_root ctx fn (FmpRootLayout n root pc s) blocks = SOME (out,t) /\
  EVERY (\i. ~MEM v i.inst_outputs) (OPTION_TO_LIST root ++ OPTION_TO_LIST pc) ==>
  LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts_blocks out)) <= LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts_blocks blocks))
Proof
  Cases_on `blocks` >> simp[fmp_install_root_def] >>
  Cases_on `fn_is_context_entry ctx fn` >>
  rpt strip_tac >> gvs[fn_insts_blocks_def, FILTER_APPEND, GSYM FILTER_EQ_NIL] >>
  qabbrev_tac `xs = h.bb_instructions` >>
  qabbrev_tac `cut = if pc = NONE then 0 else 1` >>
  `DROP (n + cut) xs = DROP cut (DROP n xs)` by
    simp[DROP_DROP_T, arithmeticTheory.ADD_COMM] >>
  `TAKE cut (DROP n xs) ++ DROP cut (DROP n xs) = (DROP n xs:instruction list)` by simp[] >>
  `TAKE n xs ++ DROP n xs = (xs:instruction list)` by simp[] >>
  rpt (qpat_x_assum `TAKE _ _ ++ DROP _ _ = _`
     (mp_tac o Q.AP_TERM `\(ys:instruction list). LENGTH (FILTER (\i. MEM v i.inst_outputs) ys)`)) >>
  simp[FILTER_APPEND] >> decide_tac
QED

Triviality fmp_entry_roots_filter:
  (!l i. FLOOKUP roots l = SOME i ==> ~MEM v i.inst_outputs) ==>
  !entry blocks.
  FILTER (\i. MEM v i.inst_outputs) (fn_insts_blocks (fmp_install_entry_roots entry roots blocks)) =
  FILTER (\i. MEM v i.inst_outputs) (fn_insts_blocks blocks)
Proof
  strip_tac >> gen_tac >> Induct_on `blocks` >> simp[fmp_install_entry_roots_def, fn_insts_blocks_def] >>
  rpt strip_tac >> Cases_on `FLOOKUP roots h.bb_label` >>
  gvs[fn_insts_blocks_def, fmp_install_entry_roots_def, FILTER_APPEND] >>
  res_tac >> gvs[GSYM FILTER_APPEND, TAKE_DROP]
QED

Theorem fmp_lower_function_fresh_output_count:
  fmp_lower_function ctx s fn = SOME (fn',s') /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  ~MEM v s.irs_used_vars /\ v <> FST (fresh_ir_var s) ==>
  LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn')) <= 1
Proof
  strip_tac >>
  `EVERY (\i. ~MEM v i.inst_outputs) (fn_insts fn)` by
    (fs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM, fn_ir_vars_member,
        fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
  qpat_x_assum `fmp_lower_function _ _ _ = _` mp_tac >>
  simp[NoAsms, fmp_lower_function_def, fmp_lower_function_with_info_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >> imp_res_tac fmp_checked_seal_some >>
  gvs[fmp_seal_def, fn_insts_def, GSYM FILTER_EQ_NIL] >>
  rpt strip_tac >> res_tac >> gvs[] >>
  drule_all dretDesugarProofsTheory.fresh_var_extends_ok >>
  strip_tac >> drule_all fmp_make_root_layout_inst_ok >> strip_tac >>
  rename1 `fmp_lower_blocks infos ctx runner walk _ _ = SOME _` >>
  `ir_supply_inst_ok walk` by
    (Cases_on `fn_is_context_entry ctx fn /\ info.fi_needs_fmp` >>
     gvs[AllCaseEqs()] >> drule fmp_entry_roots_var_supply >> simp[]) >>
  fs[FILTER_EQ_NIL] >> drule_all fmp_blocks_fresh_output_count >> strip_tac >>
  qmatch_goalsub_abbrev_tac `fmp_install_entry_roots _ roots_map _` >>
  `!l:string i. FLOOKUP roots_map l = SOME i ==> ~MEM v i.inst_outputs` by
    (rpt strip_tac >> Cases_on `fn_is_context_entry ctx fn /\ info.fi_needs_fmp` >>
     gvs[Abbr `roots_map`, AllCaseEqs(), FLOOKUP_EMPTY] >> drule_all fmp_make_entry_roots_bound >>
     disch_then (qspec_then `0` strip_assume_tac) >> gvs[]) >>
  `EVERY (\i. ~MEM v i.inst_outputs) (OPTION_TO_LIST root ++ OPTION_TO_LIST retpc)` by
    (fs[EVERY_MEM, MEM_APPEND] >> metis_tac[fmp_layout_output_origin, fn_insts_def, MEM]) >>
  drule fmp_entry_roots_filter >> simp[] >>
  drule_all fmp_root_filter_count >> strip_tac >>
  Cases_on `~MEM v walk.irs_used_vars /\ MEM v s4.irs_used_vars` >> gvs[] >> decide_tac
QED

Triviality fmp_inst_outputs_once:
  fmp_lower_inst infos ctx runner s i = SOME (out,t) /\ MEM j out /\
  v <> runner /\ LENGTH (FILTER ($= v) i.inst_outputs) <= 1 ==>
  LENGTH (FILTER ($= v) j.inst_outputs) <= 1
Proof
  rpt strip_tac >> gvs[fmp_lower_inst_def, AllCaseEqs(), mk_inst_def] >>
  rw[FILTER_APPEND] >> gvs[]
QED

Theorem fmp_lower_function_outputs_once:
  fmp_lower_function ctx s fn = SOME (fn',s') /\ ssa_form fn /\
  MEM i (fn_insts fn') /\ v <> FST (fresh_ir_var s) ==>
  LENGTH (FILTER ($= v) i.inst_outputs) <= 1
Proof
  strip_tac >>
  `!j. MEM j (fn_insts fn) ==> LENGTH (FILTER ($= v) j.inst_outputs) <= 1` by
    (fs[ssa_form_def] >> rpt strip_tac >>
     `ALL_DISTINCT j.inst_outputs` by
       (irule all_distinct_flat_mem >> qexists `MAP (\i. i.inst_outputs) (fn_insts fn)` >>
        simp[MEM_MAP] >> metis_tac[]) >>
     Cases_on `MEM v j.inst_outputs`
     >- (fs[ALL_DISTINCT_FILTER] >> res_tac >> simp[]) >>
     `FILTER ($= v) j.inst_outputs = []` by fs[FILTER_EQ_NIL, EVERY_MEM] >> simp[]) >>
  qpat_x_assum `fmp_lower_function _ _ _ = _` mp_tac >>
  simp[NoAsms, fmp_lower_function_def, fmp_lower_function_with_info_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >> imp_res_tac fmp_checked_seal_some >>
  gvs[fmp_seal_def, fn_insts_def] >> rpt strip_tac >> res_tac >> gvs[] >>
  (drule fmp_entry_install_origin >> strip_tac
   >- (drule_all fmp_install_root_origin >> strip_tac
       >- (fs[fn_insts_blocks_MEM] >> drule_all fmp_lower_blocks_origin >> strip_tac
           >- (res_tac >> drule_all fmp_inst_outputs_once >> simp[]) >>
           gvs[mk_inst_def, SimpLHS]) >>
       drule fmp_layout_output_origin >> simp[] >> strip_tac >> fs[fn_insts_def] >> res_tac >> gvs[]) >>
   Cases_on `fn_is_context_entry ctx fn /\ info.fi_needs_fmp` >>
   gvs[AllCaseEqs(), FLOOKUP_EMPTY] >>
   drule_all fmp_make_entry_roots_bound >> disch_then (qspec_then `0` strip_assume_tac) >> gvs[])
QED

Triviality fmp_output_occurrences:
  !code. EVERY (\i. LENGTH (FILTER ($= v) i.inst_outputs) <= 1) code ==>
  LENGTH (FLAT (MAP (\i. MAP (K i) (FILTER ($= v) i.inst_outputs)) code)) =
  LENGTH (FILTER (\i. MEM v i.inst_outputs) code)
Proof
  Induct >> simp[] >> rpt strip_tac >>
  `FILTER ($= v) h.inst_outputs = [] <=> ~MEM v h.inst_outputs` by (simp[FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[]) >>
  Cases_on `FILTER ($= v) h.inst_outputs` >> gvs[] >> decide_tac
QED

Theorem o2_fmp_lowering_frame_pointer:
  fn_pass_step rp (CFP_Simple VP_FmpLowering) unit s fn out /\
  o1_fn_shape_at ShapeO2 unit.cu_context fn /\ ir_supply_inst_ok s /\
  pre_fmp_syntax_ok fn /\ ssa_form fn ==>
  ?runner. DISJOINT (COMPL {runner}) (icf_multi_defined_vars out.fpo_function) /\
    !i. MEM i (fn_insts out.fpo_function) /\ MEM (Var runner) i.inst_operands ==>
      (i.inst_opcode = BUMP /\ ?size. i.inst_operands = [Var runner;size] /\ size <> Var runner) \/
      (i.inst_opcode = INVOKE /\ ?front. i.inst_operands = front ++ [Var runner] /\ ~MEM (Var runner) front)
Proof
  strip_tac >> drule_then (assume_tac o cj 1) fmp_fn_pass_step_result >>
  `ir_supply_covers_fn s (strip_dalloca_restores fn)` by
    (irule fmp_strip_supply_covers >> irule ir_supply_covers_unit_member >>
     qexists `unit` >> fs[fn_pass_step_def] >> metis_tac[lookup_unique_function_member]) >>
  qabbrev_tac `f = strip_dalloca_restores fn` >>
  `ssa_form f /\ wf_function f /\ first_block_no_phi f` by
    (fs[o1_fn_shape_at_def, Abbr `f`, fmp_strip_wf_function, fmp_strip_first_block_no_phi] >>
     irule ssa_form_sublist >> qexists `fn` >> simp[strip_dalloca_restores_insts, FILTER_sublist]) >>
  `EVERY (\i. pre_fmp_opcode i.inst_opcode) (fn_insts f)` by
    (fs[Abbr `f`, pre_fmp_syntax_ok_def, strip_dalloca_restores_insts, EVERY_MEM, MEM_FILTER] >> metis_tac[]) >>
  qexists `FST (fresh_ir_var s)` >> conj_tac >| [ALL_TAC, metis_tac[fmp_lower_function_runner_use]] >>
  simp[DISJOINT_DEF, EXTENSION, icf_multi_defined_vars_def, PULL_EXISTS] >> rpt strip_tac >>
  Cases_on `x = FST (fresh_ir_var s)` >> gvs[arithmeticTheory.NOT_LESS] >>
  `EVERY (\i. LENGTH (FILTER ($= x) i.inst_outputs) <= 1) (fn_insts out.fpo_function)` by
    (simp[EVERY_MEM] >> metis_tac[fmp_lower_function_outputs_once]) >>
  drule fmp_output_occurrences >> fs[GSYM fn_var_defs_producers] >> strip_tac >>
  Cases_on `MEM x s.irs_used_vars` >| [ALL_TAC, metis_tac[fmp_lower_function_fresh_output_count]] >>
  `fn_is_context_entry (strip_ctx_dalloca_restores unit.cu_context) f ==> entry_fn_no_params f` by
    (fs[Abbr `f`, o1_fn_shape_at_def, fmpWfDefsTheory.fn_is_context_entry_def,
        fmpRestoreEraseEntryTheory.fmp_strip_context_entry, entry_fn_no_params_def, strip_dalloca_restores_insts, EVERY_MEM, MEM_FILTER] >> metis_tac[]) >>
  `EVERY (\i. ~fmp_opcode_publishes_fmp i.inst_opcode) (fn_insts f)` by
    fs[EVERY_MEM, pre_fmp_opcode_def, fmpAnalysisDefsTheory.fmp_opcode_publishes_fmp_def] >>
  drule_all fmp_lower_function_correspond >> strip_tac >> gvs[fn_insts_def] >>
  fs[ssa_form_def, fn_insts_def] >> imp_res_tac ssa_outputs_single_def >> metis_tac[arithmeticTheory.LE_TRANS]
QED

Theorem fmp_late_restores_image[local]:
  pre_fmp_syntax_ok fn /\
  fmp_lower_function_with_restores ctx s fn = SOME (fn',s') /\
  runner = FST (fresh_ir_var s) ==>
  fn'.fn_name = fn.fn_name /\
  !j. MEM j (fn_insts fn') ==>
    MEM j (fn_insts fn) \/
    (?i. MEM i (fn_insts fn) /\ i.inst_opcode = DALLOCA /\ ?size old.
       i.inst_operands = [size] /\ i.inst_outputs = [old] /\
       ((j.inst_opcode = BUMP /\ j.inst_outputs = [old;runner]) \/
        (j.inst_opcode = ADD /\ j.inst_operands = [size;Lit 31w]))) \/
    (j.inst_opcode = ASSIGN /\ j.inst_outputs = [runner]) \/
    MEM j.inst_opcode [INVOKE; NOT; AND; FMP_PARAM; RETPC_PARAM; INITIAL_FMP]
Proof
  strip_tac >> drule fmp_lower_function_with_restores_strip >> strip_tac >>
  drule fmp_lower_function_preserves_nonfmp_metadata >>
  simp[fn_identity_metadata_eq_def] >> strip_tac >> simp[] >>
  `!i. MEM i (fn_insts (strip_dalloca_restores fn)) ==> pre_fmp_opcode i.inst_opcode` by
    (gvs[strip_dalloca_restores_insts, MEM_FILTER, pre_fmp_syntax_ok_def, EVERY_MEM] >>
     metis_tac[]) >>
  qpat_x_assum `fmp_lower_function _ _ _ = _` mp_tac >>
  simp[fmp_lower_function_def, AllCaseEqs()] >> strip_tac >>
  rpt strip_tac >> drule_all fmp_late_function_image >>
  simp[strip_dalloca_restores_insts, MEM_FILTER] >> metis_tac[]
QED

Theorem fmp_lower_late_ptr_row_fn:
  affine_pointer_ops fn (ptr_roots P fn) /\
  non_mem_addr_ok fn (ptr_roots P fn) /\
  non_ptr_store_ok fn (ptr_roots P fn) /\
  (!inst v. MEM inst (fn_insts fn) /\ inst.inst_opcode = DALLOCA /\
            MEM (Var v) inst.inst_operands ==> v NOTIN fn_pv P fn) /\
  pre_fmp_syntax_ok fn /\ ir_supply_covers_fn s fn /\
  fmp_lower_function_with_restores ctx s fn = SOME (fn',s') ==>
  affine_pointer_ops fn' (o2_roots P fn') /\
  non_mem_addr_ok fn' (o2_roots P fn') /\
  non_ptr_store_ok fn' (o2_roots P fn')
Proof
  strip_tac >>
  Cases_on `fresh_ir_var s` >> rename1 `fresh_ir_var s = (runner,t)` >>
  `~MEM runner (fn_ir_vars fn)` by
    (drule fresh_ir_var_contract >> fs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM] >>
     metis_tac[]) >>
  `!i. MEM i (fn_insts fn) ==> ~MEM (Var runner) i.inst_operands` by
    metis_tac[fn_ir_vars_operand] >>
  `!i. MEM i (fn_insts fn) ==> i.inst_opcode <> BUMP` by
    (fs[pre_fmp_syntax_ok_def, EVERY_MEM, pre_fmp_opcode_def] >>
     rpt strip_tac >> qpat_x_assum `!inst. MEM inst _ ==> _ \/ _` (drule_then strip_assume_tac) >> gvs[]) >>
  `runner = FST (fresh_ir_var s)` by simp[] >>
  drule_all fmp_late_restores_image >> strip_tac >>
  `!i old. i.inst_outputs = [old] ==> inst_output i = SOME old` by
    simp[inst_output_def] >>
  `o2_roots P fn' SUBSET ptr_roots P fn` by
    (simp[o2_roots_def, ptr_roots_def, alloca_roots_def, bump_roots_def,
          SUBSET_DEF, PULL_EXISTS] >> rpt strip_tac >>
     qpat_x_assum `!j. MEM j (fn_insts fn') ==> _` (drule_then strip_assume_tac) >>
     gvs[] >> metis_tac[]) >>
  `pointer_derived_vars fn' (o2_roots P fn') SUBSET
     (fn_pv P fn UNION {runner})` by
    (irule ptr_derived_least >> reverse conj_tac
     >- (conj_tac >- irule FINITE_o2_roots >>
         irule SUBSET_TRANS >> qexists_tac `ptr_roots P fn` >>
         reverse conj_tac >- (PURE_REWRITE_TAC [fn_pv_def, SUBSET_DEF, IN_UNION, IN_SING] >>
           mp_tac (Q.INST [`roots` |-> `ptr_roots P fn`, `fn` |-> `fn`] pointer_derived_vars_roots) >>
           PURE_REWRITE_TAC [o1LowerDloadClosureTheory.FINITE_ptr_roots, SUBSET_DEF, TRUTH, AND_CLAUSES, IMP_CLAUSES] >>
           metis_tac[]) >> first_assum ACCEPT_TAC) >>
     rpt gen_tac >> strip_tac >>
     qpat_x_assum `!j. MEM j (fn_insts fn') ==> _` (drule_then strip_assume_tac) >>
     gvs[is_pointer_preserving_op_def] >>
     fs[fn_pv_def]
     >- (disj1_tac >> irule pointer_derived_vars_closed >>
         conj_tac >- irule o1LowerDloadClosureTheory.FINITE_ptr_roots >> qexistsl_tac [`inst`,`v`] >>
         simp[])
     >- (qpat_x_assum `!inst v. MEM inst _ /\ _ /\ _ ==> _` (qspecl_then [`i`,`v`] mp_tac) >> simp[]) >>
     qpat_x_assum `!i. MEM i (fn_insts fn) ==> ~MEM (Var _) _` (qspec_then `i` mp_tac) >> simp[]) >>
  `!v. v IN pointer_derived_vars fn' (o2_roots P fn') ==> v IN fn_pv P fn \/ v = runner` by
    fs[SUBSET_DEF] >>
  conj_tac
  >- (fs[affine_pointer_ops_def] >> rpt strip_tac >> gvs[] >>
      `MEM inst (fn_insts fn')` by
        (simp[fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
      qpat_x_assum `!j. MEM j (fn_insts fn') ==> _` (drule_then strip_assume_tac) >>
      gvs[fn_pv_def, fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[MEM]) >>
  fs[non_mem_addr_ok_def, non_ptr_store_ok_def, le_nonmemory_opcodes_def] >> rpt strip_tac >>
  qpat_x_assum `!j. MEM j (fn_insts fn') ==> _` (drule_then strip_assume_tac) >>
  gvs[fn_pv_def] >> metis_tac[MEM]
QED
