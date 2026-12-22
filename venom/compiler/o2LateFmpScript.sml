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
  !infos ctx fn plan restore_point base_var.
  analyze_fmp_reclaims infos ctx fn = SOME plan /\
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
     impl_tac
     >- (conj_tac
         >- (rpt strip_tac >>
             rename1 `MEM (restore_point,runner) (fmp_plan_to_alist fn plan)` >>
             mp_tac (Q.SPECL [`infos`,`ctx`,`fn`,`plan`,`restore_point`,`runner`]
               fmp_runner_restore_vars) >> simp[]) >>
         fs[EVERY_MEM]) >>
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
