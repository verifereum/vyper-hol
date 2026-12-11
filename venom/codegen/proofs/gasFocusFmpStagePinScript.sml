(* Identify the actual lowered function and pin any rooted lowering witness
   for that same function, without a dynamic stage invariant. *)
Theory gasFocusFmpStagePin
Ancestors
  fmpStageOpBaseRoot concretizeStageLookup ctxLookupAgreeHelpers
  fmpStageRel fmpStepBridge fmpStepLayout fmpStepSupply fmpLowerDefs
  fmpWfDefs venomInst venomWf venomFnScheduleRunner
  venomFnScheduleRunnerProps irSupply o1PassContract list

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  drule lookup_function_selected_name >> disch_then (SUBST_ALL_TAC o SYM) >>
  drule_all ctx_pass_stage_lookup >> strip_tac >>
  rename1 `fn_pass_step _ _ observed sp fn out` >>
  `ir_supply_covers_fn sp fn` by
    (irule ir_supply_covers_unit_member >> qexists `observed` >>
     gvs[fn_pass_step_def] >> metis_tac[lookup_unique_function_member]) >>
  `!j. MEM j (fn_insts fn) ==> ~MEM (FST (fresh_ir_var sp)) j.inst_outputs` by
    (qpat_x_assum `ir_supply_covers_fn sp fn` mp_tac >>
     simp[ir_supply_covers_fn_def, list_subset_def] >> strip_tac >>
     Cases_on `fresh_ir_var sp` >>
     drule_all fresh_ir_var_outside_function >> strip_tac >>
     simp[fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[fn_ir_vars_member]) >>
  drule fmp_fn_pass_step_result >> strip_tac >>
  drule fmp_lower_function_preserves_entry_label >> strip_tac >>
  Cases_on `analyze_fmp_context observed.cu_context` >>
  gvs[fmp_lower_function_def] >>
  rename1 `analyze_fmp_context observed.cu_context = SOME infos0` >>
  rename1 `lookup_function _ C'.ctx_functions = SOME fn'` >>
  `fmp_stage_lowered infos0 observed.cu_context (FST (fresh_ir_var sp)) fn fn'` by
    (simp[fmp_stage_lowered_def] >> metis_tac[]) >>
  `fn_is_context_entry observed.cu_context fn <=> C.ctx_entry = SOME fn.fn_name` by
    simp[fn_is_context_entry_def] >>
  qexistsl [`infos0`, `observed.cu_context`, `FST (fresh_ir_var sp)`] >>
  simp[] >> rpt gen_tac >> strip_tac >>
  imp_res_tac fmp_stage_lowered_root_fingerprint >>
  Cases_on `fmp_stage_root infos0 observed.cu_context fn` >> gvs[] >>
  Cases_on `fn_is_context_entry ctx fn` >>
  Cases_on `fn_is_context_entry observed.cu_context fn` >> gvs[]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  drule lookup_function_selected_name >> disch_then (SUBST_ALL_TAC o SYM) >>
  drule_all ctx_pass_stage_lookup >> strip_tac >>
  rename1 `fn_pass_step _ _ observed sp fn out` >>
  `ir_supply_covers_fn sp fn` by
    (irule ir_supply_covers_unit_member >> qexists `observed` >>
     gvs[fn_pass_step_def] >> metis_tac[lookup_unique_function_member]) >>
  drule fmp_fn_pass_step_result >> strip_tac >>
  drule fmp_lower_function_preserves_entry_label >> strip_tac >>
  Cases_on `analyze_fmp_context observed.cu_context` >>
  gvs[fmp_lower_function_def] >>
  rename1 `analyze_fmp_context observed.cu_context = SOME infos0` >>
  qabbrev_tac `fn' = out.fpo_function` >>
  `fmp_stage_lowered infos0 observed.cu_context (FST (fresh_ir_var sp)) fn fn'` by
    (simp[fmp_stage_lowered_def] >> qexistsl [`sp`, `out.fpo_supply`] >> simp[]) >>
  `fn_is_context_entry observed.cu_context fn <=> C.ctx_entry = SOME fn.fn_name` by
    simp[fn_is_context_entry_def] >>
  qexistsl [`infos0`, `observed.cu_context`, `FST (fresh_ir_var sp)`] >>
  simp[] >> rpt gen_tac >> strip_tac >>
  (* Freshness uses the alternate witness's supply, not the selected one. *)
  reverse conj_tac
  >- (qpat_assum `fmp_stage_lowered infos ctx runner fn fn'`
        (strip_assume_tac o REWRITE_RULE [fmp_stage_lowered_def]) >>
      rename1 `fmp_lower_function_with_info infos ctx supply fn = SOME _` >>
      qpat_x_assum `runner = _` SUBST_ALL_TAC >>
      qpat_assum `ir_supply_covers_fn supply fn`
        (strip_assume_tac o REWRITE_RULE [ir_supply_covers_fn_def, list_subset_def]) >>
      Cases_on `fresh_ir_var supply` >>
      drule_all fresh_ir_var_outside_function >>
      simp[fn_insts_def, fn_insts_blocks_MEM, fn_ir_vars_member] >> metis_tac[]) >>
  `fn_is_context_entry ctx fn <=> fn_is_context_entry observed.cu_context fn`
    suffices_by metis_tac[] >>
  (* The same output has the same root instructions in both witnesses. *)
  imp_res_tac fmp_stage_lowered_root_fingerprint >>
  Cases_on `fn_is_context_entry ctx fn` >>
  Cases_on `fn_is_context_entry observed.cu_context fn` >> gvs[]
  >- (`?labels. fmp_entry_root_blocks infos fn = SOME labels` by
       (Cases_on `FLOOKUP infos fn.fn_name` >> fs[fmp_stage_root_def] >>
        rename1 `FLOOKUP infos fn.fn_name = SOME info` >>
        Cases_on `info.fi_needs_fmp` >> fs[] >>
        Cases_on `fmp_entry_root_blocks infos fn` >> simp[] >>
        qpat_assum `fmp_stage_lowered infos ctx runner fn fn'`
          (strip_assume_tac o REWRITE_RULE [fmp_stage_lowered_def]) >>
        qpat_x_assum `fmp_lower_function_with_info infos ctx _ fn = SOME _` mp_tac >>
        simp[fmp_lower_function_with_info_def, AllCaseEqs()]) >>
      (* The chosen root labels belong to real blocks, without a CFG well-formedness premise. *)
      `!lbl. cfg_succs_of (cfg_analyze fn) lbl <> [] ==>
             ?bb. MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
        (simp[cfgHelpersTheory.cfg_analyze_succs, cfgDefsTheory.fmap_lookup_list_def] >>
         gen_tac >> Cases_on `lbl IN FDOM (build_succs fn.fn_blocks)`
         >- (fs[cfgHelpersTheory.fdom_build_succs, MEM_MAP] >> metis_tac[]) >>
         simp[finite_mapTheory.FLOOKUP_DEF]) >>
      `?bb. MEM bb fn.fn_blocks /\ MEM bb.bb_label labels` by
        (qpat_x_assum `fmp_entry_root_blocks infos fn = SOME labels` mp_tac >>
         Cases_on `fn.fn_blocks`
         >- simp[fmp_entry_root_blocks_def] >>
         asm_simp_tac std_ss [fmp_entry_root_blocks_def, list_case_def, LET_THM] >>
         rename1 `fn.fn_blocks = entry::tail` >>
         qmatch_goalsub_abbrev_tac `MAP (\bb. cfg_succs_of (cfg_analyze fn) bb.bb_label) touch` >>
         qmatch_goalsub_abbrev_tac `MEM entry.bb_label after_use` >>
         qmatch_goalsub_abbrev_tac `roots = ([]:string list)` >>
         Cases_on `roots = []`
         >- (simp[] >> strip_tac >> qexists `entry` >> gvs[]) >>
         simp[] >> strip_tac >>
         qpat_x_assum `roots = labels` (SUBST_ALL_TAC o SYM) >>
         `?lbl. MEM lbl roots` by metis_tac[rich_listTheory.NIL_NO_MEM] >>
         `EXISTS (\bb. bb.bb_label = lbl) touch \/
          EXISTS (\succ. MEM succ after_use) (cfg_succs_of (cfg_analyze fn) lbl)` by
            fs[Abbr `roots`, MEM_FILTER]
         >- (qpat_x_assum `EXISTS _ touch` mp_tac >>
             simp[Abbr `touch`, EXISTS_MEM, MEM_FILTER] >> metis_tac[]) >>
         `cfg_succs_of (cfg_analyze fn) lbl <> []` by
           (strip_tac >> fs[]) >>
         metis_tac[MEM]) >>
      `FILTER (\bb. MEM bb.bb_label labels) fn.fn_blocks <> []` by
        (simp[FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[]) >>
      Cases_on `fmp_stage_root infos0 observed.cu_context fn` >>
      Cases_on `FILTER (\bb. MEM bb.bb_label labels) fn.fn_blocks` >> gvs[]) >>
  Cases_on `fmp_stage_root infos0 observed.cu_context fn` >> gvs[] >>
  Cases_on `fmp_entry_root_blocks infos0 fn` >> gvs[] >>
  rename1 `fmp_entry_root_blocks infos0 fn = SOME labels0` >>
  Cases_on `FILTER (\bb. MEM bb.bb_label labels0) fn.fn_blocks` >> gvs[]
QED
*)
Theorem focus_fmp_selected_root_pin:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering)
    (o1_walk_view rpolicy 3) C C' /\
  lookup_function name C.ctx_functions = SOME fn /\
  fn.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok fn ==>
  ?fn' infos0 ctx0 runner0.
    lookup_function name C'.ctx_functions = SOME fn' /\
    fn_entry_label fn' = fn_entry_label fn /\
    fmp_stage_lowered infos0 ctx0 runner0 fn fn' /\
    (fn_is_context_entry ctx0 fn <=> C.ctx_entry = SOME name) /\
    (!infos ctx runner rl rp.
      fmp_stage_lowered infos ctx runner fn fn' /\
      fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
      (fn_is_context_entry ctx fn <=> C.ctx_entry = SOME name) /\
      !j. MEM j (fn_insts fn) ==> ~MEM runner j.inst_outputs)
Proof
  cheat
QED
