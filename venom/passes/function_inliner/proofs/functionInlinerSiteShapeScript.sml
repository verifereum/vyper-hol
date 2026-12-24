Theory functionInlinerSiteShape
Ancestors
  venomInstProofs
  o1ScheduleDecompHelpers contextActiveInstProps
  lowerDloadPtrRawReachable contextCodegenRel venomExecProofs fnBlockBodySteps
  contextRawReachable ctxLookupAgree ctxLookupAgreeHelpers allocaFrontierBound
  functionInlinerSiteInv functionInlinerSiteLayout functionInlinerOrigin
  functionInlinerContract o2FunctionInlinerContract o2PassContract
  o2UnitShapeDefs o2UnitShapeProps o2PtrRowBase
  fcgDefs fcgAnalysisProps fmpLowerProps fmpAnalysisProps
  relation
  functionInlinerWf functionInlinerDefs ptrDiscipline unitShapeDefs venomInst
  callLayoutDefs paramLayout pointerConfinedDefs pointerConfinedProps
  o1LowerDloadClosure o1PassContract venomWf
  list option rich_list arithmetic pred_set words functionInlinerPhiTransport functionInlinerNamespace string irSupply
  cfgNormSupplySim cfgTransformProps fmpStepStructural fnPlanLineageDemand makeSsaCurrentCfg
  o1FnScheduleDecompHelpers simplifyCfgDataflow simplifyCfgReferences

Theorem inline_one_site_fmp_metadata:
  inline_one_site caller callee site ist = SOME (out,ist') ==>
  out.fn_eom = caller.fn_eom /\
  out.fn_fmp_signature = caller.fn_fmp_signature
Proof
  strip_tac >> drule inline_one_site_cases >> strip_tac >> gvs[fix_inline_phis_def] >>
  Cases_on `oEL b caller.fn_blocks` >>
  fs[inline_call_site_def, pairTheory.UNCURRY] >> gvs[]
QED

Theorem inline_at_site_split:
  !fns reach callee site ist fns' ist'.
    inline_at_site reach callee site fns ist = (fns',ist') ==>
    (fns' = fns /\ ist' = ist) \/
    ?before caller caller' after.
      fns = before ++ caller::after /\
      fns' = before ++ caller'::after /\
      MEM caller.fn_name reach /\
      inline_one_site caller callee site ist = SOME (caller',ist')
Proof
  Induct >- simp[inline_at_site_def] >>
  rpt gen_tac >> simp[Once inline_at_site_def] >>
  Cases_on `if MEM h.fn_name reach then inline_one_site h callee site ist
            else NONE`
  >- (pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
      first_x_assum (drule_then strip_assume_tac) >> simp[] >>
      rename1 `inline_one_site caller callee site ist = SOME (caller',ist')` >>
      disj2_tac >> qexistsl_tac [`h::before`, `caller`, `caller'`, `after`] >>
      simp[]) >>
  PairCases_on `x` >> strip_tac >> gvs[AllCaseEqs()] >>
  disj2_tac >> qexistsl_tac [`[]`, `h`, `x0`, `fns`] >> simp[]
QED

Theorem splice_retains_unselected:
  oEL b caller.fn_blocks = SOME source /\ i < LENGTH source.bb_instructions /\
  MEM inst (fn_insts caller) /\ inst <> EL i source.bb_instructions ==>
  MEM inst (fn_insts (SND (inline_call_site p r n caller callee b i)))
Proof
  strip_tac >>
  `b < LENGTH caller.fn_blocks /\ EL b caller.fn_blocks = source` by
    fs[oEL_THM, AllCaseEqs()] >>
  drule inline_call_site_blocks >>
  disch_then (qspecl_then [`r`, `p`, `n`, `i`, `callee`] assume_tac) >>
  fs[fn_insts_def, MEM_fn_insts_blocks_iff] >>
  rename1 `MEM bb caller.fn_blocks` >>
  simp[MEM_APPEND] >>
  qmatch_goalsub_abbrev_tac `LUPDATE truncated b caller.fn_blocks` >>
  Cases_on `bb = source`
  >- (qpat_x_assum `bb = source` SUBST_ALL_TAC >>
      `MEM inst (TAKE i source.bb_instructions) \/
       MEM inst (DROP (SUC i) source.bb_instructions)` by
        (`MEM inst (TAKE i source.bb_instructions ++
                    [EL i source.bb_instructions] ++ DROP (SUC i) source.bb_instructions)` by
           asm_simp_tac bool_ss [TAKE_DROP_SUC] >>
         pop_assum mp_tac >>
         simp[MEM_APPEND] >> metis_tac[]) >>
      pop_assum strip_assume_tac
      >- (qexists_tac `truncated` >> simp[MEM_LUPDATE, Abbr `truncated`, oEL_THM]) >>
      qexists_tac `<|bb_label := r;
                     bb_instructions := DROP (SUC i) source.bb_instructions|>` >> simp[]) >>
  qexists_tac `bb` >> simp[] >> disj1_tac >> disj1_tac >>
  fs[MEM_EL, oEL_THM, MEM_LUPDATE] >> metis_tac[]
QED

Theorem inline_call_site_retains_noninvoke[local]:
  b < LENGTH caller.fn_blocks /\
  i < LENGTH (EL b caller.fn_blocks).bb_instructions /\
  (EL i (EL b caller.fn_blocks).bb_instructions).inst_opcode = INVOKE /\
  MEM inst (fn_insts caller) /\ inst.inst_opcode <> INVOKE ==>
  MEM inst (fn_insts (SND (inline_call_site p ret n caller callee b i)))
Proof
  strip_tac >> irule splice_retains_unselected >>
  simp[oEL_THM] >> metis_tac[]
QED

Theorem fix_inline_phis_retains_nonphi:
  MEM inst (fn_insts fn) /\ inst.inst_opcode <> PHI ==>
  MEM inst (fn_insts (fix_inline_phis old new ret fn))
Proof
  simp[fix_inline_phis_def, fn_insts_def, MEM_fn_insts_blocks_iff,
       MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
  rename1 `MEM bb fn.fn_blocks` >> qexists_tac `bb` >>
  Cases_on `MEM bb.bb_label (bb_succs ret)` >> gvs[MEM_MAP] >>
  qexists_tac `inst` >> simp[]
QED

Theorem rewrite_inline_insts_keeps_body:
  MEM inst insts /\ MEM inst.inst_opcode [DALLOCA;INVOKE] ==>
  MEM inst (FST (rewrite_inline_insts args outs ret insts k))
Proof
  rpt strip_tac >>
  qpat_x_assum `MEM inst insts` (strip_assume_tac o REWRITE_RULE [Once MEM_SPLIT]) >>
  pop_assum SUBST1_TAC >> pure_once_rewrite_tac[rewrite_inline_insts_focus] >>
  fs[MEM, MEM_APPEND, rewrite_inline_inst_def, is_param_opcode_def]
QED

Theorem inline_one_site_retains_spliced_nonphi:
  inline_one_site caller callee site ist = SOME (caller',ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  MEM inst (fn_insts (SND (inline_call_site (inline_prefix ist.is_inline_count)
    (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
    ist.is_next_inst_id caller callee b i))) /\
  inst.inst_opcode <> PHI ==>
  MEM inst (fn_insts caller')
Proof
  strip_tac >> drule inline_one_site_cases >> simp[] >> strip_tac >>
  gvs[] >> metis_tac[fix_inline_phis_retains_nonphi]
QED

Theorem inline_one_site_retains_dalloca:
  inline_one_site caller callee site ist = SOME (caller',ist') /\
  MEM inst (fn_insts caller) /\ inst.inst_opcode = DALLOCA ==>
  MEM inst (fn_insts caller')
Proof
  strip_tac >> drule inline_one_site_cases >>
  disch_then (REPEAT_TCL CHOOSE_THEN (assume_tac o CONJUNCT1)) >>
  drule find_invoke_site_indices >> simp[] >> strip_tac >>
  drule inline_one_site_retains_spliced_nonphi >> disch_then drule >>
  simp[inline_call_site_retains_noninvoke]
QED

Theorem inline_at_site_has_dalloca:
  inline_at_site reach callee site C.ctx_functions ist = (fns,ist') /\
  ctx_has_dalloca C ==>
  ctx_has_dalloca (C with ctx_functions := fns)
Proof
  strip_tac >> drule inline_at_site_split >> strip_tac >>
  gvs[ctx_has_dalloca_def, EXISTS_MEM, MEM_APPEND] >>
  metis_tac[inline_one_site_retains_dalloca]
QED

Theorem inline_call_site_entry_length[local]:
  b < LENGTH caller.fn_blocks /\
  i < LENGTH (EL b caller.fn_blocks).bb_instructions ==>
  LENGTH (fn_entry_insts (SND (inline_call_site p ret n caller callee b i))) <=
  LENGTH (fn_entry_insts caller)
Proof
  Cases_on `caller.fn_blocks` >> simp[] >>
  Cases_on `b` >>
  simp[inline_call_site_def, oEL_THM, LUPDATE_def, pairTheory.UNCURRY,
       fn_entry_insts_def, entry_block_def, LENGTH_TAKE_EQ]
QED

Theorem fix_inline_phis_entry_length[local]:
  LENGTH (fn_entry_insts (fix_inline_phis old new ret fn)) =
  LENGTH (fn_entry_insts fn)
Proof
  Cases_on `fn.fn_blocks` >>
  simp[fix_inline_phis_def, fn_entry_insts_def, entry_block_def] >>
  CASE_TAC >> simp[]
QED

Theorem inline_one_site_entry_length:
  inline_one_site caller callee site ist = SOME (caller',ist') ==>
  LENGTH (fn_entry_insts caller') <= LENGTH (fn_entry_insts caller)
Proof
  Cases_on `find_invoke_site callee.fn_name site caller.fn_blocks 0` >>
  simp[inline_one_site_def, pairTheory.UNCURRY] >> PairCases_on `x` >>
  drule find_invoke_site_indices >> simp[] >> strip_tac >>
  Cases_on `lookup_block
    (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
    (SND (inline_call_site (inline_prefix ist.is_inline_count)
      (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
      ist.is_next_inst_id caller callee x0 x1)).fn_blocks` >>
  simp[] >> strip_tac >> gvs[fix_inline_phis_entry_length] >>
  irule inline_call_site_entry_length >> simp[]
QED

Theorem copy_phi_var_not_pointer_from_defs[local]:
  !origin fn x.
    copy_phi_var origin fn x ==>
    (origin = GAS \/ origin = RETPC_PARAM) /\ ptr_defs_ok P fn /\ phi_ptr_ok P fn /\ x IN fn_obs fn ==>
    x NOTIN fn_pv P fn
Proof
  Induct_on `copy_phi_var` >> rw[] >>
  `!y. MEM (Var y) inst.inst_operands ==> y IN fn_obs fn` by
    (rpt strip_tac >> irule fn_obs_output_operand >> qexistsl_tac [`inst`, `x`] >> simp[]) >>
  CCONTR_TAC >> gvs[] >>
  qpat_x_assum `ptr_defs_ok _ _`
    (assume_tac o REWRITE_RULE [ptr_defs_ok_def]) >>
  qpat_x_assum `!inst v. MEM inst _ /\ MEM v inst.inst_outputs /\ _ ==> _`
    (drule_all_then strip_assume_tac) >>
  gvs[is_pointer_preserving_op_def] >>
  rename1 `MEM inst (fn_insts fn)` >>
  `?bb. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions` by
    (fs[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  qpat_x_assum `phi_ptr_ok P fn` (mp_tac o REWRITE_RULE [phi_ptr_ok_def]) >>
  disch_then (qspecl_then [`bb`, `inst`] mp_tac) >> simp[] >> metis_tac[]
QED

Theorem inline_dalloca_not_opaque_from_defs[local]:
  ptr_defs_ok P fn /\ phi_ptr_ok P fn /\ MEM inst (fn_insts fn) /\ inst_wf inst /\
  inst.inst_opcode = DALLOCA /\ MEM x inst.inst_outputs ==>
  ~gas_var fn x /\ ~retpc_var fn x
Proof
  strip_tac >>
  `inst_output inst = SOME x` by
    (fs[inst_wf_def] >> Cases_on `inst.inst_outputs` >>
     gvs[inst_output_def, LENGTH_EQ_NUM_compute]) >>
  `x IN ptr_roots P fn` by (simp[ptr_roots_def] >> metis_tac[]) >>
  `x IN fn_pv P fn` by metis_tac[ptr_roots_subset_fn_pv, SUBSET_DEF] >>
  `x IN fn_obs fn` by (simp[IN_DEF] >> metis_tac[fn_obs_rules]) >>
  simp[gas_var_def, retpc_var_def] >> metis_tac[copy_phi_var_not_pointer_from_defs]
QED

Theorem copy_phi_var_not_pointer[local]:
  !origin fn x.
    copy_phi_var origin fn x ==>
    (origin = GAS \/ origin = RETPC_PARAM) /\ fn_ptr_ok P fn /\ x IN fn_obs fn ==>
    x NOTIN fn_pv P fn
Proof
  metis_tac[copy_phi_var_not_pointer_from_defs, fn_ptr_ok_ptr_defs_ok, fn_ptr_ok_def]
QED

Theorem inline_dalloca_not_opaque:
  fn_ptr_ok P fn /\ MEM inst (fn_insts fn) /\ inst_wf inst /\
  inst.inst_opcode = DALLOCA /\ MEM x inst.inst_outputs ==>
  ~gas_var fn x /\ ~retpc_var fn x
Proof
  strip_tac >>
  `inst_output inst = SOME x` by
    (fs[inst_wf_def] >> Cases_on `inst.inst_outputs` >>
     gvs[inst_output_def, LENGTH_EQ_NUM_compute]) >>
  `x IN ptr_roots P fn` by (simp[ptr_roots_def] >> metis_tac[]) >>
  `x IN fn_pv P fn` by metis_tac[ptr_roots_subset_fn_pv, SUBSET_DEF] >>
  `x IN fn_obs fn` by (simp[IN_DEF] >> metis_tac[fn_obs_rules]) >>
  simp[gas_var_def, retpc_var_def] >> metis_tac[copy_phi_var_not_pointer]
QED

Theorem inline_at_site_fn_names:
  inline_at_site reach callee site fns ist = (fns',ist') ==>
  MAP (\fn. fn.fn_name) fns' = MAP (\fn. fn.fn_name) fns
Proof
  strip_tac >> drule inline_at_site_split >> strip_tac >>
  gvs[MAP_APPEND] >> metis_tac[inline_one_site_name]
QED

Theorem inline_at_site_function_origin:
  inline_at_site reach callee site fns ist = (fns',ist') /\
  MEM out fns' ==>
  ?src. MEM src fns /\ out.fn_name = src.fn_name /\
        (out = src \/ MEM src.fn_name reach /\
         inline_one_site src callee site ist = SOME (out,ist'))
Proof
  strip_tac >> drule inline_at_site_split >> strip_tac >>
  gvs[MEM_APPEND] >> metis_tac[inline_one_site_name]
QED

Theorem ctx_wf_lookup_function_self:
  ctx_wf C /\ MEM fn C.ctx_functions ==>
  lookup_function fn.fn_name C.ctx_functions = SOME fn
Proof
  strip_tac >> irule venomInstPropsTheory.lookup_function_self >>
  fs[ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def]
QED

Theorem inliner_shape_distinct_fn_names:
  inliner_shape_ok C ==> ALL_DISTINCT (MAP (\fn. fn.fn_name) C.ctx_functions)
Proof
  strip_tac >> drule inliner_shape_ctx_wf >>
  simp[ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def]
QED

Theorem inliner_shape_context_functions:
  inliner_shape_ok C ==>
  EVERY wf_function C.ctx_functions /\ ALL_DISTINCT (MAP (\fn. fn.fn_name) C.ctx_functions)
Proof
  strip_tac >> conj_tac
  >- fs[inliner_shape_ok_def] >>
  metis_tac[inliner_shape_distinct_fn_names]
QED

Theorem inliner_reachable_fn_lookup_self:
  inliner_shape_ok C /\ MEM fn (reachable_ctx C).ctx_functions ==>
  lookup_function fn.fn_name C.ctx_functions = SOME fn
Proof
  simp[reachable_ctx_def, MEM_FILTER] >>
  metis_tac[inliner_shape_ctx_wf, ctx_wf_lookup_function_self]
QED

Theorem inliner_reachable_ctx_edge[local]:
  inliner_shape_ok C /\ fn_directly_calls (reachable_ctx C) nm target ==>
  fn_directly_calls C nm target
Proof
  rw[fn_directly_calls_def] >>
  drule lookup_function_MEM >> drule fmpAnalysisPropsTheory.lookup_function_name >> strip_tac >>
  simp[reachable_ctx_def, MEM_FILTER] >> rpt strip_tac >>
  rename1 `MEM src C.ctx_functions` >>
  `lookup_function src.fn_name C.ctx_functions = SOME src` by
    metis_tac[ctx_wf_lookup_function_self, inliner_shape_ctx_wf] >>
  metis_tac[]
QED

Theorem inliner_reachable_fn_shape:
  inliner_shape_ok C /\ MEM fn (reachable_ctx C).ctx_functions ==>
  o1_fn_shape (reachable_ctx C) fn
Proof
  simp[inliner_shape_ok_def, o1_ctx_shape_def, EVERY_MEM] >> metis_tac[]
QED

Theorem inliner_reachable_inst_labels:
  inliner_shape_ok C /\ MEM fn (reachable_ctx C).ctx_functions /\
  MEM i (fn_insts fn) ==>
  label_positions_ok i /\ opaque_use_ok fn
Proof
  simp[inliner_shape_ok_def, EVERY_MEM] >> metis_tac[]
QED

Theorem inliner_reachable_call_target_external:
  inliner_shape_ok ctx /\ MEM fn (reachable_ctx ctx).ctx_functions /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE /\
  inst.inst_operands = Label target::args ==>
  ~MEM target (fn_labels fn)
Proof
  rpt strip_tac >>
  drule_all inliner_root_invoke >> strip_tac >>
  `ctx_wf (reachable_ctx ctx)` by
    fs[inliner_shape_ok_def, o1_ctx_shape_def] >>
  drule_all fcgAnalysisPropsTheory.invoke_direct_call >> strip_tac >>
  `target <> fn.fn_name` by
    (strip_tac >> fs[inliner_shape_ok_def] >> metis_tac[prim_recTheory.LESS_REFL]) >>
  gvs[inliner_shape_ok_def] >> metis_tac[]
QED

Theorem inliner_reachable_call_target_not_self:
  inliner_shape_ok C /\ MEM fn (reachable_ctx C).ctx_functions /\
  MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE /\
  i.inst_operands = Label k::args ==>
  fn.fn_name <> k
Proof
  strip_tac >>
  drule_all inliner_reachable_fn_shape >>
  strip_tac >> drule o1_fn_shape_name_label >> strip_tac >>
  drule_all inliner_reachable_call_target_external >> metis_tac[]
QED

Theorem inliner_reachable_clone_call_signature:
  !ctx fn inst target args p.
    inliner_shape_ok ctx /\ MEM fn (reachable_ctx ctx).ctx_functions /\
    MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE /\
    inst.inst_operands = Label target::args ==>
    (clone_instruction p (fn_labels fn) inst).inst_operands =
      Label target::MAP (clone_operand p (fn_labels fn)) args /\
    LENGTH (clone_instruction p (fn_labels fn) inst).inst_outputs =
      LENGTH inst.inst_outputs /\
    (clone_instruction p (fn_labels fn) inst).inst_opcode = INVOKE
Proof
  rpt strip_tac >>
  `~MEM target (fn_labels fn)` by
    (irule inliner_reachable_call_target_external >> metis_tac[]) >>
  metis_tac[clone_instruction_call_signature]
QED

Theorem inline_one_site_call_path:
  inliner_shape_ok C /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (caller',ist') /\
  MEM inst (fn_insts caller') /\ inst.inst_opcode = INVOKE ==>
  ?target args.
    inst.inst_operands = Label target::args /\
    inliner_call_path C caller.fn_name target
Proof
  strip_tac >>
  drule_all inline_one_site_invoke_origin >> strip_tac
  >- metis_tac[inliner_root_invoke, inliner_reachable_call_path] >>
  drule clone_function_inst_origin >> strip_tac >>
  rename1 `MEM original (fn_insts callee)` >>
  `original.inst_opcode = INVOKE` by gvs[clone_instruction_def] >>
  `?fn args. MEM fn (reachable_ctx C).ctx_functions /\
     original.inst_operands = Label fn.fn_name::args` by
    metis_tac[inliner_root_invoke] >>
  drule_all inliner_reachable_clone_call_signature >> strip_tac >>
  `inliner_call_path C caller.fn_name callee.fn_name` by
    metis_tac[inline_one_site_selected_call, inliner_reachable_call_path] >>
  `inliner_call_path C callee.fn_name fn.fn_name` by
    metis_tac[inliner_reachable_call_path] >>
  gvs[inliner_call_path_def] >> metis_tac[TC_TRANSITIVE, transitive_def]
QED

Theorem inline_at_site_edge_path[local]:
  inline_at_site reach callee site C.ctx_functions ist = (fns,ist') /\
  inliner_shape_ok C /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  fn_directly_calls (C with ctx_functions := fns) nm target ==>
  TC (fn_directly_calls C) nm target
Proof
  strip_tac >>
  qpat_x_assum `fn_directly_calls _ _ _`
    (strip_assume_tac o REWRITE_RULE [fn_directly_calls_def]) >>
  rename1 `lookup_function nm _ = SOME out` >>
  `MEM out fns /\ out.fn_name = nm` by
    (fs[] >> metis_tac[lookup_function_MEM, fmpAnalysisPropsTheory.lookup_function_name]) >>
  drule_all inline_at_site_function_origin >> strip_tac
  >- (irule TC_SUBSET >> rw[fn_directly_calls_def] >>
      `lookup_function out.fn_name C.ctx_functions = SOME out` by
        metis_tac[ctx_wf_lookup_function_self, inliner_shape_ctx_wf] >>
      metis_tac[]) >>
  `MEM src (reachable_ctx C).ctx_functions` by
    (fs[reachable_ctx_def, MEM_FILTER, EVERY_MEM] >> res_tac) >>
  drule_all inline_one_site_call_path >> strip_tac >>
  gvs[inliner_call_path_def] >>
  irule TC_MONOTONE >> qexists_tac `fn_directly_calls (reachable_ctx C)` >>
  simp[] >> metis_tac[inliner_reachable_ctx_edge]
QED

Theorem inline_at_site_context_shape:
  ctx_wf C /\ inline_at_site reach callee id C.ctx_functions ist = (fns,ist') ==>
  ctx_fn_names (C with ctx_functions := fns) = ctx_fn_names C /\
  (C with ctx_functions := fns).ctx_entry = C.ctx_entry /\
  ctx_wf (C with ctx_functions := fns)
Proof
  strip_tac >> drule inline_at_site_fn_names >> strip_tac >>
  `ctx_fn_names (C with ctx_functions := fns) = ctx_fn_names C` by
    simp[ctx_fn_names_def] >>
  drule ctx_wf_names_entry >> simp[]
QED

Theorem inline_at_site_reachable_name:
  inline_at_site reach callee site C.ctx_functions ist = (fns,ist') /\
  inliner_shape_ok C /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  fcg_is_reachable (fcg_analyze (C with ctx_functions := fns)) nm ==>
  fcg_is_reachable (fcg_analyze C) nm
Proof
  strip_tac >>
  qabbrev_tac `C' = C with ctx_functions := fns` >>
  `ctx_wf C` by metis_tac[inliner_shape_ctx_wf] >>
  `ctx_fn_names C' = ctx_fn_names C /\ C'.ctx_entry = C.ctx_entry /\ ctx_wf C'` by
    (simp[Abbr `C'`] >> metis_tac[inline_at_site_context_shape]) >>
  drule_all fcg_analyze_reachable_sound >> strip_tac >>
  `C.ctx_entry = SOME entry_name` by metis_tac[] >>
  `MEM nm (ctx_fn_names C)` by metis_tac[fcg_analyze_reachable_in_context] >>
  irule fcg_analyze_reachable_complete >> simp[fcg_path_def] >>
  `RTC (RTC (fn_directly_calls C)) entry_name nm` suffices_by simp[] >>
  irule RTC_MONOTONE >> qexists_tac `fn_directly_calls C'` >>
  fs[fcg_path_def] >> metis_tac[inline_at_site_edge_path, TC_RTC]
QED

Theorem inline_at_site_entry_length:
  inline_at_site reach callee site C.ctx_functions ist = (fns,ist') /\
  inliner_shape_ok C /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (reachable_ctx C).ctx_functions ==>
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (reachable_ctx (C with ctx_functions := fns)).ctx_functions
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  `MEM fn fns /\
   fcg_is_reachable (fcg_analyze (C with ctx_functions := fns)) fn.fn_name` by
    fs[reachable_ctx_def, MEM_FILTER] >>
  drule_all inline_at_site_function_origin >> strip_tac >>
  `MEM src (reachable_ctx C).ctx_functions` by
    (simp[reachable_ctx_def, MEM_FILTER] >>
     metis_tac[inline_at_site_reachable_name, EVERY_MEM]) >>
  `LENGTH (fn_entry_insts src) < dimword (:256)` by res_tac >>
  metis_tac[inline_one_site_entry_length, LESS_EQ_LESS_TRANS]
QED

Theorem inliner_reachable_name_prefix_fresh:
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM fn (reachable_ctx C).ctx_functions ==>
  ~isPREFIX (inline_prefix ist.is_inline_count) fn.fn_name
Proof
  strip_tac >>
  `fn_entry_label fn = SOME fn.fn_name` by
    (fs[inliner_shape_ok_def, o1_ctx_shape_def, o1_fn_shape_def,
        fn_shape_ok_def, EVERY_MEM] >> metis_tac[]) >>
  `MEM fn.fn_name (fn_labels fn)` by
    (Cases_on `fn.fn_blocks` >> gvs[fn_entry_label_def, entry_block_def, fn_labels_def]) >>
  irule inline_label_bound_fresh >>
  fs[inliner_site_fresh_def, EVERY_APPEND, EVERY_MEM,
     Excl "isPREFIX", Excl "isPREFIX_def"] >> metis_tac[]
QED

Theorem inline_one_site_label_origin:
  inline_one_site caller callee site_id ist = SOME (out,ist') /\
  MEM lbl (fn_labels out) ==>
  MEM lbl (fn_labels caller) \/ isPREFIX (inline_prefix ist.is_inline_count) lbl
Proof
  Cases_on `find_invoke_site callee.fn_name site_id caller.fn_blocks 0` >>
  simp[inline_one_site_def, pairTheory.UNCURRY, Excl "isPREFIX", Excl "isPREFIX_def"] >>
  PairCases_on `x` >> drule find_invoke_site_indices >>
  simp[Excl "isPREFIX", Excl "isPREFIX_def"] >> CASE_TAC >>
  rpt strip_tac >>
  gvs[inline_call_site_labels, fix_inline_phis_structure, MEM_MAP,
      return_block_label_def, Excl "isPREFIX", Excl "isPREFIX_def"] >>
  metis_tac[stringTheory.isPREFIX_STRCAT, stringTheory.STRCAT_ASSOC]
QED

Theorem inline_at_site_reachable_origin:
  inline_at_site reach callee site C.ctx_functions ist = (fns,ist') /\
  inliner_shape_ok C /\ MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  MEM out (reachable_ctx (C with ctx_functions := fns)).ctx_functions ==>
  ?src. MEM src (reachable_ctx C).ctx_functions /\ out.fn_name = src.fn_name /\
        (out = src \/ MEM src.fn_name reach /\
         inline_one_site src callee site ist = SOME (out,ist'))
Proof
  strip_tac >>
  `MEM out fns /\
   fcg_is_reachable (fcg_analyze (C with ctx_functions := fns)) out.fn_name` by
     fs[reachable_ctx_def, MEM_FILTER] >>
  drule_all inline_at_site_reachable_name >> strip_tac >>
  drule_all inline_at_site_function_origin >> strip_tac >>
  simp[reachable_ctx_def, MEM_FILTER] >> metis_tac[]
QED

Theorem inline_at_site_context_labels[local]:
  inline_at_site reach callee site C.ctx_functions ist = (fns,ist') /\
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  MEM fn (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
  MEM other (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
  fn.fn_name <> other.fn_name ==>
  ~MEM other.fn_name (fn_labels fn)
Proof
  strip_tac >>
  `?src. MEM src (reachable_ctx C).ctx_functions /\ fn.fn_name = src.fn_name /\
    (fn = src \/ inline_one_site src callee site ist = SOME (fn,ist'))` by
    metis_tac[inline_at_site_reachable_origin] >>
  `?peer. MEM peer (reachable_ctx C).ctx_functions /\ other.fn_name = peer.fn_name` by
    metis_tac[inline_at_site_reachable_origin] >>
  `~MEM peer.fn_name (fn_labels src)` by
    (fs[inliner_shape_ok_def] >> metis_tac[]) >>
  `~isPREFIX (inline_prefix ist.is_inline_count) peer.fn_name` by
    metis_tac[inliner_reachable_name_prefix_fresh] >>
  metis_tac[inline_one_site_label_origin]
QED

Theorem inliner_reachable_invoke_layout[local]:
  inliner_shape_ok C /\ MEM src (reachable_ctx C).ctx_functions /\
  MEM inst (fn_insts src) /\ inst.inst_opcode = INVOKE ==>
  ?target args. MEM target (reachable_ctx C).ctx_functions /\
    inst.inst_operands = Label target.fn_name :: args /\
    IS_SOME (fn_retpc_param target) /\
    LENGTH args + 1 = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts target)) /\
    EVERY (\r. raw_return_user_arity r = SOME (LENGTH inst.inst_outputs))
      (fn_return_insts target)
Proof
  strip_tac >> drule_all inliner_root_invoke >> strip_tac >>
  rename1 `MEM target (reachable_ctx C).ctx_functions` >>
  qexistsl_tac [`target`, `args`] >>
  fs[inliner_shape_ok_def, rotate_invoke_ops_def] >> metis_tac[]
QED

(* A remaining call has an old target and an old nonempty path to it.
   Cloning can rename arguments and outputs, but not their counts. *)
Theorem inline_at_site_call_origin:
  inline_at_site reach callee site C.ctx_functions ist = (fns,ist') /\
  inliner_shape_ok C /\ MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  MEM fn (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE ==>
  ?target args. MEM target (reachable_ctx C).ctx_functions /\
    inst.inst_operands = Label target.fn_name :: args /\
    inliner_call_path C fn.fn_name target.fn_name /\
    IS_SOME (fn_retpc_param target) /\
    LENGTH args + 1 = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts target)) /\
    EVERY (\r. raw_return_user_arity r = SOME (LENGTH inst.inst_outputs))
      (fn_return_insts target)
Proof
  strip_tac >> drule_all inline_at_site_reachable_origin >> strip_tac
  >- (gvs[] >>
      drule_all inliner_reachable_invoke_layout >> strip_tac >>
      metis_tac[inliner_reachable_call_path]) >>
  drule_all inline_one_site_call_path >> strip_tac >>
  drule_all inline_one_site_invoke_origin >> strip_tac
  >- (drule_all inliner_reachable_invoke_layout >> strip_tac >> gvs[] >> metis_tac[]) >>
  drule clone_function_inst_origin >> strip_tac >>
  rename1 `MEM original (fn_insts callee)` >>
  `original.inst_opcode = INVOKE` by gvs[clone_instruction_def] >>
  `?target args. MEM target (reachable_ctx C).ctx_functions /\
    original.inst_operands = Label target.fn_name :: args /\
    IS_SOME (fn_retpc_param target) /\
    LENGTH args + 1 = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts target)) /\
    EVERY (\r. raw_return_user_arity r = SOME (LENGTH original.inst_outputs))
      (fn_return_insts target)` by metis_tac[inliner_reachable_invoke_layout] >>
  drule_all inliner_reachable_clone_call_signature >> strip_tac >>
  gvs[] >> metis_tac[]
QED

Theorem reachable_ctx_call_target:
  ctx_wf C /\ MEM fn (reachable_ctx C).ctx_functions /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE /\
  inst.inst_operands = Label target :: args /\ MEM target (ctx_fn_names C) ==>
  fcg_is_reachable (fcg_analyze C) target
Proof
  strip_tac >>
  `MEM fn C.ctx_functions /\ fcg_is_reachable (fcg_analyze C) fn.fn_name` by
    fs[reachable_ctx_def, MEM_FILTER] >>
  drule_all fcg_analyze_reachable_sound >> strip_tac >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    metis_tac[ctx_wf_lookup_function_self] >>
  `fn_directly_calls C fn.fn_name target` by
    (simp[fn_directly_calls_def] >> metis_tac[]) >>
  irule fcg_analyze_reachable_complete >>
  simp[fcg_path_def] >> metis_tac[fcg_path_def, RTC_CASES2]
QED

Theorem raw_prefix_in_reachable_ctx:
  !vs C fn inst s. raw_reachable vs C fn inst s ==>
    ctx_wf C ==> MEM fn (reachable_ctx C).ctx_functions
Proof
  ho_match_mp_tac raw_reachable_ind >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> strip_tac >> fs[]
  >- (drule_then assume_tac lookup_function_selected_name >>
      drule_then assume_tac lookup_function_MEM >>
      simp[reachable_ctx_def, MEM_FILTER] >>
      irule fcg_analyze_reachable_complete >>
      simp[fcg_path_def, ctx_fn_names_def, MEM_MAP] >> metis_tac[]) >>
  rename1 `decode_invoke inst = SOME (nm,ops)` >>
  rename1 `lookup_function nm C.ctx_functions = SOME callee` >>
  rename1 `active_inst caller inst s` >>
  `inst.inst_operands = Label nm :: ops` by fs[venomExecSemanticsTheory.decode_invoke_def, AllCaseEqs()] >>
  `MEM inst (fn_insts caller)` by metis_tac[active_inst_mem_fn_insts] >>
  `callee.fn_name = nm /\ MEM callee C.ctx_functions` by
    metis_tac[lookup_function_selected_name, lookup_function_MEM] >>
  simp[reachable_ctx_def, MEM_FILTER] >>
  irule reachable_ctx_call_target >> simp[ctx_fn_names_def, MEM_MAP] >>
  metis_tac[]
QED

Theorem inliner_no_path_to_entry[local]:
  inliner_shape_ok C /\ C.ctx_entry = SOME entry ==>
  ~inliner_call_path C nm entry
Proof
  strip_tac >>
  `!caller. ~fn_directly_calls (reachable_ctx C) caller entry` by
    (rpt strip_tac >> fs[fn_directly_calls_def] >>
     `(reachable_ctx C).ctx_entry = SOME entry` by simp[reachable_ctx_def] >>
     fs[inliner_shape_ok_def] >> metis_tac[lookup_function_MEM]) >>
  simp[inliner_call_path_def] >> metis_tac[TC_CASES2_E]
QED

Theorem raw_prefix_no_setfmp:
  raw_reachable vs C fn i s /\ ctx_wf C /\
  EVERY (\fn. EVERY (\inst. inst.inst_opcode <> SETFMP) (fn_insts fn))
    (reachable_ctx C).ctx_functions ==> i.inst_opcode <> SETFMP
Proof
  strip_tac >> `MEM fn (reachable_ctx C).ctx_functions` by
    metis_tac[raw_prefix_in_reachable_ctx] >>
  drule raw_reachable_members >> fs[EVERY_MEM] >> metis_tac[]
QED

Theorem reachable_ctx_wf_of_ctx_wf:
  ctx_wf C ==> ctx_wf (reachable_ctx C)
Proof
  strip_tac >>
  `?entry. C.ctx_entry = SOME entry /\ MEM entry (ctx_fn_names C)` by
    fs[ctx_wf_def, ctx_has_entry_def] >>
  `fcg_is_reachable (fcg_analyze C) entry` by
    metis_tac[fcg_analyze_entry_reachable] >>
  `!xs. ALL_DISTINCT (MAP (\fn. fn.fn_name) xs) ==>
    ALL_DISTINCT (MAP (\fn. fn.fn_name)
      (FILTER (\fn. fcg_is_reachable (fcg_analyze C) fn.fn_name) xs))` by
    (Induct >> simp[] >> rw[MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
  fs[ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def, MEM_MAP] >>
  simp[ctx_wf_def, ctx_has_entry_def, ctx_distinct_fn_names_def,
       reachable_ctx_def, ctx_fn_names_def, MEM_MAP, MEM_FILTER] >> metis_tac[]
QED

(* List membership of a name is preserved, but reachable membership also
   needs a path from the entry in the new context. *)
Theorem inline_at_site_invoke_target:
  inline_at_site reach callee site C.ctx_functions ist = (fns,ist') /\
  ctx_wf (C with ctx_functions := fns) /\
  MEM fn (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE /\
  MEM target (reachable_ctx C).ctx_functions /\
  inst.inst_operands = Label target.fn_name :: args ==>
  ?target'. MEM target' (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
    target'.fn_name = target.fn_name /\
    (target' = target \/
     inline_one_site target callee site ist = SOME (target',ist'))
Proof
  strip_tac >>
  `MEM target.fn_name (MAP (\fn. fn.fn_name) fns)` by
    (drule inline_at_site_fn_names >> disch_then SUBST1_TAC >>
     fs[reachable_ctx_def, MEM_FILTER, MEM_MAP] >> metis_tac[]) >>
  `fcg_is_reachable (fcg_analyze (C with ctx_functions := fns)) target.fn_name` by
    (irule reachable_ctx_call_target >>
     simp[ctx_fn_names_def] >> metis_tac[]) >>
  fs[MEM_MAP] >> rename1 `MEM target' fns` >> qexists_tac `target'` >>
  `MEM target' (reachable_ctx (C with ctx_functions := fns)).ctx_functions` by
    (simp[reachable_ctx_def, MEM_FILTER] >> metis_tac[]) >>
  drule_all inline_at_site_function_origin >> strip_tac >>
  `src = target` by
    (`ALL_DISTINCT (MAP (\fn. fn.fn_name) C.ctx_functions)` by
       (drule inline_at_site_fn_names >> disch_then (SUBST1_TAC o SYM) >>
        fs[ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def]) >>
     `MEM target C.ctx_functions` by fs[reachable_ctx_def, MEM_FILTER] >>
     metis_tac[venomInstPropsTheory.lookup_function_self, optionTheory.SOME_11]) >>
  metis_tac[]
QED

Theorem inline_at_site_reachable_rank[local]:
  inline_at_site reach callee site C.ctx_functions ist = (fns,ist') /\
  inliner_shape_ok C /\ MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach ==>
  ?rank : string -> num.
    !caller target.
      fn_directly_calls (reachable_ctx (C with ctx_functions := fns)) caller target ==>
      rank target < rank caller
Proof
  strip_tac >>
  `?rank : string -> num. !caller target.
     fn_directly_calls (reachable_ctx C) caller target ==> rank target < rank caller` by
    (fs[inliner_shape_ok_def] >> metis_tac[]) >>
  drule inliner_call_path_rank >> strip_tac >>
  qexists_tac `rank` >> rpt strip_tac >>
  fs[fn_directly_calls_def] >>
  rename1 `lookup_function caller _ = SOME fn` >>
  `MEM fn (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
   fn.fn_name = caller` by metis_tac[lookup_function_MEM, fmpAnalysisPropsTheory.lookup_function_name] >>
  drule_all inline_at_site_call_origin >> strip_tac >> gvs[]
QED

Theorem inline_at_site_invoke_layout:
  inline_at_site reach callee site C.ctx_functions ist = (fns,ist') /\
  inliner_shape_ok C /\ MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  ctx_wf (C with ctx_functions := fns) /\
  (!src out. MEM src (reachable_ctx C).ctx_functions /\
    inline_one_site src callee site ist = SOME (out,ist') ==>
    (IS_SOME (fn_retpc_param src) ==> IS_SOME (fn_retpc_param out)) /\
    LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts out)) = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts src)) /\
    (!r. MEM r (fn_return_insts out) ==> MEM r (fn_return_insts src))) /\
  MEM fn (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE ==>
  ?target args. MEM target (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
    inst.inst_operands = Label target.fn_name :: args /\
    IS_SOME (fn_retpc_param target) /\
    LENGTH (rotate_invoke_ops inst.inst_operands) = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts target)) /\
    EVERY (\r. raw_return_user_arity r = SOME (LENGTH inst.inst_outputs))
      (fn_return_insts target)
Proof
  strip_tac >> drule_all inline_at_site_call_origin >> strip_tac >>
  drule_all inline_at_site_invoke_target >> strip_tac >>
  qexistsl_tac [`target'`, `args`] >> gvs[rotate_invoke_ops_def] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  gvs[EVERY_MEM] >> metis_tac[]
QED

Theorem inline_at_site_context_clauses:
  inline_at_site reach callee site C.ctx_functions ist = (fns,ist') /\
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  (!src out. MEM src (reachable_ctx C).ctx_functions /\
    inline_one_site src callee site ist = SOME (out,ist') ==>
    (IS_SOME (fn_retpc_param src) ==> IS_SOME (fn_retpc_param out)) /\
    LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts out)) = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts src)) /\
    (!r. MEM r (fn_return_insts out) ==> MEM r (fn_return_insts src))) ==>
  ctx_wf (reachable_ctx (C with ctx_functions := fns)) /\
  EVERY (fn_invoke_ok (ctx_fn_names (reachable_ctx (C with ctx_functions := fns)))) (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
  (!caller inst target args.
     MEM caller (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
     MEM inst (fn_insts caller) /\
     MEM target (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
     inst.inst_opcode = INVOKE /\
     inst.inst_operands = Label target.fn_name :: args ==>
     IS_SOME (fn_retpc_param target) /\
     LENGTH (rotate_invoke_ops inst.inst_operands) = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts target)) /\
     EVERY (\r. raw_return_user_arity r = SOME (LENGTH inst.inst_outputs))
       (fn_return_insts target)) /\
  (!fn other. MEM fn (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
     MEM other (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
     fn.fn_name <> other.fn_name ==> ~MEM other.fn_name (fn_labels fn)) /\
  (!entry fn inst args.
     (reachable_ctx (C with ctx_functions := fns)).ctx_entry = SOME entry /\
     MEM fn (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
     MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE ==>
     inst.inst_operands <> Label entry :: args) /\
  (?rank : string -> num.
     !caller target. fn_directly_calls (reachable_ctx (C with ctx_functions := fns)) caller target ==>
     rank target < rank caller)
Proof
  strip_tac >>
  `ctx_wf (C with ctx_functions := fns)` by
    metis_tac[inliner_shape_ctx_wf, inline_at_site_context_shape] >>
  conj_asm1_tac >- metis_tac[reachable_ctx_wf_of_ctx_wf] >>
  conj_tac
  >- (simp[EVERY_MEM, fn_invoke_ok_def, ctx_fn_names_def, MEM_MAP] >>
      rpt strip_tac >> drule_all inline_at_site_invoke_layout >> metis_tac[]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> drule_all inline_at_site_invoke_layout >> strip_tac >>
      `ALL_DISTINCT (MAP (\fn. fn.fn_name)
         (reachable_ctx (C with ctx_functions := fns)).ctx_functions)` by
        fs[ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def] >>
      gvs[] >> metis_tac[venomInstPropsTheory.lookup_function_self, optionTheory.SOME_11]) >>
  conj_tac >- metis_tac[inline_at_site_context_labels] >>
  conj_tac
  >- (rpt strip_tac >> drule_all inline_at_site_call_origin >> strip_tac >> gvs[] >>
      fs[reachable_ctx_def] >> metis_tac[inliner_no_path_to_entry]) >>
  metis_tac[inline_at_site_reachable_rank]
QED

Theorem inline_no_params_take_drop[local]:
  no_param_insts xs ==>
    no_param_insts (TAKE k xs) /\ no_param_insts (DROP k xs)
Proof
  rw[no_param_insts_def, EVERY_MEM] >> metis_tac[MEM_TAKE, MEM_DROP_IMP]
QED

Theorem inline_entry_split_at_invoke[local]:
  canonical_entry_params_from 0 (FILTER (\x. is_param_opcode x.inst_opcode) xs) /\
  no_param_insts
    (dropWhile (\x. x.inst_opcode <> INVOKE /\ x.inst_opcode <> DALLOCA) xs) /\
  i < LENGTH xs /\ (EL i xs).inst_opcode = INVOKE /\ ~is_param_opcode j.inst_opcode ==>
    canonical_entry_params_from 0
      (FILTER (\x. is_param_opcode x.inst_opcode) (TAKE i xs ++ [j])) /\
    no_param_insts
      (dropWhile (\x. x.inst_opcode <> INVOKE /\ x.inst_opcode <> DALLOCA)
         (TAKE i xs ++ [j])) /\
    FILTER (\x. is_param_opcode x.inst_opcode) (TAKE i xs ++ [j]) =
    FILTER (\x. is_param_opcode x.inst_opcode) xs /\
    no_param_insts (DROP (SUC i) xs)
Proof
  strip_tac >>
  qabbrev_tac `P = \x. x.inst_opcode <> INVOKE /\ x.inst_opcode <> DALLOCA` >>
  qabbrev_tac `pre = TAKE i xs` >>
  qabbrev_tac `post = DROP i xs` >>
  `post = EL i xs :: DROP (SUC i) xs` by simp[Abbr`post`, DROP_CONS_EL] >>
  `dropWhile P post = post` by
    (qpat_assum `post = _::_` (fn th => pure_once_rewrite_tac[th]) >>
     simp[Abbr`P`]) >>
  `xs = pre ++ post` by simp[Abbr`pre`, Abbr`post`] >>
  `no_param_insts (dropWhile P (pre ++ post))` by metis_tac[] >>
  `no_param_insts post /\ no_param_insts (dropWhile P (pre ++ [j]))` by
    (Cases_on `EVERY P pre`
     >- (fs[dropWhile_APPEND_EVERY] >>
         Cases_on `P j` >> simp[dropWhile_def, no_param_insts_def]) >>
     `EXISTS ($~ o P) pre` by fs[EVERY_NOT_EXISTS, combinTheory.o_DEF] >>
     fs[dropWhile_APPEND_EXISTS, no_param_insts_def, EVERY_APPEND]) >>
  `FILTER (\x. is_param_opcode x.inst_opcode) post = []` by
    fs[FILTER_EQ_NIL, no_param_insts_def] >>
  `FILTER (\x. is_param_opcode x.inst_opcode) (pre ++ [j]) =
   FILTER (\x. is_param_opcode x.inst_opcode) xs` by
    (qpat_x_assum `xs = pre ++ post` (fn th => pure_once_rewrite_tac[th]) >>
     pure_rewrite_tac[FILTER_APPEND_DISTRIB] >>
     qpat_assum `FILTER _ post = []` (fn th => pure_once_rewrite_tac[th]) >> simp[]) >>
  `no_param_insts (DROP (SUC i) xs)` by
    (qpat_assum `no_param_insts post` mp_tac >>
     qpat_assum `post = _::_` (fn th => pure_once_rewrite_tac[th]) >>
     simp_tac bool_ss [no_param_insts_def, EVERY_DEF]) >>
  rpt conj_tac >> metis_tac[]
QED

Theorem inline_rewrite_instruction_no_params[local]:
  ~is_param_opcode inst.inst_opcode \/ k < LENGTH args ==>
  no_param_insts (FST (rewrite_inline_inst args outs r inst k))
Proof
  rw[rewrite_inline_inst_def, no_param_insts_def, EVERY_APPEND,
     is_param_opcode_def] >>
  simp[EVERY_EL, indexedListsTheory.EL_MAPi, is_param_opcode_def]
QED

Theorem inline_rewrite_nonparam_tail[local]:
  !body0 k. no_param_insts body0 ==>
    no_param_insts (FST (rewrite_inline_insts args outs r body0 k))
Proof
  Induct >> simp[no_param_insts_def, Once rewrite_inline_insts_def] >>
  rw[] >>
  fs[Once rewrite_inline_insts_def, pairTheory.UNCURRY, EVERY_APPEND] >>
  metis_tac[inline_rewrite_instruction_no_params, no_param_insts_def]
QED

Theorem rewrite_inline_param_prefix:
  !ps k.
    EVERY (\inst. is_param_opcode inst.inst_opcode) ps /\
    k + LENGTH ps <= LENGTH args ==>
    rewrite_inline_insts args outs ret ps k =
      (MAPi (\j inst. inst with
        <|inst_opcode := ASSIGN; inst_operands := [EL (k + j) args]|>) ps,
       k + LENGTH ps)
Proof
  Induct >> simp[rewrite_inline_insts_def, indexedListsTheory.MAPi_def,
                 pairTheory.UNCURRY] >>
  rpt strip_tac >>
  `k < LENGTH args /\ k + 1 + LENGTH ps <= LENGTH args` by decide_tac >>
  simp[rewrite_inline_inst_def] >>
  irule indexedListsTheory.MAPi_CONG >>
  simp[combinTheory.o_DEF, GSYM ADD1] >> rpt strip_tac >>
  rename1 `EL (j + SUC k) args` >>
  `j + SUC k = k + SUC j` by decide_tac >> asm_rewrite_tac[]
QED

Theorem inline_rewrite_params_consumed[local]:
  !xs k.
    k + LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) xs) <= LENGTH args ==>
    no_param_insts (FST (rewrite_inline_insts args outs r xs k))
Proof
  Induct_on `xs` >- simp[rewrite_inline_insts_def, no_param_insts_def] >>
  qx_genl_tac [`h`, `k`] >> strip_tac >>
  `~is_param_opcode h.inst_opcode \/ k < LENGTH args` by
    (Cases_on `is_param_opcode h.inst_opcode` >> fs[]) >>
  `no_param_insts (FST (rewrite_inline_inst args outs r h k))` by
    metis_tac[inline_rewrite_instruction_no_params] >>
  `SND (rewrite_inline_inst args outs r h k) +
    LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) xs) <= LENGTH args` by
    (fs[rewrite_inline_inst_def] >> rw[] >> fs[]) >>
  `no_param_insts (FST (rewrite_inline_insts args outs r xs
      (SND (rewrite_inline_inst args outs r h k))))` by metis_tac[] >>
  Cases_on `rewrite_inline_inst args outs r h k` >>
  rename1 `rewrite_inline_inst args outs r h k = (head,k1)` >>
  Cases_on `rewrite_inline_insts args outs r xs k1` >>
  gvs[rewrite_inline_insts_def, no_param_insts_def, EVERY_APPEND] >>
  first_x_assum (qspec_then `k1` mp_tac) >> simp[]
QED

Theorem inline_param_prefix_opcodes:
  !ps k. param_insts_from k ps ==>
    EVERY (\inst. is_param_opcode inst.inst_opcode) ps
Proof
  Induct >> simp[param_insts_from_def, param_inst_at_def] >> metis_tac[]
QED

Theorem inline_cloned_params_consumed[local]:
  param_layout_ok fn /\ LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts fn)) <= LENGTH args ==>
  no_param_insts (fn_insts_blocks (FST (rewrite_inline_blocks args outs r
    (clone_function p fn).fn_blocks 0)))
Proof
  Cases_on `fn.fn_blocks` >> simp[param_layout_ok_def, fn_entry_insts_def, entry_block_def] >>
  rename1 `fn.fn_blocks = entry::rest` >> strip_tac >>
  simp[clone_function_def, rewrite_inline_blocks_map, venomWfPropsTheory.fn_insts_blocks_flat,
       no_param_insts_def, EVERY_FLAT, EVERY_MAP, combinTheory.o_DEF,
       rewrite_inline_block_def, pairTheory.UNCURRY, clone_basic_block_def] >>
  conj_tac
  >- (irule (REWRITE_RULE [no_param_insts_def] inline_rewrite_params_consumed) >>
      simp[FILTER_MAP, combinTheory.o_DEF, clone_instruction_def]) >>
  simp[Once EVERY_MEM] >> rpt gen_tac >> strip_tac >>
  irule (REWRITE_RULE [no_param_insts_def] inline_rewrite_nonparam_tail) >>
  simp[EVERY_MAP, clone_instruction_def] >>
  fs[EVERY_MEM, no_param_insts_def] >> metis_tac[]
QED

Theorem inline_no_params_lupdate[local]:
  EVERY (\bb. no_param_insts bb.bb_instructions) bbs /\ no_param_insts bb.bb_instructions ==>
  EVERY (\bb. no_param_insts bb.bb_instructions) (LUPDATE bb b bbs)
Proof
  simp[EVERY_MEM, MEM_LUPDATE] >> metis_tac[EL_MEM]
QED

Theorem inline_append_param_free_blocks[local]:
  no_param_insts (fn_insts_blocks bbs) <=> EVERY (\bb. no_param_insts bb.bb_instructions) bbs
Proof
  simp[no_param_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
       EVERY_FLAT, EVERY_MAP, combinTheory.o_DEF]
QED

Theorem inline_splice_param_layout[local]:
  param_layout_ok caller /\
  oEL b caller.fn_blocks = SOME bb /\ i < LENGTH bb.bb_instructions /\
  (EL i bb.bb_instructions).inst_opcode = INVOKE /\
  ~is_param_opcode j.inst_opcode /\ EVERY (\bb. no_param_insts bb.bb_instructions) extra /\
  out.fn_blocks =
    LUPDATE (bb with bb_instructions := TAKE i bb.bb_instructions ++ [j]) b caller.fn_blocks ++
    [<|bb_label := r; bb_instructions := DROP (SUC i) bb.bb_instructions|>] ++ extra ==>
    param_layout_ok out /\
    FILTER (\x. is_param_opcode x.inst_opcode) (fn_entry_insts out) =
    FILTER (\x. is_param_opcode x.inst_opcode) (fn_entry_insts caller)
Proof
  Cases_on `caller.fn_blocks` >- simp[param_layout_ok_def] >>
  rename1 `caller.fn_blocks = eb::bbs` >>
  Cases_on `b` >> simp[oEL_THM, param_layout_ok_def, fn_entry_insts_def,
                       entry_block_def, LUPDATE_def] >> strip_tac >> gvs[]
  >- (drule_all inline_entry_split_at_invoke >> simp[]) >>
  `no_param_insts (EL n bbs).bb_instructions` by
    fs[EVERY_EL] >>
  drule inline_no_params_take_drop >> strip_tac >>
  simp[EVERY_APPEND] >>
  irule inline_no_params_lupdate >> fs[no_param_insts_def, EVERY_APPEND]
QED

Theorem inline_call_site_param_layout[local]:
  param_layout_ok caller /\ param_layout_ok callee /\
  oEL b caller.fn_blocks = SOME bb /\ i < LENGTH bb.bb_instructions /\
  (EL i bb.bb_instructions).inst_opcode = INVOKE /\
  LENGTH (FILTER (\x. is_param_opcode x.inst_opcode) (fn_entry_insts callee)) <=
    LENGTH (rotate_invoke_ops (EL i bb.bb_instructions).inst_operands) ==>
  param_layout_ok (SND (inline_call_site p r n caller callee b i)) /\
  FILTER (\x. is_param_opcode x.inst_opcode)
    (fn_entry_insts (SND (inline_call_site p r n caller callee b i))) =
  FILTER (\x. is_param_opcode x.inst_opcode) (fn_entry_insts caller)
Proof
  strip_tac >> drule inline_call_site_blocks >>
  disch_then (qspecl_then [`r`, `p`, `n`, `i`, `callee`] assume_tac) >>
  qmatch_asmsub_abbrev_tac `renumber_inline_blocks (SUC n) raw` >>
  `no_param_insts (fn_insts_blocks raw)` by
    (simp[Abbr `raw`] >> irule inline_cloned_params_consumed >> simp[]) >>
  `MAP (\inst. inst.inst_opcode)
     (fn_insts_blocks (SND (renumber_inline_blocks (SUC n) raw))) =
   MAP (\inst. inst.inst_opcode) (fn_insts_blocks raw)` by
     (irule inline_renumber_inst_projection >> simp[]) >>
  `no_param_insts (fn_insts_blocks (SND (renumber_inline_blocks (SUC n) raw)))` by
    (`EVERY (\op. ~is_param_opcode op) (MAP (\inst. inst.inst_opcode)
       (fn_insts_blocks (SND (renumber_inline_blocks (SUC n) raw))))` by
       (qpat_assum `MAP _ _ = MAP _ _` (fn th => pure_once_rewrite_tac[th]) >>
        fs[EVERY_MAP, no_param_insts_def]) >>
     pop_assum mp_tac >> simp[no_param_insts_def, EVERY_MAP]) >>
  qabbrev_tac `j = <|inst_id := n; inst_opcode := JMP;
    inst_operands := [Label (case (clone_function p callee).fn_blocks of
                          [] => "" | eb::_ => eb.bb_label)]; inst_outputs := []|>` >>
  qabbrev_tac `extras = SND (renumber_inline_blocks (SUC n) raw)` >>
  `~is_param_opcode j.inst_opcode` by simp[Abbr `j`, is_param_opcode_def] >>
  `EVERY (\bb. no_param_insts bb.bb_instructions) extras` by
    fs[inline_append_param_free_blocks] >>
  drule_all inline_splice_param_layout >> simp[]
QED

Theorem inline_map_param_layout[local]:
  (!i. (f i).inst_opcode = i.inst_opcode) /\
  (!i. is_param_opcode i.inst_opcode ==> f i = i) ==>
  ((!xs. FILTER (\i. is_param_opcode i.inst_opcode) (MAP f xs) =
         FILTER (\i. is_param_opcode i.inst_opcode) xs) /\
   (!xs. no_param_insts
      (dropWhile (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA) (MAP f xs)) =
    no_param_insts
      (dropWhile (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA) xs)))
Proof
  strip_tac >> conj_tac
  >- (Induct >> simp[] >> rw[]) >>
  `!xs. dropWhile (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA) (MAP f xs) =
    MAP f (dropWhile (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA) xs)` by
    (Induct >> simp[dropWhile_def] >> rw[]) >>
  simp[no_param_insts_def, EVERY_MAP]
QED

Theorem inline_fix_phis_param_layout[local]:
  param_layout_ok (fix_inline_phis old r rb fn) = param_layout_ok fn /\
  FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts (fix_inline_phis old r rb fn)) =
  FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts fn)
Proof
  qabbrev_tac `f = \i. if i.inst_opcode <> PHI then i else subst_label_inst old r i` >>
  `(!i. (f i).inst_opcode = i.inst_opcode) /\
   (!i. is_param_opcode i.inst_opcode ==> f i = i)` by
    (rw[Abbr `f`, cfgTransformTheory.subst_label_inst_def] >>
     gvs[is_param_opcode_def]) >>
  drule_all inline_map_param_layout >> strip_tac >>
  `!xs. no_param_insts (MAP f xs) = no_param_insts xs` by
    simp[no_param_insts_def, EVERY_MAP] >>
  qpat_x_assum `Abbrev (f = _)`
    (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  `!bb. no_param_insts (if MEM bb.bb_label (bb_succs rb) then
          bb with bb_instructions := MAP f bb.bb_instructions else bb).bb_instructions =
        no_param_insts bb.bb_instructions` by
    (gen_tac >> IF_CASES_TAC >> simp[]) >>
  Cases_on `fn.fn_blocks` >>
  simp[param_layout_ok_def, fn_entry_insts_def, entry_block_def,
       fix_inline_phis_def, EVERY_MAP] >>
  IF_CASES_TAC >> simp[]
QED

Theorem inline_one_site_param_layout:
  inline_one_site caller callee site ist = SOME (caller',ist') /\
  param_layout_ok caller /\ param_layout_ok callee /\
  (!call args. MEM call (fn_insts caller) /\ call.inst_id = site /\ call.inst_opcode = INVOKE /\
    call.inst_operands = Label callee.fn_name::args ==>
    LENGTH (FILTER (\x. is_param_opcode x.inst_opcode) (fn_entry_insts callee)) <=
      LENGTH (rotate_invoke_ops call.inst_operands)) ==>
    param_layout_ok caller' /\
    FILTER (\x. is_param_opcode x.inst_opcode) (fn_entry_insts caller') =
    FILTER (\x. is_param_opcode x.inst_opcode) (fn_entry_insts caller) /\
    fn_retpc_param caller' = fn_retpc_param caller
Proof
  strip_tac >>
  `param_layout_ok caller' /\
   FILTER (\x. is_param_opcode x.inst_opcode) (fn_entry_insts caller') =
   FILTER (\x. is_param_opcode x.inst_opcode) (fn_entry_insts caller)` suffices_by
    (strip_tac >> simp[fn_retpc_param_def] >>
     `!xs. FIND (\i. i.inst_opcode = RETPC_PARAM)
       (FILTER (\i. is_param_opcode i.inst_opcode) xs) =
       FIND (\i. i.inst_opcode = RETPC_PARAM) xs` by
       (Induct >> simp[FIND_thm] >> rw[FIND_thm, is_param_opcode_def] >> gvs[is_param_opcode_def]) >>
     metis_tac[]) >>
  Cases_on `find_invoke_site callee.fn_name site caller.fn_blocks 0` >>
  fs[inline_one_site_def, pairTheory.UNCURRY] >> PairCases_on `x` >>
  rename1 `find_invoke_site _ _ _ _ = SOME (b,i)` >>
  drule find_invoke_site_indices >>
  simp[] >> rpt strip_tac >>
  qabbrev_tac `bb = EL b caller.fn_blocks` >>
  `MEM (EL i bb.bb_instructions) (fn_insts caller)` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >>
     qexists_tac `bb` >> simp[Abbr `bb`, EL_MEM]) >>
  `oEL b caller.fn_blocks = SOME bb` by simp[oEL_THM, Abbr `bb`] >>
  `LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) <=
   LENGTH (rotate_invoke_ops (EL i bb.bb_instructions).inst_operands)` by metis_tac[] >>
  drule_all inline_call_site_param_layout >> strip_tac >>
  gvs[AllCaseEqs(), inline_fix_phis_param_layout, Abbr `bb`]
QED

Theorem inline_one_site_nonsynth_origin:
  inline_one_site caller callee site_id ist = SOME (out,ist') /\
  MEM i (fn_insts out) /\ i.inst_opcode <> ASSIGN /\
  i.inst_opcode <> JMP /\ i.inst_opcode <> PHI ==>
  MEM i (fn_insts caller) \/
  ?j. MEM j (fn_insts callee) /\ j.inst_opcode = i.inst_opcode /\
      i.inst_operands = MAP (clone_operand (inline_prefix ist.is_inline_count)
                                           (fn_labels callee)) j.inst_operands
Proof
  Cases_on `find_invoke_site callee.fn_name site_id caller.fn_blocks 0` >>
  simp[inline_one_site_def, pairTheory.UNCURRY] >> PairCases_on `x` >>
  simp[] >> CASE_TAC >> rpt strip_tac >> gvs[] >>
  qabbrev_tac `mid = SND (inline_call_site (inline_prefix ist.is_inline_count)
      (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
      ist.is_next_inst_id caller callee x0 x1)` >>
  `MEM i (fn_insts mid)` by metis_tac[fix_inline_phis_nonphi_origin] >>
  qpat_x_assum `MEM i (fn_insts mid)` mp_tac >> simp[Abbr `mid`] >> strip_tac >>
  drule_all inline_call_site_fields_origin >> strip_tac >- simp[] >>
  fs[inline_inst_fields_def, MEM_fn_insts_blocks_iff] >>
  `?cb. MEM cb (clone_function (inline_prefix ist.is_inline_count) callee).fn_blocks /\
        MEM ri cb.bb_instructions` by
    metis_tac[rewrite_inline_blocks_survivor] >>
  `MEM ri (fn_insts (clone_function (inline_prefix ist.is_inline_count) callee))` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  drule clone_function_inst_origin >> strip_tac >>
  gvs[clone_instruction_def] >> metis_tac[]
QED

Theorem inline_one_site_opcode_origin:
  inline_one_site caller callee site ist = SOME (caller',ist') /\
  MEM inst (fn_insts caller') /\ inst.inst_opcode <> ASSIGN /\
  inst.inst_opcode <> JMP /\ inst.inst_opcode <> PHI ==>
  (?src. MEM src (fn_insts caller) /\ src.inst_opcode = inst.inst_opcode) \/
  (?src. MEM src (fn_insts callee) /\ src.inst_opcode = inst.inst_opcode)
Proof
  metis_tac[inline_one_site_nonsynth_origin]
QED

Theorem inline_at_site_reachable_no_setfmp:
  inline_at_site reach callee site_id C.ctx_functions ist = (fns,ist') /\
  inliner_shape_ok C /\ MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> SETFMP) (fn_insts fn))
    (reachable_ctx C).ctx_functions ==>
  EVERY (\fn. EVERY (\i. i.inst_opcode <> SETFMP) (fn_insts fn))
    (reachable_ctx (C with ctx_functions := fns)).ctx_functions
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  drule_all (SIMP_RULE bool_ss [EVERY_MEM] inline_at_site_reachable_origin) >>
  strip_tac >- metis_tac[] >>
  `i.inst_opcode <> ASSIGN /\ i.inst_opcode <> JMP /\ i.inst_opcode <> PHI` by simp[] >>
  drule_all inline_one_site_opcode_origin >> metis_tac[]
QED

Theorem inline_one_site_return_signature:
  inline_one_site caller callee site ist = SOME (caller',ist') /\
  no_dret caller /\ no_dret callee ==>
  !inst. MEM inst (fn_return_insts caller') ==> MEM inst (fn_return_insts caller)
Proof
  simp[fn_return_insts_def, MEM_FILTER, GSYM venomWfPropsTheory.fn_insts_blocks_flat,
       GSYM fn_insts_def, is_raw_return_opcode_def] >>
  rpt strip_tac
  >- metis_tac[inline_one_site_return_origin]
  >- metis_tac[inline_one_site_return_origin] >>
  `inst.inst_opcode <> ASSIGN /\ inst.inst_opcode <> JMP /\ inst.inst_opcode <> PHI` by simp[] >>
  drule_all inline_one_site_opcode_origin >>
  fs[dretDesugarDefsTheory.no_dret_def, EVERY_MEM] >> metis_tac[]
QED

Theorem inline_cfg_succs_fields:
  MAP inline_inst_fields bb.bb_instructions =
  MAP inline_inst_fields cb.bb_instructions ==>
  bb_succs bb = bb_succs cb
Proof
  strip_tac >>
  `bb.bb_instructions = [] <=> cb.bb_instructions = []` by
    metis_tac[MAP_EQ_NIL] >>
  Cases_on `bb.bb_instructions = []` >- gvs[bb_succs_def] >>
  `inline_inst_fields (LAST bb.bb_instructions) =
   inline_inst_fields (LAST cb.bb_instructions)` by metis_tac[LAST_MAP] >>
  Cases_on `bb.bb_instructions` >> Cases_on `cb.bb_instructions` >>
  gvs[inline_inst_fields_def, bb_succs_def, get_successors_def]
QED

Theorem inline_cfg_rewrite_last:
  insts <> [] ==>
  get_successors (LAST (FST (rewrite_inline_insts args outs r insts q))) =
  if (LAST insts).inst_opcode = RET \/ (LAST insts).inst_opcode = RETFMP
  then [r] else get_successors (LAST insts)
Proof
  Cases_on `insts` using SNOC_CASES >> simp[SNOC_APPEND, LAST_APPEND_CONS,
    rewrite_inline_insts_append, rewrite_inline_insts_def, pairTheory.UNCURRY] >>
  rewrite_tac[rewrite_inline_inst_def] >>
  Cases_on `is_param_opcode x.inst_opcode`
  >- (simp[] >>
      Cases_on `SND (rewrite_inline_insts args outs r l q) < LENGTH args` >>
      qpat_x_assum `is_param_opcode _`
        (strip_assume_tac o REWRITE_RULE[is_param_opcode_iff]) >>
      gvs[LAST_APPEND, get_successors_def, is_terminator_def]) >>
  Cases_on `x.inst_opcode = RET \/ x.inst_opcode = RETFMP` >>
  gvs[LAST_APPEND_CONS, LAST_APPEND, get_successors_def,
      is_terminator_def, venomStateTheory.get_label_def]
QED

Theorem inline_cfg_rewrite_succ:
  MEM l (bb_succs (FST (rewrite_inline_block args outs r bb q))) <=>
  if bb.bb_instructions <> [] /\
     ((LAST bb.bb_instructions).inst_opcode = RET \/
      (LAST bb.bb_instructions).inst_opcode = RETFMP)
  then l = r else MEM l (bb_succs bb)
Proof
  simp[rewrite_inline_block_def, pairTheory.UNCURRY] >>
  Cases_on `bb.bb_instructions = []` >- simp[rewrite_inline_insts_def, bb_succs_def] >>
  drule inline_cfg_rewrite_last >>
  disch_then (qspecl_then [`r`, `q`, `outs`, `args`] assume_tac) >>
  `FST (rewrite_inline_insts args outs r bb.bb_instructions q) <> []` by
    (Cases_on `rewrite_inline_insts args outs r bb.bb_instructions q` >>
     drule rewrite_inline_insts_shape >> simp[]) >>
  Cases_on `FST (rewrite_inline_insts args outs r bb.bb_instructions q)` >>
  Cases_on `bb.bb_instructions` >> gvs[bb_succs_def, MEM_nub] >>
  IF_CASES_TAC >> simp[]
QED

Theorem inline_cfg_fix_phis_edges:
  fn_cfg_edge (fix_inline_phis old r rb fn) = fn_cfg_edge fn
Proof
  qabbrev_tac `tr = \bb. if MEM bb.bb_label (bb_succs rb) then
    bb with bb_instructions := MAP (\i.
      if i.inst_opcode <> PHI then i else subst_label_inst old r i)
      bb.bb_instructions else bb` >>
  `!bb. (tr bb).bb_label = bb.bb_label /\ bb_succs (tr bb) = bb_succs bb` by
    (gen_tac >> simp[Abbr `tr`] >> IF_CASES_TAC >> simp[] >>
     irule simplifyCfgGraphShapeTheory.bb_succs_map_preserve >>
     gen_tac >> Cases_on `i.inst_opcode = PHI` >>
     simp[cfgTransformTheory.subst_label_inst_def, get_successors_def, is_terminator_def]) >>
  simp[FUN_EQ_THM, fn_cfg_edge_def, fix_inline_phis_def, GSYM markerTheory.Abbrev_def,
       MEM_MAP] >> metis_tac[]
QED

Theorem inline_cfg_find_label:
  MEM l (fn_labels fn) <=> ?bb. lookup_block l fn.fn_blocks = SOME bb
Proof
  simp[fn_labels_def] >> Q.SPEC_TAC (`fn.fn_blocks`,`bbs`) >> Induct >>
  simp[lookup_block_def, FIND_thm] >>
  gen_tac >> IF_CASES_TAC >> simp[]
QED

Theorem inline_cfg_edge_labels:
  fn_succs_closed fn /\ fn_cfg_edge fn a d ==>
  MEM a (fn_labels fn) /\ MEM d (fn_labels fn)
Proof
  simp[fn_cfg_edge_def, fn_succs_closed_def, fn_labels_def, MEM_MAP] >> metis_tac[]
QED

Theorem inline_cfg_call_jump:
  callee.fn_blocks <> [] ==>
  bb_succs (bb with bb_instructions := TAKE i bb.bb_instructions ++
    [<|inst_id := n; inst_opcode := JMP;
       inst_operands := [Label (case (clone_function p callee).fn_blocks of
         [] => "" | eb::_ => eb.bb_label)]; inst_outputs := []|>]) =
  [STRCAT p (HD callee.fn_blocks).bb_label]
Proof
  Cases_on `callee.fn_blocks` >- simp[] >>
  Cases_on `TAKE i bb.bb_instructions` >>
  simp[clone_function_def, clone_basic_block_def, bb_succs_def, LAST_APPEND,
       LAST_CONS_cond, get_successors_def, is_terminator_def,
       venomStateTheory.get_label_def, nub_def]
QED

Theorem inline_cfg_call_edge:
  oEL b caller.fn_blocks = SOME bb /\ callee.fn_blocks <> [] /\
  ALL_DISTINCT (fn_labels raw) /\
  raw = SND (inline_call_site p r n caller callee b i) ==>
  (fn_cfg_edge raw bb.bb_label d <=> d = STRCAT p (HD callee.fn_blocks).bb_label)
Proof
  strip_tac >>
  `?cb. oEL b raw.fn_blocks = SOME cb /\ cb.bb_label = bb.bb_label /\
    bb_succs cb = [STRCAT p (HD callee.fn_blocks).bb_label]` by
    (simp[] >> drule inline_call_site_index_call >>
     disch_then (qspecl_then [`r`, `p`, `n`, `i`, `callee`] SUBST1_TAC) >>
     simp[inline_cfg_call_jump]) >>
  `MEM cb raw.fn_blocks` by (fs[oEL_THM] >> metis_tac[EL_MEM]) >>
  drule_all cfgNormSupplySimTheory.fn_cfg_edge_member_label >> simp[]
QED

Theorem inline_cfg_return_edge:
  oEL b caller.fn_blocks = SOME bb /\ ~MEM r (fn_labels caller) /\
  i + 1 < LENGTH bb.bb_instructions /\
  ALL_DISTINCT (fn_labels raw) /\ ALL_DISTINCT (fn_labels caller) /\
  raw = SND (inline_call_site p r n caller callee b i) ==>
  (fn_cfg_edge raw r d <=> fn_cfg_edge caller bb.bb_label d)
Proof
  strip_tac >>
  `?rb. lookup_block r raw.fn_blocks = SOME rb /\
        rb.bb_label = r /\ bb_succs rb = bb_succs bb` by
    (simp[] >> drule_all inline_call_site_lookup_return >>
     disch_then (qspecl_then [`p`, `n`, `i`, `callee`] SUBST1_TAC) >>
     simp[] >>
     qspecl_then [`bb`, `i`, `r`] mp_tac inline_return_succs >> simp[ADD1]) >>
  `MEM rb raw.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `MEM bb caller.fn_blocks` by (fs[oEL_THM] >> metis_tac[EL_MEM]) >>
  metis_tac[cfgNormSupplySimTheory.fn_cfg_edge_member_label]
QED

Theorem inline_cfg_other_edge:
  oEL b caller.fn_blocks = SOME bb /\ a <> bb.bb_label /\
  MEM a (fn_labels caller) /\
  ALL_DISTINCT (fn_labels raw) /\ ALL_DISTINCT (fn_labels caller) /\
  raw = SND (inline_call_site p r n caller callee b i) ==>
  (fn_cfg_edge raw a d <=> fn_cfg_edge caller a d)
Proof
  strip_tac >> fs[inline_cfg_find_label] >>
  drule_all inline_call_site_lookup_other >>
  disch_then (qspecl_then [`r`, `p`, `n`, `i`, `callee`] assume_tac) >>
  metis_tac[cfgNormSupplySimTheory.fn_cfg_edge_member_label, venomExecProofsTheory.lookup_block_MEM,
            venomExecProofsTheory.lookup_block_label]
QED

Definition inline_cfg_returns_def:
  inline_cfg_returns bb <=>
    bb.bb_instructions <> [] /\
    ((LAST bb.bb_instructions).inst_opcode = RET \/
     (LAST bb.bb_instructions).inst_opcode = RETFMP)
End

Theorem inline_cfg_clone_succ:
  (!l. MEM l (bb_succs cb) ==> MEM l labs) ==>
  (MEM d (bb_succs (FST (rewrite_inline_block args outs r
    (clone_basic_block p labs cb) q))) <=>
    if inline_cfg_returns cb then d = r
    else ?l. MEM l (bb_succs cb) /\ d = STRCAT p l)
Proof
  strip_tac >>
  `inline_cfg_returns (clone_basic_block p labs cb) = inline_cfg_returns cb` by
    (Cases_on `cb.bb_instructions = []` >>
     simp[inline_cfg_returns_def, clone_basic_block_def, LAST_MAP,
          clone_instruction_def]) >>
  simp[inline_cfg_rewrite_succ, GSYM inline_cfg_returns_def] >>
  IF_CASES_TAC >> simp[clone_basic_block_successors] >> metis_tac[]
QED

Theorem inline_cfg_clone_edge:
  oEL b caller.fn_blocks = SOME bb /\ lookup_block cl callee.fn_blocks = SOME cb /\
  ~MEM (STRCAT p cl) (fn_labels caller) /\ STRCAT p cl <> r /\
  ALL_DISTINCT (fn_labels raw) /\ wf_function callee /\
  raw = SND (inline_call_site p r n caller callee b i) ==>
  (fn_cfg_edge raw (STRCAT p cl) d <=>
     if inline_cfg_returns cb then d = r
     else ?l. fn_cfg_edge callee cl l /\ d = STRCAT p l)
Proof
  strip_tac >> drule_all inline_call_site_lookup_clone >>
  disch_then (qspecl_then [`n`, `i`] strip_assume_tac) >>
  `MEM tb raw.fn_blocks /\ MEM cb callee.fn_blocks /\ cb.bb_label = cl` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM,
              venomExecProofsTheory.lookup_block_label] >>
  drule inline_cfg_succs_fields >> strip_tac >>
  `!l. MEM l (bb_succs cb) ==> MEM l (fn_labels callee)` by
    metis_tac[wf_function_def, fn_succs_closed_def] >>
  `ALL_DISTINCT (fn_labels callee)` by metis_tac[wf_function_def] >>
  `!l. fn_cfg_edge callee cl l <=> MEM l (bb_succs cb)` by
    metis_tac[cfgNormSupplySimTheory.fn_cfg_edge_member_label] >>
  `(fn_cfg_edge raw (STRCAT p cl) d <=> MEM d (bb_succs tb))` by
    metis_tac[cfgNormSupplySimTheory.fn_cfg_edge_member_label] >>
  qpat_x_assum `raw = _` kall_tac >>
  simp[inline_cfg_clone_succ]
QED

(* Exact directed graph of the splice, with the old call block represented by
   cut at ingress and by r at egress.  Keeping the two labels distinct is
   essential when an old edge out of cut was a self-edge. *)

Definition inline_cfg_edges_def:
  inline_cfg_edges caller callee out cut r p c_entry exit <=>
    !a d. fn_cfg_edge out a d <=>
      (a = cut /\ d = STRCAT p c_entry) \/
      (a = r /\ fn_cfg_edge caller cut d) \/
      (a <> cut /\ fn_cfg_edge caller a d) \/
      (?l. MEM l (fn_labels callee) /\ a = STRCAT p l /\
         if exit l then d = r
         else ?k. fn_cfg_edge callee l k /\ d = STRCAT p k)
End

Triviality inl_spliced_labels_disjoint:
  ALL_DISTINCT (fn_labels caller ++ [r] ++ MAP (STRCAT p) (fn_labels callee)) ==>
  ~MEM r (fn_labels caller) /\
  (!l. MEM l (fn_labels callee) ==> r <> STRCAT p l /\
     ~MEM (STRCAT p l) (fn_labels caller))
Proof
  simp[ALL_DISTINCT_APPEND, MEM_MAP] >> metis_tac[]
QED

Theorem inline_cfg_raw_edges:
  oEL b caller.fn_blocks = SOME bb /\ i + 1 < LENGTH bb.bb_instructions /\
  wf_function caller /\ wf_function callee /\ ALL_DISTINCT (fn_labels raw) /\
  raw = SND (inline_call_site p r n caller callee b i) ==>
  inline_cfg_edges caller callee raw bb.bb_label r p
    (HD callee.fn_blocks).bb_label
    (\l. ?cb. lookup_block l callee.fn_blocks = SOME cb /\ inline_cfg_returns cb)
Proof
  strip_tac >>
  `b < LENGTH caller.fn_blocks /\ MEM bb caller.fn_blocks` by
    (fs[oEL_THM] >> metis_tac[EL_MEM]) >>
  `fn_labels raw = fn_labels caller ++ [r] ++ MAP (STRCAT p) (fn_labels callee)` by
    simp[inline_call_site_labels] >>
  `~MEM r (fn_labels caller) /\
   (!l. MEM l (fn_labels callee) ==> r <> STRCAT p l /\
        ~MEM (STRCAT p l) (fn_labels caller))` by
    metis_tac[inl_spliced_labels_disjoint] >>
  `MEM bb.bb_label (fn_labels caller)` by
    (simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  `ALL_DISTINCT (fn_labels caller) /\ callee.fn_blocks <> [] /\
   fn_succs_closed caller` by metis_tac[wf_function_def, fn_has_entry_def] >>
  `!a d. fn_cfg_edge caller a d ==> MEM a (fn_labels caller)` by
    metis_tac[inline_cfg_edge_labels] >>
  simp[inline_cfg_edges_def, Excl "fn_labels_def"] >> rpt gen_tac >>
  Cases_on `a = bb.bb_label`
  >- (`fn_cfg_edge raw bb.bb_label d <=> d = STRCAT p (HD callee.fn_blocks).bb_label` by
        (irule inline_cfg_call_edge >> metis_tac[]) >> gvs[] >> metis_tac[]) >>
  Cases_on `a = r`
  >- (`fn_cfg_edge raw r d <=> fn_cfg_edge caller bb.bb_label d` by
        (irule inline_cfg_return_edge >> metis_tac[]) >> gvs[] >> metis_tac[]) >>
  Cases_on `MEM a (fn_labels caller)`
  >- (`fn_cfg_edge raw a d <=> fn_cfg_edge caller a d` by
        (irule inline_cfg_other_edge >> metis_tac[]) >> simp[] >> metis_tac[]) >>
  Cases_on `?l. MEM l (fn_labels callee) /\ a = STRCAT p l`
  >- (qpat_x_assum `?l. MEM l _ /\ _` (qx_choose_then `l` strip_assume_tac) >>
      `?cb. lookup_block l callee.fn_blocks = SOME cb` by metis_tac[inline_cfg_find_label] >>
      `fn_cfg_edge raw (STRCAT p l) d <=>
        if inline_cfg_returns cb then d = r
        else ?k. fn_cfg_edge callee l k /\ d = STRCAT p k` by
        (irule inline_cfg_clone_edge >> metis_tac[]) >>
      simp[stringTheory.STRCAT_11] >> metis_tac[]) >>
  `~MEM a (fn_labels raw)` by (simp[MEM_MAP] >> metis_tac[]) >>
  `~fn_cfg_edge raw a d` by
    (pure_rewrite_tac[fn_cfg_edge_def] >>
     qpat_x_assum `~MEM a (fn_labels raw)` mp_tac >>
     pure_rewrite_tac[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  simp[] >> metis_tac[]
QED

Theorem inline_cfg_find_site:
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  wf_function caller /\ wf_function callee /\
  EVERY (\bb. ~isPREFIX "inl" bb.bb_label \/
     ?k. k < ist.is_inline_count /\ isPREFIX (inline_prefix k) bb.bb_label) caller.fn_blocks /\
  EVERY (\bb. ~isPREFIX "inl" bb.bb_label \/
     ?k. k < ist.is_inline_count /\ isPREFIX (inline_prefix k) bb.bb_label) callee.fn_blocks /\
  inline_one_site caller callee site ist = SOME (out,ist') ==>
  oEL b caller.fn_blocks = SOME (EL b caller.fn_blocks) /\
  bb_well_formed (EL b caller.fn_blocks) /\
  i + 1 < LENGTH (EL b caller.fn_blocks).bb_instructions /\
  (EL i (EL b caller.fn_blocks).bb_instructions).inst_opcode = INVOKE /\
  out = fix_inline_phis (EL b caller.fn_blocks).bb_label
    (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
    <|bb_label := return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter;
      bb_instructions := DROP (SUC i) (EL b caller.fn_blocks).bb_instructions|>
    (SND (inline_call_site (inline_prefix ist.is_inline_count)
      (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
      ist.is_next_inst_id caller callee b i)) /\
  fn_entry_label out = fn_entry_label caller /\
  ~MEM (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
    (fn_labels caller) /\
  (!l. MEM l (fn_labels callee) ==>
       (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter) <>
       STRCAT (inline_prefix ist.is_inline_count) l /\
       ~MEM (STRCAT (inline_prefix ist.is_inline_count) l) (fn_labels caller)) /\
  fn_labels out = fn_labels caller ++
    [return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter] ++
    MAP (STRCAT (inline_prefix ist.is_inline_count)) (fn_labels callee) /\
  ALL_DISTINCT (fn_labels out) /\
  inline_cfg_edges caller callee out (EL b caller.fn_blocks).bb_label
    (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
    (inline_prefix ist.is_inline_count)
    (HD callee.fn_blocks).bb_label
    (\l. ?cb. lookup_block l callee.fn_blocks = SOME cb /\ inline_cfg_returns cb)
Proof
  strip_tac >> simp[LET_THM] >>
  drule find_invoke_site_indices >> simp[] >>
  rpt (disch_then strip_assume_tac) >>
  qabbrev_tac `bb = EL b caller.fn_blocks` >>
  qabbrev_tac `p = inline_prefix ist.is_inline_count` >>
  qabbrev_tac `r = return_block_label p ist.is_label_counter` >>
  qabbrev_tac `raw = SND (inline_call_site p r ist.is_next_inst_id caller callee b i)` >>
  `oEL b caller.fn_blocks = SOME bb` by simp[oEL_THM, Abbr `bb`] >>
  `bb_well_formed bb` by fs[wf_function_def, Abbr `bb`, EL_MEM] >>
  `i + 1 < LENGTH bb.bb_instructions` by metis_tac[invoke_before_terminator] >>
  `fn_labels raw = fn_labels caller ++ [r] ++ MAP (STRCAT p) (fn_labels callee)` by
    simp[Abbr `raw`, inline_call_site_labels] >>
  `ALL_DISTINCT (fn_labels raw)` by
    simp[Abbr `raw`, Abbr `r`, Abbr `p`, inline_call_site_labels_distinct] >>
  `~MEM r (fn_labels caller) /\
   (!l. MEM l (fn_labels callee) ==> r <> STRCAT p l /\
        ~MEM (STRCAT p l) (fn_labels caller))` by
    metis_tac[inl_spliced_labels_disjoint] >>
  `lookup_block r raw.fn_blocks = SOME
    <|bb_label := r; bb_instructions := DROP (SUC i) bb.bb_instructions|>` by
    simp[Abbr `raw`, inline_call_site_lookup_return] >>
  `caller.fn_blocks <> []` by (Cases_on `caller.fn_blocks` >> gvs[]) >>
  `fn_entry_label out = fn_entry_label caller` by
    (drule_all inline_one_site_first_label >>
     simp[fn_entry_label_def, entry_block_def, NULL_EQ]) >>
  `out = fix_inline_phis bb.bb_label r
    <|bb_label := r; bb_instructions := DROP (SUC i) bb.bb_instructions|> raw` by
    (qpat_x_assum `inline_one_site _ _ _ _ = _` mp_tac >>
     simp[inline_one_site_def, pairTheory.UNCURRY, markerTheory.Abbrev_def,
          GSYM markerTheory.Abbrev_def]) >>
  simp[fix_inline_phis_structure, inline_cfg_edges_def, inline_cfg_fix_phis_edges] >>
  `inline_cfg_edges caller callee raw bb.bb_label r p (HD callee.fn_blocks).bb_label
    (\l. ?cb. lookup_block l callee.fn_blocks = SOME cb /\ inline_cfg_returns cb)` by
    (irule inline_cfg_raw_edges >> metis_tac[]) >>
  conj_tac >- metis_tac[] >>
  qpat_x_assum `inline_cfg_edges _ _ _ _ _ _ _ _` mp_tac >>
  simp[inline_cfg_edges_def]
QED

Definition inline_cfg_namespace_def:
  inline_cfg_namespace caller callee cut r p c_entry <=>
    fn_succs_closed caller /\ fn_succs_closed callee /\
    MEM cut (fn_labels caller) /\ MEM c_entry (fn_labels callee) /\
    ~MEM r (fn_labels caller) /\
    (!l. MEM l (fn_labels callee) ==> r <> STRCAT p l /\
         ~MEM (STRCAT p l) (fn_labels caller))
End

Theorem inline_cfg_into_caller:
  inline_cfg_edges caller callee out cut r p c_entry exit /\
  inline_cfg_namespace caller callee cut r p c_entry /\
  MEM d (fn_labels caller) ==>
  (fn_cfg_edge out a d <=>
    (a = r /\ fn_cfg_edge caller cut d) \/
    (a <> cut /\ fn_cfg_edge caller a d))
Proof
  rw[inline_cfg_edges_def, inline_cfg_namespace_def] >>
  metis_tac[inline_cfg_edge_labels]
QED

Theorem inline_cfg_into_return:
  inline_cfg_edges caller callee out cut r p c_entry exit /\
  inline_cfg_namespace caller callee cut r p c_entry ==>
  (fn_cfg_edge out a r <=>
    ?l. MEM l (fn_labels callee) /\ a = STRCAT p l /\ exit l)
Proof
  rw[inline_cfg_edges_def, inline_cfg_namespace_def] >>
  metis_tac[inline_cfg_edge_labels]
QED

Theorem inline_cfg_into_clone:
  inline_cfg_edges caller callee out cut r p c_entry exit /\
  inline_cfg_namespace caller callee cut r p c_entry /\
  MEM k (fn_labels callee) ==>
  (fn_cfg_edge out a (STRCAT p k) <=>
    (a = cut /\ k = c_entry) \/
    (?l. a = STRCAT p l /\ ~exit l /\ fn_cfg_edge callee l k))
Proof
  simp[inline_cfg_edges_def, inline_cfg_namespace_def, stringTheory.STRCAT_11] >>
  rpt strip_tac >> iff_tac >> rpt strip_tac >> gvs[AllCaseEqs()] >>
  metis_tac[inline_cfg_edge_labels]
QED

Theorem inline_cfg_edge_partition:
  inline_cfg_edges caller callee out cut r p c_entry exit /\
  inline_cfg_namespace caller callee cut r p c_entry /\
  fn_cfg_edge out a d ==>
  MEM d (fn_labels caller) \/ d = r \/
  (?k. MEM k (fn_labels callee) /\ d = STRCAT p k)
Proof
  simp[inline_cfg_edges_def, inline_cfg_namespace_def, AllCaseEqs()] >>
  metis_tac[inline_cfg_edge_labels]
QED

(* A caller prefix costs one visit to cut, even through arbitrarily many
   completed excursions. Each nonfinal visit to cut has already returned. *)

Definition inline_cfg_caller_projection_def:
  inline_cfg_caller_projection caller cut r e path ep <=>
    ?cp. cp <> [] /\ is_fn_path caller cp /\ HD cp = e /\ LAST cp = ep /\
         (!l. MEM l (FRONT cp) ==> MEM l (FRONT path) /\
                                      (l = cut ==> MEM r (FRONT path)))
End

Definition inline_cfg_clone_suffix_def:
  inline_cfg_clone_suffix callee cut p c_entry path k <=>
    ?pre seg. pre <> [] /\ LAST pre = cut /\
      seg <> [] /\ HD seg = c_entry /\ LAST seg = k /\
      is_fn_path callee seg /\ path = pre ++ MAP (STRCAT p) seg
End

Theorem inline_cfg_projection_hold:
  inline_cfg_caller_projection caller cut r e path ep /\ path <> [] ==>
  inline_cfg_caller_projection caller cut r e (path ++ [d]) ep
Proof
  simp[inline_cfg_caller_projection_def, GSYM SNOC_APPEND] >>
  metis_tac[MEM_FRONT_NOT_NIL]
QED

Theorem inline_cfg_projection_extend:
  inline_cfg_caller_projection caller cut r e path ep /\
  fn_cfg_edge caller ep d /\ MEM ep path /\ (ep = cut ==> MEM r path) ==>
  inline_cfg_caller_projection caller cut r e (path ++ [d]) d
Proof
  simp[inline_cfg_caller_projection_def] >> strip_tac >>
  rename1 `is_fn_path caller prj` >> qexists `prj ++ [d]` >>
  simp[(SIMP_RULE bool_ss [SNOC_APPEND] cfgNormSupplySimTheory.supply_path_snoc), LAST_APPEND, HD_APPEND_NOT_NIL,
       SIMP_RULE bool_ss [SNOC_APPEND] FRONT_SNOC] >>
  rpt strip_tac >>
  `MEM l (FRONT prj) \/ l = LAST prj` by
    metis_tac[APPEND_FRONT_LAST, MEM_APPEND, MEM] >>
  `path <> []` by (strip_tac >> gvs[]) >> metis_tac[MEM_FRONT_NOT_NIL]
QED

Theorem inline_cfg_clone_suffix_start:
  path <> [] /\ LAST path = cut ==>
  inline_cfg_clone_suffix callee cut p c_entry (path ++ [STRCAT p c_entry]) c_entry
Proof
  rw[inline_cfg_clone_suffix_def] >>
  qexistsl_tac [`path`, `[c_entry]`] >> simp[is_fn_path_def]
QED

Theorem inline_cfg_clone_suffix_extend:
  inline_cfg_clone_suffix callee cut p c_entry path l /\
  fn_cfg_edge callee l k ==>
  inline_cfg_clone_suffix callee cut p c_entry (path ++ [STRCAT p k]) k
Proof
  rw[inline_cfg_clone_suffix_def] >>
  qexistsl_tac [`pre`, `seg ++ [k]`] >>
  simp[(SIMP_RULE bool_ss [SNOC_APPEND] cfgNormSupplySimTheory.supply_path_snoc), LAST_APPEND, HD_APPEND_NOT_NIL,
       MAP_APPEND, APPEND_ASSOC]
QED

Theorem inline_cfg_clone_suffix_cut:
  inline_cfg_clone_suffix callee cut p c_entry path k ==>
  MEM cut path
Proof
  rw[inline_cfg_clone_suffix_def] >> simp[MEM_APPEND, LAST_MEM]
QED

Theorem inline_cfg_path_projection:
  inline_cfg_edges caller callee out cut r p c_entry exit /\
  inline_cfg_namespace caller callee cut r p c_entry /\
  MEM e (fn_labels caller) ==>
  !path. path <> [] /\ is_fn_path out path /\ HD path = e ==>
    (MEM (LAST path) (fn_labels caller) /\
      inline_cfg_caller_projection caller cut r e path (LAST path)) \/
    (LAST path = r /\
      inline_cfg_caller_projection caller cut r e path cut /\
      ?l. MEM l (fn_labels callee) /\ exit l /\
          inline_cfg_clone_suffix callee cut p c_entry (FRONT path) l) \/
    (?k. MEM k (fn_labels callee) /\ LAST path = STRCAT p k /\
      inline_cfg_caller_projection caller cut r e path cut /\
      inline_cfg_clone_suffix callee cut p c_entry path k)
Proof
  strip_tac >> Induct using SNOC_INDUCT >- simp[] >>
  qx_gen_tac `d` >>
  simp[SNOC_APPEND, LAST_APPEND] >> Cases_on `path = []`
  >- (simp[is_fn_path_def] >> strip_tac >> disj1_tac >> simp[inline_cfg_caller_projection_def] >>
      qexists `[e]` >> simp[is_fn_path_def]) >>
  `!x. HD (path ++ [x]) = HD path` by (Cases_on `path` >> gvs[]) >>
  simp[(SIMP_RULE bool_ss [SNOC_APPEND] cfgNormSupplySimTheory.supply_path_snoc)] >> strip_tac >>
  qpat_x_assum `_ /\ is_fn_path out path /\ _ ==> _` mp_tac >> simp[] >>
  disch_then (fn th => assume_tac th) >>
  drule_all inline_cfg_edge_partition >> strip_tac
  >- (disj1_tac >> simp[] >>
      drule_all inline_cfg_into_caller >> disch_then (qspec_then `LAST path` mp_tac) >>
      simp[] >> strip_tac
      >- (`inline_cfg_caller_projection caller cut r e path cut /\ MEM cut path` by
            (gvs[inline_cfg_namespace_def] >>
             metis_tac[inline_cfg_clone_suffix_cut, MEM_FRONT_NOT_NIL]) >>
          irule inline_cfg_projection_extend >> qexists `cut` >> simp[] >>
          metis_tac[LAST_MEM]) >>
      `MEM (LAST path) (fn_labels caller)` by
        metis_tac[inline_cfg_namespace_def, inline_cfg_edge_labels] >>
      `inline_cfg_caller_projection caller cut r e path (LAST path)` by
        (gvs[inline_cfg_namespace_def] >> metis_tac[]) >>
      irule inline_cfg_projection_extend >> qexists `LAST path` >> simp[LAST_MEM])
  >- (disj2_tac >> disj1_tac >>
      qpat_x_assum `d = r` SUBST_ALL_TAC >> simp[] >>
      drule_all inline_cfg_into_return >> disch_then (qspec_then `LAST path` mp_tac) >>
      simp[] >> strip_tac >> rename1 `exit l` >>
      `inline_cfg_caller_projection caller cut r e path cut /\
       inline_cfg_clone_suffix callee cut p c_entry path l` by
        (gvs[inline_cfg_namespace_def] >> metis_tac[stringTheory.STRCAT_11]) >>
      simp[PULL_EXISTS] >> metis_tac[inline_cfg_projection_hold]) >>
  rename1 `MEM dst (fn_labels callee)` >>
  qpat_x_assum `d = STRCAT p dst` SUBST_ALL_TAC >>
  disj2_tac >> disj2_tac >> qexists `dst` >> simp[] >>
  `LAST path = cut /\ dst = c_entry \/
   ?l. LAST path = STRCAT p l /\ ~exit l /\ fn_cfg_edge callee l dst` by
    (drule_all inline_cfg_into_clone >> metis_tac[]) >>
  Cases_on `LAST path = cut`
  >- (`dst = c_entry` by
        (fs[inline_cfg_namespace_def] >> metis_tac[inline_cfg_edge_labels]) >>
      `inline_cfg_caller_projection caller cut r e path cut` by
        (gvs[inline_cfg_namespace_def] >> metis_tac[]) >>
      metis_tac[inline_cfg_projection_hold, inline_cfg_clone_suffix_start]) >>
  `?src. MEM src (fn_labels callee) /\ LAST path = STRCAT p src /\
         fn_cfg_edge callee src dst` by
    metis_tac[inline_cfg_namespace_def, inline_cfg_edge_labels] >>
  `inline_cfg_caller_projection caller cut r e path cut /\
   inline_cfg_clone_suffix callee cut p c_entry path src` by
    (gvs[inline_cfg_namespace_def] >> metis_tac[stringTheory.STRCAT_11]) >>
  metis_tac[inline_cfg_projection_hold, inline_cfg_clone_suffix_extend]
QED

Theorem inline_cfg_head_label:
  fn.fn_blocks <> [] ==>
  MEM (HD fn.fn_blocks).bb_label (fn_labels fn)
Proof
  Cases_on `fn.fn_blocks` >> simp[fn_labels_def]
QED

Theorem inline_cfg_phi_rename_pairs:
  !ops. phi_well_formed ops /\
    (!l. MEM (Label l) ops ==> f (Label l) = Label (fl l)) /\
    (!v. MEM (Var v) ops ==> f (Var v) = Var (fv v)) ==>
    phi_pairs (MAP f ops) = MAP (\(l,v). (fl l,fv v)) (phi_pairs ops)
Proof
  recInduct phi_well_formed_ind >>
  simp[phi_well_formed_def, phi_pairs_def] >> metis_tac[]
QED

Theorem inline_cfg_phi_subst_pairs:
  phi_well_formed inst.inst_operands ==>
  phi_pairs (cfgTransform$subst_label_inst old r inst).inst_operands =
  MAP (\(l,v). (if l = old then r else l,v)) (phi_pairs inst.inst_operands)
Proof
  strip_tac >>
  simp[cfgTransformTheory.subst_label_inst_def,
       simplifyCfgBypassDataflowTheory.phi_pairs_subst_label_ops, MAP_EQ_f] >>
  Cases >> simp[]
QED

Theorem inline_cfg_phi_clone_pairs:
  phi_well_formed inst.inst_operands /\
  (!l. MEM (Label l) inst.inst_operands ==> MEM l labs) ==>
  phi_pairs (clone_instruction p labs inst).inst_operands =
  MAP (\(l,v). (STRCAT p l,STRCAT p v)) (phi_pairs inst.inst_operands)
Proof
  simp[clone_instruction_def] >> strip_tac >>
  irule (Q.INST [`fl` |-> `STRCAT p`, `fv` |-> `STRCAT p`]
    inline_cfg_phi_rename_pairs) >> simp[clone_operand_def]
QED

Theorem inline_cfg_fix_phi_origin:
  MEM tb (fix_inline_phis cut r rb raw).fn_blocks /\
  MEM inst tb.bb_instructions /\ inst.inst_opcode = PHI ==>
  ?bb src. MEM bb raw.fn_blocks /\ tb.bb_label = bb.bb_label /\
    MEM src bb.bb_instructions /\ src.inst_opcode = PHI /\
    inst = (if MEM bb.bb_label (bb_succs rb)
            then cfgTransform$subst_label_inst cut r src else src)
Proof
  simp[fix_inline_phis_def, MEM_MAP] >> strip_tac >>
  rename1 `MEM bb raw.fn_blocks` >>
  Cases_on `MEM bb.bb_label (bb_succs rb)` >>
  gvs[MEM_MAP, AllCaseEqs(), cfgTransformPropsTheory.subst_label_inst_fields] >>
  metis_tac[]
QED

Theorem inline_cfg_raw_phi_call:
  oEL b caller.fn_blocks = SOME bb /\ tbb.bb_label = bb.bb_label /\
  raw = SND (inline_call_site p r n caller callee b i) /\
  ALL_DISTINCT (fn_labels raw) /\ MEM tbb raw.fn_blocks /\
  MEM inst tbb.bb_instructions /\ inst.inst_opcode = PHI ==>
  MEM inst bb.bb_instructions
Proof
  strip_tac >>
  drule inline_call_site_index_call >>
  disch_then (qspecl_then [`r`, `p`, `n`, `i`, `callee`] mp_tac) >>
  qmatch_goalsub_abbrev_tac `oEL _ _ = SOME trunc` >>
  simp[GSYM markerTheory.Abbrev_def] >> strip_tac >>
  `MEM trunc raw.fn_blocks /\ trunc.bb_label = bb.bb_label` by
    (simp[Abbr `trunc`] >> fs[oEL_THM] >> metis_tac[EL_MEM]) >>
  `tbb = trunc` by
    metis_tac[venomExecProofsTheory.MEM_lookup_block, fn_labels_def, SOME_11] >>
  gvs[Abbr `trunc`, MEM_APPEND] >> metis_tac[MEM_TAKE]
QED

Theorem inline_cfg_raw_phi_caller:
  oEL b caller.fn_blocks = SOME bb /\
  raw = SND (inline_call_site p r n caller callee b i) /\
  ALL_DISTINCT (fn_labels raw) /\ MEM tbb raw.fn_blocks /\
  MEM inst tbb.bb_instructions /\ inst.inst_opcode = PHI /\
  MEM tbb.bb_label (fn_labels caller) ==>
  ?ob. MEM ob caller.fn_blocks /\ ob.bb_label = tbb.bb_label /\
       MEM inst ob.bb_instructions
Proof
  strip_tac >> Cases_on `tbb.bb_label = bb.bb_label`
  >- (qexists `bb` >>
      `MEM bb caller.fn_blocks` by (fs[oEL_THM] >> metis_tac[EL_MEM]) >>
      simp[] >> irule inline_cfg_raw_phi_call >> metis_tac[]) >>
  `?ob. lookup_block tbb.bb_label caller.fn_blocks = SOME ob` by
    metis_tac[inline_cfg_find_label] >>
  drule_all inline_call_site_lookup_other >>
  disch_then (qspecl_then [`r`, `p`, `n`, `i`, `callee`] assume_tac) >>
  `lookup_block tbb.bb_label raw.fn_blocks = SOME tbb` by
    metis_tac[venomExecProofsTheory.MEM_lookup_block, fn_labels_def] >>
  gvs[] >> metis_tac[venomExecProofsTheory.lookup_block_label,
                     venomExecProofsTheory.lookup_block_MEM]
QED

Theorem inline_cfg_raw_phi_clone:
  oEL b caller.fn_blocks = SOME bb /\ tbb.bb_label = STRCAT p k /\
  raw = SND (inline_call_site p r n caller callee b i) /\
  ALL_DISTINCT (fn_labels raw) /\ MEM tbb raw.fn_blocks /\
  ~MEM (STRCAT p k) (fn_labels caller) /\ STRCAT p k <> r /\
  lookup_block k callee.fn_blocks = SOME cb /\
  MEM inst tbb.bb_instructions /\ inst.inst_opcode = PHI ==>
  ?ci. MEM ci cb.bb_instructions /\ ci.inst_opcode = PHI /\
    inst.inst_operands = (clone_instruction p (fn_labels callee) ci).inst_operands
Proof
  strip_tac >> drule_all inline_call_site_lookup_clone >>
  disch_then (qspecl_then [`n`, `i`] strip_assume_tac) >>
  `lookup_block (STRCAT p k) raw.fn_blocks = SOME tbb` by
    metis_tac[venomExecProofsTheory.MEM_lookup_block, fn_labels_def] >>
  `tbb = tb` by gvs[] >>
  qpat_x_assum `MAP inline_inst_fields _ = _` (mp_tac o GSYM) >>
  qmatch_goalsub_abbrev_tac `MAP inline_inst_fields ub.bb_instructions` >>
  strip_tac >>
  `MEM (inline_inst_fields inst) (MAP inline_inst_fields ub.bb_instructions)` by
    (simp[] >> fs[MEM_MAP] >> metis_tac[]) >>
  fs[MEM_MAP] >>
  rename1 `MEM ri ub.bb_instructions` >>
  `ri.inst_opcode = PHI /\ inst.inst_operands = ri.inst_operands` by
    gvs[inline_inst_fields_def] >>
  `MEM ri (clone_basic_block p (fn_labels callee) cb).bb_instructions` by
    (qpat_x_assum `Abbrev (ub = _)` (assume_tac o REWRITE_RULE[markerTheory.Abbrev_def]) >>
     `ri.inst_opcode <> ASSIGN /\ ri.inst_opcode <> JMP` by simp[] >>
     `MEM ub (FST (rewrite_inline_blocks
       (rotate_invoke_ops (EL i bb.bb_instructions).inst_operands)
       (EL i bb.bb_instructions).inst_outputs r
       [clone_basic_block p (fn_labels callee) cb] 0))` by
       simp[rewrite_inline_blocks_map] >>
     drule_all rewrite_inline_blocks_survivor >> simp[]) >>
  fs[clone_basic_block_def, MEM_MAP, clone_instruction_def] >>
  rename1 `MEM source cb.bb_instructions` >> qexists `source` >> gvs[]
QED

Theorem inline_invoke_suffix_nonphi:
  bb_well_formed bb /\ i < LENGTH bb.bb_instructions /\
  (EL i bb.bb_instructions).inst_opcode = INVOKE ==>
  EVERY (\inst. inst.inst_opcode <> PHI) (DROP (SUC i) bb.bb_instructions)
Proof
  simp[EVERY_EL, LENGTH_DROP, EL_DROP] >> rpt strip_tac >>
  `n + SUC i < LENGTH bb.bb_instructions` by decide_tac >>
  `(EL i bb.bb_instructions).inst_opcode <> PHI` by simp[] >>
  drule_all venomExecProofsTheory.phi_before_non_phi >> decide_tac
QED

Theorem inline_cfg_raw_phi_return:
  oEL b caller.fn_blocks = SOME bb /\ tbb.bb_label = r /\
  raw = SND (inline_call_site p r n caller callee b i) /\
  ALL_DISTINCT (fn_labels raw) /\ MEM tbb raw.fn_blocks /\
  ~MEM r (fn_labels caller) /\ bb_well_formed bb /\
  i < LENGTH bb.bb_instructions /\ (EL i bb.bb_instructions).inst_opcode = INVOKE /\
  MEM inst tbb.bb_instructions ==> inst.inst_opcode <> PHI
Proof
  strip_tac >> drule_all inline_call_site_lookup_return >>
  disch_then (qspecl_then [`p`, `n`, `i`, `callee`] assume_tac) >>
  `lookup_block r raw.fn_blocks = SOME tbb` by
    metis_tac[venomExecProofsTheory.MEM_lookup_block, fn_labels_def] >>
  `tbb.bb_instructions = DROP (SUC i) bb.bb_instructions` by
    (sg `tbb = <|bb_label := r; bb_instructions := DROP (SUC i) bb.bb_instructions|>`
     >- metis_tac[SOME_11] >>
     pop_assum (mp_tac o Q.AP_TERM `basic_block_bb_instructions`) >> simp[]) >>
  drule_all inline_invoke_suffix_nonphi >> gvs[EVERY_MEM]
QED

Definition inline_cfg_phi_origins_def:
  inline_cfg_phi_origins caller callee out cut r p <=>
    !bb inst. MEM bb out.fn_blocks /\ MEM inst bb.bb_instructions /\
      inst.inst_opcode = PHI ==>
      (?ob oi. MEM ob caller.fn_blocks /\ ob.bb_label = bb.bb_label /\
        MEM oi ob.bb_instructions /\ oi.inst_opcode = PHI /\
        phi_pairs inst.inst_operands =
          MAP (\(l,v). (if l = cut /\ fn_cfg_edge caller cut bb.bb_label
                        then r else l,v)) (phi_pairs oi.inst_operands)) \/
      (?cb ci. MEM cb callee.fn_blocks /\ STRCAT p cb.bb_label = bb.bb_label /\
        MEM ci cb.bb_instructions /\ ci.inst_opcode = PHI /\
        phi_pairs inst.inst_operands =
          MAP (\(l,v). (STRCAT p l, STRCAT p v)) (phi_pairs ci.inst_operands))
End

Theorem inline_cfg_phi_origins_splice:
  wf_function caller /\ wf_function callee /\ fn_inst_wf caller /\
  fn_inst_wf callee /\ inliner_phi_labels_closed callee /\
  oEL b caller.fn_blocks = SOME bb /\ i + 1 < LENGTH bb.bb_instructions /\
  (EL i bb.bb_instructions).inst_opcode = INVOKE /\
  ~MEM r (fn_labels caller) /\
  (!l. MEM l (fn_labels callee) ==> r <> STRCAT p l /\
         ~MEM (STRCAT p l) (fn_labels caller)) /\
  raw = SND (inline_call_site p r n caller callee b i) /\
  ALL_DISTINCT (fn_labels raw) /\
  out = fix_inline_phis bb.bb_label r
    <|bb_label := r; bb_instructions := DROP (SUC i) bb.bb_instructions|> raw ==>
  inline_cfg_phi_origins caller callee out bb.bb_label r p
Proof
  strip_tac >>
  `MEM bb caller.fn_blocks /\ b < LENGTH caller.fn_blocks /\ i < LENGTH bb.bb_instructions` by
    (fs[oEL_THM] >> metis_tac[EL_MEM, LESS_TRANS, LESS_ADD_NONZERO, DECIDE ``1n <> 0``]) >>
  `bb_well_formed bb /\ ALL_DISTINCT (fn_labels caller) /\ fn_succs_closed caller` by
    metis_tac[wf_function_def] >>
  `fn_labels raw = fn_labels caller ++ [r] ++ MAP (STRCAT p) (fn_labels callee)` by
    simp[inline_call_site_labels] >>
  `bb_succs <|bb_label := r; bb_instructions := DROP (SUC i) bb.bb_instructions|> =
   bb_succs bb` by (qspecl_then [`bb`, `i`, `r`] mp_tac inline_return_succs >> simp[ADD1]) >>
  qpat_x_assum `raw = _` (assume_tac o GSYM) >>
  simp[inline_cfg_phi_origins_def] >> rpt gen_tac >> strip_tac >>
  drule_all inline_cfg_fix_phi_origin >> strip_tac >>
  rename1 `outbb.bb_label = origbb.bb_label` >>
  rename1 `MEM src origbb.bb_instructions` >>
  qpat_x_assum `SND (inline_call_site _ _ _ _ _ _ _) = raw` (assume_tac o GSYM) >>
  `MEM origbb.bb_label (fn_labels raw)` by
    (pure_rewrite_tac[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  Cases_on `MEM origbb.bb_label (fn_labels caller)`
  >- (disj1_tac >> drule_all inline_cfg_raw_phi_caller >> strip_tac >>
      `phi_well_formed src.inst_operands` by
        (fs[fn_inst_wf_def] >> first_x_assum drule_all >> simp[inst_wf_def]) >>
      rename1 `MEM src ob.bb_instructions` >> qexistsl_tac [`ob`, `src`] >>
      `fn_cfg_edge caller bb.bb_label origbb.bb_label <=> MEM origbb.bb_label (bb_succs bb)` by
        metis_tac[cfgNormSupplySimTheory.fn_cfg_edge_member_label] >>
      Cases_on `MEM origbb.bb_label (bb_succs bb)` >>
      gvs[inline_cfg_phi_subst_pairs, MAP_ID, pairTheory.UNCURRY, ETA_AX] >>
      `(\(l:string,v:string). (l,v)) = (\x. x)` by
        (simp[FUN_EQ_THM] >> Cases >> simp[]) >> simp[]) >>
  Cases_on `origbb.bb_label = r` >- metis_tac[inline_cfg_raw_phi_return] >>
  `?k. MEM k (fn_labels callee) /\ origbb.bb_label = STRCAT p k` by
    (qpat_x_assum `MEM origbb.bb_label (fn_labels raw)` mp_tac >>
     qpat_x_assum `raw = _` kall_tac >> simp[MEM_MAP] >> metis_tac[]) >>
  `?cb. lookup_block k callee.fn_blocks = SOME cb` by metis_tac[inline_cfg_find_label] >>
  `~MEM (STRCAT p k) (fn_labels caller) /\ STRCAT p k <> r` by metis_tac[] >>
  drule_all inline_cfg_raw_phi_clone >> strip_tac >> disj2_tac >>
  rename1 `MEM ci cb.bb_instructions` >> qexistsl_tac [`cb`, `ci`] >>
  `MEM cb callee.fn_blocks /\ cb.bb_label = k` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM,
              venomExecProofsTheory.lookup_block_label] >>
  `MEM ci (fn_insts callee)` by
    metis_tac[fn_insts_def, MEM_fn_insts_blocks] >>
  `!l. MEM (Label l) ci.inst_operands ==> MEM l (fn_labels callee)` by
    metis_tac[inliner_phi_labels_closed_def] >>
  `inst_wf ci` by metis_tac[fmpStepStructuralTheory.fn_inst_wf_fn_insts, EVERY_MEM] >>
  `phi_well_formed ci.inst_operands` by
    (qpat_x_assum `inst_wf ci` mp_tac >>
     qpat_x_assum `ci.inst_opcode = PHI` (fn th => simp[inst_wf_def, th])) >>
  `~MEM origbb.bb_label (bb_succs bb)` by
    metis_tac[fn_succs_closed_def] >>
  gvs[inline_cfg_phi_clone_pairs]
QED

Theorem inline_cfg_first_phi:
  wf_function caller /\ out.fn_blocks <> [] /\
  fn_entry_label out = fn_entry_label caller /\ first_block_no_phi caller /\
  inline_cfg_namespace caller callee cut r p c_entry /\
  inline_cfg_phi_origins caller callee out cut r p ==>
  first_block_no_phi out
Proof
  strip_tac >> `caller.fn_blocks <> []` by metis_tac[wf_function_def, fn_has_entry_def] >>
  `MEM (HD out.fn_blocks) out.fn_blocks /\ MEM (HD caller.fn_blocks) caller.fn_blocks /\
   (HD out.fn_blocks).bb_label = (HD caller.fn_blocks).bb_label` by
    (Cases_on `out.fn_blocks` >> Cases_on `caller.fn_blocks` >>
     gvs[fn_entry_label_def, entry_block_def]) >>
  simp[first_block_no_phi_def, EVERY_MEM] >> rpt strip_tac >>
  qpat_x_assum `inline_cfg_phi_origins _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inline_cfg_phi_origins_def]) >>
  first_x_assum (drule_all_then strip_assume_tac)
  >- (`ob = HD caller.fn_blocks` by
        metis_tac[wf_function_def, fn_labels_def,
                  venomExecProofsTheory.MEM_lookup_block, SOME_11] >>
      gvs[first_block_no_phi_def, EVERY_MEM] >> metis_tac[]) >>
  fs[inline_cfg_namespace_def, fn_labels_def, MEM_MAP] >> metis_tac[]
QED

Theorem inline_cfg_first_preds:
  caller.fn_blocks <> [] /\ out.fn_blocks <> [] /\
  fn_entry_label out = fn_entry_label caller /\ first_block_no_preds caller /\
  inline_cfg_namespace caller callee cut r p c_entry /\
  inline_cfg_edges caller callee out cut r p c_entry exit ==>
  first_block_no_preds out
Proof
  strip_tac >>
  `(HD out.fn_blocks).bb_label = (HD caller.fn_blocks).bb_label` by
    gvs[fn_entry_label_def, entry_block_def, NULL_EQ] >>
  `MEM (HD caller.fn_blocks).bb_label (fn_labels caller)` by simp[inline_cfg_head_label] >>
  simp[first_block_no_preds_def, EVERY_MEM] >> rpt strip_tac >>
  `fn_cfg_edge out bb.bb_label (HD caller.fn_blocks).bb_label` by
    (simp[fn_cfg_edge_def] >> metis_tac[]) >>
  drule_all inline_cfg_into_caller >>
  disch_then (qspec_then `bb.bb_label` mp_tac) >>
  fs[first_block_no_preds_def, EVERY_MEM, fn_cfg_edge_def] >> metis_tac[]
QED

Theorem inline_cfg_caller_phi_cover:
  inline_cfg_namespace caller callee cut r p c_entry /\
  inline_cfg_edges caller callee out cut r p c_entry exit /\
  fn_phis_cover_preds caller /\ MEM ob caller.fn_blocks /\
  MEM oi ob.bb_instructions /\ oi.inst_opcode = PHI /\
  fn_cfg_edge out a ob.bb_label ==>
  ?v. MEM (a,v) (MAP (\(l,v). (if l = cut /\ fn_cfg_edge caller cut ob.bb_label
                                then r else l,v)) (phi_pairs oi.inst_operands))
Proof
  strip_tac >>
  `MEM ob.bb_label (fn_labels caller)` by
    (simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  drule_all inline_cfg_into_caller >> disch_then (qspec_then `a` mp_tac) >>
  simp[] >> strip_tac >>
  fs[fn_phis_cover_preds_def] >> first_x_assum (drule_all_then strip_assume_tac) >>
  simp[MEM_MAP, pairTheory.EXISTS_PROD] >> metis_tac[]
QED

Theorem inline_cfg_clone_phi_cover:
  inline_cfg_namespace caller callee cut r p c_entry /\
  inline_cfg_edges caller callee out cut r p c_entry exit /\
  wf_function callee /\ c_entry = (HD callee.fn_blocks).bb_label /\
  first_block_no_phi callee /\ fn_phis_cover_preds callee /\
  MEM cb callee.fn_blocks /\ MEM ci cb.bb_instructions /\ ci.inst_opcode = PHI /\
  fn_cfg_edge out a (STRCAT p cb.bb_label) ==>
  ?v. MEM (a,v) (MAP (\(l,v). (STRCAT p l, STRCAT p v)) (phi_pairs ci.inst_operands))
Proof
  strip_tac >>
  `MEM cb.bb_label (fn_labels callee)` by
    (simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  drule_all inline_cfg_into_clone >> disch_then (qspec_then `a` mp_tac) >>
  simp[] >> strip_tac
  >- (`callee.fn_blocks <> []` by (Cases_on `callee.fn_blocks` >> gvs[]) >>
      `MEM (HD callee.fn_blocks) callee.fn_blocks` by
        (Cases_on `callee.fn_blocks` >> gvs[]) >>
      `cb = HD callee.fn_blocks` by
        metis_tac[wf_function_def, fn_labels_def,
                  venomExecProofsTheory.MEM_lookup_block, SOME_11] >>
      gvs[first_block_no_phi_def, EVERY_MEM] >> metis_tac[]) >>
  fs[fn_phis_cover_preds_def] >> first_x_assum (drule_all_then strip_assume_tac) >>
  simp[MEM_MAP, pairTheory.EXISTS_PROD] >> metis_tac[]
QED

Theorem inline_cfg_phi_coverage:
  inline_cfg_namespace caller callee cut r p c_entry /\
  inline_cfg_edges caller callee out cut r p c_entry exit /\
  inline_cfg_phi_origins caller callee out cut r p /\
  wf_function callee /\ c_entry = (HD callee.fn_blocks).bb_label /\
  first_block_no_phi callee /\ fn_phis_cover_preds caller /\
  fn_phis_cover_preds callee ==>
  fn_phis_cover_preds out
Proof
  strip_tac >> simp[fn_phis_cover_preds_def] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `inline_cfg_phi_origins _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inline_cfg_phi_origins_def]) >>
  first_x_assum (drule_all_then strip_assume_tac)
  >- (qpat_x_assum `ob.bb_label = bb.bb_label` (assume_tac o GSYM) >>
      fs[] >> drule_all inline_cfg_caller_phi_cover >> simp[]) >>
  qpat_x_assum `STRCAT p cb.bb_label = bb.bb_label` (assume_tac o GSYM) >>
  qpat_x_assum `c_entry = _` SUBST_ALL_TAC >>
  fs[] >> metis_tac[inline_cfg_clone_phi_cover]
QED

Triviality inl_fresh_block_labels:
  inliner_site_fresh C ist /\ MEM fn (reachable_ctx C).ctx_functions ==>
  EVERY (\bb. ~isPREFIX "inl" bb.bb_label \/
    ?k. k < ist.is_inline_count /\ isPREFIX (inline_prefix k) bb.bb_label) fn.fn_blocks
Proof
  simp[inliner_site_fresh_def, fn_labels_def, EVERY_MAP, combinTheory.o_DEF,
       EVERY_MEM, MEM_MAP, Excl "isPREFIX", Excl "isPREFIX_def"] >> metis_tac[]
QED

Triviality inline_cfg_find_site_fresh:
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  wf_function caller /\ wf_function callee /\
  inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (out,ist') ==>
  oEL b caller.fn_blocks = SOME (EL b caller.fn_blocks) /\
  bb_well_formed (EL b caller.fn_blocks) /\
  i + 1 < LENGTH (EL b caller.fn_blocks).bb_instructions /\
  (EL i (EL b caller.fn_blocks).bb_instructions).inst_opcode = INVOKE /\
  out = fix_inline_phis (EL b caller.fn_blocks).bb_label
    (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
    <|bb_label := return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter;
      bb_instructions := DROP (SUC i) (EL b caller.fn_blocks).bb_instructions|>
    (SND (inline_call_site (inline_prefix ist.is_inline_count)
      (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
      ist.is_next_inst_id caller callee b i)) /\
  fn_entry_label out = fn_entry_label caller /\
  ~MEM (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
    (fn_labels caller) /\
  (!l. MEM l (fn_labels callee) ==>
       (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter) <>
       STRCAT (inline_prefix ist.is_inline_count) l /\
       ~MEM (STRCAT (inline_prefix ist.is_inline_count) l) (fn_labels caller)) /\
  fn_labels out = fn_labels caller ++
    [return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter] ++
    MAP (STRCAT (inline_prefix ist.is_inline_count)) (fn_labels callee) /\
  ALL_DISTINCT (fn_labels out) /\
  inline_cfg_edges caller callee out (EL b caller.fn_blocks).bb_label
    (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
    (inline_prefix ist.is_inline_count)
    (HD callee.fn_blocks).bb_label
    (\l. ?cb. lookup_block l callee.fn_blocks = SOME cb /\ inline_cfg_returns cb)
Proof
  strip_tac >>
  `EVERY (\bb. ~isPREFIX "inl" bb.bb_label \/
     ?k. k < ist.is_inline_count /\ isPREFIX (inline_prefix k) bb.bb_label) caller.fn_blocks /\
   EVERY (\bb. ~isPREFIX "inl" bb.bb_label \/
     ?k. k < ist.is_inline_count /\ isPREFIX (inline_prefix k) bb.bb_label) callee.fn_blocks` by
    metis_tac[inl_fresh_block_labels] >>
  drule_all inline_cfg_find_site >> simp[]
QED

Theorem inline_cfg_transport_indexed:
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (out,ist') ==>
  first_block_no_preds out /\ first_block_no_phi out /\ fn_phis_cover_preds out /\
  fn_entry_label out = fn_entry_label caller /\
  inline_cfg_namespace caller callee (EL b caller.fn_blocks).bb_label
    (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
    (inline_prefix ist.is_inline_count)
    (HD callee.fn_blocks).bb_label /\
  inline_cfg_edges caller callee out (EL b caller.fn_blocks).bb_label
    (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
    (inline_prefix ist.is_inline_count)
    (HD callee.fn_blocks).bb_label
    (\l. ?cb. lookup_block l callee.fn_blocks = SOME cb /\ inline_cfg_returns cb) /\
  inline_cfg_phi_origins caller callee out (EL b caller.fn_blocks).bb_label
    (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
    (inline_prefix ist.is_inline_count)
Proof
  strip_tac >>
  `o1_fn_shape (reachable_ctx C) caller /\ o1_fn_shape (reachable_ctx C) callee /\
   fn_phis_cover_preds caller /\ fn_phis_cover_preds callee` by
    (fs[inliner_shape_ok_def, o1_ctx_shape_def, EVERY_MEM] >> metis_tac[]) >>
  `inliner_phi_labels_closed callee` by metis_tac[inliner_input_phi_labels_closed] >>
  fs[o1_fn_shape_def, Excl "isPREFIX", Excl "isPREFIX_def"] >>
  drule_all inline_cfg_find_site_fresh >> simp[LET_THM] >> strip_tac >>
  qabbrev_tac `bb = EL b caller.fn_blocks` >>
  qabbrev_tac `p = inline_prefix ist.is_inline_count` >>
  qabbrev_tac `r = return_block_label p ist.is_label_counter` >>
  qabbrev_tac `ce = (HD callee.fn_blocks).bb_label` >>
  qabbrev_tac `raw = SND (inline_call_site p r ist.is_next_inst_id caller callee b i)` >>
  `ALL_DISTINCT (fn_labels raw)` by metis_tac[fix_inline_phis_structure] >>
  `caller.fn_blocks <> [] /\ callee.fn_blocks <> [] /\
   fn_succs_closed caller /\ fn_succs_closed callee` by
    metis_tac[wf_function_def, fn_has_entry_def] >>
  `out.fn_blocks <> []` by (drule_all inline_one_site_first_label >> simp[]) >>
  `MEM bb caller.fn_blocks` by (fs[oEL_THM] >> metis_tac[EL_MEM]) >>
  `inline_cfg_namespace caller callee bb.bb_label r p ce` by
    (simp[inline_cfg_namespace_def, Abbr `ce`, inline_cfg_head_label] >>
     simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  `inline_cfg_phi_origins caller callee out bb.bb_label r p` by
    (irule inline_cfg_phi_origins_splice >> metis_tac[markerTheory.Abbrev_def]) >>
  simp[] >>
  metis_tac[inline_cfg_first_preds, inline_cfg_first_phi, inline_cfg_phi_coverage,
            markerTheory.Abbrev_def]
QED

Theorem inline_one_site_cfg_transport:
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (out,ist') ==>
  ?b i. find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
    first_block_no_preds out /\ first_block_no_phi out /\ fn_phis_cover_preds out /\
    fn_entry_label out = fn_entry_label caller /\
    inline_cfg_namespace caller callee (EL b caller.fn_blocks).bb_label
      (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
      (inline_prefix ist.is_inline_count)
      (HD callee.fn_blocks).bb_label /\
    inline_cfg_edges caller callee out (EL b caller.fn_blocks).bb_label
      (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
      (inline_prefix ist.is_inline_count)
      (HD callee.fn_blocks).bb_label
      (\l. ?cb. lookup_block l callee.fn_blocks = SOME cb /\ inline_cfg_returns cb) /\
    inline_cfg_phi_origins caller callee out (EL b caller.fn_blocks).bb_label
      (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
      (inline_prefix ist.is_inline_count)
Proof
  strip_tac >> Cases_on `find_invoke_site callee.fn_name site caller.fn_blocks 0`
  >- gvs[inline_one_site_def] >>
  PairCases_on `x` >> simp[] >>
  drule_all inline_cfg_transport_indexed >> simp[]
QED

Definition inline_da_entry_path_def:
  inline_da_entry_path f path l <=>
    is_fn_path f path /\ path <> [] /\
    fn_entry_label f = SOME (HD path) /\ LAST path = l
End

Definition inline_da_local_def:
  inline_da_local bb k v <=>
    ?i. i < LENGTH bb.bb_instructions /\ i < k /\
        MEM v (EL i bb.bb_instructions).inst_outputs
End

Definition inline_da_past_def:
  inline_da_past f path v <=>
    ?bb. MEM bb f.fn_blocks /\ MEM bb.bb_label (FRONT path) /\
         inline_da_local bb (LENGTH bb.bb_instructions) v
End

Theorem inline_da_past_def_on_paths[local]:
  path <> [] ==>
  (inline_da_past f path v <=>
   ?k bb di. k < LENGTH path - 1 /\ MEM bb f.fn_blocks /\
             bb.bb_label = EL k path /\ MEM di bb.bb_instructions /\
             MEM v di.inst_outputs)
Proof
  strip_tac >>
  simp[inline_da_past_def, simplifyCfgDataflowTheory.mem_front_index, inline_da_local_def, MEM_EL] >>
  metis_tac[]
QED

val da_extract_path_tac =
  strip_tac >>
  qpat_x_assum `def_on_all_paths _ _ _ _` (mp_tac o REWRITE_RULE [def_on_all_paths_def]) >>
  disch_then (qspec_then `path` mp_tac) >>
  fs[inline_da_entry_path_def, inline_da_past_def_on_paths, inline_da_local_def];

Theorem inline_da_at_use[local]:
  def_on_all_paths f bb (SOME (EL k bb.bb_instructions)) v /\
  ALL_DISTINCT bb.bb_instructions /\ k < LENGTH bb.bb_instructions /\
  inline_da_entry_path f path bb.bb_label ==>
  inline_da_past f path v \/ inline_da_local bb k v
Proof
  da_extract_path_tac >>
  metis_tac[EL_ALL_DISTINCT_EL_EQ]
QED

Theorem inline_da_at_end[local]:
  def_on_all_paths f bb NONE v /\ inline_da_entry_path f path bb.bb_label ==>
  inline_da_past f path v \/ inline_da_local bb (LENGTH bb.bb_instructions) v
Proof
  da_extract_path_tac >>
  metis_tac[]
QED

val da_build_path_tac =
  strip_tac >> rw[def_on_all_paths_def] >>
  `inline_da_entry_path f path bb.bb_label` by simp[inline_da_entry_path_def] >>
  first_x_assum (drule_then strip_assume_tac)
  >- metis_tac[inline_da_past_def_on_paths];

Theorem inline_da_build_use[local]:
  k < LENGTH bb.bb_instructions /\
  (!path. inline_da_entry_path f path bb.bb_label ==>
          inline_da_past f path v \/ inline_da_local bb k v) ==>
  def_on_all_paths f bb (SOME (EL k bb.bb_instructions)) v
Proof
  da_build_path_tac >>
  disj2_tac >> fs[inline_da_local_def] >> metis_tac[]
QED

Theorem inline_da_build_end[local]:
  (!path. inline_da_entry_path f path bb.bb_label ==>
          inline_da_past f path v \/ inline_da_local bb (LENGTH bb.bb_instructions) v) ==>
  def_on_all_paths f bb NONE v
Proof
  da_build_path_tac >>
  fs[inline_da_local_def] >> metis_tac[]
QED

Definition inline_da_writes_def:
  inline_da_writes ins v <=> ?inst. MEM inst ins /\ MEM v inst.inst_outputs
End

Theorem inline_da_local_take[local]:
  k <= LENGTH bb.bb_instructions ==>
  (inline_da_local bb k v <=> inline_da_writes (TAKE k bb.bb_instructions) v)
Proof
  simp[inline_da_local_def, inline_da_writes_def, MEM_EL, LENGTH_TAKE_EQ] >>
  metis_tac[listTheory.EL_TAKE, LESS_LESS_EQ_TRANS]
QED

Theorem inline_da_local_at_past[local]:
  MEM bb f.fn_blocks /\ MEM bb.bb_label (FRONT path) /\ inline_da_local bb k v ==>
  inline_da_past f path v
Proof
  simp[inline_da_past_def, inline_da_local_def] >> metis_tac[]
QED

Theorem inline_da_writes_fields[local]:
  MAP inline_inst_fields is = MAP inline_inst_fields js ==>
  (inline_da_writes is v <=> inline_da_writes js v)
Proof
  qid_spec_tac `js` >> Induct_on `is` >> Cases_on `js` >>
  simp[inline_da_writes_def, GSYM PULL_EXISTS] >>
  fs[inline_inst_fields_def, inline_da_writes_def] >> metis_tac[]
QED

Theorem inline_da_distinct[local]:
  wf_function f /\ MEM bb f.fn_blocks ==> ALL_DISTINCT bb.bb_instructions
Proof
  rw[wf_function_def, fn_inst_ids_distinct_def] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
    (qpat_x_assum `ALL_DISTINCT (FLAT _)` mp_tac >>
     qspecl_then [`(\bb. MAP (\i. i.inst_id) bb.bb_instructions)`, `f.fn_blocks`, `bb`] mp_tac
       venomFnInstsProofsTheory.all_distinct_flat_map_member >> simp[]) >>
  metis_tac[ALL_DISTINCT_MAP]
QED

Theorem inline_da_source_use:
  wf_function f /\ fn_defs_reach_uses f /\ MEM bb f.fn_blocks /\
  k < LENGTH bb.bb_instructions /\
  (EL k bb.bb_instructions).inst_opcode <> PHI /\
  MEM (Var v) (EL k bb.bb_instructions).inst_operands /\
  inline_da_entry_path f path bb.bb_label ==>
  inline_da_past f path v \/ inline_da_local bb k v
Proof
  strip_tac >> irule inline_da_at_use >> simp[] >>
  conj_tac >- (irule inline_da_distinct >> simp[] >> metis_tac[]) >>
  fs[fn_defs_reach_uses_def] >> first_x_assum (qspecl_then [`bb`, `EL k bb.bb_instructions`] mp_tac) >>
  simp[EL_MEM]
QED

Theorem inline_da_source_phi[local]:
  fn_defs_reach_uses f /\ MEM dest f.fn_blocks /\
  MEM inst dest.bb_instructions /\ inst.inst_opcode = PHI /\
  MEM (src.bb_label,v) (phi_pairs inst.inst_operands) /\ MEM src f.fn_blocks /\
  fn_cfg_edge f src.bb_label dest.bb_label /\
  inline_da_entry_path f path src.bb_label ==>
  inline_da_past f path v \/ inline_da_local src (LENGTH src.bb_instructions) v
Proof
  strip_tac >> irule inline_da_at_end >> simp[] >>
  fs[fn_defs_reach_uses_def] >>
  first_x_assum (qspecl_then [`dest`, `inst`] mp_tac) >> simp[] >>
  disch_then (qspecl_then [`v`, `src`] mp_tac) >> simp[]
QED

Theorem inline_da_writes_append[local]:
  inline_da_writes (xs ++ ys) v <=> inline_da_writes xs v \/ inline_da_writes ys v
Proof
  simp[inline_da_writes_def, MEM_APPEND] >> metis_tac[]
QED

Theorem inline_da_clone_step_write[local]:
  src.inst_opcode <> RET /\ src.inst_opcode <> RETFMP /\ MEM v src.inst_outputs ==>
  inline_da_writes (FST (rewrite_inline_inst args outs ret
    (clone_instruction p labs src) k)) (STRCAT p v)
Proof
  strip_tac >> simp[rewrite_inline_inst_def, clone_instruction_def] >>
  rpt IF_CASES_TAC >> simp[inline_da_writes_def, MEM_MAP] >> metis_tac[]
QED

Theorem inline_da_clone_writes[local]:
  (!i. MEM i ins /\ (i.inst_opcode = RET \/ i.inst_opcode = RETFMP) ==>
       i.inst_outputs = []) /\
  inline_da_writes ins v ==>
  inline_da_writes (FST (rewrite_inline_insts args outs ret
    (MAP (clone_instruction p labs) ins) k)) (STRCAT p v)
Proof
  qid_spec_tac `k` >> Induct_on `ins`
  >- simp[inline_da_writes_def] >>
  simp[rewrite_inline_insts_def, pairTheory.UNCURRY, inline_da_writes_append] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `inline_da_writes (_ :: _) _` (mp_tac o REWRITE_RULE [inline_da_writes_def]) >>
  simp[] >> strip_tac
  >- (gvs[] >> disj1_tac >> irule inline_da_clone_step_write >> simp[] >>
      qpat_x_assum `!i. (_ \/ _) /\ _ ==> _` (qspec_then `h` mp_tac) >>
      simp[] >> metis_tac[MEM]) >>
  disj2_tac >> first_x_assum irule >> simp[inline_da_writes_def] >> metis_tac[]
QED

Theorem inline_da_clone_operand_var:
  MEM (Var v) (MAP (clone_operand p labs) ops) <=>
  ?s. v = STRCAT p s /\ MEM (Var s) ops
Proof
  rw[MEM_MAP, EQ_IMP_THM]
  >- (rename1 `clone_operand p labs a` >> Cases_on `a` >>
      gvs[clone_operand_def, AllCaseEqs()] >> metis_tac[]) >>
  qexists_tac `Var s` >> simp[clone_operand_def]
QED

Theorem inline_da_clone_step_use[local]:
  MEM inst (FST (rewrite_inline_inst args outs ret (clone_instruction p labs src) k)) /\
  inst.inst_opcode <> PHI /\ MEM (Var v) inst.inst_operands ==>
  (is_param_opcode src.inst_opcode /\ MEM (Var v) args) \/
  (src.inst_opcode <> PHI /\
   ?s. v = STRCAT p s /\ MEM (Var s) src.inst_operands)
Proof
  strip_tac >> Cases_on `is_param_opcode src.inst_opcode`
  >- (Cases_on `k < LENGTH args`
      >- (gvs[rewrite_inline_inst_def, clone_instruction_def] >> metis_tac[EL_MEM]) >>
      gvs[rewrite_inline_inst_def, clone_instruction_def, inline_da_clone_operand_var]) >>
  Cases_on `src.inst_opcode = RET \/ src.inst_opcode = RETFMP`
  >- (gvs[rewrite_inline_inst_def, clone_instruction_def, MEM_APPEND,
          indexedListsTheory.MEM_MAPi] >>
      `MEM (Var v) (MAP (clone_operand p labs) src.inst_operands)` suffices_by
        simp[inline_da_clone_operand_var] >>
      imp_res_tac EL_MEM >> fs[MEM_FILTER] >> metis_tac[MEM_TAKE]) >>
  gvs[rewrite_inline_inst_def, clone_instruction_def, inline_da_clone_operand_var]
QED

Theorem inline_da_return_step_writes[local]:
  (src.inst_opcode = RET \/ src.inst_opcode = RETFMP) /\
  raw_return_user_arity src = SOME (LENGTH outs) /\
  EVERY (\op. ~is_label_op op) src.inst_operands /\ MEM v outs ==>
  inline_da_writes (FST (rewrite_inline_inst args outs ret (clone_instruction p labs src) k)) v
Proof
  strip_tac >>
  qabbrev_tac `rops = MAP (clone_operand p labs) src.inst_operands` >>
  `EVERY (\op. ~is_label_op op) rops` by
    (fs[Abbr `rops`, EVERY_MEM, MEM_MAP] >>
     rpt strip_tac >> rename1 `MEM a src.inst_operands` >> Cases_on `a` >>
     gvs[clone_operand_def, is_label_op_def, AllCaseEqs()] >>
     qpat_x_assum `!op. _` (qspec_then `Label s` mp_tac) >> simp[is_label_op_def]) >>
  `LENGTH rops - 1 = LENGTH outs` by
    gvs[Abbr `rops`, raw_return_user_arity_def, AllCaseEqs()] >>
  `FILTER (\op. ~is_label_op op) (TAKE (LENGTH outs) rops) =
   TAKE (LENGTH outs) rops` by simp[FILTER_EQ_ID, EVERY_TAKE] >>
  fs[MEM_EL] >>
  fs[rewrite_inline_inst_def, clone_instruction_def, is_param_opcode_def] >>
  qpat_x_assum `Abbrev (rops = _)` (SUBST1_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  simp[inline_da_writes_def, MEM_APPEND, indexedListsTheory.MEM_MAPi, LENGTH_TAKE_EQ] >>
  rename1 `v = EL n outs` >>
  qexists_tac `<|inst_id := 0; inst_opcode := ASSIGN;
    inst_operands := [EL n (TAKE (LENGTH rops - 1) rops)]; inst_outputs := [EL n outs]|>` >>
  simp[FILTER_EQ_ID, EVERY_TAKE, LENGTH_TAKE_EQ] >>
  disj1_tac >> qexists_tac `n` >> simp[] >> decide_tac
QED

(* The rewritten prefix of each old instruction is wholly before its
   replacement, including when a return is expanded to many instructions. *)

Theorem inline_da_rewrite_cut[local]:
  !ins k j. j < LENGTH (FST (rewrite_inline_insts args outs ret ins k)) ==>
  ?pre src post.
    ins = pre ++ src::post /\
    LENGTH (FST (rewrite_inline_insts args outs ret pre k)) <= j /\
    MEM (EL j (FST (rewrite_inline_insts args outs ret ins k)))
      (FST (rewrite_inline_inst args outs ret src
        (SND (rewrite_inline_insts args outs ret pre k))))
Proof
  Induct >- simp[rewrite_inline_insts_def] >>
  rpt gen_tac >>
  simp[Once rewrite_inline_insts_def, pairTheory.UNCURRY] >>
  qabbrev_tac `w = rewrite_inline_inst args outs ret h k` >>
  qabbrev_tac `tail = FST (rewrite_inline_insts args outs ret ins (SND w))` >>
  simp[EL_APPEND_EQN] >> strip_tac >>
  Cases_on `j < LENGTH (FST w)`
  >- (qexistsl_tac [`[]`,`h`,`ins`] >>
      simp[rewrite_inline_insts_def, pairTheory.UNCURRY, EL_APPEND_EQN, EL_MEM]) >>
  `j - LENGTH (FST w) < LENGTH tail` by decide_tac >>
  first_x_assum (qspecl_then [`SND w`,`j - LENGTH (FST w)`] mp_tac) >>
  simp[GSYM markerTheory.Abbrev_def] >>
  strip_tac >> qexistsl_tac [`h::pre`,`src`,`post`] >>
  simp[rewrite_inline_insts_def, pairTheory.UNCURRY, EL_APPEND_EQN] >>
  gvs[Abbr `tail`] >> decide_tac
QED

Theorem inline_da_take_append_writes[local]:
  inline_da_writes pre v /\ LENGTH pre <= k /\ k <= LENGTH (pre ++ rest) ==>
  inline_da_writes (TAKE k (pre ++ rest)) v
Proof
  simp[rich_listTheory.TAKE_APPEND, TAKE_LENGTH_TOO_LONG, inline_da_writes_append]
QED

Theorem inline_da_call_args[local]:
  MEM (Var v) (rotate_invoke_ops ops) ==> MEM (Var v) ops
Proof
  Cases_on `ops` >> simp[rotate_invoke_ops_def, MEM_APPEND]
QED

Theorem inline_da_map_fields_at[local]:
  MAP inline_inst_fields bb.bb_instructions = MAP inline_inst_fields ins /\
  j < LENGTH bb.bb_instructions ==>
  j < LENGTH ins /\
  (EL j bb.bb_instructions).inst_opcode = (EL j ins).inst_opcode /\
  (EL j bb.bb_instructions).inst_operands = (EL j ins).inst_operands
Proof
  strip_tac >>
  `LENGTH bb.bb_instructions = LENGTH ins` by metis_tac[LENGTH_MAP] >>
  `inline_inst_fields (EL j bb.bb_instructions) = inline_inst_fields (EL j ins)` by
    (qpat_x_assum `MAP _ _ = MAP _ _` (mp_tac o REWRITE_RULE [LIST_EQ_REWRITE]) >>
     simp[EL_MAP] >> metis_tac[EL_MAP, LENGTH_MAP]) >>
  fs[inline_inst_fields_def]
QED

Theorem inline_da_src_returns_no_outputs[local]:
  fn_inst_wf f /\ MEM bb f.fn_blocks /\ MEM inst bb.bb_instructions /\
  (inst.inst_opcode = RET \/ inst.inst_opcode = RETFMP) ==>
  inst.inst_outputs = []
Proof
  strip_tac >> fs[fn_inst_wf_def] >> first_x_assum drule >>
  disch_then drule >> simp[inst_wf_def]
QED

Theorem inline_da_clone_prefix[local]:
  fn_inst_wf f /\ MEM bb f.fn_blocks /\
  bb.bb_instructions = pre ++ post /\
  MAP inline_inst_fields tb.bb_instructions =
    MAP inline_inst_fields (FST (rewrite_inline_insts args outs ret
      (MAP (clone_instruction p (fn_labels f)) bb.bb_instructions) 0)) /\
  LENGTH (FST (rewrite_inline_insts args outs ret
      (MAP (clone_instruction p (fn_labels f)) pre) 0)) <= j /\
  j <= LENGTH tb.bb_instructions /\
  inline_da_local bb (LENGTH pre) v ==>
  inline_da_local tb j (STRCAT p v)
Proof
  strip_tac >>
  qpat_x_assum `inline_da_local bb _ v` mp_tac >>
  simp[inline_da_local_take, TAKE_APPEND1] >> strip_tac >>
  qabbrev_tac `clpre = MAP (clone_instruction p (fn_labels f)) pre` >>
  qabbrev_tac `lpre = FST (rewrite_inline_insts args outs ret clpre 0)` >>
  `inline_da_writes lpre (STRCAT p v)` by
    (simp[Abbr `lpre`, Abbr `clpre`] >> irule inline_da_clone_writes >>
     simp[] >> metis_tac[inline_da_src_returns_no_outputs, MEM_APPEND, MEM]) >>
  qpat_x_assum `MAP inline_inst_fields tb.bb_instructions = _` mp_tac >>
  simp[Once rewrite_inline_insts_append, MAP_APPEND] >>
  pure_once_rewrite_tac[GSYM MAP_APPEND] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `lpre ++ rest` >>
  `LENGTH tb.bb_instructions = LENGTH (lpre ++ rest)` by metis_tac[LENGTH_MAP] >>
  irule (iffRL inline_da_writes_fields) >>
  qexists_tac `TAKE j (lpre ++ rest)` >> conj_tac >- simp[MAP_TAKE] >>
  irule inline_da_take_append_writes >> metis_tac[]
QED

(* An input obligation at an instruction or at a PHI predecessor.  In
   particular, reaching an ordinary instruction does not make its own writes
   available. *)

Definition inline_da_source_point_def:
  inline_da_source_point f b k v <=>
    MEM b f.fn_blocks /\
    (k < LENGTH b.bb_instructions /\
       (EL k b.bb_instructions).inst_opcode <> PHI /\
       MEM (Var v) (EL k b.bb_instructions).inst_operands \/
     k = LENGTH b.bb_instructions /\
       ?dest inst. MEM dest f.fn_blocks /\ MEM inst dest.bb_instructions /\
         inst.inst_opcode = PHI /\
         MEM (b.bb_label,v) (phi_pairs inst.inst_operands) /\
         fn_cfg_edge f b.bb_label dest.bb_label)
End

(* Occurrence-based projection.  The two write clauses are independent of
   whether the source has definite assignment: they range over all earlier
   blocks and all definitions in the source cut.  A projected source cut may
   land before the output endpoint, e.g. at the call's original prefix when
   the use is a binding in the clone. *)

Definition inline_da_cut_projection_def:
  inline_da_cut_projection f g ren b k tb j q path <=>
    inline_da_entry_path f q b.bb_label /\
    (!prev x. MEM prev f.fn_blocks /\ MEM prev.bb_label (FRONT q) /\
      inline_da_local prev (LENGTH prev.bb_instructions) x ==>
      inline_da_past g path (ren x)) /\
    (!x. inline_da_local b k x ==>
      inline_da_past g path (ren x) \/ inline_da_local tb j (ren x))
End

Theorem inline_da_project_source[local]:
  wf_function f /\ fn_defs_reach_uses f /\ inline_da_source_point f b k v /\
  inline_da_cut_projection f g ren b k tb j q path ==>
  inline_da_past g path (ren v) \/ inline_da_local tb j (ren v)
Proof
  strip_tac >> fs[inline_da_source_point_def, inline_da_cut_projection_def] >>
  `inline_da_past f q v \/ inline_da_local b k v` by
    metis_tac[inline_da_source_use, inline_da_source_phi] >>
  fs[inline_da_past_def] >> metis_tac[]
QED

Definition inline_da_target_point_def:
  inline_da_target_point g tb j v <=>
    inline_da_source_point g tb j v
End

(* The caller route covers a retained use, a repaired PHI edge, or a caller
   argument at a clone binding; the callee route covers retained clone
   instructions, clone PHIs, and the reads in synthesized return writes. *)

Theorem inline_splice_defs_from_paths:
  wf_function caller /\ wf_function callee /\
  fn_defs_reach_uses caller /\ fn_defs_reach_uses callee /\
  (!tb j v path. inline_da_target_point caller' tb j v /\
      inline_da_entry_path caller' path tb.bb_label ==>
      (?b k q. inline_da_source_point caller b k v /\
        inline_da_cut_projection caller caller' I b k tb j q path) \/
      (?b k q x. v = STRCAT p x /\ inline_da_source_point callee b k x /\
        inline_da_cut_projection callee caller' (STRCAT p) b k tb j q path)) ==>
  fn_defs_reach_uses caller'
Proof
  strip_tac >> rw[fn_defs_reach_uses_def] >>
  rename1 `MEM inst tb.bb_instructions` >>
  Cases_on `inst.inst_opcode = PHI` >> fs[] >> rpt strip_tac
  >- (irule inline_da_build_end >> rpt strip_tac >>
      `inline_da_target_point caller' pred_bb (LENGTH pred_bb.bb_instructions) v` by
        (simp[inline_da_target_point_def, inline_da_source_point_def] >> metis_tac[]) >>
      metis_tac[inline_da_project_source, combinTheory.I_THM]) >>
  qpat_x_assum `MEM inst tb.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  gvs[] >> irule inline_da_build_use >> simp[] >> rpt strip_tac >>
  `inline_da_target_point caller' tb n v` by
    simp[inline_da_target_point_def, inline_da_source_point_def] >>
  metis_tac[inline_da_project_source, combinTheory.I_THM]
QED

Definition inline_da_clone_layout_def:
  inline_da_clone_layout p labs args outs ret bb tb <=>
    tb.bb_label = STRCAT p bb.bb_label /\
    MAP inline_inst_fields tb.bb_instructions =
      MAP inline_inst_fields (FST (rewrite_inline_insts args outs ret
        (MAP (clone_instruction p labs) bb.bb_instructions) 0))
End

Theorem inline_da_clone_ordinary_origin:
  inline_da_clone_layout p labs args outs ret bb tb /\
  j < LENGTH tb.bb_instructions /\
  (EL j tb.bb_instructions).inst_opcode <> PHI /\
  MEM (Var v) (EL j tb.bb_instructions).inst_operands ==>
  MEM (Var v) args \/
  ?pre src post x. bb.bb_instructions = pre ++ src::post /\
    LENGTH (FST (rewrite_inline_insts args outs ret
      (MAP (clone_instruction p labs) pre) 0)) <= j /\
    src.inst_opcode <> PHI /\ v = STRCAT p x /\ MEM (Var x) src.inst_operands
Proof
  strip_tac >> fs[inline_da_clone_layout_def] >>
  drule_all inline_da_map_fields_at >> strip_tac >>
  qmatch_asmsub_abbrev_tac `LENGTH (FST (rewrite_inline_insts args outs ret xs 0))` >>
  drule inline_da_rewrite_cut >> strip_tac >>
  qpat_x_assum `Abbrev (xs = _)` (mp_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  simp[] >> strip_tac >>
  `?prefix i suffix. bb.bb_instructions = prefix ++ i::suffix /\
    pre = MAP (clone_instruction p labs) prefix /\
    src = clone_instruction p labs i /\ post = MAP (clone_instruction p labs) suffix` by
    (qpat_x_assum `_ = MAP (clone_instruction _ _) _` (mp_tac o SYM) >>
     rewrite_tac[MAP_EQ_APPEND] >> strip_tac >>
     qpat_x_assum `_ ++ [_] = MAP (clone_instruction _ _) _`
       (mp_tac o REWRITE_RULE [MAP_EQ_APPEND, MAP_EQ_CONS] o SYM) >>
     simp[] >> strip_tac >> gvs[APPEND_ASSOC] >> metis_tac[]) >>
  qpat_x_assum `pre = MAP (clone_instruction _ _) _` SUBST_ALL_TAC >>
  qpat_x_assum `src = clone_instruction _ _ _` SUBST_ALL_TAC >>
  `((EL j (FST (rewrite_inline_insts args outs ret xs 0))).inst_opcode <> PHI) /\
   MEM (Var v) (EL j (FST (rewrite_inline_insts args outs ret xs 0))).inst_operands` by
    metis_tac[] >>
  fs[] >> drule_all inline_da_clone_step_use >> strip_tac >- simp[] >>
  disj2_tac >> qexistsl_tac [`prefix`, `i`, `suffix`, `s`] >> simp[]
QED

Theorem inline_da_clone_exit_writes:
  inline_da_clone_layout p labs args outs ret bb tb /\
  MEM inst bb.bb_instructions /\
  (inst.inst_opcode = RET \/ inst.inst_opcode = RETFMP) /\
  raw_return_user_arity inst = SOME (LENGTH outs) /\
  EVERY (\op. ~is_label_op op) inst.inst_operands /\ MEM v outs ==>
  inline_da_local tb (LENGTH tb.bb_instructions) v
Proof
  strip_tac >> fs[inline_da_clone_layout_def] >>
  qpat_x_assum `MEM inst bb.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_SPLIT]) >>
  simp[inline_da_local_take] >>
  irule (iffRL inline_da_writes_fields) >>
  qexists_tac `FST (rewrite_inline_insts args outs ret
     (MAP (clone_instruction p labs) bb.bb_instructions) 0)` >> simp[] >>
  qpat_x_assum `bb.bb_instructions = _` SUBST1_TAC >>
  pure_rewrite_tac[MAP_APPEND, MAP, GSYM APPEND_ASSOC] >>
  simp[rewrite_inline_insts_append, rewrite_inline_insts_def, pairTheory.UNCURRY,
       inline_da_writes_append] >>
  metis_tac[inline_da_return_step_writes]
QED

Theorem site_operand_names[local]:
  EVERY P (FLAT (MAP (\op. case op of Var v => [v] | _ => []) ops)) <=>
  EVERY (\op. case op of Var v => P v | _ => T) ops
Proof
  Induct_on `ops` >> simp[] >> Cases_on `h` >> simp[]
QED

Theorem site_names_fields[local]:
  EVERY P (fn_labels fn ++ FLAT (MAP (\inst.
    inst.inst_outputs ++ FLAT (MAP (\op. case op of Var v => [v] | _ => [])
      inst.inst_operands)) (fn_insts fn))) <=>
  EVERY (\bb. P bb.bb_label) fn.fn_blocks /\
  EVERY (inst_vars_in P) (fn_insts fn)
Proof
  simp[fn_labels_def, EVERY_APPEND, EVERY_FLAT, EVERY_MAP,
       combinTheory.o_DEF, site_operand_names] >>
  simp[GSYM inst_vars_in_operands, SF ETA_ss]
QED

Theorem site_fresh_fields[local]:
  inliner_site_fresh C ist <=>
  EVERY (\id. id < ist.is_next_inst_id)
    (FLAT (MAP fn_ir_inst_ids C.ctx_functions)) /\
  EVERY (\fn.
    EVERY (\bb. ~isPREFIX "inl" bb.bb_label \/
      ?k. k < ist.is_inline_count /\ isPREFIX (inline_prefix k) bb.bb_label)
      fn.fn_blocks /\
    EVERY (inst_vars_in (\v. ~isPREFIX "inl" v \/
      ?k. k < ist.is_inline_count /\ isPREFIX (inline_prefix k) v))
      (fn_insts fn)) (reachable_ctx C).ctx_functions
Proof
  simp[inliner_site_fresh_def, site_names_fields, fn_labels_def, fn_all_vars_in, EVERY_MAP,
       Excl "isPREFIX", Excl "isPREFIX_def"]
QED

Theorem site_return_arity_at:
  inliner_shape_ok_at shape C /\ MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  MEM call (fn_insts caller) /\ call.inst_opcode = INVOKE /\
  call.inst_operands = Label callee.fn_name::args /\
  MEM r (fn_insts callee) /\ (r.inst_opcode = RET \/ r.inst_opcode = RETFMP) ==>
  raw_return_user_arity r = SOME (LENGTH call.inst_outputs)
Proof
  strip_tac >>
  `MEM r (fn_return_insts callee)` by
    fs[fn_return_insts_def, fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat,
       MEM_FILTER, is_raw_return_opcode_def] >>
  Cases_on `shape` >> fs[inliner_shape_ok_at_def, inliner_shape_ok_def, EVERY_MEM] >> metis_tac[]
QED

Theorem site_return_arity[local]:
  inliner_shape_ok C /\ MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  MEM call (fn_insts caller) /\ call.inst_opcode = INVOKE /\
  call.inst_operands = Label callee.fn_name::args /\
  MEM r (fn_insts callee) /\ (r.inst_opcode = RET \/ r.inst_opcode = RETFMP) ==>
  raw_return_user_arity r = SOME (LENGTH call.inst_outputs)
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] site_return_arity_at))
QED

Theorem inline_one_site_vars_in_context[local]:
  inliner_shape_ok C /\ MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site_id ist = SOME (caller',ist') /\
  EVERY (inst_vars_in P) (fn_insts caller) /\
  (!v. P (STRCAT (inline_prefix ist.is_inline_count) v)) ==>
  EVERY (inst_vars_in P) (fn_insts caller')
Proof
  strip_tac >>
  Cases_on `find_invoke_site callee.fn_name site_id caller.fn_blocks 0`
  >- gvs[inline_one_site_def] >>
  PairCases_on `x` >>
  drule find_invoke_site_indices >>
  simp[] >> rpt strip_tac >>
  rename1 `find_invoke_site _ _ _ 0 = SOME (b,i)` >>
  `MEM (EL i (EL b caller.fn_blocks).bb_instructions) (fn_insts caller)` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[EL_MEM]) >>
  `EVERY (inst_vars_in P)
    (fn_insts (SND (inline_call_site (inline_prefix ist.is_inline_count)
      (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
      ist.is_next_inst_id caller callee b i)))` by
    (irule inline_call_site_vars_in >> simp[oEL_THM] >> rpt strip_tac >>
     irule site_return_arity >> metis_tac[]) >>
  qpat_x_assum `inline_one_site _ _ _ _ = _` mp_tac >>
  simp[inline_one_site_def, pairTheory.UNCURRY] >> CASE_TAC >>
  simp[] >> metis_tac[fix_inline_phis_vars_in]
QED

Theorem site_vars_bound_mono[local]:
  n <= m /\ EVERY (inst_vars_in (\v. ~isPREFIX "inl" v \/
    ?k. k < n /\ isPREFIX (inline_prefix k) v)) insts ==>
  EVERY (inst_vars_in (\v. ~isPREFIX "inl" v \/
    ?k. k < m /\ isPREFIX (inline_prefix k) v)) insts
Proof
  simp[EVERY_MEM, inst_vars_in_def, Excl "isPREFIX", Excl "isPREFIX_def"] >>
  metis_tac[inline_label_bound_mono]
QED

Theorem site_changed_function_structure[local]:
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site_id ist = SOME (caller',ist') ==>
  wf_function caller' /\
  EVERY (\bb. ~isPREFIX "inl" bb.bb_label \/
     ?k. k < ist'.is_inline_count /\ isPREFIX (inline_prefix k) bb.bb_label)
     caller'.fn_blocks /\
  EVERY (inst_vars_in (\v. ~isPREFIX "inl" v \/
    ?k. k < ist'.is_inline_count /\ isPREFIX (inline_prefix k) v))
    (fn_insts caller')
Proof
  strip_tac >>
  `MEM caller C.ctx_functions /\ MEM callee C.ctx_functions` by
    fs[reachable_ctx_def, MEM_FILTER] >>
  `wf_function caller /\ wf_function callee` by
    fs[inliner_shape_ok_def, EVERY_MEM] >>
  drule_at (Pat `inline_one_site _ _ _ _ = _`) inline_one_site_structure >>
  (impl_tac >-
    (fs[site_fresh_fields, EVERY_FLAT, EVERY_MAP, combinTheory.o_DEF,
        EVERY_MEM, Excl "isPREFIX", Excl "isPREFIX_def"] >> metis_tac[])) >>
  strip_tac >>
  simp[Excl "isPREFIX", Excl "isPREFIX_def"] >>
  irule inline_one_site_vars_in_context >>
  goal_assum (drule_at (Pat `inline_one_site _ _ _ _ = _`)) >>
  qexists_tac `C` >>
  drule inline_one_site_counter >> strip_tac >>
  simp[inline_label_bound_clone, Excl "isPREFIX", Excl "isPREFIX_def"] >>
  irule site_vars_bound_mono >>
  qexists_tac `ist.is_inline_count` >>
  fs[site_fresh_fields, EVERY_MEM, Excl "isPREFIX", Excl "isPREFIX_def"] >>
  metis_tac[]
QED

(* IDs are bounded over the entire function list, but label and variable
   bounds are only needed on the reachable projection. *)
Theorem inline_at_site_structure_fresh:
  inline_at_site reach callee site_id C.ctx_functions ist = (fns,ist') /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  inliner_shape_ok C /\ inliner_site_fresh C ist ==>
  ctx_inst_ids_distinct (C with ctx_functions := fns) /\
  EVERY wf_function fns /\
  ALL_DISTINCT (MAP (\fn. fn.fn_name) fns) /\
  inliner_site_fresh (C with ctx_functions := fns) ist'
Proof
  strip_tac >>
  `EVERY (\id. id < ist'.is_next_inst_id) (FLAT (MAP fn_ir_inst_ids fns)) /\
   ctx_inst_ids_distinct (C with ctx_functions := fns)` by
    (drule_at (Pat `inline_at_site _ _ _ _ _ = _`) inline_at_site_ids >>
     disch_then (qspec_then `[]` mp_tac) >>
     fs[site_fresh_fields, o1FnScheduleDecompHelpersTheory.ctx_inst_ids_distinct_ir_ids, inliner_shape_ok_def,
        Excl "isPREFIX", Excl "isPREFIX_def"]) >>
  `ALL_DISTINCT (MAP (\fn. fn.fn_name) fns)` by
    (drule inline_at_site_fn_names >> fs[inliner_shape_ok_def]) >>
  simp[site_fresh_fields, Excl "isPREFIX", Excl "isPREFIX_def"] >>
  drule inline_at_site_split >> strip_tac
  >- gvs[inliner_shape_ok_def, site_fresh_fields,
         Excl "isPREFIX", Excl "isPREFIX_def"] >>
  `MEM caller (reachable_ctx C).ctx_functions` by
    (fs[reachable_ctx_def, MEM_FILTER, MEM_APPEND, EVERY_MEM] >> metis_tac[]) >>
  drule_all site_changed_function_structure >> strip_tac >>
  conj_tac >- fs[inliner_shape_ok_def, EVERY_APPEND] >>
  CONV_TAC (REWR_CONV EVERY_MEM) >> qx_gen_tac `fn` >> strip_tac >>
  Cases_on `fn = caller'`
  >- gvs[Excl "isPREFIX", Excl "isPREFIX_def"] >>
  qpat_x_assum `MEM fn (reachable_ctx (C with ctx_functions := fns)).ctx_functions`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [reachable_ctx_def, MEM_FILTER]) >>
  `fcg_is_reachable (fcg_analyze C) fn.fn_name` by
    metis_tac[inline_at_site_reachable_name] >>
  `MEM fn (reachable_ctx C).ctx_functions` by
    (simp[reachable_ctx_def, MEM_FILTER, MEM_APPEND] >>
     qpat_x_assum `MEM fn fns` mp_tac >> simp[MEM_APPEND] >> metis_tac[]) >>
  `ist.is_inline_count <= ist'.is_inline_count` by
    (drule inline_one_site_counter >> simp[]) >>
  qpat_x_assum `inliner_site_fresh C ist`
    (strip_assume_tac o REWRITE_RULE [site_fresh_fields]) >>
  qpat_x_assum `EVERY _ (reachable_ctx C).ctx_functions`
    (qspec_then `fn` mp_tac o REWRITE_RULE [Once EVERY_MEM]) >>
  simp[Excl "isPREFIX", Excl "isPREFIX_def"] >> strip_tac >>
  conj_tac >- metis_tac[inline_blocks_bound_mono] >>
  metis_tac[site_vars_bound_mono]
QED

Theorem inline_param_layout_filter[local]:
  param_layout_ok fn /\ (!i. P i ==> is_param_opcode i.inst_opcode) ==>
  FILTER P (fn_insts fn) = FILTER P (fn_entry_insts fn)
Proof
  Cases_on `fn.fn_blocks` >> simp[param_layout_ok_def] >>
  rename1 `fn.fn_blocks = entry::rest` >> strip_tac >>
  `EVERY (\i. ~P i) (fn_insts_blocks rest)` by
    (fs[no_param_insts_def, EVERY_MEM, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  simp[fn_insts_def, fn_insts_blocks_def, fn_entry_insts_def, entry_block_def,
       FILTER_APPEND_DISTRIB, FILTER_EQ_NIL]
QED

Theorem inline_one_site_signatures:
  inline_one_site caller callee site ist = SOME (caller',ist') /\
  inliner_shape_ok C /\ MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions ==>
  param_layout_ok caller' /\
  FILTER (\x. is_param_opcode x.inst_opcode) (fn_entry_insts caller') =
  FILTER (\x. is_param_opcode x.inst_opcode) (fn_entry_insts caller) /\
  fn_retpc_param caller' = fn_retpc_param caller /\
  FILTER (\i. i.inst_opcode = PARAM) (fn_insts caller') =
  FILTER (\i. i.inst_opcode = PARAM) (fn_insts caller) /\
  (!i. MEM i (fn_return_insts caller') ==> MEM i (fn_return_insts caller))
Proof
  strip_tac >>
  `param_layout_ok caller /\ param_layout_ok callee /\ no_dret caller /\ no_dret callee` by
    (fs[inliner_shape_ok_def, o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >> metis_tac[]) >>
  `!call args. MEM call (fn_insts caller) /\ call.inst_id = site /\ call.inst_opcode = INVOKE /\
    call.inst_operands = Label callee.fn_name::args ==>
    LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) <= LENGTH (rotate_invoke_ops call.inst_operands)` by
    (rpt strip_tac >> fs[inliner_shape_ok_def] >> metis_tac[LESS_EQ_REFL]) >>
  drule_all inline_one_site_param_layout >> strip_tac >>
  `!xs. FILTER (\i. i.inst_opcode = PARAM)
     (FILTER (\i. is_param_opcode i.inst_opcode) xs) = FILTER (\i. i.inst_opcode = PARAM) xs` by
    (Induct >> simp[] >> rw[is_param_opcode_def] >> gvs[is_param_opcode_def]) >>
  `!fn. param_layout_ok fn ==>
    FILTER (\i. i.inst_opcode = PARAM) (fn_insts fn) =
    FILTER (\i. i.inst_opcode = PARAM) (fn_entry_insts fn)` by
    (rpt strip_tac >> irule inline_param_layout_filter >> simp[is_param_opcode_def]) >>
  metis_tac[inline_one_site_return_signature]
QED

Theorem inline_map_phi_format[local]:
  !ops. phi_well_formed ops ==>
    phi_well_formed (MAP (\op. case op of Lit w => Lit w | Var v => Var (fv v) | Label l => Label (fl l)) ops) /\
    phi_pairs (MAP (\op. case op of Lit w => Lit w | Var v => Var (fv v) | Label l => Label (fl l)) ops) =
      MAP (\(l,v). (fl l, fv v)) (phi_pairs ops)
Proof
  recInduct phi_well_formed_ind >> simp[phi_well_formed_def, phi_pairs_def]
QED

Theorem inline_clone_operand_case[local]:
  clone_operand p labs = (\op. case op of Lit w => Lit w | Var v => Var (STRCAT p v) |
                     Label l => Label (if MEM l labs then STRCAT p l else l))
Proof
  simp[FUN_EQ_THM] >> Cases >> rw[clone_operand_def]
QED

Theorem inline_clone_inst_wf[local]:
  inst_wf i /\ i.inst_opcode <> DRET ==>
  inst_wf (clone_instruction p labs i)
Proof
  `!xs. (MAP (clone_operand p labs) xs = []) <=> xs = []` by simp[] >>
  simp[inst_wf_def, clone_instruction_def, SF ETA_ss] >>
  Cases_on `i.inst_opcode` >>
  pure_rewrite_tac[opcode_case_def] >>
  simp[] >>
  rpt strip_tac >> gvs[inline_clone_operand_case]
  >- (fs[EVERY_MAP, EVERY_MEM] >> gen_tac >> strip_tac >> first_x_assum drule >>
      rename1 `MEM op label_ops` >> Cases_on `op` >> simp[venomStateTheory.get_label_def]) >>
  qspecl_then [`i.inst_operands`] mp_tac
    (Q.INST [`fv` |-> `STRCAT p`, `fl` |-> `\l. if MEM l labs then STRCAT p l else l`]
      inline_map_phi_format) >> simp[]
QED

Theorem inline_is_label_clone[simp,local]:
  is_label_operand (clone_operand p labs op) = is_label_operand op
Proof
  Cases_on `op` >> rw[clone_operand_def, stackPlanTypesTheory.is_label_operand_def]
QED

Theorem inline_clone_label_positions[local]:
  inst_wf i /\ label_positions_ok i /\
  ~MEM "code_end" labs /\ ~MEM "runtime_begin" labs /\
  (i.inst_opcode = JNZ ==> !l. MEM (Label l) i.inst_operands ==> MEM l labs) ==>
  label_positions_ok (clone_instruction p labs i)
Proof
  strip_tac >> qpat_x_assum `label_positions_ok i` mp_tac >>
  simp[clone_instruction_def, label_positions_ok_def] >>
  Cases_on `i.inst_opcode` >> pure_rewrite_tac[opcode_case_def] >>
  simp[EVERY_MAP] >>
  qpat_x_assum `inst_wf i` mp_tac >>
  simp[inst_wf_def, LENGTH_EQ_NUM_compute] >> strip_tac >> gvs[]
  >- (rename1 `clone_operand p labs b` >> Cases_on `b` >>
      gvs[clone_operand_def, stackPlanTypesTheory.is_label_operand_def])
  >- rw[clone_operand_def]
  >- (strip_tac >> gvs[clone_operand_def, stringTheory.STRCAT_def])
  >- rw[clone_operand_def, EVERY_MAP]
  >> rename1 `clone_operand p labs b` >> Cases_on `b` >>
  gvs[clone_operand_def, stackPlanTypesTheory.is_label_operand_def]
QED

Theorem inline_phi_map_fst[local]:
  MAP FST (MAP (\(l,v). (fl l, fv v)) xs) = MAP fl (MAP FST xs)
Proof
  Induct_on `xs` >> simp[] >> Cases_on `h` >> simp[]
QED

Theorem inline_clone_phi_pairs[local]:
  phi_well_formed ops /\ (!l. MEM (Label l) ops ==> MEM l labs) ==>
  LENGTH (phi_pairs (MAP (clone_operand p labs) ops)) = LENGTH (phi_pairs ops) /\
  (ALL_DISTINCT (MAP FST (phi_pairs ops)) ==>
   ALL_DISTINCT (MAP FST (phi_pairs (MAP (clone_operand p labs) ops))))
Proof
  strip_tac >>
  `phi_pairs (MAP (clone_operand p labs) ops) =
   MAP (\(l,v). ((if MEM l labs then STRCAT p l else l), STRCAT p v))
     (phi_pairs ops)` by
    (rewrite_tac[inline_clone_operand_case] >>
     qspec_then `ops` mp_tac (Q.INST [`fv` |-> `STRCAT p`,
       `fl` |-> `\l. if MEM l labs then STRCAT p l else l`] inline_map_phi_format) >>
     simp[]) >>
  simp[inline_phi_map_fst] >> strip_tac >> irule ALL_DISTINCT_MAP_INJ >>
  simp[MEM_MAP, pairTheory.EXISTS_PROD, PULL_EXISTS] >> rpt strip_tac >>
  `MEM x labs /\ MEM y labs` by metis_tac[cfgNormBaseTheory.phi_pairs_mem_label] >>
  gvs[stringTheory.STRCAT_def]
QED

Theorem inline_clone_inst_shape[local]:
  inst_wf i /\ inst_shape_ok i /\ ~MEM "code_end" labs /\ ~MEM "runtime_begin" labs /\
  ((i.inst_opcode = JNZ \/ i.inst_opcode = PHI) ==>
   !l. MEM (Label l) i.inst_operands ==> MEM l labs) ==>
  inst_shape_ok (clone_instruction p labs i)
Proof
  strip_tac >>
  `label_positions_ok (clone_instruction p labs i)` by
    (irule inline_clone_label_positions >> fs[inst_shape_ok_def]) >>
  qpat_x_assum `inst_shape_ok i` mp_tac >>
  simp[inst_shape_ok_def, clone_instruction_def] >> rpt strip_tac >>
  fs[inst_wf_def] >> drule_all inline_clone_phi_pairs >> simp[]
QED

Theorem inline_clone_inst_shape_at[local]:
  inst_wf i /\ inst_shape_ok_at shape i /\
  ~MEM "code_end" labs /\ ~MEM "runtime_begin" labs /\
  ((i.inst_opcode = JNZ \/ i.inst_opcode = PHI) ==>
    !l. MEM (Label l) i.inst_operands ==> MEM l labs) /\
  (shape = ShapeO2 /\ MEM i.inst_opcode [OFFSET; CODECOPY] ==>
    !l. MEM (Label l) i.inst_operands ==> ~MEM l labs) ==>
  inst_shape_ok_at shape (clone_instruction p labs i)
Proof
  strip_tac >>
  Cases_on `~MEM i.inst_opcode [DJMP; OFFSET; CODECOPY; ADD]`
  >- (`(clone_instruction p labs i).inst_opcode = i.inst_opcode` by
        simp[clone_instruction_def] >>
      fs[inst_shape_ok_at_regular_opcode] >>
      irule inline_clone_inst_shape >> simp[] >> metis_tac[]) >>
  Cases_on `shape`
  >- (fs[inst_shape_ok_at_def] >> irule inline_clone_inst_shape >> simp[] >>
      metis_tac[]) >>
  fs[MEM] >>
  `label_positions_ok i ==> label_positions_ok (clone_instruction p labs i)` by
    (strip_tac >> irule inline_clone_label_positions >> simp[]) >>
  qpat_x_assum `inst_shape_ok_at ShapeO2 i` mp_tac >>
  simp[inst_shape_ok_at_def, clone_instruction_def] >>
  simp[Once o2_label_positions_ok_def] >>
  simp[Once o2_label_positions_ok_def] >>
  rpt (CASE_TAC >> gvs[clone_operand_def, EVERY_MAP, SF ETA_ss]) >>
  rpt strip_tac >>
  gvs[clone_instruction_def, clone_operand_def, SF ETA_ss] >> metis_tac[]
QED

Theorem inline_assign_syntax[local]:
  ~is_label_operand op ==>
  inst_wf (mk_inst id ASSIGN [op] [v]) /\
  inst_shape_ok_at shape (mk_inst id ASSIGN [op] [v])
Proof
  simp[mk_inst_def, inst_wf_def, inst_shape_ok_at_regular_opcode,
       inst_shape_ok_def, label_positions_ok_def,
       is_read0_opcode_def]
QED

Theorem inline_jump_syntax[local]:
  inst_wf (mk_inst id JMP [Label l] []) /\
  inst_shape_ok_at shape (mk_inst id JMP [Label l] [])
Proof
  simp[mk_inst_def, inst_wf_def, inst_shape_ok_at_regular_opcode,
       inst_shape_ok_def, label_positions_ok_def,
       is_read0_opcode_def]
QED

Theorem inline_label_test_eq:
  is_label_op op = is_label_operand op
Proof
  Cases_on `op` >> simp[is_label_op_def, stackPlanTypesTheory.is_label_operand_def]
QED

Theorem inline_rewrite_instruction_syntax[local]:
  inst_wf i /\ inst_shape_ok_at shape i /\
  EVERY ($~ o is_label_operand) args ==>
  EVERY (\j. inst_wf j /\ inst_shape_ok_at shape j)
    (FST (rewrite_inline_inst args outs r i k))
Proof
  strip_tac >> simp[rewrite_inline_inst_def] >>
  Cases_on `is_param_opcode i.inst_opcode` >> simp[]
  >- (Cases_on `k < LENGTH args` >> simp[] >>
      `?v. i.inst_outputs = [v]` by
        (qpat_x_assum `is_param_opcode _` mp_tac >>
         simp[is_param_opcode_iff] >> strip_tac >> fs[inst_wf_def, LENGTH_EQ_NUM_compute]) >>
      `~is_label_operand (EL k args)` by fs[EVERY_EL] >>
      `i with <| inst_opcode := ASSIGN; inst_operands := [EL k args] |> =
       mk_inst i.inst_id ASSIGN [EL k args] [v]` by
        simp[mk_inst_def, instruction_component_equality] >>
      metis_tac[inline_assign_syntax]) >>
  Cases_on `i.inst_opcode = RET \/ i.inst_opcode = RETFMP` >> simp[] >>
  conj_tac
  >- (simp[EVERY_MEM, indexedListsTheory.MEM_MAPi, PULL_EXISTS] >> qx_gen_tac `k'` >> disch_tac >>
      `~is_label_operand (EL k' (FILTER (\op. ~is_label_op op)
         (TAKE (LENGTH i.inst_operands - 1) i.inst_operands)))` by
        (imp_res_tac EL_MEM >> fs[MEM_FILTER, inline_label_test_eq]) >>
      qabbrev_tac `op = EL k' (FILTER (\op. ~is_label_op op)
        (TAKE (LENGTH i.inst_operands - 1) i.inst_operands))` >>
      mp_tac (Q.INST [`id` |-> `0`, `v` |-> `EL k' outs`] inline_assign_syntax) >>
      simp[mk_inst_def]) >>
  `i with <| inst_opcode := JMP; inst_operands := [Label r]; inst_outputs := [] |> =
   mk_inst i.inst_id JMP [Label r] []` by
      simp[mk_inst_def, instruction_component_equality] >>
  simp[inline_jump_syntax]
QED

Theorem inline_rewrite_insts_every[local]:
  !xs k. (!i h. MEM i xs ==> EVERY P (FST (rewrite_inline_inst args outs r i h))) ==>
         EVERY P (FST (rewrite_inline_insts args outs r xs k))
Proof
  Induct >> simp[rewrite_inline_insts_def, FORALL_AND_THM] >> rpt strip_tac >>
  pairarg_tac >> gvs[] >> pairarg_tac >> gvs[] >> metis_tac[pairTheory.FST]
QED

Theorem inline_rewrite_blocks_every[local]:
  (!i h. MEM i (fn_insts_blocks bbs) ==>
    EVERY P (FST (rewrite_inline_inst args outs r i h))) ==>
  EVERY P (fn_insts_blocks (FST (rewrite_inline_blocks args outs r bbs k)))
Proof
  simp[rewrite_inline_blocks_map, EVERY_MEM, MEM_fn_insts_blocks_iff, MEM_MAP,
       PULL_EXISTS, FORALL_AND_THM] >> strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `MEM e (FST (rewrite_inline_block args outs r oldbb k)).bb_instructions` >>
  `EVERY P (FST (rewrite_inline_insts args outs r oldbb.bb_instructions k))` by
    (irule inline_rewrite_insts_every >> simp[EVERY_MEM] >> metis_tac[]) >>
  gvs[rewrite_inline_block_def, pairTheory.ELIM_UNCURRY, EVERY_MEM]
QED

Theorem inline_call_site_every[local]:
  oEL b caller.fn_blocks = SOME bb /\ EVERY P (fn_insts caller) /\
  (!i k. P (i with inst_id := k) = P i) /\
  (!l. P (mk_inst n JMP [Label l] [])) /\
  (!i k. MEM i (fn_insts (clone_function p callee)) ==>
    EVERY P (FST (rewrite_inline_inst (rotate_invoke_ops (EL idx bb.bb_instructions).inst_operands)
                      (EL idx bb.bb_instructions).inst_outputs r i k))) ==>
  EVERY P (fn_insts (SND (inline_call_site p r n caller callee b idx)))
Proof
  strip_tac >>
  `!xs k. EVERY P (fn_insts_blocks (SND (renumber_inline_blocks k xs))) =
          EVERY P (fn_insts_blocks xs)` by
    (rpt gen_tac >>
     `MAP P (fn_insts_blocks (SND (renumber_inline_blocks k xs))) =
      MAP P (fn_insts_blocks xs)` by (irule inline_renumber_inst_projection >> simp[]) >>
     pop_assum (mp_tac o AP_TERM ``EVERY (\b:bool. b)``) >> simp[EVERY_MAP, ETA_AX]) >>
  `!xs ys. fn_insts_blocks (xs ++ ys) = fn_insts_blocks xs ++ fn_insts_blocks ys` by
    (Induct >> simp[fn_insts_blocks_def, APPEND_ASSOC]) >>
  `MEM bb caller.fn_blocks` by fs[oEL_EQ_EL, EL_MEM] >>
  drule inline_call_site_blocks >> disch_then (qspecl_then [`r`, `p`, `n`, `idx`, `callee`] assume_tac) >>
  simp[venomInstTheory.fn_insts_def, fn_insts_blocks_def] >> rpt conj_tac
  >- (fs[EVERY_MEM, venomInstTheory.fn_insts_def, MEM_fn_insts_blocks_iff,
          MEM_LUPDATE, MEM_APPEND, mk_inst_def] >>
      rpt strip_tac >> gvs[] >>
      qpat_assum `!i. (?bl. MEM bl caller.fn_blocks /\ _) ==> P i` irule
      >- (qexists `bb` >> metis_tac[MEM_TAKE]) >>
      qexists `EL j caller.fn_blocks` >> simp[EL_MEM])
  >- (fs[venomInstTheory.fn_insts_def, EVERY_MEM, MEM_fn_insts_blocks_iff] >>
      rpt strip_tac >> qpat_assum `!i. (?bl. MEM bl caller.fn_blocks /\ _) ==> P i` irule >>
      qexists `bb` >> metis_tac[MEM_DROP_IMP]) >>
  fs[venomInstTheory.fn_insts_def] >> irule inline_rewrite_blocks_every >> metis_tac[]
QED

Theorem inline_da_source_point_prefix[local]:
  MEM bb f.fn_blocks /\ bb.bb_instructions = pre ++ src::post /\
  src.inst_opcode <> PHI /\ MEM (Var v) src.inst_operands ==>
  inline_da_source_point f bb (LENGTH pre) v
Proof
  strip_tac >> simp[inline_da_source_point_def, EL_APPEND2]
QED

Theorem inline_da_clone_local_end:
  inline_da_clone_layout p (fn_labels f) args outs ret bb tb /\
  fn_inst_wf f /\ MEM bb f.fn_blocks /\
  inline_da_local bb (LENGTH bb.bb_instructions) v ==>
  inline_da_local tb (LENGTH tb.bb_instructions) (STRCAT p v)
Proof
  strip_tac >> irule inline_da_clone_prefix >>
  simp[] >> qexistsl_tac [`args`, `bb`, `f`, `outs`, `[]`, `bb.bb_instructions`, `ret`] >>
  fs[inline_da_clone_layout_def] >> metis_tac[LENGTH_MAP, LESS_EQ_REFL]
QED

Theorem inline_da_clone_local_cut:
  inline_da_clone_layout p (fn_labels f) args outs ret bb tb /\
  fn_inst_wf f /\ MEM bb f.fn_blocks /\
  bb.bb_instructions = pre ++ post /\ j <= LENGTH tb.bb_instructions /\
  LENGTH (FST (rewrite_inline_insts args outs ret
     (MAP (clone_instruction p (fn_labels f)) pre) 0)) <= j /\
  inline_da_local bb (LENGTH pre) v ==>
  inline_da_local tb j (STRCAT p v)
Proof
  strip_tac >> irule inline_da_clone_prefix >> simp[] >>
  qexistsl_tac [`args`, `bb`, `f`, `outs`, `post`, `pre`, `ret`] >>
  fs[inline_da_clone_layout_def]
QED

Theorem inline_da_clone_cut_projection:
  (!cb. MEM cb callee.fn_blocks ==> ?ob. MEM ob out.fn_blocks /\
    inline_da_clone_layout p (fn_labels callee) args outs ret cb ob) /\
  (!l. MEM l (FRONT q) ==> MEM (STRCAT p l) (FRONT path)) /\
  inline_da_entry_path callee q bb.bb_label /\
  fn_inst_wf callee /\ MEM bb callee.fn_blocks /\
  inline_da_clone_layout p (fn_labels callee) args outs ret bb tb /\
  bb.bb_instructions = pre ++ post /\ j <= LENGTH tb.bb_instructions /\
  LENGTH (FST (rewrite_inline_insts args outs ret
     (MAP (clone_instruction p (fn_labels callee)) pre) 0)) <= j ==>
  inline_da_cut_projection callee out (STRCAT p) bb (LENGTH pre) tb j q path
Proof
  strip_tac >> simp[inline_da_cut_projection_def] >> conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `!cb. MEM cb callee.fn_blocks ==> _` (drule_then strip_assume_tac) >>
      drule_all inline_da_clone_local_end >> strip_tac >>
      irule inline_da_local_at_past >> qexistsl_tac [`ob`, `LENGTH ob.bb_instructions`] >>
      fs[inline_da_clone_layout_def] >> metis_tac[]) >>
  rpt strip_tac >> disj2_tac >> drule_all inline_da_clone_local_cut >> simp[]
QED

Definition inline_da_caller_layout_def:
  inline_da_caller_layout g bb i callpre cont <=>
    MEM callpre g.fn_blocks /\ MEM cont g.fn_blocks /\
    callpre.bb_label = bb.bb_label /\
    MAP (\x. x.inst_outputs) callpre.bb_instructions =
      MAP (\x. x.inst_outputs) (TAKE i bb.bb_instructions) ++ [[]] /\
    MAP (\x. x.inst_outputs) cont.bb_instructions =
      MAP (\x. x.inst_outputs) (DROP (SUC i) bb.bb_instructions)
End

Theorem inline_da_local_from_outputs[local]:
  MAP (\x. x.inst_outputs) tb.bb_instructions = MAP (\x. x.inst_outputs) ys /\
  k <= LENGTH ys ==>
  (inline_da_local tb k v <=> ?n. n < k /\ MEM v (EL n ys).inst_outputs)
Proof
  strip_tac >>
  `LENGTH tb.bb_instructions = LENGTH ys` by metis_tac[LENGTH_MAP] >>
  `!n. n < LENGTH ys ==> (EL n tb.bb_instructions).inst_outputs = (EL n ys).inst_outputs` by
    (qpat_x_assum `MAP _ _ = MAP _ _` (mp_tac o ONCE_REWRITE_RULE [LIST_EQ_REWRITE]) >>
     simp[EL_MAP] >> metis_tac[]) >>
  simp[inline_da_local_def] >> metis_tac[LESS_LESS_EQ_TRANS]
QED

Theorem inline_da_caller_prefix_writes:
  inline_da_caller_layout g bb i callpre cont /\ i < LENGTH bb.bb_instructions /\
  k <= i /\ inline_da_local bb k v ==> inline_da_local callpre k v
Proof
  strip_tac >> fs[inline_da_caller_layout_def, inline_da_local_def] >>
  qpat_x_assum `MAP _ callpre.bb_instructions = _` (mp_tac o ONCE_REWRITE_RULE [LIST_EQ_REWRITE]) >>
  simp[EL_MAP, EL_APPEND_EQN, LENGTH_TAKE_EQ] >> strip_tac >>
  qexists_tac `i'` >> simp[] >>
  `i' < i` by decide_tac >>
  first_x_assum (qspec_then `i'` mp_tac) >>
  simp[EL_MAP, EL_APPEND_EQN, listTheory.EL_TAKE, LENGTH_TAKE_EQ]
QED

Theorem inline_da_caller_cont_writes:
  inline_da_caller_layout g bb i callpre cont /\ i < LENGTH bb.bb_instructions /\
  k <= LENGTH cont.bb_instructions /\
  SUC i <= n /\ n < SUC i + k /\ MEM v (EL n bb.bb_instructions).inst_outputs ==>
  inline_da_local cont k v
Proof
  strip_tac >> fs[inline_da_caller_layout_def] >>
  `LENGTH cont.bb_instructions = LENGTH (DROP (SUC i) bb.bb_instructions)`
    by metis_tac[LENGTH_MAP] >>
  irule (iffRL inline_da_local_from_outputs) >>
  qexists_tac `DROP (SUC i) bb.bb_instructions` >>
  simp[] >> reverse conj_tac >- fs[LENGTH_DROP] >>
  qexists_tac `n - SUC i` >>
  `n - SUC i < LENGTH bb.bb_instructions - SUC i /\ SUC i + (n - SUC i) = n`
    by (fs[LENGTH_DROP] >> decide_tac) >>
  fs[EL_DROP] >> decide_tac
QED

Definition inline_da_caller_past_slots_def:
  inline_da_caller_past_slots caller out split callpre cont q path <=>
    (!prev. MEM prev caller.fn_blocks /\ prev <> split /\
      MEM prev.bb_label (FRONT q) ==>
      ?ob. MEM ob out.fn_blocks /\ ob.bb_label = prev.bb_label /\
        MAP (\x. x.inst_outputs) ob.bb_instructions =
        MAP (\x. x.inst_outputs) prev.bb_instructions) /\
    (!l. l <> split.bb_label /\ MEM l (FRONT q) ==> MEM l (FRONT path)) /\
    (MEM split.bb_label (FRONT q) ==>
      MEM callpre.bb_label (FRONT path) /\ MEM cont.bb_label (FRONT path))
End

Definition inline_da_caller_return_slots_def:
  inline_da_caller_return_slots out callee p args outs r path <=>
    ?bb tb ri. MEM bb callee.fn_blocks /\ MEM tb out.fn_blocks /\
       inline_da_clone_layout p (fn_labels callee) args outs r bb tb /\
       MEM tb.bb_label (FRONT path) /\ MEM ri bb.bb_instructions /\
       (ri.inst_opcode = RET \/ ri.inst_opcode = RETFMP) /\
       raw_return_user_arity ri = SOME (LENGTH outs) /\
       EVERY (\op. ~is_label_op op) ri.inst_operands
End

Theorem inline_da_caller_return_write[local]:
  inline_da_caller_return_slots out callee p args outs r path /\ MEM v outs ==>
  inline_da_past out path v
Proof
  strip_tac >> fs[inline_da_caller_return_slots_def] >>
  `inline_da_local tb (LENGTH tb.bb_instructions) v` by
    (irule inline_da_clone_exit_writes >>
     qexistsl_tac [`args`, `bb`, `ri`, `fn_labels callee`, `outs`, `p`, `r`] >> simp[]) >>
  metis_tac[inline_da_local_at_past]
QED

Theorem inline_da_caller_split_end[local]:
  inline_da_caller_layout out split i callpre cont /\ i < LENGTH split.bb_instructions /\
  inline_da_local split (LENGTH split.bb_instructions) v /\
  MEM callpre.bb_label (FRONT path) /\ MEM cont.bb_label (FRONT path) /\
  (MEM v (EL i split.bb_instructions).inst_outputs ==> inline_da_past out path v) ==>
  inline_da_past out path v
Proof
  strip_tac >>
  qpat_x_assum `inline_da_local split _ _` (strip_assume_tac o REWRITE_RULE [inline_da_local_def]) >>
  rename1 `MEM v (EL n split.bb_instructions).inst_outputs` >>
  Cases_on `n = i` >- gvs[] >>
  Cases_on `n < i`
  >- (`inline_da_local split i v` by (simp[inline_da_local_def] >> metis_tac[]) >>
      `inline_da_local callpre i v` by
        (irule inline_da_caller_prefix_writes >> simp[] >>
         qexistsl_tac [`split`, `cont`, `out`, `i`] >> simp[]) >>
      fs[inline_da_caller_layout_def] >> metis_tac[inline_da_local_at_past]) >>
  `LENGTH cont.bb_instructions = LENGTH split.bb_instructions - SUC i` by
    (fs[inline_da_caller_layout_def] >>
     `LENGTH cont.bb_instructions = LENGTH (DROP (SUC i) split.bb_instructions)`
       by metis_tac[LENGTH_MAP] >> fs[LENGTH_DROP]) >>
  `inline_da_local cont (LENGTH cont.bb_instructions) v` by
    (irule inline_da_caller_cont_writes >> simp[] >>
     qexistsl_tac [`split`, `callpre`, `out`, `i`, `n`] >> simp[] >> decide_tac) >>
  fs[inline_da_caller_layout_def] >> metis_tac[inline_da_local_at_past]
QED

Theorem inline_da_caller_past_projection:
  wf_function caller /\ MEM split caller.fn_blocks /\
  inline_da_caller_layout out split i callpre cont /\ i < LENGTH split.bb_instructions /\
  inline_da_caller_past_slots caller out split callpre cont q path /\
  (MEM split.bb_label (FRONT q) ==> inline_da_caller_return_slots out callee p args
      (EL i split.bb_instructions).inst_outputs r path) /\
  inline_da_past caller q v ==>
  inline_da_past out path v
Proof
  strip_tac >>
  qpat_x_assum `inline_da_past caller q v` (strip_assume_tac o REWRITE_RULE [inline_da_past_def]) >>
  Cases_on `bb = split`
  >- (irule inline_da_caller_split_end >>
      qexistsl_tac [`callpre`, `cont`, `i`, `split`] >>
      fs[inline_da_caller_past_slots_def] >> metis_tac[inline_da_caller_return_write]) >>
  fs[inline_da_caller_past_slots_def, inline_da_past_def] >>
  qpat_x_assum `!prev. _` (qspec_then `bb` mp_tac) >> simp[] >> strip_tac >>
  `ob.bb_label <> split.bb_label` by
    (fs[wf_function_def, fn_labels_def] >>
     metis_tac[cfgNormSupplyProofsTheory.all_distinct_map_mem_inj_cfg]) >>
  qexists_tac `ob` >> simp[] >>
  `LENGTH ob.bb_instructions = LENGTH bb.bb_instructions` by metis_tac[LENGTH_MAP] >>
  fs[inline_da_local_def] >>
  `inline_da_local ob (LENGTH bb.bb_instructions) v` suffices_by simp[inline_da_local_def] >>
  irule (iffRL inline_da_local_from_outputs) >> qexists_tac `bb.bb_instructions` >>
  simp[] >> metis_tac[]
QED

val da_caller_past_cut_tac =
  strip_tac >> simp[inline_da_cut_projection_def] >> conj_tac
  >- (rpt strip_tac >> irule inline_da_caller_past_projection >>
      qexistsl_tac [`args`, `callee`, `caller`, `callpre`, `cont`, `i`, `p`, `q`, `r`, `split`] >>
      simp[] >> metis_tac[inline_da_past_def]);

Theorem inline_da_caller_cont_projection:
  inline_da_entry_path caller q split.bb_label /\
  inline_da_caller_layout out split i callpre cont /\ i < LENGTH split.bb_instructions /\
  inline_da_caller_past_slots caller out split callpre cont q path /\
  wf_function caller /\ MEM split caller.fn_blocks /\
  MEM callpre.bb_label (FRONT path) /\
  inline_da_caller_return_slots out callee p args
    (EL i split.bb_instructions).inst_outputs r path /\
  k <= LENGTH cont.bb_instructions ==>
  inline_da_cut_projection caller out I split (SUC i + k) cont k q path
Proof
  da_caller_past_cut_tac >>
  rpt strip_tac >>
  qpat_x_assum `inline_da_local split _ _` (strip_assume_tac o REWRITE_RULE [inline_da_local_def]) >>
  rename1 `MEM x (EL n split.bb_instructions).inst_outputs` >>
  Cases_on `n = i`
  >- (gvs[] >> disj1_tac >> drule_all inline_da_caller_return_write >> simp[]) >>
  Cases_on `n < i`
  >- (disj1_tac >> irule inline_da_local_at_past >>
      qexistsl_tac [`callpre`, `i`] >> simp[] >> conj_tac
      >- fs[inline_da_caller_layout_def] >>
      irule inline_da_caller_prefix_writes >> simp[] >>
      qexistsl_tac [`split`, `cont`, `out`, `i`] >>
      simp[inline_da_local_def] >> metis_tac[]) >>
  disj2_tac >> irule inline_da_caller_cont_writes >> simp[] >>
  qexistsl_tac [`split`, `callpre`, `out`, `i`, `n`] >> simp[] >> decide_tac
QED

Theorem inline_da_caller_precall_projection:
  inline_da_entry_path caller q split.bb_label /\
  inline_da_caller_layout out split i callpre cont /\ i < LENGTH split.bb_instructions /\
  inline_da_caller_past_slots caller out split callpre cont q path /\
  wf_function caller /\ MEM split caller.fn_blocks /\
  MEM callpre.bb_label (FRONT path) /\
  (MEM split.bb_label (FRONT q) ==> inline_da_caller_return_slots out callee p args
    (EL i split.bb_instructions).inst_outputs r path) ==>
  inline_da_cut_projection caller out I split i tb j q path
Proof
  da_caller_past_cut_tac >>
  rpt strip_tac >> disj1_tac >> irule inline_da_local_at_past >>
  qexistsl_tac [`callpre`, `i`] >> simp[] >> conj_tac
  >- fs[inline_da_caller_layout_def] >>
  irule inline_da_caller_prefix_writes >> simp[] >>
  qexistsl_tac [`split`, `cont`, `out`, `i`] >> simp[]
QED

Theorem inline_da_caller_prefix_projection:
  inline_da_entry_path caller q split.bb_label /\
  inline_da_caller_layout out split i callpre cont /\ i < LENGTH split.bb_instructions /\
  inline_da_caller_past_slots caller out split callpre cont q path /\
  wf_function caller /\ MEM split caller.fn_blocks /\ k <= i /\
  (MEM split.bb_label (FRONT q) ==> inline_da_caller_return_slots out callee p args
    (EL i split.bb_instructions).inst_outputs r path) ==>
  inline_da_cut_projection caller out I split k callpre k q path
Proof
  da_caller_past_cut_tac >>
  rpt strip_tac >> disj2_tac >> irule inline_da_caller_prefix_writes >> simp[] >>
  qexistsl_tac [`split`, `cont`, `out`, `i`] >> simp[]
QED

Theorem inline_da_caller_other_projection:
  inline_da_entry_path caller q bb.bb_label /\
  inline_da_caller_layout out split i callpre cont /\ i < LENGTH split.bb_instructions /\
  inline_da_caller_past_slots caller out split callpre cont q path /\
  wf_function caller /\ MEM split caller.fn_blocks /\
  MAP (\x. x.inst_outputs) tb.bb_instructions = MAP (\x. x.inst_outputs) bb.bb_instructions /\
  k <= LENGTH bb.bb_instructions /\
  (MEM split.bb_label (FRONT q) ==> inline_da_caller_return_slots out callee p args
    (EL i split.bb_instructions).inst_outputs r path) ==>
  inline_da_cut_projection caller out I bb k tb k q path
Proof
  da_caller_past_cut_tac >>
  rpt strip_tac >> disj2_tac >> irule (iffRL inline_da_local_from_outputs) >>
  qexists_tac `bb.bb_instructions` >> fs[inline_da_local_def] >> metis_tac[]
QED

Theorem inline_da_clone_return_operands:
  (ri.inst_opcode = RET \/ ri.inst_opcode = RETFMP) /\ label_positions_ok ri ==>
  EVERY (\op. ~is_label_op op) ri.inst_operands
Proof
  strip_tac >>
  `EVERY (\op. ~is_label_operand op) ri.inst_operands` by
    (qpat_x_assum `label_positions_ok ri` mp_tac >> simp[label_positions_ok_def]) >>
  gvs[EVERY_MEM] >> rpt strip_tac >> rename1 `MEM a ri.inst_operands` >>
  Cases_on `a` >> gvs[is_label_op_def] >>
  metis_tac[stackPlanTypesTheory.is_label_operand_def]
QED

(* An output PHI whose operands survived unchanged or were repaired by one
   label substitution has the indicated source pair, regardless of whether
   the pair is used on a feasible path. *)
Theorem inline_da_clone_nonparam_route:
  inline_da_clone_layout p (fn_labels callee) args outs ret bb tb /\
  (!cb. MEM cb callee.fn_blocks ==> ?ob. MEM ob out.fn_blocks /\
    inline_da_clone_layout p (fn_labels callee) args outs ret cb ob) /\
  (!l. MEM l (FRONT q) ==> MEM (STRCAT p l) (FRONT path)) /\
  inline_da_entry_path callee q bb.bb_label /\
  fn_inst_wf callee /\ MEM bb callee.fn_blocks /\
  j < LENGTH tb.bb_instructions /\
  (EL j tb.bb_instructions).inst_opcode <> PHI /\
  MEM (Var v) (EL j tb.bb_instructions).inst_operands ==>
  MEM (Var v) args \/
  ?k x. v = STRCAT p x /\ inline_da_source_point callee bb k x /\
    inline_da_cut_projection callee out (STRCAT p) bb k tb j q path
Proof
  strip_tac >> drule_all inline_da_clone_ordinary_origin >> strip_tac
  >- simp[] >>
  disj2_tac >> qexistsl_tac [`LENGTH pre`,`x`] >> simp[] >> conj_tac
  >- metis_tac[inline_da_source_point_prefix] >>
  irule inline_da_clone_cut_projection >> simp[] >>
  qexistsl_tac [`args`,`outs`,`ret`] >> simp[]
QED

Theorem inline_da_clone_param_route:
  inline_da_caller_layout out split i callpre cont /\ i < LENGTH split.bb_instructions /\
  (EL i split.bb_instructions).inst_opcode = INVOKE /\
  MEM (Var v) (rotate_invoke_ops (EL i split.bb_instructions).inst_operands) /\
  inline_da_caller_past_slots caller out split callpre cont q path /\
  wf_function caller /\ MEM split caller.fn_blocks /\
  inline_da_entry_path caller q split.bb_label /\ MEM callpre.bb_label (FRONT path) /\
  (MEM split.bb_label (FRONT q) ==> inline_da_caller_return_slots out callee
    p (rotate_invoke_ops (EL i split.bb_instructions).inst_operands)
    (EL i split.bb_instructions).inst_outputs r path) ==>
  inline_da_source_point caller split i v /\
  inline_da_cut_projection caller out I split i tb j q path
Proof
  strip_tac >> conj_tac
  >- simp[inline_da_source_point_def, inline_da_call_args] >>
  irule inline_da_caller_precall_projection >> simp[] >>
  conj_tac
  >- (qexistsl_tac [`rotate_invoke_ops (EL i split.bb_instructions).inst_operands`,
       `callee`, `p`, `r`] >> simp[]) >>
  qexistsl_tac [`callpre`, `cont`] >> simp[]
QED

Theorem inline_wf_branch_labels[local]:
  wf_function f /\ inst_wf i /\ MEM i (fn_insts f) /\ MEM i.inst_opcode [JMP; JNZ] /\
  MEM (Label l) i.inst_operands ==> MEM l (fn_labels f)
Proof
  simp[venomInstTheory.fn_insts_def, MEM_fn_insts_blocks_iff, PULL_EXISTS] >>
  rpt strip_tac >>
  `bb_well_formed bb` by fs[wf_function_def] >>
  `bb.bb_instructions <> [] /\ i = LAST bb.bb_instructions` by
    (conj_tac >- metis_tac[MEM] >>
     irule simplifyCfgStructTheory.bb_well_formed_terminator_last >>
     fs[MEM, is_terminator_def]) >>
  `MEM l (bb_succs bb)` by
    (qpat_x_assum `i = LAST _` (assume_tac o SYM) >>
     Cases_on `bb.bb_instructions` >> gvs[MEM] >>
     gvs[inst_wf_def, bb_succs_def, get_successors_def,
         is_terminator_def, venomStateTheory.get_label_def] >>
     Cases_on `c` >> gvs[venomStateTheory.get_label_def]) >>
  fs[wf_function_def, fn_succs_closed_def] >> metis_tac[]
QED

Theorem inline_selected_args_label_free[local]:
  inst_wf call /\ inst_shape_ok_at shape call /\ call.inst_opcode = INVOKE ==>
  EVERY ($~ o is_label_operand) (rotate_invoke_ops call.inst_operands)
Proof
  strip_tac >> gvs[inst_shape_ok_at_regular_opcode] >> gvs[inst_wf_def, inst_shape_ok_def, label_positions_ok_def,
    rotate_invoke_ops_def, stackPlanTypesTheory.is_label_operand_def] >>
  gvs[EVERY_MEM]
QED

Theorem inline_inst_id_shape[local]:
  inst_shape_ok_at shape (i with inst_id := id) = inst_shape_ok_at shape i
Proof
  Cases_on `shape` >- simp[] >>
  simp[inst_shape_ok_at_def] >>
  `label_positions_ok (i with inst_id := id) = label_positions_ok i` by
    (PURE_REWRITE_TAC [label_positions_ok_def, instruction_accfupds] >> REFL_TAC) >>
  PURE_REWRITE_TAC [o2_label_positions_ok_def, instruction_accfupds] >>
  ASM_REWRITE_TAC []
QED

Theorem inline_raw_instruction_syntax[local]:
  oEL b caller.fn_blocks = SOME bb /\ bidx < LENGTH bb.bb_instructions /\
  (EL bidx bb.bb_instructions).inst_opcode = INVOKE /\
  fn_inst_wf caller /\ EVERY (inst_shape_ok_at shape) (fn_insts caller) /\
  wf_function callee /\ fn_inst_wf callee /\ EVERY (inst_shape_ok_at shape) (fn_insts callee) /\
  (shape = ShapeO2 ==> !j l. MEM j (fn_insts callee) /\
    MEM j.inst_opcode [OFFSET; CODECOPY] /\ MEM (Label l) j.inst_operands ==>
    ~MEM l (fn_labels callee)) /\
  no_dret callee /\ inliner_phi_labels_closed callee /\
  ~MEM "code_end" (fn_labels callee) /\ ~MEM "runtime_begin" (fn_labels callee) ==>
  EVERY (\j. inst_wf j /\ inst_shape_ok_at shape j)
    (fn_insts (SND (inline_call_site p r n caller callee b bidx)))
Proof
  strip_tac >>
  `MEM (EL bidx bb.bb_instructions) (fn_insts caller)` by
    (simp[venomInstTheory.fn_insts_def, MEM_fn_insts_blocks_iff] >>
     qexists `bb` >> fs[oEL_EQ_EL, EL_MEM]) >>
  `EVERY ($~ o is_label_operand) (rotate_invoke_ops (EL bidx bb.bb_instructions).inst_operands)` by
    (irule (Q.INST [`shape` |-> `shape`] inline_selected_args_label_free) >>
     fs[fmpStepStructuralTheory.fn_inst_wf_fn_insts, EVERY_MEM] >>
     metis_tac[]) >>
  irule inline_call_site_every >>
  simp[EVERY_CONJ, inline_jump_syntax, GSYM fmpStepStructuralTheory.fn_inst_wf_fn_insts,
       o1MakeSsaFormatsTheory.inst_wf_id, inline_inst_id_shape, SF ETA_ss] >>
  rpt gen_tac >> disch_tac >> pure_once_rewrite_tac[GSYM EVERY_CONJ] >>
  irule inline_rewrite_instruction_syntax >> simp[] >>
  drule clone_function_inst_origin >> strip_tac >> gvs[] >>
  fs[fmpStepStructuralTheory.fn_inst_wf_fn_insts, EVERY_MEM, dretDesugarDefsTheory.no_dret_def, inliner_phi_labels_closed_def] >>
  conj_tac >- (irule inline_clone_inst_wf >> metis_tac[]) >>
  irule inline_clone_inst_shape_at >> simp[] >> metis_tac[inline_wf_branch_labels, MEM]
QED

Theorem inline_subst_phi_syntax[local]:
  inst_wf i /\ inst_shape_ok i /\ i.inst_opcode = PHI /\
  ~MEM (Label r) i.inst_operands ==>
  inst_wf (cfgTransform$subst_label_inst old r i) /\
  inst_shape_ok (cfgTransform$subst_label_inst old r i)
Proof
  strip_tac >> `phi_well_formed i.inst_operands` by fs[inst_wf_def] >>
  drule inline_cfg_phi_subst_pairs >> disch_then (qspecl_then [`r`, `old`] assume_tac) >>
  `ALL_DISTINCT (MAP FST (phi_pairs (cfgTransform$subst_label_inst old r i).inst_operands))` by
    (simp[inline_phi_map_fst] >> irule ALL_DISTINCT_MAP_INJ >>
     fs[inst_shape_ok_def, MEM_MAP, pairTheory.EXISTS_PROD, PULL_EXISTS] >>
     rpt strip_tac >> gvs[] >>
     metis_tac[cfgNormBaseTheory.phi_pairs_mem_label]) >>
  fs[inst_wf_def, inst_shape_ok_def, label_positions_ok_def, is_read0_opcode_def,
     cfgTransformTheory.subst_label_inst_def, simplifyCfgStructTheory.phi_well_formed_subst_label_ops] >>
  metis_tac[]
QED

Theorem inline_fix_phi_syntax[local]:
  EVERY (\j. inst_wf j /\ inst_shape_ok_at shape j) (fn_insts raw) /\
  (!i. MEM i (fn_insts raw) /\ i.inst_opcode = PHI ==> ~MEM (Label r) i.inst_operands) ==>
  EVERY (\j. inst_wf j /\ inst_shape_ok_at shape j) (fn_insts (fix_inline_phis old r rb raw))
Proof
  simp[EVERY_MEM, venomInstTheory.fn_insts_def, MEM_fn_insts_blocks_iff,
       PULL_EXISTS, FORALL_AND_THM] >> strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `MEM e bb.bb_instructions` >> Cases_on `e.inst_opcode = PHI`
  >- (`?bb0 src. MEM bb0 raw.fn_blocks /\ MEM src bb0.bb_instructions /\
        src.inst_opcode = PHI /\
        e = if MEM bb0.bb_label (bb_succs rb) then cfgTransform$subst_label_inst old r src else src` by
        (drule_all inline_cfg_fix_phi_origin >> metis_tac[]) >>
      `inst_wf src /\ inst_shape_ok_at shape src /\ ~MEM (Label r) src.inst_operands` by
        (fs[inliner_phi_labels_closed_def, venomInstTheory.fn_insts_def, MEM_fn_insts_blocks_iff] >>
         metis_tac[]) >>
      gvs[] >> Cases_on `MEM bb0.bb_label (bb_succs rb)` >> simp[] >>
      `(cfgTransform$subst_label_inst old r src).inst_opcode = PHI` by
        simp[cfgTransformTheory.subst_label_inst_def] >>
      gvs[inst_shape_ok_at_regular_opcode] >> metis_tac[inline_subst_phi_syntax]) >>
  `MEM e (fn_insts (fix_inline_phis old r rb raw))` by
    (simp[venomInstTheory.fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  drule_all fix_inline_phis_nonphi_origin >>
  simp[venomInstTheory.fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]
QED

Theorem inline_call_site_nonsynth_property[local]:
  oEL b caller.fn_blocks = SOME bb /\
  EVERY (\j. j.inst_opcode = ASSIGN \/ j.inst_opcode = JMP \/ P j) (fn_insts caller) /\
  EVERY (\j. j.inst_opcode = ASSIGN \/ j.inst_opcode = JMP \/ P j)
    (fn_insts (clone_function p callee)) /\ (!i k. P (i with inst_id := k) = P i) ==>
  EVERY (\j. j.inst_opcode = ASSIGN \/ j.inst_opcode = JMP \/ P j)
    (fn_insts (SND (inline_call_site p r n caller callee b idx)))
Proof
  strip_tac >> irule inline_call_site_every >> simp[mk_inst_def] >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  rename1 `MEM j (FST (rewrite_inline_inst _ _ _ _ _))` >>
  Cases_on `j.inst_opcode = ASSIGN \/ j.inst_opcode = JMP` >> fs[EVERY_MEM] >>
  drule_all functionInlinerOriginTheory.rewrite_inline_inst_survivor >> metis_tac[]
QED

Theorem inline_raw_phi_excludes_return[local]:
  oEL b caller.fn_blocks = SOME bb /\
  inliner_phi_labels_closed caller /\ inliner_phi_labels_closed callee /\
  ~MEM r (fn_labels caller) /\ ~MEM r (MAP (STRCAT p) (fn_labels callee)) ==>
  !i. MEM i (fn_insts (SND (inline_call_site p r n caller callee b idx))) /\
      i.inst_opcode = PHI ==> ~MEM (Label r) i.inst_operands
Proof
  strip_tac >>
  `EVERY (\i. i.inst_opcode = ASSIGN \/ i.inst_opcode = JMP \/
           (i.inst_opcode = PHI ==> ~MEM (Label r) i.inst_operands))
       (fn_insts (SND (inline_call_site p r n caller callee b idx)))` suffices_by
    (simp[EVERY_MEM] >> metis_tac[]) >>
  irule (BETA_RULE (Q.INST [`P` |-> `\i. i.inst_opcode = PHI ==> ~MEM (Label r) i.inst_operands`]
    inline_call_site_nonsynth_property)) >> simp[EVERY_MEM] >> conj_tac
  >- (rpt strip_tac >> fs[inliner_phi_labels_closed_def] >> metis_tac[]) >>
  rpt strip_tac >> drule clone_function_inst_origin >> strip_tac >>
  gvs[clone_instruction_def, MEM_MAP] >> Cases_on `y` >>
  gvs[clone_operand_def, AllCaseEqs()] >>
  fs[inliner_phi_labels_closed_def] >> metis_tac[MEM_MAP]
QED

Theorem inline_clone_invoke_restrictions[local]:
  i.inst_operands = Label target::args /\ ALL_DISTINCT i.inst_outputs /\
  (!v. MEM (Var v) args ==> ~MEM v i.inst_outputs) ==>
  ALL_DISTINCT (clone_instruction p labs i).inst_outputs /\
  (!v. MEM (Var v) (TL (clone_instruction p labs i).inst_operands) ==>
       ~MEM v (clone_instruction p labs i).inst_outputs)
Proof
  strip_tac >> simp[clone_instruction_def] >> conj_tac
  >- (irule ALL_DISTINCT_MAP_INJ >> simp[stringTheory.STRCAT_def]) >>
  simp[MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
  rename1 `MEM source args` >> Cases_on `source` >>
  gvs[clone_operand_def, AllCaseEqs(), stringTheory.STRCAT_def] >> metis_tac[]
QED

Theorem inline_one_site_invoke_restrictions:
  inline_one_site caller callee site_id ist = SOME (out,ist') /\
  fn_inst_wf callee /\
  (!j. (MEM j (fn_insts caller) \/ MEM j (fn_insts callee)) /\ j.inst_opcode = INVOKE ==>
       ALL_DISTINCT j.inst_outputs /\
       (!v. MEM (Var v) (TL j.inst_operands) ==> ~MEM v j.inst_outputs)) ==>
  !i. MEM i (fn_insts out) /\ i.inst_opcode = INVOKE ==>
      ALL_DISTINCT i.inst_outputs /\
      (!v. MEM (Var v) (TL i.inst_operands) ==> ~MEM v i.inst_outputs)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >> drule_all inline_one_site_invoke_origin >>
  strip_tac >- metis_tac[] >>
  drule clone_function_inst_origin >> strip_tac >>
  `orig'.inst_opcode = INVOKE` by fs[clone_instruction_def] >>
  `?target args. orig'.inst_operands = Label target::args` by
    (fs[fmpStepStructuralTheory.fn_inst_wf_fn_insts, EVERY_MEM] >>
     `inst_wf orig'` by metis_tac[] >>
     qpat_assum `inst_wf orig'` (mp_tac o REWRITE_RULE [inst_wf_def]) >>
     asm_rewrite_tac[opcode_case_def]) >>
  `ALL_DISTINCT orig'.inst_outputs /\
   (!v. MEM (Var v) args ==> ~MEM v orig'.inst_outputs)` by
    (first_x_assum (qspec_then `orig'` mp_tac) >> simp[]) >>
  drule_all inline_clone_invoke_restrictions >> metis_tac[]
QED

Theorem inline_one_site_instruction_syntax_at:
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  inline_one_site caller callee site ist = SOME (out,ist') /\
  wf_function caller /\ wf_function callee /\
  EVERY (\bb. ~isPREFIX "inl" bb.bb_label \/ ?k. k < ist.is_inline_count /\
    isPREFIX (inline_prefix k) bb.bb_label) caller.fn_blocks /\
  EVERY (\bb. ~isPREFIX "inl" bb.bb_label \/ ?k. k < ist.is_inline_count /\
    isPREFIX (inline_prefix k) bb.bb_label) callee.fn_blocks /\
  fn_inst_wf caller /\ EVERY (inst_shape_ok_at shape) (fn_insts caller) /\
  fn_inst_wf callee /\ EVERY (inst_shape_ok_at shape) (fn_insts callee) /\
  (shape = ShapeO2 ==> !j l. MEM j (fn_insts callee) /\
    MEM j.inst_opcode [OFFSET; CODECOPY] /\ MEM (Label l) j.inst_operands ==>
    ~MEM l (fn_labels callee)) /\
  no_dret callee /\ inliner_phi_labels_closed callee /\
  inliner_phi_labels_closed caller /\
  ~MEM "code_end" (fn_labels callee) /\ ~MEM "runtime_begin" (fn_labels callee) ==>
  fn_inst_wf out /\ EVERY (inst_shape_ok_at shape) (fn_insts out)
Proof
  strip_tac >> drule_all inline_cfg_find_site >> simp[LET_THM] >> strip_tac >>
  drule find_invoke_site_indices >> simp[] >> strip_tac >>
  simp[fmpStepStructuralTheory.fn_inst_wf_fn_insts, GSYM EVERY_CONJ] >> irule inline_fix_phi_syntax >>
  reverse conj_tac >- (irule inline_raw_instruction_syntax >> simp[] >> metis_tac[MEM]) >>
  rpt gen_tac >> strip_tac >> irule inline_raw_phi_excludes_return >>
  simp[MEM_MAP] >> metis_tac[]
QED

Theorem inline_one_site_instruction_syntax:
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  inline_one_site caller callee site ist = SOME (out,ist') /\
  wf_function caller /\ wf_function callee /\
  EVERY (\bb. ~isPREFIX "inl" bb.bb_label \/ ?k. k < ist.is_inline_count /\
    isPREFIX (inline_prefix k) bb.bb_label) caller.fn_blocks /\
  EVERY (\bb. ~isPREFIX "inl" bb.bb_label \/ ?k. k < ist.is_inline_count /\
    isPREFIX (inline_prefix k) bb.bb_label) callee.fn_blocks /\
  fn_inst_wf caller /\ EVERY inst_shape_ok (fn_insts caller) /\
  fn_inst_wf callee /\ EVERY inst_shape_ok (fn_insts callee) /\
  no_dret callee /\ inliner_phi_labels_closed callee /\
  inliner_phi_labels_closed caller /\
  ~MEM "code_end" (fn_labels callee) /\ ~MEM "runtime_begin" (fn_labels callee) ==>
  fn_inst_wf out /\ EVERY inst_shape_ok (fn_insts out)
Proof
  strip_tac >>
  mp_tac (Q.INST [`shape` |-> `ShapeO1`] inline_one_site_instruction_syntax_at) >>
  simp[]
QED

Theorem inline_one_site_no_dret:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  no_dret caller /\ no_dret callee ==> no_dret out
Proof
  simp[dretDesugarDefsTheory.no_dret_def] >> rpt strip_tac >>
  `inst.inst_opcode <> ASSIGN /\ inst.inst_opcode <> JMP /\ inst.inst_opcode <> PHI` by simp[] >>
  drule_all inline_one_site_opcode_origin >> metis_tac[]
QED

Theorem inline_one_site_no_stop_return:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  EVERY (\i. ~MEM i.inst_opcode [STOP; RETURN]) (fn_insts caller) /\
  EVERY (\i. ~MEM i.inst_opcode [STOP; RETURN]) (fn_insts callee) ==>
  EVERY (\i. ~MEM i.inst_opcode [STOP; RETURN]) (fn_insts out)
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  rename1 `MEM j (fn_insts out)` >>
  `j.inst_opcode <> ASSIGN /\ j.inst_opcode <> JMP /\ j.inst_opcode <> PHI` by simp[] >>
  drule_all inline_one_site_opcode_origin >> metis_tac[]
QED

Theorem inline_one_site_entry_function:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  param_layout_ok out /\ param_layout_ok caller /\
  FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts out) = FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts caller) /\
  no_dret caller /\ no_dret callee /\ entry_fn_no_params caller /\ entry_fn_no_return caller ==>
  entry_fn_no_params out /\ entry_fn_no_return out
Proof
  strip_tac >> conj_tac
  >- (`!fn. param_layout_ok fn ==>
         FILTER (\i. is_param_opcode i.inst_opcode) (fn_insts fn) =
         FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts fn)` by
        (rpt strip_tac >> irule inline_param_layout_filter >> simp[]) >>
      fs[entry_fn_no_params_def] >> metis_tac[FILTER_EQ_NIL]) >>
  fs[entry_fn_no_return_def, EVERY_MEM] >>
  `no_dret out` by metis_tac[inline_one_site_no_dret] >>
  fs[dretDesugarDefsTheory.no_dret_def] >> metis_tac[inline_one_site_return_origin]
QED

Theorem inline_label_positions_partition[local]:
  inst_wf i /\ inst_shape_ok i /\ MEM (Label l) i.inst_operands ==>
  i.inst_opcode = JMP \/ i.inst_opcode = JNZ \/ i.inst_opcode = PHI \/
  i.inst_opcode = INVOKE \/ reserved_label l
Proof
  strip_tac >> fs[inst_shape_ok_def] >>
  `!xs. EVERY (\op. ~is_label_operand op) xs ==> ~MEM (Label l) xs` by
    (simp[EVERY_MEM] >> metis_tac[stackPlanTypesTheory.is_label_operand_def]) >>
  Cases_on `i.inst_opcode` >>
  gvs[label_positions_ok_def] >>
  fs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
  gvs[AllCaseEqs(), EVERY_MEM, stackPlanTypesTheory.is_label_operand_def] >>
  rename1 `i.inst_operands = op1 :: op2 :: _` >>
  Cases_on `op2` >>
  gvs[stackPlanTypesTheory.is_label_operand_def, reserved_label_def] >>
  Cases_on `op1` >>
  gvs[stackPlanTypesTheory.is_label_operand_def, reserved_label_def]
QED

Theorem inline_instruction_shapes_label_refs:
  wf_function fn /\ fn_inst_wf fn /\ EVERY inst_shape_ok (fn_insts fn) /\
  inliner_phi_labels_closed fn ==> fn_label_refs_ok fn
Proof
  simp[fn_label_refs_ok_def, fmpStepStructuralTheory.fn_inst_wf_fn_insts, EVERY_MEM] >>
  rpt strip_tac >>
  `inst_wf inst /\ inst_shape_ok inst` by metis_tac[] >>
  drule_all inline_label_positions_partition >> strip_tac >>
  fs[inliner_phi_labels_closed_def] >> metis_tac[inline_wf_branch_labels, MEM]
QED

Theorem inline_instruction_shapes_label_refs_at:
  wf_function fn /\ fn_inst_wf fn /\ EVERY (inst_shape_ok_at shape) (fn_insts fn) /\
  inliner_phi_labels_closed fn ==> fn_label_refs_ok_at shape fn
Proof
  Cases_on `shape`
  >- simp[fn_label_refs_ok_at_def, inline_instruction_shapes_label_refs] >>
  simp[fn_label_refs_ok_at_def, fmpStepStructuralTheory.fn_inst_wf_fn_insts, EVERY_MEM] >>
  rpt strip_tac >>
  `inst_wf inst /\ inst_shape_ok_at ShapeO2 inst` by metis_tac[] >>
  Cases_on `~MEM inst.inst_opcode [DJMP; OFFSET; CODECOPY; ADD]`
  >- (fs[inst_shape_ok_at_regular_opcode] >>
      drule_all inline_label_positions_partition >> strip_tac >>
      fs[inliner_phi_labels_closed_def] >> metis_tac[inline_wf_branch_labels, MEM]) >>
  Cases_on `inst.inst_opcode = DJMP`
  >- (sg `MEM l (fn_labels fn)`
      >- (fs[venomInstTheory.fn_insts_def, MEM_fn_insts_blocks_iff] >>
          sg `bb_well_formed bb` >- fs[wf_function_def] >>
          sg `MEM l (bb_succs bb)`
          >- metis_tac[bb_terminator_label_successor, is_terminator_def] >>
          fs[wf_function_def, fn_succs_closed_def] >> metis_tac[]) >>
      simp[]) >>
  `!xs. EVERY (\op. ~is_label_operand op) xs ==> ~MEM (Label l) xs` by
    (simp[EVERY_MEM] >> metis_tac[stackPlanTypesTheory.is_label_operand_def]) >>
  qpat_x_assum `!e. MEM e (fn_insts fn) ==> inst_wf e` kall_tac >>
  qpat_x_assum `!e. MEM e (fn_insts fn) ==> inst_shape_ok_at ShapeO2 e` kall_tac >>
  fs[MEM] >>
  fs[inst_wf_def, LENGTH_EQ_NUM_compute, inst_shape_ok_at_def] >>
  `reserved_label "code_end" /\ reserved_label "runtime_begin"` by
    simp[reserved_label_def] >>
  qpat_x_assum `o2_label_positions_ok inst` mp_tac >>
  simp[Once o2_label_positions_ok_def] >>
  simp[Once label_positions_ok_def, fn_data_label_operand_def] >>
  rpt (CASE_TAC >> gvs[stackPlanTypesTheory.is_label_operand_def]) >>
  simp[Once label_positions_ok_def] >>
  fs[MEM, stackPlanTypesTheory.is_label_operand_def] >>
  metis_tac[]
QED

Theorem inline_prefix_not_reserved[local]:
  isPREFIX (inline_prefix n) l ==> ~reserved_label l
Proof
  `isPREFIX "inl" (inline_prefix n)` by simp[inline_prefix_def, stringTheory.STRCAT_def] >>
  `isPREFIX "inl" l ==> ~reserved_label l` suffices_by
    metis_tac[rich_listTheory.IS_PREFIX_TRANS] >>
  simp[reserved_label_def] >> Cases_on `l` >> simp[] >>
  Cases_on `t` >> simp[] >> Cases_on `t'` >> simp[]
QED

Theorem inline_one_site_no_reserved_labels:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  EVERY (\bb. ~reserved_label bb.bb_label) caller.fn_blocks ==>
  EVERY (\bb. ~reserved_label bb.bb_label) out.fn_blocks
Proof
  simp[EVERY_MEM, GSYM MEM_MAP, GSYM venomInstTheory.fn_labels_def] >>
  rpt strip_tac >>
  `MEM bb.bb_label (fn_labels out)` by (simp[venomInstTheory.fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  drule_all inline_one_site_label_origin >>
  fs[venomInstTheory.fn_labels_def, MEM_MAP] >>
  metis_tac[inline_prefix_not_reserved]
QED

Theorem inliner_reachable_fn_shape_at:
  inliner_shape_ok_at shape C /\ MEM fn (reachable_ctx C).ctx_functions ==>
  o1_fn_shape_at shape (reachable_ctx C) fn /\ fn_phis_cover_preds fn /\
  fn_defs_reach_uses fn /\ inliner_phi_labels_closed fn
Proof
  Cases_on `shape` >>
  simp[inliner_shape_ok_at_def, inliner_shape_ok_def, o1_ctx_shape_at_def,
       o1_ctx_shape_def, inliner_phi_labels_closed_def, EVERY_MEM] >>
  metis_tac[]
QED

Theorem inline_source_instruction_shape_at[local]:
  inliner_shape_ok_at shape C /\ MEM f (reachable_ctx C).ctx_functions ==>
  wf_function f /\ fn_inst_wf f /\ EVERY (inst_shape_ok_at shape) (fn_insts f) /\
  no_dret f /\ inliner_phi_labels_closed f /\
  ~MEM "code_end" (fn_labels f) /\ ~MEM "runtime_begin" (fn_labels f) /\
  fn_entry_label f = SOME f.fn_name /\ EVERY (\bb. ~reserved_label bb.bb_label) f.fn_blocks
Proof
  strip_tac >> drule_all inliner_reachable_fn_shape_at >> strip_tac >>
  `fn_shape_ok_at shape f /\ wf_function f /\ fn_inst_wf f /\ no_dret f` by
    (Cases_on `shape` >> fs[o1_fn_shape_at_def, o1_fn_shape_def]) >>
  `reserved_label "code_end" /\ reserved_label "runtime_begin"` by
    simp[reserved_label_def] >>
  fs[fn_shape_ok_at_components, fn_labels_def, EVERY_MEM, MEM_MAP] >>
  metis_tac[]
QED

Theorem inliner_reachable_invoke_not_entry_at:
  inliner_shape_ok_at shape C /\
  MEM fn (reachable_ctx C).ctx_functions /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE /\
  inst.inst_operands = Label k :: args ==>
  C.ctx_entry <> SOME k
Proof
  strip_tac >>
  `(reachable_ctx C).ctx_entry = C.ctx_entry` by simp[reachable_ctx_def] >>
  Cases_on `shape` >> fs[inliner_shape_ok_def, inliner_shape_ok_at_def] >>
  metis_tac[]
QED

Theorem inliner_reachable_djmp_entry_at:
  inliner_shape_ok_at shape C /\ MEM fn (reachable_ctx C).ctx_functions /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = DJMP ==>
  C.ctx_entry = SOME fn.fn_name
Proof
  strip_tac >> Cases_on `shape`
  >- (drule_all inliner_reachable_fn_shape_at >> strip_tac >>
      fs[o1_fn_shape_def, fn_shape_ok_def, EVERY_MEM, inst_shape_ok_def] >> metis_tac[]) >>
  `(reachable_ctx C).ctx_entry = C.ctx_entry` by simp[reachable_ctx_def] >>
  fs[inliner_shape_ok_at_def] >> metis_tac[]
QED

Theorem inline_source_data_labels[local]:
  inliner_shape_ok_at ShapeO2 C /\ MEM fn (reachable_ctx C).ctx_functions /\
  MEM j (fn_insts fn) /\ MEM j.inst_opcode [OFFSET; CODECOPY] /\
  MEM (Label l) j.inst_operands ==> ~MEM l (fn_labels fn)
Proof
  strip_tac >>
  drule_all_then (assume_tac o CONJUNCT1) inliner_reachable_fn_shape_at >>
  Cases_on `reserved_label l`
  >- (fs[o1_fn_shape_at_def, fn_shape_ok_at_components, fn_labels_def, EVERY_MEM, MEM_MAP] >>
      metis_tac[]) >>
  `inst_wf j /\ inst_shape_ok_at ShapeO2 j` by
    fs[o1_fn_shape_at_def, fn_shape_ok_at_components,
       fmpStepStructuralTheory.fn_inst_wf_fn_insts, EVERY_MEM] >>
  `fn_data_label_operand j l` by
    (fs[MEM] >>
     fs[inst_wf_def, LENGTH_EQ_NUM_compute, inst_shape_ok_at_def] >>
     qpat_x_assum `o2_label_positions_ok j` mp_tac >>
     simp[Once o2_label_positions_ok_def, fn_data_label_operand_def] >>
     rpt (CASE_TAC >> gvs[MEM, stackPlanTypesTheory.is_label_operand_def]) >>
     simp[Once label_positions_ok_def, stackPlanTypesTheory.is_label_operand_def] >>
     rpt (CASE_TAC >> gvs[MEM, stackPlanTypesTheory.is_label_operand_def])) >>
  qpat_x_assum `inliner_shape_ok_at ShapeO2 C` mp_tac >>
  simp[inliner_shape_ok_at_def] >> metis_tac[]
QED

Theorem inline_source_value_label_at:
  inliner_shape_ok_at shape C /\ MEM fn (reachable_ctx C).ctx_functions /\
  MEM inst (fn_insts fn) /\ ~MEM inst.inst_opcode [DJMP;JMP;JNZ;PHI;INVOKE] /\
  MEM (Label l) inst.inst_operands ==> ~MEM l (fn_labels fn)
Proof
  strip_tac >>
  drule_all_then (assume_tac o CONJUNCT1) inliner_reachable_fn_shape_at >>
  `fn_inst_wf fn /\ fn_shape_ok_at shape fn` by
    (Cases_on `shape` >> fs[o1_fn_shape_at_def, o1_fn_shape_def]) >>
  `inst_wf inst /\ inst_shape_ok_at shape inst` by
    fs[fmpStepStructuralTheory.fn_inst_wf_fn_insts, fn_shape_ok_at_components, EVERY_MEM] >>
  `reserved_label l ==> ~MEM l (fn_labels fn)` by
    (fs[fn_shape_ok_at_components, fn_labels_def, EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
  Cases_on `shape`
  >- (fs[] >> drule_all inline_label_positions_partition >> fs[MEM]) >>
  Cases_on `MEM inst.inst_opcode [OFFSET;CODECOPY]`
  >- (drule_all_then ACCEPT_TAC inline_source_data_labels) >>
  Cases_on `inst.inst_opcode = ADD`
  >- (fs[inst_shape_ok_at_def, inst_wf_def, LENGTH_EQ_NUM_compute] >>
      qpat_x_assum `o2_label_positions_ok inst` mp_tac >>
      simp[Once o2_label_positions_ok_def] >>
      simp[Once label_positions_ok_def] >>
      rpt (CASE_TAC >> gvs[MEM, stackPlanTypesTheory.is_label_operand_def]) >>
      simp[Once label_positions_ok_def, stackPlanTypesTheory.is_label_operand_def] >>
      strip_tac >> gvs[reserved_label_def]) >>
  `inst_shape_ok inst` by
    (mp_tac (Q.INST [`shape` |-> `ShapeO2`] inst_shape_ok_at_regular_opcode) >>
     fs[MEM]) >>
  drule_all inline_label_positions_partition >> fs[MEM]
QED

Theorem inline_one_site_syntax_from_context_at:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\ MEM callee (reachable_ctx C).ctx_functions ==>
  wf_function out /\ fn_inst_wf out /\ EVERY (inst_shape_ok_at shape) (fn_insts out) /\
  fn_entry_label out = SOME out.fn_name /\ fn_label_refs_ok_at shape out /\ no_dret out /\
  inliner_phi_labels_closed out /\ EVERY (\bb. ~reserved_label bb.bb_label) out.fn_blocks /\
  (!i. MEM i (fn_insts out) /\ i.inst_opcode = INVOKE ==>
       ALL_DISTINCT i.inst_outputs /\ (!v. MEM (Var v) (TL i.inst_operands) ==> ~MEM v i.inst_outputs))
Proof
  strip_tac >>
  `MEM caller C.ctx_functions /\ MEM callee C.ctx_functions` by
    fs[reachable_ctx_def, MEM_FILTER] >>
  `wf_function caller /\ wf_function callee` by
    (Cases_on `shape` >> fs[inliner_shape_ok_at_def, inliner_shape_ok_def, EVERY_MEM]) >>
  `wf_function out` by
    (drule_at (Pat `inline_one_site _ _ _ _ = _`) inline_one_site_structure >>
     impl_tac >-
       (fs[site_fresh_fields, EVERY_FLAT, EVERY_MAP, combinTheory.o_DEF,
           EVERY_MEM, Excl "isPREFIX", Excl "isPREFIX_def"] >> metis_tac[]) >>
     simp[]) >>
  `!f. MEM f (reachable_ctx C).ctx_functions ==>
    wf_function f /\ fn_inst_wf f /\ EVERY (inst_shape_ok_at shape) (fn_insts f) /\
    no_dret f /\ inliner_phi_labels_closed f /\
    ~MEM "code_end" (fn_labels f) /\ ~MEM "runtime_begin" (fn_labels f) /\
    fn_entry_label f = SOME f.fn_name /\ EVERY (\bb. ~reserved_label bb.bb_label) f.fn_blocks` by
    metis_tac[inline_source_instruction_shape_at] >>
  qpat_x_assum `!f. MEM f _ ==> _` (fn th =>
    qspec_then `caller` mp_tac th >> qspec_then `callee` mp_tac th) >>
  simp[] >> ntac 2 (disch_then strip_assume_tac) >>
  `caller.fn_blocks <> []` by metis_tac[wf_function_def, fn_has_entry_def] >>
  `fn_entry_label out = fn_entry_label caller` by
    (drule_all inline_one_site_first_label >> strip_tac >>
     fs[fn_entry_label_def, entry_block_def, NULL_EQ]) >>
  `out.fn_name = caller.fn_name` by metis_tac[inline_one_site_name] >>
  drule inline_one_site_cases >>
  disch_then (qx_choosel_then [`b`,`i`,`next`,`raw`] (assume_tac o CONJUNCT1)) >>
  `fn_inst_wf out /\ EVERY (inst_shape_ok_at shape) (fn_insts out)` by
    (irule inline_one_site_instruction_syntax_at >>
     qexistsl_tac [`b`, `callee`, `caller`, `i`, `ist`, `ist'`, `site`] >>
     simp[Excl "isPREFIX", Excl "isPREFIX_def"] >>
     conj_tac >-
       (strip_tac >> gvs[] >> rpt gen_tac >>
        mp_tac (Q.INST [`fn` |-> `callee`] inline_source_data_labels) >> simp[]) >>
     fs[site_fresh_fields, EVERY_MEM, Excl "isPREFIX", Excl "isPREFIX_def"] >>
     metis_tac[]) >>
  `no_dret out /\ inliner_phi_labels_closed out` by
    metis_tac[inline_one_site_no_dret, inline_one_site_phi_labels_closed] >>
  simp[] >> conj_tac >- metis_tac[inline_instruction_shapes_label_refs_at] >>
  conj_tac >- metis_tac[inline_one_site_no_reserved_labels] >>
  rpt gen_tac >> strip_tac >> irule inline_one_site_invoke_restrictions >>
  Cases_on `shape` >> fs[inliner_shape_ok_at_def, inliner_shape_ok_def, EVERY_MEM] >>
  metis_tac[]
QED

Theorem inline_one_site_syntax_from_context:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\ MEM callee (reachable_ctx C).ctx_functions ==>
  wf_function out /\ fn_inst_wf out /\ EVERY inst_shape_ok (fn_insts out) /\
  fn_entry_label out = SOME out.fn_name /\ fn_label_refs_ok out /\ no_dret out /\
  inliner_phi_labels_closed out /\ EVERY (\bb. ~reserved_label bb.bb_label) out.fn_blocks /\
  (!i. MEM i (fn_insts out) /\ i.inst_opcode = INVOKE ==>
       ALL_DISTINCT i.inst_outputs /\ (!v. MEM (Var v) (TL i.inst_operands) ==> ~MEM v i.inst_outputs))
Proof
  mp_tac (Q.INST [`shape` |-> `ShapeO1`] inline_one_site_syntax_from_context_at) >>
  simp[fn_label_refs_ok_at_def]
QED

Theorem inline_da_selected_return_layout:
  inliner_shape_ok C /\ MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) ==>
  !ri. MEM ri (fn_insts callee) /\ (ri.inst_opcode = RET \/ ri.inst_opcode = RETFMP) ==>
    raw_return_user_arity ri = SOME (LENGTH (EL i (EL b caller.fn_blocks).bb_instructions).inst_outputs) /\
    label_positions_ok ri
Proof
  strip_tac >> drule find_invoke_site_indices >>
  simp[] >> rpt (disch_then strip_assume_tac) >>
  `MEM (EL i (EL b caller.fn_blocks).bb_instructions) (fn_insts caller)` by
    metis_tac[fn_insts_def, MEM_fn_insts_blocks, EL_MEM] >>
  gen_tac >> disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >> conj_tac
  >- metis_tac[site_return_arity] >>
  fs[inliner_shape_ok_def, EVERY_MEM] >>
  qpat_assum `!fn. MEM fn _ ==> param_layout_ok fn /\ _`
    (qspec_then `callee` mp_tac) >> simp[] >> strip_tac >>
  qpat_assum `!inst. MEM inst (fn_insts callee) ==> _`
    (qspec_then `ri` mp_tac) >> simp[]
QED

Definition inline_da_caller_view_def:
  inline_da_caller_view tb xs <=>
    LENGTH tb.bb_instructions = LENGTH xs /\
    MAP (\x. x.inst_outputs) tb.bb_instructions = MAP (\x. x.inst_outputs) xs /\
    (!k. k < LENGTH xs /\ (EL k tb.bb_instructions).inst_opcode <> PHI ==>
         EL k tb.bb_instructions = EL k xs)
End

Theorem inline_da_fix_view:
  MEM bb raw.fn_blocks ==>
  ?tb. MEM tb (fix_inline_phis cut r rb raw).fn_blocks /\
       tb.bb_label = bb.bb_label /\
       inline_da_caller_view tb bb.bb_instructions /\
       (~MEM bb.bb_label (bb_succs rb) ==> tb.bb_instructions = bb.bb_instructions)
Proof
  strip_tac >>
  qabbrev_tac `f = \bb. if MEM bb.bb_label (bb_succs rb) then
     bb with bb_instructions := MAP (\i. if i.inst_opcode <> PHI then i
                                     else cfgTransform$subst_label_inst cut r i)
                                    bb.bb_instructions else bb` >>
  `MEM (f bb) (fix_inline_phis cut r rb raw).fn_blocks` by
    (simp[fix_inline_phis_def, GSYM markerTheory.Abbrev_def, MEM_MAP] >> metis_tac[]) >>
  qexists `f bb` >> simp[Abbr `f`] >>
  Cases_on `MEM bb.bb_label (bb_succs rb)` >>
  simp[inline_da_caller_view_def, MAP_MAP_o, combinTheory.o_DEF, MAP_EQ_f, EL_MAP] >>
  simp[cfgTransformTheory.subst_label_inst_def, COND_RAND] >>
  rpt strip_tac >> gvs[EL_MAP] >> BasicProvers.EVERY_CASE_TAC >> gvs[]
QED

Theorem inline_da_block_label:
  MEM bb fn.fn_blocks ==> MEM bb.bb_label (fn_labels fn)
Proof
  simp[fn_labels_def, MEM_MAP] >> metis_tac[]
QED

Theorem inline_da_fix_clone_view:
  MEM bb raw.fn_blocks /\ ~MEM bb.bb_label (bb_succs rb) ==>
  ?tb. MEM tb (fix_inline_phis cut r rb raw).fn_blocks /\
    tb.bb_label = bb.bb_label /\ tb.bb_instructions = bb.bb_instructions
Proof
  metis_tac[inline_da_fix_view]
QED

Theorem inline_da_layout_indexed:
  oEL b caller.fn_blocks = SOME split /\ i + 1 < LENGTH split.bb_instructions /\
  wf_function caller /\ wf_function callee /\
  inline_cfg_namespace caller callee split.bb_label r p ce /\
  raw = SND (inline_call_site p r n caller callee b i) /\
  out = fix_inline_phis split.bb_label r
    <|bb_label := r; bb_instructions := DROP (SUC i) split.bb_instructions|> raw ==>
  ?callpre cont jump. inline_da_caller_layout out split i callpre cont /\
    cont.bb_label = r /\ jump.inst_opcode = JMP /\
    (!v. ~MEM (Var v) jump.inst_operands) /\
    inline_da_caller_view callpre (TAKE i split.bb_instructions ++ [jump]) /\
    inline_da_caller_view cont (DROP (SUC i) split.bb_instructions) /\
    (!bb. MEM bb caller.fn_blocks /\ bb <> split ==>
      ?tb. MEM tb out.fn_blocks /\ tb.bb_label = bb.bb_label /\
           inline_da_caller_view tb bb.bb_instructions) /\
    (!bb. MEM bb callee.fn_blocks ==> ?tb. MEM tb out.fn_blocks /\
      inline_da_clone_layout p (fn_labels callee)
        (rotate_invoke_ops (EL i split.bb_instructions).inst_operands)
        (EL i split.bb_instructions).inst_outputs r bb tb)
Proof
  simp[LET_THM] >> strip_tac >>
  qabbrev_tac `rb = <|bb_label := r; bb_instructions := DROP (SUC i) split.bb_instructions|>` >>
  `MEM split caller.fn_blocks /\ ALL_DISTINCT (fn_labels caller) /\
   ALL_DISTINCT (fn_labels callee) /\ bb_well_formed split` by
    (fs[oEL_THM, wf_function_def, EVERY_MEM] >> metis_tac[EL_MEM]) >>
  `bb_succs rb = bb_succs split` by
    (simp[Abbr `rb`] >> qspecl_then [`split`,`i`,`r`] mp_tac inline_return_succs >> simp[ADD1]) >>
  `lookup_block r raw.fn_blocks = SOME rb` by
    (simp[Abbr `rb`] >> irule inline_call_site_lookup_return >> fs[inline_cfg_namespace_def]) >>
  drule venomExecProofsTheory.lookup_block_MEM >> strip_tac >>
  `?cont. MEM cont out.fn_blocks /\ cont.bb_label = r /\
      inline_da_caller_view cont (DROP (SUC i) split.bb_instructions)` by
    (drule inline_da_fix_view >>
     disch_then (qspecl_then [`rb`,`r`,`split.bb_label`] mp_tac) >>
     fs[Abbr `rb`] >> metis_tac[]) >>
  `?cp jump. MEM cp raw.fn_blocks /\ cp.bb_label = split.bb_label /\
    cp.bb_instructions = TAKE i split.bb_instructions ++ [jump] /\
    jump.inst_opcode = JMP /\ jump.inst_outputs = [] /\ (!v. ~MEM (Var v) jump.inst_operands)` by
    (drule inline_call_site_index_call >>
     disch_then (qspecl_then [`r`,`p`,`n`,`i`,`callee`] mp_tac) >>
     simp[GSYM markerTheory.Abbrev_def] >> strip_tac >>
     qmatch_asmsub_abbrev_tac `SOME (split with bb_instructions := TAKE i split.bb_instructions ++ [jmp])` >>
     qexistsl_tac [`split with bb_instructions := TAKE i split.bb_instructions ++ [jmp]`,`jmp`] >>
     simp[Abbr `jmp`] >> fs[oEL_THM] >> metis_tac[EL_MEM]) >>
  `?callpre. MEM callpre out.fn_blocks /\ callpre.bb_label = split.bb_label /\
      inline_da_caller_view callpre (TAKE i split.bb_instructions ++ [jump])` by
    (rename1 `rawpre.bb_instructions = TAKE i split.bb_instructions ++ [jump]` >>
     qpat_assum `MEM rawpre raw.fn_blocks` (mp_tac o GEN_ALL o MATCH_MP inline_da_fix_view) >>
     disch_then (qspecl_then [`rb`,`r`,`split.bb_label`] mp_tac) >>
     simp[] >> metis_tac[]) >>
  qexistsl_tac [`callpre`,`cont`,`jump`] >> asm_rewrite_tac[] >> conj_tac
  >- (simp[inline_da_caller_layout_def] >> fs[inline_da_caller_view_def] >> metis_tac[]) >>
  conj_tac
  >- (rpt strip_tac >>
      `lookup_block bb.bb_label caller.fn_blocks = SOME bb` by
        metis_tac[venomExecProofsTheory.MEM_lookup_block, fn_labels_def] >>
      `bb.bb_label <> split.bb_label` by metis_tac[makeSsaCurrentCfgTheory.distinct_labels_same_block] >>
      `lookup_block bb.bb_label raw.fn_blocks = SOME bb` by
        (asm_rewrite_tac[] >> irule inline_call_site_lookup_other >> metis_tac[]) >>
      `MEM bb raw.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
      metis_tac[inline_da_fix_view]) >>
  rpt strip_tac >>
  `lookup_block bb.bb_label callee.fn_blocks = SOME bb` by
    metis_tac[venomExecProofsTheory.MEM_lookup_block, fn_labels_def] >>
  `~MEM (STRCAT p bb.bb_label) (fn_labels caller) /\ STRCAT p bb.bb_label <> r` by
    metis_tac[inline_cfg_namespace_def, inline_da_block_label] >>
  drule_all inline_call_site_lookup_clone >>
  disch_then (qspecl_then [`n`,`i`] mp_tac) >> simp[] >> strip_tac >>
  `MEM tb raw.fn_blocks /\ ~MEM tb.bb_label (bb_succs rb)` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM, fn_succs_closed_def, inline_cfg_namespace_def] >>
  drule_all inline_da_fix_clone_view >>
  disch_then (qspecl_then [`r`,`split.bb_label`] mp_tac) >> strip_tac >>
  fs[inline_da_clone_layout_def, rewrite_inline_block_def,
     clone_basic_block_def, pairTheory.UNCURRY] >> metis_tac[]
QED

(* An occurrence of the continuation on an entry path certifies a completed
   clone return, even if the entry path visits the splice more than once. *)

Theorem inline_da_path_visit:
  !path. path <> [] /\ is_fn_path out path /\ HD path <> r /\ MEM r path ==>
    ?l. MEM l (FRONT path) /\ fn_cfg_edge out l r
Proof
  Induct using SNOC_INDUCT >- simp[] >>
  qx_gen_tac `d` >> Cases_on `path = []`
  >- gvs[SNOC_APPEND] >>
  simp[SNOC_APPEND, (SIMP_RULE bool_ss [SNOC_APPEND] cfgNormSupplySimTheory.supply_path_snoc), HD_APPEND_NOT_NIL,
       SIMP_RULE bool_ss [SNOC_APPEND] FRONT_SNOC] >>
  rpt strip_tac
  >- metis_tac[LAST_MEM] >>
  metis_tac[MEM_FRONT_NOT_NIL]
QED

Theorem inline_da_clone_path_front:
  inline_cfg_clone_suffix callee cut p ce path l ==>
  ?q. q <> [] /\ is_fn_path callee q /\ HD q = ce /\ LAST q = l /\
      MEM cut (FRONT path) /\
      (!a. MEM a (FRONT q) ==> MEM (STRCAT p a) (FRONT path))
Proof
  rw[inline_cfg_clone_suffix_def] >> qexists `seg` >>
  simp[FRONT_APPEND_NOT_NIL, LAST_MEM] >>
  Cases_on `seg` using SNOC_CASES >> gvs[SNOC_APPEND, MAP_APPEND,
    SIMP_RULE bool_ss [SNOC_APPEND] FRONT_SNOC, MEM_MAP] >> metis_tac[]
QED

Theorem inline_da_caller_paths:
  inline_cfg_caller_projection caller split.bb_label r (HD path) path lbl /\
  fn_entry_label caller = SOME (HD path) /\
  inline_da_caller_layout out split i callpre cont /\ cont.bb_label = r /\
  (!bb. MEM bb caller.fn_blocks /\ bb <> split ==>
     ?tb. MEM tb out.fn_blocks /\ tb.bb_label = bb.bb_label /\
          inline_da_caller_view tb bb.bb_instructions) ==>
  ?q. inline_da_entry_path caller q lbl /\
      inline_da_caller_past_slots caller out split callpre cont q path
Proof
  rw[inline_cfg_caller_projection_def] >> qexists `cp'` >>
  fs[inline_da_entry_path_def, inline_da_caller_past_slots_def,
     inline_da_caller_layout_def] >> metis_tac[inline_da_caller_view_def]
QED

Theorem inline_da_entry_projection:
  inline_cfg_namespace caller callee cut r p ce /\
  inline_cfg_edges caller callee out cut r p ce exit /\
  fn_entry_label out = fn_entry_label caller /\
  wf_function caller /\ inline_da_entry_path out path l ==>
  inline_cfg_caller_projection caller cut r (HD path) path
    (if MEM l (fn_labels caller) then l else cut) /\
  (l = r ==> MEM cut (FRONT path) /\ MEM r path) /\
  (!k. MEM k (fn_labels callee) /\ l = STRCAT p k ==>
    inline_cfg_clone_suffix callee cut p ce path k) /\ HD path <> r
Proof
  strip_tac >> fs[inline_da_entry_path_def] >>
  `MEM (HD path) (fn_labels caller)` by
    (Cases_on `caller.fn_blocks` >>
     gvs[fn_entry_label_def, entry_block_def, fn_labels_def]) >>
  drule inline_cfg_path_projection >>
  disch_then (qspec_then `HD path` mp_tac) >>
  disch_then (qspec_then `path` mp_tac) >>
  simp[] >> strip_tac >> fs[inline_cfg_namespace_def] >>
  metis_tac[inline_cfg_clone_suffix_cut, LAST_MEM, stringTheory.STRCAT_11]
QED

Theorem inline_da_return_visit_slots:
  inline_cfg_namespace caller callee cut r p ce /\
  inline_cfg_edges caller callee out cut r p ce
    (\l. ?bb. lookup_block l callee.fn_blocks = SOME bb /\ inline_cfg_returns bb) /\
  inline_da_entry_path out path label /\ HD path <> r /\ MEM r path /\
  (!bb. MEM bb callee.fn_blocks ==> ?tb. MEM tb out.fn_blocks /\
    inline_da_clone_layout p (fn_labels callee) args outs r bb tb) /\
  (!ri. MEM ri (fn_insts callee) /\ (ri.inst_opcode = RET \/ ri.inst_opcode = RETFMP) ==>
        raw_return_user_arity ri = SOME (LENGTH outs) /\ label_positions_ok ri) ==>
  inline_da_caller_return_slots out callee p args outs r path
Proof
  strip_tac >> fs[inline_da_entry_path_def] >>
  drule_all inline_da_path_visit >> strip_tac >>
  drule_all inline_cfg_into_return >>
  disch_then (qspec_then `l` mp_tac) >> simp[] >> strip_tac >>
  rename1 `lookup_block cl callee.fn_blocks = SOME bb` >>
  `MEM bb callee.fn_blocks /\ bb.bb_label = cl` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM,
              venomExecProofsTheory.lookup_block_label] >>
  qpat_x_assum `!bb. MEM bb callee.fn_blocks ==> _` (drule_then strip_assume_tac) >>
  qmatch_asmsub_rename_tac `inline_da_clone_layout p _ args outs r bb tb` >>
  fs[inline_cfg_returns_def] >>
  `MEM (LAST bb.bb_instructions) (fn_insts callee)` by
    metis_tac[fn_insts_def, MEM_fn_insts_blocks, LAST_MEM] >>
  fs[inline_da_caller_return_slots_def] >>
  qexistsl_tac [`bb`, `tb`, `LAST bb.bb_instructions`] >>
  metis_tac[inline_da_clone_layout_def, inline_da_clone_return_operands, LAST_MEM]
QED

Theorem inline_da_caller_phi_source:
  inline_cfg_namespace caller callee cut r p ce /\
  inline_cfg_edges caller callee out cut r p ce exit /\
  inliner_phi_labels_closed caller /\
  MEM dest caller.fn_blocks /\ MEM oi dest.bb_instructions /\ oi.inst_opcode = PHI /\
  fn_cfg_edge out a dest.bb_label /\
  MEM (a,v) (MAP (\(l,v). (if l = cut /\ fn_cfg_edge caller cut dest.bb_label
                             then r else l,v)) (phi_pairs oi.inst_operands)) ==>
  ?bb. inline_da_source_point caller bb (LENGTH bb.bb_instructions) v /\
    a = (if bb.bb_label = cut then r else bb.bb_label)
Proof
  strip_tac >> `MEM dest.bb_label (fn_labels caller)` by metis_tac[inline_da_block_label] >>
  drule_all inline_cfg_into_caller >> disch_then (qspec_then `a` mp_tac) >>
  simp[] >> strip_tac >>
  fs[MEM_MAP, pairTheory.EXISTS_PROD] >>
  rename1 `MEM (old,v) (phi_pairs oi.inst_operands)` >>
  `MEM old (fn_labels caller)` by
    metis_tac[cfgNormBaseTheory.phi_pairs_mem_label, inliner_phi_labels_closed_def,
              fn_insts_def, MEM_fn_insts_blocks] >>
  `fn_cfg_edge caller old dest.bb_label /\ a = (if old = cut then r else old)` by
    (fs[inline_cfg_namespace_def, AllCaseEqs()] >> metis_tac[inline_cfg_edge_labels]) >>
  `?bb. MEM bb caller.fn_blocks /\ bb.bb_label = old` by
    (qpat_x_assum `MEM old (fn_labels caller)` mp_tac >>
     simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  qexists `bb` >> simp[inline_da_source_point_def] >> metis_tac[]
QED

Theorem inline_da_clone_phi_source:
  inline_cfg_namespace caller callee cut r p ce /\
  inline_cfg_edges caller callee out cut r p ce exit /\
  wf_function callee /\ first_block_no_phi callee /\
  ce = (HD callee.fn_blocks).bb_label /\
  MEM dest callee.fn_blocks /\ MEM ci dest.bb_instructions /\ ci.inst_opcode = PHI /\
  fn_cfg_edge out a (STRCAT p dest.bb_label) /\
  MEM (a,v) (MAP (\(l,v). (STRCAT p l, STRCAT p v)) (phi_pairs ci.inst_operands)) ==>
  ?bb x. inline_da_source_point callee bb (LENGTH bb.bb_instructions) x /\
          a = STRCAT p bb.bb_label /\ v = STRCAT p x
Proof
  strip_tac >> `MEM dest.bb_label (fn_labels callee)` by metis_tac[inline_da_block_label] >>
  drule_all inline_cfg_into_clone >> disch_then (qspec_then `a` mp_tac) >>
  simp[] >> strip_tac
  >- (`MEM (HD callee.fn_blocks) callee.fn_blocks` by (Cases_on `callee.fn_blocks` >> gvs[]) >>
      `dest = HD callee.fn_blocks` by metis_tac[venomExecProofsTheory.same_label_same_block] >>
      gvs[first_block_no_phi_def, EVERY_MEM] >> metis_tac[]) >>
  fs[MEM_MAP, pairTheory.EXISTS_PROD, stringTheory.STRCAT_11] >>
  rename1 `fn_cfg_edge callee old dest.bb_label` >>
  `?bb. MEM bb callee.fn_blocks /\ bb.bb_label = old` by
    (qpat_x_assum `fn_cfg_edge callee old dest.bb_label` mp_tac >>
     simp[fn_cfg_edge_def] >> metis_tac[]) >>
  qexists `bb` >> simp[inline_da_source_point_def] >> metis_tac[]
QED

Theorem inline_da_phi_source:
  inline_cfg_namespace caller callee cut r p (HD callee.fn_blocks).bb_label /\
  inline_cfg_edges caller callee out cut r p (HD callee.fn_blocks).bb_label exit /\
  inline_cfg_phi_origins caller callee out cut r p /\
  inliner_phi_labels_closed caller /\ wf_function callee /\ first_block_no_phi callee /\
  inline_da_target_point out tb (LENGTH tb.bb_instructions) v ==>
  (?bb. inline_da_source_point caller bb (LENGTH bb.bb_instructions) v /\
        tb.bb_label = (if bb.bb_label = cut then r else bb.bb_label)) \/
  (?bb x. inline_da_source_point callee bb (LENGTH bb.bb_instructions) x /\
          tb.bb_label = STRCAT p bb.bb_label /\ v = STRCAT p x)
Proof
  strip_tac >>
  qpat_x_assum `inline_da_target_point _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inline_da_target_point_def, inline_da_source_point_def]) >>
  qpat_x_assum `inline_cfg_phi_origins _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inline_cfg_phi_origins_def]) >>
  first_x_assum (drule_all_then strip_assume_tac)
  >- (disj1_tac >> irule inline_da_caller_phi_source >> metis_tac[]) >>
  disj2_tac >> irule inline_da_clone_phi_source >> metis_tac[]
QED

Theorem inline_da_target_point_cases:
  inline_da_target_point out tb j v ==>
  (j < LENGTH tb.bb_instructions /\
   (EL j tb.bb_instructions).inst_opcode <> PHI /\
   MEM (Var v) (EL j tb.bb_instructions).inst_operands) \/
  j = LENGTH tb.bb_instructions
Proof
  simp[inline_da_target_point_def, inline_da_source_point_def] >> metis_tac[]
QED

Theorem inline_da_clone_end_projection:
  (!cb. MEM cb callee.fn_blocks ==> ?ob. MEM ob out.fn_blocks /\
    inline_da_clone_layout p (fn_labels callee) args outs ret cb ob) /\
  (!l. MEM l (FRONT q) ==> MEM (STRCAT p l) (FRONT path)) /\
  inline_da_entry_path callee q bb.bb_label /\ fn_inst_wf callee /\
  MEM bb callee.fn_blocks /\ inline_da_clone_layout p (fn_labels callee) args outs ret bb tb ==>
  inline_da_cut_projection callee out (STRCAT p) bb (LENGTH bb.bb_instructions)
     tb (LENGTH tb.bb_instructions) q path
Proof
  strip_tac >> irule inline_da_clone_cut_projection >>
  simp[] >> qexistsl_tac [`args`,`outs`,`ret`] >> simp[] >>
  fs[inline_da_clone_layout_def] >> metis_tac[LENGTH_MAP, LESS_EQ_REFL]
QED

Theorem inline_da_path_interfaces:
  inline_cfg_namespace caller callee split.bb_label r p (HD callee.fn_blocks).bb_label /\
  inline_cfg_edges caller callee out split.bb_label r p (HD callee.fn_blocks).bb_label
    (\l. ?bb. lookup_block l callee.fn_blocks = SOME bb /\ inline_cfg_returns bb) /\
  fn_entry_label out = fn_entry_label caller /\ wf_function caller /\ wf_function callee /\
  inline_da_entry_path out path lbl /\
  inline_da_caller_layout out split i callpre cont /\ cont.bb_label = r /\
  (!bb. MEM bb caller.fn_blocks /\ bb <> split ==>
     ?tb. MEM tb out.fn_blocks /\ tb.bb_label = bb.bb_label /\
          inline_da_caller_view tb bb.bb_instructions) /\
  (!bb. MEM bb callee.fn_blocks ==> ?tb. MEM tb out.fn_blocks /\
    inline_da_clone_layout p (fn_labels callee) args outs r bb tb) /\
  (!ri. MEM ri (fn_insts callee) /\ (ri.inst_opcode = RET \/ ri.inst_opcode = RETFMP) ==>
        raw_return_user_arity ri = SOME (LENGTH outs) /\ label_positions_ok ri) ==>
  (?q. inline_da_entry_path caller q (if MEM lbl (fn_labels caller) then lbl else split.bb_label) /\
    inline_da_caller_past_slots caller out split callpre cont q path /\
    (MEM split.bb_label (FRONT q) ==> inline_da_caller_return_slots out callee p args outs r path)) /\
  (lbl = r ==> MEM callpre.bb_label (FRONT path) /\
    inline_da_caller_return_slots out callee p args outs r path) /\
  (!bb. MEM bb callee.fn_blocks /\ lbl = STRCAT p bb.bb_label ==>
    ?seg. inline_da_entry_path callee seg bb.bb_label /\ MEM callpre.bb_label (FRONT path) /\
          (!a. MEM a (FRONT seg) ==> MEM (STRCAT p a) (FRONT path)))
Proof
  strip_tac >> drule_all inline_da_entry_projection >> strip_tac >>
  `fn_entry_label caller = SOME (HD path)` by metis_tac[inline_da_entry_path_def] >>
  drule_all inline_da_caller_paths >> strip_tac >>
  `MEM r path ==> inline_da_caller_return_slots out callee p args outs r path` by
    (strip_tac >> irule inline_da_return_visit_slots >> metis_tac[]) >>
  `callpre.bb_label = split.bb_label` by metis_tac[inline_da_caller_layout_def] >>
  conj_tac
  >- (qexists `q` >> simp[] >>
      fs[inline_da_caller_past_slots_def] >> metis_tac[inline_da_entry_path_def, MEM_FRONT_NOT_NIL]) >>
  conj_tac >- metis_tac[] >>
  rpt strip_tac >>
  `inline_cfg_clone_suffix callee split.bb_label p (HD callee.fn_blocks).bb_label path bb.bb_label` by
    metis_tac[inline_da_block_label] >>
  drule inline_da_clone_path_front >> strip_tac >> qexists `q'` >>
  `fn_entry_label callee = SOME (HD callee.fn_blocks).bb_label` by
    (Cases_on `callee.fn_blocks` >> gvs[wf_function_def, fn_has_entry_def,
                                       fn_entry_label_def, entry_block_def]) >>
  simp[inline_da_entry_path_def]
QED

Theorem inline_da_view_ordinary:
  inline_da_caller_view tb xs /\ j < LENGTH tb.bb_instructions /\
  (EL j tb.bb_instructions).inst_opcode <> PHI /\
  MEM (Var v) (EL j tb.bb_instructions).inst_operands ==>
  j < LENGTH xs /\ (EL j xs).inst_opcode <> PHI /\ MEM (Var v) (EL j xs).inst_operands
Proof
  rw[inline_da_caller_view_def] >> metis_tac[]
QED

Theorem inline_da_prefix_point:
  inline_da_caller_view tb (TAKE i bb.bb_instructions ++ [jump]) /\
  i < LENGTH bb.bb_instructions /\ MEM bb caller.fn_blocks /\
  (~MEM (Var v) jump.inst_operands) /\
  j < LENGTH tb.bb_instructions /\ (EL j tb.bb_instructions).inst_opcode <> PHI /\
  MEM (Var v) (EL j tb.bb_instructions).inst_operands ==>
  j <= i /\ inline_da_source_point caller bb j v
Proof
  strip_tac >> drule_all inline_da_view_ordinary >> strip_tac >>
  `i <= LENGTH bb.bb_instructions` by decide_tac >>
  `LENGTH (TAKE i bb.bb_instructions) = i` by simp[LENGTH_TAKE_EQ] >>
  Cases_on `j < i`
  >- (fs[EL_APPEND_EQN, EL_TAKE, inline_da_source_point_def] >> decide_tac) >>
  `j = i` by (fs[] >> decide_tac) >> gvs[EL_APPEND_EQN]
QED

Theorem inline_da_cont_point:
  inline_da_caller_view tb (DROP (SUC i) bb.bb_instructions) /\
  MEM bb caller.fn_blocks /\ j < LENGTH tb.bb_instructions /\
  (EL j tb.bb_instructions).inst_opcode <> PHI /\
  MEM (Var v) (EL j tb.bb_instructions).inst_operands ==>
  inline_da_source_point caller bb (SUC i + j) v
Proof
  strip_tac >> drule_all inline_da_view_ordinary >>
  simp[inline_da_source_point_def, EL_DROP, LENGTH_DROP] >>
  strip_tac >> `SUC i + j < LENGTH bb.bb_instructions` by decide_tac >> fs[EL_DROP]
QED

Theorem inline_da_other_point:
  inline_da_caller_view tb bb.bb_instructions /\ MEM bb caller.fn_blocks /\
  j < LENGTH tb.bb_instructions /\ (EL j tb.bb_instructions).inst_opcode <> PHI /\
  MEM (Var v) (EL j tb.bb_instructions).inst_operands ==>
  inline_da_source_point caller bb j v
Proof
  strip_tac >> drule_all inline_da_view_ordinary >> simp[inline_da_source_point_def]
QED

(* Choose the source cut by the target block's region.  For a PHI this
   classifies the predecessor block, not the block holding the PHI. *)

Theorem inline_da_source_cases:
  inline_cfg_namespace caller callee split.bb_label r p (HD callee.fn_blocks).bb_label /\
  inline_cfg_edges caller callee out split.bb_label r p (HD callee.fn_blocks).bb_label exit /\
  inline_cfg_phi_origins caller callee out split.bb_label r p /\
  inliner_phi_labels_closed caller /\ wf_function caller /\ wf_function callee /\
  first_block_no_phi callee /\ MEM split caller.fn_blocks /\
  ALL_DISTINCT (fn_labels out) /\
  fn_labels out = fn_labels caller ++ [r] ++ MAP (STRCAT p) (fn_labels callee) /\
  inline_da_caller_layout out split i callpre cont /\ i < LENGTH split.bb_instructions /\
  cont.bb_label = r /\ ~MEM (Var v) jump.inst_operands /\
  inline_da_caller_view callpre (TAKE i split.bb_instructions ++ [jump]) /\
  inline_da_caller_view cont (DROP (SUC i) split.bb_instructions) /\
  (!bb. MEM bb caller.fn_blocks /\ bb <> split ==>
     ?tb. MEM tb out.fn_blocks /\ tb.bb_label = bb.bb_label /\
          inline_da_caller_view tb bb.bb_instructions) /\
  (!bb. MEM bb callee.fn_blocks ==> ?tb. MEM tb out.fn_blocks /\
    inline_da_clone_layout p (fn_labels callee) args outs r bb tb) /\
  inline_da_target_point out tb j v ==>
  (tb = callpre /\ j <= i /\ inline_da_source_point caller split j v) \/
  (tb = cont /\ j <= LENGTH cont.bb_instructions /\
    inline_da_source_point caller split (SUC i + j) v) \/
  (?bb. MEM bb caller.fn_blocks /\ bb <> split /\ tb.bb_label = bb.bb_label /\
    inline_da_caller_view tb bb.bb_instructions /\ j <= LENGTH bb.bb_instructions /\
    inline_da_source_point caller bb j v) \/
  (?bb. MEM bb callee.fn_blocks /\ inline_da_clone_layout p (fn_labels callee) args outs r bb tb /\
     ((j < LENGTH tb.bb_instructions /\ (EL j tb.bb_instructions).inst_opcode <> PHI /\
       MEM (Var v) (EL j tb.bb_instructions).inst_operands) \/
      (j = LENGTH tb.bb_instructions /\ ?x. v = STRCAT p x /\
         inline_da_source_point callee bb (LENGTH bb.bb_instructions) x)))
Proof
  strip_tac >>
  `MEM tb out.fn_blocks` by fs[inline_da_target_point_def, inline_da_source_point_def] >>
  `MEM callpre out.fn_blocks /\ MEM cont out.fn_blocks /\
   callpre.bb_label = split.bb_label` by fs[inline_da_caller_layout_def] >>
  drule inline_da_target_point_cases >> strip_tac
  >- (Cases_on `tb = callpre` >- metis_tac[inline_da_prefix_point] >>
      Cases_on `tb = cont` >- metis_tac[inline_da_cont_point, LESS_IMP_LESS_OR_EQ] >>
      disj2_tac >> disj2_tac >>
      `tb.bb_label <> r /\ tb.bb_label <> split.bb_label` by metis_tac[makeSsaCurrentCfgTheory.distinct_labels_same_block] >>
      Cases_on `MEM tb.bb_label (fn_labels caller)`
      >- (`?bb. MEM bb caller.fn_blocks /\ tb.bb_label = bb.bb_label` by
            (qpat_assum `MEM tb.bb_label (fn_labels caller)` mp_tac >>
             simp_tac (srw_ss()) [fn_labels_def, MEM_MAP] >> metis_tac[]) >>
          `inline_da_caller_view tb bb.bb_instructions` by metis_tac[makeSsaCurrentCfgTheory.distinct_labels_same_block] >>
          `j <= LENGTH bb.bb_instructions` by fs[inline_da_caller_view_def] >>
          metis_tac[inline_da_other_point]) >>
      `?bb. MEM bb callee.fn_blocks /\ tb.bb_label = STRCAT p bb.bb_label` by
        (qpat_assum `MEM tb out.fn_blocks` (mp_tac o MATCH_MP inline_da_block_label) >>
         asm_rewrite_tac[MEM_APPEND, MEM] >>
         simp[MEM_MAP, fn_labels_def] >> metis_tac[]) >>
      metis_tac[makeSsaCurrentCfgTheory.distinct_labels_same_block, inline_da_clone_layout_def]) >>
  qpat_x_assum `j = LENGTH tb.bb_instructions` SUBST_ALL_TAC >>
  drule_all inline_da_phi_source >> strip_tac
  >- (rename1 `inline_da_source_point caller src (LENGTH src.bb_instructions) v` >>
      `MEM src caller.fn_blocks` by fs[inline_da_source_point_def] >>
      Cases_on `src = split`
      >- (`tb = cont` by metis_tac[makeSsaCurrentCfgTheory.distinct_labels_same_block] >>
          disj2_tac >> disj1_tac >> simp[] >>
          `LENGTH cont.bb_instructions = LENGTH split.bb_instructions - SUC i` by
            fs[inline_da_caller_view_def] >>
          `LENGTH cont.bb_instructions + SUC i = LENGTH split.bb_instructions` by decide_tac >>
          metis_tac[]) >>
      `src.bb_label <> split.bb_label` by
        metis_tac[venomExecProofsTheory.same_label_same_block] >>
      `tb.bb_label = src.bb_label` by fs[] >>
      `inline_da_caller_view tb src.bb_instructions` by metis_tac[makeSsaCurrentCfgTheory.distinct_labels_same_block] >>
      `LENGTH tb.bb_instructions = LENGTH src.bb_instructions` by fs[inline_da_caller_view_def] >>
      metis_tac[LESS_EQ_REFL]) >>
  rename1 `inline_da_source_point callee src (LENGTH src.bb_instructions) x` >>
  `MEM src callee.fn_blocks` by fs[inline_da_source_point_def] >>
  `inline_da_clone_layout p (fn_labels callee) args outs r src tb` by
    metis_tac[makeSsaCurrentCfgTheory.distinct_labels_same_block, inline_da_clone_layout_def] >>
  metis_tac[]
QED

Theorem inline_da_join:
  inline_cfg_namespace caller callee split.bb_label r p (HD callee.fn_blocks).bb_label /\
  inline_cfg_edges caller callee out split.bb_label r p (HD callee.fn_blocks).bb_label
    (\l. ?bb. lookup_block l callee.fn_blocks = SOME bb /\ inline_cfg_returns bb) /\
  inline_cfg_phi_origins caller callee out split.bb_label r p /\
  inliner_phi_labels_closed caller /\ wf_function caller /\ wf_function callee /\
  fn_defs_reach_uses caller /\ fn_defs_reach_uses callee /\ fn_inst_wf callee /\
  fn_entry_label out = fn_entry_label caller /\ first_block_no_phi callee /\ MEM split caller.fn_blocks /\
  ALL_DISTINCT (fn_labels out) /\
  fn_labels out = fn_labels caller ++ [r] ++ MAP (STRCAT p) (fn_labels callee) /\
  inline_da_caller_layout out split i callpre cont /\ i < LENGTH split.bb_instructions /\
  (EL i split.bb_instructions).inst_opcode = INVOKE /\
  cont.bb_label = r /\ (!v. ~MEM (Var v) jump.inst_operands) /\
  inline_da_caller_view callpre (TAKE i split.bb_instructions ++ [jump]) /\
  inline_da_caller_view cont (DROP (SUC i) split.bb_instructions) /\
  (!bb. MEM bb caller.fn_blocks /\ bb <> split ==>
     ?tb. MEM tb out.fn_blocks /\ tb.bb_label = bb.bb_label /\
          inline_da_caller_view tb bb.bb_instructions) /\
  args = rotate_invoke_ops (EL i split.bb_instructions).inst_operands /\
  outs = (EL i split.bb_instructions).inst_outputs /\
  (!bb. MEM bb callee.fn_blocks ==> ?tb. MEM tb out.fn_blocks /\
    inline_da_clone_layout p (fn_labels callee) args outs r bb tb) /\
  (!ri. MEM ri (fn_insts callee) /\ (ri.inst_opcode = RET \/ ri.inst_opcode = RETFMP) ==>
        raw_return_user_arity ri = SOME (LENGTH outs) /\ label_positions_ok ri) ==>
  fn_defs_reach_uses out
Proof
  strip_tac >> irule inline_splice_defs_from_paths >>
  qexistsl_tac [`callee`,`caller`,`p`] >> simp[] >> rpt gen_tac >> strip_tac >>
  `~MEM (Var v) jump.inst_operands` by simp[] >>
  drule_all inline_da_path_interfaces >> strip_tac >>
  drule_all inline_da_source_cases >> strip_tac
  >- (disj1_tac >> qexistsl_tac [`split`,`j`,`q`] >> simp[] >>
      `callpre.bb_label = split.bb_label` by metis_tac[inline_da_caller_layout_def] >>
      `inline_da_entry_path caller q split.bb_label` by fs[] >>
      irule inline_da_caller_prefix_projection >> metis_tac[])
  >- (disj1_tac >> qexistsl_tac [`split`,`SUC i + j`,`q`] >> simp[] >>
      `~MEM cont.bb_label (fn_labels caller)` by metis_tac[inline_cfg_namespace_def] >>
      `inline_da_entry_path caller q split.bb_label` by (fs[] >> metis_tac[]) >>
      pure_once_rewrite_tac [Q.SPECL [`j`,`SUC i`] ADD_COMM] >>
      irule inline_da_caller_cont_projection >> metis_tac[])
  >- (disj1_tac >> qexistsl_tac [`bb`,`j`,`q`] >> simp[] >>
      `MEM bb.bb_label (fn_labels caller)` by metis_tac[inline_da_block_label] >>
      `inline_da_entry_path caller q bb.bb_label` by fs[] >>
      irule inline_da_caller_other_projection >>
      metis_tac[inline_da_caller_view_def]) >>
  `tb.bb_label = STRCAT p bb.bb_label` by metis_tac[inline_da_clone_layout_def] >>
  qpat_x_assum `!bb. MEM bb callee.fn_blocks /\ _ ==> ?seg. _`
    (qspec_then `bb` mp_tac) >> simp[] >> strip_tac
  >- (drule_all inline_da_clone_nonparam_route >> strip_tac
      >- (disj1_tac >> qexistsl_tac [`split`,`i`,`q`] >>
          `~MEM tb.bb_label (fn_labels caller)` by
            metis_tac[inline_cfg_namespace_def, inline_da_block_label] >>
          `inline_da_entry_path caller q split.bb_label` by fs[] >>
          irule inline_da_clone_param_route >> metis_tac[]) >>
      metis_tac[]) >>
  disj2_tac >> qexistsl_tac [`bb`,`LENGTH bb.bb_instructions`,`seg`] >>
  simp[] >> irule inline_da_clone_end_projection >> metis_tac[]
QED

Theorem inline_one_site_defs_reach_uses:
  inline_one_site caller callee site_id ist = SOME (out,ist') /\
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions ==>
  fn_defs_reach_uses out
Proof
  strip_tac >>
  `wf_function caller /\ wf_function callee /\ fn_inst_wf callee /\
   fn_defs_reach_uses caller /\ fn_defs_reach_uses callee /\ first_block_no_phi callee` by
    (fs[inliner_shape_ok_def, o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >> metis_tac[]) >>
  `inliner_phi_labels_closed caller` by metis_tac[inliner_input_phi_labels_closed] >>
  drule_all inline_one_site_cfg_transport >> simp[LET_THM] >> strip_tac >>
  drule_all inline_cfg_find_site_fresh >> simp_tac (srw_ss()) [LET_THM] >> strip_tac >>
  `!ri. MEM ri (fn_insts callee) /\ (ri.inst_opcode = RET \/ ri.inst_opcode = RETFMP) ==>
       raw_return_user_arity ri = SOME (LENGTH (EL i (EL b caller.fn_blocks).bb_instructions).inst_outputs) /\
       label_positions_ok ri` by
    (rpt gen_tac >> disch_tac >> metis_tac[inline_da_selected_return_layout]) >>
  qabbrev_tac `split = EL b caller.fn_blocks` >>
  qabbrev_tac `p = inline_prefix ist.is_inline_count` >>
  qabbrev_tac `r = return_block_label p ist.is_label_counter` >>
  qabbrev_tac `raw = SND (inline_call_site p r ist.is_next_inst_id caller callee b i)` >>
  `raw = SND (inline_call_site p r ist.is_next_inst_id caller callee b i)` by simp[Abbr `raw`] >>
  `MEM split caller.fn_blocks /\ i < LENGTH split.bb_instructions` by
    (qpat_x_assum `oEL b caller.fn_blocks = SOME split` mp_tac >>
     simp_tac (srw_ss()) [oEL_THM, AllCaseEqs()] >>
     metis_tac[EL_MEM, DECIDE ``n + 1 < m ==> n < m``]) >>
  `?callpre cont jump. inline_da_caller_layout out split i callpre cont /\
    cont.bb_label = r /\ (!v. ~MEM (Var v) jump.inst_operands) /\
    inline_da_caller_view callpre (TAKE i split.bb_instructions ++ [jump]) /\
    inline_da_caller_view cont (DROP (SUC i) split.bb_instructions) /\
    (!bb. MEM bb caller.fn_blocks /\ bb <> split ==>
      ?tb. MEM tb out.fn_blocks /\ tb.bb_label = bb.bb_label /\
           inline_da_caller_view tb bb.bb_instructions) /\
    (!bb. MEM bb callee.fn_blocks ==> ?tb. MEM tb out.fn_blocks /\
      inline_da_clone_layout p (fn_labels callee)
        (rotate_invoke_ops (EL i split.bb_instructions).inst_operands)
        (EL i split.bb_instructions).inst_outputs r bb tb)` by
    (drule_all inline_da_layout_indexed >> simp_tac (srw_ss()) [LET_THM] >> metis_tac[]) >>
  qpat_x_assum `out = fix_inline_phis _ _ _ _`
    (fn th => pure_once_rewrite_tac[GSYM th]) >>
  irule inline_da_join >> asm_rewrite_tac[] >>
  qexistsl_tac [`rotate_invoke_ops (EL i split.bb_instructions).inst_operands`,
    `callee`,`caller`,`callpre`,`cont`,`i`,`jump`, `(EL i split.bb_instructions).inst_outputs`,
    `p`,`r`,`split`] >> asm_rewrite_tac[]
QED

Triviality inline_copy_phi_match:
  MEM j (fn_insts dst) /\ MEM v i.inst_outputs /\
  j.inst_opcode = i.inst_opcode /\ j.inst_outputs = i.inst_outputs /\
  (!u. MEM (Var u) j.inst_operands <=> MEM (Var u) i.inst_operands) /\
  (i.inst_opcode <> PHI ==> j = i) /\
  ((i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u]) \/
   (i.inst_opcode = PHI /\ MEM (Var u) i.inst_operands)) /\
  copy_phi_var seed dst u ==>
  copy_phi_var seed dst v
Proof
  strip_tac
  >- (`j = i` by simp[] >> metis_tac[cj 2 copy_phi_var_rules]) >>
  metis_tac[cj 3 copy_phi_var_rules]
QED

val copy_phi_transport_step_tac =
  `copy_phi_var seed dst u` by
    (qpat_assum `!dst. _ ==> copy_phi_var seed dst u`
       (qspec_then `dst` mp_tac) >>
     (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >>
     disch_then ACCEPT_TAC);

Triviality inline_copy_phi_transport:
  !seed src x. copy_phi_var seed src x ==>
  !dst.
    (!i v. MEM i (fn_insts src) /\ i.inst_opcode = seed /\ MEM v i.inst_outputs ==>
           copy_phi_var seed dst v) /\
    (!i v u. MEM i (fn_insts src) /\ MEM v i.inst_outputs /\
       MEM (Var u) i.inst_operands /\ copy_phi_var seed src v /\
       copy_phi_var seed dst u ==>
       ?j. MEM j (fn_insts dst) /\ j.inst_opcode = i.inst_opcode /\
           j.inst_outputs = i.inst_outputs /\
           (!w. MEM (Var w) j.inst_operands <=> MEM (Var w) i.inst_operands) /\
           (i.inst_opcode <> PHI ==> j = i)) ==>
    copy_phi_var seed dst x
Proof
  Induct_on `copy_phi_var` >> rpt strip_tac
  >- metis_tac[]
  >- (rename1 `copy_phi_var seed src u` >>
      copy_phi_transport_step_tac >>
      `copy_phi_var seed src x` by metis_tac[cj 2 copy_phi_var_rules] >>
      qpat_assum `!i v w. MEM i _ /\ _ ==> ?j. _`
        (qspecl_then [`inst`, `x`, `u`] mp_tac) >> simp[] >> strip_tac >>
      metis_tac[inline_copy_phi_match]) >>
  rename1 `MEM (Var u) inst.inst_operands` >>
  copy_phi_transport_step_tac >>
  `copy_phi_var seed src x` by metis_tac[cj 3 copy_phi_var_rules] >>
  qpat_assum `!i v w. MEM i _ /\ _ ==> ?j. _`
    (qspecl_then [`inst`, `x`, `u`] mp_tac) >> simp[] >> strip_tac >>
  metis_tac[inline_copy_phi_match]
QED

Triviality inline_writer_filter_single:
  ALL_DISTINCT xs /\ MEM x xs /\ P x /\ (!y. MEM y xs /\ P y ==> y = x) ==>
  LENGTH (FILTER P xs) = 1
Proof
  strip_tac >>
  `FILTER P xs = FILTER ($= x) xs` by
    (simp[rich_listTheory.FILTER_EQ] >> metis_tac[]) >>
  `FILTER ($= x) xs = [x]` by metis_tac[ALL_DISTINCT_FILTER] >> simp[]
QED

Triviality inline_writer_filter_unique:
  LENGTH (FILTER P xs) = 1 /\ MEM a xs /\ P a /\ MEM b xs /\ P b ==> a = b
Proof
  simp[LENGTH_EQ_NUM_compute] >> strip_tac >>
  `MEM a (FILTER P xs) /\ MEM b (FILTER P xs)` by simp[MEM_FILTER] >>
  gvs[]
QED

Triviality inline_retpc_transport:
  retpc_var src x /\
  (!i v. MEM i (fn_insts src) /\ i.inst_opcode = RETPC_PARAM /\ MEM v i.inst_outputs ==>
         retpc_var dst v) /\
  (!i v u. MEM i (fn_insts src) /\ MEM v i.inst_outputs /\
     MEM (Var u) i.inst_operands /\ retpc_var src v /\ retpc_var dst u ==>
     ?j. MEM j (fn_insts dst) /\ j.inst_opcode = i.inst_opcode /\
         j.inst_outputs = i.inst_outputs /\
         (!w. MEM (Var w) j.inst_operands <=> MEM (Var w) i.inst_operands) /\
         (i.inst_opcode <> PHI ==> j = i)) ==>
  retpc_var dst x
Proof
  simp[retpc_var_def] >> strip_tac >>
  drule inline_copy_phi_transport >> disch_then (qspec_then `dst` mp_tac) >>
  (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >> disch_then ACCEPT_TAC
QED

Triviality inline_retpc_seed:
  MEM i (fn_insts f) /\ i.inst_opcode = RETPC_PARAM /\ MEM v i.inst_outputs ==>
  retpc_var f v
Proof
  simp[retpc_var_def] >> metis_tac[cj 1 copy_phi_var_rules]
QED

Triviality inline_param_writers_from_matches:
  fn_inst_ids_distinct out /\
  (!p. MEM p (fn_insts out) /\ p.inst_opcode = PARAM ==>
       ?q. MEM q (fn_insts caller) /\ q.inst_opcode = PARAM /\
           p.inst_id = q.inst_id /\ p.inst_outputs = q.inst_outputs) /\
  (!q i x. MEM q (fn_insts caller) /\ q.inst_opcode = PARAM /\ MEM x q.inst_outputs /\
          MEM i (fn_insts out) /\ MEM x i.inst_outputs ==>
       ?j. MEM j (fn_insts caller) /\ i.inst_id = j.inst_id /\ MEM x j.inst_outputs) /\
  (!p x. MEM p (fn_insts caller) /\ p.inst_opcode = PARAM /\ MEM x p.inst_outputs ==>
         LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts caller)) = 1) ==>
  !p x. MEM p (fn_insts out) /\ p.inst_opcode = PARAM /\ MEM x p.inst_outputs ==>
        LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts out)) = 1
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_assum `!p. MEM p (fn_insts out) /\ _ ==> _`
    (qspec_then `p` mp_tac) >> (impl_tac >- simp[]) >> strip_tac >>
  `MEM x q.inst_outputs` by metis_tac[] >>
  `LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts caller)) = 1` by
    (qpat_assum `!p x. MEM p (fn_insts caller) /\ _ ==> _`
       (qspecl_then [`q`, `x`] mp_tac) >> simp[]) >>
  irule inline_writer_filter_single >> conj_tac
  >- metis_tac[venomInstIdsPropsTheory.fn_inst_ids_distinct_all_distinct,
               ALL_DISTINCT_MAP] >>
  qexists_tac `p` >> simp[] >>
  qx_gen_tac `i` >> strip_tac >>
  qpat_assum `!q i x. MEM q (fn_insts caller) /\ _ ==> _`
    (qspecl_then [`q`, `i`, `x`] mp_tac) >> (impl_tac >- simp[]) >> strip_tac >>
  `j = q` by
    (irule inline_writer_filter_unique >>
     qexistsl_tac [`\i. MEM x i.inst_outputs`, `fn_insts caller`] >> simp[]) >>
  irule venomInstIdsPropsTheory.fn_inst_ids_distinct_inj >> simp[] >>
  qexists_tac `out` >> simp[]
QED

(* This interface has no dependence on the splice algorithm: its hypotheses
   describe only the required protected instruction correspondences. *)

Theorem inline_retpc_full_from_protected_origins:
  (!i. MEM i (fn_insts out) /\ (i.inst_opcode = PARAM \/ i.inst_opcode = RETPC_PARAM) ==>
     ?j. MEM j (fn_insts caller) /\ i.inst_id = j.inst_id /\
         i.inst_opcode = j.inst_opcode /\ i.inst_outputs = j.inst_outputs /\
         (!v. MEM (Var v) i.inst_operands <=> MEM (Var v) j.inst_operands) /\
         (j.inst_opcode <> PHI ==> i = j)) /\
  (!i x. MEM i (fn_insts out) /\ MEM x i.inst_outputs /\
     (retpc_var caller x \/
      ?p. MEM p (fn_insts caller) /\ p.inst_opcode = PARAM /\ MEM x p.inst_outputs) ==>
     ?j. MEM j (fn_insts caller) /\ i.inst_id = j.inst_id /\
         i.inst_opcode = j.inst_opcode /\ i.inst_outputs = j.inst_outputs /\
         (!v. MEM (Var v) i.inst_operands <=> MEM (Var v) j.inst_operands) /\
         (j.inst_opcode <> PHI ==> i = j)) /\
  (!j x. MEM j (fn_insts caller) /\ MEM x j.inst_outputs /\ retpc_var caller x ==>
     ?i. MEM i (fn_insts out) /\ i.inst_id = j.inst_id /\
         i.inst_opcode = j.inst_opcode /\ i.inst_outputs = j.inst_outputs /\
         (!v. MEM (Var v) i.inst_operands <=> MEM (Var v) j.inst_operands) /\
         (j.inst_opcode <> PHI ==> i = j)) /\
  (!i x. MEM i (fn_insts out) /\ MEM (Var x) i.inst_operands /\ retpc_var caller x ==>
     ?j. MEM j (fn_insts caller) /\ i.inst_id = j.inst_id /\
         i.inst_opcode = j.inst_opcode /\ i.inst_outputs = j.inst_outputs /\
         (!v. MEM (Var v) i.inst_operands <=> MEM (Var v) j.inst_operands) /\
         (j.inst_opcode <> PHI ==> i = j)) /\
  retpc_shape_ok caller /\ opaque_use_ok caller /\
  EVERY (\x. LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts caller)) = 1)
    (FLAT (MAP (\i. i.inst_outputs) (FILTER (\i. i.inst_opcode = PARAM) (fn_insts caller)))) /\
  fn_inst_ids_distinct out ==>
  (!x. retpc_var out x <=> retpc_var caller x) /\
  opaque_use_ok out /\
  (!inst x. MEM inst (fn_insts out) /\ MEM x inst.inst_outputs /\ retpc_var out x ==>
     inst.inst_opcode = RETPC_PARAM \/
     (inst.inst_opcode = ASSIGN /\ ?y. inst.inst_operands = [Var y] /\ retpc_var out y) \/
     (inst.inst_opcode = PHI /\
      (?y. MEM (Var y) inst.inst_operands /\ retpc_var out y) /\
      (!y. MEM (Var y) inst.inst_operands ==> retpc_var out y))) /\
  (!i j x. MEM i (fn_insts out) /\ MEM j (fn_insts out) /\
     MEM x i.inst_outputs /\ MEM x j.inst_outputs /\ retpc_var out x ==> i = j) /\
  EVERY (\x. LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts out)) = 1)
    (FLAT (MAP (\i. i.inst_outputs) (FILTER (\i. i.inst_opcode = PARAM) (fn_insts out))))
Proof
  disch_then (CONJUNCTS_THEN2 (mk_asm "seed")
    (CONJUNCTS_THEN2 (mk_asm "back_write")
    (CONJUNCTS_THEN2 (mk_asm "fwd_write")
    (CONJUNCTS_THEN2 (mk_asm "back_read") strip_assume_tac)))) >>
  conj_asm1_tac >- suspend "closure" >>
  conj_tac >- suspend "uses" >>
  conj_tac >- suspend "classification" >>
  conj_tac >- suspend "unique" >>
  suspend "param"
QED

Resume inline_retpc_full_from_protected_origins[closure]:
  gen_tac >> eq_tac >> strip_tac
  >- (irule inline_retpc_transport >> qexists_tac `out` >> simp[] >> reverse conj_tac
      >- (rpt strip_tac >> asm "seed" (qspec_then `i` mp_tac) >> simp[] >>
          strip_tac >> metis_tac[inline_retpc_seed]) >>
      rpt strip_tac >> asm "back_read" (qspecl_then [`i`, `u`] mp_tac) >>
      simp[] >> metis_tac[]) >>
  irule inline_retpc_transport >> qexists_tac `caller` >> simp[] >> reverse conj_tac
  >- (rpt strip_tac >> `retpc_var caller v` by metis_tac[inline_retpc_seed] >>
      asm "fwd_write" (qspecl_then [`i`, `v`] mp_tac) >> simp[] >>
      strip_tac >> metis_tac[inline_retpc_seed]) >>
  rpt strip_tac >> asm "fwd_write" (qspecl_then [`i`, `v`] mp_tac) >>
  simp[] >> metis_tac[]
QED

Resume inline_retpc_full_from_protected_origins[uses]:
  simp[opaque_use_ok_def] >> rpt strip_tac >>
  Cases_on `inst.inst_opcode = PHI` >- simp[retpc_use_ok_def] >>
  asm "back_read" (qspecl_then [`inst`, `x`] mp_tac) >> simp[] >>
  strip_tac >>
  `inst = j` by metis_tac[] >>
  metis_tac[opaque_use_ok_retpc_use]
QED

Resume inline_retpc_full_from_protected_origins[classification]:
  qpat_x_assum `!v. retpc_var out v <=> _` (pure_rewrite_tac o single) >>
  rpt gen_tac >> strip_tac >>
  asm "back_write" (qspecl_then [`inst`, `x`] mp_tac) >> (impl_tac >- simp[]) >>
  disch_then (qx_choose_then `old` strip_assume_tac) >>
  qpat_x_assum `retpc_shape_ok caller` (strip_assume_tac o REWRITE_RULE[retpc_shape_ok_def]) >>
  qpat_x_assum `!inst x. MEM inst (fn_insts caller) /\ MEM x inst.inst_outputs /\ _ ==> _`
    (qspecl_then [`old`, `x`] mp_tac) >> (impl_tac >- fs[]) >> strip_tac
  >- fs[]
  >- (`inst = old` by fs[] >> gvs[] >> metis_tac[]) >>
  simp[] >> metis_tac[]
QED

Resume inline_retpc_full_from_protected_origins[unique]:
  qpat_x_assum `!v. retpc_var out v <=> _` (pure_rewrite_tac o single) >>
  rpt gen_tac >> strip_tac >>
  asm "back_write" (qspecl_then [`i`, `x`] mp_tac) >> (impl_tac >- simp[]) >>
  disch_then (qx_choose_then `old_i` strip_assume_tac) >>
  asm "back_write" (qspecl_then [`j`, `x`] mp_tac) >> (impl_tac >- simp[]) >>
  disch_then (qx_choose_then `old_j` strip_assume_tac) >>
  `old_i = old_j` by
    (qpat_x_assum `retpc_shape_ok caller` (strip_assume_tac o REWRITE_RULE[retpc_shape_ok_def]) >>
     qpat_assum `!a b x. MEM a (fn_insts caller) /\ _ ==> a = b`
       (qspecl_then [`old_i`, `old_j`, `x`] mp_tac) >> fs[]) >>
  irule venomInstIdsPropsTheory.fn_inst_ids_distinct_inj >> simp[] >>
  qexists_tac `out` >> simp[]
QED

Resume inline_retpc_full_from_protected_origins[param]:
  qpat_x_assum `EVERY _ (FLAT _)` mp_tac >>
  simp[EVERY_MEM, MEM_FLAT, MEM_MAP, MEM_FILTER, PULL_EXISTS] >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  irule inline_param_writers_from_matches >> simp[] >> reverse conj_tac
  >- (qexists_tac `i` >> simp[]) >>
  qexists_tac `caller` >> conj_tac
  >- (map_every qx_gen_tac [`q`, `writer`, `v`] >> strip_tac >>
      asm "back_write" (qspecl_then [`writer`, `v`] mp_tac) >>
      (impl_tac >- (simp[] >> disj2_tac >> qexists_tac `q` >> simp[])) >>
      strip_tac >> qexists_tac `j` >> fs[]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_assum `!x i. i.inst_opcode = PARAM /\ _ ==> _`
        (qspecl_then [`x'`, `p`] mp_tac) >> simp[]) >>
  qx_gen_tac `p` >> strip_tac >> asm "seed" (qspec_then `p` mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >> qexists_tac `j` >> fs[]
QED

Finalise inline_retpc_full_from_protected_origins

(* Retained returns keep their caller block, except that a return in the
   split block can move to the continuation. *)
Theorem inline_retpc_fix_block_origin[local]:
  MEM tb (fix_inline_phis cut r rb raw).fn_blocks /\
  MEM ret tb.bb_instructions /\ ret.inst_opcode <> PHI ==>
  ?bb. MEM bb raw.fn_blocks /\ bb.bb_label = tb.bb_label /\
       MEM ret bb.bb_instructions
Proof
  simp[fix_inline_phis_def, MEM_MAP] >> rpt strip_tac >>
  gvs[SF boolSimps.COND_elim_ss, MEM_MAP, cfgTransformTheory.subst_label_inst_def,
      instruction_component_equality] >>
  metis_tac[instruction_component_equality]
QED

Theorem inline_retpc_renumber_no_return[local]:
  MEM tb (SND (renumber_inline_blocks n
    (FST (rewrite_inline_blocks args outs r bbs param_idx)))) /\
  MEM ret tb.bb_instructions ==>
  ret.inst_opcode <> RET /\ ret.inst_opcode <> RETFMP
Proof
  strip_tac >>
  qabbrev_tac `bs = FST (rewrite_inline_blocks args outs r bbs param_idx)` >>
  `MEM ret.inst_opcode
     (MAP (\j. j.inst_opcode) (fn_insts_blocks (SND (renumber_inline_blocks n bs))))` by
    (simp[MEM_MAP, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  `MAP (\j. j.inst_opcode) (fn_insts_blocks (SND (renumber_inline_blocks n bs))) =
   MAP (\j. j.inst_opcode) (fn_insts_blocks bs)` by
    (irule inline_renumber_inst_projection >> simp[]) >>
  qpat_x_assum `MEM ret.inst_opcode _` mp_tac >>
  asm_rewrite_tac[] >> simp[MEM_MAP, MEM_fn_insts_blocks_iff, Abbr `bs`] >>
  metis_tac[rewrite_inline_blocks_no_return]
QED

Theorem inline_retpc_raw_block_origin[local]:
  oEL b caller.fn_blocks = SOME split /\
  MEM tb (SND (inline_call_site p r n caller callee b i)).fn_blocks /\
  MEM ret tb.bb_instructions /\ MEM ret.inst_opcode [RET; RETFMP] ==>
  ?bb. MEM bb caller.fn_blocks /\ MEM ret bb.bb_instructions /\
       (tb.bb_label = bb.bb_label \/ (tb.bb_label = r /\ bb = split))
Proof
  strip_tac >>
  `MEM split caller.fn_blocks` by (fs[oEL_THM, AllCaseEqs()] >> metis_tac[EL_MEM]) >>
  drule inline_call_site_blocks >>
  disch_then (qspecl_then [`r`, `p`, `n`, `i`, `callee`] assume_tac) >>
  qpat_x_assum `MEM tb (SND (inline_call_site _ _ _ _ _ _ _)).fn_blocks` mp_tac >>
  asm_rewrite_tac[MEM_APPEND, MEM] >> strip_tac
  >- (drule MEM_LUPDATE_E >> strip_tac >> gvs[MEM_APPEND] >> metis_tac[MEM_TAKE])
  >- (gvs[] >> metis_tac[MEM_DROP_IMP]) >>
  fs[] >> metis_tac[inline_retpc_renumber_no_return]
QED

Theorem inline_retpc_block_reachable[local]:
  inline_cfg_namespace caller callee cut r p ce /\
  inline_cfg_edges caller callee out cut r p ce exit /\
  fn_entry_label out = fn_entry_label caller /\ wf_function caller /\
  fn_reachable out dst /\ MEM src (fn_labels caller) /\
  (dst = src \/ (dst = r /\ src = cut)) ==>
  fn_reachable caller src
Proof
  strip_tac >>
  `?path. inline_da_entry_path out path dst` by
    (fs[fn_reachable_def, inline_da_entry_path_def] >>
     metis_tac[venomExecProofsTheory.rtc_to_fn_path]) >>
  drule_all inline_da_entry_projection >> strip_tac >>
  `inline_cfg_caller_projection caller cut r (HD path) path src` by
    (fs[inline_cfg_namespace_def] >> metis_tac[]) >>
  fs[inline_cfg_caller_projection_def, inline_da_entry_path_def, fn_reachable_def] >>
  metis_tac[venomExecProofsTheory.is_fn_path_rtc]
QED

Theorem inline_one_site_retpc_return_source:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  MEM ret (fn_insts (reachable_fn out)) /\ MEM ret.inst_opcode [RET; RETFMP] ==>
  ?front x. ret.inst_operands = front ++ [Var x] /\ retpc_var caller x
Proof
  strip_tac >>
  `wf_function caller /\ wf_function callee /\ retpc_shape_ok caller` by
    (fs[inliner_shape_ok_def, o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >> metis_tac[]) >>
  drule_all inline_one_site_cfg_transport >> simp[LET_THM] >> strip_tac >>
  drule_all inline_cfg_find_site_fresh >> simp[LET_THM] >> strip_tac >>
  qpat_x_assum `MEM ret (fn_insts (reachable_fn out))` mp_tac >>
  simp[MEM_reachable_fn_insts] >> disch_then (qx_choose_then `tb` strip_assume_tac) >>
  `ret.inst_opcode <> PHI` by fs[] >>
  `MEM ret tb.bb_instructions` by metis_tac[reachable_inst_fields] >>
  drule_all inline_retpc_fix_block_origin >> strip_tac >>
  drule_all inline_retpc_raw_block_origin >>
  disch_then (qx_choose_then `src` strip_assume_tac) >>
  `MEM src.bb_label (fn_labels caller)` by metis_tac[inline_da_block_label] >>
  `fn_reachable caller src.bb_label` by
    (irule inline_retpc_block_reachable >> metis_tac[]) >>
  `MEM ret (fn_insts (reachable_fn caller))` by
    (simp[MEM_reachable_fn_insts] >> metis_tac[reachable_inst_fields]) >>
  fs[retpc_shape_ok_def] >> metis_tac[reachable_retpc_var]
QED

(* Protected instruction origins. PHI repair preserves ids, writes, and
   variable reads; the raw splice adds only fresh names and the selected
   call's argument reads and return writes. *)
Theorem inline_retpc_has_writer[local]:
  retpc_var fn x ==> ?i. MEM i (fn_insts fn) /\ MEM x i.inst_outputs
Proof
  rw[retpc_var_def, Once copy_phi_var_cases] >> metis_tac[]
QED

Definition inline_protected_inst_match_def:
  inline_protected_inst_match i j <=>
    i.inst_id = j.inst_id /\ i.inst_opcode = j.inst_opcode /\
    i.inst_outputs = j.inst_outputs /\
    (!v. MEM (Var v) i.inst_operands <=> MEM (Var v) j.inst_operands) /\
    (j.inst_opcode <> PHI ==> i = j)
End

Theorem inline_protected_fix_phis[local]:
  !cut r rb raw.
  (!j. MEM j (fn_insts (fix_inline_phis cut r rb raw)) ==>
     ?i. MEM i (fn_insts raw) /\ inline_protected_inst_match i j) /\
  (!i. MEM i (fn_insts raw) ==>
     ?j. MEM j (fn_insts (fix_inline_phis cut r rb raw)) /\ inline_protected_inst_match i j)
Proof
  rpt gen_tac >>
  simp[inline_protected_inst_match_def, fix_inline_phis_def, fn_insts_def, MEM_fn_insts_blocks_iff,
       MEM_MAP, PULL_EXISTS] >> conj_tac
  >- (rpt strip_tac >> rename1 `MEM bb raw.fn_blocks` >>
      Cases_on `MEM bb.bb_label (bb_succs rb)` >> gvs[MEM_MAP] >- (
        rename1 `MEM i bb.bb_instructions` >> Cases_on `i.inst_opcode = PHI` >>
        gvs[cfgTransformTheory.subst_label_inst_def,
            GSYM venomInstTheory.MEM_operand_vars_eq_Var,
            cfgNormSupplyProofsTheory.operand_vars_subst_label_ops] >> metis_tac[]) >>
      metis_tac[]) >>
  rpt strip_tac >> rename1 `MEM i bb.bb_instructions` >>
  Cases_on `MEM bb.bb_label (bb_succs rb) /\ i.inst_opcode = PHI`
  >- (qexistsl_tac [`cfgTransform$subst_label_inst cut r i`, `bb`] >>
      simp[cfgTransformTheory.subst_label_inst_def,
           GSYM venomInstTheory.MEM_operand_vars_eq_Var,
           cfgNormSupplyProofsTheory.operand_vars_subst_label_ops] >>
      fs[MEM_MAP, cfgTransformTheory.subst_label_inst_def] >>
      qexists_tac `i` >> simp[]) >>
  qexistsl_tac [`i`, `bb`] >>
  Cases_on `MEM bb.bb_label (bb_succs rb)` >> fs[MEM_MAP] >>
  qexists_tac `i` >> simp[]
QED

Theorem inline_protected_renumber_source[local]:
  MEM j (fn_insts_blocks (SND (renumber_inline_blocks n bbs))) ==>
  ?i. MEM i (fn_insts_blocks bbs) /\ inline_inst_fields i = inline_inst_fields j
Proof
  strip_tac >>
  `MAP inline_inst_fields (fn_insts_blocks (SND (renumber_inline_blocks n bbs))) =
   MAP inline_inst_fields (fn_insts_blocks bbs)` by
    (irule inline_renumber_inst_projection >> simp[inline_inst_fields_def]) >>
  `MEM (inline_inst_fields j) (MAP inline_inst_fields (fn_insts_blocks bbs))` by
    metis_tac[MEM_MAP] >> fs[MEM_MAP] >> metis_tac[]
QED

Theorem inline_protected_rewrite_fields[local]:
  MEM j (FST (rewrite_inline_inst args outs r (clone_instruction p labs i) k)) /\
  ((i.inst_opcode = RET \/ i.inst_opcode = RETFMP) ==>
   raw_return_user_arity i = SOME (LENGTH outs)) ==>
  (!x. MEM x j.inst_outputs ==> MEM x outs \/ ?v. x = STRCAT p v) /\
  (!x. MEM (Var x) j.inst_operands ==> MEM (Var x) args \/ ?v. x = STRCAT p v)
Proof
  strip_tac >> Cases_on `i.inst_opcode = RET \/ i.inst_opcode = RETFMP`
  >- (`raw_return_user_arity (clone_instruction p labs i) = SOME (LENGTH outs)` by
        metis_tac[clone_instruction_return_arity] >>
      conj_tac
      >- (rpt strip_tac >> disj1_tac >> irule functionInlinerReturnBoundaryTheory.inline_return_static_write_boundary >>
          qexistsl_tac [`args`, `clone_instruction p labs i`, `k`, `r`, `j`] >>
          fs[clone_instruction_def]) >>
      gvs[rewrite_inline_inst_def, clone_instruction_def, is_param_opcode_def,
          MEM_APPEND, indexedListsTheory.MEM_MAPi] >> rpt strip_tac >> gvs[] >>
      disj2_tac >>
      `MEM (Var x) (MAP (clone_operand p labs) i.inst_operands)` suffices_by
        (simp[inline_da_clone_operand_var] >> metis_tac[]) >>
      metis_tac[EL_MEM, MEM_FILTER, MEM_TAKE]) >>
  Cases_on `is_param_opcode i.inst_opcode` >> Cases_on `k < LENGTH args` >>
  gvs[rewrite_inline_inst_def, clone_instruction_def,
      MEM_MAP, inline_da_clone_operand_var] >> metis_tac[EL_MEM]
QED

Theorem inline_protected_clone_fields[local]:
  param_layout_ok callee /\ LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) <= LENGTH args /\
  (!i. MEM i (fn_insts callee) /\ (i.inst_opcode = RET \/ i.inst_opcode = RETFMP) ==>
       raw_return_user_arity i = SOME (LENGTH outs)) /\
  MEM j (fn_insts_blocks (SND (renumber_inline_blocks n
    (FST (rewrite_inline_blocks args outs r (clone_function p callee).fn_blocks 0))))) ==>
  ~is_param_opcode j.inst_opcode /\
  (!x. MEM x j.inst_outputs ==> MEM x outs \/ ?v. x = STRCAT p v) /\
  (!x. MEM (Var x) j.inst_operands ==> MEM (Var x) args \/ ?v. x = STRCAT p v)
Proof
  strip_tac >> drule inline_protected_renumber_source >> strip_tac >>
  rename1 `inline_inst_fields j0 = inline_inst_fields j` >>
  conj_tac
  >- (drule_all inline_cloned_params_consumed >>
      simp[no_param_insts_def, EVERY_MEM] >> fs[inline_inst_fields_def] >> metis_tac[]) >>
  qpat_x_assum `MEM j0 (fn_insts_blocks (FST _))`
    (strip_assume_tac o REWRITE_RULE [MEM_fn_insts_blocks_iff]) >>
  drule_all rewrite_inline_blocks_mem >> strip_tac >>
  fs[fn_insts_blocks_def, clone_function_def, clone_basic_block_def,
     MEM_fn_insts_blocks_iff, MEM_MAP] >> gvs[MEM_MAP] >>
  drule inline_protected_rewrite_fields >>
  (impl_tac >- (rpt strip_tac >> first_x_assum irule >>
                simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[])) >>
  fs[inline_inst_fields_def]
QED

Theorem inline_protected_raw_fields[local]:
  oEL b caller.fn_blocks = SOME bb /\ i < LENGTH bb.bb_instructions /\
  MEM j (fn_insts (SND (inline_call_site p r n caller callee b i))) /\
  param_layout_ok callee /\
  LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) <= LENGTH (rotate_invoke_ops call.inst_operands) /\
  (!ci. MEM ci (fn_insts callee) /\ (ci.inst_opcode = RET \/ ci.inst_opcode = RETFMP) ==>
       raw_return_user_arity ci = SOME (LENGTH call.inst_outputs)) /\
  call = EL i bb.bb_instructions ==>
  MEM j (fn_insts caller) \/
  ~is_param_opcode j.inst_opcode /\
  (!x. MEM x j.inst_outputs ==> MEM x call.inst_outputs \/ ?v. x = STRCAT p v) /\
  (!x. MEM (Var x) j.inst_operands ==>
       MEM (Var x) (rotate_invoke_ops call.inst_operands) \/ ?v. x = STRCAT p v)
Proof
  strip_tac >> drule inline_call_site_blocks >>
  disch_then (qspecl_then [`r`, `p`, `n`, `i`, `callee`] assume_tac) >>
  qpat_x_assum `MEM j (fn_insts (SND (inline_call_site _ _ _ _ _ _ _)))` mp_tac >>
  simp[fn_insts_def, MEM_fn_insts_blocks_iff, MEM_APPEND] >>
  `MEM bb caller.fn_blocks` by (fs[oEL_THM] >> metis_tac[EL_MEM]) >>
  rpt strip_tac >> gvs[]
  >- (drule MEM_LUPDATE_E >> strip_tac >> gvs[MEM_APPEND]
      >- (disj1_tac >> metis_tac[MEM_TAKE])
      >- simp[is_param_opcode_def] >>
      disj1_tac >> metis_tac[])
  >- (disj1_tac >> qexists_tac `bb` >> simp[] >> drule MEM_DROP_IMP >> simp[]) >>
  disj2_tac >> irule inline_protected_clone_fields >>
  simp[MEM_fn_insts_blocks_iff] >> metis_tac[]
QED

Theorem inline_protected_old_names_at[local]:
  inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM call (fn_insts caller) /\ call.inst_opcode = INVOKE ==>
  (!x. (retpc_var caller x \/
        ?i. MEM i (fn_insts caller) /\ i.inst_opcode = PARAM /\ MEM x i.inst_outputs) ==>
       (~MEM x call.inst_outputs /\ !v. x <> STRCAT (inline_prefix ist.is_inline_count) v)) /\
  (!x. retpc_var caller x ==> ~MEM (Var x) (rotate_invoke_ops call.inst_operands)) /\
  (!i x. MEM i (fn_insts caller) /\ MEM x i.inst_outputs /\ retpc_var caller x ==>
         i.inst_opcode <> INVOKE)
Proof
  simp[LET_THM] >> strip_tac >>
  `opaque_use_ok caller /\ retpc_shape_ok caller /\
   EVERY (\x. LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts caller)) = 1)
    (FLAT (MAP (\i. i.inst_outputs)
           (FILTER (\i. i.inst_opcode = PARAM) (fn_insts caller))))` by
    (Cases_on `shape` >> fs[inliner_shape_ok_at_def, inliner_shape_ok_def, EVERY_MEM] >> metis_tac[]) >>
  `!i x. MEM i (fn_insts caller) /\ MEM x i.inst_outputs ==>
         !v. x <> STRCAT (inline_prefix ist.is_inline_count) v` by
    (rpt strip_tac >>
     `~isPREFIX (inline_prefix ist.is_inline_count) x` suffices_by
       (strip_tac >> gvs[IS_PREFIX_APPEND] >> metis_tac[]) >>
     irule inline_label_bound_fresh >>
     fs[site_fresh_fields, inst_vars_in_operands, EVERY_MEM,
        Excl "isPREFIX", Excl "isPREFIX_def"] >> metis_tac[]) >>
  `!i x. MEM i (fn_insts caller) /\ MEM x i.inst_outputs /\ retpc_var caller x ==>
         i.inst_opcode <> INVOKE` by
    (rpt strip_tac >> fs[retpc_shape_ok_def] >>
     qpat_x_assum `!i x. _ ==> _ \/ _` (drule_all_then mp_tac) >> simp[]) >>
  simp[] >> conj_tac
  >- (gen_tac >> strip_tac
      >- metis_tac[inline_retpc_has_writer] >>
      `LENGTH (FILTER (\j. MEM x j.inst_outputs) (fn_insts caller)) = 1` by
        (qpat_x_assum `EVERY _ _` mp_tac >>
         simp[EVERY_MEM, MEM_FLAT, MEM_MAP, MEM_FILTER, PULL_EXISTS] >> metis_tac[]) >>
      conj_tac >- (strip_tac >>
        `i = call` by (drule inline_writer_filter_unique >> metis_tac[]) >> gvs[]) >>
      metis_tac[]) >>
  conj_tac >- (rpt strip_tac >>
    `retpc_use_ok call x` by metis_tac[opaque_use_ok_retpc_use, inline_da_call_args] >>
    pop_assum mp_tac >> simp[retpc_use_ok_def]) >>
  first_assum ACCEPT_TAC
QED

Theorem inline_protected_site_raw_at[local]:
  inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\ MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site_id ist = SOME (out,ist') ==>
  ?raw cut r rb. out = fix_inline_phis cut r rb raw /\
    (!j. MEM j (fn_insts raw) /\
      ((j.inst_opcode = PARAM \/ j.inst_opcode = RETPC_PARAM) \/
       (?x. MEM x j.inst_outputs /\ (retpc_var caller x \/
         ?i. MEM i (fn_insts caller) /\ i.inst_opcode = PARAM /\ MEM x i.inst_outputs)) \/
       (?x. MEM (Var x) j.inst_operands /\ retpc_var caller x)) ==>
      MEM j (fn_insts caller)) /\
    (!i x. MEM i (fn_insts caller) /\ MEM x i.inst_outputs /\ retpc_var caller x ==>
      MEM i (fn_insts raw))
Proof
  strip_tac >> Cases_on `find_invoke_site callee.fn_name site_id caller.fn_blocks 0`
  >- gvs[inline_one_site_def] >>
  PairCases_on `x` >> rename1 `find_invoke_site _ _ _ _ = SOME (b,i)` >>
  drule find_invoke_site_indices >> simp[LET_THM] >>
  rpt (disch_then strip_assume_tac) >>
  qabbrev_tac `bb = EL b caller.fn_blocks` >>
  qabbrev_tac `call = EL i bb.bb_instructions` >>
  qabbrev_tac `p = inline_prefix ist.is_inline_count` >>
  qabbrev_tac `r = return_block_label p ist.is_label_counter` >>
  qabbrev_tac `raw = SND (inline_call_site p r ist.is_next_inst_id caller callee b i)` >>
  `MEM call (fn_insts caller)` by
    (simp[Abbr `call`, fn_insts_def, MEM_fn_insts_blocks_iff] >>
     qexists_tac `bb` >> simp[Abbr `bb`, EL_MEM]) >>
  drule_all inline_protected_old_names_at >> simp[GSYM markerTheory.Abbrev_def, LET_THM] >>
  strip_tac >>
  qexistsl_tac [`raw`, `bb.bb_label`, `r`,
    `<|bb_label := r; bb_instructions := DROP (SUC i) bb.bb_instructions|>`] >>
  conj_tac
  >- (`wf_function caller /\ wf_function callee` by
        (Cases_on `shape` >> fs[inliner_shape_ok_at_def, inliner_shape_ok_def,
         reachable_ctx_def, MEM_FILTER, EVERY_MEM]) >>
      drule_all inline_cfg_find_site_fresh >> simp[LET_THM, GSYM markerTheory.Abbrev_def]) >>
  reverse conj_tac
  >- (rpt strip_tac >> simp[Abbr `raw`] >> irule inline_call_site_retains_noninvoke >>
      simp[GSYM markerTheory.Abbrev_def] >> metis_tac[]) >>
  `param_layout_ok callee /\
   LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) <= LENGTH (rotate_invoke_ops call.inst_operands)` by
    (Cases_on `shape` >> fs[inliner_shape_ok_at_def, inliner_shape_ok_def, EVERY_MEM] >> metis_tac[LESS_EQ_REFL]) >>
  `!ci. MEM ci (fn_insts callee) /\ (ci.inst_opcode = RET \/ ci.inst_opcode = RETFMP) ==>
       raw_return_user_arity ci = SOME (LENGTH call.inst_outputs)` by
    (rpt strip_tac >> irule site_return_arity_at >> metis_tac[]) >>
  `oEL b caller.fn_blocks = SOME bb` by simp[Abbr `bb`, oEL_THM] >>
  gen_tac >> disch_then (CONJUNCTS_THEN2 assume_tac mp_tac) >>
  `MEM j (fn_insts caller) \/ ~is_param_opcode j.inst_opcode /\
   (!x. MEM x j.inst_outputs ==> MEM x call.inst_outputs \/ ?v. x = STRCAT p v) /\
   (!x. MEM (Var x) j.inst_operands ==>
        MEM (Var x) (rotate_invoke_ops call.inst_operands) \/ ?v. x = STRCAT p v)` by
    (irule inline_protected_raw_fields >>
     qexistsl_tac [`b`, `bb`, `callee`, `i`, `ist.is_next_inst_id`, `r`] >>
     simp[GSYM markerTheory.Abbrev_def, Abbr `call`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  rpt strip_tac >> gvs[is_param_opcode_def] >> metis_tac[]
QED

Theorem inline_one_site_protected_origins_at:
  inline_one_site caller callee site_id ist = SOME (out,ist') /\
  inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\ MEM callee (reachable_ctx C).ctx_functions /\
  LENGTH (fn_entry_insts caller) < dimword (:256) /\
  LENGTH (fn_entry_insts callee) < dimword (:256) ==>
  (!j. MEM j (fn_insts out) /\ (j.inst_opcode = PARAM \/ j.inst_opcode = RETPC_PARAM) ==>
       ?i. MEM i (fn_insts caller) /\ inline_protected_inst_match i j) /\
  (!j x. MEM j (fn_insts out) /\ MEM x j.inst_outputs /\
        (retpc_var caller x \/
         ?i. MEM i (fn_insts caller) /\ i.inst_opcode = PARAM /\ MEM x i.inst_outputs) ==>
       ?i. MEM i (fn_insts caller) /\ inline_protected_inst_match i j) /\
  (!i x. MEM i (fn_insts caller) /\ MEM x i.inst_outputs /\ retpc_var caller x ==>
       ?j. MEM j (fn_insts out) /\ inline_protected_inst_match i j) /\
  (!j x. MEM j (fn_insts out) /\ MEM (Var x) j.inst_operands /\ retpc_var caller x ==>
       ?i. MEM i (fn_insts caller) /\ inline_protected_inst_match i j)
Proof
  strip_tac >> drule_all inline_protected_site_raw_at >> strip_tac >>
  qspecl_then [`cut`, `r`, `rb`, `raw`] mp_tac inline_protected_fix_phis >>
  simp[inline_protected_inst_match_def] >> strip_tac >>
  rpt conj_tac >> rpt gen_tac >> disch_tac >>
  metis_tac[]
QED

Theorem inline_one_site_protected_origins:
  inline_one_site caller callee site_id ist = SOME (out,ist') /\
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\ MEM callee (reachable_ctx C).ctx_functions /\
  LENGTH (fn_entry_insts caller) < dimword (:256) /\
  LENGTH (fn_entry_insts callee) < dimword (:256) ==>
  (!j. MEM j (fn_insts out) /\ (j.inst_opcode = PARAM \/ j.inst_opcode = RETPC_PARAM) ==>
       ?i. MEM i (fn_insts caller) /\ inline_protected_inst_match i j) /\
  (!j x. MEM j (fn_insts out) /\ MEM x j.inst_outputs /\
        (retpc_var caller x \/
         ?i. MEM i (fn_insts caller) /\ i.inst_opcode = PARAM /\ MEM x i.inst_outputs) ==>
       ?i. MEM i (fn_insts caller) /\ inline_protected_inst_match i j) /\
  (!i x. MEM i (fn_insts caller) /\ MEM x i.inst_outputs /\ retpc_var caller x ==>
       ?j. MEM j (fn_insts out) /\ inline_protected_inst_match i j) /\
  (!j x. MEM j (fn_insts out) /\ MEM (Var x) j.inst_operands /\ retpc_var caller x ==>
       ?i. MEM i (fn_insts caller) /\ inline_protected_inst_match i j)
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inline_one_site_protected_origins_at))
QED

(* An earlier block occurrence is itself the end of a strictly shorter
   entry path. This also covers repeated labels on loop paths. *)
Theorem inline_retpc_past_writer:
  inline_da_entry_path f path l /\ inline_da_past f path v ==>
  ?pre bb k. LENGTH pre < LENGTH path /\ inline_da_entry_path f pre bb.bb_label /\
      MEM bb f.fn_blocks /\ k < LENGTH bb.bb_instructions /\
      MEM v (EL k bb.bb_instructions).inst_outputs
Proof
  simp[inline_da_entry_path_def] >> strip_tac >>
  qpat_x_assum `inline_da_past f path v` mp_tac >>
  simp[inline_da_past_def_on_paths] >> strip_tac >>
  rename1 `ix < LENGTH path - 1` >>
  `ix < LENGTH path` by decide_tac >>
  drule_all venomWfPropsTheory.is_fn_path_prefix_at >> strip_tac >>
  rename1 `MEM di bb.bb_instructions` >>
  qexistsl_tac [`TAKE (SUC ix) path`, `bb`] >> simp[] >> metis_tac[MEM_EL]
QED

Theorem inline_retpc_writer_before_end[local]:
  inline_da_entry_path f path bb.bb_label /\ MEM bb f.fn_blocks /\
  (inline_da_past f path v \/ inline_da_local bb (LENGTH bb.bb_instructions) v) ==>
  ?pre wb k. LENGTH pre <= LENGTH path /\ inline_da_entry_path f pre wb.bb_label /\
    MEM wb f.fn_blocks /\ k < LENGTH wb.bb_instructions /\
    MEM v (EL k wb.bb_instructions).inst_outputs
Proof
  strip_tac
  >- (drule_all inline_retpc_past_writer >> strip_tac >>
      rename1 `LENGTH pre < LENGTH path` >>
      qexists `pre` >> simp[] >> metis_tac[LESS_IMP_LESS_OR_EQ]) >>
  qexistsl_tac [`path`,`bb`] >> fs[inline_da_local_def] >> metis_tac[]
QED

Theorem inline_retpc_entry_path_reachable:
  inline_da_entry_path f path l ==> fn_reachable f l
Proof
  simp[inline_da_entry_path_def, fn_reachable_def] >>
  metis_tac[venomExecProofsTheory.is_fn_path_rtc]
QED

Theorem inline_retpc_reach_entry_path[local]:
  fn_reachable f l ==> ?path. inline_da_entry_path f path l
Proof
  simp[inline_da_entry_path_def, fn_reachable_def] >>
  metis_tac[venomExecProofsTheory.rtc_to_fn_path]
QED

Theorem inline_retpc_reachable_phi_operands:
  phi_well_formed ops ==>
  (MEM (Var v) (filter_phi_ops ps ops) <=>
    ?l. MEM l ps /\ MEM (l,v) (phi_pairs ops))
Proof
  strip_tac >>
  `phi_well_formed (filter_phi_ops ps ops)` by
    metis_tac[simplifyCfgStructTheory.filter_phi_ops_well_formed] >>
  eq_tac >> rpt strip_tac
  >- (drule_all phi_well_formed_var_pair >>
      simp[simplifyCfgPhiRepairTheory.filter_phi_ops_pairs, MEM_FILTER, PULL_EXISTS] >>
      metis_tac[]) >>
  `MEM (l,v) (phi_pairs (filter_phi_ops ps ops))` by
    simp[simplifyCfgPhiRepairTheory.filter_phi_ops_pairs, MEM_FILTER] >>
  metis_tac[cfgNormBaseTheory.phi_pairs_mem_var]
QED

Theorem inline_retpc_path_phi_edge[local]:
  wf_function f /\ first_block_no_phi f /\ MEM bb f.fn_blocks /\
  inline_da_entry_path f path bb.bb_label /\ MEM i bb.bb_instructions /\
  i.inst_opcode = PHI ==>
  ?pre pbb. LENGTH pre < LENGTH path /\ MEM pbb f.fn_blocks /\
    inline_da_entry_path f pre pbb.bb_label /\ fn_cfg_edge f pbb.bb_label bb.bb_label
Proof
  strip_tac >> Cases_on `path` using SNOC_CASES >- fs[inline_da_entry_path_def] >>
  rename1 `SNOC last pre` >> Cases_on `pre = []`
  >- (fs[inline_da_entry_path_def] >>
      `bb = HD f.fn_blocks` by
        (Cases_on `f.fn_blocks` >> gvs[fn_entry_label_def, entry_block_def] >>
         metis_tac[venomExecProofsTheory.same_label_same_block, MEM]) >>
      fs[first_block_no_phi_def, EVERY_MEM] >> metis_tac[]) >>
  fs[SNOC_APPEND, inline_da_entry_path_def, (SIMP_RULE bool_ss [SNOC_APPEND] cfgNormSupplySimTheory.supply_path_snoc),
     HD_APPEND_NOT_NIL, LAST_APPEND] >>
  `?pbb. MEM pbb f.fn_blocks /\ pbb.bb_label = LAST pre` by metis_tac[fn_cfg_edge_def] >>
  qexistsl_tac [`pre`,`pbb`] >> simp[inline_da_entry_path_def] >> metis_tac[]
QED

Theorem inline_path_writer_induct:
  (!n j. (!m. m < n ==> !k. P m k) /\
         (!k. k < j ==> P n k) ==> P n j) ==>
  !n j. P n j
Proof
  strip_tac >> completeInduct_on `n` >> gen_tac >>
  completeInduct_on `j` >> metis_tac[]
QED

Theorem inline_retpc_writer_on_path[local]:
  wf_function f /\ fn_inst_wf f /\ first_block_no_phi f /\
  fn_defs_reach_uses f /\ fn_phis_cover_preds f /\
  (!i x. MEM i (fn_insts f) /\ MEM x i.inst_outputs /\ retpc_var f x ==>
    i.inst_opcode = RETPC_PARAM \/
    (i.inst_opcode = ASSIGN /\ ?y. i.inst_operands = [Var y] /\ retpc_var f y) \/
    (i.inst_opcode = PHI /\ (!y. MEM (Var y) i.inst_operands ==> retpc_var f y))) ==>
  !n j path bb x. LENGTH path = n /\ inline_da_entry_path f path bb.bb_label /\
    MEM bb f.fn_blocks /\ j < LENGTH bb.bb_instructions /\
    MEM x (EL j bb.bb_instructions).inst_outputs /\ retpc_var f x ==>
    retpc_var (reachable_fn f) x
Proof
  strip_tac >> ho_match_mp_tac inline_path_writer_induct >>
  map_every qx_gen_tac [`n`, `j`] >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `i = EL j bb.bb_instructions` >>
  `MEM i bb.bb_instructions` by simp[Abbr `i`, EL_MEM] >>
  `MEM i (fn_insts f)` by metis_tac[fn_insts_def, MEM_fn_insts_blocks_iff] >>
  `fn_reachable f bb.bb_label` by metis_tac[inline_retpc_entry_path_reachable] >>
  `MEM (reachable_inst f bb.bb_label i) (fn_insts (reachable_fn f))` by
    (simp[MEM_reachable_fn_insts] >> metis_tac[]) >>
  qpat_x_assum `!i x. MEM i (fn_insts f) /\ _ ==> _` (drule_all_then strip_assume_tac)
  >- (simp[retpc_var_def] >> metis_tac[cj 1 copy_phi_var_rules, reachable_inst_fields])
  >- suspend "assign"
  >> suspend "phi"
QED

Resume inline_retpc_writer_on_path[assign]:
  `inline_da_past f path y \/ inline_da_local bb j y` suffices_by
    (disch_then assume_tac >>
     `retpc_var (reachable_fn f) y` by
       (qpat_x_assum `inline_da_past f path y \/ _` strip_assume_tac
        >- (drule_all inline_retpc_past_writer >> strip_tac >>
            qpat_x_assum `!m. m < n ==> _` (qspec_then `LENGTH pre` mp_tac) >>
            simp[] >> metis_tac[]) >>
        qpat_x_assum `inline_da_local bb j y` (strip_assume_tac o REWRITE_RULE[inline_da_local_def]) >>
        rename1 `k < j` >> qpat_x_assum `!m. m < j ==> _` (qspec_then `k` mp_tac) >>
        simp[] >> metis_tac[]) >>
     `MEM i (fn_insts (reachable_fn f))` by fs[reachable_inst_def] >>
     simp[retpc_var_def] >> metis_tac[cj 2 copy_phi_var_rules, retpc_var_def]) >>
  irule inline_da_source_use >> qpat_assum `Abbrev (i = _)`
    (fn th => once_rewrite_tac[GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)]) >> simp[]
QED

Resume inline_retpc_writer_on_path[phi]:
  drule_all inline_retpc_path_phi_edge >> strip_tac >>
  `?y. MEM (pbb.bb_label,y) (phi_pairs i.inst_operands)` by
    metis_tac[fn_phis_cover_preds_def] >>
  `retpc_var f y` by metis_tac[cfgNormBaseTheory.phi_pairs_mem_var] >>
  `phi_well_formed i.inst_operands` by
    metis_tac[fn_inst_wf_def, cfgNormBaseTheory.inst_wf_phi_well_formed] >>
  `MEM pbb.bb_label (reachable_preds f bb.bb_label)` by
    (simp[reachable_preds_def, MEM_FILTER, MEM_MAP] >>
     metis_tac[inline_retpc_entry_path_reachable]) >>
  `MEM (Var y) (reachable_inst f bb.bb_label i).inst_operands` by
    (simp[reachable_inst_def, inline_retpc_reachable_phi_operands] >> metis_tac[]) >>
  `?q wb k. LENGTH q <= LENGTH pre /\ inline_da_entry_path f q wb.bb_label /\
     MEM wb f.fn_blocks /\ k < LENGTH wb.bb_instructions /\
     MEM y (EL k wb.bb_instructions).inst_outputs` by
    (irule inline_retpc_writer_before_end >> qexists `pbb` >> simp[] >>
     irule inline_da_source_phi >> metis_tac[]) >>
  `LENGTH q < n` by decide_tac >>
  `retpc_var (reachable_fn f) y` by
    (qpat_x_assum `!m. m < n ==> _` (qspec_then `LENGTH q` mp_tac) >> simp[] >>
     disch_then (qspecl_then [`k`,`q`,`wb`,`y`] mp_tac) >> simp[]) >>
  simp[retpc_var_def] >> metis_tac[cj 3 copy_phi_var_rules, retpc_var_def, reachable_inst_fields]
QED

Finalise inline_retpc_writer_on_path[local]

Theorem inline_retpc_reachable_use_writer[local]:
  wf_function f /\ fn_defs_reach_uses f /\
  MEM inst (fn_insts (reachable_fn f)) /\ inst.inst_opcode <> PHI /\
  MEM (Var v) inst.inst_operands ==>
  ?path bb k. inline_da_entry_path f path bb.bb_label /\
    MEM bb f.fn_blocks /\ k < LENGTH bb.bb_instructions /\
    MEM v (EL k bb.bb_instructions).inst_outputs
Proof
  strip_tac >>
  qpat_x_assum `MEM inst (fn_insts (reachable_fn f))` mp_tac >>
  rewrite_tac[MEM_reachable_fn_insts] >>
  disch_then (qx_choose_then `ub` (qx_choose_then `src` strip_assume_tac)) >>
  `src = inst` by metis_tac[reachable_inst_fields] >>
  qpat_x_assum `inst = reachable_inst f _ _` kall_tac >>
  qpat_x_assum `src = inst` SUBST_ALL_TAC >>
  `?j. j < LENGTH ub.bb_instructions /\ EL j ub.bb_instructions = inst` by metis_tac[MEM_EL] >>
  drule inline_retpc_reach_entry_path >> strip_tac >>
  `inline_da_past f path v \/ inline_da_local ub j v` by
    (irule inline_da_source_use >> simp[])
  >- (drule_all inline_retpc_past_writer >> metis_tac[]) >>
  qexistsl_tac [`path`,`ub`] >> fs[inline_da_local_def] >> metis_tac[]
QED

Theorem inline_retpc_reachable_phi_writer[local]:
  fn_inst_wf f /\ fn_defs_reach_uses f /\
  MEM i (fn_insts (reachable_fn f)) /\ i.inst_opcode = PHI /\
  MEM (Var x) i.inst_operands /\ MEM (Var y) i.inst_operands /\
  retpc_var (reachable_fn f) x /\
  (!inst v. MEM inst (fn_insts f) /\ MEM v inst.inst_outputs /\ retpc_var f v /\
    inst.inst_opcode = PHI ==> !z. MEM (Var z) inst.inst_operands ==> retpc_var f z) ==>
  retpc_var f y /\ ?path bb k. inline_da_entry_path f path bb.bb_label /\
    MEM bb f.fn_blocks /\ k < LENGTH bb.bb_instructions /\
    MEM y (EL k bb.bb_instructions).inst_outputs
Proof
  strip_tac >>
  qpat_x_assum `MEM i (fn_insts (reachable_fn f))` mp_tac >>
  rewrite_tac[MEM_reachable_fn_insts] >>
  disch_then (qx_choose_then `ub` (qx_choose_then `src` strip_assume_tac)) >>
  `src.inst_opcode = PHI /\ MEM (Var x) src.inst_operands /\ MEM (Var y) src.inst_operands` by
    metis_tac[reachable_inst_fields] >>
  `phi_well_formed src.inst_operands /\ LENGTH src.inst_outputs = 1` by
    metis_tac[fn_inst_wf_def, cfgNormBaseTheory.inst_wf_phi_well_formed] >>
  `?z. MEM z src.inst_outputs` by (Cases_on `src.inst_outputs` >> fs[]) >>
  `MEM src (fn_insts f)` by metis_tac[fn_insts_def, MEM_fn_insts_blocks_iff] >>
  `retpc_var f z` by
    metis_tac[reachable_retpc_var, retpc_var_def, cj 3 copy_phi_var_rules] >>
  conj_tac >- metis_tac[] >>
  `?l. MEM l (reachable_preds f ub.bb_label) /\ MEM (l,y) (phi_pairs src.inst_operands)` by
    (qpat_x_assum `MEM (Var y) i.inst_operands` mp_tac >>
     asm_rewrite_tac[reachable_inst_def] >> simp[inline_retpc_reachable_phi_operands]) >>
  `?pbb. MEM pbb f.fn_blocks /\ fn_reachable f pbb.bb_label /\
     fn_cfg_edge f pbb.bb_label ub.bb_label /\ MEM (pbb.bb_label,y) (phi_pairs src.inst_operands)` by
    (qpat_x_assum `MEM l (reachable_preds f ub.bb_label)` mp_tac >>
     simp[reachable_preds_def, MEM_FILTER, MEM_MAP] >> metis_tac[]) >>
  drule inline_retpc_reach_entry_path >> strip_tac >>
  `inline_da_past f path y \/ inline_da_local pbb (LENGTH pbb.bb_instructions) y` by
    (irule inline_da_source_phi >> metis_tac[]) >>
  metis_tac[inline_retpc_writer_before_end]
QED

Theorem inline_retpc_pruning_from_writers:
  wf_function f /\ fn_inst_wf f /\ first_block_no_phi f /\
  fn_defs_reach_uses f /\ fn_phis_cover_preds f /\
  (!i x. MEM i (fn_insts f) /\ MEM x i.inst_outputs /\ retpc_var f x ==>
    i.inst_opcode = RETPC_PARAM \/
    (i.inst_opcode = ASSIGN /\ ?y. i.inst_operands = [Var y] /\ retpc_var f y) \/
    (i.inst_opcode = PHI /\ (?y. MEM (Var y) i.inst_operands /\ retpc_var f y) /\
      (!y. MEM (Var y) i.inst_operands ==> retpc_var f y))) /\
  (!i j x. MEM i (fn_insts f) /\ MEM j (fn_insts f) /\
    MEM x i.inst_outputs /\ MEM x j.inst_outputs /\ retpc_var f x ==> i = j) /\
  (!i. MEM i (fn_insts (reachable_fn f)) /\ MEM i.inst_opcode [RET; RETFMP; DRET] ==>
    ?front x. i.inst_operands = front ++ [Var x] /\ retpc_var f x) ==>
  retpc_shape_ok f
Proof
  strip_tac >>
  `!x. retpc_var f x /\ (?path bb k. inline_da_entry_path f path bb.bb_label /\
    MEM bb f.fn_blocks /\ k < LENGTH bb.bb_instructions /\
    MEM x (EL k bb.bb_instructions).inst_outputs) ==> retpc_var (reachable_fn f) x` by
    (rpt strip_tac >> irule inline_retpc_writer_on_path >> simp[] >>
     metis_tac[]) >>
  pure_rewrite_tac[retpc_shape_ok_def] >> conj_tac
  >- (gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
      qpat_x_assum `!i. MEM i (fn_insts (reachable_fn f)) /\ _ ==> _`
        (drule_all_then strip_assume_tac) >>
      `inst.inst_opcode <> PHI /\ MEM (Var x) inst.inst_operands` by
        (qpat_assum `MEM inst.inst_opcode _` mp_tac >>
         qpat_assum `inst.inst_operands = _` (fn th => pure_once_rewrite_tac[th]) >>
         simp_tac (srw_ss()) [MEM_APPEND] >> strip_tac >> simp[]) >>
      qexistsl_tac [`front`,`x`] >> simp[] >>
      drule_all inline_retpc_reachable_use_writer >> metis_tac[]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `!inst v. MEM inst (fn_insts f) /\ MEM v inst.inst_outputs /\ retpc_var f v /\
        inst.inst_opcode = PHI ==> !z. MEM (Var z) inst.inst_operands ==> retpc_var f z` by
        (rpt strip_tac >>
         qpat_x_assum `!i x. MEM i (fn_insts f) /\ _ ==> _`
           (drule_all_then strip_assume_tac) >> fs[]) >>
      drule_all inline_retpc_reachable_phi_writer >> strip_tac >> metis_tac[]) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Theorem inline_one_site_retpc_origins_at:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\ MEM callee (reachable_ctx C).ctx_functions /\
  LENGTH (fn_entry_insts caller) < dimword (:256) /\
  LENGTH (fn_entry_insts callee) < dimword (:256) /\
  wf_function out ==>
  (!x. retpc_var out x <=> retpc_var caller x) /\
  (!v. ~retpc_var out (STRCAT (inline_prefix ist.is_inline_count) v)) /\
  opaque_use_ok out /\
  (!inst x. MEM inst (fn_insts out) /\ MEM x inst.inst_outputs /\ retpc_var out x ==>
     inst.inst_opcode = RETPC_PARAM \/
     (inst.inst_opcode = ASSIGN /\ ?y. inst.inst_operands = [Var y] /\ retpc_var out y) \/
     (inst.inst_opcode = PHI /\
      (?y. MEM (Var y) inst.inst_operands /\ retpc_var out y) /\
      (!y. MEM (Var y) inst.inst_operands ==> retpc_var out y))) /\
  (!i j x. MEM i (fn_insts out) /\ MEM j (fn_insts out) /\
     MEM x i.inst_outputs /\ MEM x j.inst_outputs /\ retpc_var out x ==> i = j) /\
  EVERY (\x. LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts out)) = 1)
    (FLAT (MAP (\i. i.inst_outputs) (FILTER (\i. i.inst_opcode = PARAM) (fn_insts out))))
Proof
  strip_tac >>
  `retpc_shape_ok caller /\ opaque_use_ok caller /\
   EVERY (\x. LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts caller)) = 1)
     (FLAT (MAP (\i. i.inst_outputs) (FILTER (\i. i.inst_opcode = PARAM) (fn_insts caller))))` by
    (Cases_on `shape` >>
     qpat_assum `inliner_shape_ok_at _ C`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [inliner_shape_ok_at_def, inliner_shape_ok_def, LET_THM]) >>
     qpat_assum `EVERY (\fn. param_layout_ok fn /\ _) _`
       (mp_tac o REWRITE_RULE[EVERY_MEM]) >>
     disch_then (qspec_then `caller` mp_tac) >> simp[EVERY_MEM]) >>
  `fn_inst_ids_distinct out` by fs[wf_function_def] >>
  drule_all inline_one_site_protected_origins_at >> simp[inline_protected_inst_match_def] >> strip_tac >>
  mp_tac inline_retpc_full_from_protected_origins >>
  impl_tac
  >-
    (simp[] >> rpt conj_tac >> rpt gen_tac >>
     disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
     first_x_assum (drule_all_then strip_assume_tac) >> metis_tac[]) >>
  strip_tac >> simp[] >>
  `?i. MEM i (fn_insts caller) /\ i.inst_opcode = INVOKE` by
    (drule inline_one_site_cases >>
     disch_then (qx_choosel_then [`b`, `i`, `next`, `raw`] strip_assume_tac) >>
     drule find_invoke_site_indices >> simp[] >> strip_tac >>
     qexists_tac `EL i (EL b caller.fn_blocks).bb_instructions` >>
     simp[fn_insts_def, MEM_fn_insts_blocks_iff] >>
     qexists_tac `EL b caller.fn_blocks` >> simp[EL_MEM]) >>
  pop_assum strip_assume_tac >>
  drule_all inline_protected_old_names_at >>
  disch_then (mp_tac o CONJUNCT1) >>
  metis_tac[]
QED

Theorem inline_one_site_retpc_origins:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\ MEM callee (reachable_ctx C).ctx_functions /\
  LENGTH (fn_entry_insts caller) < dimword (:256) /\
  LENGTH (fn_entry_insts callee) < dimword (:256) /\
  wf_function out ==>
  (!x. retpc_var out x <=> retpc_var caller x) /\
  (!v. ~retpc_var out (STRCAT (inline_prefix ist.is_inline_count) v)) /\
  opaque_use_ok out /\
  (!inst x. MEM inst (fn_insts out) /\ MEM x inst.inst_outputs /\ retpc_var out x ==>
     inst.inst_opcode = RETPC_PARAM \/
     (inst.inst_opcode = ASSIGN /\ ?y. inst.inst_operands = [Var y] /\ retpc_var out y) \/
     (inst.inst_opcode = PHI /\
      (?y. MEM (Var y) inst.inst_operands /\ retpc_var out y) /\
      (!y. MEM (Var y) inst.inst_operands ==> retpc_var out y))) /\
  (!i j x. MEM i (fn_insts out) /\ MEM j (fn_insts out) /\
     MEM x i.inst_outputs /\ MEM x j.inst_outputs /\ retpc_var out x ==> i = j) /\
  EVERY (\x. LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts out)) = 1)
    (FLAT (MAP (\i. i.inst_outputs) (FILTER (\i. i.inst_opcode = PARAM) (fn_insts out))))
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inline_one_site_retpc_origins_at))
QED

Theorem inline_one_site_retpc_and_param_shape[local]:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\ MEM callee (reachable_ctx C).ctx_functions /\
  LENGTH (fn_entry_insts caller) < dimword (:256) /\
  LENGTH (fn_entry_insts callee) < dimword (:256) /\
  wf_function out /\ fn_inst_wf out /\ no_dret out /\
  first_block_no_phi out /\ fn_defs_reach_uses out /\ fn_phis_cover_preds out ==>
  opaque_use_ok out /\ retpc_shape_ok out /\
  EVERY (\x. LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts out)) = 1)
    (FLAT (MAP (\i. i.inst_outputs) (FILTER (\i. i.inst_opcode = PARAM) (fn_insts out))))
Proof
  strip_tac >> drule_all inline_one_site_retpc_origins >> strip_tac >>
  `!i. MEM i (fn_insts (reachable_fn out)) /\ MEM i.inst_opcode [RET; RETFMP; DRET] ==>
       ?front x. i.inst_operands = front ++ [Var x] /\ retpc_var out x` by
    (gen_tac >> disch_then (CONJUNCTS_THEN assume_tac) >>
     `i.inst_opcode <> DRET` by
       (qpat_assum `no_dret out` (assume_tac o REWRITE_RULE[dretDesugarDefsTheory.no_dret_def]) >>
        qpat_assum `MEM i (fn_insts (reachable_fn out))`
          (strip_assume_tac o REWRITE_RULE[MEM_reachable_fn_insts]) >>
        metis_tac[fn_insts_def, MEM_fn_insts_blocks, reachable_inst_fields]) >>
     `MEM i.inst_opcode [RET; RETFMP]` by fs[] >>
     drule_all inline_one_site_retpc_return_source >> strip_tac >>
     qexistsl_tac [`front`,`x`] >> simp[]) >>
  simp[] >> irule inline_retpc_pruning_from_writers >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem inline_one_site_entry_restrictions[local]:
  inline_one_site caller callee site ist = SOME (out,ist') /\ inliner_shape_ok C /\
  MEM caller (reachable_ctx C).ctx_functions /\ MEM callee (reachable_ctx C).ctx_functions /\
  param_layout_ok out /\
  FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts out) = FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts caller) ==>
  (C.ctx_entry = SOME out.fn_name ==> entry_fn_no_return out /\ entry_fn_no_params out) /\
  (C.ctx_entry <> SOME out.fn_name ==>
     EVERY (\i. ~MEM i.inst_opcode [STOP; RETURN]) (fn_insts out))
Proof
  strip_tac >>
  `out.fn_name = caller.fn_name` by metis_tac[inline_one_site_name] >>
  `C.ctx_entry <> SOME callee.fn_name` by
    (strip_tac >> drule inline_one_site_selected_call >> strip_tac >>
     `inliner_call_path C caller.fn_name callee.fn_name` by
       metis_tac[inliner_reachable_call_path] >>
     metis_tac[inliner_no_path_to_entry]) >>
  `o1_fn_shape (reachable_ctx C) caller /\ o1_fn_shape (reachable_ctx C) callee /\
   param_layout_ok caller` by
    (fs[inliner_shape_ok_def, o1_ctx_shape_def, EVERY_MEM] >> metis_tac[]) >>
  fs[o1_fn_shape_def, reachable_ctx_def] >>
  conj_tac
  >- (strip_tac >>
      qpat_assum `C.ctx_entry = SOME caller.fn_name ==> _` (drule_then strip_assume_tac) >>
      drule_all inline_one_site_entry_function >> simp[]) >>
  strip_tac >> mp_tac inline_one_site_no_stop_return >> simp[]
QED

(* Intrinsic clauses of the changed caller, independent of output call
   targets and of the pointer discipline used for the DALLOCA clause. *)
Theorem inline_one_site_local_shape:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\ MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (reachable_ctx C).ctx_functions ==>
  wf_function out /\ fn_inst_wf out /\ fn_shape_ok out /\
  first_block_no_preds out /\ first_block_no_phi out /\ fn_label_refs_ok out /\ no_dret out /\
  (C.ctx_entry = SOME out.fn_name ==> entry_fn_no_return out /\ entry_fn_no_params out) /\
  (C.ctx_entry <> SOME out.fn_name ==>
     EVERY (\i. ~MEM i.inst_opcode [STOP; RETURN]) (fn_insts out)) /\
  fn_defs_reach_uses out /\ fn_phis_cover_preds out /\ param_layout_ok out /\
  EVERY (\x. LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts out)) = 1)
    (FLAT (MAP (\i. i.inst_outputs) (FILTER (\i. i.inst_opcode = PARAM) (fn_insts out)))) /\
  EVERY (\i. label_positions_ok i /\
    (i.inst_opcode = PHI ==>
       EVERY (\op. !l. op = Label l ==> MEM l (fn_labels out)) i.inst_operands) /\
    (i.inst_opcode = INVOKE ==>
       ALL_DISTINCT i.inst_outputs /\
       EVERY (\op. !v. op = Var v ==> ~MEM v i.inst_outputs) (TL i.inst_operands)))
    (fn_insts out) /\
  FILTER (\x. is_param_opcode x.inst_opcode) (fn_entry_insts out) =
  FILTER (\x. is_param_opcode x.inst_opcode) (fn_entry_insts caller) /\
  fn_retpc_param out = fn_retpc_param caller /\
  (!r. MEM r (fn_return_insts out) ==> MEM r (fn_return_insts caller))
Proof
  strip_tac >>
  drule_all inline_one_site_syntax_from_context >> strip_tac >>
  drule_all inline_one_site_signatures >> strip_tac >>
  drule_all inline_one_site_cfg_transport >> simp[LET_THM] >> strip_tac >>
  drule_all inline_one_site_defs_reach_uses >> strip_tac >>
  `LENGTH (fn_entry_insts caller) < dimword (:256) /\
   LENGTH (fn_entry_insts callee) < dimword (:256)` by fs[EVERY_MEM] >>
  drule_all inline_one_site_retpc_and_param_shape >> strip_tac >>
  drule_all inline_one_site_entry_restrictions >> strip_tac >>
  simp[fn_shape_ok_def] >>
  fs[EVERY_MEM, inst_shape_ok_def, inliner_phi_labels_closed_def] >> metis_tac[]
QED

Theorem site_reachable_ctx_ids[local]:
  ctx_inst_ids_distinct C ==> ctx_inst_ids_distinct (reachable_ctx C)
Proof
  simp[o1FnScheduleDecompHelpersTheory.ctx_inst_ids_distinct_ir_ids, reachable_ctx_def] >>
  qmatch_goalsub_abbrev_tac `FILTER keep fns` >>
  qpat_x_assum `Abbrev _` kall_tac >>
  qid_spec_tac `fns` >> Induct >> simp[] >>
  qx_gen_tac `fn` >> Cases_on `keep fn` >>
  simp[ALL_DISTINCT_APPEND, MEM_FLAT, MEM_MAP, MEM_FILTER] >> metis_tac[]
QED

Theorem site_fn_dalloca_not_opaque[local]:
  fn_ptr_ok P fn /\ fn_inst_wf fn ==>
  !inst x. MEM inst (fn_insts fn) /\ inst.inst_opcode = DALLOCA /\
    MEM x inst.inst_outputs ==> ~gas_var fn x /\ ~retpc_var fn x
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `inst_wf inst` by
    (fs[fn_inst_wf_def, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  metis_tac[inline_dalloca_not_opaque]
QED

Theorem inline_at_site_shape_ok:
  inline_at_site reach callee site_id C.ctx_functions ist = (fns,ist') /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  EVERY (fn_ptr_ok P) fns ==>
  inliner_shape_ok (C with ctx_functions := fns) /\
  inliner_site_fresh (C with ctx_functions := fns) ist' /\
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (reachable_ctx (C with ctx_functions := fns)).ctx_functions
Proof
  strip_tac >>
  drule_all inline_at_site_structure_fresh >> strip_tac >>
  reverse conj_tac >- (conj_tac >- first_assum ACCEPT_TAC >>
                      drule_all inline_at_site_entry_length >> simp[]) >>
  `!src out. MEM src (reachable_ctx C).ctx_functions /\
    inline_one_site src callee site_id ist = SOME (out,ist') ==>
    (IS_SOME (fn_retpc_param src) ==> IS_SOME (fn_retpc_param out)) /\
    LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts out)) = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts src)) /\
    (!r. MEM r (fn_return_insts out) ==> MEM r (fn_return_insts src))` by
    (rpt gen_tac >> strip_tac >> drule_all inline_one_site_signatures >> simp[]) >>
  drule_all inline_at_site_context_clauses >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule site_reachable_ctx_ids >> strip_tac >>
  pure_rewrite_tac[inliner_shape_ok_def, o1_ctx_shape_def, LET_THM] >> BETA_TAC >>
  asm_rewrite_tac[] >> simp[] >>
  pure_rewrite_tac[GSYM EVERY_CONJ] >>
  simp[Once EVERY_MEM] >> qx_gen_tac `fn` >> strip_tac >>
  qpat_x_assum `EVERY (fn_invoke_ok _) _`
    (drule_then assume_tac o REWRITE_RULE [EVERY_MEM]) >>
  `(reachable_ctx (C with ctx_functions := fns)).ctx_entry = C.ctx_entry /\
   (reachable_ctx C).ctx_entry = C.ctx_entry` by simp[reachable_ctx_def] >>
  drule_all inline_at_site_reachable_origin >> strip_tac
  >- (gvs[] >>
      qpat_x_assum `inliner_shape_ok C` mp_tac >>
      simp[inliner_shape_ok_def, o1_ctx_shape_def, LET_THM, EVERY_MEM] >>
      strip_tac >>
      qpat_assum `!a. MEM a _ ==> o1_fn_shape _ a`
        (drule_then strip_assume_tac o REWRITE_RULE [o1_fn_shape_def]) >>
      qpat_assum `!a. MEM a _ ==> param_layout_ok a /\ _`
        (drule_then strip_assume_tac) >>
      simp[o1_fn_shape_def] >> asm_rewrite_tac[] >>
      rpt strip_tac >>
      qpat_x_assum `!i. MEM i (fn_insts fn) ==> label_positions_ok i /\ _`
        (drule_then strip_assume_tac) >> fs[] >>
      qpat_x_assum `inst.inst_opcode = INVOKE ==> _` (drule_then strip_assume_tac) >>
      qpat_x_assum `!op. MEM op (TL inst.inst_operands) ==> _` (drule_then mp_tac) >> simp[]) >>
  drule_all inline_one_site_local_shape >> strip_tac >>
  `fn_ptr_ok P fn` by fs[reachable_ctx_def, MEM_FILTER, EVERY_MEM] >>
  conj_tac
  >- (simp[o1_fn_shape_def] >>
      rpt gen_tac >> strip_tac >>
      irule site_fn_dalloca_not_opaque >> simp[] >>
      conj_tac >- (qexists_tac `inst` >> simp[]) >> qexists_tac `P` >> simp[]) >>
  fs[fn_shape_ok_def]
QED

Theorem inliner_raw_prefix_shape:
  inliner_shape_ok C /\ raw_reachable vs C fn inst s ==>
  opaque_use_ok fn /\ inst_wf inst /\ wf_function fn /\
  inst_shape_ok inst /\ param_layout_ok fn /\ retpc_shape_ok fn
Proof
  strip_tac >>
  `ctx_wf C` by metis_tac[inliner_shape_ctx_wf] >>
  drule_all raw_prefix_in_reachable_ctx >> strip_tac >>
  drule_then strip_assume_tac raw_reachable_members >>
  fs[inliner_shape_ok_def, o1_ctx_shape_def, EVERY_MEM] >>
  `o1_fn_shape (reachable_ctx C) fn` by metis_tac[] >>
  fs[o1_fn_shape_def, fn_shape_ok_def, fn_inst_wf_fn_insts, EVERY_MEM] >>
  metis_tac[]
QED

Theorem entered_active_non_phi:
  wf_function fn /\ enters_block fn s t /\ active_inst fn inst t ==>
  inst.inst_opcode <> PHI
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  fs[enters_block_def] >>
  drule_then assume_tac eval_phis_preserves_current_bb >>
  gvs[get_instruction_def, AllCaseEqs()] >>
  irule phi_prefix_not_phi >> simp[] >>
  `bb_well_formed bb` by metis_tac[lookup_block_MEM, wf_function_def] >>
  fs[bb_well_formed_def]
QED

Theorem reachable_ptr_root_subsets:
  alloca_roots (reachable_fn fn) SUBSET alloca_roots fn /\
  ptr_roots P (reachable_fn fn) SUBSET ptr_roots P fn
Proof
  `!i. MEM i (fn_insts (reachable_fn fn)) /\
       (i.inst_opcode = ALLOCA \/ i.inst_opcode = DALLOCA \/
        i.inst_opcode = PARAM) ==> MEM i (fn_insts fn)` by
    (rpt strip_tac >> irule reachable_fn_insts_nonphi >> simp[]) >>
  `(reachable_fn fn).fn_name = fn.fn_name` by simp[reachable_fn_def] >>
  simp[ptr_roots_def, alloca_roots_def, SUBSET_DEF] >> metis_tac[]
QED

Theorem reachable_pointer_derived_subset:
  FINITE roots /\ FINITE roots' /\ roots SUBSET roots' ==>
  pointer_derived_vars (reachable_fn fn) roots SUBSET pointer_derived_vars fn roots'
Proof
  strip_tac >> irule pointer_derived_vars_least >> simp[] >>
  reverse conj_tac
  >- (irule SUBSET_TRANS >> qexists_tac `roots'` >>
      simp[SUBSET_DEF, roots_in_pointer_derived_vars]) >>
  rpt strip_tac >> drule reachable_fn_insts_mem >> strip_tac >>
  irule pointer_derived_vars_forward >> simp[] >>
  metis_tac[reachable_inst_fields]
QED

Theorem reachable_pred_membership:
  MEM pred (reachable_preds fn lbl) <=>
  fn_reachable fn pred /\ fn_cfg_edge fn pred lbl
Proof
  simp[reachable_preds_def, MEM_FILTER, MEM_MAP, fn_cfg_edge_def] >> metis_tac[]
QED

Theorem reachable_phi_operand:
  phi_well_formed inst.inst_operands /\ inst.inst_opcode = PHI ==>
  (MEM (Var u) (reachable_inst fn lbl inst).inst_operands <=>
   ?pred. MEM pred (reachable_preds fn lbl) /\
          MEM (pred,u) (phi_pairs inst.inst_operands))
Proof
  strip_tac >>
  simp[reachable_inst_def, inline_retpc_reachable_phi_operands]
QED

Theorem reachable_seed_from_inst:
  fn_inst_wf fn /\ MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  MEM inst bb.bb_instructions /\ MEM v inst.inst_outputs /\
  (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/
   inst.inst_opcode = PARAM /\
     ?idx. inst.inst_operands = [Lit idx] /\ w2n idx IN P fn.fn_name) ==>
  v IN ptr_roots P (reachable_fn fn)
Proof
  strip_tac >>
  `inst_wf inst` by metis_tac[fn_inst_wf_def] >>
  `inst_output inst = SOME v` by
    (fs[inst_wf_def] >> gvs[inst_output_def, LENGTH_EQ_NUM_compute]) >>
  `MEM inst (fn_insts (reachable_fn fn))` by
    (simp[MEM_reachable_fn_insts] >> qexistsl_tac [`bb`, `inst`] >>
     simp[reachable_inst_fields]) >>
  `(reachable_fn fn).fn_name = fn.fn_name` by simp[reachable_fn_def] >>
  simp[ptr_roots_def, alloca_roots_def] >> metis_tac[]
QED

Theorem reachable_observation:
  !g v. fn_obs g v ==> !fn. g = reachable_fn fn ==> fn_obs fn v
Proof
  ho_match_mp_tac fn_obs_ind >> rpt conj_tac >> rpt strip_tac >>
  gvs[] >>
  drule reachable_fn_insts_mem >> strip_tac >>
  metis_tac[fn_obs_rules, reachable_inst_fields]
QED

Theorem reachable_observed_operand:
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  MEM inst bb.bb_instructions /\
  MEM (Var u) (reachable_inst fn bb.bb_label inst).inst_operands /\
  MEM v inst.inst_outputs /\ v IN fn_obs (reachable_fn fn) ==>
  u IN fn_obs (reachable_fn fn)
Proof
  strip_tac >> irule fn_obs_output_operand >>
  qexistsl [`reachable_inst fn bb.bb_label inst`, `v`] >>
  simp[reachable_inst_fields, MEM_reachable_fn_insts] >> metis_tac[]
QED

Theorem reachable_entry_nonphi:
  wf_function fn /\ first_block_no_phi fn /\
  MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
  fn_entry_label fn = SOME bb.bb_label ==> inst.inst_opcode <> PHI
Proof
  Cases_on `fn.fn_blocks` >>
  gvs[fn_entry_label_def, entry_block_def, first_block_no_phi_def] >>
  strip_tac >> `MEM h fn.fn_blocks /\ MEM bb fn.fn_blocks` by simp[] >>
  `bb = h` by metis_tac[same_label_same_block] >> gvs[EVERY_MEM]
QED

Theorem reachable_ptr_propagate:
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  MEM inst bb.bb_instructions /\ is_pointer_preserving_op inst.inst_opcode /\
  MEM (Var u) (reachable_inst fn bb.bb_label inst).inst_operands /\
  u IN fn_pv P (reachable_fn fn) /\ MEM v inst.inst_outputs ==>
  v IN fn_pv P (reachable_fn fn)
Proof
  strip_tac >> irule fn_pv_forward >>
  qexistsl_tac [`reachable_inst fn bb.bb_label inst`, `u`] >>
  simp[reachable_inst_fields, MEM_reachable_fn_insts] >> metis_tac[]
QED

Theorem reachable_pv_subset:
  fn_pv P (reachable_fn fn) SUBSET fn_pv P fn
Proof
  simp[fn_pv_def] >> irule reachable_pointer_derived_subset >>
  simp[FINITE_ptr_roots, reachable_ptr_root_subsets]
QED

Theorem inliner_reachable_call_target_external_at:
  inliner_shape_ok_at shape ctx /\ MEM fn (reachable_ctx ctx).ctx_functions /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE /\
  inst.inst_operands = Label target::args ==>
  ~MEM target (fn_labels fn)
Proof
  rpt strip_tac >>
  drule_all inliner_root_invoke_at >> strip_tac >>
  `ctx_wf (reachable_ctx ctx)` by
    (Cases_on `shape` >> fs[inliner_shape_ok_at_def, inliner_shape_ok_def, o1_ctx_shape_def, o1_ctx_shape_at_def]) >>
  drule_all fcgAnalysisPropsTheory.invoke_direct_call >> strip_tac >>
  `target <> fn.fn_name` by
    (strip_tac >> Cases_on `shape` >> fs[inliner_shape_ok_at_def, inliner_shape_ok_def] >> metis_tac[prim_recTheory.LESS_REFL]) >>
  Cases_on `shape` >> gvs[inliner_shape_ok_at_def, inliner_shape_ok_def] >> metis_tac[]
QED

Theorem inline_one_site_signatures_at:
  inline_one_site caller callee site ist = SOME (caller',ist') /\
  inliner_shape_ok_at shape C /\ MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions ==>
  param_layout_ok caller' /\
  FILTER (\x. is_param_opcode x.inst_opcode) (fn_entry_insts caller') =
  FILTER (\x. is_param_opcode x.inst_opcode) (fn_entry_insts caller) /\
  fn_retpc_param caller' = fn_retpc_param caller /\
  FILTER (\i. i.inst_opcode = PARAM) (fn_insts caller') =
  FILTER (\i. i.inst_opcode = PARAM) (fn_insts caller) /\
  (!i. MEM i (fn_return_insts caller') ==> MEM i (fn_return_insts caller))
Proof
  strip_tac >>
  `param_layout_ok caller /\ param_layout_ok callee /\ no_dret caller /\ no_dret callee` by
    (Cases_on `shape` >> fs[inliner_shape_ok_at_def, inliner_shape_ok_def,
        o1_ctx_shape_def, o1_ctx_shape_at_def, o1_fn_shape_def, o1_fn_shape_at_def, EVERY_MEM] >>
     metis_tac[]) >>
  `!call args. MEM call (fn_insts caller) /\ call.inst_id = site /\ call.inst_opcode = INVOKE /\
    call.inst_operands = Label callee.fn_name::args ==>
    LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) <= LENGTH (rotate_invoke_ops call.inst_operands)` by
    (rpt strip_tac >> Cases_on `shape` >> fs[inliner_shape_ok_at_def, inliner_shape_ok_def] >>
     metis_tac[LESS_EQ_REFL]) >>
  drule_all inline_one_site_param_layout >> strip_tac >>
  `!xs. FILTER (\i. i.inst_opcode = PARAM)
     (FILTER (\i. is_param_opcode i.inst_opcode) xs) = FILTER (\i. i.inst_opcode = PARAM) xs` by
    (Induct >> simp[] >> rw[is_param_opcode_def] >> gvs[is_param_opcode_def]) >>
  `!fn. param_layout_ok fn ==>
    FILTER (\i. i.inst_opcode = PARAM) (fn_insts fn) =
    FILTER (\i. i.inst_opcode = PARAM) (fn_entry_insts fn)` by
    (rpt strip_tac >> irule inline_param_layout_filter >> simp[is_param_opcode_def]) >>
  metis_tac[inline_one_site_return_signature]
QED

Theorem inline_da_selected_return_layout_at:
  inliner_shape_ok_at shape C /\ MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) ==>
  !ri. MEM ri (fn_insts callee) /\ (ri.inst_opcode = RET \/ ri.inst_opcode = RETFMP) ==>
    raw_return_user_arity ri = SOME (LENGTH (EL i (EL b caller.fn_blocks).bb_instructions).inst_outputs) /\
    label_positions_ok ri
Proof
  strip_tac >> drule find_invoke_site_indices >>
  simp[] >> rpt (disch_then strip_assume_tac) >>
  `MEM (EL i (EL b caller.fn_blocks).bb_instructions) (fn_insts caller)` by
    metis_tac[fn_insts_def, MEM_fn_insts_blocks, EL_MEM] >>
  gen_tac >> disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >> conj_tac
  >- metis_tac[site_return_arity_at] >>
  `EVERY (inst_shape_ok_at shape) (fn_insts callee)` by
    metis_tac[inline_source_instruction_shape_at] >>
  qpat_x_assum `EVERY _ (fn_insts callee)` (mp_tac o Q.SPEC `ri` o REWRITE_RULE[EVERY_MEM]) >>
  simp[] >> strip_tac >>
  `~MEM ri.inst_opcode [DJMP; OFFSET; CODECOPY; ADD]` by fs[] >>
  fs[inst_shape_ok_at_regular_opcode, inst_shape_ok_def]
QED

Theorem inliner_reachable_ctx_edge_at[local]:
  inliner_shape_ok_at shape C /\ fn_directly_calls (reachable_ctx C) nm target ==>
  fn_directly_calls C nm target
Proof
  rw[fn_directly_calls_def] >>
  drule lookup_function_MEM >> drule fmpAnalysisPropsTheory.lookup_function_name >> strip_tac >>
  simp[reachable_ctx_def, MEM_FILTER] >> rpt strip_tac >>
  rename1 `MEM src C.ctx_functions` >>
  `lookup_function src.fn_name C.ctx_functions = SOME src` by
    metis_tac[ctx_wf_lookup_function_self, inliner_shape_ctx_wf_at] >>
  metis_tac[]
QED

Theorem inline_one_site_call_path_at[local]:
  inliner_shape_ok_at shape C /\ MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (out,ist') /\
  MEM inst (fn_insts out) /\ inst.inst_opcode = INVOKE ==>
  ?target args. inst.inst_operands = Label target::args /\
    inliner_call_path C caller.fn_name target
Proof
  strip_tac >>
  `ctx_wf (reachable_ctx C)` by
    metis_tac[inliner_shape_ctx_wf_at, reachable_ctx_wf_of_ctx_wf] >>
  `!f i nm ops. MEM f (reachable_ctx C).ctx_functions /\ MEM i (fn_insts f) /\
       i.inst_opcode = INVOKE /\ i.inst_operands = Label nm::ops ==>
       inliner_call_path C f.fn_name nm` by
    (rw[inliner_call_path_def] >> irule relationTheory.TC_SUBSET >>
     metis_tac[fcgAnalysisPropsTheory.invoke_direct_call]) >>
  drule_all inline_one_site_invoke_origin >> strip_tac
  >- metis_tac[inliner_root_invoke_at] >>
  drule clone_function_inst_origin >> strip_tac >>
  rename1 `MEM src (fn_insts callee)` >>
  `src.inst_opcode = INVOKE` by gvs[clone_instruction_def] >>
  `?target args. MEM target (reachable_ctx C).ctx_functions /\
     src.inst_operands = Label target.fn_name::args` by
    metis_tac[inliner_root_invoke_at] >>
  `~MEM target.fn_name (fn_labels callee)` by
    metis_tac[inliner_reachable_call_target_external_at] >>
  `orig.inst_operands = Label target.fn_name ::
    MAP (clone_operand (inline_prefix ist.is_inline_count) (fn_labels callee)) args` by
    metis_tac[clone_instruction_call_signature] >>
  `inliner_call_path C caller.fn_name callee.fn_name /\
    inliner_call_path C callee.fn_name target.fn_name` by
    metis_tac[inline_one_site_selected_call] >>
  gvs[inliner_call_path_def] >> metis_tac[TC_TRANSITIVE, transitive_def]
QED

Theorem inline_at_site_edge_path_at[local]:
  inline_at_site reach callee site C.ctx_functions ist = (fns,ist') /\
  inliner_shape_ok_at shape C /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  fn_directly_calls (C with ctx_functions := fns) nm target ==>
  TC (fn_directly_calls C) nm target
Proof
  strip_tac >>
  qpat_x_assum `fn_directly_calls _ _ _`
    (strip_assume_tac o REWRITE_RULE [fn_directly_calls_def]) >>
  rename1 `lookup_function nm _ = SOME out` >>
  `MEM out fns /\ out.fn_name = nm` by
    (fs[] >> metis_tac[lookup_function_MEM, fmpAnalysisPropsTheory.lookup_function_name]) >>
  drule_all inline_at_site_function_origin >> strip_tac
  >- (irule TC_SUBSET >> rw[fn_directly_calls_def] >>
      `lookup_function out.fn_name C.ctx_functions = SOME out` by
        metis_tac[ctx_wf_lookup_function_self, inliner_shape_ctx_wf_at] >>
      metis_tac[]) >>
  `MEM src (reachable_ctx C).ctx_functions` by
    (fs[reachable_ctx_def, MEM_FILTER, EVERY_MEM] >> res_tac) >>
  drule_all inline_one_site_call_path_at >> strip_tac >>
  gvs[inliner_call_path_def] >>
  irule TC_MONOTONE >> qexists_tac `fn_directly_calls (reachable_ctx C)` >>
  simp[] >> metis_tac[inliner_reachable_ctx_edge_at]
QED

Theorem inline_at_site_reachable_name_at:
  inline_at_site reach callee site C.ctx_functions ist = (fns,ist') /\
  inliner_shape_ok_at shape C /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  fcg_is_reachable (fcg_analyze (C with ctx_functions := fns)) nm ==>
  fcg_is_reachable (fcg_analyze C) nm
Proof
  strip_tac >>
  qabbrev_tac `C' = C with ctx_functions := fns` >>
  `ctx_wf C` by metis_tac[inliner_shape_ctx_wf_at] >>
  `ctx_fn_names C' = ctx_fn_names C /\ C'.ctx_entry = C.ctx_entry /\ ctx_wf C'` by
    (simp[Abbr `C'`] >> metis_tac[inline_at_site_context_shape]) >>
  drule_all fcg_analyze_reachable_sound >> strip_tac >>
  `C.ctx_entry = SOME entry_name` by metis_tac[] >>
  `MEM nm (ctx_fn_names C)` by metis_tac[fcg_analyze_reachable_in_context] >>
  irule fcg_analyze_reachable_complete >> simp[fcg_path_def] >>
  `RTC (RTC (fn_directly_calls C)) entry_name nm` suffices_by simp[] >>
  irule RTC_MONOTONE >> qexists_tac `fn_directly_calls C'` >>
  fs[fcg_path_def] >> metis_tac[inline_at_site_edge_path_at, TC_RTC]
QED

Theorem raw_prefix_non_phi:
  wf_function fn /\ raw_reachable vs C fn inst s ==> inst.inst_opcode <> PHI
Proof
  simp[Once raw_reachable_cases] >>
  disch_then strip_assume_tac
  >- metis_tac[entered_active_non_phi]
  >- (`ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
      imp_res_tac active_inst_block_lookup >>
      drule_all step_preserves_control_flow >> strip_tac >>
      drule_then assume_tac step_inst_ok_imp_not_phi >>
      gvs[get_instruction_def, AllCaseEqs()] >>
      `bb_well_formed bb` by metis_tac[lookup_block_MEM, wf_function_def] >>
      fs[bb_well_formed_def] >> metis_tac[prim_recTheory.LESS_SUC_REFL])
  >- metis_tac[entered_active_non_phi] >>
  metis_tac[entered_active_non_phi]
QED

Theorem inline_cfg_transport_indexed_at:
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
  inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (out,ist') ==>
  first_block_no_preds out /\ first_block_no_phi out /\ fn_phis_cover_preds out /\
  fn_entry_label out = fn_entry_label caller /\
  inline_cfg_namespace caller callee (EL b caller.fn_blocks).bb_label
    (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
    (inline_prefix ist.is_inline_count)
    (HD callee.fn_blocks).bb_label /\
  inline_cfg_edges caller callee out (EL b caller.fn_blocks).bb_label
    (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
    (inline_prefix ist.is_inline_count)
    (HD callee.fn_blocks).bb_label
    (\l. ?cb. lookup_block l callee.fn_blocks = SOME cb /\ inline_cfg_returns cb) /\
  inline_cfg_phi_origins caller callee out (EL b caller.fn_blocks).bb_label
    (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
    (inline_prefix ist.is_inline_count)
Proof
  strip_tac >>
  `!f. MEM f (reachable_ctx C).ctx_functions ==>
    wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\ first_block_no_phi f /\
    fn_phis_cover_preds f /\ inliner_phi_labels_closed f` by
    (rpt strip_tac >> mp_tac (Q.INST [`fn` |-> `f`] inliner_reachable_fn_shape_at) >>
     simp[] >> Cases_on `shape` >> simp[o1_fn_shape_at_def, o1_fn_shape_def]) >>
  qpat_x_assum `!f. MEM f _ ==> _` (fn th =>
    qspec_then `caller` mp_tac th >> qspec_then `callee` mp_tac th) >>
  simp[] >> ntac 2 (disch_then strip_assume_tac) >>
  drule_all inline_cfg_find_site_fresh >> simp[LET_THM] >> strip_tac >>
  qabbrev_tac `bb = EL b caller.fn_blocks` >>
  qabbrev_tac `p = inline_prefix ist.is_inline_count` >>
  qabbrev_tac `r = return_block_label p ist.is_label_counter` >>
  qabbrev_tac `ce = (HD callee.fn_blocks).bb_label` >>
  qabbrev_tac `raw = SND (inline_call_site p r ist.is_next_inst_id caller callee b i)` >>
  `ALL_DISTINCT (fn_labels raw)` by metis_tac[fix_inline_phis_structure] >>
  `caller.fn_blocks <> [] /\ callee.fn_blocks <> [] /\
   fn_succs_closed caller /\ fn_succs_closed callee` by
    metis_tac[wf_function_def, fn_has_entry_def] >>
  `out.fn_blocks <> []` by (drule_all inline_one_site_first_label >> simp[]) >>
  `MEM bb caller.fn_blocks` by (fs[oEL_THM] >> metis_tac[EL_MEM]) >>
  `inline_cfg_namespace caller callee bb.bb_label r p ce` by
    (simp[inline_cfg_namespace_def, Abbr `ce`, inline_cfg_head_label] >>
     simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  `inline_cfg_phi_origins caller callee out bb.bb_label r p` by
    (irule inline_cfg_phi_origins_splice >> metis_tac[markerTheory.Abbrev_def]) >>
  simp[] >>
  metis_tac[inline_cfg_first_preds, inline_cfg_first_phi, inline_cfg_phi_coverage,
            markerTheory.Abbrev_def]
QED

Theorem inline_one_site_cfg_transport_at:
  inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (out,ist') ==>
  ?b i. find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,i) /\
    first_block_no_preds out /\ first_block_no_phi out /\ fn_phis_cover_preds out /\
    fn_entry_label out = fn_entry_label caller /\
    inline_cfg_namespace caller callee (EL b caller.fn_blocks).bb_label
      (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
      (inline_prefix ist.is_inline_count)
      (HD callee.fn_blocks).bb_label /\
    inline_cfg_edges caller callee out (EL b caller.fn_blocks).bb_label
      (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
      (inline_prefix ist.is_inline_count)
      (HD callee.fn_blocks).bb_label
      (\l. ?cb. lookup_block l callee.fn_blocks = SOME cb /\ inline_cfg_returns cb) /\
    inline_cfg_phi_origins caller callee out (EL b caller.fn_blocks).bb_label
      (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
      (inline_prefix ist.is_inline_count)
Proof
  strip_tac >> Cases_on `find_invoke_site callee.fn_name site caller.fn_blocks 0`
  >- gvs[inline_one_site_def] >>
  PairCases_on `x` >> simp[] >>
  drule_all inline_cfg_transport_indexed_at >> simp[]
QED

Theorem inline_one_site_defs_reach_uses_at:
  inline_one_site caller callee site_id ist = SOME (out,ist') /\
  inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions ==>
  fn_defs_reach_uses out
Proof
  strip_tac >>
  `wf_function caller /\ wf_function callee /\ fn_inst_wf callee /\
   fn_defs_reach_uses caller /\ fn_defs_reach_uses callee /\ first_block_no_phi callee` by
    (Cases_on `shape` >>
     fs[inliner_shape_ok_at_def, inliner_shape_ok_def, o1_ctx_shape_def, o1_ctx_shape_at_def,
        o1_fn_shape_def, o1_fn_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
  `inliner_phi_labels_closed caller` by metis_tac[inliner_reachable_fn_shape_at] >>
  drule_all inline_one_site_cfg_transport_at >> simp[LET_THM] >> strip_tac >>
  drule_all inline_cfg_find_site_fresh >> simp_tac (srw_ss()) [LET_THM] >> strip_tac >>
  `!ri. MEM ri (fn_insts callee) /\ (ri.inst_opcode = RET \/ ri.inst_opcode = RETFMP) ==>
       raw_return_user_arity ri = SOME (LENGTH (EL i (EL b caller.fn_blocks).bb_instructions).inst_outputs) /\
       label_positions_ok ri` by
    (rpt gen_tac >> disch_tac >> metis_tac[inline_da_selected_return_layout_at]) >>
  qabbrev_tac `split = EL b caller.fn_blocks` >>
  qabbrev_tac `p = inline_prefix ist.is_inline_count` >>
  qabbrev_tac `r = return_block_label p ist.is_label_counter` >>
  qabbrev_tac `raw = SND (inline_call_site p r ist.is_next_inst_id caller callee b i)` >>
  `raw = SND (inline_call_site p r ist.is_next_inst_id caller callee b i)` by simp[Abbr `raw`] >>
  `MEM split caller.fn_blocks /\ i < LENGTH split.bb_instructions` by
    (qpat_x_assum `oEL b caller.fn_blocks = SOME split` mp_tac >>
     simp_tac (srw_ss()) [oEL_THM, AllCaseEqs()] >>
     metis_tac[EL_MEM, DECIDE ``n + 1 < m ==> n < m``]) >>
  `?callpre cont jump. inline_da_caller_layout out split i callpre cont /\
    cont.bb_label = r /\ (!v. ~MEM (Var v) jump.inst_operands) /\
    inline_da_caller_view callpre (TAKE i split.bb_instructions ++ [jump]) /\
    inline_da_caller_view cont (DROP (SUC i) split.bb_instructions) /\
    (!bb. MEM bb caller.fn_blocks /\ bb <> split ==>
      ?tb. MEM tb out.fn_blocks /\ tb.bb_label = bb.bb_label /\
           inline_da_caller_view tb bb.bb_instructions) /\
    (!bb. MEM bb callee.fn_blocks ==> ?tb. MEM tb out.fn_blocks /\
      inline_da_clone_layout p (fn_labels callee)
        (rotate_invoke_ops (EL i split.bb_instructions).inst_operands)
        (EL i split.bb_instructions).inst_outputs r bb tb)` by
    (drule_all inline_da_layout_indexed >> simp_tac (srw_ss()) [LET_THM] >> metis_tac[]) >>
  qpat_x_assum `out = fix_inline_phis _ _ _ _`
    (fn th => pure_once_rewrite_tac[GSYM th]) >>
  irule inline_da_join >> asm_rewrite_tac[] >>
  qexistsl_tac [`rotate_invoke_ops (EL i split.bb_instructions).inst_operands`,
    `callee`,`caller`,`callpre`,`cont`,`i`,`jump`, `(EL i split.bb_instructions).inst_outputs`,
    `p`,`r`,`split`] >> asm_rewrite_tac[]
QED

Theorem inliner_reachable_clone_call_signature_at:
  !shape ctx fn inst target args p.
    inliner_shape_ok_at shape ctx /\ MEM fn (reachable_ctx ctx).ctx_functions /\
    MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE /\
    inst.inst_operands = Label target::args ==>
    (clone_instruction p (fn_labels fn) inst).inst_operands =
      Label target::MAP (clone_operand p (fn_labels fn)) args /\
    LENGTH (clone_instruction p (fn_labels fn) inst).inst_outputs =
      LENGTH inst.inst_outputs /\
    (clone_instruction p (fn_labels fn) inst).inst_opcode = INVOKE
Proof
  rpt strip_tac >>
  `~MEM target (fn_labels fn)` by
    (irule inliner_reachable_call_target_external_at >> metis_tac[]) >>
  metis_tac[clone_instruction_call_signature]
QED

Theorem inline_at_site_entry_length_at:
  inline_at_site reach callee site C.ctx_functions ist = (fns,ist') /\
  inliner_shape_ok_at shape C /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (reachable_ctx C).ctx_functions ==>
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (reachable_ctx (C with ctx_functions := fns)).ctx_functions
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  `MEM fn fns /\
   fcg_is_reachable (fcg_analyze (C with ctx_functions := fns)) fn.fn_name` by
    fs[reachable_ctx_def, MEM_FILTER] >>
  drule_all inline_at_site_function_origin >> strip_tac >>
  `MEM src (reachable_ctx C).ctx_functions` by
    (simp[reachable_ctx_def, MEM_FILTER] >>
     metis_tac[inline_at_site_reachable_name_at, EVERY_MEM]) >>
  `LENGTH (fn_entry_insts src) < dimword (:256)` by res_tac >>
  metis_tac[inline_one_site_entry_length, LESS_EQ_LESS_TRANS]
QED

Theorem inline_one_site_vars_in_context_at[local]:
  inliner_shape_ok_at shape C /\ MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site_id ist = SOME (caller',ist') /\
  EVERY (inst_vars_in P) (fn_insts caller) /\
  (!v. P (STRCAT (inline_prefix ist.is_inline_count) v)) ==>
  EVERY (inst_vars_in P) (fn_insts caller')
Proof
  strip_tac >>
  Cases_on `find_invoke_site callee.fn_name site_id caller.fn_blocks 0`
  >- gvs[inline_one_site_def] >>
  PairCases_on `x` >>
  drule find_invoke_site_indices >>
  simp[] >> rpt strip_tac >>
  rename1 `find_invoke_site _ _ _ 0 = SOME (b,i)` >>
  `MEM (EL i (EL b caller.fn_blocks).bb_instructions) (fn_insts caller)` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[EL_MEM]) >>
  `EVERY (inst_vars_in P)
    (fn_insts (SND (inline_call_site (inline_prefix ist.is_inline_count)
      (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
      ist.is_next_inst_id caller callee b i)))` by
    (irule inline_call_site_vars_in >> simp[oEL_THM] >> rpt strip_tac >>
     irule site_return_arity_at >> metis_tac[]) >>
  qpat_x_assum `inline_one_site _ _ _ _ = _` mp_tac >>
  simp[inline_one_site_def, pairTheory.UNCURRY] >> CASE_TAC >>
  simp[] >> metis_tac[fix_inline_phis_vars_in]
QED

Theorem site_changed_function_structure_at[local]:
  inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site_id ist = SOME (caller',ist') ==>
  wf_function caller' /\
  EVERY (\bb. ~isPREFIX "inl" bb.bb_label \/
     ?k. k < ist'.is_inline_count /\ isPREFIX (inline_prefix k) bb.bb_label)
     caller'.fn_blocks /\
  EVERY (inst_vars_in (\v. ~isPREFIX "inl" v \/
    ?k. k < ist'.is_inline_count /\ isPREFIX (inline_prefix k) v))
    (fn_insts caller')
Proof
  strip_tac >>
  `MEM caller C.ctx_functions /\ MEM callee C.ctx_functions` by
    fs[reachable_ctx_def, MEM_FILTER] >>
  `wf_function caller /\ wf_function callee` by
    (Cases_on `shape` >> fs[inliner_shape_ok_at_def, inliner_shape_ok_def, EVERY_MEM]) >>
  drule_at (Pat `inline_one_site _ _ _ _ = _`) inline_one_site_structure >>
  (impl_tac >-
    (fs[site_fresh_fields, EVERY_FLAT, EVERY_MAP, combinTheory.o_DEF,
        EVERY_MEM, Excl "isPREFIX", Excl "isPREFIX_def"] >> metis_tac[])) >>
  strip_tac >>
  simp[Excl "isPREFIX", Excl "isPREFIX_def"] >>
  irule inline_one_site_vars_in_context_at >>
  goal_assum (drule_at (Pat `inline_one_site _ _ _ _ = _`)) >>
  qexistsl_tac [`C`, `shape`] >>
  drule inline_one_site_counter >> strip_tac >>
  simp[inline_label_bound_clone, Excl "isPREFIX", Excl "isPREFIX_def"] >>
  irule site_vars_bound_mono >>
  qexists_tac `ist.is_inline_count` >>
  fs[site_fresh_fields, EVERY_MEM, Excl "isPREFIX", Excl "isPREFIX_def"] >>
  metis_tac[]
QED

Theorem inline_at_site_structure_fresh_at:
  inline_at_site reach callee site_id C.ctx_functions ist = (fns,ist') /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  inliner_shape_ok_at shape C /\ inliner_site_fresh C ist ==>
  ctx_inst_ids_distinct (C with ctx_functions := fns) /\
  EVERY wf_function fns /\
  ALL_DISTINCT (MAP (\fn. fn.fn_name) fns) /\
  inliner_site_fresh (C with ctx_functions := fns) ist'
Proof
  strip_tac >>
  `EVERY (\id. id < ist'.is_next_inst_id) (FLAT (MAP fn_ir_inst_ids fns)) /\
   ctx_inst_ids_distinct (C with ctx_functions := fns)` by
    (drule_at (Pat `inline_at_site _ _ _ _ _ = _`) inline_at_site_ids >>
     disch_then (qspec_then `[]` mp_tac) >>
     Cases_on `shape` >>
     fs[site_fresh_fields, o1FnScheduleDecompHelpersTheory.ctx_inst_ids_distinct_ir_ids,
        inliner_shape_ok_at_def, inliner_shape_ok_def,
        Excl "isPREFIX", Excl "isPREFIX_def"]) >>
  `ALL_DISTINCT (MAP (\fn. fn.fn_name) fns)` by
    (drule inline_at_site_fn_names >> Cases_on `shape` >> fs[inliner_shape_ok_at_def, inliner_shape_ok_def]) >>
  simp[site_fresh_fields, Excl "isPREFIX", Excl "isPREFIX_def"] >>
  drule inline_at_site_split >> strip_tac
  >- (Cases_on `shape` >> gvs[inliner_shape_ok_at_def, inliner_shape_ok_def, site_fresh_fields,
         Excl "isPREFIX", Excl "isPREFIX_def"]) >>
  `MEM caller (reachable_ctx C).ctx_functions` by
    (fs[reachable_ctx_def, MEM_FILTER, MEM_APPEND, EVERY_MEM] >> metis_tac[]) >>
  drule_all site_changed_function_structure_at >> strip_tac >>
  conj_tac >- (Cases_on `shape` >> fs[inliner_shape_ok_at_def, inliner_shape_ok_def, EVERY_APPEND]) >>
  CONV_TAC (REWR_CONV EVERY_MEM) >> qx_gen_tac `fn` >> strip_tac >>
  Cases_on `fn = caller'`
  >- gvs[Excl "isPREFIX", Excl "isPREFIX_def"] >>
  qpat_x_assum `MEM fn (reachable_ctx (C with ctx_functions := fns)).ctx_functions`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [reachable_ctx_def, MEM_FILTER]) >>
  `fcg_is_reachable (fcg_analyze C) fn.fn_name` by
    metis_tac[inline_at_site_reachable_name_at] >>
  `MEM fn (reachable_ctx C).ctx_functions` by
    (simp[reachable_ctx_def, MEM_FILTER, MEM_APPEND] >>
     qpat_x_assum `MEM fn fns` mp_tac >> simp[MEM_APPEND] >> metis_tac[]) >>
  `ist.is_inline_count <= ist'.is_inline_count` by
    (drule inline_one_site_counter >> simp[]) >>
  qpat_x_assum `inliner_site_fresh C ist`
    (strip_assume_tac o REWRITE_RULE [site_fresh_fields]) >>
  qpat_x_assum `EVERY _ (reachable_ctx C).ctx_functions`
    (qspec_then `fn` mp_tac o REWRITE_RULE [Once EVERY_MEM]) >>
  simp[Excl "isPREFIX", Excl "isPREFIX_def"] >> strip_tac >>
  conj_tac >- metis_tac[inline_blocks_bound_mono] >>
  metis_tac[site_vars_bound_mono]
QED

Theorem inline_one_site_retpc_return_source_at[local]:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\
  MEM callee (reachable_ctx C).ctx_functions /\
  MEM ret (fn_insts (reachable_fn out)) /\ MEM ret.inst_opcode [RET; RETFMP] ==>
  ?front x. ret.inst_operands = front ++ [Var x] /\ retpc_var caller x
Proof
  strip_tac >>
  `wf_function caller /\ wf_function callee /\ retpc_shape_ok caller` by
    (Cases_on `shape` >>
     fs[inliner_shape_ok_at_def, inliner_shape_ok_def, o1_ctx_shape_def, o1_ctx_shape_at_def,
        o1_fn_shape_def, o1_fn_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
  drule_all inline_one_site_cfg_transport_at >> simp[LET_THM] >> strip_tac >>
  drule_all inline_cfg_find_site_fresh >> simp[LET_THM] >> strip_tac >>
  qpat_x_assum `MEM ret (fn_insts (reachable_fn out))` mp_tac >>
  simp[MEM_reachable_fn_insts] >> disch_then (qx_choose_then `tb` strip_assume_tac) >>
  `ret.inst_opcode <> PHI` by fs[] >>
  `MEM ret tb.bb_instructions` by metis_tac[reachable_inst_fields] >>
  drule_all inline_retpc_fix_block_origin >> strip_tac >>
  drule_all inline_retpc_raw_block_origin >>
  disch_then (qx_choose_then `src` strip_assume_tac) >>
  `MEM src.bb_label (fn_labels caller)` by metis_tac[inline_da_block_label] >>
  `fn_reachable caller src.bb_label` by
    (irule inline_retpc_block_reachable >> metis_tac[]) >>
  `MEM ret (fn_insts (reachable_fn caller))` by
    (simp[MEM_reachable_fn_insts] >> metis_tac[reachable_inst_fields]) >>
  fs[retpc_shape_ok_def] >> metis_tac[reachable_retpc_var]
QED

Theorem inline_one_site_retpc_and_param_shape_at[local]:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\ MEM callee (reachable_ctx C).ctx_functions /\
  LENGTH (fn_entry_insts caller) < dimword (:256) /\
  LENGTH (fn_entry_insts callee) < dimword (:256) /\
  wf_function out /\ fn_inst_wf out /\ no_dret out /\
  first_block_no_phi out /\ fn_defs_reach_uses out /\ fn_phis_cover_preds out ==>
  opaque_use_ok out /\ retpc_shape_ok out /\
  EVERY (\x. LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts out)) = 1)
    (FLAT (MAP (\i. i.inst_outputs) (FILTER (\i. i.inst_opcode = PARAM) (fn_insts out))))
Proof
  strip_tac >> drule_all inline_one_site_retpc_origins_at >> strip_tac >>
  `!i. MEM i (fn_insts (reachable_fn out)) /\ MEM i.inst_opcode [RET; RETFMP; DRET] ==>
       ?front x. i.inst_operands = front ++ [Var x] /\ retpc_var out x` by
    (gen_tac >> disch_then (CONJUNCTS_THEN assume_tac) >>
     `i.inst_opcode <> DRET` by
       (qpat_assum `no_dret out` (assume_tac o REWRITE_RULE[dretDesugarDefsTheory.no_dret_def]) >>
        qpat_assum `MEM i (fn_insts (reachable_fn out))`
          (strip_assume_tac o REWRITE_RULE[MEM_reachable_fn_insts]) >>
        metis_tac[fn_insts_def, MEM_fn_insts_blocks, reachable_inst_fields]) >>
     `MEM i.inst_opcode [RET; RETFMP]` by fs[] >>
     drule_all inline_one_site_retpc_return_source_at >> strip_tac >>
     qexistsl_tac [`front`,`x`] >> simp[]) >>
  simp[] >> irule inline_retpc_pruning_from_writers >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem inline_one_site_entry_restrictions_at[local]:
  inline_one_site caller callee site ist = SOME (out,ist') /\ inliner_shape_ok_at shape C /\
  MEM caller (reachable_ctx C).ctx_functions /\ MEM callee (reachable_ctx C).ctx_functions /\
  param_layout_ok out /\
  FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts out) =
  FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts caller) ==>
  (C.ctx_entry = SOME out.fn_name ==> entry_fn_no_return out /\ entry_fn_no_params out) /\
  (C.ctx_entry <> SOME out.fn_name ==>
     EVERY (\i. ~MEM i.inst_opcode [STOP; RETURN]) (fn_insts out))
Proof
  strip_tac >>
  `out.fn_name = caller.fn_name` by metis_tac[inline_one_site_name] >>
  `C.ctx_entry <> SOME callee.fn_name` by
    (drule inline_one_site_selected_call >> strip_tac >>
     metis_tac[inliner_reachable_invoke_not_entry_at]) >>
  `o1_fn_shape_at shape (reachable_ctx C) caller /\ o1_fn_shape_at shape (reachable_ctx C) callee` by
    metis_tac[inliner_reachable_fn_shape_at] >>
  `param_layout_ok caller` by
    (Cases_on `shape` >> fs[inliner_shape_ok_at_def, inliner_shape_ok_def, EVERY_MEM] >>
     metis_tac[]) >>
  Cases_on `shape` >> fs[o1_fn_shape_at_def, o1_fn_shape_def, reachable_ctx_def] >>
  (conj_tac
   >- (strip_tac >>
       qpat_assum `C.ctx_entry = SOME caller.fn_name ==> _` (drule_then strip_assume_tac) >>
       drule_all inline_one_site_entry_function >> simp[]) >>
   strip_tac >> mp_tac inline_one_site_no_stop_return >> simp[])
QED

Theorem inline_one_site_local_shape_at:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\ MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (reachable_ctx C).ctx_functions ==>
  wf_function out /\ fn_inst_wf out /\ fn_shape_ok_at shape out /\
  first_block_no_preds out /\ first_block_no_phi out /\ fn_label_refs_ok_at shape out /\ no_dret out /\
  (C.ctx_entry = SOME out.fn_name ==> entry_fn_no_return out /\ entry_fn_no_params out) /\
  (C.ctx_entry <> SOME out.fn_name ==>
     EVERY (\i. ~MEM i.inst_opcode [STOP; RETURN]) (fn_insts out)) /\
  fn_defs_reach_uses out /\ fn_phis_cover_preds out /\ param_layout_ok out /\
  EVERY (\x. LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts out)) = 1)
    (FLAT (MAP (\i. i.inst_outputs) (FILTER (\i. i.inst_opcode = PARAM) (fn_insts out)))) /\
  EVERY (\i. (i.inst_opcode = PHI ==>
       EVERY (\op. !l. op = Label l ==> MEM l (fn_labels out)) i.inst_operands) /\
    (i.inst_opcode = INVOKE ==>
       ALL_DISTINCT i.inst_outputs /\
       EVERY (\op. !v. op = Var v ==> ~MEM v i.inst_outputs) (TL i.inst_operands)))
    (fn_insts out) /\
  FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts out) =
  FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts caller) /\
  fn_retpc_param out = fn_retpc_param caller /\
  (!r. MEM r (fn_return_insts out) ==> MEM r (fn_return_insts caller))
Proof
  strip_tac >>
  drule_all inline_one_site_syntax_from_context_at >> strip_tac >>
  drule_all inline_one_site_signatures_at >> strip_tac >>
  drule_all inline_one_site_cfg_transport_at >> simp[LET_THM] >> strip_tac >>
  drule_all inline_one_site_defs_reach_uses_at >> strip_tac >>
  `LENGTH (fn_entry_insts caller) < dimword (:256) /\
   LENGTH (fn_entry_insts callee) < dimword (:256)` by fs[EVERY_MEM] >>
  drule_all inline_one_site_retpc_and_param_shape_at >> strip_tac >>
  drule_all inline_one_site_entry_restrictions_at >> strip_tac >>
  simp[fn_shape_ok_at_components] >>
  fs[EVERY_MEM, inliner_phi_labels_closed_def] >> metis_tac[]
QED

Theorem inline_at_site_reachable_origin_at[local]:
  inline_at_site reach callee site C.ctx_functions ist = (fns,ist') /\
  inliner_shape_ok_at shape C /\ MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  MEM out (reachable_ctx (C with ctx_functions := fns)).ctx_functions ==>
  ?src. MEM src (reachable_ctx C).ctx_functions /\ out.fn_name = src.fn_name /\
        (out = src \/ MEM src.fn_name reach /\
         inline_one_site src callee site ist = SOME (out,ist'))
Proof
  strip_tac >>
  `MEM out fns /\
   fcg_is_reachable (fcg_analyze (C with ctx_functions := fns)) out.fn_name` by
     fs[reachable_ctx_def, MEM_FILTER] >>
  drule_all inline_at_site_reachable_name_at >> strip_tac >>
  drule_all inline_at_site_function_origin >> strip_tac >>
  simp[reachable_ctx_def, MEM_FILTER] >> metis_tac[]
QED

Theorem inliner_reachable_name_prefix_fresh_at[local]:
  inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  MEM fn (reachable_ctx C).ctx_functions ==>
  ~isPREFIX (inline_prefix ist.is_inline_count) fn.fn_name
Proof
  strip_tac >>
  `fn_entry_label fn = SOME fn.fn_name` by
    (Cases_on `shape` >>
     fs[inliner_shape_ok_at_def, inliner_shape_ok_def, o1_ctx_shape_def,
        o1_ctx_shape_at_def, o1_fn_shape_def, o1_fn_shape_at_def,
        fn_shape_ok_def, fn_shape_ok_at_components, EVERY_MEM] >> metis_tac[]) >>
  `MEM fn.fn_name (fn_labels fn)` by
    (Cases_on `fn.fn_blocks` >> gvs[fn_entry_label_def, entry_block_def, fn_labels_def]) >>
  irule inline_label_bound_fresh >>
  fs[inliner_site_fresh_def, EVERY_APPEND, EVERY_MEM,
     Excl "isPREFIX", Excl "isPREFIX_def"] >> metis_tac[]
QED

Theorem inline_at_site_context_labels_at[local]:
  inline_at_site reach callee site C.ctx_functions ist = (fns,ist') /\
  inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  MEM fn (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
  MEM other (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
  fn.fn_name <> other.fn_name ==>
  ~MEM other.fn_name (fn_labels fn)
Proof
  strip_tac >>
  `?src. MEM src (reachable_ctx C).ctx_functions /\ fn.fn_name = src.fn_name /\
    (fn = src \/ inline_one_site src callee site ist = SOME (fn,ist'))` by
    metis_tac[inline_at_site_reachable_origin_at] >>
  `?peer. MEM peer (reachable_ctx C).ctx_functions /\ other.fn_name = peer.fn_name` by
    metis_tac[inline_at_site_reachable_origin_at] >>
  `~MEM peer.fn_name (fn_labels src)` by
    (fs[inliner_shape_ok_at_def] >> metis_tac[]) >>
  `~isPREFIX (inline_prefix ist.is_inline_count) peer.fn_name` by
    metis_tac[inliner_reachable_name_prefix_fresh_at] >>
  metis_tac[inline_one_site_label_origin]
QED

Theorem inliner_reachable_invoke_layout_at[local]:
  inliner_shape_ok_at ShapeO2 C /\ MEM src (reachable_ctx C).ctx_functions /\
  MEM inst (fn_insts src) /\ inst.inst_opcode = INVOKE ==>
  ?target args. MEM target (reachable_ctx C).ctx_functions /\
    inst.inst_operands = Label target.fn_name :: args /\
    IS_SOME (fn_retpc_param target) /\
    LENGTH args + 1 = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts target)) /\
    EVERY (\r. raw_return_user_arity r = SOME (LENGTH inst.inst_outputs))
      (fn_return_insts target)
Proof
  strip_tac >> drule_all inliner_root_invoke_at >> strip_tac >>
  rename1 `MEM target (reachable_ctx C).ctx_functions` >>
  qexistsl_tac [`target`, `args`] >>
  fs[inliner_shape_ok_at_def, rotate_invoke_ops_def] >> metis_tac[]
QED

Theorem inline_at_site_call_origin_at[local]:
  inline_at_site reach callee site C.ctx_functions ist = (fns,ist') /\
  inliner_shape_ok_at ShapeO2 C /\ MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  MEM fn (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE ==>
  ?target args. MEM target (reachable_ctx C).ctx_functions /\
    inst.inst_operands = Label target.fn_name :: args /\
    inliner_call_path C fn.fn_name target.fn_name /\
    IS_SOME (fn_retpc_param target) /\
    LENGTH args + 1 = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts target)) /\
    EVERY (\r. raw_return_user_arity r = SOME (LENGTH inst.inst_outputs))
      (fn_return_insts target)
Proof
  strip_tac >> drule_all inline_at_site_reachable_origin_at >> strip_tac
  >- (gvs[] >>
      drule_all inliner_reachable_invoke_layout_at >> strip_tac >>
      fs[inliner_call_path_def] >>
      metis_tac[fcgAnalysisPropsTheory.invoke_direct_call, TC_SUBSET,
                reachable_ctx_wf_of_ctx_wf, inliner_shape_ctx_wf_at]) >>
  drule_all inline_one_site_call_path_at >> strip_tac >>
  drule_all inline_one_site_invoke_origin >> strip_tac
  >- (drule_all inliner_reachable_invoke_layout_at >> strip_tac >> gvs[] >> metis_tac[]) >>
  drule clone_function_inst_origin >> strip_tac >>
  rename1 `MEM original (fn_insts callee)` >>
  `original.inst_opcode = INVOKE` by gvs[clone_instruction_def] >>
  `?target args. MEM target (reachable_ctx C).ctx_functions /\
    original.inst_operands = Label target.fn_name :: args /\
    IS_SOME (fn_retpc_param target) /\
    LENGTH args + 1 = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts target)) /\
    EVERY (\r. raw_return_user_arity r = SOME (LENGTH original.inst_outputs))
      (fn_return_insts target)` by metis_tac[inliner_reachable_invoke_layout_at] >>
  drule_all inliner_reachable_clone_call_signature_at >> strip_tac >>
  gvs[] >> metis_tac[]
QED

Theorem inliner_no_path_to_entry_at[local]:
  inliner_shape_ok_at ShapeO2 C /\ C.ctx_entry = SOME entry ==>
  ~inliner_call_path C nm entry
Proof
  strip_tac >>
  `!caller. ~fn_directly_calls (reachable_ctx C) caller entry` by
    (rpt strip_tac >> fs[fn_directly_calls_def] >>
     `(reachable_ctx C).ctx_entry = SOME entry` by simp[reachable_ctx_def] >>
     fs[inliner_shape_ok_at_def] >> metis_tac[lookup_function_MEM]) >>
  simp[inliner_call_path_def] >> metis_tac[TC_CASES2_E]
QED

Theorem inline_at_site_reachable_rank_at[local]:
  inline_at_site reach callee site C.ctx_functions ist = (fns,ist') /\
  inliner_shape_ok_at ShapeO2 C /\ MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach ==>
  ?rank : string -> num.
    !caller target.
      fn_directly_calls (reachable_ctx (C with ctx_functions := fns)) caller target ==>
      rank target < rank caller
Proof
  strip_tac >>
  `?rank : string -> num. !caller target.
     fn_directly_calls (reachable_ctx C) caller target ==> rank target < rank caller` by
    (fs[inliner_shape_ok_at_def] >> metis_tac[]) >>
  drule inliner_call_path_rank >> strip_tac >>
  qexists_tac `rank` >> rpt strip_tac >>
  fs[fn_directly_calls_def] >>
  rename1 `lookup_function caller _ = SOME fn` >>
  `MEM fn (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
   fn.fn_name = caller` by metis_tac[lookup_function_MEM, fmpAnalysisPropsTheory.lookup_function_name] >>
  drule_all inline_at_site_call_origin_at >> strip_tac >> gvs[]
QED

Theorem inline_at_site_invoke_layout_at[local]:
  inline_at_site reach callee site C.ctx_functions ist = (fns,ist') /\
  inliner_shape_ok_at ShapeO2 C /\ MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  ctx_wf (C with ctx_functions := fns) /\
  (!src out. MEM src (reachable_ctx C).ctx_functions /\
    inline_one_site src callee site ist = SOME (out,ist') ==>
    (IS_SOME (fn_retpc_param src) ==> IS_SOME (fn_retpc_param out)) /\
    LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts out)) = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts src)) /\
    (!r. MEM r (fn_return_insts out) ==> MEM r (fn_return_insts src))) /\
  MEM fn (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE ==>
  ?target args. MEM target (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
    inst.inst_operands = Label target.fn_name :: args /\
    IS_SOME (fn_retpc_param target) /\
    LENGTH (rotate_invoke_ops inst.inst_operands) = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts target)) /\
    EVERY (\r. raw_return_user_arity r = SOME (LENGTH inst.inst_outputs))
      (fn_return_insts target)
Proof
  strip_tac >> drule_all inline_at_site_call_origin_at >> strip_tac >>
  drule_all inline_at_site_invoke_target >> strip_tac >>
  qexistsl_tac [`target'`, `args`] >> gvs[rotate_invoke_ops_def] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  gvs[EVERY_MEM] >> metis_tac[]
QED

Theorem inline_at_site_context_clauses_at[local]:
  inline_at_site reach callee site C.ctx_functions ist = (fns,ist') /\
  inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  (!src out. MEM src (reachable_ctx C).ctx_functions /\
    inline_one_site src callee site ist = SOME (out,ist') ==>
    (IS_SOME (fn_retpc_param src) ==> IS_SOME (fn_retpc_param out)) /\
    LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts out)) = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts src)) /\
    (!r. MEM r (fn_return_insts out) ==> MEM r (fn_return_insts src))) ==>
  ctx_wf (reachable_ctx (C with ctx_functions := fns)) /\
  EVERY (fn_invoke_ok (ctx_fn_names (reachable_ctx (C with ctx_functions := fns)))) (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
  (!caller inst target args.
     MEM caller (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
     MEM inst (fn_insts caller) /\
     MEM target (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
     inst.inst_opcode = INVOKE /\
     inst.inst_operands = Label target.fn_name :: args ==>
     IS_SOME (fn_retpc_param target) /\
     LENGTH (rotate_invoke_ops inst.inst_operands) = LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts target)) /\
     EVERY (\r. raw_return_user_arity r = SOME (LENGTH inst.inst_outputs))
       (fn_return_insts target)) /\
  (!fn other. MEM fn (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
     MEM other (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
     fn.fn_name <> other.fn_name ==> ~MEM other.fn_name (fn_labels fn)) /\
  (!entry fn inst args.
     (reachable_ctx (C with ctx_functions := fns)).ctx_entry = SOME entry /\
     MEM fn (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
     MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE ==>
     inst.inst_operands <> Label entry :: args) /\
  (?rank : string -> num.
     !caller target. fn_directly_calls (reachable_ctx (C with ctx_functions := fns)) caller target ==>
     rank target < rank caller)
Proof
  strip_tac >>
  `ctx_wf (C with ctx_functions := fns)` by
    metis_tac[inliner_shape_ctx_wf_at, inline_at_site_context_shape] >>
  conj_asm1_tac >- metis_tac[reachable_ctx_wf_of_ctx_wf] >>
  conj_tac
  >- (simp[EVERY_MEM, fn_invoke_ok_def, ctx_fn_names_def, MEM_MAP] >>
      rpt strip_tac >> drule_all inline_at_site_invoke_layout_at >> metis_tac[]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> drule_all inline_at_site_invoke_layout_at >> strip_tac >>
      `ALL_DISTINCT (MAP (\fn. fn.fn_name)
         (reachable_ctx (C with ctx_functions := fns)).ctx_functions)` by
        fs[ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def] >>
      gvs[] >> metis_tac[venomInstPropsTheory.lookup_function_self, optionTheory.SOME_11]) >>
  conj_tac >- metis_tac[inline_at_site_context_labels_at] >>
  conj_tac
  >- (rpt strip_tac >> drule_all inline_at_site_call_origin_at >> strip_tac >> gvs[] >>
      fs[reachable_ctx_def] >> metis_tac[inliner_no_path_to_entry_at]) >>
  metis_tac[inline_at_site_reachable_rank_at]
QED

Theorem site_fn_dalloca_not_opaque[local]:
  ptr_defs_ok P fn /\ phi_ptr_ok P fn /\ fn_inst_wf fn ==>
  !inst x. MEM inst (fn_insts fn) /\ inst.inst_opcode = DALLOCA /\
    MEM x inst.inst_outputs ==> ~gas_var fn x /\ ~retpc_var fn x
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `inst_wf inst` by
    (fs[fn_inst_wf_def, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  metis_tac[inline_dalloca_not_opaque_from_defs]
QED

Theorem inline_clone_data_label[local]:
  fn_data_label_operand i l /\
  j.inst_opcode = i.inst_opcode /\
  i.inst_operands = MAP (clone_operand p labs) j.inst_operands /\
  (!k. MEM (Label k) j.inst_operands ==> ~MEM k labs) ==>
  fn_data_label_operand j l
Proof
  simp[fn_data_label_operand_def] >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qpat_x_assum `_ \/ _` strip_assume_tac >> fs[] >>
  qpat_x_assum `_ = MAP _ _` (mp_tac o SYM) >>
  simp[MAP_EQ_CONS] >> rpt strip_tac >>
  rename1 `Label l = clone_operand p labs op` >>
  Cases_on `op` >> gvs[clone_operand_def, AllCaseEqs()] >>
  rename1 `Lit _ = clone_operand p labs dst` >>
  Cases_on `dst` >> gvs[clone_operand_def, AllCaseEqs()]
QED

Theorem inline_one_site_data_label_origin[local]:
  inliner_shape_ok_at ShapeO2 C /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_one_site caller callee site ist = SOME (out,ist') /\
  MEM inst (fn_insts out) /\ fn_data_label_operand inst l ==>
  (?i. MEM i (fn_insts caller) /\ fn_data_label_operand i l) \/
  (?i. MEM i (fn_insts callee) /\ fn_data_label_operand i l)
Proof
  strip_tac >>
  `MEM inst.inst_opcode [OFFSET; CODECOPY]` by fs[fn_data_label_operand_def] >>
  `inst.inst_opcode <> PHI /\ inst.inst_opcode <> ASSIGN /\ inst.inst_opcode <> JMP` by fs[] >>
  drule_all inline_one_site_nonsynth_origin >> strip_tac >- metis_tac[] >>
  disj2_tac >> qexists_tac `j` >> simp[] >>
  irule inline_clone_data_label >>
  qexistsl_tac [`inst`, `fn_labels callee`, `inline_prefix ist.is_inline_count`] >>
  simp[] >> rpt strip_tac >> metis_tac[inline_source_data_labels]
QED

Theorem inline_at_site_o2_extra_clauses[local]:
  inline_at_site reach callee site C.ctx_functions ist = (fns,ist') /\
  inliner_shape_ok_at ShapeO2 C /\ MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach ==>
  (!fn inst. MEM fn (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
     MEM inst (fn_insts fn) /\ inst.inst_opcode = DJMP ==>
     C.ctx_entry = SOME fn.fn_name) /\
  (!fn g inst l.
     MEM fn (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
     MEM g (reachable_ctx (C with ctx_functions := fns)).ctx_functions /\
     MEM inst (fn_insts fn) /\ fn_data_label_operand inst l ==>
     ~MEM l (fn_labels g) /\ ~isPREFIX "inl" l)
Proof
  strip_tac >>
  `(reachable_ctx C).ctx_entry = C.ctx_entry` by simp[reachable_ctx_def] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      drule_all inline_at_site_reachable_origin_at >> strip_tac
      >- (fs[inliner_shape_ok_at_def] >> metis_tac[]) >>
      `inst.inst_opcode <> ASSIGN /\ inst.inst_opcode <> JMP /\ inst.inst_opcode <> PHI` by simp[] >>
      drule_all inline_one_site_opcode_origin >>
      simp[] >> strip_tac
      >- (fs[inliner_shape_ok_at_def] >> metis_tac[]) >>
      `C.ctx_entry <> SOME callee.fn_name` by
        (strip_tac >> drule inline_one_site_selected_call >> strip_tac >>
         fs[inliner_shape_ok_at_def] >> metis_tac[]) >>
      fs[inliner_shape_ok_at_def] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  `?src. MEM src (reachable_ctx C).ctx_functions /\
    (fn = src \/ inline_one_site src callee site ist = SOME (fn,ist'))` by
    metis_tac[inline_at_site_reachable_origin_at] >>
  `?peer. MEM peer (reachable_ctx C).ctx_functions /\
    (g = peer \/ inline_one_site peer callee site ist = SOME (g,ist'))` by
    metis_tac[inline_at_site_reachable_origin_at] >>
  `?old j. MEM old (reachable_ctx C).ctx_functions /\
            MEM j (fn_insts old) /\ fn_data_label_operand j l` by
    metis_tac[inline_one_site_data_label_origin] >>
  `~MEM l (fn_labels peer) /\ ~isPREFIX "inl" l` by
    (fs[inliner_shape_ok_at_def, Excl "isPREFIX", Excl "isPREFIX_def"] >> metis_tac[]) >>
  `~isPREFIX (inline_prefix ist.is_inline_count) l` by
    (strip_tac >>
     `isPREFIX "inl" (inline_prefix ist.is_inline_count)` by
       simp[inline_prefix_def, stringTheory.STRCAT_def] >>
     metis_tac[IS_PREFIX_TRANS]) >>
  metis_tac[inline_one_site_label_origin]
QED

Theorem inline_at_site_o2_shape_ok:
  inline_at_site reach callee site_id C.ctx_functions ist = (fns,ist') /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  EVERY (\fn. ptr_defs_ok P fn /\ phi_ptr_ok P fn) fns ==>
  inliner_shape_ok_at ShapeO2 (C with ctx_functions := fns) /\
  inliner_site_fresh (C with ctx_functions := fns) ist' /\
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (reachable_ctx (C with ctx_functions := fns)).ctx_functions
Proof
  strip_tac >>
  drule_all inline_at_site_structure_fresh_at >> strip_tac >>
  reverse conj_tac >- (conj_tac >- first_assum ACCEPT_TAC >>
                      drule_all inline_at_site_entry_length_at >> simp[]) >>
  `!src out. MEM src (reachable_ctx C).ctx_functions /\
    inline_one_site src callee site_id ist = SOME (out,ist') ==>
    (IS_SOME (fn_retpc_param src) ==> IS_SOME (fn_retpc_param out)) /\
    LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts out)) =
    LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts src)) /\
    (!r. MEM r (fn_return_insts out) ==> MEM r (fn_return_insts src))` by
    (rpt gen_tac >> strip_tac >> drule_all inline_one_site_signatures_at >> simp[]) >>
  drule_all inline_at_site_context_clauses_at >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule site_reachable_ctx_ids >> strip_tac >>
  drule_all inline_at_site_o2_extra_clauses >> strip_tac >>
  `(reachable_ctx (C with ctx_functions := fns)).ctx_entry = C.ctx_entry` by simp[reachable_ctx_def] >>
  pure_rewrite_tac[inliner_shape_ok_at_def, o1_ctx_shape_at_def, LET_THM] >> BETA_TAC >>
  asm_rewrite_tac[] >> simp[] >>
  pure_rewrite_tac[GSYM EVERY_CONJ] >>
  simp[Once EVERY_MEM] >> qx_gen_tac `fn` >> strip_tac >>
  qpat_x_assum `EVERY (fn_invoke_ok _) _`
    (drule_then assume_tac o REWRITE_RULE [EVERY_MEM]) >>
  `(reachable_ctx (C with ctx_functions := fns)).ctx_entry = C.ctx_entry /\
   (reachable_ctx C).ctx_entry = C.ctx_entry` by simp[reachable_ctx_def] >>
  drule_all inline_at_site_reachable_origin_at >> strip_tac
  >- (gvs[] >>
      qpat_x_assum `inliner_shape_ok_at ShapeO2 C` mp_tac >>
      simp[inliner_shape_ok_at_def, o1_ctx_shape_at_def, LET_THM, EVERY_MEM] >>
      strip_tac >>
      qpat_assum `!a. MEM a _ ==> o1_fn_shape_at ShapeO2 _ a`
        (drule_then strip_assume_tac o REWRITE_RULE [o1_fn_shape_at_def]) >>
      qpat_assum `!a. MEM a _ ==> param_layout_ok a /\ _`
        (drule_then strip_assume_tac) >>
      simp[o1_fn_shape_at_def] >> asm_rewrite_tac[] >>
      rpt strip_tac >>
      qpat_x_assum `!i. MEM i (fn_insts fn) ==> (i.inst_opcode = PHI ==> _) /\ _`
        (drule_then strip_assume_tac) >> fs[] >>
      qpat_x_assum `inst.inst_opcode = INVOKE ==> _` (drule_then strip_assume_tac) >>
      qpat_x_assum `!op. MEM op (TL inst.inst_operands) ==> _` (drule_then mp_tac) >> simp[]) >>
  drule_all inline_one_site_local_shape_at >> strip_tac >>
  `ptr_defs_ok P fn /\ phi_ptr_ok P fn` by fs[reachable_ctx_def, MEM_FILTER, EVERY_MEM] >>
  conj_tac
  >- (simp[o1_fn_shape_at_def] >>
      rpt gen_tac >> strip_tac >>
      irule site_fn_dalloca_not_opaque >> simp[] >>
      conj_tac >- (qexists_tac `inst` >> simp[]) >> qexists_tac `P` >> simp[]) >>
  fs[fn_shape_ok_at_components]
QED

Theorem inliner_reachable_call_target_not_self_at:
  inliner_shape_ok_at shape C /\ MEM fn (reachable_ctx C).ctx_functions /\
  MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE /\
  i.inst_operands = Label k::args ==>
  fn.fn_name <> k
Proof
  Cases_on `shape`
  >- (rewrite_tac[inliner_shape_ok_at_o1] >> ACCEPT_TAC inliner_reachable_call_target_not_self) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then assume_tac inliner_reachable_fn_shape_at >>
  `fn_entry_label fn = SOME fn.fn_name` by
    fs[o1_fn_shape_at_def, fn_shape_ok_at_def] >>
  `MEM fn.fn_name (fn_labels fn)` by
    (Cases_on `fn.fn_blocks` >> fs[fn_entry_label_def, entry_block_def, fn_labels_def]) >>
  drule_all_then assume_tac inliner_reachable_call_target_external_at >>
  metis_tac[]
QED
