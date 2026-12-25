Theory functionInlinerScopedCountReplaySupport
Ancestors
  fnEntryStep tailMergeStep
  functionInlinerSiteScalarStep
  functionInlinerOrigin
  functionInlinerRestoreLive
  functionInlinerScopedCountDefs
  functionInlinerSiteFitCall
  functionInlinerSiteFitCloneReturnSide
  functionInlinerSiteFitDynamic
  functionInlinerSiteFitMemoryWrites
  functionInlinerSiteFitObservedEffects
  functionInlinerSiteFitOrdinarySupport
  functionInlinerSiteFitRet
  functionInlinerSiteReachCallOrigin
  functionInlinerSiteReachCalls
  functionInlinerSiteReachCloneGhost
  functionInlinerSiteReachEffects
  functionInlinerSiteReachMemoryStep
  functionInlinerSiteReachParamRoute
  functionInlinerSiteReachSync
  functionInlinerSiteRun
  functionInlinerSiteShape
  functionInlinerSiteStep
  o2FunctionInlinerContract o2UnitShapeProps o2PassContract o1PassContract
  unitShapeDefs venomWf venomInst venomExecSemantics venomState codegenRel
  o2PtrRow o2PtrProvenance[qualified,ignore_grammar] o1LowerDloadGhost[qualified,ignore_grammar]
  finite_map pred_set
  functionInlinerSiteRel o1LowerDloadOccurrence ptrDiscipline list
  functionInlinerSiteReplayAdvanceCode functionInlinerSiteLayout
  functionInlinerDefs frameExecutionPrefix lowerDloadPtrRawReachable contextActiveInstProps
  frameRawProjection lowerDloadPtrRuntimeSupport functionInlinerSiteCall
  functionInlinerSiteFitFreshVars contextRawReachable functionInlinerContract cfgTransformProofs
  memLocDefs pointerConfinedDefs frameRelocationCleanOperands

(* Owed support. Diagnostic only. *)
Theorem inl_call_operand_clean_at:
  inliner_shape_ok_at shape C /\ taint_ok cf.cf_fn ta cf.cf_inst cf.cf_state /\
  ta.t_var = cf.cf_tvar /\
  MEM cf.cf_fn (reachable_ctx C).ctx_functions /\
  active_inst cf.cf_fn cf.cf_inst cf.cf_state /\ cf.cf_inst.inst_opcode = INVOKE /\
  cf.cf_inst.inst_operands = Label nm::ops /\ MEM op ops ==>
  ~is_label_operand op /\ (!u. op = Var u ==> ~retpc_var cf.cf_fn u) /\
  op_taint (entry_taint with t_var := cf.cf_tvar) op = {}
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `MEM cf.cf_inst (fn_insts cf.cf_fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `fn_shape_ok_at shape cf.cf_fn` by
    (drule_all inliner_reachable_fn_shape_at >> strip_tac >>
     Cases_on `shape` >> fs[o1_fn_shape_at_def, o1_fn_shape_def]) >>
  `opaque_use_ok cf.cf_fn /\ inst_shape_ok_at shape cf.cf_inst` by
    (fs[fn_shape_ok_at_components, EVERY_MEM] >> metis_tac[]) >>
  `label_positions_ok cf.cf_inst` by
    ((Cases_on `shape` >> fs[o2UnitShapeDefsTheory.inst_shape_ok_at_def, inst_shape_ok_def,
                           o2UnitShapeDefsTheory.o2_label_positions_ok_def] >> (bossLib.gvs []))) >>
  `MEM op cf.cf_inst.inst_operands` by simp[] >>
  conj_tac
  >- (qpat_x_assum `label_positions_ok _` mp_tac >>
      simp[label_positions_ok_def, EVERY_MEM] >> metis_tac[]) >>
  conj_tac
  >- (rpt strip_tac >> gvs[] >>
      `MEM (Var u) cf.cf_inst.inst_operands` by simp[] >>
      drule_all opaque_use_ok_retpc_use >> simp[retpc_use_ok_def]) >>
  drule_all taint_ok_invoke_operand >> strip_tac >>
  Cases_on `op` >> gvs[op_taint_def]
QED

(* Owed support. Diagnostic only. *)
Theorem inl_fit_call_syntax_at:
  inliner_shape_ok_at shape C /\ ctx_wf C /\ taint_ok fn tn ci s /\
  occ_frame_reachable vs C stk PG G tn fn ci s n owner U B HP H /\
  active_inst fn ci s /\ ci.inst_opcode = INVOKE /\
  decode_invoke ci = SOME (nm,ops) ==>
  wf_function fn /\ ci.inst_operands = Label nm::ops /\
  ~MEM nm (fn_labels fn) /\
  (!l. ~MEM (Label l) ops) /\
  (!v. MEM (Var v) ops ==> ~retpc_var fn v) /\
  (!op. MEM op ops ==> op_taint tn op = {})
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule inliner_shape_context_functions_at >> strip_tac >>
  drule occ_frame_reachable_projection >> strip_tac >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  drule_all raw_prefix_in_reachable_ctx >> strip_tac >>
  `MEM ci (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `ci.inst_operands = Label nm::ops` by fs[decode_invoke_def, AllCaseEqs()] >>
  `wf_function fn` by
    (drule_all inliner_reachable_fn_shape_at >> strip_tac >>
     Cases_on `shape` >> fs[o1_fn_shape_at_def, o1_fn_shape_def]) >>
  `~MEM nm (fn_labels fn)` by metis_tac[inliner_reachable_call_target_external_at] >>
  `!op. MEM op ops ==> ~is_label_operand op /\ (!v. op = Var v ==> ~retpc_var fn v)` by
    (rpt gen_tac >> disch_tac >>
     mp_tac (Q.INST [`cf` |-> `<|cf_fn := fn; cf_inst := ci; cf_state := s;
       cf_params := PG; cf_prov := G; cf_tvar := tn.t_var|>`, `ta` |-> `tn`]
       (SPEC_ALL inl_call_operand_clean_at)) >> simp[] >>
     disch_then irule >> qexistsl_tac [`C`,`nm`,`ops`,`shape`] >> simp[]) >>
  simp[] >> rpt conj_tac
  >- metis_tac[stackPlanTypesTheory.is_label_operand_def] >>
  rpt strip_tac >>
  `MEM op ci.inst_operands` by simp[] >>
  drule_all taint_ok_invoke_operand >> simp[]
QED

Theorem inl_fit_clone_return_geometry_at:
  frame_reachable F vs C (cf::stk) PG G tn fn i s /\
  inl_site_frame_position site f [g] a /\
  f.if_fn = fn /\ f.if_state = s /\ g.if_fn = cf.cf_fn /\ g.if_state = cf.cf_state /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ vs.vs_allocas = FEMPTY ==>
  f.if_state.vs_alloca_next = g.if_state.vs_alloca_next + inl_alloca_bytes f.if_state.vs_allocas /\
  INJ f.if_alloca_id (FDOM f.if_state.vs_allocas) UNIV /\
  DISJOINT (IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas)) (inl_paid_allocas [g]) /\
  IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas) SUBSET inl_site_clone_ids site /\
  get_instruction site.site_block site.site_index = SOME cf.cf_inst /\
  ALL_DISTINCT cf.cf_inst.inst_outputs /\
  (!v. MEM v cf.cf_inst.inst_outputs ==>
    ~MEM (Var v) (MAP (clone_operand site.site_prefix (fn_labels site.site_callee)) ops))
Proof
  strip_tac >>
  drule inl_reachable_stack_frontier >> simp[inl_stack_frontier_def] >> strip_tac >>
  drule_all dload_frame_alloca_support >> simp[] >> strip_tac >>
  `!fn. set (MAP (\i. i.inst_id) (FILTER (\i. i.inst_opcode = ALLOCA) (fn_insts fn))) =
     {j.inst_id | MEM j (fn_insts fn) /\ j.inst_opcode = ALLOCA}` by
    (simp[EXTENSION,MEM_MAP,MEM_FILTER] >> metis_tac[]) >>
  `INJ f.if_alloca_id (FDOM f.if_state.vs_allocas) UNIV /\
   DISJOINT (IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas)) (inl_paid_allocas [g]) /\
   IMAGE f.if_alloca_id (FDOM f.if_state.vs_allocas) SUBSET inl_site_clone_ids site` by
    (irule inl_fit_clone_cache_names >> simp[] >> rpt conj_tac
     >- metis_tac[] >- metis_tac[] >- metis_tac[] >>
     qexistsl_tac [`C`,`C'`,`id`,`ist`,`ist'`] >> simp[]) >>
  gvs[] >>
  drule_then strip_assume_tac inliner_shape_context_functions_at >>
  drule_all frame_reachable_saved_raw >> simp[] >> strip_tac >>
  `cf.cf_fn = site.site_caller /\ cf.cf_state.vs_current_bb = site.site_block.bb_label /\
   cf.cf_state.vs_inst_idx = site.site_index` by gvs[inl_site_frame_position_def] >>
  `active_inst site.site_caller cf.cf_inst cf.cf_state` by metis_tac[raw_reachable_active] >>
  fs[inl_site_layout_def,LET_THM] >>
  `ALL_DISTINCT (fn_labels site.site_caller)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >> gvs[] >>
  rename1 `active_inst site.site_caller ivk _` >>
  `MEM ivk (fn_insts site.site_caller)` by metis_tac[active_inst_mem_fn_insts] >>
  conj_tac
  >- (Cases_on `shape` >> fs[inliner_shape_ok_at_def,inliner_shape_ok_def,LET_THM,EVERY_MEM] >>
      metis_tac[]) >>
  gen_tac >> strip_tac >>
  `MEM v (fn_all_vars site.site_caller)` by
    (qpat_x_assum `MEM ivk (fn_insts _)` mp_tac >>
     simp[fn_insts_def,MEM_fn_insts_blocks_iff] >> metis_tac[inst_output_in_fn_all_vars]) >>
  `!w. v <> STRCAT (inline_prefix ist.is_inline_count) w` by
    metis_tac[inl_fit_reachable_var_fresh] >>
  simp[functionInlinerSiteShapeTheory.inline_da_clone_operand_var] >> metis_tac[]
QED

Theorem inl_frame_prov_support_at:
  frame_reachable F vs C stk PG G tn fn inst s /\
  EVERY (inliner_code_pred shape P) C.ctx_functions ==>
  MEM fn C.ctx_functions /\ FDOM G SUBSET fn_pv P fn
Proof
  Cases_on `shape` >> simp[inliner_code_pred_def] >> strip_tac
  >- (drule o1LowerDloadGhostTheory.frame_reachable_prov_support >>
      disch_then (qspec_then `P` mp_tac) >> simp[]) >>
  drule o2PtrProvenanceTheory.o2_frame_reachable_prov_support >>
  disch_then (qspec_then `P` mp_tac) >> simp[]
QED

Theorem inl_fit_comparison_provenance_at:
  frame_reachable F vs C stk PG G tn fn i s /\
  EVERY (inliner_code_pred row_shape P) C.ctx_functions /\ MEM i (fn_insts fn) /\
  MEM i.inst_opcode [EQ;LT;GT] /\ i.inst_operands = [a;b] /\
  access_ok lo G f0 i s ==>
  (op_prov G a = NONE /\ op_prov G b = NONE) \/
  ?base span x u.
     op_prov G a = SOME (base,span) /\ op_prov G b = SOME (base,span) /\
     0 < span /\ eval_operand a s = SOME x /\ eval_operand b s = SOME u /\
     base <= w2n x /\ w2n x <= base+span /\
     base <= w2n u /\ w2n u <= base+span
Proof
  strip_tac >>
  drule_all_then strip_assume_tac inl_frame_prov_support_at >>
  `inliner_code_pred row_shape P fn` by fs[EVERY_MEM] >>
  `i.inst_opcode <> SETFMP` by fs[MEM] >>
  drule_all_then strip_assume_tac inliner_code_pred_inst >>
  `(i.inst_opcode = EQ \/ i.inst_opcode = LT \/ i.inst_opcode = GT) /\
   i.inst_opcode <> INVOKE /\ ~is_pointer_preserving_op i.inst_opcode /\
   (!v. ~ptr_addr_only v i)` by
    (qpat_assum `MEM i.inst_opcode _` mp_tac >> simp[MEM] >> strip_tac >>
     gvs[ptr_addr_only_def,mem_read_ops_def,mem_write_ops_def,is_pointer_preserving_op_def]) >>
  Cases_on `op_prov G a = NONE /\ op_prov G b = NONE` >> simp[] >>
  `?v w. a = Var v /\ b = Var w` by
    (Cases_on `a` >> Cases_on `b` >>
     gvs[op_prov_def,FLOOKUP_DEF,SUBSET_DEF] >> metis_tac[operand_distinct]) >>
  `v IN FDOM G \/ w IN FDOM G` by
    (qpat_x_assum `~(op_prov G a = NONE /\ op_prov G b = NONE)` mp_tac >>
     simp[op_prov_def,FLOOKUP_DEF] >> metis_tac[]) >>
  qpat_x_assum `access_ok _ _ _ _ _`
    (qspec_then `v` (qspec_then `w` mp_tac) o CONJUNCT2 o REWRITE_RULE [access_ok_def]) >>
  simp[op_prov_def]
QED

(* Owed support. Diagnostic only. *)
Theorem inl_fit_invoke_outputs_at:
  inliner_shape_ok_at shape C /\ MEM fn (reachable_ctx C).ctx_functions /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE ==>
  ALL_DISTINCT inst.inst_outputs
Proof
  Cases_on `shape` >>
  simp[inliner_shape_ok_at_def, functionInlinerContractTheory.inliner_shape_ok_def,
       LET_THM, EVERY_MEM] >>
  metis_tac[]
QED

Theorem inl_raw_reachable_inst_shape_at:
  inliner_shape_ok_at shape C /\ raw_reachable vs C fn i s ==>
  wf_function fn /\ inst_wf i /\ inst_shape_ok_at shape i /\
  opaque_use_ok fn /\ retpc_shape_ok fn
Proof
  strip_tac >>
  drule_then assume_tac inliner_shape_ctx_wf_at >>
  drule_all_then assume_tac raw_prefix_in_reachable_ctx >>
  drule_then strip_assume_tac contextRawReachableTheory.raw_reachable_members >>
  drule_all_then strip_assume_tac inliner_reachable_fn_shape_at >>
  Cases_on `shape` >>
  fs[o1_fn_shape_at_def, o1_fn_shape_def, fn_shape_ok_def,
     fn_shape_ok_at_components, fmpStepStructuralTheory.fn_inst_wf_fn_insts, EVERY_MEM]
QED

Theorem inl_fit_ordinary_source_syntax_code_at:
  inliner_shape_ok_at shape C /\ fmp_free_ctx C /\ EVERY (inliner_code_pred row_shape P) C.ctx_functions /\
  raw_reachable vs C fn i s /\ i.inst_opcode <> SETFMP /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' ==>
  raw_reachable vs C fn i s /\ MEM i (fn_insts fn) /\ wf_function fn /\ inst_wf i /\
  inst_shape_ok_at shape i /\ opaque_use_ok fn /\ retpc_shape_ok fn /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  pre_fmp_opcode i.inst_opcode /\ i.inst_opcode <> MEMTOP /\ i.inst_opcode <> PHI /\
  step_inst_base i s = OK post
Proof
  simp[frameJointTransitionTheory.joint_transition_ordinary] >> strip_tac >>
  drule_then strip_assume_tac contextRawReachableTheory.raw_reachable_members >>
  drule_all_then strip_assume_tac inl_raw_reachable_inst_shape_at >>
  `step_inst_base i s = OK post` by metis_tac[step_inst_non_invoke] >>
  `pre_fmp_syntax_ok fn` by fs[fmp_free_ctx_def, EVERY_MEM] >>
  `pre_fmp_opcode i.inst_opcode` by
    metis_tac[fmpRestoreErasePropsTheory.pre_fmp_syntax_ok_opcode] >>
  `inliner_code_pred row_shape P fn` by fs[EVERY_MEM] >>
  drule_all_then assume_tac (cj 1 inliner_code_pred_inst) >>
  simp[] >> metis_tac[venomExecProofsTheory.step_inst_base_phi_error, exec_result_distinct]
QED

Theorem inl_fit_ret_operands_at:
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  (?P. EVERY (inliner_code_pred shape P) C.ctx_functions) /\
  active_inst fn i s /\ opaque_use_ok fn /\ inst_shape_ok i /\ taint_ok fn tn i s /\
  i.inst_opcode = RET /\ i.inst_operands = ops ++ [pc] ==>
  EVERY (\op. ~is_label_op op) ops /\
  !v. MEM (Var v) ops ==> ~retpc_var fn v /\
    FLOOKUP H v = NONE /\ FLOOKUP G v = NONE /\
    op_taint (entry_taint with t_var := tn.t_var) (Var v) = {}
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  conj_tac
  >- (fs[inst_shape_ok_def,label_positions_ok_def,EVERY_APPEND] >>
      simp[inline_label_test_eq]) >>
  gen_tac >> strip_tac >>
  `MEM (Var v) i.inst_operands /\ MEM i (fn_insts fn)` by
    metis_tac[MEM_APPEND,active_inst_mem_fn_insts] >>
  `~retpc_var fn v` by
    (strip_tac >> drule_all opaque_use_ok_retpc_use >>
     gvs[retpc_use_ok_def,APPEND_11_LENGTH]) >>
  drule_then assume_tac occ_frame_reachable_projection >>
  qpat_x_assum `?P. EVERY (inliner_code_pred shape P) C.ctx_functions` strip_assume_tac >>
  drule_all_then strip_assume_tac inl_frame_prov_support_at >>
  `inliner_code_pred shape P fn` by fs[EVERY_MEM] >>
  `FLOOKUP G v = NONE` by
    (`i.inst_opcode <> SETFMP` by simp[] >>
     drule_all_then strip_assume_tac inliner_code_pred_inst >>
     qpat_x_assum `!v. MEM (Var v) i.inst_operands /\ _ ==> ptr_addr_only v i`
       (qspec_then `v` mp_tac) >>
     asm_simp_tac (srw_ss()) [ptr_addr_only_def,mem_read_ops_def,mem_write_ops_def,is_pointer_preserving_op_def] >>
     fs[SUBSET_DEF,FLOOKUP_DEF] >> metis_tac[]) >>
  `op_taint tn (Var v) = {}` by
    (`~MEM i.inst_opcode [ASSIGN;MUL;SHL;SHR;SAR;MSTORE;SSTORE;TSTORE;ISTORE]` by simp[] >>
     drule_all taint_ok_operand_exclusion >> simp[]) >>
  `FLOOKUP H v = NONE` by
    (Cases_on `FLOOKUP H v` >> simp[] >>
     rename1 `FLOOKUP H v = SOME key` >>
     qpat_assum `occurrence_env_ok _ _ _ H G`
       (mp_tac o Q.SPECL [`v`,`key`] o CONJUNCT2 o REWRITE_RULE [occurrence_env_ok_def]) >>
     simp[]) >>
  fs[op_taint_def]
QED

(* Owed support. Diagnostic only. *)
Theorem inl_fit_ret_source_pre_fmp:
  fmp_free_ctx C /\
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  active_inst fn i s /\ step_inst fuel C i s = IntRet ret send ==>
  i.inst_opcode = RET /\ send = s /\ ret.iret_adopt_fmp = NONE /\
  step_inst_base i s = IntRet ret s /\ inliner_allocation_fits vs C i s /\
  ?ops pc. i.inst_operands = ops ++ [pc]
Proof
  strip_tac >>
  `MEM fn C.ctx_functions` by
    metis_tac[occ_frame_reachable_projection,
              ptrSafeRunTheory.frame_reachable_functions_member] >>
  `i.inst_opcode <> INVOKE` by metis_tac[ptrSafeRunTheory.step_inst_intret_not_invoke] >>
  `step_inst_base i s = IntRet ret send` by fs[step_inst_non_invoke] >>
  `pre_fmp_syntax_ok fn` by fs[fmp_free_ctx_def, EVERY_MEM] >>
  `pre_fmp_opcode i.inst_opcode \/ i.inst_opcode = SETFMP` by
    metis_tac[fmpRestoreErasePropsTheory.pre_fmp_syntax_ok_opcode, active_inst_mem_fn_insts] >>
  `i.inst_opcode = RET` by
    (drule opcodeClassTheory.step_inst_base_intret_opcodes >> strip_tac >>
     fs[fmpRestoreCheckTheory.pre_fmp_opcode_def]) >>
  `i.inst_operands <> []` by (strip_tac >> fs[step_inst_base_opcode_eqs,eval_operands_def]) >>
  `?ops pc. i.inst_operands = ops ++ [pc]` by
    (qexistsl_tac [`FRONT i.inst_operands`,`LAST i.inst_operands`] >> simp[APPEND_FRONT_LAST]) >>
  `send = s /\ ret.iret_adopt_fmp = NONE` by
    (qpat_x_assum `step_inst_base i s = _` mp_tac >>
     asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs, AllCaseEqs()] >>
     strip_tac >> gvs[]) >>
  simp[functionInlinerSiteGuardTheory.inliner_allocation_fits_def, unitTransformDefsTheory.dalloca_no_wrap_def] >> metis_tac[]
QED

(* Owed support. Diagnostic only. *)
Theorem inl_offset_source_label:
  inliner_shape_ok_at shape C /\ MEM fn (reachable_ctx C).ctx_functions /\
  MEM i (fn_insts fn) /\ i.inst_opcode = OFFSET /\ inst_wf i /\
  MEM (Label lbl) i.inst_operands ==> ~MEM lbl (fn_labels fn)
Proof
  strip_tac >> Cases_on `shape`
  >- (fs[inliner_shape_ok_at_def] >>
      drule_all_then strip_assume_tac inliner_reachable_fn_shape >>
      fs[o1_fn_shape_def, fn_shape_ok_def, EVERY_MEM] >>
      `inst_shape_ok i` by metis_tac[] >> fs[inst_shape_ok_def]) >>
  qpat_assum `inliner_shape_ok_at ShapeO2 C` (assume_tac o REWRITE_RULE
    [inliner_shape_ok_at_def, LET_THM, o1_ctx_shape_at_def]) >>
  `fn_shape_ok_at ShapeO2 fn` by
    (fs[o1_fn_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
  Cases_on `reserved_label lbl`
  >- (fs[fn_shape_ok_at_components, fn_labels_def, EVERY_MEM, MEM_MAP] >>
      metis_tac[]) >>
  drule_all inst_wf_offset_shape >> strip_tac >>
  `fn_data_label_operand i lbl` by fs[fn_data_label_operand_def] >>
  fs[inliner_shape_ok_at_def, LET_THM] >> metis_tac[]
QED

Theorem inl_offset_operands:
  i.inst_opcode = OFFSET /\ inst_wf i /\
  (!l. MEM (Label l) i.inst_operands ==> ~MEM l (fn_labels f.if_fn)) /\
  (j.inst_operands = i.inst_operands \/
   j.inst_operands = MAP (clone_operand prefix (fn_labels f.if_fn)) i.inst_operands) ==>
  j.inst_operands = i.inst_operands
Proof
  strip_tac >> simp[] >>
  drule inl_clone_unrenamed_label_operands >>
  disch_then (qspec_then `prefix` assume_tac) >>
  drule_all inst_wf_offset_shape >> strip_tac >> fs[inl_map_operand_def]
QED

Theorem inl_offset_site_operands:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inl_site_frame_position site f fs a /\ inl_at_activation vs C' a /\
  wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
  i.inst_opcode = OFFSET /\ inst_wf i ==>
  a.ia_inst.inst_operands = i.inst_operands
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE /\
    ~is_param_opcode i.inst_opcode /\ i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP` by
    simp[is_param_opcode_def] >>
  Cases_on `fs`
  >- (drule_all_then SUBST1_TAC inl_site_replay_retained_code >> simp[]) >>
  `wf_function a.ia_fn` by metis_tac[inl_site_position_wf] >>
  `active_inst a.ia_fn a.ia_inst a.ia_state` by
    metis_tac[inl_at_activation_def, execution_prefix_active] >>
  `!l. MEM (Label l) i.inst_operands ==> ~MEM l (fn_labels f.if_fn)` by
    (gen_tac >> disch_tac >> mp_tac (Q.INST [`fn` |-> `f.if_fn`, `lbl` |-> `l`]
       (SPEC_ALL inl_offset_source_label)) >>
     fs[inl_site_frame_position_def, inl_site_layout_def, LET_THM] >>
     metis_tac[active_inst_mem_fn_insts]) >>
  qpat_assum `active_inst f.if_fn i f.if_state`
    (mp_then Any mp_tac active_inst_block_lookup) >> fs[wf_function_def] >> strip_tac >>
  fs[inl_site_frame_position_def, inl_clone_pc_def] >>
  qpat_assum `f.if_fn = site.site_callee` (fn eq =>
    qpat_assum `lookup_block _ f.if_fn.fn_blocks = SOME _`
      (assume_tac o ONCE_REWRITE_RULE [eq])) >>
  qpat_assum `a.ia_fn = site.site_target` (RULE_ASSUM_TAC o ONCE_REWRITE_RULE o single) >>
  drule_all_then strip_assume_tac inl_site_layout_clone_inst >>
  qpat_assum `active_inst site.site_target a.ia_inst a.ia_state`
    (mp_then Any mp_tac active_inst_block_lookup) >> simp[] >> strip_tac >>
  mp_tac (Q.INST [`prefix` |-> `site.site_prefix`, `j` |-> `a.ia_inst`]
    (SPEC_ALL inl_offset_operands)) >>
  fs[inline_inst_fields_def, clone_instruction_def]
QED

Theorem inl_offset_step:
  inl_R lo D tn sites dyn ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  i.inst_opcode = OFFSET /\ j.inst_opcode = OFFSET /\ inst_wf i /\
  j.inst_operands = i.inst_operands /\ inl_effect_outputs f rest i j /\
  ((?sp. step_inst_base i f.if_state = OK sp) \/
   (?tp. step_inst_base j t = OK tp)) ==>
  ?sp tp. step_inst_base i f.if_state = OK sp /\
    step_inst_base j t = OK tp /\
    inl_effect_result lo D tn sites dyn ids f rest HP PG i (OK sp) (OK tp)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inst_wf_offset_shape >> strip_tac >>
  drule_then (assume_tac o CONJUNCT2) inl_R_vars_labels >>
  fs[inl_effect_outputs_def] >>
  Cases_on `FLOOKUP t.vs_labels lbl`
  >- gvs[step_inst_base_opcode_eqs, exec_pure2_def, eval_operand_def] >>
  simp[step_inst_base_opcode_eqs, exec_pure2_def, eval_operand_def, AllCaseEqs()] >>
  gvs[step_inst_base_opcode_eqs, exec_pure2_def, eval_operand_def] >>
  simp[inl_effect_result_def, LET_THM] >>
  irule inl_R_write_result >>
  simp[source_memory_write_ranges_def, occurrence_out_def, out_prov_def,
       out_taint_def, inl_value_agree_bounded_def, inl_value_agree_def,
       word_agree_except_def] >>
  metis_tac[]
QED

(* Owed support. Diagnostic only. *)
(* TEMPORARILY CHEATED - verbatim replay needs donor support.
   Unavailable here: clone_return_prov_restrict.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  PURE_REWRITE_TAC [inl_reach_live_ghost_def] >>
  gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `v IN FDOM _` (assume_tac o SIMP_RULE (srw_ss()) [inl_reach_return_frame_def, LET_THM]) >>
  simp_tac (srw_ss()) [inl_reach_return_frame_def, LET_THM,
    ASSUME ``g.if_var = (I : string -> string)``] >>
  qpat_assum `!v. op_taint tt' (Var v) = _` (qspec_then `v` assume_tac) >>
  Cases_on `MEM v outs`
  >- gvs[op_taint_def, FLOOKUP_DRESTRICT, inl_reach_prov_def] >>
  `v NOTIN discarded` by gvs[] >>
  `v IN FDOM g.if_state.vs_vars` by
    (`lookup_var v sp = lookup_var v (merge_callee_state g.if_state s)` by
       metis_tac[bind_outputs_lookup_outside] >>
     Cases_on `v IN FDOM g.if_state.vs_vars` >>
     gvs[lookup_var_def, merge_callee_state_def, FLOOKUP_DEF]) >>
  qpat_x_assum `inl_reach_live_ghost discarded sites0 dyn0 g G0 tv0`
    (qspec_then `v` mp_tac o REWRITE_RULE[inl_reach_live_ghost_def]) >>
  qpat_x_assum `inl_reach_live_ghost discarded sites dyn g G tt.t_var`
    (qspec_then `v` mp_tac o REWRITE_RULE[inl_reach_live_ghost_def]) >>
  gvs[FLOOKUP_DRESTRICT, op_taint_def] >>
  rpt strip_tac >> metis_tac[clone_return_prov_restrict]
QED
*)
Theorem inl_reach_clone_return_live_ghost:
  sites0 SUBMAP sites /\ dyn0 SUBMAP dyn /\
  inl_reach_live_ghost discarded sites0 dyn0 g G0 tv0 /\
  inl_reach_live_ghost discarded sites dyn g G tt.t_var /\ g.if_var = I /\
  bind_outputs outs vals (merge_callee_state g.if_state s) = SOME sp /\
  G' = DRESTRICT G (COMPL (set outs)) /\
  (!v. op_taint tt' (Var v) = if MEM v outs then {} else op_taint tt (Var v)) ==>
  inl_reach_live_ghost (discarded DIFF set outs) sites0 dyn0
    (inl_reach_return_frame g outs (sp with vs_inst_idx := idx)) G' tt'.t_var
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  PURE_REWRITE_TAC [inl_reach_live_ghost_def] >>
  gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `v IN FDOM _` (assume_tac o SIMP_RULE (srw_ss()) [inl_reach_return_frame_def, LET_THM]) >>
  simp_tac (srw_ss()) [inl_reach_return_frame_def, LET_THM,
    ASSUME ``g.if_var = (I : string -> string)``] >>
  qpat_assum `!v. op_taint tt' (Var v) = _` (qspec_then `v` assume_tac) >>
  Cases_on `MEM v outs`
  >- gvs[op_taint_def, FLOOKUP_DRESTRICT, inl_reach_prov_def] >>
  `v NOTIN discarded` by gvs[] >>
  `v IN FDOM g.if_state.vs_vars` by
    (`lookup_var v sp = lookup_var v (merge_callee_state g.if_state s)` by
       metis_tac[bind_outputs_lookup_outside] >>
     Cases_on `v IN FDOM g.if_state.vs_vars` >>
     gvs[lookup_var_def, merge_callee_state_def, FLOOKUP_DEF]) >>
  qpat_x_assum `inl_reach_live_ghost discarded sites0 dyn0 g G0 tv0`
    (qspec_then `v` mp_tac o REWRITE_RULE[inl_reach_live_ghost_def]) >>
  qpat_x_assum `inl_reach_live_ghost discarded sites dyn g G tt.t_var`
    (qspec_then `v` mp_tac o REWRITE_RULE[inl_reach_live_ghost_def]) >>
  gvs[FLOOKUP_DRESTRICT, op_taint_def] >>
  rpt strip_tac >> metis_tac[clone_return_prov_restrict]
QED

(* Owed support. Diagnostic only. *)
Theorem inl_reach_live_operand:
  inl_reach_live_ghost discarded sites dyn f tG tt.t_var /\ f.if_tvar = tn.t_var /\
  (!v. op = Var v ==> v IN FDOM f.if_state.vs_vars /\ v NOTIN discarded) ==>
  op_taint tt (inl_map_operand f.if_var op) SUBSET op_taint tn op /\
  inl_reach_prov sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op)
    (op_prov tG (inl_map_operand f.if_var op))
Proof
  Cases_on `op` >> simp[inl_map_operand_def, op_taint_def, op_prov_def,
    inl_reach_prov_def] >>
  simp[inl_reach_live_ghost_def, op_taint_def] >> metis_tac[inl_reach_prov_def]
QED

(* Owed support. Diagnostic only. *)
(* TEMPORARILY CHEATED - verbatim replay failed.
   The donor requires canonical PARAM order from the current parameter layout.
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `wf_function site.site_caller /\ wf_function site.site_callee /\
   MEM site.site_caller (reachable_ctx C).ctx_functions /\
   MEM site.site_callee (reachable_ctx C).ctx_functions /\
   lookup_block saved.vs_current_bb site.site_caller.fn_blocks = SOME site.site_block /\
   (?call0 ops. get_instruction site.site_block site.site_index = SOME call0 /\
       call0.inst_opcode = INVOKE /\ call0.inst_operands = Label site.site_callee.fn_name::ops)` by
    fs[inl_site_layout_def, LET_THM] >>
  `get_instruction site.site_block site.site_index = SOME call` by
    metis_tac[active_inst_block_lookup, wf_function_def, optionTheory.SOME_11] >>
  `call = call0` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `call = call0` (SUBST_ALL_TAC o SYM) >>
  `?cb. lookup_block s.vs_current_bb site.site_callee.fn_blocks = SOME cb /\
        get_instruction cb s.vs_inst_idx = SOME i` by
    metis_tac[active_inst_block_lookup, wf_function_def] >>
  `is_param_opcode i.inst_opcode` by fs[is_param_opcode_def] >>
  `canonical_param_prefix site.site_callee /\ retpc_shape_ok site.site_callee` by
    (Cases_on `shape` >>
     fs[inliner_shape_ok_at_def, inliner_shape_ok_def, LET_THM, EVERY_MEM] >>
     metis_tac[]) >>
  `IS_SOME (fn_retpc_param site.site_callee) /\
   LENGTH (get_params (fn_entry_insts site.site_callee)) = SUC (LENGTH ops)` by
    (`MEM call (fn_insts site.site_caller)` by metis_tac[active_inst_mem_fn_insts] >>
     Cases_on `shape` >>
     fs[inliner_shape_ok_at_def, inliner_shape_ok_def, LET_THM] >>
     qpat_x_assum `!caller inst callee args. _ ==> IS_SOME _ /\ _`
       (qspecl_then [`site.site_caller`,`call`,`site.site_callee`,`ops`] mp_tac) >>
     simp[rotate_invoke_ops_def]) >>
  drule_all inl_reach_param_source_fetch >> strip_tac >>
  `s.vs_inst_idx < LENGTH (fn_entry_insts site.site_callee)` by metis_tac[get_params_el] >>
  `j.inst_opcode = ASSIGN /\ j.inst_operands = [EL s.vs_inst_idx (ops ++ [Lit 0w])] /\
   j.inst_outputs = MAP (STRCAT site.site_prefix) i.inst_outputs` by
    (`s.vs_inst_idx < LENGTH (rotate_invoke_ops call.inst_operands)` by simp[rotate_invoke_ops_def] >>
     fs[inl_clone_pc_def] >> drule_all inl_reach_param_target_fetch >> simp[rotate_invoke_ops_def]) >>
  `(i.inst_opcode = RETPC_PARAM) ==> retpc_var site.site_callee v` by
    (`MEM i (fn_insts site.site_callee)` by metis_tac[active_inst_mem_fn_insts] >>
     `MEM v i.inst_outputs` by simp[] >>
     `MEM i.inst_opcode [PARAM;FMP_PARAM;RETPC_PARAM]` by fs[] >>
     drule_all symFrameBoundaryNumericTheory.param_output_retpc_kind >> simp[]) >>
  qexistsl_tac [`ops`, `v`] >> gvs[] >>
  Cases_on `fn_retpc_param site.site_callee` >> gvs[] >> decide_tac
QED
*)
Theorem inl_reach_param_layout_fetch_at:
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok_at shape C /\ LENGTH (fn_entry_insts site.site_callee) < dimword (:256) /\
  active_inst site.site_caller call saved /\
  saved.vs_current_bb = site.site_block.bb_label /\
  saved.vs_inst_idx = site.site_index /\
  active_inst site.site_callee i s /\
  MEM i.inst_opcode [PARAM;RETPC_PARAM] /\
  active_inst site.site_target j t /\ inl_clone_pc site.site_prefix s t ==>
  ?ops v. call.inst_opcode = INVOKE /\
    call.inst_operands = Label site.site_callee.fn_name::ops /\
    s.vs_inst_idx < dimword (:256) /\
    i.inst_operands = [Lit (n2w s.vs_inst_idx)] /\ i.inst_outputs = [v] /\
    (i.inst_opcode = PARAM ==> s.vs_inst_idx < LENGTH ops) /\
    (i.inst_opcode = RETPC_PARAM ==> s.vs_inst_idx = LENGTH ops /\ retpc_var site.site_callee v) /\
    j.inst_opcode = ASSIGN /\
    j.inst_operands = [EL s.vs_inst_idx (ops ++ [Lit 0w])] /\
    j.inst_outputs = [STRCAT site.site_prefix v]
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `wf_function site.site_caller /\ wf_function site.site_callee /\
   MEM site.site_caller (reachable_ctx C).ctx_functions /\
   MEM site.site_callee (reachable_ctx C).ctx_functions /\
   lookup_block saved.vs_current_bb site.site_caller.fn_blocks = SOME site.site_block /\
   (?call0 ops. get_instruction site.site_block site.site_index = SOME call0 /\
       call0.inst_opcode = INVOKE /\ call0.inst_operands = Label site.site_callee.fn_name::ops)` by
    fs[inl_site_layout_def, LET_THM] >>
  `get_instruction site.site_block site.site_index = SOME call` by
    metis_tac[active_inst_block_lookup, wf_function_def, optionTheory.SOME_11] >>
  `call = call0` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `call = call0` (SUBST_ALL_TAC o SYM) >>
  `?cb. lookup_block s.vs_current_bb site.site_callee.fn_blocks = SOME cb /\
        get_instruction cb s.vs_inst_idx = SOME i` by
    metis_tac[active_inst_block_lookup, wf_function_def] >>
  `is_param_opcode i.inst_opcode` by fs[is_param_opcode_def] >>
  `canonical_param_prefix site.site_callee /\ retpc_shape_ok site.site_callee` by
    (Cases_on `shape` >>
     fs[inliner_shape_ok_at_def, inliner_shape_ok_def, LET_THM, EVERY_MEM] >>
     metis_tac[]) >>
  `IS_SOME (fn_retpc_param site.site_callee) /\
   LENGTH (get_params (fn_entry_insts site.site_callee)) = SUC (LENGTH ops)` by
    (`MEM call (fn_insts site.site_caller)` by metis_tac[active_inst_mem_fn_insts] >>
     Cases_on `shape` >>
     fs[inliner_shape_ok_at_def, inliner_shape_ok_def, LET_THM] >>
     qpat_x_assum `!caller inst callee args. _ ==> IS_SOME _ /\ _`
       (qspecl_then [`site.site_caller`,`call`,`site.site_callee`,`ops`] mp_tac) >>
     simp[rotate_invoke_ops_def]) >>
  drule_all inl_reach_param_source_fetch >> strip_tac >>
  `s.vs_inst_idx < LENGTH (fn_entry_insts site.site_callee)` by metis_tac[get_params_el] >>
  `j.inst_opcode = ASSIGN /\ j.inst_operands = [EL s.vs_inst_idx (ops ++ [Lit 0w])] /\
   j.inst_outputs = MAP (STRCAT site.site_prefix) i.inst_outputs` by
    (`s.vs_inst_idx < LENGTH (rotate_invoke_ops call.inst_operands)` by simp[rotate_invoke_ops_def] >>
     fs[inl_clone_pc_def] >> drule_all inl_reach_param_target_fetch >> simp[rotate_invoke_ops_def]) >>
  `(i.inst_opcode = RETPC_PARAM) ==> retpc_var site.site_callee v` by
    (`MEM i (fn_insts site.site_callee)` by metis_tac[active_inst_mem_fn_insts] >>
     `MEM v i.inst_outputs` by simp[] >>
     `MEM i.inst_opcode [PARAM;FMP_PARAM;RETPC_PARAM]` by fs[] >>
     drule_all symFrameBoundaryNumericTheory.param_output_retpc_kind >> simp[]) >>
  qexistsl_tac [`ops`, `v`] >> gvs[] >>
  Cases_on `fn_retpc_param site.site_callee` >> gvs[] >> decide_tac
QED

(* Owed support. Diagnostic only. *)
Theorem inl_reach_projected_call_params:
  inl_frame_projection discarded f s G H tv /\
  inl_reach_live_ghost discarded sites dyn f tG tt.t_var /\
  inl_reach_zero_offsets f tG t /\
  (!v. MEM (Var v) ops ==> v NOTIN discarded /\ ~retpc_var f.if_fn v) /\
  eval_operands ops s = SOME args /\
  eval_operands (MAP (inl_map_operand f.if_var) ops) t = SOME targs ==>
  inl_reach_param_ghost sites dyn (MAP (op_prov H) ops)
    (MAP (op_prov G) ops) (MAP (op_prov tG) (MAP (inl_map_operand f.if_var) ops)) /\
  inl_reach_zero_param_offsets (MAP (op_prov H) ops) (MAP (op_prov G) ops)
    (MAP (op_prov tG) (MAP (inl_map_operand f.if_var) ops)) args targs
Proof
  simp[inl_eval_operands_list_rel, LIST_REL_EL_EQN] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `f.if_state = s /\ f.if_prov = DRESTRICT G (COMPL discarded) /\
   f.if_occ = DRESTRICT H (COMPL discarded)` by fs[inl_frame_projection_def] >>
  `!k. k < LENGTH ops ==> eval_operand (EL k ops) f.if_state = SOME (EL k args) /\
       eval_operand (inl_map_operand f.if_var (EL k ops)) t = SOME (EL k targs)` by
    (rpt strip_tac >> fs[EL_MAP] >> metis_tac[]) >>
  conj_tac
  >- (simp[inl_reach_param_ghost_def, LIST_REL_EL_EQN, EL_ZIP, EL_MAP] >>
      rpt strip_tac >>
      `eval_operand (EL n ops) f.if_state = SOME (EL n args)` by metis_tac[] >>
      Cases_on `EL n ops`
      >- simp[op_prov_def, inl_map_operand_def, inl_reach_prov_def]
      >- (rename1 `EL n ops = Var v` >>
          `v NOTIN discarded` by metis_tac[EL_MEM] >>
          `v IN FDOM f.if_state.vs_vars` by gvs[eval_operand_def, lookup_var_def, FLOOKUP_DEF] >>
          fs[inl_reach_live_ghost_def, op_prov_def, inl_map_operand_def, FLOOKUP_DRESTRICT] >>
          metis_tac[]) >>
      simp[op_prov_def, inl_map_operand_def, inl_reach_prov_def]) >>
  simp[inl_reach_zero_param_offsets_def, EL_MAP] >> rpt strip_tac >>
  `eval_operand (EL k ops) f.if_state = SOME (EL k args) /\
   eval_operand (inl_map_operand f.if_var (EL k ops)) t = SOME (EL k targs)` by metis_tac[] >>
  Cases_on `EL k ops` >> gvs[EL_MAP, op_prov_def, inl_map_operand_def, eval_operand_def] >>
  rename1 `EL k ops = Var v` >>
  `v NOTIN discarded /\ ~retpc_var f.if_fn v` by metis_tac[EL_MEM] >>
  qpat_x_assum `inl_reach_zero_offsets _ _ _` mp_tac >>
  simp[inl_reach_zero_offsets_def, FLOOKUP_DRESTRICT] >>
  disch_then (qspecl_then [`v`,`b0`,`b1`,`EL k args`] mp_tac) >> simp[]
QED

(* Owed support. Diagnostic only. *)
Theorem inl_reach_return_coframe_live_ghost:
  EVERY (\g. inl_reach_live_ghost (discarded g.if_owner) sites dyn g tG tv) fs /\
  (!g v k. MEM g fs /\ MEM v outs /\ k IN FDOM g.if_state.vs_vars ==>
    g.if_var k <> ren v) ==>
  EVERY (\g. inl_reach_live_ghost (discarded g.if_owner) sites dyn g
    (DRESTRICT tG (COMPL (set (MAP ren outs))))
    (DRESTRICT tv (COMPL (set (MAP ren outs))))) fs
Proof
  simp[EVERY_MEM, inl_reach_live_ghost_def] >> rpt strip_tac >>
  `~MEM (g.if_var v) (MAP ren outs)` by (simp[MEM_MAP] >> metis_tac[]) >>
  fs[FLOOKUP_DRESTRICT, op_taint_def] >> metis_tac[]
QED

(* Owed support. Diagnostic only. *)
Theorem inl_reach_return_live_ghost:
  inl_reach_live_ghost discarded sites dyn f tG tv /\ INJ f.if_var UNIV UNIV /\
  bind_outputs outs vals (merge_callee_state f.if_state u) = SOME post ==>
  inl_reach_live_ghost (discarded DIFF set outs) sites dyn
    (inl_reach_return_frame f outs (post with vs_inst_idx := idx))
    (DRESTRICT tG (COMPL (set (MAP f.if_var outs))))
    (DRESTRICT tv (COMPL (set (MAP f.if_var outs))))
Proof
  simp[inl_reach_live_ghost_def, inl_reach_return_frame_def, LET_THM] >>
  strip_tac >> gen_tac >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> Cases_on `MEM v outs`
  >- (`MEM (f.if_var v) (MAP f.if_var outs)` by metis_tac[MEM_MAP] >>
      simp[FLOOKUP_DRESTRICT, inl_reach_prov_def, op_taint_def]) >>
  `~MEM (f.if_var v) (MAP f.if_var outs)` by
    (fs[MEM_MAP, INJ_DEF] >> metis_tac[]) >>
  `lookup_var v post = lookup_var v (merge_callee_state f.if_state u)` by
    metis_tac[tailMergeStepTheory.bind_outputs_lookup_outside] >>
  `v IN FDOM f.if_state.vs_vars` by
    (Cases_on `v IN FDOM f.if_state.vs_vars` >>
     gvs[lookup_var_def, merge_callee_state_def, FLOOKUP_DEF]) >>
  fs[FLOOKUP_DRESTRICT, op_taint_def] >> metis_tac[]
QED

(* Owed support. Diagnostic only. *)
(* TEMPORARILY CHEATED - verbatim replay needs donor support.
   Unavailable here: functionInlinerSiteReachScalar.scalar_zero_operand.
Proof
  ACCEPT_TAC functionInlinerSiteReachScalarTheory.scalar_zero_operand
QED
*)
Theorem inl_reach_zero_operand:
  inl_reach_zero_offsets f tG t /\
  (!v. op = Var v ==> ~retpc_var f.if_fn v) /\
  op_prov f.if_occ op = NONE /\ op_prov f.if_prov op = SOME (b,0) /\
  op_prov tG (inl_map_operand f.if_var op) = SOME (c,0) /\
  eval_operand op f.if_state = SOME x /\
  eval_operand (inl_map_operand f.if_var op) t = SOME y ==>
  x - n2w b = y - n2w c
Proof
  Cases_on `op` >>
  simp[op_prov_def, inl_map_operand_def, eval_operand_def, inl_reach_zero_offsets_def] >>
  rename1 `FLOOKUP f.if_occ v = NONE` >>
  strip_tac >>
  first_x_assum (qspecl_then [`v`, `b`, `c`, `x`] mp_tac) >> simp[]
QED

Theorem inl_fit_affine_prov_at:
  frame_reachable F vs C stk PG G tn fn i s /\
  EVERY (inliner_code_pred row_shape P) C.ctx_functions /\ active_inst fn i s /\
  MEM i.inst_opcode [ADD; SUB] /\ i.inst_operands = [a; b] ==>
  op_prov G b = NONE \/ i.inst_opcode = ADD /\ op_prov G a = NONE
Proof
  strip_tac >>
  drule_all_then strip_assume_tac inl_frame_prov_support_at >>
  `inliner_code_pred row_shape P fn` by fs[EVERY_MEM] >>
  `affine_pointer_ops fn (ptr_roots P fn)` by
    (Cases_on `row_shape` >> gvs[inliner_code_pred_def, fn_ptr_ok_def, o2_ptr_ok_def]) >>
  `?bb. MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions` by
    (fs[contextCodegenRelTheory.active_inst_def] >> metis_tac[MEM_EL]) >>
  qpat_x_assum `affine_pointer_ops _ _`
    (mp_tac o SRULE [pointerConfinedDefsTheory.affine_pointer_ops_def, LET_THM]) >>
  disch_then (qspecl_then [`bb`, `i`, `a`, `b`] mp_tac) >>
  simp[] >> strip_tac >> Cases_on `a` >> Cases_on `b` >>
  gvs[op_prov_def, FLOOKUP_DEF, SUBSET_DEF, fn_pv_def] >> metis_tac[]
QED

Theorem inl_scalar_operand_provenance_at:
  occ_frame_reachable vs C stk PG G tn fn inst s n a U B HP H /\
  (?P. EVERY (inliner_code_pred shape P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (a::MAP (\u. u.of_owner) U) H G /\
  active_inst fn inst s /\ MEM op inst.inst_operands /\
  ~MEM inst.inst_opcode [INVOKE;LT;GT;EQ;SETFMP] /\
  ~is_pointer_preserving_op inst.inst_opcode /\
  (!v. op = Var v ==> ~ptr_addr_only v inst) ==>
  op_prov G op = NONE /\ op_prov H op = NONE
Proof
  strip_tac >>
  drule_then assume_tac occ_frame_reachable_projection >>
  drule_all_then strip_assume_tac inl_frame_prov_support_at >>
  `inliner_code_pred shape P fn` by fs[EVERY_MEM] >>
  `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `inst.inst_opcode <> SETFMP` by fs[MEM] >>
  `op_prov G op = NONE` by
    (Cases_on `op` >> simp[op_prov_def] >> rename1 `FLOOKUP G v = NONE` >>
     Cases_on `FLOOKUP G v` >> simp[] >>
     `v IN fn_pv P fn` by fs[SUBSET_DEF, FLOOKUP_DEF] >>
     `ptr_addr_only v inst` suffices_by metis_tac[] >>
     Cases_on `shape` >> gvs[inliner_code_pred_def, MEM]
     >- (drule_all fn_ptr_ok_non_setfmp >> strip_tac >>
         fs[ptr_use_ok_def, ptr_addr_only_def] >> metis_tac[]) >>
     qpat_assum `o2_ptr_ok P fn`
       (strip_assume_tac o PURE_REWRITE_RULE [o2_ptr_ok_def]) >>
     qpat_x_assum `!i. MEM i (fn_insts fn) ==> _`
       (qspec_then `inst` mp_tac) >>
     asm_rewrite_tac[] >> simp[ptr_use_o2_ok_def] >> metis_tac[]) >>
  drule occurrence_op_erasure >> disch_then (qspec_then `op` mp_tac) >>
  Cases_on `op_prov H op` >> simp[occurrence_param_ok_def]
QED

Theorem inl_fit_storage_operand_prov_at:
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  (?P. EVERY (inliner_code_pred row_shape P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  active_inst fn i s /\ MEM op i.inst_operands /\
  MEM i.inst_opcode [SLOAD;SSTORE;TLOAD;TSTORE;ILOAD;ISTORE] ==>
  op_prov G op = NONE /\ op_prov H op = NONE
Proof
  strip_tac >> Cases_on `MEM i.inst_opcode [ILOAD;ISTORE]`
  >- (drule_then assume_tac occ_frame_reachable_projection >>
      drule_all_then strip_assume_tac inl_frame_prov_support_at >>
      `inliner_code_pred row_shape P fn` by fs[EVERY_MEM] >>
      `MEM i (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
      `i.inst_opcode <> SETFMP` by fs[MEM] >>
      `!v. MEM (Var v) i.inst_operands ==> v NOTIN fn_pv P fn` by
        (mp_tac (Q.INST [`shape` |-> `row_shape`, `inst` |-> `i`]
          (cj 6 inliner_code_pred_inst)) >> simp[] >> fs[MEM]) >>
      `op_prov G op = NONE` by
        (Cases_on `op` >> gvs[op_prov_def, FLOOKUP_DEF, SUBSET_DEF] >>
         metis_tac[]) >>
      drule occurrence_op_erasure >> disch_then (qspec_then `op` mp_tac) >>
      Cases_on `op_prov H op` >> simp[occurrence_param_ok_def]) >>
  `~MEM i.inst_opcode [INVOKE;LT;GT;EQ;SETFMP] /\
   ~is_pointer_preserving_op i.inst_opcode /\
   (!v. op = Var v ==> ~ptr_addr_only v i)` by
    (fs[MEM] >> simp[pointerConfinedDefsTheory.is_pointer_preserving_op_def,
      ptr_addr_only_def, memLocDefsTheory.mem_read_ops_def, memLocDefsTheory.mem_write_ops_def]) >>
  mp_tac (Q.INST [`inst` |-> `i`, `a` |-> `owner`, `shape` |-> `row_shape`]
    inl_scalar_operand_provenance_at) >>
  impl_tac >- (asm_rewrite_tac[] >> qexists_tac `P` >> simp[]) >>
  simp[]
QED

Theorem inl_fit_ordinary_scalar_operand_at:
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  (?P. EVERY (inliner_code_pred shape P) C.ctx_functions) /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  taint_ok fn tn i s /\ opaque_use_ok fn /\ active_inst fn i s /\
  MEM op i.inst_operands /\
  ~MEM i.inst_opcode [INVOKE;LT;GT;EQ;ASSIGN;PHI;RET;RETFMP;DRET;SETFMP] /\
  ~is_pointer_preserving_op i.inst_opcode /\
  (!v. op = Var v ==> ~ptr_addr_only v i) /\
  ~MEM i.inst_opcode [MUL;SHL;SHR;SAR;MSTORE;SSTORE;TSTORE;ISTORE] ==>
  op_prov G op = NONE /\ op_prov H op = NONE /\ op_taint tn op = {} /\
  (!v. op = Var v ==> ~retpc_var fn v)
Proof
  strip_tac >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G` by
    fs[occurrence_annotation_ok_def] >>
  `~MEM i.inst_opcode [INVOKE;LT;GT;EQ;SETFMP]` by fs[MEM] >>
  mp_tac (Q.INST [`inst` |-> `i`, `a` |-> `owner`] inl_scalar_operand_provenance_at) >>
  impl_tac >- (asm_rewrite_tac[] >> qexists_tac `P` >> simp[]) >> strip_tac >>
  `~MEM i.inst_opcode [ASSIGN;MUL;SHL;SHR;SAR;MSTORE;SSTORE;TSTORE;ISTORE]` by fs[MEM] >>
  drule_all frameRelocationCleanOperandsTheory.taint_ok_operand_exclusion >> strip_tac >>
  simp[] >> gen_tac >> disch_tac >>
  irule o1LowerDloadJointScalarTheory.ld_active_operand_non_retpc >>
  simp[] >> qexistsl_tac [`i`,`s`] >> fs[retpc_use_ok_def, MEM]
QED

(* Owed support. Diagnostic only. *)
Theorem inl_site_layout_has_dalloca_distinct:
  inl_site_layout C C' id ist ist' site /\ ALL_DISTINCT (MAP (\fn. fn.fn_name) C.ctx_functions) /\
  ctx_has_dalloca C ==> ctx_has_dalloca C'
Proof
  simp[inl_site_layout_def, LET_THM, ctx_has_dalloca_def, EXISTS_MEM] >>
  strip_tac >>
  rename1 `MEM f C.ctx_functions` >>
  `lookup_function f.fn_name C.ctx_functions = SOME f` by
    metis_tac[venomInstPropsTheory.lookup_function_self] >>
  Cases_on `f.fn_name = site.site_caller.fn_name`
  >- (gvs[] >> qexists_tac `site.site_target` >> simp[] >>
      metis_tac[lookup_function_MEM, inline_one_site_retains_dalloca]) >>
  qexists_tac `f` >> simp[] >> metis_tac[lookup_function_MEM]
QED

(* Owed export. Diagnostic only. *)
(* TEMPORARILY CHEATED - verbatim replay needs donor support.
   Unavailable here: functionInlinerSiteScalarStep.inl_site_scalar_param_ghost.
Proof
  ACCEPT_TAC functionInlinerSiteScalarStepTheory.inl_site_scalar_param_ghost
QED
*)
Theorem scalar_param_ghost:
  inl_reach_param_ghost sites dyn HP PG tPG ==>
  inl_reach_prov sites dyn (if n < LENGTH HP then EL n HP else NONE)
     (if n < LENGTH PG then EL n PG else NONE)
     (if n < LENGTH tPG then EL n tPG else NONE)
Proof
  ACCEPT_TAC functionInlinerSiteScalarStepTheory.scalar_param_ghost
QED

(* Owed export. Diagnostic only. *)
(* TEMPORARILY CHEATED - verbatim replay needs donor support.
   Unavailable here: functionInlinerSiteReachCalls.inl_site_reach_return_coframe_zero_offsets.
Proof
  ACCEPT_TAC functionInlinerSiteReachCallsTheory.inl_site_reach_return_coframe_zero_offsets
QED
*)
Theorem inl_reach_return_coframe_zero_offsets:
  EVERY (\g. inl_reach_zero_offsets g tG t) fs /\
  bind_outputs outs vals (merge_callee_state t tu) = SOME tp ==>
  EVERY (\g. inl_reach_zero_offsets g
    (DRESTRICT tG (COMPL (set outs))) (tp with vs_inst_idx := i)) fs
Proof
  ACCEPT_TAC functionInlinerSiteReachCallsTheory.inl_reach_return_coframe_zero_offsets
QED
