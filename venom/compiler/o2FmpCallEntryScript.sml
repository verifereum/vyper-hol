Theory o2FmpCallEntry
Ancestors
  fmpStageFocus o2FmpInvokeMatch o2FmpSplice o2FmpLoweringHandoffDefs o2FmpLoweringHandoffProps
  o2PassContract o2UnitShapeDefs o1PassContract o1PassLift
  fmpStageFmpStepsCallEntry fmpStageRel fmpLowerSequenceExec
  o1LowerDloadShared decodeStopReach decodeAbortDefs unitMemInv
  ptrDiscipline frameRawProjection ctxLookupAgree dftGasToListReplay
  gasOracleReplay contextActiveInstProps contextCodegenRel venomExecProofs venomWfProps
  venomExecSemantics venomInstProps venomInst venomWf venomState
  fmpStageReclaimSound unitTransformDefs frameAllocationOwnership
  frameCfgBoundary concretizePtrDallocaRuntimeBlock tupleLoadProps fmpRestoreEraseShape
  ctxLookupAgreeHelpers
  fmpStageOpBase fmpWfDefs o1LowerDloadRelocationKernel
  words arithmetic finite_map list option frameContinuationReplay

Theorem fmp_stretch_root_wf:
  fmp_stretch_root D X X' vs' fmp eom gr ==>
  EVERY wf_function X.ctx_functions
Proof
  simp[fmp_stretch_root_def, o1_ctx_shape_at_def, EVERY_MEM,
       o1_fn_shape_at_def]
QED

Theorem fmp_stretch_source_call_facts:
  fmp_stretch_root D X X' vs' fmp eom gf /\
  lookup_function fn.fn_name X.ctx_functions = SOME fn /\
  frame_reachable F (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable F (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\
  active_inst fn inst s /\ inst.inst_opcode = INVOKE /\
  decode_invoke inst = SOME (nm,ops) ==>
  (?g. lookup_function nm X.ctx_functions = SOME g /\ wf_function g /\
       first_block_no_phi g /\ pre_fmp_syntax_ok g) /\
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ opaque_use_ok fn /\
  fn.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok fn /\
  all_reachable fn /\ taint_ok fn tn inst s /\ w2n fmp <= w2n s.vs_fmp
Proof
  strip_tac >>
  drule fmp_stretch_root_wf >> strip_tac >>
  `MEM fn X.ctx_functions /\ MEM inst (fn_insts fn)` by
    metis_tac[lookup_function_MEM, active_inst_mem_fn_insts] >>
  qpat_assum `fmp_stretch_root _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_stretch_root_def, o1_ctx_shape_at_def]) >>
  qpat_assum `fmp_stage_input _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_input_def, o1_static_inv_def, fmp_free_ctx_def]) >>
  gvs[EVERY_MEM] >>
  `o1_fn_shape_at ShapeO2 X fn` by metis_tac[] >>
  `MEM nm (ctx_fn_names X)` by
    (fs[o1_fn_shape_at_def, fn_invoke_ok_def] >>
     res_tac >> gvs[decode_invoke_def]) >>
  `?g. lookup_function nm X.ctx_functions = SOME g` by
    (fs[ctx_fn_names_def, MEM_MAP] >>
     irule_at (Pos last) lookup_function_self >>
     fs[ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def] >>
     metis_tac[]) >>
  `MEM g X.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `o1_fn_shape_at ShapeO2 X g` by metis_tac[] >>
  `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
       (fmp_src_root vs' fmp gf) X stk1 PG G tn fn inst (s with vs_gas_readings := zs0) /\
     ~decode_stop G tn fn (s with vs_gas_readings := zs0)` by
    (irule frame_reachable_while_not_decode_stop >>
     gvs[pure_decode_opcode_def, operand_only_opcode_def] >> metis_tac[]) >>
  `taint_ok fn tn inst (s with vs_gas_readings := zs0)` by metis_tac[ptr_state_ok_def] >>
  `taint_ok fn tn inst s` by (qpat_x_assum `taint_ok _ _ _ _` mp_tac >> simp[taint_ok_def,source_memory_read_ranges_def]) >>
  `raw_reachable (fmp_src_root vs' fmp gf) X fn inst
       (s with vs_gas_readings := zs0)` by
    (irule frameRawProjectionTheory.frame_reachable_raw >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  `s.vs_initial_fmp = fmp` by
    (drule raw_reachable_initial_fmp >> simp[fmp_src_root_def]) >>
  `static_mem_ok eom X fn inst (s with vs_gas_readings := zs0)` by fs[mem_inv_raw_reachable] >>
  fs[o1_fn_shape_at_def, fn_shape_ok_at_def, static_mem_ok_def] >>
  metis_tac[]
QED

Theorem fmp_pushed_gas_reachable[local]:
  (!zs. ?stk_zs. stack_gas_variant stk stk_zs /\
     frame_reachable F (fmp_src_root vs' fmp (p ++ zs)) X stk_zs PG G tn
       fn ivk (s with vs_gas_readings := zs)) /\
  active_inst fn ivk s /\ ivk.inst_opcode = INVOKE /\
  decode_invoke ivk = SOME (nm,ops) /\ eval_operands ops s = SOME args /\
  lookup_function nm X.ctx_functions = SOME g /\
  first_block_no_phi g /\ setup_callee g args s = SOME cs /\
  active_inst g ei cs /\
  f = <| cf_fn := fn; cf_inst := ivk; cf_state := s; cf_params := PG;
         cf_prov := G; cf_tvar := tn.t_var |> ==>
  !zs. ?stk_zs. stack_gas_variant (f::stk) stk_zs /\
    frame_reachable F (fmp_src_root vs' fmp (p ++ zs)) X stk_zs
      (MAP (op_prov G) ops) FEMPTY (tn with t_var := FEMPTY) g ei
      (cs with vs_gas_readings := zs)
Proof
  strip_tac >> qx_gen_tac `zs` >>
  first_x_assum (qspec_then `zs` strip_assume_tac) >>
  qexists_tac `(f with cf_state := s with vs_gas_readings := zs)::stk_zs` >>
  qpat_x_assum `f = _` SUBST_ALL_TAC >>
  conj_tac >- fs[stack_gas_variant_def] >>
  simp[] >>
  irule (SRULE [callee_entry_taint_false] (Q.SPEC `F` frame_reachable_call)) >>
  goal_assum (drule_at Any) >>
  simp[gas_setup_callee] >>
  metis_tac[fmp_call_setup_entry, gas_setup_callee, optionTheory.OPTION_MAP_DEF]
QED

Theorem fmp_call_stretch_entry:
  (!zs. ?stk_zs. stack_gas_variant stk stk_zs /\
     frame_reachable F (fmp_src_root vs' fmp (p ++ zs)) X stk_zs PG G tn
       fn ivk (s with vs_gas_readings := zs)) /\
  active_inst fn ivk s /\ ivk.inst_opcode = INVOKE /\
  decode_invoke ivk = SOME (nm,ops) /\ eval_operands ops s = SOME args /\
  lookup_function nm X.ctx_functions = SOME g /\ wf_function g /\
  first_block_no_phi g /\ ~fn_is_context_entry X g /\
  (gs = p ++ s.vs_gas_readings \/
   s.vs_gas_readings = [] /\ isPREFIX gs p /\
   EVERY ($= 0w) (DROP (LENGTH gs) p)) /\
  f = <| cf_fn := fn; cf_inst := ivk; cf_state := s; cf_params := PG;
         cf_prov := G; cf_tvar := tn.t_var |> /\
  setup_callee g args s = SOME cs /\ setup_callee g' (ys ++ zs) t = SOME ct /\
  LENGTH ys = LENGTH args /\ LENGTH args = LENGTH (fn_user_param_insts g) /\
  LENGTH args = LENGTH ops /\
  (!k. k < LENGTH args ==>
     fmp_value_rel sm (EL k (MAP (op_prov G) ops)) {} (EL k args) (EL k ys)) /\
  (fmp_sig_flag (\sig. sig.fms_has_fmp_param) g' ==> zs = [n2w cut] /\ fl <> NONE) /\
  fmp_frontier_rel (case fl of NONE => fmp0 | SOME seed => seed) raw0 cut s.vs_fmp /\
  fmp_stretch_floor sm raw0 cut eom (f::stk) s.vs_fmp fl /\
  (!seed. fl = SOME seed ==> fmp0 <= seed) /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp ==>
  ?ei. active_inst g ei cs /\
    !D. fmp_focus_rel_at infos ctx runner seed D sm fmp0 raw0 eom eb elo lo T fn fn' PG G tn
          (s with vs_gas_readings := t.vs_gas_readings) t fl ==>
      fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
        sm cut (f::stk) (MAP (op_prov G) ops) FEMPTY (tn with t_var := FEMPTY)
        p fl g g' ei cs ct
Proof
  strip_tac >> drule_all fmp_setup_callee_active >> strip_tac >>
  qexists_tac `ei` >> simp[] >>
  drule_all fmp_pushed_gas_reachable >> strip_tac >>
  `fn_entry_state g cs /\ fn_entry_state g' ct` by metis_tac[setup_callee_fn_entry_state] >>
  gen_tac >> strip_tac >>
  fs[fmp_focus_rel_at_def] >>
  `w2n t.vs_initial_fmp = w2n vs'.vs_initial_fmp /\
    s.vs_call_ctx = t.vs_call_ctx /\ s.vs_tx_ctx = t.vs_tx_ctx /\
    s.vs_block_ctx = t.vs_block_ctx /\ s.vs_labels = t.vs_labels /\
    s.vs_data_section = t.vs_data_section /\ s.vs_code = t.vs_code /\
    s.vs_prev_hashes = t.vs_prev_hashes` by fs[fmp_frame_rel_at_def] >>
  qpat_x_assum `setup_callee g args s = SOME cs` mp_tac >>
  qpat_x_assum `setup_callee g' _ t = SOME ct` mp_tac >>
  simp[setup_callee_def, AllCaseEqs()] >>
  strip_tac >> strip_tac >> gvs[] >>
  simp[fmp_stretch_entry_def, fmp_src_root_def, ld_shared_agree_def] >>
  rpt conj_tac >>
  fs[EL_APPEND_EQN, ld_shared_agree_def, fmp_src_root_def]
QED

Theorem frame_reachable_internal_entry_fields:
  EVERY wf_function C.ctx_functions /\
  frame_reachable F vs C (f::stk) PG G tn fn inst s /\ fn_entry_state fn s ==>
  s.vs_fmp = f.cf_state.vs_fmp /\ LENGTH PG = LENGTH s.vs_params /\ G = FEMPTY
Proof
  strip_tac >>
  pop_assum (strip_assume_tac o PURE_REWRITE_RULE [fn_entry_state_def]) >>
  qpat_x_assum `frame_reachable F _ _ (_::_) _ _ _ _ _ _`
    (strip_assume_tac o ONCE_REWRITE_RULE [frame_reachable_cases]) >>
  gvs[]
  >- (drule ptrSafeRunTheory.frame_reachable_functions_member >> strip_tac >>
      `wf_function fn` by fs[EVERY_MEM] >>
      drule_all active_terminator_cfg_transition >> simp[]) >>
  gvs[setup_callee_def, AllCaseEqs()] >>
  drule fmp_enters_block_frontier >> strip_tac >>
  drule ptr_dalloca_runtime_block_params >> strip_tac >>
  drule tupleLoadPropsTheory.eval_operands_length >> simp[]
QED




Theorem fmp_stretch_internal_entry_fields[local]:
  fmp_stretch_root D X X' vs' fmp eom gs /\
  ~fn_is_context_entry X g /\
  fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
    sm lo stk PG G tn p fl g g' ei s t ==>
  wf_function g /\ fn_entry_state g s /\
  w2n fmp <= fmp_frame_base (w2n fmp) stk /\
  fmp_frame_base (w2n fmp) stk = w2n s.vs_fmp /\ G = FEMPTY /\
  param_sites (\(b,z). 0 < z ==> w2n fmp <= b /\
               b + z <= fmp_frame_base (w2n fmp) stk) PG
Proof
  strip_tac >> drule fmp_stretch_root_wf >> strip_tac >>
  qpat_assum `fmp_stretch_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (MAP_EVERY assume_tac o CONJUNCTS o SRULE [fmp_stretch_entry_def, LET_THM]) >>
  qpat_assum `!gs. ?stk_gs. stack_gas_variant _ _ /\ _`
    (qspec_then `s.vs_gas_readings` strip_assume_tac) >>
  rename1 `stack_gas_variant stk stk1` >>
  qabbrev_tac `root = (fmp_src_root vs' fmp gs) with vs_gas_readings := p ++ s.vs_gas_readings` >>
  `frame_reachable F root X stk1 PG G tn g ei s` by
    (fs[Abbr `root`] >> gvs[venom_state_component_equality]) >>
  `MEM g X.ctx_functions` by metis_tac[ptrSafeRunTheory.frame_reachable_functions_member] >>
  `wf_function g` by fs[EVERY_MEM] >>
  `stk1 <> []` by
    (strip_tac >> drule frame_reachable_entry_frame >> simp[] >>
     fs[fn_is_context_entry_def] >> metis_tac[ctxLookupAgreeHelpersTheory.lookup_function_selected_name]) >>
  `fmp_frame_base (w2n fmp) stk = fmp_frame_base (w2n fmp) stk1` by
    metis_tac[fmp_stack_gas_variant_base] >>
  `fmp_frame_base (w2n fmp) stk1 = w2n s.vs_fmp /\
   LENGTH PG = LENGTH s.vs_params /\ G = FEMPTY` by
    (Cases_on `stk1` >> fs[fmp_frame_base_def] >>
     drule_all frame_reachable_internal_entry_fields >> simp[]) >>
  `w2n fmp <= w2n s.vs_fmp` by
    fs[fmp_frontier_rel_def] >>
  simp[param_sites_def] >>
  Cases >> simp[] >> rpt strip_tac >>
  rename1 `MEM (SOME (b,z)) PG` >>
  qpat_x_assum `MEM (SOME (b,z)) PG` (strip_assume_tac o PURE_REWRITE_RULE [MEM_EL]) >>
  rename1 `n < LENGTH PG` >>
  `fmp_value_rel sm (SOME (b,z)) {} (EL n s.vs_params) (EL n t.vs_params)` by
    (qpat_x_assum `!k. k < LENGTH (fn_user_param_insts g) ==> _`
       (qspec_then `n` mp_tac) >>
     asm_rewrite_tac [] >> metis_tac[]) >>
  `?c id. FLOOKUP sm (b,z) = SOME (c,id)` by
    (qpat_x_assum `fmp_value_rel _ _ _ _ _` mp_tac >>
     Cases_on `FLOOKUP sm (b,z)` >> simp[fmp_value_rel_def, ld_value_agree_def,
       FLOOKUP_fmp_ld_sites] >> PairCases_on `x` >> simp[]) >>
  pop_assum strip_assume_tac >>
  Cases_on `fl` >> gvs[fmp_stretch_floor_def, FLOOKUP_EMPTY] >>
  qpat_x_assum `fmp_sites_ok sm _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [fmp_sites_ok_def]) >>
  qpat_assum `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==> 0 < z /\ _`
    (drule_then strip_assume_tac) >> simp[]
QED

Theorem fmp_stack_gas_variant_saved_bound:
  !stk stk'. stack_gas_variant stk stk' ==>
    (EVERY (\f. w2n f.cf_state.vs_fmp <= lim) stk <=>
     EVERY (\f. w2n f.cf_state.vs_fmp <= lim) stk')
Proof
  Induct >> Cases_on `stk'` >> simp[stack_gas_variant_def] >>
  rpt gen_tac >> strip_tac >> fs[stack_gas_variant_def] >>
  qpat_assum `_ = _ with cf_state := _`
    (mp_tac o AP_TERM (Term `\f. f.cf_state.vs_fmp`)) >> simp[] >> metis_tac[]
QED

Theorem fmp_stretch_source_no_wrap:
  fmp_stretch_root D X X' vs' fmp eom gf /\
  frame_reachable F (fmp_src_root vs' fmp gs) X stk PG G tn fn i s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable F (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn i (s with vs_gas_readings := zs0)) ==>
  dalloca_no_wrap i s
Proof
  strip_tac >> drule fmp_stretch_root_wf >> strip_tac >>
  `raw_reachable (fmp_src_root vs' fmp gf) X fn i (s with vs_gas_readings := zs0)` by
    (irule frameRawProjectionTheory.frame_reachable_raw >> metis_tac[]) >>
  `fmp_stage_input D X (fmp_src_root vs' fmp gf)` by fs[fmp_stretch_root_def] >>
  fs[fmp_stage_input_def, o1_static_inv_def] >>
  qpat_x_assum `mem_inv (static_mem_ok _) _ _` mp_tac >>
  simp[mem_inv_raw_reachable, static_mem_ok_def] >>
  strip_tac >>
  `dalloca_no_wrap i (s with vs_gas_readings := zs0)` by metis_tac[] >>
  fs[dalloca_no_wrap_def]
QED

Theorem fmp_stretch_saved_floor:
  fmp_stretch_root D X X' vs' fmp eom gf /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable F (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn i (s with vs_gas_readings := zs0)) ==>
  EVERY (\f. w2n f.cf_state.vs_fmp <= fmp_frame_base (w2n fmp) stk) stk
Proof
  strip_tac >>
  qabbrev_tac `root = fmp_src_root vs' fmp gf` >>
  `frame_reachable F root X stk1 PG G tn fn i (s with vs_gas_readings := zs0)` by simp[Abbr `root`] >>
  `root.vs_vars = FEMPTY /\ root.vs_fmp = fmp` by
    fs[Abbr `root`, fmp_src_root_def, fmp_stretch_root_def, o1_initial_state_ok_def] >>
  `fmp_stage_input D X root` by fs[Abbr `root`, fmp_stretch_root_def] >>
  `EVERY (\fn. pre_fmp_syntax_ok fn /\
              EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn)) X.ctx_functions` by
    (fs[fmp_stage_input_def, o1_static_inv_def, fmp_free_ctx_def,
        EVERY_MEM] >> metis_tac[]) >>
  `!stk PG G tn fn i s. frame_reachable F root X stk PG G tn fn i s ==>
       dalloca_no_wrap i s` by
    (unabbrev_all_tac >> rpt strip_tac >>
     rename1 `frame_reachable F (fmp_src_root vs' fmp gf) X sk0 pg0 g0 tn0 fn0 i0 s0` >>
     irule fmp_stretch_source_no_wrap >>
     qexistsl_tac [`D`, `g0`, `pg0`, `X`, `X'`, `eom`, `fmp`, `fn0`, `gf`, `gf`, `sk0`, `tn0`, `vs'`, `s0.vs_gas_readings`] >>
     simp[fmp_stack_gas_variant_refl, venom_state_component_equality] >>
     qexists_tac `sk0` >> simp[]) >>
  drule_all fmp_source_reachable_saved_bound >>
  `fmp_frame_base (w2n fmp) stk1 = fmp_frame_base (w2n fmp) stk` by
    metis_tac[fmp_stack_gas_variant_base] >>
  fs[] >>
  metis_tac[fmp_stack_gas_variant_saved_bound]
QED

Theorem fmp_stretch_internal_entry_sites:
  fmp_stretch_root D X X' vs' fmp eom gs /\
  ~fn_is_context_entry X g /\
  fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
    sm lo stk PG G tn p fl g g' ei s t ==>
  source_frame_sites (w2n fmp) stk PG G g s
Proof
  strip_tac >>
  drule_all fmp_stretch_internal_entry_fields >> strip_tac >>
  qpat_assum `fmp_stretch_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (MAP_EVERY assume_tac o CONJUNCTS o SRULE [fmp_stretch_entry_def, LET_THM]) >>
  Q.SUBGOAL_THEN `?stk1. stack_gas_variant stk stk1 /\
      frame_reachable F (fmp_src_root vs' fmp gs) X stk1 PG G tn g ei
        (s with vs_gas_readings := s.vs_gas_readings)` ASSUME_TAC
  >- (mp_tac (Q.INST [`root` |-> `fmp_src_root vs' fmp gs`,
        `gf` |-> `gs`, `zs0` |-> `s.vs_gas_readings`, `C` |-> `X`,
        `fn` |-> `g`, `i` |-> `ei`] frame_reachable_at_filling) >>
      fs[GSYM stack_gas_variant_def,fmp_src_root_def] >> metis_tac[]) >>
  drule_all fmp_stretch_saved_floor >> strip_tac >>
  gvs[] >> irule source_frame_sites_entry >> simp[]
QED
