Theory o2FmpCallEntry
Ancestors
  fmpStageFocus o2FmpInvokeMatch o2FmpSplice o2FmpLoweringHandoffDefs o2FmpLoweringHandoffProps
  o2PassContract o2UnitShapeDefs o1PassContract o1PassLift
  fmpStageFmpStepsCallEntry fmpStageRel fmpLowerSequenceExec
  o1LowerDloadShared decodeStopReach decodeAbortDefs unitMemInv
  ptrDiscipline frameRawProjection ctxLookupAgree dftGasToListReplay
  gasOracleReplay contextActiveInstProps contextCodegenRel venomExecProofs venomWfProps
  venomExecSemantics venomInstProps venomInst venomWf venomState
  finite_map list option

Theorem fmp_stretch_root_wf:
  fmp_stretch_root D X X' vs' fmp eom ==>
  EVERY wf_function X.ctx_functions
Proof
  simp[fmp_stretch_root_def, o1_ctx_shape_at_def, EVERY_MEM,
       o1_fn_shape_at_def]
QED

Theorem fmp_stretch_source_call_facts:
  fmp_stretch_root D X X' vs' fmp eom /\
  lookup_function fn.fn_name X.ctx_functions = SOME fn /\
  frame_reachable (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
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
  qpat_assum `fmp_stretch_root _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_stretch_root_def, o1_ctx_shape_at_def]) >>
  qpat_assum `!gs. fmp_stage_input _ _ _` (qspec_then `gs`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_input_def, o1_static_inv_def, fmp_free_ctx_def])) >>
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
  `frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
       (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
     ~decode_stop G tn fn s` by
    (irule frame_reachable_while_not_decode_stop >>
     gvs[pure_decode_opcode_def, operand_only_opcode_def] >> metis_tac[]) >>
  `taint_ok fn tn inst s` by metis_tac[ptr_state_ok_def] >>
  `raw_reachable (fmp_src_root vs' fmp gs) X fn inst s` by
    (irule frameRawProjectionTheory.frame_reachable_raw >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  `s.vs_initial_fmp = fmp` by
    (drule raw_reachable_initial_fmp >> simp[fmp_src_root_def]) >>
  `static_mem_ok eom X fn inst s` by fs[mem_inv_raw_reachable] >>
  fs[o1_fn_shape_at_def, fn_shape_ok_at_def, static_mem_ok_def] >>
  metis_tac[]
QED

Theorem fmp_setup_callee_active[local]:
  wf_function g /\ setup_callee g args s = SOME cs ==>
  ?ei. active_inst g ei cs
Proof
  Cases_on `g.fn_blocks` >> simp[setup_callee_def] >> strip_tac >>
  rename1 `g.fn_blocks = bb::bbs` >>
  `bb.bb_instructions <> []` by
    (fs[wf_function_def, bb_well_formed_def] >> metis_tac[]) >>
  Cases_on `bb.bb_instructions` >> gvs[active_inst_def] >>
  rename1 `bb.bb_instructions = ei::rest` >>
  qexists_tac `bb` >> simp[]
QED

Theorem fmp_pushed_gas_reachable[local]:
  (!zs. ?stk_zs. stack_gas_variant stk stk_zs /\
     frame_reachable (fmp_src_root vs' fmp (p ++ zs)) X stk_zs PG G tn
       fn ivk (s with vs_gas_readings := zs)) /\
  active_inst fn ivk s /\ ivk.inst_opcode = INVOKE /\
  decode_invoke ivk = SOME (nm,ops) /\ eval_operands ops s = SOME args /\
  lookup_function nm X.ctx_functions = SOME g /\
  first_block_no_phi g /\ setup_callee g args s = SOME cs /\
  active_inst g ei cs /\
  f = <| cf_fn := fn; cf_inst := ivk; cf_state := s; cf_params := PG;
         cf_prov := G; cf_tvar := tn.t_var |> ==>
  !zs. ?stk_zs. stack_gas_variant (f::stk) stk_zs /\
    frame_reachable (fmp_src_root vs' fmp (p ++ zs)) X stk_zs
      (MAP (op_prov G) ops) FEMPTY (tn with t_var := FEMPTY) g ei
      (cs with vs_gas_readings := zs)
Proof
  strip_tac >> qx_gen_tac `zs` >>
  first_x_assum (qspec_then `zs` strip_assume_tac) >>
  qexists_tac `(f with cf_state := s with vs_gas_readings := zs)::stk_zs` >>
  qpat_x_assum `f = _` SUBST_ALL_TAC >>
  conj_tac >- fs[stack_gas_variant_def] >>
  simp[] >>
  irule frame_reachable_call >>
  goal_assum (drule_at Any) >>
  simp[gas_setup_callee] >>
  metis_tac[fmp_call_setup_entry, gas_setup_callee, optionTheory.OPTION_MAP_DEF]
QED

Theorem fmp_call_stretch_entry:
  (!zs. ?stk_zs. stack_gas_variant stk stk_zs /\
     frame_reachable (fmp_src_root vs' fmp (p ++ zs)) X stk_zs PG G tn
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
