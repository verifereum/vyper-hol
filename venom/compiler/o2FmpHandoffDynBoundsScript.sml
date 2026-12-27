Theory o2FmpHandoffDynBounds
Ancestors
  o2FmpHandoffDynSep o2FmpHandoffDynMap
  decodeAbortDefs frameContinuationReplay contextCodegenRel codegenRel memLocDefs venomInst rich_list list arithmetic
  o2FmpHandoffOrdinary o2FmpHandoffFrame o2FmpBackward o2FmpSourceSites
  o2FmpLoweringHandoffDefs o2PassContract o2UnitShapeDefs o1PassContract frameViewFacts
  fmpStageFocus fmpStageRel fmpStageOpBase fmpStageCoverMemOperands lowerDloadRangeTransport lowerDloadDescriptorObservation
  o1LowerDloadRelocationKernel ptrDiscipline ptrStaticDiscipline contextActiveInstProps
  venomState ptrSafeRun pred_set finite_map words
  o2FmpBlockExit dftGasToListReachBoundary venomWf fmpStageCoverForwardAssemble fmpStageCoverForwardBoundary
  fmpStageCoverForwardInterval fmpLowerDefs

Theorem fmp_dyn_mem_descriptor_operand:
  (mem_write_ops inst = SOME ops \/ mem_read_ops inst = SOME ops) ==>
  MEM ops.iao_ofst inst.inst_operands /\
  (!sz. ops.iao_max_size = SOME sz ==> MEM sz inst.inst_operands \/ ?w. sz = Lit w) /\
  ~MEM inst.inst_opcode [SETFMP; PHI; ASSIGN; RET; RETFMP; DRET; INVOKE]
Proof
  Cases_on `inst.inst_opcode` >>
  fs[mem_write_ops_def, mem_read_ops_def] >>
  rw[AllCaseEqs()] >> fs[] >> metis_tac[MEM, MEM_REVERSE]
QED

Triviality fmp_dyn_pure_decode_no_access:
  pure_decode_run (inst::rest) t ==>
  mem_read_ops inst = NONE /\ mem_write_ops inst = NONE
Proof
  simp[pure_decode_run_def, pure_decode_opcode_def, operand_only_opcode_def,
       decode_fault_at_def] >>
  Cases_on `inst.inst_opcode` >> simp[mem_read_ops_def, mem_write_ops_def]
QED

Triviality fmp_dyn_expansion_no_access:
  fmp_dyn_expansion fr pt xs /\ MEM inst xs ==>
  mem_read_ops inst = NONE /\ mem_write_ops inst = NONE
Proof
  strip_tac >>
  qpat_x_assum `fmp_dyn_expansion fr pt xs` (strip_assume_tac o REWRITE_RULE [fmp_dyn_expansion_def])
  >> gvs[MEM, mk_inst_def, mem_read_ops_def, mem_write_ops_def] >>
  `MEM inst.inst_opcode (MAP (\i. i.inst_opcode) xs)` by metis_tac[MEM_MAP] >>
  gvs[MEM, mem_read_ops_def, mem_write_ops_def]
QED

Theorem fmp_dyn_visit_access_kept:
  fmp_dyn_visit fr D pt (ev,fn,inst,t) /\
  o2FmpLoweringHandoffDefs$gen_access R (ev,fn,inst,t) gen (off,len) /\
  ~o2FmpLoweringHandoffDefs$visit_exempt (ev,fn,inst,t) ==>
  inst = pt.fdp_inst /\ t = pt.fdp_target
Proof
  PairCases_on `ev` >>
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `~(mem_read_ops inst = NONE /\ mem_write_ops inst = NONE)` by
    (qpat_x_assum `o2FmpLoweringHandoffDefs$gen_access _ _ _ _` mp_tac >>
     simp[o2FmpLoweringHandoffDefsTheory.gen_access_def] >> metis_tac[optionTheory.NOT_NONE_SOME]) >>
  qpat_x_assum `fmp_dyn_visit _ _ _ _` mp_tac >> simp[fmp_dyn_visit_def] >>
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?bb. lookup_block _ _ = SOME bb /\ _` strip_assume_tac
  >- simp[]
  >- gvs[mem_read_ops_def, mem_write_ops_def]
  >- (`t.vs_inst_idx - pt.fdp_target.vs_inst_idx < LENGTH xs` by decide_tac >>
      `inst = EL (t.vs_inst_idx - pt.fdp_target.vs_inst_idx) xs` by
        (qpat_x_assum `TAKE _ _ = xs` (SUBST1_TAC o GSYM) >>
         gvs[get_instruction_def, AllCaseEqs(), EL_TAKE, EL_DROP] >>
         `pt.fdp_target.vs_inst_idx + (t.vs_inst_idx - pt.fdp_target.vs_inst_idx) = t.vs_inst_idx`
           by decide_tac >> simp[]) >>
      `MEM inst xs` by metis_tac[MEM_EL] >> metis_tac[fmp_dyn_expansion_no_access])
  >- gvs[mk_inst_def, mem_read_ops_def, mem_write_ops_def]
  >- (`pt.fdp_target.vs_inst_idx < t.vs_inst_idx /\ t.vs_inst_idx < last` by
        (fs[o2FmpLoweringHandoffDefsTheory.visit_exempt_def, mem_check_exempt_def,
            in_revert_forward_def, revert_forward_at_def] >>
         rpt conj_tac >> spose_not_then assume_tac >>
         `t.vs_inst_idx = pt.fdp_target.vs_inst_idx \/ t.vs_inst_idx = last` by decide_tac >>
         metis_tac[]) >>
      `inst.inst_opcode = ASSIGN` by (fs[revert_forward_pair_def] >> metis_tac[]) >>
      gvs[mem_read_ops_def, mem_write_ops_def]) >>
  `DROP t.vs_inst_idx bb.bb_instructions = inst :: DROP (SUC t.vs_inst_idx) bb.bb_instructions`
    by fs[get_instruction_def, AllCaseEqs(), Once DROP_CONS_EL] >>
  metis_tac[fmp_dyn_pure_decode_no_access]
QED

Triviality fmp_dyn_point_range_back:
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target /\
  (fr.hfr_filling = pt.fdp_prefix ++ pt.fdp_source.vs_gas_readings \/
   pt.fdp_source.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling pt.fdp_prefix /\
   EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) pt.fdp_prefix)) /\
  ~decode_stop pt.fdp_prov pt.fdp_taint fr.hfr_fn pt.fdp_source /\
  (if writing then mem_write_ops else mem_read_ops) pt.fdp_inst = SOME ops /\
  MEM (off,len) ((if writing then source_memory_write_ranges else source_memory_read_ranges)
    pt.fdp_inst pt.fdp_target) ==>
  ?x y. eval_operand ops.iao_ofst (fmp_handoff_align pt.fdp_source pt.fdp_target) = SOME x /\
    eval_operand ops.iao_ofst pt.fdp_target = SOME y /\ off = w2n y /\
    MEM (w2n x,len) ((if writing then source_memory_write_ranges else source_memory_read_ranges)
      pt.fdp_inst (fmp_handoff_align pt.fdp_source pt.fdp_target))
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`inst` |-> `pt.fdp_inst`, `ops` |-> `ops`] fmp_dyn_mem_descriptor_operand) >>
  impl_tac >- (Cases_on `writing` >> fs[]) >>
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  fs[MEM] >> drule fmp_handoff_pre_reachable >> strip_tac >>
  qabbrev_tac `s = fmp_handoff_align pt.fdp_source pt.fdp_target` >>
  `~decode_stop pt.fdp_prov pt.fdp_taint fr.hfr_fn s` by
    fs[Abbr `s`, fmp_handoff_align_def, decode_stop_gas_readings] >>
  `fmp_handoff_reach fr pt.fdp_prefix pt.fdp_inst pt.fdp_prov pt.fdp_taint s` by
    (qpat_assum `fmp_handoff_frame_pre _ _ _ _ _ _ _ _ _ _ _ _`
       (mp_tac o REWRITE_RULE [fmp_handoff_frame_pre_def]) >> simp[Abbr `s`]) >>
  `(s with vs_gas_readings := pt.fdp_source.vs_gas_readings) = pt.fdp_source` by
    simp[NoAsms,Abbr `s`,fmp_handoff_align_def,venom_state_component_equality] >>
  `?ss. stack_gas_variant stk ss /\
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
      (fmp_src_root fr.hfr_root fr.hfr_raw_fmp fr.hfr_filling) fr.hfr_source ss
      fr.hfr_params pt.fdp_prov pt.fdp_taint fr.hfr_fn pt.fdp_inst pt.fdp_source` by
    (mp_tac (Q.INST [`fr` |-> `fr`, `p` |-> `pt.fdp_prefix`, `i` |-> `pt.fdp_inst`,
      `G` |-> `pt.fdp_prov`, `tn` |-> `pt.fdp_taint`, `s` |-> `s`, `stk` |-> `stk`,
      `zs0` |-> `pt.fdp_source.vs_gas_readings`] fmp_handoff_reach_fixed) >>
     impl_tac >- simp[] >>
     PURE_REWRITE_TAC [ASSUME ``(s with vs_gas_readings := pt.fdp_source.vs_gas_readings) = pt.fdp_source``] >> simp[]) >>
  pop_assum strip_assume_tac >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  qpat_x_assum `fn_static_o2_ptr_ok _ fr.hfr_fn` kall_tac >>
  `o1_fn_shape_at ShapeO2 fr.hfr_source fr.hfr_fn` by
    fs[fmp_stretch_root_def, o1_ctx_shape_at_def, EVERY_MEM] >>
  `opaque_use_ok fr.hfr_fn` by fs[o1_fn_shape_at_def, fn_shape_ok_at_def] >>
  `MEM pt.fdp_inst (fn_insts fr.hfr_fn)` by metis_tac[active_inst_mem_fn_insts] >>
  qpat_assum `fmp_stretch_root _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stretch_root_def]) >>
  qpat_x_assum `o2FmpLoweringHandoffDefs$fmp_stage_input _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_input_def, o1_static_inv_def]) >>
  rename1 `EVERY (fn_static_o2_ptr_ok P) fr.hfr_source.ctx_functions` >>
  `FDOM pt.fdp_prov SUBSET fn_pv P fr.hfr_fn /\ fn_static_o2_ptr_ok P fr.hfr_fn` by
    metis_tac[fmp_stage_prov_support, EVERY_MEM] >>
  `ptr_use_static_o2_ok P (fn_pv P fr.hfr_fn) pt.fdp_inst` by
    (irule fmp_static_use_retained >> fs[] >> metis_tac[]) >>
  `taint_ok fr.hfr_fn pt.fdp_taint pt.fdp_inst pt.fdp_source` by
    metis_tac[ptr_state_ok_def] >>
  `taint_ok fr.hfr_fn pt.fdp_taint pt.fdp_inst s` by
    (qpat_assum `taint_ok fr.hfr_fn pt.fdp_taint pt.fdp_inst pt.fdp_source` mp_tac >>
     simp[NoAsms,Abbr `s`,fmp_handoff_align_def,taint_ok_def,
       contextCodegenRelTheory.source_memory_read_ranges_def,
       contextCodegenRelTheory.memory_range_of_operands_def,
       contextCodegenRelTheory.dret_memory_read_ranges_def] >>
     strip_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `fmp_focus_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_focus_rel_at_def]) >>
  `s.vs_labels = pt.fdp_target.vs_labels` by fs[fmp_frame_rel_at_def] >>
  `!op y. MEM op pt.fdp_inst.inst_operands /\ eval_operand op pt.fdp_target = SOME y ==>
    ?x. eval_operand op s = SOME x` by
    (rpt strip_tac >> Cases_on `op` >> gvs[eval_operand_def] >>
     drule_all fmp_stretch_src_defined >> simp[optionTheory.IS_SOME_EXISTS]) >>
  `!io sz. (mem_read_ops pt.fdp_inst = SOME io \/ mem_write_ops pt.fdp_inst = SOME io) /\
     io.iao_max_size = SOME sz ==> eval_operand sz s = eval_operand sz pt.fdp_target` by
    (rpt gen_tac >> strip_tac >> Cases_on `sz` >> simp[eval_operand_def] >>
     rename1 `io.iao_max_size = SOME (Var v)` >>
     `MEM (Var v) pt.fdp_inst.inst_operands` by metis_tac[fmp_dyn_mem_descriptor_operand, operand_distinct] >>
     `~retpc_var fr.hfr_fn v` by metis_tac[ordinary_operand_not_retpc, MEM] >>
     `v NOTIN fn_pv P fr.hfr_fn` by metis_tac[fmp_static_descriptor_size_nonpointer] >>
     `op_prov pt.fdp_prov (Var v) = NONE` by
       (fs[op_prov_def, SUBSET_DEF, FLOOKUP_DEF] >> metis_tac[]) >>
     `op_taint pt.fdp_taint (Var v) = {}` by
       metis_tac[ld_descriptor_size_clean] >>
     (Q.SUBGOAL_THEN `?x. eval_operand (Var v) s = SOME x`
       (qx_choose_then `x` assume_tac) >-
       (drule_all fmp_stretch_src_defined >> simp[eval_operand_def, optionTheory.IS_SOME_EXISTS])) >>
     `!w. Var v = Var w ==> ~retpc_var fr.hfr_fn w` by simp[] >>
     drule_all fmp_frame_operand_at >> simp[] >>
     strip_tac >> gvs[fmp_value_rel_def, eval_operand_def] >>
     drule ld_value_agree_clean >> simp[]) >>
  mp_tac (Q.SPECL [`pt.fdp_inst`, `s`, `pt.fdp_target`] ld_single_access_range_transport) >>
  impl_tac >- fs[] >>
  Cases_on `writing` >> gvs[] >> metis_tac[optionTheory.SOME_11]
QED

Triviality fmp_dyn_frame_pre_source_fetch:
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target ==>
  ?bb. lookup_block pt.fdp_source.vs_current_bb fr.hfr_fn.fn_blocks = SOME bb /\
       get_instruction bb pt.fdp_source.vs_inst_idx = SOME pt.fdp_inst
Proof
  strip_tac >> drule fmp_handoff_pre_reachable >> strip_tac >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  `ALL_DISTINCT (fn_labels fr.hfr_fn)` by fs[wf_function_def] >>
  drule_all active_inst_lookup_distinct >> simp[fmp_handoff_align_def, wf_function_def]
QED

Triviality fmp_dyn_kept_decode_exempt:
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target /\
  lookup_block pt.fdp_target.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bt /\
  (mem_read_ops pt.fdp_inst = SOME ops \/ mem_write_ops pt.fdp_inst = SOME ops) /\
  decode_stop pt.fdp_prov pt.fdp_taint fr.hfr_fn pt.fdp_source ==>
  decode_read_at fr.hfr_fn' pt.fdp_inst pt.fdp_target
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  drule fmp_dyn_frame_pre_source_fetch >> strip_tac >>
  drule fmp_handoff_pre_reachable >> strip_tac >>
  qabbrev_tac `s = fmp_handoff_align pt.fdp_source pt.fdp_target` >>
  `s.vs_current_bb = pt.fdp_source.vs_current_bb /\
    decode_stop pt.fdp_prov pt.fdp_taint fr.hfr_fn s` by
    simp[Abbr `s`, fmp_handoff_align_def, decode_stop_gas_readings] >>
  `lookup_block s.vs_current_bb fr.hfr_fn.fn_blocks = SOME bb` by simp[] >>
  drule_all fmp_stretch_decode_abort >> strip_tac >>
  `pt.fdp_target.vs_inst_idx < LENGTH bt.bb_instructions /\
    EL pt.fdp_target.vs_inst_idx bt.bb_instructions = pt.fdp_inst` by
    gvs[get_instruction_def, AllCaseEqs()] >>
  simp[decode_read_at_def] >>
  spose_not_then assume_tac >>
  `pure_decode_run (DROP pt.fdp_target.vs_inst_idx bt.bb_instructions) pt.fdp_target` by
    fs[decode_abort_prefix_at_def] >>
  `DROP pt.fdp_target.vs_inst_idx bt.bb_instructions =
    pt.fdp_inst :: DROP (SUC pt.fdp_target.vs_inst_idx) bt.bb_instructions` by
    fs[Once DROP_CONS_EL] >>
  metis_tac[fmp_dyn_pure_decode_no_access, optionTheory.NOT_NONE_SOME]
QED

Triviality fmp_dyn_forward_lowered:
  wf_function fn /\ fn.fn_fmp_signature = NONE /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ revert_forward_pair bb p j ==>
  ?bt. lookup_block lbl fn'.fn_blocks = SOME bt /\
    revert_forward_pair bt
      (fmp_stage_tidx (fmp_stage_plan infos ctx fn)
         (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions p)
      (fmp_stage_tidx (fmp_stage_plan infos ctx fn)
         (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions j)
Proof
  strip_tac >>
  irule fmp_cover_forward_from_lowered_prefix >> simp[] >> conj_tac
  >- (rpt strip_tac >>
      qpat_assum `fmp_stage_lowered _ _ _ _ _`
        (strip_assume_tac o SRULE [fmp_stage_lowered_def, LET_THM]) >>
      `fmp_lower_function (strip_ctx_dalloca_restores ctx) sp
          (strip_dalloca_restores fn) = SOME (fn',sp')` by simp[fmp_lower_function_def] >>
      irule fmp_lowered_copy_prefix_same_after >>
      metis_tac[]) >>
  qexists_tac `runner` >> simp[]
QED

Triviality fmp_dyn_kept_revert_exempt:
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target /\
  in_revert_forward fr.hfr_fn pt.fdp_source ==>
  in_revert_forward fr.hfr_fn' pt.fdp_target
Proof
  strip_tac >> drule fmp_handoff_pre_reachable >> strip_tac >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  qpat_x_assum `in_revert_forward _ _` mp_tac >>
  simp[in_revert_forward_def, revert_forward_at_def] >>
  DISCH_THEN (qx_choose_then `bb`
    (CONJUNCTS_THEN2 assume_tac (qx_choose_then `j` assume_tac))) >>
  qpat_x_assum `fmp_focus_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [fmp_focus_rel_at_def, fmp_frame_rel_at_def, LET_THM]) >>
  fs[fmp_handoff_align_def] >>
  `!p q. revert_forward_pair bb p q ==>
        ?bt. lookup_block pt.fdp_source.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bt /\
          revert_forward_pair bt
            (fmp_stage_tidx (fmp_stage_plan fr.hfr_infos fr.hfr_context fr.hfr_fn)
              (fmp_stage_root_at fr.hfr_infos fr.hfr_context fr.hfr_fn pt.fdp_source.vs_current_bb)
              pt.fdp_source.vs_current_bb bb.bb_instructions p)
            (fmp_stage_tidx (fmp_stage_plan fr.hfr_infos fr.hfr_context fr.hfr_fn)
              (fmp_stage_root_at fr.hfr_infos fr.hfr_context fr.hfr_fn pt.fdp_source.vs_current_bb)
              pt.fdp_source.vs_current_bb bb.bb_instructions q)` by
    (rpt strip_tac >> irule fmp_dyn_forward_lowered >> simp[] >>
     qexists_tac `fr.hfr_runner` >> simp[]) >>
  `lookup_block pt.fdp_source.vs_current_bb fr.hfr_fn.fn_blocks = SOME bb` by
    metis_tac[] >>
  `~((pt.fdp_source.vs_current_bb,pt.fdp_source.vs_inst_idx) IN
      FDOM (fmp_stage_plan fr.hfr_infos fr.hfr_context fr.hfr_fn))` by
    (irule fmp_cover_interval_point >>
     metis_tac[revert_forward_pair_def, LESS_IMP_LESS_OR_EQ, LESS_EQ_REFL]) >>
  `pt.fdp_target.vs_inst_idx =
    fmp_stage_tidx (fmp_stage_plan fr.hfr_infos fr.hfr_context fr.hfr_fn)
      (fmp_stage_root_at fr.hfr_infos fr.hfr_context fr.hfr_fn pt.fdp_source.vs_current_bb)
      pt.fdp_source.vs_current_bb bb.bb_instructions pt.fdp_source.vs_inst_idx` by
    (qpat_x_assum `pt.fdp_source.vs_current_bb = pt.fdp_target.vs_current_bb`
       (fn th => SUBST_ALL_TAC (SYM th)) >> fs[]) >>
  qpat_x_assum `pt.fdp_target.vs_inst_idx = fmp_stage_tidx _ _ _ _ _` SUBST1_TAC >>
  qpat_x_assum `pt.fdp_source.vs_current_bb = pt.fdp_target.vs_current_bb`
    (SUBST_ALL_TAC o SYM)
  >- (qpat_assum `!p q. _` (qspecl_then [`pt.fdp_source.vs_inst_idx`, `j`] mp_tac) >>
      simp[] >> metis_tac[]) >>
  qpat_assum `!p q. _` (qspecl_then [`j`, `pt.fdp_source.vs_inst_idx`] mp_tac) >>
  simp[] >> metis_tac[]
QED

Triviality fmp_dyn_source_rooted_range:
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target /\
  (fr.hfr_filling = pt.fdp_prefix ++ pt.fdp_source.vs_gas_readings \/
   pt.fdp_source.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling pt.fdp_prefix /\
   EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) pt.fdp_prefix)) /\
  ~decode_stop pt.fdp_prov pt.fdp_taint fr.hfr_fn pt.fdp_source /\
  ~in_revert_forward fr.hfr_fn pt.fdp_source /\
  (if writing then mem_write_ops else mem_read_ops) pt.fdp_inst = SOME ops /\
  ops.iao_ofst = Var v /\ FLOOKUP pt.fdp_prov v = SOME (b,z) /\ len <> 0 /\
  MEM (off,len) ((if writing then source_memory_write_ranges else source_memory_read_ranges)
    pt.fdp_inst (fmp_handoff_align pt.fdp_source pt.fdp_target)) ==>
  b <= off /\ off + len <= b + z
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >> drule fmp_handoff_pre_reachable >> strip_tac >>
  qabbrev_tac `s = fmp_handoff_align pt.fdp_source pt.fdp_target` >>
  `~decode_stop pt.fdp_prov pt.fdp_taint fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s` by
    fs[Abbr `s`, fmp_handoff_align_def, decode_stop_gas_readings, in_revert_forward_def] >>
  mp_tac (Q.INST [`fr` |-> `fr`, `p` |-> `pt.fdp_prefix`, `i` |-> `pt.fdp_inst`,
    `G` |-> `pt.fdp_prov`, `tn` |-> `pt.fdp_taint`, `s` |-> `s`, `stk` |-> `stk`,
    `zs0` |-> `pt.fdp_source.vs_gas_readings`] fmp_handoff_reach_fixed) >>
  impl_tac >- (qpat_assum `fmp_handoff_frame_pre _ _ _ _ _ _ _ _ _ _ _ _`
      (mp_tac o REWRITE_RULE [fmp_handoff_frame_pre_def]) >> simp[]) >>
  disch_then (qx_choose_then `ss` strip_assume_tac) >>
  qpat_x_assum `fmp_stretch_root _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stretch_root_def]) >>
  qpat_x_assum `o2FmpLoweringHandoffDefs$fmp_stage_input _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_input_def, o1_static_inv_def]) >>
  `?lo. access_ok lo pt.fdp_prov fr.hfr_fn pt.fdp_inst
     (s with vs_gas_readings := pt.fdp_source.vs_gas_readings)` by
    (qpat_assum `!stk PG G tn fn inst s. _ ==> ptr_state_ok _ _ _ _ _ _ \/ _`
       (qspecl_then [`ss`, `fr.hfr_params`, `pt.fdp_prov`, `pt.fdp_taint`, `fr.hfr_fn`,
         `pt.fdp_inst`, `s with vs_gas_readings := pt.fdp_source.vs_gas_readings`] mp_tac) >>
     simp[decode_stop_gas_readings,ptr_state_ok_def] >> metis_tac[]) >>
  rename1 `access_ok bound pt.fdp_prov fr.hfr_fn pt.fdp_inst _` >>
  `access_ok bound pt.fdp_prov fr.hfr_fn pt.fdp_inst s` by
    (qpat_x_assum `access_ok _ _ _ _ _` mp_tac >>
     simp[NoAsms,access_ok_def,contextCodegenRelTheory.in_revert_forward_def,
          contextCodegenRelTheory.source_memory_read_ranges_def,
          codegenRelTheory.source_memory_write_ranges_def,
          contextCodegenRelTheory.memory_range_of_operands_def,
          contextCodegenRelTheory.dret_memory_read_ranges_def,
          codegenRelTheory.fixed_source_write_range_def,
          codegenRelTheory.sized_source_write_range_def]) >>
  qpat_x_assum `access_ok _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [access_ok_def]) >>
  `op_prov pt.fdp_prov ops.iao_ofst <> NONE` by simp[op_prov_def] >>
  qpat_x_assum `~in_revert_forward fr.hfr_fn s ==> _` (fn th =>
    qpat_assum `~in_revert_forward fr.hfr_fn s`
      (map_every (assume_tac o Q.SPECL [`off`, `len`]) o CONJUNCTS o MATCH_MP th)) >>
  (Cases_on `writing` >|
    [qpat_x_assum `MEM _ (source_memory_write_ranges _ _) /\ _ ==> _` mp_tac,
     qpat_x_assum `MEM _ (source_memory_read_ranges _ _) /\ _ ==> _` mp_tac]) >>
  fs[] >> strip_tac >> gvs[]
QED

Triviality fmp_dyn_kept_range_bounded:
  fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
    pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
    (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target /\
  (fr.hfr_filling = pt.fdp_prefix ++ pt.fdp_source.vs_gas_readings \/
   pt.fdp_source.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling pt.fdp_prefix /\
   EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) pt.fdp_prefix)) /\
  lookup_block pt.fdp_target.vs_current_bb fr.hfr_fn'.fn_blocks = SOME bt /\
  ~mem_check_exempt fr.hfr_fn' pt.fdp_inst pt.fdp_target /\
  (if writing then mem_write_ops else mem_read_ops) pt.fdp_inst = SOME ops /\
  ops.iao_ofst = Var v /\ FLOOKUP R.re_vars v = SOME gen /\
  len <> 0 /\
  MEM (off,len) ((if writing then source_memory_write_ranges else source_memory_read_ranges)
    pt.fdp_inst pt.fdp_target) /\ fmp_dyn_generation_map fr pt R rmap ==>
  ?c z. FLOOKUP R.re_sites gen = SOME (c,z) /\
        c <= off /\ off + len <= c + z /\ c + z <= dimword (:256)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `~decode_stop pt.fdp_prov pt.fdp_taint fr.hfr_fn pt.fdp_source /\
   ~in_revert_forward fr.hfr_fn pt.fdp_source` by
    (Cases_on `writing` >> fs[mem_check_exempt_def] >>
     metis_tac[fmp_dyn_kept_decode_exempt, fmp_dyn_kept_revert_exempt]) >>
  drule_all fmp_dyn_point_range_back >> strip_tac >>
  drule fmp_handoff_pre_reachable >> strip_tac >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  `o1_fn_shape_at ShapeO2 fr.hfr_source fr.hfr_fn` by
    fs[fmp_stretch_root_def, o1_ctx_shape_at_def, EVERY_MEM] >>
  `MEM pt.fdp_inst (fn_insts fr.hfr_fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `MEM (Var v) pt.fdp_inst.inst_operands /\ ~retpc_var fr.hfr_fn v /\
    pt.fdp_inst.inst_opcode <> SETFMP` by
    (mp_tac (Q.INST [`inst` |-> `pt.fdp_inst`, `ops` |-> `ops`]
       fmp_dyn_mem_descriptor_operand) >>
     impl_tac >-
       (qpat_assum `(if writing then mem_write_ops else mem_read_ops) _ = _` mp_tac >>
        Cases_on `writing` >>
        disch_then (assume_tac o PURE_REWRITE_RULE [COND_CLAUSES]) >>
        FIRST [disj1_tac >> first_assum ACCEPT_TAC, disj2_tac >> first_assum ACCEPT_TAC]) >>
     qpat_assum `ops.iao_ofst = Var v`
       (fn th => disch_then (strip_assume_tac o SIMP_RULE bool_ss [th, MEM, DE_MORGAN_THM])) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac
     >- (MATCH_MP_TAC (Q.INST [`inst` |-> `pt.fdp_inst`] ordinary_operand_not_retpc) >>
         qpat_assum `o1_fn_shape_at ShapeO2 fr.hfr_source fr.hfr_fn`
           (strip_assume_tac o PURE_REWRITE_RULE [o1_fn_shape_at_def, fn_shape_ok_at_def]) >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
     first_assum ACCEPT_TAC) >>
  `active_inst fr.hfr_fn pt.fdp_inst pt.fdp_source` by
    (fs[active_inst_def, fmp_handoff_align_def] >> metis_tac[]) >>
  `MEM v (fmp_dyn_live fr pt)` by metis_tac[fmp_dyn_operand_live] >>
  qpat_assum `fmp_dyn_generation_map _ _ _ _`
    (mp_tac o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE [fmp_dyn_generation_map_def]) >>
  DISCH_THEN (qspecl_then [`v`, `gen`] mp_tac) >> simp[] >>
  DISCH_THEN (qx_choosel_then [`b`, `c`, `z`] strip_assume_tac) >>
  `b <= w2n x /\ w2n x + len <= b + z` by
    (mp_tac (Q.INST [`off` |-> `w2n (x:bytes32)`] fmp_dyn_source_rooted_range) >> simp[]) >>
  `0 < z` by decide_tac >>
  drule_all fmp_dyn_point_live_value >> strip_tac >>
  drule fmp_dyn_point_sites_ok >> strip_tac >>
  `?did. FLOOKUP pt.fdp_sites (b,z) = SOME (c,did)` by metis_tac[] >>
  gvs[eval_operand_def, fmp_handoff_align_def, lookup_var_def] >>
  mp_tac (Q.INST [`sm` |-> `pt.fdp_sites`, `fmp0` |-> `w2n fr.hfr_root.vs_initial_fmp`,
    `raw0` |-> `w2n fr.hfr_raw_fmp`, `lo` |-> `pt.fdp_lo`, `raw` |-> `pt.fdp_source.vs_fmp`,
    `mask` |-> `op_taint pt.fdp_taint (Var v)`, `x` |-> `x:bytes32`,
    `y` |-> `y:bytes32`] fmp_dyn_translate_range) >> simp[]
QED

Theorem fmp_handoff_dyn_bounds:
  !fr D pt vs k a rmap gen off len.
      k < LENGTH vs /\ fmp_dyn_visit fr D pt (EL k vs) /\
      fmp_dyn_visit_map fr pt vs k a rmap /\
      (pt.fdp_target = SND (SND (SND (EL k vs))) ==> a = k) /\
      o2FmpLoweringHandoffDefs$gen_access (o2DynRootsDefs$roots_at vs k) (EL k vs) gen (off,len) /\
      ~o2FmpLoweringHandoffDefs$visit_exempt (EL k vs) ==>
      ?b z. FLOOKUP (o2DynRootsDefs$roots_at vs k).re_sites gen = SOME (b,z) /\
            b <= off /\ off + len <= b + z /\ b + z <= dimword (:256)
Proof
  rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `visit = EL k vs` >> PairCases_on `visit` >>
  qpat_assum `fmp_dyn_visit _ _ _ _`
    (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] (Q.INST
      [`R` |-> `o2DynRootsDefs$roots_at vs k`] fmp_dyn_visit_access_kept))) >>
  impl_tac >- fs[] >>
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  gvs[fmp_dyn_visit_map_def] >>
  qpat_x_assum `fmp_dyn_visit _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_dyn_visit_def]) >>
  qpat_x_assum `?bb. lookup_block _ _ = SOME bb /\ _`
    (qx_choose_then `bb` (assume_tac o CONJUNCT1)) >>
  gvs[o2FmpLoweringHandoffDefsTheory.gen_access_def, o2FmpLoweringHandoffDefsTheory.visit_exempt_def] >>
  (let val th = Q.INST [`R` |-> `o2DynRootsDefs$roots_at vs a`,
                          `bt` |-> `bb`] fmp_dyn_kept_range_bounded
   in FIRST [
     qpat_assum `mem_write_ops pt.fdp_inst = SOME ops` (fn _ => mp_tac (Q.INST [`writing` |-> `T`] th)),
     qpat_assum `mem_read_ops pt.fdp_inst = SOME ops` (fn _ => mp_tac (Q.INST [`writing` |-> `F`] th))]
   end) >> simp[]
QED
