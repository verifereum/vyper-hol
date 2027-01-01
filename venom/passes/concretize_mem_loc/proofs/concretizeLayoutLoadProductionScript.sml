Theory concretizeLayoutLoadProduction
Ancestors concretizePtrRow
  o2ConcretizeSharedPilotScratch[qualified]
  concretizeLayoutCutSafe concretizeLayoutAccessGeometry frameRelocationWriteCoverage
  concretizeLayoutPointerRanges frameRelocationBinding
  frameRelocationLoadSteps frameRelocationLocal frameJointDemand frameJointTaint
  frameRelocationMemoryAccess frameRelocationMemoryOpaque
  frameRelocationCleanOperands frameJointTrace frameJointTransition frameOriginReachable
  frameOriginHistory memLocDefs finiteByteDemand venomExecSemantics
  frameResolvedTrace frameActivationLookup frameActivationLifetime
  o1PassContract ptrDiscipline unitMemInv contextCodegenRel finite_map list pred_set words


Theorem concretize_word_load_execution_clean_lanes_headroom_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
    concretize_view_mems_kept view C' /\ o1_ctx_shape_at ShapeO2 C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\
  EVERY wf_function C.ctx_functions /\
  vs0.vs_allocas = FEMPTY /\ layout_cut_safe_of fn_concretize_ptr_ok D lo ncut vs0 C q /\
  joint_trace vs0 C q0 es qs q /\ c < LENGTH es /\
  EL c (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
  EL c es = SOME (OriginOrdinary fuel post) /\
  resolved_config_ok (JointConfig stk PG G tn fn inst s oms om hs h)
    (birth::ids) ((rp,rv)::anns) /\
  (~ctx_has_dalloca C ==> resolved_complete (EL c (q0::qs)) ((rp,rv)::anns)) /\
  lifetime_ok n (birth::ids) (JointConfig stk PG G tn fn inst s oms om hs h) /\
  ~joint_read_exempt (EL c (q0::qs)) /\
  o1_fn_shape_at ShapeO2 C fn /\ fn_concretize_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  s.vs_labels = t.vs_labels /\
  local_rel (\u. F)
    (guarded_ptr (retpc_var fn)
      (activation_lookup (0:num) (concretize_positions C')
        (birth::ids) (fn::MAP (\f. f.cf_fn) stk)) rv)
    (guarded_bytes (retpc_var fn) rv tn)
    (joint_relocation_demand lo (concretize_positions C') q0 es qs c) Obs s t /\
  MEM inst.inst_opcode [MLOAD;ILOAD] /\ inst.inst_operands = [opd] /\
  inst.inst_outputs = [v] /\ eval_operand opd s = SOME dst ==>
  ?dstT tpost. eval_operand opd t = SOME dstT /\
    step_inst_base inst t = OK tpost /\
    tpost = update_var v (mload (w2n dstT) t) t /\
    post = update_var v (mload (w2n dst) s) s /\
    (!i. i < 32 /\ w2n dst+i NOTIN tn.t_mem ==>
      joint_relocation_demand lo (concretize_positions C') q0 es qs c
        (w2n dst+i) (w2n dstT+i))
Proof
  strip_tac >> imp_res_tac layout_cut_safe_implies_of >>
  drule_all joint_trace_edge_at >> strip_tac >> gvs[] >>
  `frame_reachable F vs0 C stk PG G tn fn inst s` by
    (fs[joint_config_reachable_def] >>
     metis_tac[joint_origin_history_erasure, origin_frame_erasure]) >>
  `access_ok lo G fn inst s /\ taint_ok fn tn inst s` by
    (`~decode_stop G tn fn s` by
       fs[joint_read_exempt_def] >>
     `source_memory_read_ranges inst s <> []` by
       fs[MEM, source_memory_read_ranges_def, mem_read_ops_def] >>
     drule frame_reachable_access_while >> simp[] >> strip_tac >>
     metis_tac[layout_cut_safe_ptr_edge]) >>
  `~in_revert_forward fn s` by fs[joint_read_exempt_def] >>
  `post = update_var v (mload (w2n dst) s) s` by
    (fs[MEM] >> qpat_x_assum `joint_transition _ _ _ _` mp_tac >>
     simp[joint_transition_ordinary, step_inst_def, step_inst_base_def, exec_read1_def] >>
     metis_tac[]) >>
  `?dstT. eval_operand opd t = SOME dstT /\
    (((w2n dst+32 <= lo \/ dyn_floor C s <= w2n dst) /\ w2n dstT = w2n dst) \/
     (?d owner aid b sz.
       activation_cache (JointConfig stk PG G tn fn inst s oms om hs h)
         d owner aid (b,sz) /\ lo <= b /\ b <= w2n dst /\
       w2n dst+32 <= b+sz /\
       w2n dstT = concretize_positions C' owner aid + (w2n dst-b)))` by
    (irule concretize_memory_access_geometry_headroom_static >> simp[] >>
     conj_tac
     >- (qexists_tac `<| iao_ofst := opd; iao_size := SOME (Lit 32w);
                    iao_max_size := SOME (Lit 32w) |>` >>
     fs[MEM] >> simp[source_memory_read_ranges_def, mem_read_ops_def]) >>
     conj_tac >- metis_tac[] >>
     conj_tac >- metis_tac[] >>
     goal_assum (drule_at (Pat `local_rel _ _ _ _ _ _ _`)) >>
     goal_assum (drule_at (Pat `joint_trace _ _ _ _ _ _`)) >>
     simp[] >> metis_tac[]) >>
  (all_tac >>
  `!i. i < 32 ==> relocation_pair lo (concretize_positions C')
      (EL c (q0::qs)) (w2n dst+i) (w2n dstT+i)` by
    (rpt strip_tac >> `c <= LENGTH es` by decide_tac >>
     irule (Q.INST [`len:num` |-> `32`] access_geometry_relocation_pairs) >> metis_tac[]) >>
  qexists_tac `dstT` >> simp[step_inst_base_def, exec_read1_def] >>
  rpt strip_tac >> irule joint_relocation_demand_current >> simp[] >>
  conj_tac
  >- (fs[MEM] >> simp[joint_observed_read_def, joint_reads_def, joint_mem_taint_def,
           source_memory_read_ranges_def, range_bytes_def] >> gvs[]) >>
  qpat_x_assum `!i. i < 32 ==> relocation_pair _ _ _ _ _`
    (qspec_then `i` mp_tac) >> simp[arithmeticTheory.ADD_COMM])
QED

Theorem concretize_word_load_execution_clean_lanes:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ o1_run_state_ok vs0 /\
  EVERY wf_function C.ctx_functions /\
  vs0.vs_allocas = FEMPTY /\ layout_cut_safe D lo ncut vs0 C q /\
  joint_trace vs0 C q0 es qs q /\ c < LENGTH es /\
  EL c (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
  EL c es = SOME (OriginOrdinary fuel post) /\
  resolved_config_ok (JointConfig stk PG G tn fn inst s oms om hs h)
    (birth::ids) ((rp,rv)::anns) /\
  (~ctx_has_dalloca C ==> resolved_complete (EL c (q0::qs)) ((rp,rv)::anns)) /\
  lifetime_ok n (birth::ids) (JointConfig stk PG G tn fn inst s oms om hs h) /\
  ~joint_read_exempt (EL c (q0::qs)) /\
  o1_fn_shape C fn /\ fn_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  s.vs_labels = t.vs_labels /\
  local_rel (\u. F)
    (guarded_ptr (retpc_var fn)
      (activation_lookup (0:num) (concretize_positions C')
        (birth::ids) (fn::MAP (\f. f.cf_fn) stk)) rv)
    (guarded_bytes (retpc_var fn) rv tn)
    (joint_relocation_demand lo (concretize_positions C') q0 es qs c) Obs s t /\
  MEM inst.inst_opcode [MLOAD;ILOAD] /\ inst.inst_operands = [opd] /\
  inst.inst_outputs = [v] /\ eval_operand opd s = SOME dst ==>
  ?dstT tpost. eval_operand opd t = SOME dstT /\
    step_inst_base inst t = OK tpost /\
    tpost = update_var v (mload (w2n dstT) t) t /\
    post = update_var v (mload (w2n dst) s) s /\
    (!i. i < 32 /\ w2n dst+i NOTIN tn.t_mem ==>
      joint_relocation_demand lo (concretize_positions C') q0 es qs c
        (w2n dst+i) (w2n dstT+i))
Proof
  rpt gen_tac >> mp_tac (PURE_REWRITE_RULE
    [concretizeAnalysisMetadataScheduleTheory.concretize_o1_walk_view_mems_kept, AND_CLAUSES]
    (Q.INST [`view` |-> `o1_walk_view rpolicy 2`] (SPEC_ALL concretize_word_load_execution_clean_lanes_headroom_static))) >>
  pure_rewrite_tac[o1PassContractTheory.o1_run_state_ok_def] >>
  mp_tac o2ConcretizeSharedPilotScratchTheory.o1_ctx_shape_implies_o2 >>
  mp_tac o2ConcretizeSharedPilotScratchTheory.o1_fn_shape_implies_o2 >>
  mp_tac (Q.INST [`n` |-> `ncut`] layout_cut_safe_implies_of) >>
  mp_tac fn_ptr_ok_concretize_ptr_ok >>
  tautLib.TAUT_TAC
QED

Theorem concretize_word_load_demand_execution_headroom_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
    concretize_view_mems_kept view C' /\ o1_ctx_shape_at ShapeO2 C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\
  EVERY wf_function C.ctx_functions /\
  vs0.vs_allocas = FEMPTY /\ layout_cut_safe_of fn_concretize_ptr_ok D lo ncut vs0 C q /\
  joint_trace vs0 C q0 es qs q /\ c < LENGTH es /\
  EL c (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
  EL c es = SOME (OriginOrdinary fuel post) /\
  resolved_config_ok (JointConfig stk PG G tn fn inst s oms om hs h)
    (birth::ids) ((rp,rv)::anns) /\
  (~ctx_has_dalloca C ==> resolved_complete (EL c (q0::qs)) ((rp,rv)::anns)) /\
  lifetime_ok n (birth::ids) (JointConfig stk PG G tn fn inst s oms om hs h) /\
  ~joint_read_exempt (EL c (q0::qs)) /\
  o1_fn_shape_at ShapeO2 C fn /\ fn_concretize_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  s.vs_labels = t.vs_labels /\
  local_rel (\u. F)
    (guarded_ptr (retpc_var fn)
      (activation_lookup (0:num) (concretize_positions C')
        (birth::ids) (fn::MAP (\f. f.cf_fn) stk)) rv)
    (guarded_bytes (retpc_var fn) rv tn)
    (joint_relocation_demand lo (concretize_positions C') q0 es qs c) Obs s t /\
  MEM inst.inst_opcode [MLOAD;ILOAD] /\ inst.inst_operands = [opd] /\
  inst.inst_outputs = [v] /\ eval_operand opd s = SOME dst ==>
  ?dstT tpost. eval_operand opd t = SOME dstT /\
    step_inst_base inst t = OK tpost /\
    tpost = update_var v (mload (w2n dstT) t) t /\
    post = update_var v (mload (w2n dst) s) s /\
    word_agree_except {i | i < 32 /\ w2n dst+i IN tn.t_mem}
      (mload (w2n dst) s) (mload (w2n dstT) t)
Proof
  strip_tac >> drule_all concretize_word_load_execution_clean_lanes_headroom_static >> strip_tac >>
  qexistsl_tac [`dstT`, `tpost`] >> asm_rewrite_tac[] >>
  drule_then assume_tac local_rel_demand >>
  irule demand_agree_mload >>
  goal_assum (drule_at (Pat `demand_agree _ _ _`)) >>
  simp[] >> metis_tac[arithmeticTheory.ADD_COMM]
QED

Theorem concretize_word_load_demand_execution:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ o1_run_state_ok vs0 /\
  EVERY wf_function C.ctx_functions /\
  vs0.vs_allocas = FEMPTY /\ layout_cut_safe D lo ncut vs0 C q /\
  joint_trace vs0 C q0 es qs q /\ c < LENGTH es /\
  EL c (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
  EL c es = SOME (OriginOrdinary fuel post) /\
  resolved_config_ok (JointConfig stk PG G tn fn inst s oms om hs h)
    (birth::ids) ((rp,rv)::anns) /\
  (~ctx_has_dalloca C ==> resolved_complete (EL c (q0::qs)) ((rp,rv)::anns)) /\
  lifetime_ok n (birth::ids) (JointConfig stk PG G tn fn inst s oms om hs h) /\
  ~joint_read_exempt (EL c (q0::qs)) /\
  o1_fn_shape C fn /\ fn_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  s.vs_labels = t.vs_labels /\
  local_rel (\u. F)
    (guarded_ptr (retpc_var fn)
      (activation_lookup (0:num) (concretize_positions C')
        (birth::ids) (fn::MAP (\f. f.cf_fn) stk)) rv)
    (guarded_bytes (retpc_var fn) rv tn)
    (joint_relocation_demand lo (concretize_positions C') q0 es qs c) Obs s t /\
  MEM inst.inst_opcode [MLOAD;ILOAD] /\ inst.inst_operands = [opd] /\
  inst.inst_outputs = [v] /\ eval_operand opd s = SOME dst ==>
  ?dstT tpost. eval_operand opd t = SOME dstT /\
    step_inst_base inst t = OK tpost /\
    tpost = update_var v (mload (w2n dstT) t) t /\
    post = update_var v (mload (w2n dst) s) s /\
    word_agree_except {i | i < 32 /\ w2n dst+i IN tn.t_mem}
      (mload (w2n dst) s) (mload (w2n dstT) t)
Proof
  rpt gen_tac >> mp_tac (PURE_REWRITE_RULE
    [concretizeAnalysisMetadataScheduleTheory.concretize_o1_walk_view_mems_kept, AND_CLAUSES]
    (Q.INST [`view` |-> `o1_walk_view rpolicy 2`] (SPEC_ALL concretize_word_load_demand_execution_headroom_static))) >>
  pure_rewrite_tac[o1PassContractTheory.o1_run_state_ok_def] >>
  mp_tac o2ConcretizeSharedPilotScratchTheory.o1_ctx_shape_implies_o2 >>
  mp_tac o2ConcretizeSharedPilotScratchTheory.o1_fn_shape_implies_o2 >>
  mp_tac (Q.INST [`n` |-> `ncut`] layout_cut_safe_implies_of) >>
  mp_tac fn_ptr_ok_concretize_ptr_ok >>
  tautLib.TAUT_TAC
QED

(* Compatibility interfaces: the memory-word proof above is shared with ILOAD. *)
Theorem concretize_mload_execution_clean_lanes:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ o1_run_state_ok vs0 /\
  EVERY wf_function C.ctx_functions /\ mem_inv raw_mem_ok C vs0 /\
  vs0.vs_allocas = FEMPTY /\ layout_cut_safe D lo ncut vs0 C q /\
  joint_trace vs0 C q0 es qs q /\ c < LENGTH es /\
  EL c (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
  EL c es = SOME (OriginOrdinary fuel post) /\
  resolved_config_ok (JointConfig stk PG G tn fn inst s oms om hs h)
    (birth::ids) ((rp,rv)::anns) /\
  (~ctx_has_dalloca C ==> resolved_complete (EL c (q0::qs)) ((rp,rv)::anns)) /\
  lifetime_ok n (birth::ids) (JointConfig stk PG G tn fn inst s oms om hs h) /\
  ~joint_read_exempt (EL c (q0::qs)) /\
  o1_fn_shape C fn /\ fn_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  s.vs_labels = t.vs_labels /\
  local_rel (\u. F)
    (guarded_ptr (retpc_var fn)
      (activation_lookup (0:num) (concretize_positions C')
        (birth::ids) (fn::MAP (\f. f.cf_fn) stk)) rv)
    (guarded_bytes (retpc_var fn) rv tn)
    (joint_relocation_demand lo (concretize_positions C') q0 es qs c) Obs s t /\
  inst.inst_opcode = MLOAD /\ inst.inst_operands = [opd] /\
  inst.inst_outputs = [v] /\ eval_operand opd s = SOME dst ==>
  ?dstT tpost. eval_operand opd t = SOME dstT /\
    step_inst_base inst t = OK tpost /\
    tpost = update_var v (mload (w2n dstT) t) t /\
    post = update_var v (mload (w2n dst) s) s /\
    (!i. i < 32 /\ w2n dst+i NOTIN tn.t_mem ==>
      joint_relocation_demand lo (concretize_positions C') q0 es qs c
        (w2n dst+i) (w2n dstT+i))
Proof
  strip_tac >> irule concretize_word_load_execution_clean_lanes >> simp[] >>
  goal_assum (drule_at (Pat `local_rel _ _ _ _ _ _ _`)) >> metis_tac[]
QED

Theorem concretize_mload_demand_execution:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\ o1_ctx_shape C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  ctx_inst_ids_distinct C /\ o1_run_state_ok vs0 /\
  EVERY wf_function C.ctx_functions /\ mem_inv raw_mem_ok C vs0 /\
  vs0.vs_allocas = FEMPTY /\ layout_cut_safe D lo ncut vs0 C q /\
  joint_trace vs0 C q0 es qs q /\ c < LENGTH es /\
  EL c (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
  EL c es = SOME (OriginOrdinary fuel post) /\
  resolved_config_ok (JointConfig stk PG G tn fn inst s oms om hs h)
    (birth::ids) ((rp,rv)::anns) /\
  (~ctx_has_dalloca C ==> resolved_complete (EL c (q0::qs)) ((rp,rv)::anns)) /\
  lifetime_ok n (birth::ids) (JointConfig stk PG G tn fn inst s oms om hs h) /\
  ~joint_read_exempt (EL c (q0::qs)) /\
  o1_fn_shape C fn /\ fn_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  s.vs_labels = t.vs_labels /\
  local_rel (\u. F)
    (guarded_ptr (retpc_var fn)
      (activation_lookup (0:num) (concretize_positions C')
        (birth::ids) (fn::MAP (\f. f.cf_fn) stk)) rv)
    (guarded_bytes (retpc_var fn) rv tn)
    (joint_relocation_demand lo (concretize_positions C') q0 es qs c) Obs s t /\
  inst.inst_opcode = MLOAD /\ inst.inst_operands = [opd] /\
  inst.inst_outputs = [v] /\ eval_operand opd s = SOME dst ==>
  ?dstT tpost. eval_operand opd t = SOME dstT /\
    step_inst_base inst t = OK tpost /\
    tpost = update_var v (mload (w2n dstT) t) t /\
    post = update_var v (mload (w2n dst) s) s /\
    word_agree_except {i | i < 32 /\ w2n dst+i IN tn.t_mem}
      (mload (w2n dst) s) (mload (w2n dstT) t)
Proof
  strip_tac >> irule concretize_word_load_demand_execution >> simp[] >>
  goal_assum (drule_at (Pat `local_rel _ _ _ _ _ _ _`)) >> metis_tac[]
QED
