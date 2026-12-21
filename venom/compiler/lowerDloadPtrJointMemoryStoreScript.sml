Theory lowerDloadPtrJointMemoryStore
Ancestors lowerDloadPtrBlockEntry lowerDloadPtrByteStore lowerDloadPtrMemoryStore
  lowerDloadPtrTaintBounds lowerDloadPtrMCopy lowerDloadPtrCall lowerDloadPtrNormalNext
  lowerDloadPtrJointInterior lowerDloadPtrOrdinary lowerDloadPtrJointNext
  lowerDloadPtrAggregate lowerDloadPtrPhase lowerDloadPtrRel lowerDloadPtrStatic
  lowerDloadDefs o1ContractLowerDload o1PassContract lowerDloadPtrRawReachable memSafeRun
  ptrDiscipline unitShapeDefs codegenRel venomExecSemantics venomState
  venomInst venomWf venomExecProps contextCodegenRel list rich_list pred_set finite_map

Theorem dload_mstore8_step_fields:
  i.inst_opcode = MSTORE8 /\ step_inst fuel C i s = OK s' ==>
  s'.vs_allocas = s.vs_allocas /\ s'.vs_alloca_next = s.vs_alloca_next /\
  s'.vs_call_ctx = s.vs_call_ctx /\
  s'.vs_current_bb = s.vs_current_bb /\ s'.vs_prev_bb = s.vs_prev_bb /\
  s'.vs_inst_idx = s.vs_inst_idx
Proof
  strip_tac >>
  gvs[step_inst_non_invoke, step_inst_base_def, exec_write2_def,
    AllCaseEqs(), mstore8_def]
QED

val dload_joint_tracked_mstore8_next_header = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view C C' /\
  dead_wf D /\ o1_ctx_shape C /\ o1_run_state_ok vs /\
  o1_src_inv D C vs /\ callee_first names C.ctx_functions /\
  fixed_region_reserved lo C /\ ptr_discipline F lo C vs /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  (?cs PG G tn f i s q emitted n pfuel t0 H0 un0 fs.
    frame_reachable F vs C cs PG G tn f i s /\
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s) vs C cs PG G tn f i s /\
    ~decode_stop G tn f s /\
    dload_boundary_core fl lo fs
      (set (fn_ir_vars f) DIFF {v | retpc_var f v})
      (MAP (\c. set (fn_ir_vars c.cf_fn) DIFF {v | retpc_var c.cf_fn v}) cs)
      PG PH G H0 tn un0 s t0 cs ds /\
    dload_control_match q f g s t0 i emitted 0 /\
    dload_prefix_match pfuel C' PH emitted n t0 H0 un0 t H un /\
    dload_control_match q f g s t i emitted n /\ j = EL n emitted /\
    i.inst_opcode = MSTORE8 /\
    (!v. v IN set (fn_ir_vars f) ==>
      (lookup_var v s = NONE <=> lookup_var v t0 = NONE)) /\
    FDOM G SUBSET fn_pv P f /\
    (!k b sz. k < LENGTH PG /\ EL k PG = SOME (b,sz) ==> k IN P f.fn_name) /\
    (!c. MEM c cs ==> FDOM c.cf_prov SUBSET fn_pv P c.cf_fn) /\
    (!c k b sz. MEM c cs /\ k < LENGTH c.cf_params /\
      EL k c.cf_params = SOME (b,sz) ==> k IN P c.cf_fn.fn_name) /\
    LENGTH fs = SUC (LENGTH cs) /\ LENGTH cs = LENGTH ds /\
    (!k. k < LENGTH fs ==>
      (EL k fs).dr_scratch =
        FDOM (EL k (t0::MAP (\d. d.cf_state) ds)).vs_allocas DIFF
        {id | ?ci. MEM ci (fn_insts (EL k (f::MAP (\c. c.cf_fn) cs))) /\
                   ci.inst_id = id}) /\
    ir_supply_covers_fn q f /\
    (?q'. lower_dload_function_supply q f = (g,q')) /\
    (!k. k < LENGTH cs ==>
      let c = EL k cs; d = EL k ds in
      dload_live_layout lo c.cf_state.vs_alloca_next d.cf_state.vs_alloca_next
        (DROP (SUC k) fs) /\
      dload_equal_environment c.cf_state d.cf_state /\
      c.cf_state.vs_call_ctx.cc_address = s.vs_call_ctx.cc_address /\
      c.cf_inst = d.cf_inst /\
      (!a. a IN set (fn_ir_vars c.cf_fn) ==>
        (lookup_var a c.cf_state = NONE <=> lookup_var a d.cf_state = NONE)) /\
      (?qc. ir_supply_covers_fn qc c.cf_fn /\
        (?qc'. lower_dload_function_supply qc c.cf_fn = (d.cf_fn,qc')) /\
        dload_control_match qc c.cf_fn d.cf_fn c.cf_state d.cf_state
          c.cf_inst [c.cf_inst] 0))) /\
  active_inst g j t /\ ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel C' j t = OK t1 /\
  active_inst g next (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  ?cs PG G tn f i s q emitted n pfuel t0 H0 un0 fs.
    frame_reachable F vs C cs PG G tn f i s /\
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s) vs C cs PG G tn f i s /\
    dload_boundary_core fl lo fs
      (set (fn_ir_vars f) DIFF {v | retpc_var f v})
      (MAP (\c. set (fn_ir_vars c.cf_fn) DIFF {v | retpc_var c.cf_fn v}) cs)
      PG PH G H0 tn un0 s t0 cs ds /\
    dload_control_match q f g s t0 i emitted 0 /\
    dload_prefix_match pfuel C' PH emitted n t0 H0 un0
      (t1 with vs_inst_idx := SUC t.vs_inst_idx)
      (step_prov PH H j t1) (step_taint j t t1 un) /\
    dload_control_match q f g s (t1 with vs_inst_idx := SUC t.vs_inst_idx)
      i emitted n /\ next = EL n emitted /\
    (!v. v IN set (fn_ir_vars f) ==>
      (lookup_var v s = NONE <=> lookup_var v t0 = NONE)) /\
    FDOM G SUBSET fn_pv P f /\
    (!k b sz. k < LENGTH PG /\ EL k PG = SOME (b,sz) ==> k IN P f.fn_name) /\
    (!c. MEM c cs ==> FDOM c.cf_prov SUBSET fn_pv P c.cf_fn) /\
    (!c k b sz. MEM c cs /\ k < LENGTH c.cf_params /\
      EL k c.cf_params = SOME (b,sz) ==> k IN P c.cf_fn.fn_name) /\
    LENGTH fs = SUC (LENGTH cs) /\ LENGTH cs = LENGTH ds /\
    (!k. k < LENGTH fs ==>
      (EL k fs).dr_scratch =
        FDOM (EL k (t0::MAP (\d. d.cf_state) ds)).vs_allocas DIFF
        {id | ?ci. MEM ci (fn_insts (EL k (f::MAP (\c. c.cf_fn) cs))) /\
                   ci.inst_id = id}) /\
    ir_supply_covers_fn q f /\
    (?q'. lower_dload_function_supply q f = (g,q')) /\
    (!k. k < LENGTH cs ==>
      let c = EL k cs; d = EL k ds in
      dload_live_layout lo c.cf_state.vs_alloca_next d.cf_state.vs_alloca_next
        (DROP (SUC k) fs) /\
      dload_equal_environment c.cf_state d.cf_state /\
      c.cf_state.vs_call_ctx.cc_address = s.vs_call_ctx.cc_address /\
      c.cf_inst = d.cf_inst /\
      (!a. a IN set (fn_ir_vars c.cf_fn) ==>
        (lookup_var a c.cf_state = NONE <=> lookup_var a d.cf_state = NONE)) /\
      (?qc. ir_supply_covers_fn qc c.cf_fn /\
        (?qc'. lower_dload_function_supply qc c.cf_fn = (d.cf_fn,qc')) /\
        dload_control_match qc c.cf_fn d.cf_fn c.cf_state d.cf_state
          c.cf_inst [c.cf_inst] 0))``;

Theorem dload_joint_tracked_mstore8_next_static:
  ^(rhs (concl (DEPTH_CONV (REWR_CONV LET_THM THENC BETA_CONV)
    (rhs (concl (DEPTH_CONV BETA_CONV
    (subst [``o1_run_state_ok`` |->
      ``\s:venom_state. o1_initial_state_ok s /\
        s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s``]
      dload_joint_tracked_mstore8_next_header)))))))
Proof
  strip_tac >>
  `emitted = [i] /\ n = 0 /\ j = i` by
    (drule dload_control_match_expansion >> strip_tac >>
     qpat_x_assum `lower_dload_inst_supply _ _ = _` mp_tac >>
     simp[lower_dload_inst_supply_def] >> rpt strip_tac >> gnvs[] >>
     `n = 0` by decide_tac >> gvs[]) >>
  gnvs[dload_prefix_zero] >>
  `MEM i (fn_insts f)` by
    (qpat_x_assum `dload_control_match _ _ _ _ _ _ _ _` mp_tac >>
     simp[dload_control_match_def, active_inst_def, fn_insts_def,
       fn_insts_blocks_MEM] >> metis_tac[EL_MEM]) >>
  `MEM f C.ctx_functions` by
    (drule frame_reachable_raw_certificate >> simp[] >> strip_tac >> simp[]) >>
  `o1_fn_shape C f` by
    (qpat_x_assum `o1_ctx_shape C` mp_tac >>
     simp[o1_ctx_shape_def, EVERY_MEM] >> metis_tac[]) >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) g.fn_blocks)` by
    (drule lower_dload_function_supply_labels >>
     fs[o1_fn_shape_def, fn_shape_ok_def, wf_function_def, fn_labels_def]) >>
  `?s1. step_inst fuel C i s = OK s1 /\
    (!v. v IN set (fn_ir_vars f) ==>
      (lookup_var v (s1 with vs_inst_idx := SUC s.vs_inst_idx) = NONE <=>
       lookup_var v (t1 with vs_inst_idx := SUC t0.vs_inst_idx) = NONE)) /\
    dload_boundary_core fl lo fs
      (set (fn_ir_vars f) DIFF {v | retpc_var f v})
      (MAP (\c. set (fn_ir_vars c.cf_fn) DIFF {v | retpc_var c.cf_fn v}) cs)
      PG PH (step_prov PG G i s1) (step_prov PH H0 i t1)
      (step_taint i s s1 tn) (step_taint i t0 t1 un0)
      (s1 with vs_inst_idx := SUC s.vs_inst_idx)
      (t1 with vs_inst_idx := SUC t0.vs_inst_idx) cs ds /\
    s1.vs_call_ctx = s.vs_call_ctx /\ t1.vs_allocas = t0.vs_allocas` by
    suspend "semantic" >>
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE` by simp[] >>
  drule_all dload_mstore8_step_fields >> strip_tac >>
  qpat_assum `step_inst fuel C' i t0 = OK t1`
    (mp_then Any mp_tac dload_mstore8_step_fields) >> simp[] >> strip_tac >>
  drule_all dload_singleton_reachable_next_fields >> strip_tac >>
  qpat_x_assum `_ /\ _ ==> frame_reachable_while F _ _ _ _ _ _ _ _ _ _` mp_tac >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qpat_x_assum `dload_boundary_core _ _ _ _ _ _ _ G _ _ _ _ _ _ _` kall_tac >>
  drule_at (Pat `dload_boundary_core`) dload_normal_unchanged_successor >>
  disch_then (drule_at (Pat `frame_reachable F`)) >>
  disch_then (drule_at (Pat `frame_reachable_while F`)) >>
  disch_then (drule_at (Pat `dload_control_match`)) >>
  disch_then (qspecl_then [`t0`,`s`,`next`,`P`,`C'`] mp_tac) >>
  simp[EVERY_MEM, EL] >>
  (impl_tac >- fs[EVERY_MEM]) >> simp[]
QED

Resume dload_joint_tracked_mstore8_next_static[semantic]:
  rpt strip_tac >>
  `fn_ptr_ok P f` by
    (qpat_x_assum `EVERY (fn_ptr_ok P) _` mp_tac >> simp[EVERY_MEM]) >>
  `access_ok lo G f i s /\ taint_ok f tn i s` by
    (`active_inst f i s` by metis_tac[dload_control_match_boundary] >>
     `~(pure_decode_opcode i.inst_opcode \/
        MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT])` by
       fs[decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def] >>
     drule_all decodeStopReachTheory.frame_reachable_nonwindow_ptr_state_ok >>
     simp[]) >>
  `s.vs_labels = t0.vs_labels` by
    (drule dload_boundary_environment >> metis_tac[dload_equal_environment_code]) >>
  `opaque_use_ok f` by gvs[o1_fn_shape_def, fn_shape_ok_def] >>
  `!v. MEM (Var v) i.inst_operands ==>
    v IN (set (fn_ir_vars f) DIFF {v | retpc_var f v})` by
    (rpt strip_tac >> simp[] >> conj_tac
     >- (irule fn_ir_vars_operand >> qexists `i` >> simp[]) >>
     strip_tac >> drule_all opaque_use_ok_retpc_use >>
     gvs[retpc_use_ok_def]) >>
  `!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars f)` by
    metis_tac[fn_ir_vars_operand] >>
  `~in_revert_forward f s` by
    (`active_inst f i s` by fs[dload_control_match_def] >>
     qpat_x_assum `active_inst f i s` mp_tac >>
     simp[active_inst_def, in_revert_forward_def] >>
     rpt strip_tac >> gvs[] >>
     `ALL_DISTINCT (MAP (\bb. bb.bb_label) f.fn_blocks)` by
       fs[o1_fn_shape_def, fn_shape_ok_def, wf_function_def, fn_labels_def] >>
     `lookup_block s.vs_current_bb f.fn_blocks = SOME bb` by
       (irule MEM_lookup_block >> simp[]) >> gvs[] >>
     `get_instruction bb s.vs_inst_idx = SOME (EL s.vs_inst_idx bb.bb_instructions)` by
       simp[get_instruction_def] >>
     drule_all revert_forward_at_opcode >> simp[]) >>
  `i.inst_outputs = []` by suspend "outputs" >>
  drule_at (Pat `dload_boundary_core`) dload_boundary_core_mstore8 >>
  disch_then (drule_at (Pat `step_inst`)) >>
  disch_then (drule_at (Pat `fn_ptr_ok`)) >>
  disch_then (qspecl_then [`set (fn_ir_vars f)`,`C`] mp_tac) >>
  simp[] >> strip_tac >>
  `s'.vs_call_ctx = s.vs_call_ctx` by
    (drule_all dload_mstore8_step_fields >> simp[]) >>
  `t1.vs_allocas = t0.vs_allocas` by
    (qpat_assum `step_inst fuel C' i t0 = OK t1`
       (mp_then Any mp_tac dload_mstore8_step_fields) >> simp[]) >>
  qexists `s'` >> simp[lookup_var_def] >>
  conj_tac >- gvs[lookup_var_def] >>
  qpat_assum `dload_boundary_core _ _ _ _ _ _ _ _ _ _ _ s' t1 _ _`
    (mp_then Any mp_tac dload_boundary_core_index_update) >> simp[]
QED

Resume dload_joint_tracked_mstore8_next_static[outputs]:
  rpt strip_tac >>
  `fn_inst_wf f` by fs[o1_fn_shape_def] >>
  `inst_wf i` by
    (gvs[fn_inst_wf_def, fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
  gvs[inst_wf_def]
QED

Finalise dload_joint_tracked_mstore8_next_static

Theorem dload_mstore_step_fields:
  MEM i.inst_opcode [MSTORE; ISTORE] /\ step_inst fuel C i s = OK s' ==>
  s'.vs_allocas = s.vs_allocas /\ s'.vs_alloca_next = s.vs_alloca_next /\
  s'.vs_call_ctx = s.vs_call_ctx /\
  s'.vs_current_bb = s.vs_current_bb /\ s'.vs_prev_bb = s.vs_prev_bb /\
  s'.vs_inst_idx = s.vs_inst_idx
Proof
  strip_tac >>
  gvs[step_inst_non_invoke, step_inst_base_def, exec_write2_def,
    AllCaseEqs(), istore_def, mstore_def]
QED

val dload_joint_tracked_mstore_next_header = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view C C' /\
  dead_wf D /\ o1_ctx_shape C /\ o1_run_state_ok vs /\
  o1_src_inv D C vs /\ callee_first names C.ctx_functions /\
  fixed_region_reserved lo C /\ ptr_discipline F lo C vs /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  (?cs PG G tn f i s q emitted n pfuel t0 H0 un0 fs.
    frame_reachable F vs C cs PG G tn f i s /\
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s) vs C cs PG G tn f i s /\
    ~decode_stop G tn f s /\
    dload_boundary_core fl lo fs
      (set (fn_ir_vars f) DIFF {v | retpc_var f v})
      (MAP (\c. set (fn_ir_vars c.cf_fn) DIFF {v | retpc_var c.cf_fn v}) cs)
      PG PH G H0 tn un0 s t0 cs ds /\
    dload_control_match q f g s t0 i emitted 0 /\
    dload_prefix_match pfuel C' PH emitted n t0 H0 un0 t H un /\
    dload_control_match q f g s t i emitted n /\ j = EL n emitted /\
    MEM i.inst_opcode [MSTORE; ISTORE] /\
    (!v. v IN set (fn_ir_vars f) ==>
      (lookup_var v s = NONE <=> lookup_var v t0 = NONE)) /\
    FDOM G SUBSET fn_pv P f /\
    (!k b sz. k < LENGTH PG /\ EL k PG = SOME (b,sz) ==> k IN P f.fn_name) /\
    (!c. MEM c cs ==> FDOM c.cf_prov SUBSET fn_pv P c.cf_fn) /\
    (!c k b sz. MEM c cs /\ k < LENGTH c.cf_params /\
      EL k c.cf_params = SOME (b,sz) ==> k IN P c.cf_fn.fn_name) /\
    LENGTH fs = SUC (LENGTH cs) /\ LENGTH cs = LENGTH ds /\
    (!k. k < LENGTH fs ==>
      (EL k fs).dr_scratch =
        FDOM (EL k (t0::MAP (\d. d.cf_state) ds)).vs_allocas DIFF
        {id | ?ci. MEM ci (fn_insts (EL k (f::MAP (\c. c.cf_fn) cs))) /\
                   ci.inst_id = id}) /\
    ir_supply_covers_fn q f /\
    (?q'. lower_dload_function_supply q f = (g,q')) /\
    (!k. k < LENGTH cs ==>
      let c = EL k cs; d = EL k ds in
      dload_live_layout lo c.cf_state.vs_alloca_next d.cf_state.vs_alloca_next
        (DROP (SUC k) fs) /\
      dload_equal_environment c.cf_state d.cf_state /\
      c.cf_state.vs_call_ctx.cc_address = s.vs_call_ctx.cc_address /\
      c.cf_inst = d.cf_inst /\
      (!a. a IN set (fn_ir_vars c.cf_fn) ==>
        (lookup_var a c.cf_state = NONE <=> lookup_var a d.cf_state = NONE)) /\
      (?qc. ir_supply_covers_fn qc c.cf_fn /\
        (?qc'. lower_dload_function_supply qc c.cf_fn = (d.cf_fn,qc')) /\
        dload_control_match qc c.cf_fn d.cf_fn c.cf_state d.cf_state
          c.cf_inst [c.cf_inst] 0))) /\
  active_inst g j t /\ ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel C' j t = OK t1 /\
  active_inst g next (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  ?cs PG G tn f i s q emitted n pfuel t0 H0 un0 fs.
    frame_reachable F vs C cs PG G tn f i s /\
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s) vs C cs PG G tn f i s /\
    dload_boundary_core fl lo fs
      (set (fn_ir_vars f) DIFF {v | retpc_var f v})
      (MAP (\c. set (fn_ir_vars c.cf_fn) DIFF {v | retpc_var c.cf_fn v}) cs)
      PG PH G H0 tn un0 s t0 cs ds /\
    dload_control_match q f g s t0 i emitted 0 /\
    dload_prefix_match pfuel C' PH emitted n t0 H0 un0
      (t1 with vs_inst_idx := SUC t.vs_inst_idx)
      (step_prov PH H j t1) (step_taint j t t1 un) /\
    dload_control_match q f g s (t1 with vs_inst_idx := SUC t.vs_inst_idx)
      i emitted n /\ next = EL n emitted /\
    (!v. v IN set (fn_ir_vars f) ==>
      (lookup_var v s = NONE <=> lookup_var v t0 = NONE)) /\
    FDOM G SUBSET fn_pv P f /\
    (!k b sz. k < LENGTH PG /\ EL k PG = SOME (b,sz) ==> k IN P f.fn_name) /\
    (!c. MEM c cs ==> FDOM c.cf_prov SUBSET fn_pv P c.cf_fn) /\
    (!c k b sz. MEM c cs /\ k < LENGTH c.cf_params /\
      EL k c.cf_params = SOME (b,sz) ==> k IN P c.cf_fn.fn_name) /\
    LENGTH fs = SUC (LENGTH cs) /\ LENGTH cs = LENGTH ds /\
    (!k. k < LENGTH fs ==>
      (EL k fs).dr_scratch =
        FDOM (EL k (t0::MAP (\d. d.cf_state) ds)).vs_allocas DIFF
        {id | ?ci. MEM ci (fn_insts (EL k (f::MAP (\c. c.cf_fn) cs))) /\
                   ci.inst_id = id}) /\
    ir_supply_covers_fn q f /\
    (?q'. lower_dload_function_supply q f = (g,q')) /\
    (!k. k < LENGTH cs ==>
      let c = EL k cs; d = EL k ds in
      dload_live_layout lo c.cf_state.vs_alloca_next d.cf_state.vs_alloca_next
        (DROP (SUC k) fs) /\
      dload_equal_environment c.cf_state d.cf_state /\
      c.cf_state.vs_call_ctx.cc_address = s.vs_call_ctx.cc_address /\
      c.cf_inst = d.cf_inst /\
      (!a. a IN set (fn_ir_vars c.cf_fn) ==>
        (lookup_var a c.cf_state = NONE <=> lookup_var a d.cf_state = NONE)) /\
      (?qc. ir_supply_covers_fn qc c.cf_fn /\
        (?qc'. lower_dload_function_supply qc c.cf_fn = (d.cf_fn,qc')) /\
        dload_control_match qc c.cf_fn d.cf_fn c.cf_state d.cf_state
          c.cf_inst [c.cf_inst] 0))``;

Theorem dload_joint_tracked_mstore_next_static:
  ^(rhs (concl (DEPTH_CONV (REWR_CONV LET_THM THENC BETA_CONV)
    (rhs (concl (DEPTH_CONV BETA_CONV
    (subst [``o1_run_state_ok`` |->
      ``\s:venom_state. o1_initial_state_ok s /\
        s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s``]
      dload_joint_tracked_mstore_next_header)))))))
Proof
  strip_tac >>
  `emitted = [i] /\ n = 0 /\ j = i` by
    (qpat_assum `MEM i.inst_opcode [MSTORE; ISTORE]`
       (strip_assume_tac o REWRITE_RULE [MEM]) >>
     (drule dload_control_match_expansion >> strip_tac >>
      qpat_x_assum `lower_dload_inst_supply _ _ = _` mp_tac >>
      simp[lower_dload_inst_supply_def] >> rpt strip_tac >> gnvs[] >>
      `n = 0` by decide_tac >> gvs[])) >>
  gnvs[dload_prefix_zero] >>
  `MEM i (fn_insts f)` by
    (qpat_x_assum `dload_control_match _ _ _ _ _ _ _ _` mp_tac >>
     simp[dload_control_match_def, active_inst_def, fn_insts_def,
       fn_insts_blocks_MEM] >> metis_tac[EL_MEM]) >>
  `MEM f C.ctx_functions` by
    (drule frame_reachable_raw_certificate >> simp[] >> strip_tac >> simp[]) >>
  `o1_fn_shape C f` by
    (qpat_x_assum `o1_ctx_shape C` mp_tac >>
     simp[o1_ctx_shape_def, EVERY_MEM] >> metis_tac[]) >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) g.fn_blocks)` by
    (drule lower_dload_function_supply_labels >>
     fs[o1_fn_shape_def, fn_shape_ok_def, wf_function_def, fn_labels_def]) >>
  `?s1. step_inst fuel C i s = OK s1 /\
    (!v. v IN set (fn_ir_vars f) ==>
      (lookup_var v (s1 with vs_inst_idx := SUC s.vs_inst_idx) = NONE <=>
       lookup_var v (t1 with vs_inst_idx := SUC t0.vs_inst_idx) = NONE)) /\
    dload_boundary_core fl lo fs
      (set (fn_ir_vars f) DIFF {v | retpc_var f v})
      (MAP (\c. set (fn_ir_vars c.cf_fn) DIFF {v | retpc_var c.cf_fn v}) cs)
      PG PH (step_prov PG G i s1) (step_prov PH H0 i t1)
      (step_taint i s s1 tn) (step_taint i t0 t1 un0)
      (s1 with vs_inst_idx := SUC s.vs_inst_idx)
      (t1 with vs_inst_idx := SUC t0.vs_inst_idx) cs ds /\
    s1.vs_call_ctx = s.vs_call_ctx /\ t1.vs_allocas = t0.vs_allocas` by
    suspend "semantic" >>
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE` by simp[] >>
  drule_at (Pat `step_inst`) dload_mstore_step_fields >> simp[] >> strip_tac >>
  qpat_assum `step_inst fuel C' i t0 = OK t1`
    (mp_then Any mp_tac dload_mstore_step_fields) >> simp[] >> strip_tac >>
  drule_all dload_singleton_reachable_next_fields >> strip_tac >>
  qpat_x_assum `_ /\ _ ==> frame_reachable_while F _ _ _ _ _ _ _ _ _ _` mp_tac >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qpat_x_assum `dload_boundary_core _ _ _ _ _ _ _ G _ _ _ _ _ _ _` kall_tac >>
  drule_at (Pat `dload_boundary_core`) dload_normal_unchanged_successor >>
  disch_then (drule_at (Pat `frame_reachable F`)) >>
  disch_then (drule_at (Pat `frame_reachable_while F`)) >>
  disch_then (drule_at (Pat `dload_control_match`)) >>
  disch_then (qspecl_then [`t0`,`s`,`next`,`P`,`C'`] mp_tac) >>
  simp[EVERY_MEM, EL] >>
  (impl_tac >- fs[EVERY_MEM]) >> simp[]
QED

Resume dload_joint_tracked_mstore_next_static[semantic]:
  rpt strip_tac >>
  `fn_ptr_ok P f` by
    (qpat_x_assum `EVERY (fn_ptr_ok P) _` mp_tac >> simp[EVERY_MEM]) >>
  `access_ok lo G f i s /\ taint_ok f tn i s` by
    (`active_inst f i s` by metis_tac[dload_control_match_boundary] >>
     `~(pure_decode_opcode i.inst_opcode \/
        MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT])` by
       fs[decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def] >>
     drule_all decodeStopReachTheory.frame_reachable_nonwindow_ptr_state_ok >>
     simp[]) >>
  `s.vs_labels = t0.vs_labels` by
    (drule dload_boundary_environment >> metis_tac[dload_equal_environment_code]) >>
  `opaque_use_ok f` by gvs[o1_fn_shape_def, fn_shape_ok_def] >>
  `!v. MEM (Var v) i.inst_operands ==>
    v IN (set (fn_ir_vars f) DIFF {v | retpc_var f v})` by
    (rpt strip_tac >> simp[] >> conj_tac
     >- (irule fn_ir_vars_operand >> qexists `i` >> simp[]) >>
     strip_tac >> drule_all opaque_use_ok_retpc_use >>
     gvs[retpc_use_ok_def]) >>
  `!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars f)` by
    metis_tac[fn_ir_vars_operand] >>
  `~in_revert_forward f s` by
    (`active_inst f i s` by fs[dload_control_match_def] >>
     qpat_x_assum `active_inst f i s` mp_tac >>
     simp[active_inst_def, in_revert_forward_def] >>
     rpt strip_tac >> gvs[] >>
     `ALL_DISTINCT (MAP (\bb. bb.bb_label) f.fn_blocks)` by
       fs[o1_fn_shape_def, fn_shape_ok_def, wf_function_def, fn_labels_def] >>
     `lookup_block s.vs_current_bb f.fn_blocks = SOME bb` by
       (irule MEM_lookup_block >> simp[]) >> gvs[] >>
     `get_instruction bb s.vs_inst_idx = SOME (EL s.vs_inst_idx bb.bb_instructions)` by
       simp[get_instruction_def] >>
     drule_all revert_forward_at_opcode >> simp[]) >>
  `i.inst_outputs = []` by suspend "outputs" >>
  `!op. MEM op i.inst_operands ==> op_taint tn op SUBSET {k | k < 32}` by
    (rpt strip_tac >> drule dload_reachable_op_taint_bound >> simp[]) >>
  drule_at (Pat `dload_boundary_core`) dload_boundary_core_mstore >>
  disch_then (drule_at (Pat `step_inst`)) >>
  disch_then (drule_at (Pat `fn_ptr_ok`)) >>
  disch_then (qspecl_then [`set (fn_ir_vars f)`,`C`] mp_tac) >>
  simp[] >> strip_tac >>
  `s'.vs_call_ctx = s.vs_call_ctx` by
    (drule_at (Pat `step_inst`) dload_mstore_step_fields >> simp[] >> simp[]) >>
  `t1.vs_allocas = t0.vs_allocas` by
    (qpat_assum `step_inst fuel C' i t0 = OK t1`
       (mp_then Any mp_tac dload_mstore_step_fields) >> simp[]) >>
  qexists `s'` >> simp[lookup_var_def] >>
  conj_tac >- gvs[lookup_var_def] >>
  qpat_assum `dload_boundary_core _ _ _ _ _ _ _ _ _ _ _ s' t1 _ _`
    (mp_then Any mp_tac dload_boundary_core_index_update) >> simp[]
QED

Resume dload_joint_tracked_mstore_next_static[outputs]:
  rpt strip_tac >>
  `fn_inst_wf f` by fs[o1_fn_shape_def] >>
  `inst_wf i` by
    (gvs[fn_inst_wf_def, fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
  gvs[inst_wf_def]
QED

Finalise dload_joint_tracked_mstore_next_static

Theorem dload_mcopy_step_fields:
  i.inst_opcode = MCOPY /\ step_inst fuel C i s = OK s' ==>
  s'.vs_allocas = s.vs_allocas /\ s'.vs_alloca_next = s.vs_alloca_next /\
  s'.vs_call_ctx = s.vs_call_ctx /\
  s'.vs_current_bb = s.vs_current_bb /\ s'.vs_prev_bb = s.vs_prev_bb /\
  s'.vs_inst_idx = s.vs_inst_idx
Proof
  strip_tac >>
  gvs[step_inst_non_invoke, step_inst_base_def,
    AllCaseEqs(), mcopy_def, write_memory_with_expansion_def]
QED

val dload_joint_tracked_mcopy_next_header = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view C C' /\
  dead_wf D /\ o1_ctx_shape C /\ o1_run_state_ok vs /\
  o1_src_inv D C vs /\ callee_first names C.ctx_functions /\
  fixed_region_reserved lo C /\ ptr_discipline F lo C vs /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  (?cs PG G tn f i s q emitted n pfuel t0 H0 un0 fs.
    frame_reachable F vs C cs PG G tn f i s /\
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s) vs C cs PG G tn f i s /\
    ~decode_stop G tn f s /\
    dload_boundary_core fl lo fs
      (set (fn_ir_vars f) DIFF {v | retpc_var f v})
      (MAP (\c. set (fn_ir_vars c.cf_fn) DIFF {v | retpc_var c.cf_fn v}) cs)
      PG PH G H0 tn un0 s t0 cs ds /\
    dload_control_match q f g s t0 i emitted 0 /\
    dload_prefix_match pfuel C' PH emitted n t0 H0 un0 t H un /\
    dload_control_match q f g s t i emitted n /\ j = EL n emitted /\
    i.inst_opcode = MCOPY /\
    (!v. v IN set (fn_ir_vars f) ==>
      (lookup_var v s = NONE <=> lookup_var v t0 = NONE)) /\
    FDOM G SUBSET fn_pv P f /\
    (!k b sz. k < LENGTH PG /\ EL k PG = SOME (b,sz) ==> k IN P f.fn_name) /\
    (!c. MEM c cs ==> FDOM c.cf_prov SUBSET fn_pv P c.cf_fn) /\
    (!c k b sz. MEM c cs /\ k < LENGTH c.cf_params /\
      EL k c.cf_params = SOME (b,sz) ==> k IN P c.cf_fn.fn_name) /\
    LENGTH fs = SUC (LENGTH cs) /\ LENGTH cs = LENGTH ds /\
    (!k. k < LENGTH fs ==>
      (EL k fs).dr_scratch =
        FDOM (EL k (t0::MAP (\d. d.cf_state) ds)).vs_allocas DIFF
        {id | ?ci. MEM ci (fn_insts (EL k (f::MAP (\c. c.cf_fn) cs))) /\
                   ci.inst_id = id}) /\
    ir_supply_covers_fn q f /\
    (?q'. lower_dload_function_supply q f = (g,q')) /\
    (!k. k < LENGTH cs ==>
      let c = EL k cs; d = EL k ds in
      dload_live_layout lo c.cf_state.vs_alloca_next d.cf_state.vs_alloca_next
        (DROP (SUC k) fs) /\
      dload_equal_environment c.cf_state d.cf_state /\
      c.cf_state.vs_call_ctx.cc_address = s.vs_call_ctx.cc_address /\
      c.cf_inst = d.cf_inst /\
      (!a. a IN set (fn_ir_vars c.cf_fn) ==>
        (lookup_var a c.cf_state = NONE <=> lookup_var a d.cf_state = NONE)) /\
      (?qc. ir_supply_covers_fn qc c.cf_fn /\
        (?qc'. lower_dload_function_supply qc c.cf_fn = (d.cf_fn,qc')) /\
        dload_control_match qc c.cf_fn d.cf_fn c.cf_state d.cf_state
          c.cf_inst [c.cf_inst] 0))) /\
  active_inst g j t /\ ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel C' j t = OK t1 /\
  active_inst g next (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  ?cs PG G tn f i s q emitted n pfuel t0 H0 un0 fs.
    frame_reachable F vs C cs PG G tn f i s /\
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s) vs C cs PG G tn f i s /\
    dload_boundary_core fl lo fs
      (set (fn_ir_vars f) DIFF {v | retpc_var f v})
      (MAP (\c. set (fn_ir_vars c.cf_fn) DIFF {v | retpc_var c.cf_fn v}) cs)
      PG PH G H0 tn un0 s t0 cs ds /\
    dload_control_match q f g s t0 i emitted 0 /\
    dload_prefix_match pfuel C' PH emitted n t0 H0 un0
      (t1 with vs_inst_idx := SUC t.vs_inst_idx)
      (step_prov PH H j t1) (step_taint j t t1 un) /\
    dload_control_match q f g s (t1 with vs_inst_idx := SUC t.vs_inst_idx)
      i emitted n /\ next = EL n emitted /\
    (!v. v IN set (fn_ir_vars f) ==>
      (lookup_var v s = NONE <=> lookup_var v t0 = NONE)) /\
    FDOM G SUBSET fn_pv P f /\
    (!k b sz. k < LENGTH PG /\ EL k PG = SOME (b,sz) ==> k IN P f.fn_name) /\
    (!c. MEM c cs ==> FDOM c.cf_prov SUBSET fn_pv P c.cf_fn) /\
    (!c k b sz. MEM c cs /\ k < LENGTH c.cf_params /\
      EL k c.cf_params = SOME (b,sz) ==> k IN P c.cf_fn.fn_name) /\
    LENGTH fs = SUC (LENGTH cs) /\ LENGTH cs = LENGTH ds /\
    (!k. k < LENGTH fs ==>
      (EL k fs).dr_scratch =
        FDOM (EL k (t0::MAP (\d. d.cf_state) ds)).vs_allocas DIFF
        {id | ?ci. MEM ci (fn_insts (EL k (f::MAP (\c. c.cf_fn) cs))) /\
                   ci.inst_id = id}) /\
    ir_supply_covers_fn q f /\
    (?q'. lower_dload_function_supply q f = (g,q')) /\
    (!k. k < LENGTH cs ==>
      let c = EL k cs; d = EL k ds in
      dload_live_layout lo c.cf_state.vs_alloca_next d.cf_state.vs_alloca_next
        (DROP (SUC k) fs) /\
      dload_equal_environment c.cf_state d.cf_state /\
      c.cf_state.vs_call_ctx.cc_address = s.vs_call_ctx.cc_address /\
      c.cf_inst = d.cf_inst /\
      (!a. a IN set (fn_ir_vars c.cf_fn) ==>
        (lookup_var a c.cf_state = NONE <=> lookup_var a d.cf_state = NONE)) /\
      (?qc. ir_supply_covers_fn qc c.cf_fn /\
        (?qc'. lower_dload_function_supply qc c.cf_fn = (d.cf_fn,qc')) /\
        dload_control_match qc c.cf_fn d.cf_fn c.cf_state d.cf_state
          c.cf_inst [c.cf_inst] 0))``;

Theorem dload_joint_tracked_mcopy_next_static:
  ^(rhs (concl (DEPTH_CONV (REWR_CONV LET_THM THENC BETA_CONV)
    (rhs (concl (DEPTH_CONV BETA_CONV
    (subst [``o1_run_state_ok`` |->
      ``\s:venom_state. o1_initial_state_ok s /\
        s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s``]
      dload_joint_tracked_mcopy_next_header)))))))
Proof
  strip_tac >>
  `emitted = [i] /\ n = 0 /\ j = i` by
    (drule dload_control_match_expansion >> strip_tac >>
     qpat_x_assum `lower_dload_inst_supply _ _ = _` mp_tac >>
     simp[lower_dload_inst_supply_def] >> rpt strip_tac >> gnvs[] >>
     `n = 0` by decide_tac >> gvs[]) >>
  gnvs[dload_prefix_zero] >>
  `MEM i (fn_insts f)` by
    (qpat_x_assum `dload_control_match _ _ _ _ _ _ _ _` mp_tac >>
     simp[dload_control_match_def, active_inst_def, fn_insts_def,
       fn_insts_blocks_MEM] >> metis_tac[EL_MEM]) >>
  `MEM f C.ctx_functions` by
    (drule frame_reachable_raw_certificate >> simp[] >> strip_tac >> simp[]) >>
  `o1_fn_shape C f` by
    (qpat_x_assum `o1_ctx_shape C` mp_tac >>
     simp[o1_ctx_shape_def, EVERY_MEM] >> metis_tac[]) >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) g.fn_blocks)` by
    (drule lower_dload_function_supply_labels >>
     fs[o1_fn_shape_def, fn_shape_ok_def, wf_function_def, fn_labels_def]) >>
  `?s1. step_inst fuel C i s = OK s1 /\
    (!v. v IN set (fn_ir_vars f) ==>
      (lookup_var v (s1 with vs_inst_idx := SUC s.vs_inst_idx) = NONE <=>
       lookup_var v (t1 with vs_inst_idx := SUC t0.vs_inst_idx) = NONE)) /\
    dload_boundary_core fl lo fs
      (set (fn_ir_vars f) DIFF {v | retpc_var f v})
      (MAP (\c. set (fn_ir_vars c.cf_fn) DIFF {v | retpc_var c.cf_fn v}) cs)
      PG PH (step_prov PG G i s1) (step_prov PH H0 i t1)
      (step_taint i s s1 tn) (step_taint i t0 t1 un0)
      (s1 with vs_inst_idx := SUC s.vs_inst_idx)
      (t1 with vs_inst_idx := SUC t0.vs_inst_idx) cs ds /\
    s1.vs_call_ctx = s.vs_call_ctx /\ t1.vs_allocas = t0.vs_allocas` by
    suspend "semantic" >>
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE` by simp[] >>
  drule_all dload_mcopy_step_fields >> strip_tac >>
  qpat_assum `step_inst fuel C' i t0 = OK t1`
    (mp_then Any mp_tac dload_mcopy_step_fields) >> simp[] >> strip_tac >>
  drule_all dload_singleton_reachable_next_fields >> strip_tac >>
  qpat_x_assum `_ /\ _ ==> frame_reachable_while F _ _ _ _ _ _ _ _ _ _` mp_tac >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qpat_x_assum `dload_boundary_core _ _ _ _ _ _ _ G _ _ _ _ _ _ _` kall_tac >>
  drule_at (Pat `dload_boundary_core`) dload_normal_unchanged_successor >>
  disch_then (drule_at (Pat `frame_reachable F`)) >>
  disch_then (drule_at (Pat `frame_reachable_while F`)) >>
  disch_then (drule_at (Pat `dload_control_match`)) >>
  disch_then (qspecl_then [`t0`,`s`,`next`,`P`,`C'`] mp_tac) >>
  simp[EVERY_MEM, EL] >>
  (impl_tac >- fs[EVERY_MEM]) >> simp[]
QED

Resume dload_joint_tracked_mcopy_next_static[semantic]:
  rpt strip_tac >>
  `fn_ptr_ok P f` by
    (qpat_x_assum `EVERY (fn_ptr_ok P) _` mp_tac >> simp[EVERY_MEM]) >>
  `access_ok lo G f i s /\ taint_ok f tn i s` by
    (`active_inst f i s` by metis_tac[dload_control_match_boundary] >>
     `~(pure_decode_opcode i.inst_opcode \/
        MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT])` by
       fs[decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def] >>
     drule_all decodeStopReachTheory.frame_reachable_nonwindow_ptr_state_ok >>
     simp[]) >>
  `s.vs_labels = t0.vs_labels` by
    (drule dload_boundary_environment >> metis_tac[dload_equal_environment_code]) >>
  `opaque_use_ok f` by gvs[o1_fn_shape_def, fn_shape_ok_def] >>
  `!v. MEM (Var v) i.inst_operands ==>
    v IN (set (fn_ir_vars f) DIFF {v | retpc_var f v})` by
    (rpt strip_tac >> simp[] >> conj_tac
     >- (irule fn_ir_vars_operand >> qexists `i` >> simp[]) >>
     strip_tac >> drule_all opaque_use_ok_retpc_use >>
     gvs[retpc_use_ok_def]) >>
  `!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars f)` by
    metis_tac[fn_ir_vars_operand] >>
  `~in_revert_forward f s` by
    (`active_inst f i s` by fs[dload_control_match_def] >>
     qpat_x_assum `active_inst f i s` mp_tac >>
     simp[active_inst_def, in_revert_forward_def] >>
     rpt strip_tac >> gvs[] >>
     `ALL_DISTINCT (MAP (\bb. bb.bb_label) f.fn_blocks)` by
       fs[o1_fn_shape_def, fn_shape_ok_def, wf_function_def, fn_labels_def] >>
     `lookup_block s.vs_current_bb f.fn_blocks = SOME bb` by
       (irule MEM_lookup_block >> simp[]) >> gvs[] >>
     `get_instruction bb s.vs_inst_idx = SOME (EL s.vs_inst_idx bb.bb_instructions)` by
       simp[get_instruction_def] >>
     drule_all revert_forward_at_opcode >> simp[]) >>
  `i.inst_outputs = []` by suspend "outputs" >>
  drule_at (Pat `dload_boundary_core`) dload_boundary_core_mcopy >>
  disch_then (drule_at (Pat `step_inst`)) >>
  disch_then (drule_at (Pat `fn_ptr_ok`)) >>
  disch_then (qspecl_then [`set (fn_ir_vars f)`,`C`] mp_tac) >>
  simp[] >> strip_tac >>
  `s'.vs_call_ctx = s.vs_call_ctx` by
    (drule_all dload_mcopy_step_fields >> simp[]) >>
  `t1.vs_allocas = t0.vs_allocas` by
    (qpat_assum `step_inst fuel C' i t0 = OK t1`
       (mp_then Any mp_tac dload_mcopy_step_fields) >> simp[]) >>
  qexists `s'` >> simp[lookup_var_def] >>
  conj_tac >- gvs[lookup_var_def] >>
  qpat_assum `dload_boundary_core _ _ _ _ _ _ _ _ _ _ _ s' t1 _ _`
    (mp_then Any mp_tac dload_boundary_core_index_update) >> simp[]
QED

Resume dload_joint_tracked_mcopy_next_static[outputs]:
  rpt strip_tac >>
  `fn_inst_wf f` by fs[o1_fn_shape_def] >>
  `inst_wf i` by
    (gvs[fn_inst_wf_def, fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
  gvs[inst_wf_def]
QED

Finalise dload_joint_tracked_mcopy_next_static

Theorem dload_joint_tracked_mstore8_next:
  ^(rhs (concl (DEPTH_CONV (REWR_CONV LET_THM THENC BETA_CONV)
    dload_joint_tracked_mstore8_next_header)))
Proof
  disch_tac >> match_mp_tac dload_joint_tracked_mstore8_next_static >>
  rule_assum_tac (REWRITE_RULE [o1_run_state_ok_def]) >>
  asm_simp_tac bool_ss []
QED

Theorem dload_joint_tracked_mstore_next:
  ^(rhs (concl (DEPTH_CONV (REWR_CONV LET_THM THENC BETA_CONV)
    dload_joint_tracked_mstore_next_header)))
Proof
  disch_tac >> match_mp_tac dload_joint_tracked_mstore_next_static >>
  rule_assum_tac (REWRITE_RULE [o1_run_state_ok_def]) >>
  asm_simp_tac bool_ss []
QED

Theorem dload_joint_tracked_mcopy_next:
  ^(rhs (concl (DEPTH_CONV (REWR_CONV LET_THM THENC BETA_CONV)
    dload_joint_tracked_mcopy_next_header)))
Proof
  disch_tac >> match_mp_tac dload_joint_tracked_mcopy_next_static >>
  rule_assum_tac (REWRITE_RULE [o1_run_state_ok_def]) >>
  asm_simp_tac bool_ss []
QED
