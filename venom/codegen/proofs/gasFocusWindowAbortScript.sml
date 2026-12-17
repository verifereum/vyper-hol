Theory gasFocusWindowAbort
Ancestors
  o1ContractCfgNormJointCursors o1ContractCfgNormCursors o1PassContract
  cfgNormSupplySim createHaltRun createHaltDefs requestCutAbortBound
  contextRawReachable contextCodegenRel dftGasToListReachBoundary
  dftGasRequestObservation dftGasInvCrossingProbe unitShapeDefs stackPlanGen
  venomExecSemantics venomExecProofs venomInst venomState venomInstProps
  venomWf venomWfProps stateEquiv stateFrame finite_map list rich_list pair

Theorem cfg_cursors_exec_block_abort:
  !C rounds cells. cfg_norm_cursors C rounds cells ==>
    !bb.
      lookup_block (SND (FST (HD cells))).vs_current_bb
        (FST (SND (HD rounds))).fn_blocks = SOME bb /\
      (!fuel ctx. ?ab post. exec_block fuel ctx bb (SND (FST (HD cells))) = Abort ab post) ==>
      ?bt.
        lookup_block (SND (FST (LAST cells))).vs_current_bb
          (FST (SND (LAST rounds))).fn_blocks = SOME bt /\
        (!fuel ctx. ?ab post.
          exec_block fuel ctx bt (SND (FST (LAST cells))) = Abort ab post)
Proof
  ho_match_mp_tac cfg_norm_cursors_ind >>
  pure_rewrite_tac [HD, LAST_CONS, FST, SND, NOT_CONS_NIL] >> rpt strip_tac
  >- metis_tac[]
  >- suspend "body"
  >> suspend "split"
QED

Resume cfg_cursors_exec_block_abort[body]:
  `wf_function fn /\ fn_inst_wf fn` by fs[supply_norm_inv_def] >>
  rename1 `lookup_block a.vs_current_bb fn.fn_blocks = SOME old` >>
  rename1 `MEM bb fn.fn_blocks` >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
    (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  `old = bb` by gvs[] >>
  `lookup_block v.vs_current_bb next_fn.fn_blocks =
    SOME (supply_block_image pred target split repls bb)` by
    (`~MEM split.bb_label (fn_labels fn)` by
       metis_tac[supply_split_label_not_old, supply_norm_inv_def] >>
     `split.bb_label <> bb.bb_label` by
       (fs[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
     rw[] >> irule insert_split_supply_image_lookup >> metis_tac[]) >>
  first_x_assum irule >>
  qexists_tac `supply_block_image pred target split repls bb` >> simp[] >>
  rpt gen_tac >>
  qpat_x_assum `!fuel ctx. ?ab post. exec_block fuel ctx old a = _`
    (qspecl_then [`fuel`, `ctx`] strip_assume_tac) >>
  mp_tac (Q.INST [`fuel` |-> `fuel`, `ctx` |-> `ctx`, `st` |-> `a`,
    `st'` |-> `v`, `repls` |-> `repls`, `pred` |-> `pred`,
    `split` |-> `split`, `target` |-> `target`]
    supply_block_image_exec_body) >> simp[] >>
  Cases_on `exec_block fuel ctx (supply_block_image pred target split repls bb) v` >>
  gvs[lift_result_def]
QED

Resume cfg_cursors_exec_block_abort[split]:
  `ALL_DISTINCT (fn_labels fn)` by fs[supply_norm_inv_def, wf_function_def] >>
  drule_all_then strip_assume_tac active_inst_lookup_distinct >>
  qpat_x_assum `!fuel ctx. ?ab post. exec_block fuel ctx _ a = _`
    (qspecl_then [`k`, `C`] strip_assume_tac) >>
  pop_assum mp_tac >> simp[Once exec_block_def] >>
  Cases_on `u.vs_halted` >> gvs[]
QED

Finalise cfg_cursors_exec_block_abort[local]

Theorem exec_block_zero_invoke_error[local]:
  inst.inst_opcode = INVOKE ==>
  ?e. step_inst 0 C inst s = Error e
Proof
  rw[Once step_inst_def] >> BasicProvers.EVERY_CASE_TAC >> fs[run_blocks_def]
QED

Theorem raw_reachable_zero_exec_abort:
  EVERY wf_function C.ctx_functions /\
  raw_reachable vs0 C fn inst s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  exec_block 0 C bb s = Abort ab post ==>
  ?n. run_context n C vs0 = Abort ab post /\ s.vs_requests <<= post.vs_requests
Proof
  qid_spec_tac `inst` >>
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt strip_tac >>
  `wf_function fn` by metis_tac[raw_reachable_members, EVERY_MEM] >>
  `ALL_DISTINCT (fn_labels fn) /\ active_inst fn inst s` by
    (fs[wf_function_def] >> metis_tac[raw_reachable_active]) >>
  drule_all_then strip_assume_tac active_inst_lookup_distinct >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by gvs[] >>
  qpat_x_assum `exec_block 0 C bb s = _` mp_tac >>
  simp[Once exec_block_def] >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- (drule exec_block_zero_invoke_error >>
      disch_then (qspecl_then [`s`, `C`] strip_assume_tac) >> simp[]) >>
  Cases_on `step_inst 0 C inst s` >> simp[]
  >- suspend "next"
  >> suspend "abort"
QED

Resume raw_reachable_zero_exec_abort[next]:
  rename1 `step_inst 0 C inst s = OK t` >>
  Cases_on `is_terminator inst.inst_opcode`
  >- (Cases_on `t.vs_halted` >> simp[]) >>
  simp[] >> strip_tac >>
  drule_all_then strip_assume_tac step_preserves_control_flow >>
  `SUC s.vs_inst_idx < LENGTH bb.bb_instructions` by
    (spose_not_then assume_tac >>
     qpat_x_assum `exec_block 0 C bb (t with vs_inst_idx := _) = _` mp_tac >>
     simp[Once exec_block_def, get_instruction_def]) >>
  `active_inst fn (EL (SUC s.vs_inst_idx) bb.bb_instructions)
      (t with vs_inst_idx := SUC s.vs_inst_idx)` by
    (simp[active_inst_def] >> qexists_tac `bb` >>
     metis_tac[lookup_block_MEM, lookup_block_label]) >>
  drule_all_then assume_tac raw_reachable_next >>
  first_x_assum (qspec_then `SUC s.vs_inst_idx` mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qspec_then `t with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >> simp[] >>
  disch_then (qspec_then `EL (SUC s.vs_inst_idx) bb.bb_instructions` mp_tac) >>
  impl_tac >- gvs[] >>
  simp[] >> strip_tac >>
  drule_all_then assume_tac step_inst_requests_prefix >>
  qexists_tac `n` >> simp[] >>
  irule IS_PREFIX_TRANS >> qexists_tac `t.vs_requests` >> simp[]
QED

Resume raw_reachable_zero_exec_abort[abort]:
  strip_tac >> gvs[] >>
  drule_all_then strip_assume_tac raw_reachable_primitive_abort >>
  qexists_tac `n` >> simp[]
QED

Finalise raw_reachable_zero_exec_abort[local]

Theorem focus_cfg_window_abort_run_for:
  cfg_norm_joint_cursors C8 unit.cu_context (schedules,current,saved)
    (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 h8)
    (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 h9) /\
  ~s8.vs_call_ctx.cc_static /\
  lookup_block s8.vs_current_bb fn8.fn_blocks = SOME bb /\
  create_halt_run (lowered_mem_fact eom C8) fn8 bb j {} s8 /\
  inv_memory_observation inst9.inst_opcode /\
  unit_shape_ok unit /\ codegen_ready unit.cu_context /\
  EVERY wf_function unit.cu_context.ctx_functions /\
  raw_reachable vs0 unit.cu_context fn9 inst9 s9 /\
  (!fn i l. MEM fn unit.cu_context.ctx_functions /\ MEM i (fn_insts fn) /\
    i.inst_opcode <> PHI /\ MEM (Label l) (compute_operands i) ==>
    IS_SOME (FLOOKUP vs0.vs_labels l)) /\
  (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
    ~MEM (Label "runtime_begin") inst.inst_operands) ==>
  ?bound ab post. run_context bound unit.cu_context vs0 = Abort ab post /\
    s8.vs_requests <<= post.vs_requests
Proof
  PairCases_on `current` >> strip_tac >>
  fs[cfg_norm_joint_cursors_def] >>
  qpat_x_assum `EVERY _ schedules` (mp_tac o SIMP_RULE (srw_ss()) [EVERY_MEM]) >>
  rename1 `MEM (fn8,fn9,rounds) schedules` >>
  disch_then (qspec_then `(fn8,fn9,rounds)` mp_tac) >> simp[] >> strip_tac >>
  `EVERY inst_wf bb.bb_instructions` by
    (fs[supply_norm_inv_def, fn_inst_wf_def, EVERY_MEM] >>
     metis_tac[lookup_block_MEM]) >>
  `create_halt_exempt (lowered_mem_fact eom C8) fn8 s8` by
    (simp[create_halt_exempt_def] >> metis_tac[]) >>
  drule cfg_cursors_exec_block_abort >> simp[] >>
  impl_tac >- (simp[] >> metis_tac[create_halt_exempt_exec_block_abort]) >>
  disch_then (qx_choose_then `bt` strip_assume_tac) >>
  qpat_x_assum `!fuel ctx. ?ab post. exec_block fuel ctx bt s9 = _`
    (qspecl_then [`0`, `unit.cu_context`] strip_assume_tac) >>
  drule_all_then strip_assume_tac raw_reachable_zero_exec_abort >>
  qexistsl [`n`, `ab`, `post`] >> simp[] >>
  drule cover_cfg_cursors_frame >> simp[execution_frame_def]
QED
