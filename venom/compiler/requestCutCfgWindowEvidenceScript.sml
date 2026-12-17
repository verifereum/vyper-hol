Theory requestCutCfgWindowEvidence
Ancestors
  requestCutCfgFrontierGuard cfgNormCursorDecodeRead requestCutCfgStatic
  o1ContractCfgNormJointCursors o1ContractCfgNormCursors o1ContractCfgNorm
  cfgNormSupplySim cfgNormReadWindow o1PassContract o1PassLift unitMemInv createHaltRun
  createHaltDefs decodeAbortDefs contextCodegenRel venomEffects venomWf
  venomExecSemantics venomExecProofs venomInstProofs1 venomInst venomState
  venomWfProps unitShapeDefs venomPassSchedule dftGasToListReachBoundary
  stateFrame stateEquiv finite_map pred_set list rich_list arithmetic pair words

Triviality create_halt_window_instruction:
  create_halt_run M fn bb j tv s ==>
  ?i. get_instruction bb s.vs_inst_idx = SOME i /\
      ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE
Proof
  Cases_on `get_instruction bb s.vs_inst_idx` >>
  simp[Once create_halt_run_def] >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  Cases_on `s.vs_inst_idx = j`
  >- (simp[MEM] >> strip_tac >> fs[is_terminator_def]) >>
  Cases_on `MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE]` >>
  asm_simp_tac bool_ss []
  >- fs[MEM, is_terminator_def] >>
  Cases_on `MEM i.inst_opcode [CREATE; CREATE2]` >>
  asm_simp_tac bool_ss []
  >- fs[MEM, is_terminator_def] >>
  simp[block_step_def] >>
  Cases_on `i.inst_opcode = INVOKE`
  >- simp[step_inst_base_opcode_eqs] >>
  Cases_on `is_terminator i.inst_opcode` >> simp[] >>
  Cases_on `step_inst_base i s` >> fs[MEM]
QED

Triviality supply_window_block_step:
  get_instruction bb s.vs_inst_idx = SOME i /\
  get_instruction bt t.vs_inst_idx = SOME i /\
  i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE /\
  ~is_terminator i.inst_opcode /\
  MEM bb fn.fn_blocks /\
  supply_state_agree fn s t /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_inst_idx = t.vs_inst_idx ==>
  SND (block_step bb s) = SND (block_step bt t) /\
  lift_result
     (λa b. supply_state_agree fn a b /\ a.vs_inst_idx = b.vs_inst_idx /\
           a.vs_current_bb = s.vs_current_bb /\ b.vs_current_bb = t.vs_current_bb)
     (supply_state_agree fn) (supply_state_agree fn)
     (FST (block_step bb s)) (FST (block_step bt t))
Proof
  strip_tac >>
  `!v. MEM (Var v) i.inst_operands ==> MEM v (irSupply$fn_ir_vars fn)` by
    (rpt strip_tac >> irule supply_operand_in_fn >> qexistsl [`bb`, `i`] >>
     gvs[get_instruction_def, EL_MEM]) >>
  mp_tac (Q.INST [`inst` |-> `i`, `st` |-> `s`, `st'` |-> `t`]
    supply_step_nonterm) >>
  simp[step_inst_non_invoke, block_step_def] >>
  Cases_on `step_inst_base i s` >> Cases_on `step_inst_base i t` >>
  simp[lift_result_def, next_inst_def, supply_state_agree_inst_idx] >>
  metis_tac[step_inst_base_preserves_all]
QED

Triviality supply_window_fact:
  EVERY label_positions_ok bb.bb_instructions /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb fn'.fn_blocks =
    SOME (supply_block_image pred target split repls bb) /\
  supply_state_agree fn s t /\ s.vs_inst_idx = t.vs_inst_idx /\
  get_instruction bb s.vs_inst_idx = SOME i /\ inst_wf i /\
  lowered_mem_fact eom C fn i s ==>
  lowered_mem_fact eom C' fn' i t
Proof
  strip_tac >>
  qpat_x_assum `lowered_mem_fact _ _ _ _ _` mp_tac >>
  simp[lowered_mem_fact_def, lowered_mem_ok_def] >> strip_tac
  >- (gvs[in_revert_forward_def] >> metis_tac[supply_block_image_revert_forward_at])
  >- metis_tac[cfg_norm_image_decode_read] >>
  `MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions` by
    (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[lookup_block_MEM, EL_MEM,
              optionTheory.NOT_NONE_SOME]) >>
  drule_all_then (assume_tac o CONJUNCT1) supply_unchanged_inst_projection >>
  fs[mem_corr_def]
QED

Theorem supply_window_create_halt_run:
  wf_function fn /\ fn_inst_wf fn /\
  EVERY label_positions_ok bb.bb_instructions /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb fn'.fn_blocks =
    SOME (supply_block_image pred target split repls bb) /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_inst_idx = t.vs_inst_idx /\
  phi_prefix_length bb.bb_instructions <= s.vs_inst_idx /\
  supply_state_agree fn s t /\
  create_halt_run (lowered_mem_fact eom C) fn bb j tv s ==>
  create_halt_run (lowered_mem_fact eom C') fn'
    (supply_block_image pred target split repls bb) j tv t
Proof
  qid_spec_tac `tv` >> qid_spec_tac `t` >>
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt strip_tac >>
  qabbrev_tac `bt = supply_block_image pred target split repls bb` >>
  drule_then (qx_choose_then `i` strip_assume_tac) create_halt_window_instruction >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
    i = EL s.vs_inst_idx bb.bb_instructions` by
    fs[get_instruction_def, AllCaseEqs()] >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `bb_well_formed bb` by fs[wf_function_def, EVERY_MEM] >>
  `inst_wf i /\ EVERY inst_wf bb.bb_instructions` by
    (fs[fn_inst_wf_def, EVERY_MEM] >> metis_tac[EL_MEM]) >>
  `i.inst_opcode <> PHI` by metis_tac[supply_body_non_phi] >>
  `get_instruction bt t.vs_inst_idx = SOME i` by
    (simp[Abbr `bt`, get_instruction_def] >>
     metis_tac[supply_block_image_body_index]) >>
  drule_all_then strip_assume_tac supply_window_block_step >>
  `lowered_mem_fact eom C fn i s ==> lowered_mem_fact eom C' fn' i t` by
    (strip_tac >> irule supply_window_fact >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl [`C`, `bb`, `fn`, `pred`, `repls`, `s`, `split`, `target`] >>
     simp[Abbr `bt`]) >>
  `!a b ts.
    a.vs_inst_idx = SUC s.vs_inst_idx /\ b.vs_inst_idx = a.vs_inst_idx /\
    a.vs_current_bb = s.vs_current_bb /\ b.vs_current_bb = t.vs_current_bb /\
    supply_state_agree fn a b /\
    create_halt_run (lowered_mem_fact eom C) fn bb j ts a ==>
    create_halt_run (lowered_mem_fact eom C') fn' bt j ts b` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `!y:num. _` (qspec_then `a.vs_inst_idx` mp_tac) >>
     impl_tac >- (simp[] >> decide_tac) >>
     disch_then (qspec_then `a` mp_tac) >> simp[] >>
     disch_then (qspecl_then [`b`,`ts`] mp_tac) >>
     impl_tac >- gvs[Abbr `bt`] >>
     simp[Abbr `bt`]) >>
  qpat_x_assum `!y:num. _` kall_tac >>
  qpat_x_assum `i = EL _ _` kall_tac >>
  ONCE_REWRITE_TAC [create_halt_run_def] >>
  qpat_x_assum `create_halt_run _ fn bb j tv s`
    (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >>
  qpat_assum `get_instruction bb _ = SOME i` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `get_instruction bt _ = SOME i` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `s.vs_inst_idx = t.vs_inst_idx` (fn th => PURE_REWRITE_TAC [th]) >>
  Cases_on `t.vs_inst_idx = j` >> asm_simp_tac bool_ss [LET_THM, optionTheory.option_case_def]
  >- suspend "terminal" >>
  Cases_on `MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE]` >>
  asm_simp_tac bool_ss [] >- suspend "assert" >>
  Cases_on `block_step bb s` >> Cases_on `block_step bt t` >>
  rename1 `block_step bb s = (result,finished)` >>
  rename1 `block_step bt t = (target_result,target_finished)` >>
  Cases_on `result` >> Cases_on `target_result` >> gvs[lift_result_def] >>
  Cases_on `finished` >> simp[] >> suspend "body"
QED

Resume supply_window_create_halt_run[terminal]:
  strip_tac >>
  qpat_x_assum `block_step bb s = (Abort _ _,T)` SUBST_ALL_TAC >>
  Cases_on `block_step bt t` >> rename1 `block_step bt t = (result,done)` >>
  Cases_on `result` >> gvs[lift_result_def] >> metis_tac[]
QED

Resume supply_window_create_halt_run[assert]:
  Cases_on `block_step bb s` >> Cases_on `block_step bt t` >>
  rename1 `block_step bb s = (result,done)` >>
  rename1 `block_step bt t = (target_result,target_done)` >>
  Cases_on `result` >> Cases_on `target_result` >> gvs[lift_result_def] >>
  strip_tac >>
  qpat_x_assum `!a b ts. _` (qspecl_then [`next_inst s`,`next_inst t`,`tv`] mp_tac) >>
  simp[next_inst_def, supply_state_agree_inst_idx]
QED

Resume supply_window_create_halt_run[body]:
  rename1 `block_step bb s = (OK a,F)` >>
  rename1 `block_step bt t = (OK b,F)` >>
  drule block_step_increments_idx >> strip_tac >>
  Cases_on `MEM i.inst_opcode [CREATE; CREATE2]`
  >- (fs[] >> strip_tac >> metis_tac[]) >>
  fs[] >> strip_tac >>
  Cases_on `Eff_MEMORY IN read_effects i.inst_opcode /\ ~lowered_mem_fact eom C fn i s`
  >- suspend "read" >>
  `~(Eff_MEMORY IN read_effects i.inst_opcode /\ ~lowered_mem_fact eom C' fn' i t)` by metis_tac[] >>
  gvs[] >> metis_tac[]
QED

Resume supply_window_create_halt_run[read]:
  Cases_on `i.inst_outputs` >> fs[] >>
  rename1 `i.inst_outputs = out::outs` >> Cases_on `outs` >> fs[] >>
  Cases_on `lowered_mem_fact eom C' fn' i t` >> simp[]
  >- suspend "known_read" >>
  qx_gen_tac `w` >>
  qpat_x_assum `!u v ts. _` (qspecl_then
    [`update_var out w a`,`update_var out w b`,`out INSERT tv`] mp_tac) >>
  simp[supply_state_agree_update, update_var_def]
QED

Resume supply_window_create_halt_run[known_read]:
  `i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2` by fs[MEM] >>
  mp_tac (Q.INST [`bb` |-> `bb`, `i` |-> `i`, `s` |-> `s`,
    `u` |-> `a`, `out` |-> `out`] halt_step_read_output) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `w` assume_tac) >>
  qpat_x_assum `!w. create_halt_run _ _ _ _ _ _` (qspec_then `w` mp_tac) >>
  simp[] >> strip_tac >>
  qabbrev_tac `ts = if ?x. MEM (Var x) i.inst_operands /\ x IN tv
                  then tv UNION set i.inst_outputs else tv` >>
  `ts SUBSET out INSERT tv` by
    (simp[Abbr `ts`, SUBSET_DEF] >> rw[] >> simp[]) >>
  `create_halt_run (lowered_mem_fact eom C) fn bb j ts a` by
    (irule create_halt_run_mono >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl [`lowered_mem_fact eom C`, `out INSERT tv`] >> simp[]) >>
  qpat_x_assum `!u v ts. _` (qspecl_then [`a`,`b`,`ts`] mp_tac) >>
  simp[Abbr `ts`]
QED

Finalise supply_window_create_halt_run[local]

Triviality supply_state_clip_outcomes:
  supply_state_agree fn a v ==>
  a.vs_call_ctx = v.vs_call_ctx /\
  supply_state_agree fn
    (a with vs_outcomes := TAKE (k - LENGTH a.vs_requests) a.vs_outcomes)
    (v with vs_outcomes := TAKE (k - LENGTH v.vs_requests) v.vs_outcomes)
Proof
  simp[supply_state_agree_def, lookup_var_def] >>
  strip_tac >>
  qpat_x_assum `execution_frame a = execution_frame v` mp_tac >>
  simp[execution_frame_def, venom_state_component_equality]
QED

Theorem cfg_cursors_create_halt_exempt:
  !C rounds cells. cfg_norm_cursors C rounds cells ==>
  create_halt_exempt (lowered_mem_fact eom C8) (FST (SND (HD rounds)))
    (SND (FST (HD cells)) with vs_outcomes :=
       TAKE (k - LENGTH (SND (FST (HD cells))).vs_requests)
         (SND (FST (HD cells))).vs_outcomes) ==>
  create_halt_exempt (lowered_mem_fact eom C8) (FST (SND (LAST rounds)))
    (SND (FST (LAST cells)) with vs_outcomes :=
       TAKE (k - LENGTH (SND (FST (LAST cells))).vs_requests)
         (SND (FST (LAST cells))).vs_outcomes)
Proof
  ho_match_mp_tac cfg_norm_cursors_ind >>
  pure_rewrite_tac [HD, LAST_CONS, FST, SND, NOT_CONS_NIL] >> rpt strip_tac
  >- suspend "body"
  >> suspend "split"
QED

Resume cfg_cursors_create_halt_exempt[body]:
  `wf_function fn /\ fn_inst_wf fn` by fs[supply_norm_inv_def] >>
  qpat_x_assum `create_halt_exempt _ fn _`
    (mp_tac o REWRITE_RULE [create_halt_exempt_def]) >>
  simp_tac (srw_ss()) [] >> strip_tac >>
  rename1 `lookup_block a.vs_current_bb fn.fn_blocks = SOME old` >>
  rename1 `MEM bb fn.fn_blocks` >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
    (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  `old = bb` by gvs[] >>
  qpat_x_assum `old = bb` SUBST_ALL_TAC >>
  `lookup_block bb.bb_label next_fn.fn_blocks =
    SOME (supply_block_image pred target split repls bb)` by
    (`~MEM split.bb_label (fn_labels fn)` by
       metis_tac[supply_split_label_not_old, supply_norm_inv_def] >>
     `split.bb_label <> bb.bb_label` by
       (fs[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
     irule insert_split_supply_image_lookup >> metis_tac[]) >>
  `EVERY label_positions_ok bb.bb_instructions` by
    (fs[fn_insts_def, EVERY_MEM] >> metis_tac[MEM_fn_insts_blocks]) >>
  drule_then (qspec_then `k` strip_assume_tac) supply_state_clip_outcomes >>
  first_x_assum irule >>
  simp[create_halt_exempt_def] >>
  conj_tac >- metis_tac[] >>
  qexists_tac `j` >>
  irule supply_window_create_halt_run >> simp[] >>
  qexistsl [`C8`, `fn`,
    `a with vs_outcomes := TAKE (k - LENGTH a.vs_requests) a.vs_outcomes`] >>
  simp[] >> metis_tac[]
QED

Resume cfg_cursors_create_halt_exempt[split]:
  qpat_x_assum `create_halt_exempt _ fn _`
    (mp_tac o REWRITE_RULE [create_halt_exempt_def]) >>
  simp_tac (srw_ss()) [] >> strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[supply_norm_inv_def, wf_function_def] >>
  drule_all_then strip_assume_tac active_inst_lookup_distinct >>
  drule_then strip_assume_tac create_halt_window_instruction >>
  gvs[]
QED

Finalise cfg_cursors_create_halt_exempt[local]

Theorem request_cut_window_evidence_cfg_norm:
  ctx_pass_stage rpolicy (CFP_Simple VP_CFGNormalization) view C8 C9 /\
  o1_ctx_shape C8 /\ EVERY wf_ssa C8.ctx_functions /\
  cfg_norm_joint_cursors C8 C9 (schedules,current,saved)
    (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 h8)
    (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 h9) /\
  LENGTH s8.vs_requests <= k /\
  (~in_static_abort_prefix fn8 s8 ==>
   lowered_mem_fact eom C8 fn8 inst8 s8 \/
   create_halt_exempt (lowered_mem_fact eom C8) fn8
     (s8 with vs_outcomes := TAKE (k - LENGTH s8.vs_requests) s8.vs_outcomes)) ==>
  ~in_static_abort_prefix fn9 s9 ==>
  lowered_mem_ok eom (w2n s9.vs_initial_fmp) C9 fn9 inst9 s9 \/
  create_halt_exempt (lowered_mem_fact eom C9) fn9
    (s9 with vs_outcomes := TAKE (k - LENGTH s9.vs_requests) s9.vs_outcomes)
Proof
  PairCases_on `current` >>
  disch_then (map_every assume_tac o CONJUNCTS) >> strip_tac >>
  `~in_static_abort_prefix fn8 s8` by
    metis_tac[request_cut_cfg_static_prefix] >>
  qpat_x_assum `~in_static_abort_prefix fn8 s8 ==> _` drule >>
  strip_tac
  >- suspend "fact"
  >> suspend "exempt"
QED

Resume request_cut_window_evidence_cfg_norm[fact]:
  DISJ1_TAC >>
  Cases_on `in_revert_forward fn9 s9` >- simp[lowered_mem_ok_def] >>
  Cases_on `inst_mem_ranges inst9 s9 = []` >- simp[lowered_mem_ok_def] >>
  drule_all_then strip_assume_tac request_cut_cfg_guard_projection >>
  qpat_x_assum `lowered_mem_fact _ _ _ _ _` mp_tac >>
  simp[lowered_mem_fact_def, lowered_mem_ok_def] >>
  metis_tac[cfg_norm_joint_cursor_decode_read]
QED

Resume request_cut_window_evidence_cfg_norm[exempt]:
  DISJ2_TAC >>
  `lowered_mem_fact eom C9 = lowered_mem_fact eom C8` by
    simp[FUN_EQ_THM, lowered_mem_fact_def, lowered_mem_ok_def] >>
  qpat_x_assum `cfg_norm_joint_cursors _ _ _ _ _` mp_tac >>
  simp[cfg_norm_joint_cursors_def] >> strip_tac >>
  qpat_x_assum `EVERY _ schedules` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  disch_then drule >> simp[] >> strip_tac >>
  drule cfg_cursors_create_halt_exempt >> simp[]
QED

Finalise request_cut_window_evidence_cfg_norm
