Theory requestCutCfgWindowEvidence
Ancestors
  requestCutCfgFrontierGuard cfgNormCursorDecodeRead requestCutCfgStatic
  o1ContractCfgNormJointCursors o1ContractCfgNormCursors o1ContractCfgNorm
  cfgNormSupplySim cfgNormReadWindow o1PassContract o1PassLift unitMemInv createHaltRun
  createHaltDefs decodeAbortDefs contextCodegenRel venomEffects venomWf
  venomExecSemantics venomExecProofs venomInstProofs1 venomInst venomState
  venomWfProps unitShapeDefs venomPassSchedule dftGasToListReachBoundary
  dftCreateHaltWindow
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

Theorem supply_window_create_halt_run_by:
  wf_function fn /\ fn_inst_wf fn /\
  EVERY label_positions_ok bb.bb_instructions /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb fn'.fn_blocks =
    SOME (supply_block_image pred target split repls bb) /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_inst_idx = t.vs_inst_idx /\
  phi_prefix_length bb.bb_instructions <= s.vs_inst_idx /\
  supply_state_agree fn s t /\
  (!i a b.
     lookup_block a.vs_current_bb fn.fn_blocks = SOME bb /\
     lookup_block b.vs_current_bb fn'.fn_blocks =
       SOME (supply_block_image pred target split repls bb) /\
     supply_state_agree fn a b /\ a.vs_inst_idx = b.vs_inst_idx /\
     get_instruction bb a.vs_inst_idx = SOME i /\ inst_wf i /\
     (a.vs_inst_idx = j ==> MEM i.inst_opcode [CREATE; CREATE2]) /\
     M fn i a ==> M' fn' i b) /\
  create_halt_run M fn bb j tv s ==>
  create_halt_run M' fn'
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
  `M fn i s ==> M' fn' i t` by
    (strip_tac >>
     qpat_assum `!i a b. _` (qspecl_then [`i`, `s`, `t`] mp_tac) >>
     simp[] >> impl_tac >-
       (strip_tac >>
        qpat_assum `create_halt_run M fn bb j tv s`
          (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >>
        simp[]) >>
     simp[]) >>
  `!a b ts.
    a.vs_inst_idx = SUC s.vs_inst_idx /\ b.vs_inst_idx = a.vs_inst_idx /\
    a.vs_current_bb = s.vs_current_bb /\ b.vs_current_bb = t.vs_current_bb /\
    supply_state_agree fn a b /\
    create_halt_run M fn bb j ts a ==>
    create_halt_run M' fn' bt j ts b` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `!y:num. _` (qspec_then `a.vs_inst_idx` mp_tac) >>
     impl_tac >- (simp[] >> decide_tac) >>
     disch_then (qspec_then `a` mp_tac) >> simp[] >>
     disch_then (qspecl_then [`b`,`ts`] mp_tac) >>
     impl_tac >- (gvs[Abbr `bt`] >> first_assum ACCEPT_TAC) >>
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

Resume supply_window_create_halt_run_by[terminal]:
  strip_tac >>
  qpat_x_assum `block_step bb s = (Abort _ _,T)` SUBST_ALL_TAC >>
  Cases_on `block_step bt t` >> rename1 `block_step bt t = (result,done)` >>
  Cases_on `result` >> gvs[lift_result_def] >> metis_tac[]
QED

Resume supply_window_create_halt_run_by[assert]:
  Cases_on `block_step bb s` >> Cases_on `block_step bt t` >>
  rename1 `block_step bb s = (result,done)` >>
  rename1 `block_step bt t = (target_result,target_done)` >>
  Cases_on `result` >> Cases_on `target_result` >> gvs[lift_result_def] >>
  strip_tac >>
  qpat_x_assum `!a b ts. _` (qspecl_then [`next_inst s`,`next_inst t`,`tv`] mp_tac) >>
  simp[next_inst_def, supply_state_agree_inst_idx]
QED

Resume supply_window_create_halt_run_by[body]:
  rename1 `block_step bb s = (OK a,F)` >>
  rename1 `block_step bt t = (OK b,F)` >>
  drule block_step_increments_idx >> strip_tac >>
  Cases_on `MEM i.inst_opcode [CREATE; CREATE2]`
  >- (fs[] >> strip_tac >> metis_tac[]) >>
  fs[] >> strip_tac >>
  Cases_on `Eff_MEMORY IN read_effects i.inst_opcode /\ ~M fn i s`
  >- suspend "read" >>
  `~(Eff_MEMORY IN read_effects i.inst_opcode /\ ~M' fn' i t)` by metis_tac[] >>
  gvs[] >> metis_tac[]
QED

Resume supply_window_create_halt_run_by[read]:
  Cases_on `i.inst_outputs` >> fs[] >>
  rename1 `i.inst_outputs = out::outs` >> Cases_on `outs` >> fs[] >>
  Cases_on `M' fn' i t` >> simp[]
  >- suspend "known_read" >>
  qx_gen_tac `w` >>
  qpat_x_assum `!u v ts. _` (qspecl_then
    [`update_var out w a`,`update_var out w b`,`out INSERT tv`] mp_tac) >>
  simp[supply_state_agree_update, update_var_def]
QED

Resume supply_window_create_halt_run_by[known_read]:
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
  `create_halt_run M fn bb j ts a` by
    (irule create_halt_run_mono >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl [`M`, `out INSERT tv`] >> simp[]) >>
  qpat_x_assum `!u v ts. _` (qspecl_then [`a`,`b`,`ts`] mp_tac) >>
  simp[Abbr `ts`]
QED

Finalise supply_window_create_halt_run_by[local]

Theorem supply_window_create_halt_run[local]:
  wf_function fn /\ fn_inst_wf fn /\
  EVERY label_positions_ok bb.bb_instructions /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb fn'.fn_blocks =
    SOME (supply_block_image pred target split repls bb) /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_inst_idx = t.vs_inst_idx /\
  phi_prefix_length bb.bb_instructions <= s.vs_inst_idx /\
  supply_state_agree fn s t /\
  create_halt_run
    (\fn' i u. lowered_mem_fact eom C fn' i u /\ (X \/ inst_create_size_ok i u))
    fn bb j tv s ==>
  create_halt_run
    (\fn' i u. lowered_mem_fact eom C' fn' i u /\ (X \/ inst_create_size_ok i u)) fn'
    (supply_block_image pred target split repls bb) j tv t
Proof
  strip_tac >>
  irule supply_window_create_halt_run_by >> simp[] >>
  qexistsl_tac
    [`\fn' i u. lowered_mem_fact eom C fn' i u /\ (X \/ inst_create_size_ok i u)`,
     `fn`, `s`] >>
  BETA_TAC >> simp[] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `lowered_mem_fact eom C' fn' i b` by metis_tac[supply_window_fact] >>
  `MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions` by
    (conj_tac >- metis_tac[lookup_block_MEM] >>
     gvs[get_instruction_def, AllCaseEqs(), EL_MEM]) >>
  `!op. MEM op i.inst_operands ==> eval_operand op a = eval_operand op b` by
    (rpt strip_tac >> irule supply_eval_operand_agree >>
     simp[] >> metis_tac[supply_operand_in_fn]) >>
  drule create_size_ok_agree >> metis_tac[]
QED

Triviality supply_window_pin:
  MEM bb fn.fn_blocks /\
  get_instruction bb s.vs_inst_idx = SOME i /\ inst_wf i /\
  supply_state_agree fn s t /\ MEM i.inst_opcode [CREATE; CREATE2] ==>
  s.vs_requests = t.vs_requests /\
  eval_operand (EL 2 i.inst_operands) s = eval_operand (EL 2 i.inst_operands) t
Proof
  strip_tac >>
  conj_tac
  >- (fs[supply_state_agree_def] >>
      qpat_assum `execution_frame s = execution_frame t`
        (mp_tac o Q.AP_TERM `\a. a.vs_requests`) >> simp[execution_frame_def]) >>
  `MEM i bb.bb_instructions` by gvs[get_instruction_def, AllCaseEqs(), EL_MEM] >>
  `2 < LENGTH i.inst_operands` by (Cases_on `i.inst_opcode` >> gvs[MEM, inst_wf_def]) >>
  `MEM (EL 2 i.inst_operands) i.inst_operands` by simp[EL_MEM] >>
  Cases_on `EL 2 i.inst_operands` >>
  simp[eval_operand_def]
  >- metis_tac[supply_operand_in_fn, supply_state_agree_lookup] >>
  fs[supply_state_agree_def] >>
  qpat_assum `execution_frame s = execution_frame t`
    (mp_tac o Q.AP_TERM `\a. a.vs_labels`) >> simp[execution_frame_def]
QED

Triviality supply_state_clip_outcomes:
  supply_state_agree fn a v ==>
  a.vs_call_ctx = v.vs_call_ctx /\
  supply_state_agree fn
    (a with <|vs_gas_readings := a.vs_gas_readings ++ pad;
              vs_outcomes := TAKE (k - LENGTH a.vs_requests) a.vs_outcomes|>)
    (v with <|vs_gas_readings := v.vs_gas_readings ++ pad;
              vs_outcomes := TAKE (k - LENGTH v.vs_requests) v.vs_outcomes|>)
Proof
  simp[supply_state_agree_def, lookup_var_def] >>
  strip_tac >>
  qpat_x_assum `execution_frame a = execution_frame v` mp_tac >>
  simp[execution_frame_def, venom_state_component_equality]
QED

Theorem cfg_cursors_create_halt_exempt:
  !C rounds cells. cfg_norm_cursors C rounds cells ==>
  create_halt_exempt (\fn' i u. lowered_mem_fact eom C8 fn' i u /\ (X \/ inst_create_size_ok i u)) (FST (SND (HD rounds)))
    (SND (FST (HD cells)) with <|
       vs_gas_readings := (SND (FST (HD cells))).vs_gas_readings ++ pad;
       vs_outcomes := TAKE (k - LENGTH (SND (FST (HD cells))).vs_requests)
         (SND (FST (HD cells))).vs_outcomes|>) ==>
  create_halt_exempt (\fn' i u. lowered_mem_fact eom C8 fn' i u /\ (X \/ inst_create_size_ok i u)) (FST (SND (LAST rounds)))
    (SND (FST (LAST cells)) with <|
       vs_gas_readings := (SND (FST (LAST cells))).vs_gas_readings ++ pad;
       vs_outcomes := TAKE (k - LENGTH (SND (FST (LAST cells))).vs_requests)
         (SND (FST (LAST cells))).vs_outcomes|>)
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
  drule_then (qspecl_then [`pad`, `k`] strip_assume_tac) supply_state_clip_outcomes >>
  PURE_REWRITE_TAC [venom_state_fupdcanon] >>
  qpat_assum `create_halt_exempt _ next_fn _ ==> _`
    (match_mp_tac o REWRITE_RULE [venom_state_fupdcanon]) >>
  simp[create_halt_exempt_def] >>
  conj_tac >- metis_tac[] >>
  qexists_tac `j` >>
  irule supply_window_create_halt_run >> simp[] >>
  qexistsl [`C8`, `fn`,
    `a with <|vs_gas_readings := a.vs_gas_readings ++ pad;
               vs_outcomes := TAKE (k - LENGTH a.vs_requests) a.vs_outcomes|>`] >>
  fs[venom_state_fupdcanon] >> metis_tac[]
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
   create_halt_exempt (\fn' i u. lowered_mem_fact eom C8 fn' i u /\ (X \/ inst_create_size_ok i u)) fn8
     (s8 with <|vs_gas_readings := s8.vs_gas_readings ++ pad;
              vs_outcomes := TAKE (k - LENGTH s8.vs_requests) s8.vs_outcomes|>)) ==>
  ~in_static_abort_prefix fn9 s9 ==>
  lowered_mem_ok eom (w2n s9.vs_initial_fmp) C9 fn9 inst9 s9 \/
  create_halt_exempt (\fn' i u. lowered_mem_fact eom C9 fn' i u /\ (X \/ inst_create_size_ok i u)) fn9
    (s9 with <|vs_gas_readings := s9.vs_gas_readings ++ pad;
              vs_outcomes := TAKE (k - LENGTH s9.vs_requests) s9.vs_outcomes|>)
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
  qpat_assum `cfg_norm_cursors C8 current0 current1`
    (mp_tac o MP (Q.SPECL [`C8`, `current0`, `current1`] cfg_cursors_create_halt_exempt)) >>
  fs[venom_state_fupdcanon]
QED

Finalise request_cut_window_evidence_cfg_norm


Overload supply_pinned_fact[local] =
  ``\eom C j RQ SZ fn i st. lowered_mem_fact eom C fn i st /\
      (st.vs_inst_idx = j ==>
        st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ)``

Triviality supply_window_pinned_halt_run:
  wf_function fn /\ fn_inst_wf fn /\
  EVERY label_positions_ok bb.bb_instructions /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb fn'.fn_blocks =
    SOME (supply_block_image pred target split repls bb) /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_inst_idx = t.vs_inst_idx /\
  phi_prefix_length bb.bb_instructions <= s.vs_inst_idx /\
  supply_state_agree fn s t /\
  create_halt_run (supply_pinned_fact eom C j RQ SZ) fn bb j tv s ==>
  create_halt_run (supply_pinned_fact eom C' j RQ SZ) fn'
    (supply_block_image pred target split repls bb) j tv t
Proof
  strip_tac >>
  irule supply_window_create_halt_run_by >> simp[] >>
  qexistsl_tac [`supply_pinned_fact eom C j RQ SZ`, `fn`, `s`] >>
  BETA_TAC >> simp[] >> rpt gen_tac >> strip_tac >>
  conj_tac
  >- metis_tac[supply_window_fact] >>
  strip_tac >>
  `a.vs_inst_idx = j` by simp[] >>
  `MEM bb fn.fn_blocks /\ MEM i.inst_opcode [CREATE; CREATE2]` by
    (simp[MEM] >> metis_tac[lookup_block_MEM]) >>
  drule_all supply_window_pin >> simp[]
QED

Theorem cfg_cursors_pinned_create_halt_run:
  !C rounds cells. cfg_norm_cursors C rounds cells ==>
  !bb.
    lookup_block (SND (FST (HD cells))).vs_current_bb
      (FST (SND (HD rounds))).fn_blocks = SOME bb /\
    create_halt_run (supply_pinned_fact eom C8 j RQ SZ) (FST (SND (HD rounds))) bb j {}
      (SND (FST (HD cells)) with <|
         vs_gas_readings := (SND (FST (HD cells))).vs_gas_readings ++ pad;
         vs_outcomes := TAKE (k - LENGTH (SND (FST (HD cells))).vs_requests)
           (SND (FST (HD cells))).vs_outcomes|>) ==>
  ?bt. (lookup_block (SND (FST (LAST cells))).vs_current_bb
      (FST (SND (LAST rounds))).fn_blocks = SOME bt /\
    create_halt_run (supply_pinned_fact eom C8 j RQ SZ) (FST (SND (LAST rounds))) bt j {}
      (SND (FST (LAST cells)) with <|
         vs_gas_readings := (SND (FST (LAST cells))).vs_gas_readings ++ pad;
         vs_outcomes := TAKE (k - LENGTH (SND (FST (LAST cells))).vs_requests)
           (SND (FST (LAST cells))).vs_outcomes|>)) /\
    (!c. get_instruction bb j = SOME c /\ MEM c.inst_opcode [CREATE; CREATE2] ==>
      get_instruction bt j = SOME c)
Proof
  ho_match_mp_tac cfg_norm_cursors_ind >>
  pure_rewrite_tac [HD, LAST_CONS, FST, SND, NOT_CONS_NIL] >> rpt strip_tac
  >- metis_tac[]
  >- suspend "body"
  >> suspend "split"
QED

Resume cfg_cursors_pinned_create_halt_run[body]:
  `wf_function fn /\ fn_inst_wf fn` by fs[supply_norm_inv_def] >>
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
  `supply_state_agree fn
     (a with <|vs_gas_readings := a.vs_gas_readings ++ pad;
               vs_outcomes := TAKE (k - LENGTH a.vs_requests) a.vs_outcomes|>)
     (v with <|vs_gas_readings := v.vs_gas_readings ++ pad;
               vs_outcomes := TAKE (k - LENGTH v.vs_requests) v.vs_outcomes|>)` by
    (qpat_assum `supply_state_agree fn a v`
       (strip_assume_tac o REWRITE_RULE [supply_state_agree_def]) >>
     qpat_x_assum `execution_frame a = execution_frame v`
       (strip_assume_tac o SIMP_RULE (srw_ss())
          [execution_frame_def, venom_state_component_equality]) >>
     fs[supply_state_agree_def, execution_frame_def, lookup_var_def,
        venom_state_component_equality]) >>
  `!c. get_instruction bb j = SOME c /\ MEM c.inst_opcode [CREATE; CREATE2] ==>
    get_instruction (supply_block_image pred target split repls bb) j = SOME c` by
    (rpt strip_tac >> irule supply_block_image_get_instruction >> rpt conj_tac
     >~ [`label_positions_ok c`]
     >- (`j < LENGTH bb.bb_instructions /\ EL j bb.bb_instructions = c` by
           (Cases_on `j < LENGTH bb.bb_instructions` >> fs[get_instruction_def]) >>
         qpat_assum `EVERY label_positions_ok bb.bb_instructions`
           (qspec_then `j` mp_tac o REWRITE_RULE [EVERY_EL]) >>
         simp[])
     >~ [`~MEM c.inst_opcode [PHI; JMP; JNZ]`]
     >- (qpat_assum `MEM c.inst_opcode [CREATE; CREATE2]`
          (strip_assume_tac o REWRITE_RULE [MEM]) >> fs[MEM])
     >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `!bb. lookup_block _ _ = SOME bb /\ create_halt_run _ _ bb _ _ _ ==> _`
    (qspec_then `supply_block_image pred target split repls bb` mp_tac) >>
  impl_tac >- (conj_tac >- simp[] >>
     mp_tac (Q.INST
       [`s` |-> `a with <|vs_gas_readings := a.vs_gas_readings ++ pad;
                          vs_outcomes := TAKE (k - LENGTH a.vs_requests) a.vs_outcomes|>`,
        `t` |-> `v with <|vs_gas_readings := v.vs_gas_readings ++ pad;
                          vs_outcomes := TAKE (k - LENGTH v.vs_requests) v.vs_outcomes|>`,
        `fn'` |-> `next_fn`, `C` |-> `C8`, `C'` |-> `C8`, `tv` |-> `{}`]
       supply_window_pinned_halt_run) >> simp[]) >>
  disch_then (qx_choose_then `bt` (map_every assume_tac o CONJUNCTS)) >>
  qexists_tac `bt` >>
  conj_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  rpt strip_tac >>
  qpat_assum `!c. get_instruction (supply_block_image _ _ _ _ _) j = SOME c /\ _ ==> _`
    match_mp_tac >>
  conj_tac >- (first_assum match_mp_tac >> conj_tac >> first_assum ACCEPT_TAC) >>
  first_assum ACCEPT_TAC
QED

Resume cfg_cursors_pinned_create_halt_run[split]:
  `ALL_DISTINCT (fn_labels fn)` by fs[supply_norm_inv_def, wf_function_def] >>
  drule_all_then strip_assume_tac active_inst_lookup_distinct >>
  drule_then strip_assume_tac create_halt_window_instruction >>
  gvs[]
QED

Finalise cfg_cursors_pinned_create_halt_run[local]

Theorem request_cut_pinned_window_cfg_norm:
  ctx_pass_stage rpolicy (CFP_Simple VP_CFGNormalization) view C8 C9 /\
  o1_ctx_shape C8 /\ EVERY wf_ssa C8.ctx_functions /\
  cfg_norm_joint_cursors C8 C9 (schedules,current,saved)
    (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 h8)
    (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 h9) /\
  LENGTH s8.vs_requests <= k /\ ~s8.vs_call_ctx.cc_static /\
  lookup_block s8.vs_current_bb fn8.fn_blocks = SOME bb8 /\
  create_halt_run
    (\fn i st. lowered_mem_fact eom C8 fn i st /\
       (st.vs_inst_idx = j ==> st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ))
    fn8 bb8 j {}
    (s8 with <|vs_gas_readings := s8.vs_gas_readings ++ pad;
               vs_outcomes := TAKE (k - LENGTH s8.vs_requests) s8.vs_outcomes|>)
  ==>
  ?bb9. (lookup_block s9.vs_current_bb fn9.fn_blocks = SOME bb9 /\
    create_halt_run
      (\fn i st. lowered_mem_fact eom C9 fn i st /\
         (st.vs_inst_idx = j ==> st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ))
      fn9 bb9 j {}
      (s9 with <|vs_gas_readings := s9.vs_gas_readings ++ pad;
                 vs_outcomes := TAKE (k - LENGTH s9.vs_requests) s9.vs_outcomes|>)) /\
    (!c. get_instruction bb8 j = SOME c /\ MEM c.inst_opcode [CREATE; CREATE2] ==>
      get_instruction bb9 j = SOME c)
Proof
  PairCases_on `current` >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `lowered_mem_fact eom C9 = lowered_mem_fact eom C8` by
    simp[FUN_EQ_THM, lowered_mem_fact_def, lowered_mem_ok_def] >>
  qpat_x_assum `cfg_norm_joint_cursors _ _ _ _ _` mp_tac >>
  simp[cfg_norm_joint_cursors_def] >> strip_tac >>
  qpat_x_assum `EVERY _ schedules` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  disch_then drule >> simp[] >> strip_tac >>
  drule cfg_cursors_pinned_create_halt_run >> simp[] >>
  disch_then (qspecl_then [`pad`, `k`, `j`, `eom`, `SZ`, `RQ`, `C8`] MATCH_MP_TAC) >>
  fs[venom_state_fupdcanon]
QED
