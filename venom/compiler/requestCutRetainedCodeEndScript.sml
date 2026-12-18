Theory requestCutRetainedCodeEnd
Ancestors
  requestCutCfgCodeEnd requestCutReplaySuffix requestCutAbortObservation
  dftGasOracleDefs dftGasInvCrossingProbe dftGasToListReachBoundary dftRunRel dftDefs o1LabelFlowLateDft
  o1PassContract unitShapeDefs venomEffects codegenSymRel codegenEntrySim contextCodegenRel
  frameJointTransition stateFrame venomInst venomState finite_map list words
  requestCutCfgStatic o1CodeEndDftTransport e2eRequestCutDefs staticAbortDefs

(* A CODECOPY guard is evaluated before the stopped walk takes a step. *)
Theorem request_cut_retained_code_end_at:
  cfg_norm_joint_cursors C8 C9 (schedules,current,saved)
    (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 h8)
    (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 h9) /\
  LIST_REL (\fn fn'. fn' = dft_fn fn) C7.ctx_functions C8.ctx_functions /\
  LIST_REL dft_fn_rel C7.ctx_functions C8.ctx_functions /\
  C8.ctx_entry = C7.ctx_entry /\ o1_ctx_shape C7 /\
  ctx_labels_bound C7 initial.vs_labels /\ o1_initial_state_ok initial /\
  initial.vs_fmp = initial.vs_initial_fmp /\ code_layout_valid initial /\
  raw_reachable v7 C7 fn7 inst8 (u with vs_gas_readings := ws) /\ fn8 = dft_fn fn7 /\
  u.vs_current_bb = s8.vs_current_bb /\
  ev_reachable orc initial C7 p d fn7 inst8 u /\
  ev_reachable orc initial C8 p d fn8 inst8 (s8 with vs_gas_readings := initial.vs_gas_readings) /\
  code_end_offset_ok (\ctx fn i s. raw_reachable v7 ctx fn i s /\ LENGTH s.vs_requests <= k) C7 /\
  LENGTH s9.vs_requests <= k /\
  inst9.inst_opcode = CODECOPY /\ inst9.inst_operands = [dst; Var x; sz] /\
  code_end_var fn9 x /\ eval_operand (Var x) s9 = SOME src /\
  FLOOKUP initial.vs_labels "code_end" = SOME (n2w off) ==>
  w2n (src - n2w off) < dimword (:256) DIV 2
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM (Var x) inst9.inst_operands` by simp[] >>
  drule_all_then strip_assume_tac request_cut_cfg_codecopy >>
  qpat_x_assum `inst8 = inst9` SUBST_ALL_TAC >>
  `MEM fn7 C7.ctx_functions` by metis_tac[ev_reachable_function_member] >>
  `o1_fn_shape C7 fn7` by metis_tac[o1_ctx_shape_def, EVERY_MEM] >>
  `EVERY label_positions_ok (fn_insts fn7)` by
    fs[o1_fn_shape_def, fn_shape_ok_def, EVERY_MEM, inst_shape_ok_def] >>
  `code_end_var fn7 x` by metis_tac[dft_code_end_var_reflect] >>
  `u.vs_requests = s8.vs_requests /\ eval_operand (Var x) u = eval_operand (Var x) s8` by
    (mp_tac (Q.INST [`src` |-> `fn7`, `dst` |-> `fn8`,
      `u` |-> `u`,
      `t` |-> `s8 with vs_gas_readings := initial.vs_gas_readings`,
      `inst` |-> `inst9`] request_cut_retained_abort_observation) >>
     impl_tac >- (simp[inv_memory_observation_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     `Eff_MEMORY IN write_effects inst9.inst_opcode` by simp[write_effects_def] >>
     simp[eval_operand_def] >> metis_tac[eval_operand_def]) >>
  `s8.vs_requests = s9.vs_requests` by
    (drule cfg_norm_joint_cursor_execution_frame >>
     disch_then (mp_tac o Q.AP_TERM `\s. s.vs_requests`) >> simp[execution_frame_def]) >>
  `u.vs_labels = initial.vs_labels` by
    (qpat_assum `ev_reachable orc initial C7 _ _ _ _ _`
       (mp_tac o MATCH_MP ev_reachable_labels) >> simp[]) >>
  `FLOOKUP u.vs_labels "code_end" = SOME (n2w off)` by simp[] >>
  qpat_x_assum `code_end_offset_ok _ C7` mp_tac >>
  simp[code_end_offset_ok_def] >>
  disch_then (qspecl_then [`fn7`, `inst9`, `u with vs_gas_readings := ws`,
    `dst`, `x`, `sz`, `src`, `n2w off`] mp_tac) >>
  gvs[eval_operand_def, lookup_var_def]
QED

Theorem selected_stop_codecopy_paired_visit:
  cfg_norm_joint_cursors C8 C9 (schedules,current,saved)
    (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 h8)
    (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 h9) /\
  LIST_REL (\f g. g = dft_fn f) C7.ctx_functions C8.ctx_functions /\
  LIST_REL dft_fn_rel C7.ctx_functions C8.ctx_functions /\
  C8.ctx_entry = C7.ctx_entry /\ o1_ctx_shape C7 /\
  ctx_labels_bound C7 vs0.vs_labels /\ o1_initial_state_ok vs0 /\
  vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0 /\
  (?fn7 u ws. raw_reachable v7 C7 fn7 inst8 (u with vs_gas_readings := ws) /\
    ~in_revert_forward fn7 u /\ fn8 = dft_fn fn7 /\
    u.vs_current_bb = s8.vs_current_bb /\ ev_reachable orc vs0 C7 p d fn7 inst8 u) /\
  (!fn7 u. ev_reachable orc vs0 C7 p d fn7 inst8 u ==> LENGTH u.vs_requests <= k) /\
  ev_reachable orc vs0 C8 p d fn8 inst8 (s8 with vs_gas_readings := vs0.vs_gas_readings) /\
  inst9.inst_opcode = CODECOPY /\ inst9.inst_operands = [dst; Var x; sz] /\
  code_end_var fn9 x /\ eval_operand (Var x) s9 = SOME src ==>
  ?fn7 u. raw_reachable v7 C7 fn7 inst9 u /\ code_end_var fn7 x /\
    eval_operand (Var x) u = SOME src /\ u.vs_labels = s9.vs_labels /\
    u.vs_requests = s9.vs_requests
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?fn7 u ws. raw_reachable v7 C7 fn7 inst8 _ /\ _`
    (qx_choosel_then [`fn7`, `u`, `ws`] (map_every assume_tac o CONJUNCTS)) >>
  `MEM (Var x) inst9.inst_operands` by simp[] >>
  drule_all_then (map_every assume_tac o CONJUNCTS) request_cut_cfg_codecopy >>
  qpat_x_assum `inst8 = inst9` SUBST_ALL_TAC >>
  qpat_assum `ev_reachable orc vs0 C7 p d fn7 inst9 u`
    (assume_tac o MATCH_MP ev_reachable_function_member) >>
  `o1_fn_shape C7 fn7` by fs[o1_ctx_shape_def, EVERY_MEM] >>
  `EVERY label_positions_ok (fn_insts fn7)` by
    fs[o1_fn_shape_def, fn_shape_ok_def, EVERY_MEM, inst_shape_ok_def] >>
  `code_end_var fn7 x` by metis_tac[dft_code_end_var_reflect] >>
  mp_tac (Q.INST [`initial` |-> `vs0`, `src` |-> `fn7`, `dst` |-> `fn8`,
    `t` |-> `s8 with vs_gas_readings := vs0.vs_gas_readings`, `inst` |-> `inst9`]
    request_cut_retained_abort_observation) >>
  impl_tac >- (simp[inv_memory_observation_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN2 (qspec_then `Var x` mp_tac)
    (CONJUNCTS_THEN2 (K all_tac) (qx_choose_then `extra` (map_every assume_tac o CONJUNCTS)))) >>
  simp[eval_operand_def, lookup_var_def] >> disch_then assume_tac >>
  `extra = []` by fs[write_effects_def] >>
  `u.vs_requests = s8.vs_requests` by fs[] >>
  `u.vs_labels = s8.vs_labels` by
    (map_every (fn pat => qpat_assum pat (mp_tac o MATCH_MP ev_reachable_labels))
       [`ev_reachable orc vs0 C7 p d fn7 inst9 u`,
        `ev_reachable orc vs0 C8 p d fn8 inst9 (s8 with vs_gas_readings := vs0.vs_gas_readings)`] >>
     simp[]) >>
  drule_then assume_tac cfg_norm_joint_cursor_execution_frame >>
  `s8.vs_requests = s9.vs_requests /\ s8.vs_labels = s9.vs_labels` by
    (conj_tac
     >- (qpat_assum `execution_frame s8 = execution_frame s9`
           (mp_tac o AP_TERM ``\s. s.vs_requests``) >> simp_tac (srw_ss()) [execution_frame_def]) >>
     qpat_assum `execution_frame s8 = execution_frame s9`
       (mp_tac o AP_TERM ``\s. s.vs_labels``) >> simp_tac (srw_ss()) [execution_frame_def]) >>
  qexistsl_tac [`fn7`, `u with vs_gas_readings := ws`] >>
  fs[eval_operand_def, lookup_var_def]
QED

Theorem selected_stop_codecopy:
  cfg_norm_joint_cursors C8 C9 (schedules,current,saved)
    (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 h8)
    (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 h9) /\
  inst9.inst_opcode = CODECOPY /\ inst9.inst_operands = [dst; Var x; sz] /\
  code_end_var fn9 x /\ eval_operand (Var x) s9 = SOME w /\
  FLOOKUP s9.vs_labels "code_end" = SOME bword /\
  code_end_offset_ok (\ctx fn i s. raw_reachable v7 ctx fn i s /\ request_cut k s) C7 /\
  LENGTH s9.vs_requests <= k /\
  ((?fn7 u. raw_reachable v7 C7 fn7 inst9 u /\ code_end_var fn7 x /\
      eval_operand (Var x) u = SOME w /\ u.vs_labels = s9.vs_labels /\ u.vs_requests = s9.vs_requests) \/
   (LIST_REL (\f g. g = dft_fn f) C7.ctx_functions C8.ctx_functions /\
    LIST_REL dft_fn_rel C7.ctx_functions C8.ctx_functions /\
    C8.ctx_entry = C7.ctx_entry /\ o1_ctx_shape C7 /\
    ctx_labels_bound C7 vs0.vs_labels /\ o1_initial_state_ok vs0 /\
    vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0 /\
    ev_reachable orc vs0 C8 p d fn8 inst8
      (s8 with vs_gas_readings := vs0.vs_gas_readings) /\
    (!a e f i u. ev_reachable orc vs0 C7 a e f i u /\ LENGTH u.vs_requests <= k ==>
       ?ws. raw_reachable v7 C7 f i (u with vs_gas_readings := ws)))) ==>
  (in_static_abort_prefix fn8 s8 /\ in_static_abort_prefix fn9 s9 /\
   !fuel. terminates (ev_context orc fuel C7 vs0) ==>
          ?u. ev_context orc fuel C7 vs0 = Abort ExHalt_abort u) \/
  w2n (w - bword) < dimword (:256) DIV 2
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `(?fn7 u. raw_reachable v7 C7 fn7 inst9 u /\ _) \/ _`
    (DISJ_CASES_THEN2 assume_tac (map_every assume_tac o CONJUNCTS))
  >- (disj2_tac >>
      qpat_assum `?fn7 u. raw_reachable v7 C7 fn7 inst9 u /\ _`
        (qx_choosel_then [`fn7`, `u`] (map_every assume_tac o CONJUNCTS)) >>
      qpat_assum `code_end_offset_ok _ _`
        (qspecl_then [`fn7`,`inst9`,`u`,`dst`,`x`,`sz`,`w`,`bword`] mp_tac o
         REWRITE_RULE [code_end_offset_ok_def]) >>
      impl_tac >- (BETA_TAC >> asm_simp_tac (srw_ss()) [request_cut_def]) >>
      disch_then ACCEPT_TAC) >>
  `MEM (Var x) inst9.inst_operands` by simp[] >>
  drule_all_then (map_every assume_tac o CONJUNCTS) request_cut_cfg_codecopy >>
  `s8.vs_labels = s9.vs_labels` by
    (qpat_assum `cfg_norm_joint_cursors C8 C9 _ _ _`
       (mp_tac o AP_TERM ``\s. s.vs_labels`` o
        MATCH_MP cfg_norm_joint_cursor_execution_frame) >> simp[execution_frame_def]) >>
  `s8.vs_requests = s9.vs_requests` by
    (qpat_assum `cfg_norm_joint_cursors C8 C9 _ _ _`
       (mp_tac o AP_TERM ``\s. s.vs_requests`` o
        MATCH_MP cfg_norm_joint_cursor_execution_frame) >> simp[execution_frame_def]) >>
  mp_tac (Q.INST [`C` |-> `C7`, `C'` |-> `C8`, `initial` |-> `vs0`,
    `inst` |-> `inst8`, `fn'` |-> `fn8`, `t` |-> `s8 with vs_gas_readings := vs0.vs_gas_readings`,
    `p` |-> `p`, `d` |-> `d`, `x` |-> `x`, `orc` |-> `orc`]
    dft_ev_codecopy_source_static_oracle) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[MEM])) >>
  disch_then (DISJ_CASES_THEN2
    (qx_choosel_then [`fn7`,`u`] (map_every assume_tac o CONJUNCTS))
    (map_every assume_tac o CONJUNCTS))
  >- (disj2_tac >>
      `LENGTH u.vs_requests <= k` by fs[] >>
      qpat_assum `!a e f i u. ev_reachable orc vs0 C7 a e f i u /\ _ ==> _`
        (qspecl_then [`p`, `d`, `fn7`, `inst8`, `u`] mp_tac) >>
      (impl_tac >- (BETA_TAC >> asm_rewrite_tac[])) >>
      disch_then (qx_choose_then `ws` assume_tac) >>
      qpat_x_assum `inst8 = inst9` SUBST_ALL_TAC >>
      `eval_operand (Var x) (u with vs_gas_readings := ws) = SOME w` by
        (map_every (fn pat => qpat_assum pat mp_tac)
           [`eval_operand (Var x) u = eval_operand (Var x) _`,
            `eval_operand (Var x) s8 = eval_operand (Var x) s9`,
            `eval_operand (Var x) s9 = SOME w`] >>
         POP_ASSUM_LIST (K ALL_TAC) >> simp[eval_operand_def, lookup_var_def]) >>
      qpat_assum `code_end_offset_ok _ _`
        (qspecl_then [`fn7`,`inst9`,`u with vs_gas_readings := ws`,`dst`,`x`,`sz`,`w`,`bword`]
          mp_tac o REWRITE_RULE [code_end_offset_ok_def]) >>
      impl_tac >- (BETA_TAC >> rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[request_cut_def])) >>
      disch_then ACCEPT_TAC) >>
  disj1_tac >>
  `in_static_abort_prefix fn8 s8` by fs[in_static_abort_prefix_def] >>
  PairCases_on `current` >>
  drule_all_then assume_tac request_cut_cfg_static_prefix >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
