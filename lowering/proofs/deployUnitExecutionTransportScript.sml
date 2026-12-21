(* Restricted raw-FMP transport at the deployment certificate boundary. *)
Theory deployUnitExecutionTransport
Ancestors
  deployUnitExecution rawFmpTransport ptrSafeFmpTransport fragGasOriginFmpTransport
  rawFmpRecursiveTransport unitShapeDefs ctorDeployDefs venomExecSemantics
  venomState venomInst ptrDiscipline fragGasOrigin fragGasOriginPtr list ptrSafeRun
  createSizeExit decodeStopReach decodeAbortBlock fragGasPath fragGasMode fragGasPathMem fragExec
  unitLabelMapIdentity venomExecProofs arithmetic

Theorem deploy_venom_result_rel_raw_fmp_transport:
  raw_fmp_result_rel p i e r r' /\
  deploy_venom_result_rel H tops runtime_bc tx src r ==>
  deploy_venom_result_rel H tops runtime_bc tx src r'
Proof
  Cases_on `r` >> simp[] >> rpt strip_tac >> gvs[] >>
  Cases_on `src` >> gvs[deploy_venom_result_rel_def] >>
  rename1 `INL pair` >> PairCases_on `pair` >>
  gvs[deploy_venom_result_rel_def]
QED

Theorem gas_origin_path_raw_fmp[local]:
  EVERY (\fn. EVERY (\inst. raw_opcode_ok inst.inst_opcode /\
    inst.inst_opcode <> DALLOCA) (fn_insts fn)) ctx.ctx_functions /\
  EVERY (\inst. raw_opcode_ok inst.inst_opcode /\ inst.inst_opcode <> DALLOCA)
    (fn_insts fn) /\
  gas_origin_path memory explicit ctx fn s marks r ==>
  ?r'. raw_fmp_result_rel p i e r r' /\
    gas_origin_path memory explicit ctx fn
      (s with <|vs_fmp := p; vs_initial_fmp := i; vs_call_entry_fmp := e|>) marks r'
Proof
  strip_tac >> irule gas_origin_path_fmp_update_under_transport >>
  (conj_tac >- (rpt strip_tac >>
    irule gas_origin_edge_fmp_update_under_transport >>
    rpt conj_tac
    >- (rpt strip_tac >>
        pure_rewrite_tac[venom_state_fupdcanon] >>
        irule (iffRL (cj 1 (SRULE [LET_THM] mem_safe_defs_fmp_update_under_execution))) >>
        simp[SRULE [] run_defs_fmp_update, SRULE [] eval_phis_fmp_update,
             SRULE [] setup_callee_fmp_update] >>
        gvs[EVERY_MEM] >> metis_tac[])
    >- (rpt strip_tac >> irule (cj 1 gas_events_fmp_update_under_execution) >>
        simp[SRULE [] run_defs_fmp_update, SRULE [] eval_phis_fmp_update,
             SRULE [] setup_callee_fmp_update] >>
        gvs[EVERY_MEM] >> metis_tac[])
    >- (rpt strip_tac >> irule (cj 1 run_defs_fmp_update) >>
        gvs[EVERY_MEM] >> metis_tac[])
    >- simp[eval_phis_fmp_update] >> goal_assum drule)) >> goal_assum drule
QED

Theorem gas_origin_ptr_stop_raw_fmp[local]:
  EVERY (\fn. EVERY (\inst. raw_opcode_ok inst.inst_opcode /\
    inst.inst_opcode <> DALLOCA) (fn_insts fn)) ctx.ctx_functions /\
  EVERY (\inst. raw_opcode_ok inst.inst_opcode /\ inst.inst_opcode <> DALLOCA)
    (fn_insts fn) /\
  ~ctx_has_dalloca ctx /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  decode_stop G tn fn s /\ allocas_from lo s /\
  gas_path ctx fn s 0 (Abort Revert_abort post) /\
  run_from fuel ctx fn s = Abort Revert_abort post /\
  ghost_run F fuel ctx fn PG G tn s = (G',tn') ==>
  ?r'. raw_fmp_result_rel p i e (Abort Revert_abort post) r' /\
    gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG)
      (s with <|vs_fmp := p; vs_initial_fmp := i; vs_call_entry_fmp := e|>,G,tn)
      [] (r',G',tn')
Proof
  strip_tac >>
  qabbrev_tac `t = s with <|vs_fmp := p; vs_initial_fmp := i; vs_call_entry_fmp := e|>` >>
  `lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
   decode_stop G tn fn t /\ allocas_from lo t` by
    (fs[Abbr`t`, SRULE [] decode_stop_fmp_fields, allocas_from_def] >>
     first_assum ACCEPT_TAC) >>
  `EVERY (\inst. raw_opcode_ok inst.inst_opcode /\ inst.inst_opcode <> DALLOCA)
      bb.bb_instructions` by
    (drule venomExecProofsTheory.lookup_block_MEM >> strip_tac >>
     fs[EVERY_MEM, fn_insts_MEM] >> metis_tac[]) >>
  `decode_abort_prefix_at bb s` by metis_tac[decode_stop_at_block] >>
  `exec_block fuel ctx bb s = Abort Revert_abort post` by
    (qpat_assum `decode_abort_prefix_at bb s`
       (mp_tac o MATCH_MP (Q.INST [`fuel` |-> `fuel`, `ctx` |-> `ctx`]
           decode_abort_prefix_exec_block)) >>
     strip_tac >>
     qpat_x_assum `run_from fuel ctx fn s = _` mp_tac >>
     simp[run_from_def]) >>
  `raw_fmp_result_rel p i e (Abort Revert_abort post) (run_from fuel ctx fn t)` by
    (mp_tac (Q.SPECL [`p`, `i`, `e`]
         (Q.SPECL [`fuel`, `ctx`, `bb`, `s`] (cj 2 run_defs_fmp_update))) >>
     rw[Abbr`t`, run_from_def] >>
     Cases_on `exec_block fuel ctx bb
       (s with <|vs_fmp := p; vs_initial_fmp := i; vs_call_entry_fmp := e|>)` >> gvs[] >>
     qexists_tac `e'` >> simp[]) >>
  `ghost_run F fuel ctx fn PG G tn t = (G',tn')` by
    (simp[ghost_run_def] >>
     qsuff_tac `ghost_block F fuel ctx fn PG G tn bb t = ghost_block F fuel ctx fn PG G tn bb s`
     >- (qpat_x_assum `ghost_run F fuel ctx fn PG G tn s = _` mp_tac >>
         simp[ghost_run_def]) >>
     simp[Abbr`t`] >> pure_rewrite_tac[venom_state_fupdcanon] >>
     irule (cj 2 (SRULE [LET_THM] ghost_defs_fmp_update_under_execution)) >>
     simp[SRULE [] run_defs_fmp_update, SRULE [] eval_phis_fmp_update,
          SRULE [] setup_callee_fmp_update, step_inst_non_invoke,
          SRULE [] step_inst_base_fmp_update] >>
     gvs[EVERY_MEM] >> metis_tac[]) >>
  `gas_origin_path T explicit ctx fn s [] (Abort Revert_abort post)` by
    (drule_all decode_stop_at_block >> metis_tac[gas_path_decode_abort_origin]) >>
  `?abort_post. raw_fmp_result_rel p i e (Abort Revert_abort post) (Abort Revert_abort abort_post) /\
    gas_origin_path T explicit ctx fn t [] (Abort Revert_abort abort_post)` by
    (drule_all gas_origin_path_raw_fmp >>
     disch_then (qspecl_then [`p`, `i`, `e`] mp_tac) >>
     simp[Abbr`t`] >> metis_tac[]) >>
  rename1 `gas_origin_path T explicit ctx fn t [] (Abort Revert_abort abort_post)` >>
  `gas_path ctx fn t 0 (Abort Revert_abort abort_post)` by
    (qpat_assum `gas_origin_path T explicit ctx fn t [] _`
       (mp_tac o MATCH_MP gas_origin_path_erase) >>
     simp[gas_marked_path_def] >> metis_tac[gas_path_mem_exec]) >>
  `?other_fuel. run_from other_fuel ctx fn t = Abort Revert_abort abort_post` by
    (irule gas_path_exit >> simp[exit_result_def] >> metis_tac[]) >>
  `run_from fuel ctx fn t = Abort Revert_abort abort_post` by
    (`run_from (fuel + other_fuel) ctx fn t = run_from fuel ctx fn t` by
       (irule gas_run_from_fuel_mono >> conj_tac
        >- (qpat_x_assum `raw_fmp_result_rel _ _ _ _ (run_from _ _ _ _)` mp_tac >>
            simp[] >> strip_tac >> simp[]) >>
        qexists_tac `fuel` >> simp[]) >>
     `run_from (fuel + other_fuel) ctx fn t = Abort Revert_abort abort_post` by
       (irule gas_run_from_fuel_mono >> simp[] >>
        qexists_tac `other_fuel` >> simp[]) >>
     metis_tac[]) >>
  qexists_tac `Abort Revert_abort abort_post` >> simp[] >>
  irule (cj 4 gas_origin_ptr_path_rules) >> simp[] >>
  qexists_tac `fuel` >> simp[]
QED

Theorem gas_origin_ptr_path_raw_fmp[local]:
  EVERY (\fn. EVERY (\inst. raw_opcode_ok inst.inst_opcode /\
    inst.inst_opcode <> DALLOCA) (fn_insts fn)) ctx.ctx_functions /\
  EVERY (\inst. raw_opcode_ok inst.inst_opcode /\ inst.inst_opcode <> DALLOCA)
    (fn_insts fn) /\
  gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG) (s,G,tn) marks (r,G',tn') ==>
  ?r'. raw_fmp_result_rel p i e r r' /\
    gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG)
      (s with <|vs_fmp := p; vs_initial_fmp := i; vs_call_entry_fmp := e|>,G,tn)
      marks (r',G',tn')
Proof
  strip_tac >>
  `~ctx_has_dalloca ctx` by
    (gvs[ctx_has_dalloca_def, EXISTS_MEM, EVERY_MEM] >> metis_tac[]) >>
  irule gas_origin_ptr_path_fmp_update_under_transport >>
  rpt conj_tac
  >- (rpt strip_tac >> irule gas_origin_ptr_stop_raw_fmp >> simp[] >> metis_tac[])
  >- (rpt strip_tac >>
    irule gas_origin_ptr_edge_fmp_update_under_transport >>
    rpt conj_tac
    >- (rpt strip_tac >> pure_rewrite_tac[venom_state_fupdcanon] >>
        irule (iffRL (cj 1 (SRULE [LET_THM] ptr_safe_blocks_fmp_update_under_execution))) >>
        simp[SRULE [] run_defs_fmp_update, SRULE [] eval_phis_fmp_update,
             SRULE [] setup_callee_fmp_update, step_inst_non_invoke,
             SRULE [] step_inst_base_fmp_update] >>
        gvs[EVERY_MEM] >> metis_tac[])
    >- (rpt strip_tac >> pure_rewrite_tac[venom_state_fupdcanon] >>
        irule (cj 1 (SRULE [LET_THM] ghost_defs_fmp_update_under_execution)) >>
        simp[SRULE [] run_defs_fmp_update, SRULE [] eval_phis_fmp_update,
             SRULE [] setup_callee_fmp_update, step_inst_non_invoke,
             SRULE [] step_inst_base_fmp_update] >>
        gvs[EVERY_MEM] >> metis_tac[])
    >- (rpt strip_tac >> pure_rewrite_tac[venom_state_fupdcanon] >>
        irule (iffRL (cj 1 (SRULE [LET_THM] mem_safe_defs_fmp_update_under_execution))) >>
        simp[SRULE [] run_defs_fmp_update, SRULE [] eval_phis_fmp_update,
             SRULE [] setup_callee_fmp_update] >>
        gvs[EVERY_MEM] >> metis_tac[])
    >- (rpt strip_tac >> irule (cj 1 gas_events_fmp_update_under_execution) >>
        simp[SRULE [] run_defs_fmp_update, SRULE [] eval_phis_fmp_update,
             SRULE [] setup_callee_fmp_update] >>
        gvs[EVERY_MEM] >> metis_tac[])
    >- (rpt strip_tac >> irule (cj 1 run_defs_fmp_update) >>
        gvs[EVERY_MEM] >> metis_tac[])
    >- simp[eval_phis_fmp_update] >> goal_assum drule) >>
  goal_assum drule
QED

Theorem gas_origin_ptr_focus_raw_fmp[local]:
  EVERY (\fn. EVERY (\inst. raw_opcode_ok inst.inst_opcode /\
    inst.inst_opcode <> DALLOCA) (fn_insts fn)) ctx.ctx_functions /\
  MEM fn ctx.ctx_functions /\
  gas_origin_ptr_focus F (D,lo,explicit,ctx,fn,PG) (s,G,tn)
    marks (leaf,leaf_pg,leaf_g,leaf_tn,endpoint) ==>
  ?finish'. gas_origin_ptr_focus F (D,lo,explicit,ctx,fn,PG)
    (s with <|vs_fmp := p; vs_initial_fmp := i; vs_call_entry_fmp := e|>,G,tn)
    marks (leaf,leaf_pg,leaf_g,leaf_tn,finish')
Proof
  strip_tac >>
  `~ctx_has_dalloca ctx` by
    (gvs[ctx_has_dalloca_def, EXISTS_MEM, EVERY_MEM] >> metis_tac[]) >>
  irule gas_origin_ptr_focus_fmp_update_under_transport >>
  rpt conj_tac
  >- (rpt strip_tac >>
      gvs[ptr_inst_ok_def, allocas_from_def,
        SRULE [] access_ok_fmp_fields, SRULE [] taint_ok_fmp_fields] >> metis_tac[])
  >- (rpt strip_tac >> irule gas_origin_ptr_path_raw_fmp >>
      simp[] >> qpat_x_assum `EVERY _ ctx.ctx_functions` mp_tac >>
      simp[EVERY_MEM] >> metis_tac[])
  >- (rpt strip_tac >> irule gas_invoke_entry_fmp_update_under_transport >>
      simp[SRULE [] eval_phis_fmp_update, SRULE [] setup_callee_fmp_update,
           SRULE [] eval_operands_fmp_fields])
  >- simp[] >> metis_tac[]
QED

Theorem ptr_safe_blocks_raw_fmp[local]:
  EVERY (\fn. EVERY (\inst. raw_opcode_ok inst.inst_opcode /\
    inst.inst_opcode <> DALLOCA) (fn_insts fn)) ctx.ctx_functions /\
  EVERY (\inst. raw_opcode_ok inst.inst_opcode /\ inst.inst_opcode <> DALLOCA)
    (fn_insts fn) /\ ptr_safe_blocks F D lo fuel ctx fn PG G tn s ==>
  ptr_safe_blocks F D lo fuel ctx fn PG G tn
    (s with <|vs_fmp := p; vs_initial_fmp := i; vs_call_entry_fmp := e|>)
Proof
  strip_tac >> pure_rewrite_tac[venom_state_fupdcanon] >>
  irule (iffRL (cj 3 (SRULE [LET_THM] ptr_safe_blocks_fmp_update_under_execution))) >>
  simp[SRULE [] run_defs_fmp_update, SRULE [] eval_phis_fmp_update,
       SRULE [] setup_callee_fmp_update, step_inst_non_invoke,
       SRULE [] step_inst_base_fmp_update]
QED

Theorem create_size_exit_ok_raw_fmp[local]:
  raw_fmp_result_rel p i e r r' /\ create_size_exit_ok ctx src r ==>
  create_size_exit_ok ctx src r'
Proof
  Cases_on `r` >> simp[] >> rpt strip_tac >>
  gvs[create_size_exit_ok_def, oversized_create_abort_def] >> metis_tac[]
QED

Theorem deploy_certificate_raw_fmp_transport:
  o1_source_unit_ok unit /\ ~ctx_has_dalloca unit.cu_context /\
  deploy_unit_execution_correct_with shadow_ctx marks tops runtime_bc am tx unit s ==>
  deploy_unit_execution_correct_with shadow_ctx marks tops runtime_bc am tx unit
    (s with <|vs_fmp := p; vs_initial_fmp := i; vs_call_entry_fmp := e|>)
Proof
  strip_tac >>
  `EVERY (\fn. EVERY (\inst. raw_opcode_ok inst.inst_opcode /\
      inst.inst_opcode <> DALLOCA) (fn_insts fn)) unit.cu_context.ctx_functions` by
    (rw[EVERY_MEM] >>
     rename1 `MEM func unit.cu_context.ctx_functions` >>
     `no_raw_fmp_ops func` by
       metis_tac[o1PipelineComposeTheory.source_no_raw_fmp_ops] >>
     fs[no_raw_fmp_ops_def, EVERY_MEM, o1_source_unit_ok_def] >>
     metis_tac[cj 1 is_raw_fmp_opcode_def, cj 4 is_raw_fmp_opcode_def]) >>
  gvs[deploy_unit_execution_correct_with_def] >>
  qexists_tac `shadow_func` >> simp[]
  >- (disj1_tac >> qexistsl_tac [`H`, `leaf`, `leaf_pg`, `leaf_g`, `leaf_tn`] >>
      drule_all gas_origin_ptr_focus_raw_fmp >>
      disch_then (assume_tac o SRULE []) >> metis_tac[])
  >- (disj2_tac >> disj1_tac >>
      simp[] >> qexistsl_tac [`H`, `leaf`, `leaf_pg`, `leaf_g`, `leaf_tn`] >>
      drule_all gas_origin_ptr_focus_raw_fmp >>
      disch_then (assume_tac o SRULE []) >> metis_tac[]) >>
  disj2_tac >> disj2_tac >>
  `EVERY (\inst. raw_opcode_ok inst.inst_opcode /\ inst.inst_opcode <> DALLOCA)
      (fn_insts func)` by (gvs[EVERY_MEM] >> metis_tac[]) >>
  drule_all gas_origin_path_raw_fmp >>
  disch_then (qspecl_then [`p`, `i`, `e`]
    (qx_choose_then `r2` strip_assume_tac)) >> gvs[] >>
  qexists_tac `r2` >> simp[] >>
  (conj_tac >- metis_tac[raw_fmp_result_rel_exit]) >>
  (conj_tac >- metis_tac[create_size_exit_ok_raw_fmp]) >>
  gen_tac >> strip_tac >>
  (conj_tac >- metis_tac[deploy_venom_result_rel_raw_fmp_transport]) >>
  gen_tac >>
  qpat_x_assum `!H. valid_horizon _ _ _ _ ==> _` drule >> strip_tac >>
  qpat_x_assum `!fuel. ptr_safe_blocks F _ _ _ _ _ _ _ _ _`
    (qspec_then `fuel` assume_tac) >>
  drule_all ptr_safe_blocks_raw_fmp >>
  disch_then (assume_tac o SRULE []) >> metis_tac[]
QED
