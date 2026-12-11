(* GAS is kept by FMP lowering, and neither cursor needs a restore at
   this point. Fetching the event does not require executing the GAS. *)
Theory gasFocusFmpGasPair
Ancestors
  fmpStageRel fmpStageControl o1PassContract fmpReclaimDefs fmpAnalysisDefs
  contextCodegenRel venomWf venomExecProofs venomExecSemantics venomInst
  venomState o1LowerDloadShared gasEvents finite_map pred_set list words

Theorem fmp_gas_pair_fetch[local]:
  wf_function fn /\ active_inst fn inst s /\ inst.inst_opcode = GAS /\
  fmp_frame_rel sm fmp0 raw0 eb elo lo restored fn fn' PG G tv s t ==>
  ?bb bb' q.
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    get_instruction bb s.vs_inst_idx = SOME inst /\
    get_instruction bb' q = SOME inst /\
    (q = t.vs_inst_idx \/ q = SUC t.vs_inst_idx \/ SUC q = t.vs_inst_idx)
Proof
  strip_tac >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = inst` by
    (gvs[active_inst_def] >> metis_tac[wf_lookup_block]) >>
  qpat_x_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [fmp_frame_rel_def, LET_THM]) >>
  qpat_x_assum `s.vs_current_bb = t.vs_current_bb` (SUBST_ALL_TAC o SYM) >>
  qabbrev_tac `lbl = s.vs_current_bb` >> qabbrev_tac `idx = s.vs_inst_idx` >>
  `~((lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn))` by
    (strip_tac >> drule_all fmp_stage_plan_point >>
     simp[fmp_is_reclaim_point_def, fmp_callee_info_def, fmp_invoke_target_def]) >>
  `~MEM inst.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM] /\ pre_fmp_opcode inst.inst_opcode` by
    simp[fmpRestoreCheckTheory.pre_fmp_opcode_def] >>
  mp_tac (Q.INST [`lbl` |-> `lbl`, `idx` |-> `idx`] fmp_stage_kept_inst) >>
  impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
  `shift = 0 \/ shift = 1` by (qpat_assum `shift = if _ then _ else _` mp_tac >> rw[]) >>
  `t.vs_inst_idx = i \/ t.vs_inst_idx = SUC i` by
    (qpat_assum `t.vs_inst_idx = _` mp_tac >>
     qpat_assum `i = _` (fn th => once_rewrite_tac[th]) >>
     simp[] >>
     Cases_on `fn_is_context_entry ctx fn`
     >- (Cases_on `fmp_stage_root_at infos ctx fn lbl` >> simp[fmp_stage_tidx_def] >>
         rename1 `fmp_stage_root_at infos ctx fn lbl = SOME p` >> PairCases_on `p` >>
         Cases_on `lbl = p0 /\ p1 <= idx` >> simp[fmp_stage_tidx_def]) >>
     simp[fmp_stage_root_at_def, fmp_stage_roots_def] >>
     Cases_on `fmp_stage_root infos ctx fn` >> simp[fmp_stage_tidx_def] >>
     rename1 `fmp_stage_root infos ctx fn = SOME p` >> PairCases_on `p` >>
     Cases_on `lbl = p0` >> simp[fmp_stage_tidx_def, alistTheory.ALOOKUP_def]) >>
  qexistsl_tac [`bb`, `bb'`, `i + shift`] >>
  simp[get_instruction_def] >>
  metis_tac[arithmeticTheory.ADD_CLAUSES]

QED

Theorem fmp_gas_pair_step[local]:
  s.vs_gas_readings = t.vs_gas_readings /\ inst.inst_opcode = GAS /\
  step_inst k C inst s = OK s1 ==>
  ?out x rs t1.
    inst.inst_outputs = [out] /\
    (x,rs) = (case s.vs_gas_readings of [] => (0w,[]) | h::tl => (h,tl)) /\
    s1 = update_var out x (s with vs_gas_readings := rs) /\
    t1 = update_var out x (t with vs_gas_readings := rs) /\
    (!k'. step_inst k' C' inst t = OK t1)
Proof
  strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs] >>
  simp[exec_gas_def, AllCaseEqs()] >> strip_tac >>
  Cases_on `s.vs_gas_readings`
  >- gvs[venom_state_component_equality, update_var_def] >>
  gvs[]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >> fs[fmp_stage_rel_def] >>
  drule fmpAnalysisPropsTheory.lookup_function_name >> strip_tac >>
  drule_all fmp_gas_pair_fetch >>
  disch_then (qx_choose_then `bb` (qx_choose_then `bb'` strip_assume_tac)) >>
  qexistsl [`bb`, `bb'`] >> simp[gas_events_step_def] >>
  rpt strip_tac >>
  `s.vs_gas_readings = t.vs_gas_readings` by metis_tac[ld_shared_gas_readings] >>
  drule_all fmp_gas_pair_step >> simp[]
QED
*)
Theorem focus_fmp_gas_pair:
  wf_function fn /\ active_inst fn inst s /\ inst.inst_opcode = GAS /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' ==>
  ?bb bb' q.
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    get_instruction bb s.vs_inst_idx = SOME inst /\
    get_instruction bb' q = SOME inst /\
    fn'.fn_name = fn.fn_name /\
    (!k. gas_events_step k C fn.fn_name inst s = [(fn.fn_name,inst.inst_id)]) /\
    (!k'. gas_events_step k' C' fn'.fn_name inst t = [(fn.fn_name,inst.inst_id)]) /\
    (!k s1. step_inst k C inst s = OK s1 ==>
      ?out x rs t1.
        inst.inst_outputs = [out] /\
        (x,rs) = (case s.vs_gas_readings of [] => (0w,[]) | h::tl => (h,tl)) /\
        s1 = update_var out x (s with vs_gas_readings := rs) /\
        t1 = update_var out x (t with vs_gas_readings := rs) /\
        (!k'. step_inst k' C' inst t = OK t1))
Proof
  strip_tac >> fs[fmp_stage_rel_def] >>
  `fn'.fn_name = fn.fn_name` by metis_tac[fmpAnalysisPropsTheory.lookup_function_name] >>
  drule_all fmp_gas_pair_fetch >>
  disch_then (qx_choose_then `bb` (qx_choose_then `bb'` (qx_choose_then `q` strip_assume_tac))) >>
  qexistsl_tac [`bb`, `bb'`, `q`] >> simp[gas_events_step_def] >>
  rpt strip_tac >>
  `s.vs_gas_readings = t.vs_gas_readings` by metis_tac[ld_shared_gas_readings] >>
  drule_all fmp_gas_pair_step >> simp[]
QED
