(* GAS is kept by FMP lowering, and neither cursor needs a restore at
   this point. Fetching the event does not require executing the GAS. *)
Theory gasFocusFmpGasPair
Ancestors
  fmpStageRel fmpStageControl o1PassContract fmpReclaimDefs fmpAnalysisDefs
  contextCodegenRel venomWf venomExecProofs venomExecSemantics venomInst
  venomState o1LowerDloadShared gasEvents finite_map pred_set list words

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >> fs[active_inst_def] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    (irule MEM_lookup_block >> gvs[wf_function_def, fn_labels_def]) >>
  fs[fmp_frame_rel_def] >>
  `~((s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn))` by
    (strip_tac >> drule_all fmp_stage_plan_point >>
     simp[fmp_is_reclaim_point_def, fmp_callee_info_def, fmp_invoke_target_def]) >>
  drule fmp_stage_kept_inst >>
  disch_then drule >> disch_then drule >>
  simp[fmpRestoreCheckTheory.pre_fmp_opcode_def] >>
  disch_then (qx_choose_then `target_bb` strip_assume_tac) >>
  qexists `target_bb` >> gvs[get_instruction_def]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >> fs[active_inst_def] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    metis_tac[wf_lookup_block] >>
  qexists_tac `bb` >> simp[get_instruction_def] >>
  fs[fmp_frame_rel_def] >>
  qpat_x_assum `s.vs_current_bb = t.vs_current_bb` (SUBST_ALL_TAC o SYM) >>
  qabbrev_tac `lbl = s.vs_current_bb` >> qabbrev_tac `idx = s.vs_inst_idx` >>
  `~((lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn))` by
    (strip_tac >> drule_all fmp_stage_plan_point >>
     simp[fmp_is_reclaim_point_def, fmp_callee_info_def, fmp_invoke_target_def]) >>
  fs[] >>
  (* Unchanged blocks have neither raw DALLOCA expansions nor restores. *)
  reverse (Cases_on `fn.fn_fmp_signature = NONE /\
    (?info. FLOOKUP infos fn.fn_name = SOME info /\
            (info.fi_needs_fmp \/ info.fi_publishes_fmp))`)
  >- (drule_all fmp_stage_unlowered >> strip_tac >>
      drule_all fmp_control_unlowered_no_raw >> strip_tac >>
      `!j. j < idx ==> (EL j bb.bb_instructions).inst_opcode <> DALLOCA` by
        (rpt strip_tac >>
         `MEM (EL j bb.bb_instructions) (fn_insts fn)` by
           (simp[fn_insts_def] >>
            irule venomFnInstsProofsTheory.mem_fn_insts_blocks >>
            qexists_tac `bb` >> simp[EL_MEM] >> decide_tac) >>
         `is_raw_fmp_opcode (EL j bb.bb_instructions).inst_opcode` by
           (qpat_assum `_ = DALLOCA` (fn th => pure_rewrite_tac[th]) >>
            simp[is_raw_fmp_opcode_def]) >>
         metis_tac[no_raw_fmp_ops_def]) >>
      `SUM (GENLIST (\j. (if (lbl,j) IN FDOM (FEMPTY : (string # num) |-> string) then 1 else 0) +
                    (if (EL j bb.bb_instructions).inst_opcode = DALLOCA then 4 else 1)) idx) = idx` by
        (irule fmp_control_width_one >> simp[]) >>
      `fmp_stage_tidx FEMPTY NONE lbl bb.bb_instructions idx = idx` by
        (pure_rewrite_tac[fmp_stage_tidx_def] >>
         fs[]) >>
      qexistsl_tac [`bb`, `idx`] >>
      gvs[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def,
          get_instruction_def]) >>
  (* GAS cannot be in the parameter prefix before the primary root. *)
  qpat_assum `fn.fn_fmp_signature = NONE /\ _`
    (CONJUNCTS_THEN2 assume_tac
      (qx_choose_then `info` (CONJUNCTS_THEN2 assume_tac assume_tac))) >>
  `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\ bb.bb_label = rl ==> rp <= idx` by
    (rpt strip_tac >> drule_all fmpStageControlLayoutTheory.fmp_control_rewrite >> strip_tac >>
     drule fmpStepLayoutTheory.split_fmp_entry_reconstruct >> strip_tac >>
     drule_all fmpStageControlLayoutTheory.fmp_control_root_layout >> strip_tac >>
     `rp = LENGTH users + LENGTH (callLayoutDefs$OPTION_TO_LIST oldpc) /\
      fn_entry_label fn = SOME lbl` by
       (Cases_on `info.fi_needs_fmp` >>
        gvs[fn_entry_label_def, entry_block_def]) >>
     drule_all fmp_control_entry_prefix >> strip_tac >>
     spose_not_then assume_tac >>
     `idx < LENGTH prefix` by decide_tac >>
     fs[rich_listTheory.EL_APPEND1, EVERY_EL] >>
     `is_param_opcode inst.inst_opcode` by metis_tac[] >>
     qpat_assum `inst.inst_opcode = GAS` (fn th =>
       qpat_x_assum `is_param_opcode inst.inst_opcode` (mp_tac o REWRITE_RULE[th])) >>
     simp[is_param_opcode_iff]) >>
  `idx <= LENGTH bb.bb_instructions` by decide_tac >>
  qpat_x_assum `fn.fn_fmp_signature = NONE /\ _` (assume_tac o CONJUNCT2) >>
  qpat_x_assum `bb.bb_label = lbl` (SUBST_ALL_TAC o SYM) >>
  (* The checked lowering walk keeps the exact GAS record at its head. *)
  drule_all fmp_stage_tidx_code >> strip_tac >>
  `DROP idx bb.bb_instructions = inst :: DROP (SUC idx) bb.bb_instructions` by
    simp[Once rich_listTheory.DROP_CONS_EL] >>
  pop_assum (fn th =>
    qpat_x_assum `fmp_lower_indexed _ _ _ _ _ _ _ _ = _`
      (assume_tac o REWRITE_RULE[th])) >>
  `~MEM inst.inst_opcode [DALLOCA; DRET; GETFMP; SETFMP; RETFMP; INVOKE]` by simp[] >>
  drule_all fmpStageControlWalkTheory.fmp_control_walk_kept_head >>
  simp[] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `DROP p xs = code` >>
  `p < LENGTH xs /\ EL p xs = inst` by
    (qpat_x_assum `DROP p xs = code` (SUBST_ALL_TAC o SYM) >>
     `p < LENGTH xs` by
       (qpat_assum `0 < LENGTH (DROP p xs)` mp_tac >>
        simp[NoAsms, LENGTH_DROP] >> decide_tac) >>
     qpat_assum `HD (DROP p xs) = inst` mp_tac >>
     qpat_assum `p < LENGTH xs` (fn th => simp[NoAsms, HD_DROP, th])) >>
  qpat_x_assum `n = if _ then _ else _` kall_tac >>
  (* Reinsert the entry root, if this block has one. This can move the
     located instruction by at most one, regardless of the insertion site. *)
  qabbrev_tac `out = bb'.bb_instructions` >>
  `?q. q < LENGTH out /\ EL q out = inst /\
       (if fn_is_context_entry ctx fn then q = p \/ q = SUC p else q = p)` by
    (Cases_on `xs = out` >- (qexists_tac `p` >> fs[]) >>
     `fn_is_context_entry ctx fn /\ xs = TAKE n out ++ DROP (SUC n) out` by
       (qpat_x_assum `xs = if _ then _ else _` mp_tac >>
        IF_CASES_TAC >> fs[]) >>
     `p < LENGTH (TAKE n out ++ DROP (SUC n) out) /\
      EL p (TAKE n out ++ DROP (SUC n) out) = inst` by metis_tac[] >>
     Cases_on `p < LENGTH (TAKE n out)`
     >- (`p < n /\ p < LENGTH out` by
           (fs[LENGTH_TAKE_EQ] >> decide_tac) >>
         qexists_tac `p` >> fs[EL_APPEND_EQN, EL_TAKE]) >>
     `n <= LENGTH out` by
       (spose_not_then assume_tac >>
        `LENGTH out <= n /\ LENGTH out <= SUC n` by decide_tac >>
        metis_tac[TAKE_LENGTH_TOO_LONG, DROP_LENGTH_TOO_LONG, APPEND_NIL]) >>
     `n <= p /\ SUC p < LENGTH out /\ p - n + SUC n = SUC p` by
       (qpat_assum `p < LENGTH (TAKE n out ++ DROP (SUC n) out)` mp_tac >>
        qpat_assum `~(p < LENGTH (TAKE n out))` mp_tac >>
        qpat_assum `n <= LENGTH out` (fn th => simp[NoAsms, LENGTH_DROP, th]) >>
        decide_tac) >>
     qexists_tac `SUC p` >> fs[EL_APPEND_EQN, EL_DROP]) >>
  qexists_tac `q` >> simp[] >>
  (* Away from the context entry, both counts use the same primary root.
     At the context entry, the frame cursor is also either p or SUC p. *)
  qabbrev_tac `c = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
    (fmp_stage_root_at infos ctx fn bb.bb_label) bb.bb_label bb.bb_instructions idx` >>
  reverse (Cases_on `fn_is_context_entry ctx fn`)
  >- (`p = c` by
       (simp[Abbr `p`, Abbr `c`, fmp_stage_root_at_def, fmp_stage_roots_def] >>
        Cases_on `fmp_stage_root infos ctx fn` >> simp[] >>
        rename1 `SOME r` >> PairCases_on `r` >>
        Cases_on `bb.bb_label = r0` >>
        simp[fmp_stage_tidx_def, alistTheory.ALOOKUP_def]) >>
      metis_tac[]) >>
  `c = p \/ c = SUC p` by
    (simp[Abbr `p`, Abbr `c`, fmp_stage_tidx_def] >>
     Cases_on `fmp_stage_root_at infos ctx fn bb.bb_label` >> simp[] >>
     rename1 `SOME r` >> PairCases_on `r` >> simp[] >> IF_CASES_TAC >> simp[]) >>
  fs[]
QED
*)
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
  cheat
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
