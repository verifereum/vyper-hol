Theory fmpStageFocus
Ancestors
  fmpStageRel fmpRestoreErase fmpRestoreErasePlan fmpReclaimDefs
  fmpAnalysisDefs fmpLedgerProps livenessDefs dfAnalyzeDefs
  o1LowerDloadShared venomExecSemantics venomState venomInst
  list words finite_map option

Definition fmp_frame_rel_at_def:
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored fn fn' PG G tv s t <=>
    let lbl = s.vs_current_bb in
    let idx = s.vs_inst_idx in
    let insts = (case lookup_block lbl fn.fn_blocks of
                   SOME bb => bb.bb_instructions | NONE => []) in
    let erased = strip_dalloca_restores fn in
    let eidx = fmp_erased_index insts idx in
    let live = liveness_analyze erased in
    let plan = fmp_stage_plan infos ctx fn in
    let roots = fmp_stage_roots infos ctx fn in
    fmp_stage_lowered infos ctx runner fn fn' /\
    lbl = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
    t.vs_inst_idx =
      fmp_stage_tidx plan (fmp_stage_root_at infos ctx fn lbl) lbl insts idx +
      (if restored /\ (lbl,idx) IN FDOM plan then 1 else 0) /\
    fmp_env_rel sm fn (live_vars_at live lbl eidx) G tv s t /\
    fmp_params_rel sm PG s t /\
    s.vs_call_ctx = t.vs_call_ctx /\ s.vs_tx_ctx = t.vs_tx_ctx /\
    s.vs_block_ctx = t.vs_block_ctx /\
    s.vs_data_section = t.vs_data_section /\ s.vs_labels = t.vs_labels /\
    s.vs_code = t.vs_code /\ s.vs_prev_hashes = t.vs_prev_hashes /\
    w2n s.vs_initial_fmp = raw0 /\ w2n t.vs_initial_fmp = fmp0 /\
    (fn_is_context_entry ctx fn /\
     (roots = [] \/ fmp_stage_before_root infos ctx fn lbl idx) ==>
       fmp_frontier_rel fmp0 raw0 lo s.vs_fmp) /\
    elo <= lo /\
    eb <= w2n s.vs_fmp /\
    (!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==>
       (eb <= b <=> elo <= c) /\ (b < eb ==> c + z <= elo /\ b + z <= eb)) /\
    (case roots of
       [] => lo = elo
     | _ =>
       ?env states st stack.
         fmp_base_analyze (fn_insts erased) = SOME env /\
         fmp_reclaim_states infos erased = SOME states /\
         df_at NONE states lbl eidx = SOME st /\
         stack = (if restored /\
                     (EL idx insts).inst_opcode <> SETFMP
                  then SND (fmp_pop_at infos erased live env
                          (lbl,eidx) (EL idx insts) st)
                  else st.frs_stack) /\
         fmp_frame_covers sm env eb lo
           (DRESTRICT G (set (live_vars_at live lbl eidx))) /\
         (if fmp_stage_before_root infos ctx fn lbl idx then
            lo = elo /\ stack = [] /\
            (fn_is_context_entry ctx fn ==> fmp0 = elo) /\
            (~fn_is_context_entry ctx fn ==>
               fmp_frontier_rel elo eb lo s.vs_fmp /\
               LENGTH s.vs_params = LENGTH (fn_user_param_insts fn) /\
               LENGTH s.vs_params < LENGTH t.vs_params /\
               EL (LENGTH s.vs_params) t.vs_params = n2w elo)
          else
            lookup_var runner t = SOME (n2w lo) /\
            ?regions.
              fmp_ledger_ok (fn_insts fn) env t lo regions /\
              MAP (\r. r.fr_mark) regions = stack /\
              EVERY (\r. elo <= r.fr_lo) regions /\
              fmp_ledger_link sm eb lo regions /\
              (if fn_is_context_entry ctx fn then
                 fmp_entry_floor_witness infos ctx runner fn fn' fmp0 lbl seed /\
                 fmp_stage_frontier infos fn erased env (live_vars_at live lbl eidx)
                   sm seed raw0 lo regions s.vs_fmp /\
                 EVERY (\r. seed <= r.fr_lo) regions /\
                 fmp_ledger_source_marks seed raw0 s regions
               else
                 fmp_stage_frontier infos fn erased env (live_vars_at live lbl eidx)
                   sm elo eb lo regions s.vs_fmp /\
                 fmp_ledger_source_marks elo eb s regions)))
End

Theorem fmp_frame_rel_at_iff:
  fmp_frame_rel sm fmp0 raw0 eb elo lo restored fn fn' PG G tv s t <=>
    ?infos ctx runner seed.
      fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
        fn fn' PG G tv s t
Proof
  PURE_REWRITE_TAC [fmp_frame_rel_def, fmp_frame_rel_at_def, LET_THM] >>
  NTAC 3 (AP_TERM_TAC >> ABS_TAC) >>
  Cases_on `fmp_stage_roots infos ctx fn` >>
  Cases_on `fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx` >>
  Cases_on `fn_is_context_entry ctx fn` >>
  simp[GSYM PULL_EXISTS] >>
  metis_tac[]
QED

Definition fmp_focus_rel_at_def:
  fmp_focus_rel_at infos ctx runner seed D sm fmp0 raw0 eom eb elo lo
      restored fn fn' PG G tn s t floor <=>
    fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\
    fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
      fn fn' PG G tn.t_var s t /\
    (case floor of
       NONE => sm = FEMPTY
     | SOME n => fmp_sites_ok sm n raw0 lo s.vs_fmp) /\
    ld_memory_agree (fmp_ld_sites sm) (fmp_memory_ceiling eom floor)
      tn.t_mem s.vs_memory t.vs_memory /\
    ld_shared_agree D s.vs_call_ctx.cc_address tn s t /\
    s.vs_returndata = t.vs_returndata /\ s.vs_halted = t.vs_halted
End

Theorem fmp_stage_rel_focus_iff:
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts <=>
    ?fn' floor infos ctx runner seed.
      lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
      fmp_focus_rel_at infos ctx runner seed D sm fmp0 raw0 eom
        (fmp_frame_base raw0 stk) (fmp_frame_lo fmp0 ts) lo
        restored fn fn' PG G tn s t floor /\
      fmp_saved_rel C' sm fmp0 raw0 stk ts /\
      fmp_locked_floor C' fmp0 raw0 fn s lo stk ts floor
Proof
  simp[fmp_stage_rel_def, fmp_focus_rel_at_def, fmp_frame_rel_at_iff] >>
  metis_tac[]
QED
