(*
 *   fmp_stage_result  - related exec_block results
 *   fmp_invoke_sim    - an INVOKE step is simulated
 *)
Theory fmpStageRelWithMarks
Ancestors
  fmpStageRel fmpStageReclaimSound venomPassDispatcher

Definition fmp_frame_rel_with_marks_def:
  fmp_frame_rel_with_marks sm fmp0 raw0 eb elo lo restored fn fn' PG G tv s t <=>
    ?infos ctx runner.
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
                   ?seed. fmp_entry_floor_witness infos ctx runner fn fn' fmp0 lbl seed /\
                          fmp_stage_frontier infos fn erased env (live_vars_at live lbl eidx)
                            sm seed raw0 lo regions s.vs_fmp /\
                          EVERY (\r. seed <= r.fr_lo) regions /\
                          fmp_ledger_source_marks seed raw0 s regions
                 else
                   fmp_stage_frontier infos fn erased env (live_vars_at live lbl eidx)
                     sm elo eb lo regions s.vs_fmp /\
                   fmp_ledger_source_marks elo eb s regions)))
End

Definition fmp_saved_rel_with_marks_def:
  (fmp_saved_rel_with_marks C' sm fmp0 raw0 [] [] <=> T) /\
  (fmp_saved_rel_with_marks C' sm fmp0 raw0 (f::stk) ((t,lo)::ts) <=>
     (?fn'. lookup_function f.cf_fn.fn_name C'.ctx_functions = SOME fn' /\
        fmp_frame_rel_with_marks sm fmp0 raw0 (fmp_frame_base raw0 stk)
          (fmp_frame_lo fmp0 ts) lo T f.cf_fn fn' f.cf_params f.cf_prov
          f.cf_tvar f.cf_state t) /\
     f.cf_state.vs_halted = t.vs_halted /\
     fmp_saved_rel_with_marks C' sm fmp0 raw0 stk ts) /\
  (fmp_saved_rel_with_marks C' sm fmp0 raw0 [] (_::_) <=> F) /\
  (fmp_saved_rel_with_marks C' sm fmp0 raw0 (_::_) [] <=> F)
End

Definition fmp_stage_rel_with_marks_def:
  fmp_stage_rel_with_marks D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts <=>
    fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\
    (?fn'. lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
       fmp_frame_rel_with_marks sm fmp0 raw0 (fmp_frame_base raw0 stk)
         (fmp_frame_lo fmp0 ts) lo restored fn fn' PG G tn.t_var s t) /\
    fmp_saved_rel_with_marks C' sm fmp0 raw0 stk ts /\
    (?floor. fmp_locked_floor C' fmp0 raw0 fn s lo stk ts floor /\
       (case floor of
          NONE => sm = FEMPTY
        | SOME seed => fmp_sites_ok sm seed raw0 lo s.vs_fmp) /\
       ld_memory_agree (fmp_ld_sites sm) (fmp_memory_ceiling eom floor)
         tn.t_mem s.vs_memory t.vs_memory) /\
    ld_shared_agree D s.vs_call_ctx.cc_address tn s t /\
    s.vs_returndata = t.vs_returndata /\ s.vs_halted = t.vs_halted
End

Theorem fmp_frame_rel_with_marks_imp:
  fmp_frame_rel_with_marks sm fmp0 raw0 eb elo lo restored fn fn' PG G tv s t ==>
  fmp_frame_rel sm fmp0 raw0 eb elo lo restored fn fn' PG G tv s t
Proof
  simp[fmp_frame_rel_with_marks_def, fmp_frame_rel_def] >> strip_tac >>
  qexistsl_tac [`infos`, `ctx`, `runner`] >> simp[] >>
  Cases_on `fmp_stage_roots infos ctx fn` >> fs[]
  >- (rpt strip_tac >> res_tac >> simp[]) >>
  conj_tac >- (rpt strip_tac >> res_tac >> simp[]) >>
  Cases_on `fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx` >> gvs[] >>
  qexists_tac `regions` >> simp[] >>
  Cases_on `fn_is_context_entry ctx fn` >> gvs[] >>
  qexists_tac `seed` >> simp[]
QED

Triviality fmp_saved_rel_with_marks_imp:
  !stk ts. fmp_saved_rel_with_marks C' sm fmp0 raw0 stk ts ==>
           fmp_saved_rel C' sm fmp0 raw0 stk ts
Proof
  Induct >> Cases_on `ts` >> simp[fmp_saved_rel_with_marks_def, fmp_saved_rel_def] >>
  rename1 `_ (_ :: _) (saved :: _)` >> PairCases_on `saved` >>
  simp[fmp_saved_rel_with_marks_def, fmp_saved_rel_def] >>
  metis_tac[fmp_frame_rel_with_marks_imp]
QED

Theorem fmp_stage_rel_with_marks_imp:
  fmp_stage_rel_with_marks D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts ==>
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts
Proof
  simp[fmp_stage_rel_with_marks_def, fmp_stage_rel_def] >>
  metis_tac[fmp_frame_rel_with_marks_imp, fmp_saved_rel_with_marks_imp]
QED

(* Why: what exec_block of a related point gives, as run_blocks and the
   INVOKE step consume it: a halt or abort related by dead_result_rel; a
   RET at a related point, returning the same values (they carry no
   provenance, so the relation makes them equal) in its unchanged state;
   or a jump from a related point, past its restores, to the same block. *)
Definition fmp_stage_result_def:
  fmp_stage_result D C C' vs fmp0 raw0 eom stk PG fn ts r r' <=>
    case r of
      Halt se => dead_result_rel D r r'
    | Abort ab se => dead_result_rel D r r' /\
        (ab = Revert_abort /\ se.vs_returndata = [] ==>
         !ab' te. r' = Abort ab' te ==> te.vs_returndata = []) /\
        !ab' te. r' = Abort ab' te ==>
          LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
    | Error e => F
    | IntRet ir se =>
        ?ri sr G tn sm lo tr fn' ri' kr jr.
          ri.inst_opcode = RET /\ active_inst fn ri sr /\
          frame_reachable vs C stk PG G tn fn ri sr /\
          fmp_stage_rel_with_marks D C' sm fmp0 raw0 eom T stk PG G tn fn sr lo tr ts /\
          lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
          active_inst fn' ri' tr /\
          step_inst kr C ri sr = IntRet ir se /\ se = sr /\
          step_inst kr C' ri' tr = IntRet jr tr /\ r' = IntRet jr tr /\
          jr.iret_values = ir.iret_values /\
          ir.iret_adopt_fmp = NONE /\ jr.iret_adopt_fmp = NONE
    | OK se =>
        ?bi sb G tn sm lo tb fn' bi' kb te.
          MEM bi.inst_opcode [JMP; JNZ; DJMP] /\ active_inst fn bi sb /\
          frame_reachable vs C stk PG G tn fn bi sb /\
          fmp_stage_rel_with_marks D C' sm fmp0 raw0 eom T stk PG G tn fn sb lo tb ts /\
          lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
          active_inst fn' bi' tb /\
          step_inst kb C bi sb = OK se /\ step_inst kb C' bi' tb = OK te /\
          r' = OK te /\ ~se.vs_halted /\ ~te.vs_halted /\
          se.vs_current_bb = te.vs_current_bb /\
          se.vs_prev_bb = te.vs_prev_bb
End

(* Why: the INVOKE case of the runner induction (run_defs_ind's step_inst
   predicate): from a related point past the INVOKE's restores, the target
   INVOKE matches the source one, returning to a related point with the
   same runner, on the source's fuel; the site map may change across the
   call. *)
Definition fmp_invoke_sim_def:
  fmp_invoke_sim rpolicy D C C' vs vs' fmp eom k inv s <=>
    !stk PG G tn fn sm lo t ts fn' inv' r.
      fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\ ~s.vs_halted /\
      frame_reachable vs C stk PG G tn fn inv s /\ active_inst fn inv s /\
      inv.inst_opcode = INVOKE /\
      fmp_stage_rel_with_marks D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom T
        stk PG G tn fn s lo t ts /\
      lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
      active_inst fn' inv' t /\
      step_inst k C inv s = r /\ terminates r ==>
      ?r'.
        step_inst k C' inv' t = r' /\
        case r of
          OK s1 =>
            ?t1 tn1 next sm1.
              r' = OK t1 /\
              active_inst fn next (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
              frame_reachable vs C stk PG
                (DRESTRICT G (COMPL (set inv.inst_outputs))) tn1 fn next
                (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
              fmp_stage_rel_with_marks D C' sm1 (w2n vs'.vs_initial_fmp) (w2n fmp) eom F
                stk PG (DRESTRICT G (COMPL (set inv.inst_outputs))) tn1 fn
                (s1 with vs_inst_idx := SUC s.vs_inst_idx) lo
                (t1 with vs_inst_idx := SUC t.vs_inst_idx) ts
        | Halt se => dead_result_rel D r r'
        | Abort ab se => dead_result_rel D r r' /\
            (ab = Revert_abort /\ se.vs_returndata = [] ==>
             !ab' te. r' = Abort ab' te ==> te.vs_returndata = []) /\
            !ab' te. r' = Abort ab' te ==>
              LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
        | _ => F
End
