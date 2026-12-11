(* RETPC expansion progress; packaging interfaces are hypotheses. *)
Theory fmpStageCoverPointRetpc
Ancestors
  fmpStageRelWithMarks
  fmpStageCoverInv fmpStageCoverBack fmpStageCoverMem
  fmpStageRetpcMarks fmpStageFmpStepsRetpcControl fmpStageOpBase fmpStageControl fmpStageRel
  ptrDiscipline contextCodegenRel venomStepProps venomExecSemantics
  venomExecProps venomInstProps venomState venomInst finite_map words list

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  rpt strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  drule_all fmp_stage_active_facts >> strip_tac >>
  `terminates (step_inst 0 C inst s)` by
    (irule fmp_stage_back_fmp_ops >> simp[] >> metis_tac[]) >>
  `?s1 n u. step_inst 0 C inst s = OK s1 /\ 1 <= n /\ n <= 2 /\
    (!k. fmp_target_run k C' fn.fn_name t n u) /\
    fmp_stage_rel D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom F
      stk PG (step_prov PG G inst s1) (step_taint inst s s1 tn) fn
      (s1 with vs_inst_idx := SUC s.vs_inst_idx) lo u ts` by
    metis_tac[fmp_stage_retpc_step] >>
  `~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE` by
    simp[is_terminator_def] >>
  qpat_assum `!rpolicy D C C' vs vs' fmp eom stk PG G tn fn inst s fuel s1. _`
    (drule_all_then strip_assume_tac) >>
  drule_all fmp_cov_target_labels >> strip_tac >>
  `s1.vs_current_bb = s.vs_current_bb` by
    metis_tac[step_preserves_control_flow] >>
  `t.vs_current_bb = s.vs_current_bb /\ u.vs_current_bb = s.vs_current_bb` by
    (imp_res_tac fmp_cov_frame_pos >> gvs[]) >>
  `u.vs_inst_idx = t.vs_inst_idx + n` by
    (qpat_assum `!k. fmp_target_run k _ _ _ _ _`
       (qspec_then `0` (strip_assume_tac o REWRITE_RULE [fmp_target_run_def])) >>
     gvs[]) >>
  drule_all fmp_cov_frame_pos >> strip_tac >>
  fs[] >>
  qpat_x_assum `!bb. lookup_block s1.vs_current_bb _ = _ ==> _`
    (qspec_then `bb` mp_tac) >>
  asm_rewrite_tac[] >> strip_tac >>
  `?bt. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt /\
        get_instruction bt t.vs_inst_idx = SOME ti` by
    metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup] >>
  `!i. SUC t.vs_inst_idx <= i /\ i < u.vs_inst_idx ==>
    i < LENGTH bt.bb_instructions /\
    fmp_inserted_op (EL i bt.bb_instructions).inst_opcode` by
    (gen_tac >> strip_tac >>
     `i + 1 = u.vs_inst_idx` by decide_tac >>
     `fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
        s.vs_current_bb bb.bb_instructions s.vs_inst_idx <
      fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
        s.vs_current_bb bb.bb_instructions (SUC s.vs_inst_idx)` by
       simp[fmp_cov_tidx_lt] >>
     `(if s.vs_inst_idx = 0 then 0 else
         fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
           s.vs_current_bb bb.bb_instructions s.vs_inst_idx) <= i /\
       i < fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
           s.vs_current_bb bb.bb_instructions (SUC s.vs_inst_idx)` by
       (Cases_on `s.vs_inst_idx = 0` >> gvs[] >> decide_tac) >>
     `i = fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
           s.vs_current_bb bb.bb_instructions s.vs_inst_idx +
           (if (s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn)
            then 1 else 0) ==>
       MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [DALLOCA; RETPC_PARAM]`
       by simp[] >>
     drule_all fmp_stage_inserted_at >> strip_tac >> gvs[]) >>
  `0 < n` by decide_tac >>
  `t.vs_current_bb = u.vs_current_bb` by metis_tac[] >>
  qpat_assum `!D C C' vs vs' fmp eom stk' fn' ti t fuel t2 n u fn stk PG G tn inst s sm lo ts restored bb'. _`
    (drule_then mp_tac) >>
  qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ s _ t _` kall_tac >>
  disch_then (drule_at (Pat `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`)) >>
  simp[] >> metis_tac[]
QED
*)
Theorem fmp_cov_point_retpc:
  (!rpolicy D C C' vs vs' fmp eom stk PG G tn fn inst s fuel s1.
    fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
    frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
    ~s.vs_halted /\ ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
    step_inst fuel C inst s = OK s1 ==>
    ?inst2. frame_reachable vs C stk PG (step_prov PG G inst s1)
      (step_taint inst s s1 tn) fn inst2
      (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
    active_inst fn inst2 (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
    ~(s1 with vs_inst_idx := SUC s.vs_inst_idx).vs_halted) /\
  (!rpolicy D C C' vs vs' (fmp:256 word) eom stk' fn' ti t fuel t2 n u fn stk PG G tn inst s sm lo ts restored bb'.
    (!fn' C' name bb' ti t fuel t2 n u.
      ALL_DISTINCT (fn_labels fn') /\
      lookup_function name C'.ctx_functions = SOME fn' /\
      lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
      active_inst fn' ti t /\
      ~is_terminator ti.inst_opcode /\ ti.inst_opcode <> INVOKE /\
      step_inst fuel C' ti t = OK t2 /\ 0 < n /\
      (!k. fmp_target_run k C' name t n u) /\
      (!i. t.vs_inst_idx < i /\ i < t.vs_inst_idx + n ==>
        ~is_terminator (EL i bb'.bb_instructions).inst_opcode /\
        (EL i bb'.bb_instructions).inst_opcode <> INVOKE) ==>
      !k. fmp_target_run k C' name
        (t2 with vs_inst_idx := SUC t.vs_inst_idx) (n-1) u) /\
    fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
    ALL_DISTINCT (fn_labels fn') /\
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\ active_inst fn' ti t /\
    ~is_terminator ti.inst_opcode /\ ti.inst_opcode <> INVOKE /\
    step_inst fuel C' ti t = OK t2 /\ 0 < n /\
    (!k. fmp_target_run k C' fn.fn_name t n u) /\
    t.vs_current_bb = u.vs_current_bb /\ u.vs_inst_idx = t.vs_inst_idx + n /\
    frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
    ~s.vs_halted /\
    (restored ==> MEM inst.inst_opcode [DALLOCA; INVOKE] \/ is_terminator inst.inst_opcode) /\
    fmp_stage_rel_with_marks D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom restored
      stk PG G tn fn s lo u ts /\ fmp_cov_stack C' stk ts stk' /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    (!i. SUC t.vs_inst_idx <= i /\ i < u.vs_inst_idx ==>
      i < LENGTH bb'.bb_instructions /\
      fmp_inserted_op (EL i bb'.bb_instructions).inst_opcode) ==>
    fmp_cov D C C' vs vs' fmp eom stk' fn'
      (t2 with vs_inst_idx := SUC t.vs_inst_idx)) /\
  (!fn' C' name bb' ti t fuel t2 n u.
    ALL_DISTINCT (fn_labels fn') /\
    lookup_function name C'.ctx_functions = SOME fn' /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    active_inst fn' ti t /\
    ~is_terminator ti.inst_opcode /\ ti.inst_opcode <> INVOKE /\
    step_inst fuel C' ti t = OK t2 /\ 0 < n /\
    (!k. fmp_target_run k C' name t n u) /\
    (!i. t.vs_inst_idx < i /\ i < t.vs_inst_idx + n ==>
      ~is_terminator (EL i bb'.bb_instructions).inst_opcode /\
      (EL i bb'.bb_instructions).inst_opcode <> INVOKE) ==>
    !k. fmp_target_run k C' name
      (t2 with vs_inst_idx := SUC t.vs_inst_idx) (n-1) u) /\
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs' C' stk' PG' G' tn' fn' ti t /\ active_inst fn' ti t /\
  ~is_terminator ti.inst_opcode /\ ti.inst_opcode <> INVOKE /\
  step_inst fuel C' ti t = OK t2 /\
  active_inst fn' ti' (t2 with vs_inst_idx := SUC t.vs_inst_idx) /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ inst.inst_opcode = RETPC_PARAM /\
  fmp_stage_rel_with_marks D C' sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom F
    stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_cov_stack C' stk ts stk' ==>
  fmp_cov D C C' vs vs' fmp eom stk' fn'
    (t2 with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `!rpolicy D C C' vs vs' fmp eom stk' fn' ti t fuel t2 n u
                    fn stk PG G tn inst s sm lo ts restored bb'. _`
    (mk_asm "endpoint_cover") >>
  drule_all fmp_stage_rel_with_marks_imp >> strip_tac >>
  drule_all fmp_cov_target_labels >> strip_tac >>
  drule_all fmpStageFmpStepsRetpcControlTheory.fmp_retpc_source_facts >> strip_tac >>
  drule_all fmp_cov_frame_pos >>
  disch_then (qx_choosel_then [`i0`, `c0`, `r0`] strip_assume_tac) >>
  drule_all fmpStageFmpStepsRetpcControlTheory.fmp_retpc_layout >>
  disch_then (qx_choosel_then [`users`, `suffix`, `pc`]
    (map_every assume_tac o CONJUNCTS)) >>
  `?entry rest. fn.fn_blocks = entry::rest /\ entry.bb_label = s.vs_current_bb /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME entry` by
    (Cases_on `fn.fn_blocks` >- fs[fmpLowerDefsTheory.split_fmp_entry_def] >>
     qexistsl_tac [`h`, `t'`] >> simp[lookup_block_def, FIND_thm]) >>
  qpat_x_assum `s.vs_current_bb = (HD fn.fn_blocks).bb_label` kall_tac >>
  qpat_x_assum `!bb. lookup_block s.vs_current_bb _ = _ ==> _`
    (drule_then assume_tac) >>
  `t.vs_inst_idx = LENGTH users` by
    (qpat_assum `t.vs_inst_idx = _` SUBST1_TAC >>
     qpat_assum `fmp_stage_root i0 c0 fn = NONE \/ _` strip_assume_tac
     >- (simp[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def] >>
         mp_tac (Q.INST [`root` |-> `NONE`, `n` |-> `LENGTH users`,
           `infos` |-> `i0`, `ctx` |-> `c0`, `inst` |-> `inst`, `fn` |-> `fn`,
           `users` |-> `users`, `suffix` |-> `suffix`, `entry` |-> `entry`, `rest` |-> `rest`]
           fmp_retpc_prefix_tidx) >> simp[]) >>
     simp[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def] >>
     mp_tac (Q.INST [`root` |-> `SOME (s.vs_current_bb,SUC (LENGTH users))`,
       `n` |-> `LENGTH users`, `infos` |-> `i0`, `ctx` |-> `c0`, `inst` |-> `inst`,
       `fn` |-> `fn`, `users` |-> `users`, `suffix` |-> `suffix`, `entry` |-> `entry`,
       `rest` |-> `rest`] fmp_retpc_prefix_tidx) >> simp[]) >>
  `terminates (step_inst 0 C inst s)` by
    (irule fmp_stage_back_fmp_ops >> simp[] >> metis_tac[]) >>
  mp_tac (Q.INST [`fmp0` |-> `w2n vs'.vs_initial_fmp`, `raw0` |-> `w2n fmp`,
    `k` |-> `0`, `r` |-> `step_inst 0 C inst s`] fmp_stage_retpc_step_with_marks) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`s1`, `n`, `u`] strip_assume_tac) >>
  `~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE` by
    simp[is_terminator_def] >>
  qpat_assum `!rpolicy D C C' vs vs' fmp eom stk PG G tn fn inst s fuel s1. _`
    (drule_all_then strip_assume_tac) >>
  `s1.vs_current_bb = s.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
  qpat_assum `fmp_stage_rel_with_marks _ _ _ _ _ _ F _ _ _ _ _
      (s1 with vs_inst_idx := _) _ _ _`
    (mp_tac o MATCH_MP fmp_stage_rel_with_marks_imp) >>
  disch_then (mp_then Any mp_tac fmp_cov_frame_pos) >> simp[] >>
  disch_then (qx_choosel_then [`infos`, `ctx`, `runner`] strip_assume_tac) >>
  `u.vs_inst_idx = t.vs_inst_idx + n` by
    (qpat_assum `!k. fmp_target_run _ _ _ _ _ _`
       (qspec_then `0` (strip_assume_tac o REWRITE_RULE [fmp_target_run_def])) >>
     simp[]) >>
  `0 < n /\ t.vs_current_bb = u.vs_current_bb` by
    (conj_tac >- decide_tac >> fs[]) >>
  drule_all (Q.INST [`infos` |-> `infos`, `ctx` |-> `ctx`, `runner` |-> `runner`]
    fmpStageFmpStepsRetpcControlTheory.fmp_retpc_layout) >>
  disch_then (qx_choosel_then [`users1`, `suffix1`, `pc1`]
    (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `split_fmp_entry fn = SOME (FmpEntryLayout users (SOME inst) suffix)`
    (fn th => qpat_x_assum
      `split_fmp_entry fn = SOME (FmpEntryLayout users1 (SOME inst) suffix1)`
      (strip_assume_tac o SIMP_RULE bool_ss [th, optionTheory.SOME_11,
        fmpLowerDefsTheory.fmp_entry_layout_11])) >>
  qpat_x_assum `users = users1` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `suffix = suffix1` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `s.vs_current_bb = (HD fn.fn_blocks).bb_label` kall_tac >>
  `u.vs_inst_idx = LENGTH users + (if fmp_stage_root infos ctx fn = NONE then 1 else 2)` by
    (`lookup_block s.vs_current_bb (entry::rest) = SOME entry` by simp[lookup_block_def, FIND_thm] >>
     qpat_assum `!bb. lookup_block _ _ = _ ==> u.vs_inst_idx = _`
       (drule_then assume_tac) >>
     qpat_assum `u.vs_inst_idx = fmp_stage_tidx _ _ _ _ _` SUBST1_TAC >>
     qpat_assum `fmp_stage_root infos ctx fn = NONE \/ _` strip_assume_tac >>
     (simp[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def] >>
      mp_tac (Q.INST [`root` |-> `fmp_stage_root infos ctx fn`,
        `infos` |-> `infos`, `ctx` |-> `ctx`, `fn` |-> `fn`, `entry` |-> `entry`,
        `rest` |-> `rest`, `users` |-> `users`, `inst` |-> `inst`, `suffix` |-> `suffix`]
        fmp_retpc_successor_tidx) >> simp[])) >>
  `?bb. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb /\
    get_instruction bb t.vs_inst_idx = SOME ti` by
    metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup] >>
  `!i. SUC t.vs_inst_idx <= i /\ i < u.vs_inst_idx ==>
       i < LENGTH bb.bb_instructions /\
       fmp_inserted_op (EL i bb.bb_instructions).inst_opcode` by
    (gen_tac >> strip_tac >>
     `SUC (LENGTH users) <= i` by
       (qpat_assum `t.vs_inst_idx = LENGTH _` (fn idx =>
          qpat_assum `users = fn_user_param_insts fn` (fn params =>
            qpat_assum `SUC t.vs_inst_idx <= i` (mp_tac o PURE_REWRITE_RULE [idx]) >>
            PURE_REWRITE_TAC [params] >> DISCH_THEN ACCEPT_TAC))) >>
     `i < LENGTH users + (if fmp_stage_root infos ctx fn = NONE then 1 else 2)` by
       (qpat_assum `u.vs_inst_idx = LENGTH users + _` (SUBST1_TAC o SYM) >>
        first_assum ACCEPT_TAC) >>
     `fmp_stage_root infos ctx fn <> NONE` by
       (strip_tac >> qpat_x_assum `i < LENGTH users + _` mp_tac >>
        qpat_x_assum `SUC (LENGTH users) <= i` mp_tac >>
        qpat_assum `fmp_stage_root infos ctx fn = NONE`
          (fn th => simp_tac bool_ss [th, arithmeticTheory.ADD1, arithmeticTheory.NOT_LESS])) >>
     qpat_assum `fmp_stage_root infos ctx fn <> NONE` (fn th =>
       qpat_x_assum `i < LENGTH users + _` (assume_tac o SIMP_RULE bool_ss [th])) >>
     mp_tac (Q.INST [`infos` |-> `infos`, `ctx` |-> `ctx`, `runner` |-> `runner`,
       `fn` |-> `fn`, `fn'` |-> `fn'`, `users` |-> `users`, `inst` |-> `inst`,
       `suffix` |-> `suffix`, `lbl` |-> `s.vs_current_bb`] fmp_retpc_target_prefix) >>
     impl_tac >-
       (qpat_assum `s.vs_inst_idx = LENGTH users` (SUBST1_TAC o SYM) >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qx_choosel_then [`target`, `blocks`, `tail`] strip_assume_tac) >>
     `t.vs_current_bb = target.bb_label` by fs[fn_entry_label_def, entry_block_def] >>
     `bb = target` by fs[lookup_block_def, FIND_thm] >>
     `i = SUC (LENGTH users)` by
       (irule (DECIDE ``!k i. SUC k <= i /\ i < k + 2 ==> i = SUC k``) >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
     qpat_assum `fmp_stage_root infos ctx fn <> NONE` (fn th =>
       qpat_x_assum `if fmp_stage_root infos ctx fn = NONE then _ else _`
         (strip_assume_tac o SIMP_RULE bool_ss [th])) >>
     fs[EL_APPEND_EQN, fmpLowerDefsTheory.set_param_index_def, fmp_inserted_op_def]) >>
  asm_x "endpoint_cover" (qspecl_then
    [`rpolicy`, `D`, `C`, `C'`, `vs`, `vs'`, `fmp`, `eom`, `stk'`, `fn'`,
      `ti`, `t`, `fuel`, `t2`, `n`, `u`, `fn`, `stk`, `PG`,
      `step_prov PG G inst s1`, `step_taint inst s s1 tn`, `inst2`,
      `s1 with vs_inst_idx := SUC s.vs_inst_idx`, `sm`, `lo`, `ts`, `F`, `bb`] mp_tac) >>
  impl_tac >- (simp_tac bool_ss [] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `t.vs_inst_idx = LENGTH _` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `users = fn_user_param_insts fn` (fn th => PURE_REWRITE_TAC [th]) >>
  DISCH_THEN ACCEPT_TAC
QED
