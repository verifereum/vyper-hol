Theory calleeEntryTaintDrop
Ancestors
  ptrDiscipline ptrSafeRun decodeStopReach
  ptrTaintMonotonicity pred_set finite_map list

val subset_taint_le =
  GSYM (Q.INST [`mem_le` |-> `$SUBSET`] (SPEC_ALL taint_le_def));
val step_taint_mono = REWRITE_RULE [subset_taint_le] step_taint_mono;
val entry_taint_vars_mono = REWRITE_RULE [subset_taint_le] entry_taint_vars_mono;

Theorem taint_le_refl[local,simp]:
  taint_le $SUBSET tn tn
Proof
  simp[taint_le_def]
QED

Theorem callee_entry_taint_le[local]:
  taint_le $SUBSET small large ==>
  taint_le $SUBSET (small with t_var := FEMPTY)
                   (callee_entry_taint retaint G large callee callinst)
Proof
  Cases_on `retaint` >> simp[callee_entry_taint_def] >>
  rpt CASE_TAC >> fs[taint_le_def, op_taint_def, SUBSET_DEF]
QED

Theorem mode_step_taint_le[local]:
  taint_le $SUBSET small large ==>
  taint_le $SUBSET (step_taint inst s s' small)
                   (mode_step_taint retaint inst s s' large)
Proof
  strip_tac >> drule_then assume_tac step_taint_mono >>
  simp[mode_step_taint_def, alloca_retaint_def] >>
  rpt CASE_TAC >> fs[taint_le_def, op_taint_def, SUBSET_DEF]
QED

Theorem saved_taint_le[local]:
  taint_le $SUBSET small large /\ vars_below u v ==>
  taint_le $SUBSET (small with t_var := DRESTRICT u A)
                   (large with t_var := DRESTRICT v A)
Proof
  simp[taint_le_def, op_taint_def, FLOOKUP_DRESTRICT] >>
  rpt strip_tac >> IF_CASES_TAC >> simp[]
QED

Theorem ret_taint_le[local]:
  taint_le $SUBSET small large ==>
  ret_taint small inst s SUBSET ret_taint large inst s
Proof
  rw[taint_le_def, ret_taint_def] >> rpt CASE_TAC >> fs[SUBSET_DEF]
QED

Theorem op_taint_empty_down[local]:
  taint_le $SUBSET small large /\ op_taint large op = {} ==>
  op_taint small op = {}
Proof
  simp[taint_le_def] >> metis_tac[op_taint_mono, SUBSET_EMPTY]
QED

Theorem taint_ok_down[local]:
  taint_le $SUBSET small large /\ taint_ok func large inst s ==>
  taint_ok func small inst s
Proof
  strip_tac >> simp[taint_ok_def] >>
  qpat_x_assum `taint_ok _ _ _ _` (strip_assume_tac o REWRITE_RULE [taint_ok_def]) >>
  conj_tac
  >- (rpt strip_tac >>
      `op_taint large op <> {}` by metis_tac[op_taint_empty_down] >>
      first_x_assum drule_all >> strip_tac >> simp[] >>
      metis_tac[op_taint_empty_down]) >>
  fs[taint_le_def, SUBSET_DEF] >> metis_tac[]
QED

Theorem decode_stop_down[local]:
  taint_le $SUBSET small large /\ decode_stop G large func s ==>
  decode_stop G small func s
Proof
  simp[decode_stop_def] >> strip_tac >>
  fs[decode_prefix_reloc_ok_def] >> rpt gen_tac >> strip_tac >>
  qpat_assum `!reloc t. _` (qspecl_then [`reloc`, `t`] mp_tac) >>
  impl_tac >- metis_tac[op_taint_empty_down] >> simp[]
QED

Theorem ptr_inst_ok_down[local]:
  taint_le $SUBSET small large /\ ptr_inst_ok D lo fuel ctx func G large inst s ==>
  ptr_inst_ok D lo fuel ctx func G small inst s
Proof
  strip_tac >> simp[ptr_inst_ok_def] >>
  qpat_x_assum `ptr_inst_ok _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ptr_inst_ok_def]) >>
  `taint_ok func small inst s` by metis_tac[taint_ok_down] >>
  simp[] >> strip_tac >> conj_tac
  >- (rpt strip_tac >> fs[taint_le_def] >> metis_tac[SUBSET_TRANS]) >>
  rpt gen_tac >> strip_tac >>
  `taint_le $SUBSET (step_taint inst s s_h small) (step_taint inst s s_h large)`
    by metis_tac[step_taint_mono] >>
  `ret_taint small inst s SUBSET ret_taint large inst s`
    by metis_tac[ret_taint_le] >>
  fs[taint_le_def] >> metis_tac[SUBSET_TRANS]
QED

val frame_reachable_taint_lift_statement = ``
  !root ctx stk PG G small func inst s.
    frame_reachable F root ctx stk PG G small func inst s ==>
    ?stk' large.
      frame_reachable T root ctx stk' PG G large func inst s /\
      taint_le $SUBSET small large /\
      LIST_REL
        (\f f'. f' = f with cf_tvar := f'.cf_tvar /\ vars_below f.cf_tvar f'.cf_tvar)
        stk stk'
``;

val callee_entry_taint_drop_statement = ``
  !ctx vs lo D.
    (ptr_discipline T lo ctx vs ==> ptr_discipline F lo ctx vs) /\
    (taint_within T D ctx vs ==> taint_within F D ctx vs) /\
    (!fuel func PG G tn bb s.
       ptr_safe_block T D lo fuel ctx func PG G tn bb s ==>
       ptr_safe_block F D lo fuel ctx func PG G tn bb s) /\
    (!fuel func PG G tn s.
       ptr_safe_blocks T D lo fuel ctx func PG G tn s ==>
       ptr_safe_blocks F D lo fuel ctx func PG G tn s) /\
    (!fuel func PG G tn s.
       ptr_safe_run T D lo fuel ctx func PG G tn s ==>
       ptr_safe_run F D lo fuel ctx func PG G tn s) /\
    (!fuel func PG G small large s.
       taint_le $SUBSET small large ==>
       FST (ghost_blocks F fuel ctx func PG G small s) =
       FST (ghost_blocks T fuel ctx func PG G large s) /\
       taint_le $SUBSET (SND (ghost_blocks F fuel ctx func PG G small s))
                        (SND (ghost_blocks T fuel ctx func PG G large s)))
``;

Overload call_frame_taint_le[local] =
  ``\f f'. f' = f with cf_tvar := f'.cf_tvar /\ vars_below f.cf_tvar f'.cf_tvar``

Theorem frame_reachable_while_taint_lift[local]:
  !Qsmall root ctx stk PG G small func inst s.
    frame_reachable_while F Qsmall root ctx stk PG G small func inst s ==>
    !Qlarge.
      (!H lo hi fun j u. taint_le $SUBSET lo hi /\ Qsmall H lo fun j u ==>
                          Qlarge H hi fun j u) ==>
      ?stk' large.
        frame_reachable_while T Qlarge root ctx stk' PG G large func inst s /\
        taint_le $SUBSET small large /\ LIST_REL call_frame_taint_le stk stk'
Proof
  ho_match_mp_tac (Q.SPEC `F` frame_reachable_while_ind) >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> gen_tac >> strip_tac
  >- (qexistsl [`[]`, `entry_taint`] >> simp[] >>
      irule frame_reachable_while_entry >> metis_tac[]) >>
  (qpat_x_assum `!Qlarge. _ ==> ?stk' large. _` (qspec_then `Qlarge` mp_tac) >>
   impl_tac >- first_assum ACCEPT_TAC >> strip_tac)
  >- (qexistsl [`stk'`, `mode_step_taint T inst s s' large`] >>
      asm_simp_tac (srw_ss()) [mode_step_taint_false, mode_step_taint_le] >>
      irule frame_reachable_while_next >> metis_tac[])
  >- (qexistsl [`stk'`, `entry_taint_vars func s' large`] >>
      asm_simp_tac (srw_ss()) [entry_taint_vars_mono] >>
      irule frame_reachable_while_block >> metis_tac[])
  >- (rename1 `lookup_function nm ctx.ctx_functions = SOME callee` >>
      rename1 `decode_invoke callinst = SOME (nm,ops)` >>
      rename1 `active_inst caller callinst s` >>
      qexistsl [`<| cf_fn := caller; cf_inst := callinst; cf_state := s;
                    cf_params := PG; cf_prov := G; cf_tvar := large.t_var |> :: stk'`,
                `callee_entry_taint T G large callee callinst`] >>
      asm_simp_tac (srw_ss()) [callee_entry_taint_le] >>
      conj_tac
      >- (irule frame_reachable_while_call >> metis_tac[]) >>
      gvs[taint_le_def, op_taint_def])
  >> Cases_on `stk'` >> fs[] >>
  rename1 `f' = f with cf_tvar := f'.cf_tvar` >>
  rename1 `LIST_REL call_frame_taint_le stk rest` >>
  qexistsl [`rest`,
            `large with t_var := DRESTRICT f'.cf_tvar (COMPL (set f.cf_inst.inst_outputs))`] >>
  asm_simp_tac (srw_ss()) [saved_taint_le] >>
  fs[call_frame_component_equality] >>
  MAP_EVERY (fn p => qpat_assum p (SUBST1_TAC o GSYM))
    [`f'.cf_fn = f.cf_fn`, `f'.cf_inst = f.cf_inst`, `f'.cf_state = f.cf_state`,
     `f'.cf_params = f.cf_params`, `f'.cf_prov = f.cf_prov`] >>
  irule frame_reachable_while_ret >> metis_tac[]
QED

Theorem frame_reachable_taint_lift:
  ^frame_reachable_taint_lift_statement
Proof
  rpt strip_tac >>
  drule_then (qspec_then `\H hi fun j u. T` mp_tac)
    (REWRITE_RULE [frame_reachable_unguarded]
      (Q.SPEC `\H lo fun j u. T` frame_reachable_while_taint_lift)) >>
  simp[frame_reachable_unguarded]
QED

Theorem frame_reachable_while_taint_drop_ordered[local]:
  !Qlarge root ctx stk PG G large func inst s.
    frame_reachable_while T Qlarge root ctx stk PG G large func inst s ==>
    !Qsmall.
      (!H lo hi fun j u. taint_le $SUBSET lo hi /\ Qlarge H hi fun j u ==>
                          Qsmall H lo fun j u) ==>
      ?stk' small.
        frame_reachable_while F Qsmall root ctx stk' PG G small func inst s /\
        taint_le $SUBSET small large /\ LIST_REL call_frame_taint_le stk' stk
Proof
  ho_match_mp_tac (Q.SPEC `T` frame_reachable_while_ind) >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> gen_tac >> strip_tac
  >- (qexistsl [`[]`, `entry_taint`] >> simp[] >>
      irule frame_reachable_while_entry >> metis_tac[]) >>
  (qpat_x_assum `!Qsmall. _ ==> ?stk' small. _` (qspec_then `Qsmall` mp_tac) >>
   impl_tac >- first_assum ACCEPT_TAC >> strip_tac)
  >- (qexistsl [`stk'`, `mode_step_taint F inst s s' small`] >>
      conj_tac >- (irule frame_reachable_while_next >> metis_tac[]) >>
      asm_simp_tac (srw_ss()) [mode_step_taint_false, mode_step_taint_le])
  >- (qexistsl [`stk'`, `entry_taint_vars func s' small`] >>
      asm_simp_tac (srw_ss()) [entry_taint_vars_mono] >>
      irule frame_reachable_while_block >> metis_tac[])
  >- (rename1 `lookup_function nm ctx.ctx_functions = SOME callee` >>
      rename1 `decode_invoke callinst = SOME (nm,ops)` >>
      rename1 `active_inst caller callinst s` >>
      qexistsl [`<| cf_fn := caller; cf_inst := callinst; cf_state := s;
                    cf_params := PG; cf_prov := G; cf_tvar := small.t_var |> :: stk'`,
                `callee_entry_taint F G small callee callinst`] >>
      conj_tac >- (irule frame_reachable_while_call >> metis_tac[]) >>
      simp[callee_entry_taint_le] >>
      fs[taint_le_def, op_taint_def])
  >> Cases_on `stk'` >> fs[] >>
  rename1 `f = low with cf_tvar := f.cf_tvar` >>
  rename1 `LIST_REL call_frame_taint_le rest stk` >>
  qexistsl [`rest`,
            `small with t_var := DRESTRICT low.cf_tvar (COMPL (set f.cf_inst.inst_outputs))`] >>
  asm_simp_tac (srw_ss()) [saved_taint_le] >>
  fs[call_frame_component_equality] >>
  MAP_EVERY (fn p => qpat_assum p SUBST1_TAC)
    [`f.cf_fn = low.cf_fn`, `f.cf_inst = low.cf_inst`, `f.cf_state = low.cf_state`,
     `f.cf_params = low.cf_params`, `f.cf_prov = low.cf_prov`] >>
  irule frame_reachable_while_ret >> metis_tac[]
QED

Theorem frame_reachable_taint_drop:
  (!root ctx large_stk PG G large func inst s.
     frame_reachable T root ctx large_stk PG G large func inst s ==>
     ?small_stk small.
       frame_reachable F root ctx small_stk PG G small func inst s /\
       taint_le $SUBSET small large /\
       LIST_REL (\low high. high = low with cf_tvar := high.cf_tvar)
                small_stk large_stk) /\
  (!Qlarge Qsmall root ctx large_stk PG G large func inst s.
     (!H low high fun' j u.
        taint_le $SUBSET low high /\ Qlarge H high fun' j u ==>
        Qsmall H low fun' j u) /\
     frame_reachable_while T Qlarge root ctx large_stk PG G large func inst s ==>
     ?small_stk small.
       frame_reachable_while F Qsmall root ctx small_stk PG G small func inst s /\
       taint_le $SUBSET small large /\
       LIST_REL (\low high. high = low with cf_tvar := high.cf_tvar)
                small_stk large_stk)
Proof
  `!Qlarge Qsmall root ctx large_stk PG G large func inst s.
     (!H lo hi fun j u. taint_le $SUBSET lo hi /\ Qlarge H hi fun j u ==>
                        Qsmall H lo fun j u) /\
     frame_reachable_while T Qlarge root ctx large_stk PG G large func inst s ==>
     ?small_stk small.
       frame_reachable_while F Qsmall root ctx small_stk PG G small func inst s /\
       taint_le $SUBSET small large /\
       LIST_REL (\low high. high = low with cf_tvar := high.cf_tvar)
                small_stk large_stk` by
    (rpt strip_tac >> drule frame_reachable_while_taint_drop_ordered >>
     disch_then (qspec_then `Qsmall` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     qexistsl [`stk'`, `small`] >> simp[] >>
     irule LIST_REL_mono >> goal_assum (drule_at Any) >> simp[]) >>
  conj_tac >- (first_x_assum (mp_tac o Q.SPECL [`\G tn fn inst s. T`, `\G tn fn inst s. T`]) >>
               simp[frame_reachable_unguarded]) >>
  first_assum ACCEPT_TAC
QED

Theorem ghost_taint_le[local]:
  (!retaint fuel ctx PG G large inst s small.
      taint_le $SUBSET small large ==>
      FST (ghost_step F fuel ctx PG G small inst s) =
      FST (ghost_step retaint fuel ctx PG G large inst s) /\
      taint_le $SUBSET (SND (ghost_step F fuel ctx PG G small inst s))
                       (SND (ghost_step retaint fuel ctx PG G large inst s))) /\
  (!retaint fuel ctx func PG G large bb s small.
      taint_le $SUBSET small large ==>
      FST (ghost_block F fuel ctx func PG G small bb s) =
      FST (ghost_block retaint fuel ctx func PG G large bb s) /\
      taint_le $SUBSET (SND (ghost_block F fuel ctx func PG G small bb s))
                       (SND (ghost_block retaint fuel ctx func PG G large bb s))) /\
  (!retaint fuel ctx func PG G large s small.
      taint_le $SUBSET small large ==>
      FST (ghost_blocks F fuel ctx func PG G small s) =
      FST (ghost_blocks retaint fuel ctx func PG G large s) /\
      taint_le $SUBSET (SND (ghost_blocks F fuel ctx func PG G small s))
                       (SND (ghost_blocks retaint fuel ctx func PG G large s)))
Proof
  ho_match_mp_tac ghost_defs_ind >> rpt conj_tac >> rpt gen_tac >>
  strip_tac >> gen_tac >> strip_tac
  >- (`vars_below small.t_var large.t_var` by fs[taint_le_def, op_taint_def] >>
      ONCE_REWRITE_TAC [ghost_step_def] >> rpt CASE_TAC >> gvs[mode_step_taint_le] >>
      qpat_assum `!small. taint_le _ small _ ==> _`
        (qspec_then `small with t_var := FEMPTY` mp_tac) >>
      (impl_tac >- simp[callee_entry_taint_le]) >>
      strip_tac >> simp[saved_taint_le])
  >- (ONCE_REWRITE_TAC [ghost_block_def] >> rpt CASE_TAC >>
      gvs[] >> metis_tac[entry_taint_vars_mono])
  >> ONCE_REWRITE_TAC [ghost_blocks_def] >> rpt CASE_TAC >> gvs[]
QED

Theorem ptr_safe_taint_down[local]:
  (!retaint D lo fuel ctx func PG G large inst s small.
     taint_le $SUBSET small large /\
     ptr_safe_step retaint D lo fuel ctx func PG G large inst s ==>
     ptr_safe_step F D lo fuel ctx func PG G small inst s) /\
  (!retaint D lo fuel ctx func PG G large bb s small.
     taint_le $SUBSET small large /\
     ptr_safe_block retaint D lo fuel ctx func PG G large bb s ==>
     ptr_safe_block F D lo fuel ctx func PG G small bb s) /\
  (!retaint D lo fuel ctx func PG G large s small.
     taint_le $SUBSET small large /\
     ptr_safe_blocks retaint D lo fuel ctx func PG G large s ==>
     ptr_safe_blocks F D lo fuel ctx func PG G small s)
Proof
  ho_match_mp_tac ptr_safe_defs_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> gen_tac
  >- (ONCE_REWRITE_TAC [ptr_safe_step_def] >> strip_tac >>
      conj_tac >- metis_tac[ptr_inst_ok_down] >>
      Cases_on `inst.inst_opcode = INVOKE` >> fs[] >>
      BasicProvers.every_case_tac >> gvs[] >>
      first_x_assum irule >> simp[callee_entry_taint_le])
  >- (strip_tac >> Cases_on `get_instruction bb s.vs_inst_idx`
      >- simp[Once ptr_safe_block_def] >>
      rename1 `get_instruction bb s.vs_inst_idx = SOME inst` >>
      Cases_on `lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
                decode_stop G small func s`
      >- (qpat_x_assum `ptr_safe_block retaint _ _ _ _ _ _ _ _ _ _` mp_tac >>
          ONCE_REWRITE_TAC [ptr_safe_block_def] >> simp[] >>
          Cases_on `decode_stop G large func s` >> simp[] >>
          strip_tac >> drule ptr_safe_step_inst_ok >> simp[ptr_inst_ok_def]) >>
      `~(lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
         decode_stop G large func s)` by metis_tac[decode_stop_down] >>
      qpat_x_assum `ptr_safe_block retaint _ _ _ _ _ _ _ _ _ _` mp_tac >>
      ONCE_REWRITE_TAC [ptr_safe_block_def] >> simp[] >> strip_tac >>
      conj_tac >- metis_tac[] >>
      Cases_on `step_inst fuel ctx inst s` >> gvs[] >>
      rename1 `step_inst fuel ctx inst s = OK s'` >>
      Cases_on `is_terminator inst.inst_opcode` >> gvs[]
      >- (Cases_on `s'.vs_halted` >> gvs[] >>
          metis_tac[entry_taint_vars_mono]) >>
      `FST (ghost_step F fuel ctx PG G small inst s) =
       FST (ghost_step retaint fuel ctx PG G large inst s) /\
       taint_le $SUBSET (SND (ghost_step F fuel ctx PG G small inst s))
                        (SND (ghost_step retaint fuel ctx PG G large inst s))`
        by (irule (cj 1 ghost_taint_le) >> simp[]) >>
      metis_tac[]) >>
  ONCE_REWRITE_TAC [ptr_safe_blocks_def] >> strip_tac >>
  BasicProvers.every_case_tac >> gvs[] >> metis_tac[]
QED

Theorem ptr_safe_run_taint_down[local]:
  taint_le $SUBSET small large /\
  ptr_safe_run retaint D lo fuel ctx func PG G large s ==>
  ptr_safe_run F D lo fuel ctx func PG G small s
Proof
  rw[ptr_safe_run_def] >> BasicProvers.every_case_tac >> gvs[] >>
  metis_tac[ptr_safe_taint_down]
QED

Theorem frame_reachable_before_stop_lift[local]:
  frame_reachable_while F (\G tn func inst s. ~decode_stop G tn func s)
    root ctx stk PG G small func inst s ==>
  ?stk' large.
    frame_reachable_while T (\G tn func inst s. ~decode_stop G tn func s)
      root ctx stk' PG G large func inst s /\
    taint_le $SUBSET small large
Proof
  strip_tac >>
  drule_then (qspec_then `\G tn func inst s. ~decode_stop G tn func s` mp_tac)
    frame_reachable_while_taint_lift >>
  impl_tac >- metis_tac[decode_stop_down] >>
  metis_tac[]
QED

Theorem ptr_state_or_stop_down[local]:
  taint_le $SUBSET small large /\
  (ptr_state_ok lo G large func inst s \/ decode_stop G large func s) ==>
  ptr_state_ok lo G small func inst s \/ decode_stop G small func s
Proof
  metis_tac[ptr_state_ok_def, taint_ok_down, decode_stop_down]
QED

Theorem reachable_ptr_state_down:
  (!stk PG G tn func inst s.
     frame_reachable_while T (\G tn func inst s. ~decode_stop G tn func s)
       vs ctx stk PG G tn func inst s /\ cut s ==>
     (ptr_state_ok lo G tn func inst s \/ decode_stop G tn func s) /\
     allocas_from lo s /\
     (ctx_has_dalloca ctx ==> allocas_below_fmp s)) ==>
  (!stk PG G tn func inst s.
     frame_reachable_while F (\G tn func inst s. ~decode_stop G tn func s)
       vs ctx stk PG G tn func inst s /\ cut s ==>
     (ptr_state_ok lo G tn func inst s \/ decode_stop G tn func s) /\
     allocas_from lo s /\
     (ctx_has_dalloca ctx ==> allocas_below_fmp s))
Proof
  rpt strip_tac >> drule frame_reachable_before_stop_lift >> strip_tac >>
  first_x_assum drule_all >> metis_tac[ptr_state_or_stop_down]
QED

Theorem final_taint_lift[local]:
  final_taint F vs ctx s_h small R ==>
  ?large S. final_taint T vs ctx s_h large S /\
            taint_le $SUBSET small large /\ R SUBSET S
Proof
  simp[final_taint_def] >> strip_tac >>
  drule frame_reachable_taint_lift >> strip_tac >>
  qexistsl [`step_taint inst s s_h large`, `ret_taint large inst s`] >>
  simp[step_taint_mono, ret_taint_le] >> metis_tac[]
QED

Theorem taint_storage_bound_down[local]:
  taint_le $SUBSET small large /\
  large.t_stor SUBSET stor /\ large.t_trans SUBSET trans ==>
  small.t_stor SUBSET stor /\ small.t_trans SUBSET trans
Proof
  simp[taint_le_def] >> metis_tac[SUBSET_TRANS]
QED

Theorem taint_halt_bound_down[local]:
  taint_le $SUBSET small large /\ R SUBSET large_ret /\
  large.t_stor SUBSET stor /\ large.t_trans SUBSET trans /\
  large.t_imm SUBSET imm /\ large_ret SUBSET ret ==>
  small.t_stor SUBSET stor /\ small.t_trans SUBSET trans /\
  small.t_imm SUBSET imm /\ R SUBSET ret
Proof
  simp[taint_le_def] >> metis_tac[SUBSET_TRANS]
QED

Theorem request_taint_down:
  (!stk PG G tn func inst s fuel s'.
     frame_reachable T vs ctx stk PG G tn func inst s /\ cut s /\
     active_inst func inst s /\ inst.inst_opcode <> INVOKE /\
     step_inst fuel ctx inst s = OK s' /\
     LENGTH s.vs_requests < LENGTH s'.vs_requests ==>
     tn.t_stor SUBSET
       D.d_stor s.vs_call_ctx.cc_address
         (s.vs_accounts s.vs_call_ctx.cc_address).storage /\
     tn.t_trans SUBSET
       D.d_trans s.vs_call_ctx.cc_address
         (s.vs_transient s.vs_call_ctx.cc_address)) ==>
  (!stk PG G tn func inst s fuel s'.
     frame_reachable F vs ctx stk PG G tn func inst s /\ cut s /\
     active_inst func inst s /\ inst.inst_opcode <> INVOKE /\
     step_inst fuel ctx inst s = OK s' /\
     LENGTH s.vs_requests < LENGTH s'.vs_requests ==>
     tn.t_stor SUBSET
       D.d_stor s.vs_call_ctx.cc_address
         (s.vs_accounts s.vs_call_ctx.cc_address).storage /\
     tn.t_trans SUBSET
       D.d_trans s.vs_call_ctx.cc_address
         (s.vs_transient s.vs_call_ctx.cc_address))
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  drule frame_reachable_taint_lift >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  metis_tac[taint_storage_bound_down]
QED

Theorem halt_taint_down:
  (!stk PG G tn func inst s fuel s_h.
     frame_reachable T vs ctx stk PG G tn func inst s /\ cut s /\
     active_inst func inst s /\ inst.inst_opcode <> INVOKE /\
     step_inst fuel ctx inst s = Halt s_h ==>
     (step_taint inst s s_h tn).t_stor SUBSET
       D.d_stor s_h.vs_call_ctx.cc_address
         (s_h.vs_accounts s_h.vs_call_ctx.cc_address).storage /\
     (step_taint inst s s_h tn).t_trans SUBSET
       D.d_trans s_h.vs_call_ctx.cc_address
         (s_h.vs_transient s_h.vs_call_ctx.cc_address) /\
     (step_taint inst s s_h tn).t_imm SUBSET D.d_imm s_h.vs_immutables /\
     ret_taint tn inst s SUBSET D.d_ret s_h.vs_returndata) ==>
  (!stk PG G tn func inst s fuel s_h.
     frame_reachable F vs ctx stk PG G tn func inst s /\ cut s /\
     active_inst func inst s /\ inst.inst_opcode <> INVOKE /\
     step_inst fuel ctx inst s = Halt s_h ==>
     (step_taint inst s s_h tn).t_stor SUBSET
       D.d_stor s_h.vs_call_ctx.cc_address
         (s_h.vs_accounts s_h.vs_call_ctx.cc_address).storage /\
     (step_taint inst s s_h tn).t_trans SUBSET
       D.d_trans s_h.vs_call_ctx.cc_address
         (s_h.vs_transient s_h.vs_call_ctx.cc_address) /\
     (step_taint inst s s_h tn).t_imm SUBSET D.d_imm s_h.vs_immutables /\
     ret_taint tn inst s SUBSET D.d_ret s_h.vs_returndata)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  drule frame_reachable_taint_lift >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  irule taint_halt_bound_down >> conj_tac
  >- (qexists_tac `ret_taint large inst s` >> simp[ret_taint_le]) >>
  qexists_tac `step_taint inst s s_h large` >> simp[step_taint_mono]
QED

Theorem callee_entry_taint_drop:
  ^callee_entry_taint_drop_statement
Proof
  rpt gen_tac >> rpt conj_tac
  >- (simp[ptr_discipline_def] >> strip_tac >> qexists_tac `P` >> simp[] >>
      metis_tac[SIMP_RULE (srw_ss()) [] (Q.INST [`cut` |-> `\s. T`] reachable_ptr_state_down)])
  >- (simp[taint_within_def] >> strip_tac >> conj_tac
      >- (drule (SIMP_RULE (srw_ss()) []
             (Q.INST [`cut` |-> `\s. T`] request_taint_down)) >> simp[]) >>
      rpt gen_tac >> strip_tac >> drule final_taint_lift >> strip_tac >>
      rename1 `R SUBSET large_ret` >>
      first_x_assum drule >> strip_tac >>
      irule taint_halt_bound_down >> conj_tac
      >- (qexists_tac `large_ret` >> simp[]) >>
      qexists_tac `large` >> simp[])
  >- metis_tac[ptr_safe_taint_down, taint_le_refl]
  >- metis_tac[ptr_safe_taint_down, taint_le_refl]
  >- metis_tac[ptr_safe_run_taint_down, taint_le_refl]
  >> metis_tac[ghost_taint_le]
QED
