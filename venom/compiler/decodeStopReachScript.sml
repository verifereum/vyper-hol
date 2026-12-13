Theory decodeStopReach
Ancestors
  ptrDiscipline decodeAbortDefs contextCodegenRel venomInstProps opcodeClass
  venomExecSemantics venomState venomInst rich_list list finite_map

Theorem decode_pure_window:
  get_instruction bb s.vs_inst_idx = SOME inst /\
  pure_decode_run (TAKE n (DROP s.vs_inst_idx bb.bb_instructions)) s ==>
  (pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT) /\
  (!t. step_inst_base inst s = OK t ==>
    ?m. pure_decode_run (TAKE m (DROP (SUC s.vs_inst_idx) bb.bb_instructions))
          (t with vs_inst_idx := SUC s.vs_inst_idx))
Proof
  Cases_on `n` >> simp[decodeAbortDefsTheory.pure_decode_run_def] >>
  simp[get_instruction_def] >> strip_tac >>
  gvs[rich_listTheory.DROP_CONS_EL, decodeAbortDefsTheory.pure_decode_run_def,
      decodeAbortDefsTheory.decode_fault_at_def] >>
  rpt strip_tac >> gvs[step_inst_base_opcode_eqs] >>
  metis_tac[]
QED

Theorem decode_suffix_pure_head:
  get_instruction bb s.vs_inst_idx = SOME inst /\
  pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) s ==>
  (pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT) /\
  (!t. step_inst_base inst s = OK t ==>
    pure_decode_run (DROP (SUC s.vs_inst_idx) bb.bb_instructions)
      (t with vs_inst_idx := SUC s.vs_inst_idx))
Proof
  strip_tac >>
  fs[get_instruction_def] >>
  drule rich_listTheory.DROP_EL_CONS >> strip_tac >>
  fs[Once decodeAbortDefsTheory.pure_decode_run_def, arithmeticTheory.ADD1] >> rpt strip_tac >>
  gvs[decodeAbortDefsTheory.decode_fault_at_def, step_inst_base_opcode_eqs]
QED

Triviality decode_read_result:
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  inst.inst_outputs = [out] /\ step_inst_base inst s = OK t ==>
  ?v. update_var out v t = t
Proof
  simp[] >> strip_tac >>
  gvs[step_inst_base_opcode_eqs, exec_read1_def, AllCaseEqs(), update_var_def] >>
  metis_tac[finite_mapTheory.FUPDATE_EQ]
QED

Theorem decode_abort_window:
  get_instruction bb s.vs_inst_idx = SOME inst /\ decode_abort_prefix_at bb s ==>
  (MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] \/
   pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT) /\
  (!t. step_inst_base inst s = OK t ==>
    ?m. pure_decode_run (TAKE m (DROP (SUC s.vs_inst_idx) bb.bb_instructions))
          (t with vs_inst_idx := SUC s.vs_inst_idx))
Proof
  strip_tac >>
  Cases_on `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]`
  >- (gvs[get_instruction_def, decodeAbortDefsTheory.decode_abort_prefix_at_def] >>
      rpt strip_tac >> gvs[] >>
      rename1 `step_inst_base _ s = OK post` >>
      `?v. update_var out v post = post` by
        metis_tac[SRULE [] decode_read_result] >>
      qexists_tac `m - s.vs_inst_idx` >> metis_tac[]) >>
  `pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) s` by
    gvs[get_instruction_def, decodeAbortDefsTheory.decode_abort_prefix_at_def] >>
  mp_tac (Q.INST [`n` |-> `LENGTH (DROP s.vs_inst_idx bb.bb_instructions)`]
    decode_pure_window) >>
  simp[] >> metis_tac[]
QED

Theorem decode_frame_window:
  active_inst fn inst s /\
  (decode_stop G tn fn s \/
   ?bb n. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
          (!b. MEM b fn.fn_blocks /\ b.bb_label = s.vs_current_bb ==>
               lookup_block s.vs_current_bb fn.fn_blocks = SOME b) /\
          pure_decode_run (TAKE n (DROP s.vs_inst_idx bb.bb_instructions)) s) ==>
  (MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] \/
   pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT) /\
  ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
  (!C fuel t. step_inst fuel C inst s = OK t ==>
    ?bb n. lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
           (!b. MEM b fn.fn_blocks /\ b.bb_label = t.vs_current_bb ==>
                lookup_block t.vs_current_bb fn.fn_blocks = SOME b) /\
           pure_decode_run (TAKE n (DROP (SUC s.vs_inst_idx) bb.bb_instructions))
             (t with vs_inst_idx := SUC s.vs_inst_idx))
Proof
  rewrite_tac[decode_stop_def, decodeAbortDefsTheory.in_decode_abort_prefix_def] >>
  strip_tac >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        (!b. MEM b fn.fn_blocks /\ b.bb_label = s.vs_current_bb ==>
             lookup_block s.vs_current_bb fn.fn_blocks = SOME b) /\
        get_instruction bb s.vs_inst_idx = SOME inst /\
        (decode_abort_prefix_at bb s \/
         ?n. pure_decode_run (TAKE n (DROP s.vs_inst_idx bb.bb_instructions)) s)` by
    (fs[active_inst_def, get_instruction_def] >> metis_tac[optionTheory.SOME_11]) >>
  gvs[] >>
  `(MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] \/
    pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT) /\
   (!t. step_inst_base inst s = OK t ==>
     ?n. pure_decode_run (TAKE n (DROP (SUC s.vs_inst_idx) bb.bb_instructions))
           (t with vs_inst_idx := SUC s.vs_inst_idx))` by
    metis_tac[decode_pure_window, decode_abort_window] >>
  `~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE` by
    (fs[decodeAbortDefsTheory.pure_decode_opcode_def,
        decodeAbortDefsTheory.operand_only_opcode_def] >>
     gvs[is_terminator_def]) >>
  fs[] >> rpt strip_tac >>
  drule_all_then strip_assume_tac venomInstPropsTheory.step_preserves_control_flow >>
  gvs[step_inst_non_invoke] >> metis_tac[]
QED

Theorem frame_reachable_until_decode:
  !vs C stk PG G tn fn inst s.
  frame_reachable vs C stk PG G tn fn inst s ==>
  frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s \/
  (?bb n. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
          (!b. MEM b fn.fn_blocks /\ b.bb_label = s.vs_current_bb ==>
               lookup_block s.vs_current_bb fn.fn_blocks = SOME b) /\
          pure_decode_run (TAKE n (DROP s.vs_inst_idx bb.bb_instructions)) s)
Proof
  ho_match_mp_tac frame_reachable_ind >> rpt conj_tac
  >- (rpt strip_tac >> disj1_tac >> irule frame_reachable_while_entry >>
      metis_tac[])
  >- (rpt gen_tac >> strip_tac >>
      rename1 `step_inst fuel C inst s = OK post` >>
      Cases_on `frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
                  vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s`
      >- (disj1_tac >> irule frame_reachable_while_next >> metis_tac[]) >>
      disj2_tac >>
      mp_tac (Q.INST [`G` |-> `G`, `tn` |-> `tn`, `fn` |-> `fn`,
        `inst` |-> `inst`, `s` |-> `s`] decode_frame_window) >>
      impl_tac >- metis_tac[] >>
      simp[] >> metis_tac[])
  >- (rpt strip_tac >> disj1_tac >>
      irule frame_reachable_while_block >>
      metis_tac[decode_frame_window])
  >- (rpt strip_tac >> disj1_tac >>
      irule frame_reachable_while_call >>
      metis_tac[decode_frame_window])
  >> rpt strip_tac >> disj1_tac >>
  irule frame_reachable_while_ret >>
  metis_tac[decode_frame_window, step_inst_non_invoke,
            opcodeClassTheory.step_inst_base_no_intret]
QED

Triviality frame_reachable_exit_while:
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  (is_terminator inst.inst_opcode \/ inst.inst_opcode = INVOKE \/
   ?fuel r u. step_inst fuel C inst s = IntRet r u) ==>
  frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s
Proof
  strip_tac >>
  `~(decode_stop G tn fn s \/
     ?bb n. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
       (!b. MEM b fn.fn_blocks /\ b.bb_label = s.vs_current_bb ==>
            lookup_block s.vs_current_bb fn.fn_blocks = SOME b) /\
       pure_decode_run (TAKE n (DROP s.vs_inst_idx bb.bb_instructions)) s)` by
    (strip_tac >>
     mp_tac (Q.INST [`G` |-> `G`, `tn` |-> `tn`, `fn` |-> `fn`,
                     `inst` |-> `inst`, `s` |-> `s`] decode_frame_window) >>
     (impl_tac >- metis_tac[]) >>
     strip_tac >> gvs[step_inst_non_invoke] >>
     metis_tac[opcodeClassTheory.step_inst_base_no_intret]) >>
  drule frame_reachable_until_decode >> metis_tac[]
QED

Theorem frame_reachable_after_nonwindow_while_not_decode_stop:
  frame_reachable vs C stk PG G tn fn inst s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  (!i. s.vs_inst_idx = SUC i ==>
     ~(pure_decode_opcode (EL i bb.bb_instructions).inst_opcode \/
       MEM (EL i bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT])) ==>
  frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s
Proof
  strip_tac >>
  qpat_x_assum `frame_reachable _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[Once frame_reachable_cases] >> strip_tac >> gvs[]
  >- metis_tac[frame_reachable_while_entry]
  >- (rename1 `step_inst fuel C mid pre = OK post` >>
      rename1 `frame_reachable vs C stk PG GP tp fn mid pre` >>
      drule_all_then strip_assume_tac venomInstPropsTheory.step_preserves_control_flow >>
      `lookup_block pre.vs_current_bb fn.fn_blocks = SOME bb` by fs[] >>
      `¬(pure_decode_opcode (EL pre.vs_inst_idx bb.bb_instructions).inst_opcode \/
        MEM (EL pre.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT])`
        by fs[] >>
      `frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
        vs C stk PG GP tp fn mid pre /\ ~decode_stop GP tp fn pre` by
        (drule frame_reachable_until_decode >> strip_tac >>
         CCONTR_TAC >> fs[] >>
         `!b. MEM b fn.fn_blocks /\ b.bb_label = pre.vs_current_bb ==>
            lookup_block pre.vs_current_bb fn.fn_blocks = SOME b` by
           (fs[decode_stop_def] >> metis_tac[]) >>
         `mid = EL pre.vs_inst_idx bb.bb_instructions` by
           (`lookup_block pre.vs_current_bb fn.fn_blocks = SOME bb` by simp[] >>
            qpat_assum `active_inst fn mid pre` mp_tac >>
            qpat_assum `lookup_block pre.vs_current_bb fn.fn_blocks = SOME bb` mp_tac >>
            qpat_assum `!b. MEM b fn.fn_blocks /\ _ ==> _` mp_tac >>
            POP_ASSUM_LIST (K all_tac) >>
            simp[active_inst_def] >> metis_tac[optionTheory.SOME_11]) >>
         mp_tac (Q.INST [`G` |-> `GP`, `tn` |-> `tp`, `fn` |-> `fn`,
                        `inst` |-> `mid`, `s` |-> `pre`] decode_frame_window) >>
         (impl_tac >- metis_tac[]) >> fs[]) >>
      irule frame_reachable_while_next >> metis_tac[])
  >- (rename1 `step_inst fuel C mid pre = OK post` >>
      rename1 `frame_reachable vs C stk PG GP tp fn mid pre` >>
      `frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
        vs C stk PG GP tp fn mid pre /\ ~decode_stop GP tp fn pre` by
        (irule frame_reachable_exit_while >> simp[] >> metis_tac[]) >>
      irule frame_reachable_while_block >> simp[] >> qexistsl_tac [`fuel`,`mid`,`pre`] >> simp[])
  >- (rename1 `decode_invoke mid = SOME (nm,ops)` >>
      rename1 `frame_reachable vs C stk PG GP tp caller mid pre` >>
      `frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
        vs C stk PG GP tp caller mid pre /\ ~decode_stop GP tp caller pre` by
        (irule frame_reachable_exit_while >> simp[] >> metis_tac[]) >>
      irule frame_reachable_while_call >> metis_tac[])
  >> rename1 `step_inst fuel C mid pre = IntRet ret post` >>
  rename1 `frame_reachable vs C (f::stk) PG GP tp caller mid pre` >>
  `frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C (f::stk) PG GP tp caller mid pre /\ ~decode_stop GP tp caller pre` by
    (irule frame_reachable_exit_while >> simp[] >> metis_tac[]) >>
  irule frame_reachable_while_ret >> metis_tac[]
QED

Theorem frame_reachable_while_not_decode_stop:
  frame_reachable vs C stk PG G tn fn inst s /\
  ~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  ~pure_decode_opcode inst.inst_opcode /\ inst.inst_opcode <> ASSERT ==>
  frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s
Proof
  strip_tac >>
  `active_inst fn inst s` by
    (qpat_x_assum `frame_reachable _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[Once frame_reachable_cases] >> metis_tac[]) >>
  drule frame_reachable_until_decode >>
  metis_tac[decode_frame_window]
QED

Theorem frame_reachable_nonwindow_ptr_state_ok:
  ptr_discipline lo C vs /\ frame_reachable vs C stk PG G tn fn inst s /\
  active_inst fn inst s /\
  ~(pure_decode_opcode inst.inst_opcode \/
    MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) ==>
  access_ok lo G fn inst s /\ taint_ok fn tn inst s
Proof
  strip_tac >>
  `~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
   ~pure_decode_opcode inst.inst_opcode /\ inst.inst_opcode <> ASSERT` by fs[] >>
  drule_all_then strip_assume_tac frame_reachable_while_not_decode_stop >>
  fs[ptr_discipline_def, ptr_state_ok_def] >> metis_tac[]
QED

Theorem decode_stop_without_assert:
  EVERY (\bb. EVERY (\i. i.inst_opcode <> ASSERT) bb.bb_instructions)
    fn.fn_blocks ==> ~decode_stop G tn fn s
Proof
  strip_tac >> strip_tac >>
  gvs[decode_stop_def, decodeAbortDefsTheory.in_decode_abort_prefix_def] >>
  drule venomExecPropsTheory.lookup_block_MEM >> strip_tac >>
  qpat_x_assum `EVERY _ fn.fn_blocks`
    (mp_tac o BETA_RULE o ONCE_REWRITE_RULE [EVERY_MEM]) >>
  disch_then (drule_then assume_tac) >>
  Cases_on `s.vs_inst_idx < LENGTH bb.bb_instructions /\
            MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode
                [MLOAD; ILOAD; SHA3]`
  >- (gvs[decodeAbortDefsTheory.decode_abort_prefix_at_def,
          decodeAbortDefsTheory.read_window_anchored_def, EVERY_EL] >>
      res_tac >> fs[]) >>
  fs[decodeAbortDefsTheory.decode_abort_prefix_at_def] >> fs[] >>
  drule_then (qx_choose_then `assert_inst` strip_assume_tac)
    decodeAbortDefsTheory.pure_decode_run_requires_assert >>
  `MEM assert_inst bb.bb_instructions` by (drule MEM_DROP_IMP >> simp[]) >>
  qpat_x_assum `EVERY _ bb.bb_instructions`
    (mp_tac o BETA_RULE o ONCE_REWRITE_RULE [EVERY_MEM]) >>
  disch_then (qspec_then `assert_inst` mp_tac) >> simp[]
QED

Triviality decode_window_step_fields:
  (MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] \/
   pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT) /\
  step_inst fuel C inst s = OK t ==>
  t.vs_allocas = s.vs_allocas /\ t.vs_initial_fmp = s.vs_initial_fmp /\
  t.vs_fmp = s.vs_fmp /\ t.vs_gas_readings = s.vs_gas_readings /\
  t.vs_alloca_next = s.vs_alloca_next
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `inst.inst_opcode <> INVOKE` by
    gvs[decodeAbortDefsTheory.pure_decode_opcode_def,
        decodeAbortDefsTheory.operand_only_opcode_def] >>
  `step_inst_base inst s = OK t` by
    metis_tac[step_inst_non_invoke] >>
  mp_tac (Q.INST [`inst` |-> `inst`, `s` |-> `s`, `t` |-> `t`]
    decodeAbortDefsTheory.decode_window_step_vars) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (pure_once_rewrite_tac o single) >> simp[]
QED

Theorem frame_reachable_decode_stop_fields:
  !vs C stk PG G tn fn inst s.
    frame_reachable vs C stk PG G tn fn inst s ==>
    frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn inst s \/
    ?G0 tn0 i0 s0 bb n.
      frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
        vs C stk PG G0 tn0 fn i0 s0 /\ decode_stop G0 tn0 fn s0 /\
      s.vs_allocas = s0.vs_allocas /\ s.vs_initial_fmp = s0.vs_initial_fmp /\
      s.vs_fmp = s0.vs_fmp /\ s.vs_gas_readings = s0.vs_gas_readings /\
      s.vs_alloca_next = s0.vs_alloca_next /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      (!b. MEM b fn.fn_blocks /\ b.bb_label = s.vs_current_bb ==>
           lookup_block s.vs_current_bb fn.fn_blocks = SOME b) /\
      pure_decode_run (TAKE n (DROP s.vs_inst_idx bb.bb_instructions)) s
Proof
  ho_match_mp_tac frame_reachable_ind >> rpt conj_tac
  >- (rpt strip_tac >> disj1_tac >> irule frame_reachable_while_entry >>
      metis_tac[])
  >- (rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
      rename1 `step_inst fuel C inst s = OK post` >>
      Cases_on `frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
                  vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s`
      >- (disj1_tac >> irule frame_reachable_while_next >> metis_tac[]) >>
      disj2_tac >>
      `?G0 tn0 i0 s0.
         frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
           vs C stk PG G0 tn0 fn i0 s0 /\ decode_stop G0 tn0 fn s0 /\
         s.vs_allocas = s0.vs_allocas /\ s.vs_initial_fmp = s0.vs_initial_fmp /\
         s.vs_fmp = s0.vs_fmp /\ s.vs_gas_readings = s0.vs_gas_readings /\
         s.vs_alloca_next = s0.vs_alloca_next` by
        metis_tac[] >>
      mp_tac (Q.INST [`G` |-> `G`, `tn` |-> `tn`, `fn` |-> `fn`,
        `inst` |-> `inst`, `s` |-> `s`] decode_frame_window) >>
      (impl_tac >- metis_tac[]) >>
      disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
      `post.vs_allocas = s.vs_allocas /\ post.vs_initial_fmp = s.vs_initial_fmp /\
       post.vs_fmp = s.vs_fmp /\ post.vs_gas_readings = s.vs_gas_readings /\
       post.vs_alloca_next = s.vs_alloca_next` by
        metis_tac[decode_window_step_fields] >>
      qpat_x_assum `!C fuel t. step_inst fuel C inst s = OK t ==> _`
        (qspecl_then [`C`, `fuel`, `post`] mp_tac) >> simp[] >> strip_tac >>
      qexistsl_tac [`G0`, `tn0`, `i0`, `s0`, `bb`, `n`] >> simp[]) >>
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >> disj1_tac
  >- (irule frame_reachable_while_block >> metis_tac[decode_frame_window])
  >- (irule frame_reachable_while_call >> metis_tac[decode_frame_window]) >>
  irule frame_reachable_while_ret >>
  metis_tac[decode_frame_window, step_inst_non_invoke,
            opcodeClassTheory.step_inst_base_no_intret]
QED

Theorem decode_abort_prefix_step:
  get_instruction bb s.vs_inst_idx = SOME inst /\ decode_abort_prefix_at bb s ==>
  ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> GAS /\
  (!fuel ctx t. step_inst fuel ctx inst s = OK t ==>
    t.vs_current_bb = s.vs_current_bb /\ t.vs_requests = s.vs_requests /\
    decode_abort_prefix_at bb (t with vs_inst_idx := SUC s.vs_inst_idx))
Proof
  strip_tac >>
  drule_all decode_abort_window >>
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  `~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> GAS` by
    gvs[decodeAbortDefsTheory.pure_decode_opcode_def,
        decodeAbortDefsTheory.operand_only_opcode_def, is_terminator_def] >>
  simp[] >> rpt gen_tac >> strip_tac >>
  drule_all venomInstPropsTheory.step_preserves_control_flow >> strip_tac >>
  `t.vs_requests = s.vs_requests` by
    (`step_inst_base inst s = OK t` by metis_tac[step_inst_non_invoke] >>
     mp_tac (Q.INST [`inst` |-> `inst`, `s` |-> `s`, `t` |-> `t`]
       decodeAbortDefsTheory.decode_window_step_vars) >>
     (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     disch_then (pure_once_rewrite_tac o single) >> simp[]) >>
  simp[] >>
  `?m. pure_decode_run (TAKE m (DROP (SUC s.vs_inst_idx) bb.bb_instructions))
          (t with vs_inst_idx := SUC s.vs_inst_idx)` by
    (qpat_assum `!t. step_inst_base inst s = OK t ==> _`
       (qspec_then `t` assume_tac) >> metis_tac[step_inst_non_invoke]) >>
  drule decodeAbortDefsTheory.pure_decode_take_prefix >> strip_tac >>
  qabbrev_tac `next = t with vs_inst_idx := SUC s.vs_inst_idx` >>
  `pure_decode_run (DROP next.vs_inst_idx bb.bb_instructions) next` by
    simp[Abbr `next`] >>
  `next.vs_inst_idx < LENGTH bb.bb_instructions` by
    (spose_not_then assume_tac >>
     `DROP next.vs_inst_idx bb.bb_instructions = []` by simp[] >>
     qpat_assum `DROP next.vs_inst_idx bb.bb_instructions = []` (fn drop =>
       qpat_assum `pure_decode_run (DROP next.vs_inst_idx bb.bb_instructions) next`
         (mp_tac o REWRITE_RULE [drop])) >>
     simp[decodeAbortDefsTheory.pure_decode_run_def]) >>
  `~MEM (EL next.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]` by
    (`DROP next.vs_inst_idx bb.bb_instructions =
        EL next.vs_inst_idx bb.bb_instructions :: DROP (SUC next.vs_inst_idx) bb.bb_instructions` by
       (irule rich_listTheory.DROP_CONS_EL >> simp[]) >>
     qpat_assum `DROP next.vs_inst_idx bb.bb_instructions = _` (fn drop =>
       qpat_assum `pure_decode_run (DROP next.vs_inst_idx bb.bb_instructions) next`
         (mp_tac o REWRITE_RULE [drop])) >>
     simp[decodeAbortDefsTheory.pure_decode_run_def, decodeAbortDefsTheory.decode_fault_at_def,
          decodeAbortDefsTheory.pure_decode_opcode_def, decodeAbortDefsTheory.operand_only_opcode_def] >>
     strip_tac >> gvs[]) >>
  simp[decodeAbortDefsTheory.decode_abort_prefix_at_def]
QED

Theorem frame_reachable_while_unrestricted:
  !Q vs ctx stk PG G tn fn inst s.
    frame_reachable_while Q vs ctx stk PG G tn fn inst s ==>
    frame_reachable vs ctx stk PG G tn fn inst s
Proof
  ho_match_mp_tac frame_reachable_while_ind >> rpt conj_tac
  >- metis_tac[frame_reachable_entry]
  >- metis_tac[frame_reachable_next]
  >- metis_tac[frame_reachable_block]
  >- metis_tac[frame_reachable_call] >>
  metis_tac[frame_reachable_ret]
QED

Theorem frame_reachable_unguarded:
  !vs C stk PG G tn fn inst s.
    frame_reachable_while (\G tn fn inst s. T) vs C stk PG G tn fn inst s <=>
    frame_reachable vs C stk PG G tn fn inst s
Proof
  simp[EQ_IMP_THM, FORALL_AND_THM] >> conj_tac
  >- metis_tac[frame_reachable_while_unrestricted] >>
  ho_match_mp_tac frame_reachable_ind >> rpt conj_tac >> rpt strip_tac
  >- (irule frame_reachable_while_entry >> metis_tac[])
  >- (irule frame_reachable_while_next >> simp[] >> metis_tac[])
  >- (irule frame_reachable_while_block >> simp[] >> metis_tac[])
  >- (irule frame_reachable_while_call >> simp[] >> metis_tac[]) >>
  irule frame_reachable_while_ret >> simp[] >> metis_tac[]
QED

Theorem decode_stop_at_block:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ decode_stop G tn fn s ==>
  decode_abort_prefix_at bb s /\ decode_prefix_reloc_ok G tn fn s
Proof
  simp[decode_stop_def, decodeAbortDefsTheory.in_decode_abort_prefix_def] >>
  metis_tac[optionTheory.SOME_11]
QED

Theorem decode_stop_head_opcode:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\ decode_stop G tn fn s ==>
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] \/
  decodeAbortDefs$pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT
Proof
  strip_tac >> drule_all decode_stop_at_block >> strip_tac >>
  drule_all decode_abort_window >> simp[]
QED

Theorem decode_read_at_abort_prefix:
  decode_read_at fn inst s ==> in_decode_abort_prefix fn s
Proof
  simp[decodeAbortDefsTheory.decode_read_at_def,
       decodeAbortDefsTheory.in_decode_abort_prefix_def] >> metis_tac[]
QED

Theorem decode_pure_suffix_abort_prefix:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) s ==>
  in_decode_abort_prefix fn s
Proof
  strip_tac >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by
    (CCONTR_TAC >> fs[DROP_LENGTH_TOO_LONG,
                     decodeAbortDefsTheory.pure_decode_run_def]) >>
  `get_instruction bb s.vs_inst_idx = SOME (EL s.vs_inst_idx bb.bb_instructions)`
    by simp[get_instruction_def] >>
  drule_all decode_suffix_pure_head >> strip_tac >>
  `~MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]` by
    gvs[decodeAbortDefsTheory.pure_decode_opcode_def,
        decodeAbortDefsTheory.operand_only_opcode_def] >>
  metis_tac[decodeAbortDefsTheory.in_decode_abort_prefix_def,
            decodeAbortDefsTheory.decode_abort_prefix_nonread]
QED

Theorem decode_opcode_silent:
  pure_decode_opcode op \/ op = ASSERT ==>
  ~is_terminator op /\ op <> INVOKE /\ op <> GAS
Proof
  Cases_on `op` >>
  simp[pure_decode_opcode_def, operand_only_opcode_def, is_terminator_def]
QED
