Theory decodeStopReach
Ancestors
  ptrDiscipline decodeAbortDefs contextCodegenRel venomInstProps opcodeClass
  venomExecSemantics venomState venomInst rich_list list finite_map

Theorem reloc_var_val_identity:
  reloc_var_val G (\v. case FLOOKUP G v of NONE => 0 | SOME (b,z) => b) v w = w
Proof
  Cases_on `FLOOKUP G v` >- simp[reloc_var_val_def] >>
  rename1 `FLOOKUP G v = SOME site` >> PairCases_on `site` >>
  simp[reloc_var_val_def, wordsTheory.WORD_ADD_SUB]
QED

Theorem decode_prefix_reloc_ok_identity:
  decode_prefix_reloc_ok G tn fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  (!v. ~retpc_var fn v /\ op_taint tn (Var v) = {} ==> lookup_var v t = lookup_var v s) /\
  (!v. ~retpc_var fn v /\ IS_SOME (lookup_var v s) ==> IS_SOME (lookup_var v t)) /\
  t.vs_labels = s.vs_labels /\ t.vs_call_ctx = s.vs_call_ctx /\
  t.vs_returndata = s.vs_returndata /\ t.vs_code = s.vs_code /\
  t.vs_data_section = s.vs_data_section ==>
  if s.vs_inst_idx < LENGTH bb.bb_instructions /\
     MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]
  then
    ?m t' out.
      read_window_anchored bb.bb_instructions s.vs_inst_idx m /\
      step_inst_base (EL s.vs_inst_idx bb.bb_instructions) t = OK t' /\
      (EL s.vs_inst_idx bb.bb_instructions).inst_outputs = [out] /\
      !v. pure_decode_run
        (TAKE (m - s.vs_inst_idx) (DROP (SUC s.vs_inst_idx) bb.bb_instructions))
        (update_var out v t' with vs_inst_idx := SUC t.vs_inst_idx)
  else pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) t
Proof
  simp[decode_prefix_reloc_ok_def] >> strip_tac >>
  `bb' = bb` by metis_tac[optionTheory.SOME_11] >> gvs[] >>
  qpat_assum `!reloc t. _` (qspecl_then
    [`\v. case FLOOKUP G v of NONE => 0 | SOME (b,z) => b`, `t`] mp_tac) >>
  impl_tac >- (asm_simp_tac (srw_ss()) [reloc_var_val_identity] >>
               rpt strip_tac >> Cases_on `lookup_var v s` >>
               simp[reloc_var_val_identity]) >>
  simp[]
QED

Theorem decode_prefix_reloc_ok_abort_prefix:
  decode_prefix_reloc_ok G tn fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
  decode_abort_prefix_at bb s
Proof
  strip_tac >>
  mp_tac (Q.INST [`t` |-> `s`] decode_prefix_reloc_ok_identity) >>
  asm_rewrite_tac[decode_abort_prefix_at_def] >> simp[]
QED

Theorem decode_reloc_extend_live:
  (!v b z. live v /\ FLOOKUP (G : string |-> num # num) v = SOME (b,z) ==>
    ((f : string -> num) v = b \/ f v + z < dimword (:256)) /\
    (b + z < 2 ** 254 ==> f v + z < 2 ** 254)) /\
  (!u v b z. live u /\ live v /\ FLOOKUP G u = SOME (b,z) /\
    FLOOKUP G v = SOME (b,z) /\ 0 < z ==> f u = f v) ==>
  ?reloc.
    (!v b z. FLOOKUP G v = SOME (b,z) ==>
      (reloc v = b \/ reloc v + z < dimword (:256)) /\
      (b + z < 2 ** 254 ==> reloc v + z < 2 ** 254)) /\
    (!u v b z. FLOOKUP G u = SOME (b,z) /\ FLOOKUP G v = SOME (b,z) /\
      0 < z ==> reloc u = reloc v) /\
    (!v b z. live v /\ FLOOKUP G v = SOME (b,z) ==> reloc v = f v)
Proof
  strip_tac >>
  `!b z. ?c. (c = b \/ c + z < dimword (:256)) /\
    (b + z < 2 ** 254 ==> c + z < 2 ** 254) /\
    (!v. 0 < z /\ live v /\ FLOOKUP G v = SOME (b,z) ==> c = f v)` by
    (rpt gen_tac >>
     Cases_on `?v. 0 < z /\ live v /\ FLOOKUP G v = SOME (b,z)`
     >- (pop_assum (qx_choose_then `u` strip_assume_tac) >>
         qexists_tac `f u` >> metis_tac[]) >>
     qexists_tac `b` >> metis_tac[]) >>
  pop_assum (qx_choose_then `choose` assume_tac o CONV_RULE SKOLEM_CONV) >>
  qexists_tac `\v. case FLOOKUP G v of NONE => 0
    | SOME (b,z) => if z = 0 then if live v then f v else b else choose b z` >>
  BETA_TAC >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> asm_rewrite_tac[] >>
      Cases_on `z = 0`
      >- (Cases_on `live v`
          >- (`(f v = b \/ f v + z < dimword (:256)) /\
                (b + z < 2 ** 254 ==> f v + z < 2 ** 254)` by metis_tac[] >>
              gvs[]) >>
          gvs[]) >>
      `(choose b z = b \/ choose b z + z < dimword (:256)) /\
        (b + z < 2 ** 254 ==> choose b z + z < 2 ** 254)` by metis_tac[] >>
      gvs[])
  >- (rpt gen_tac >> strip_tac >>
      `z <> 0` by decide_tac >> asm_simp_tac (srw_ss()) []) >>
  rpt gen_tac >> strip_tac >> Cases_on `z = 0`
  >- gvs[] >>
  `0 < z` by decide_tac >>
  `choose b z = f v` by metis_tac[] >> asm_simp_tac (srw_ss()) []
QED

Theorem decode_pure_window:
  get_instruction bb s.vs_inst_idx = SOME inst /\
  pure_decode_run (TAKE n (DROP s.vs_inst_idx bb.bb_instructions)) s ==>
  (pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT \/
   (inst.inst_opcode = NOP /\
    inst.inst_operands = [] /\ inst.inst_outputs = [])) /\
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
  (pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT \/
   (inst.inst_opcode = NOP /\
    inst.inst_operands = [] /\ inst.inst_outputs = [])) /\
  (!t. step_inst_base inst s = OK t ==>
    pure_decode_run (DROP (SUC s.vs_inst_idx) bb.bb_instructions)
      (t with vs_inst_idx := SUC s.vs_inst_idx))
Proof
  strip_tac >>
  mp_tac (Q.INST [`n` |-> `LENGTH (DROP s.vs_inst_idx bb.bb_instructions)`]
    decode_pure_window) >> simp[] >>
  metis_tac[pure_decode_take_prefix]
QED

Triviality decode_read_result:
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  inst.inst_outputs = [out] /\ step_inst_base inst s = OK t ==>
  ?v. update_var out v t = t
Proof
  strip_tac >> drule_all decode_read_step_result >> strip_tac >>
  qexists_tac `w` >> simp[update_var_def, finite_mapTheory.FUPDATE_EQ]
QED

Theorem decode_abort_window:
  get_instruction bb s.vs_inst_idx = SOME inst /\ decode_abort_prefix_at bb s ==>
  (MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] \/
   pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT \/
   (inst.inst_opcode = NOP /\
    inst.inst_operands = [] /\ inst.inst_outputs = [])) /\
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

Theorem active_inst_selected_block:
  active_inst fn inst s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  (!b. MEM b fn.fn_blocks /\ b.bb_label = s.vs_current_bb ==>
       lookup_block s.vs_current_bb fn.fn_blocks = SOME b) ==>
  get_instruction bb s.vs_inst_idx = SOME inst
Proof
  simp[active_inst_def, get_instruction_def] >> metis_tac[optionTheory.SOME_11]
QED

Theorem decode_frame_window:
  active_inst fn inst s /\
  (decode_stop G tn fn s \/
   ?bb n. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
          (!b. MEM b fn.fn_blocks /\ b.bb_label = s.vs_current_bb ==>
               lookup_block s.vs_current_bb fn.fn_blocks = SOME b) /\
          pure_decode_run (TAKE n (DROP s.vs_inst_idx bb.bb_instructions)) s) ==>
  (MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] \/
   pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT \/
   (inst.inst_opcode = NOP /\
    inst.inst_operands = [] /\ inst.inst_outputs = [])) /\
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
    metis_tac[active_inst_selected_block] >>
  gvs[] >>
  `(MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] \/
    pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT \/
    (inst.inst_opcode = NOP /\
     inst.inst_operands = [] /\ inst.inst_outputs = [])) /\
   (!t. step_inst_base inst s = OK t ==>
     ?n. pure_decode_run (TAKE n (DROP (SUC s.vs_inst_idx) bb.bb_instructions))
           (t with vs_inst_idx := SUC s.vs_inst_idx))` by
    metis_tac[decode_pure_window, decode_abort_window] >>
  `~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE` by
    metis_tac[read_window_opcode_facts, MEM] >>
  fs[] >> rpt strip_tac >>
  drule_all_then strip_assume_tac venomInstPropsTheory.step_preserves_control_flow >>
  gvs[step_inst_non_invoke] >> metis_tac[]
QED

Triviality decode_window_step_fields:
  (MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] \/
   pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT \/
   inst.inst_opcode = NOP) /\
  step_inst fuel C inst s = OK t ==>
  t.vs_allocas = s.vs_allocas /\ t.vs_initial_fmp = s.vs_initial_fmp /\
  t.vs_fmp = s.vs_fmp /\ t.vs_gas_readings = s.vs_gas_readings /\
  t.vs_alloca_next = s.vs_alloca_next
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `inst.inst_opcode <> INVOKE` by
    metis_tac[read_window_opcode_facts, MEM] >>
  `step_inst_base inst s = OK t` by
    metis_tac[step_inst_non_invoke] >>
  mp_tac (Q.INST [`inst` |-> `inst`, `s` |-> `s`, `t` |-> `t`]
    decodeAbortDefsTheory.decode_window_step_vars) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (pure_once_rewrite_tac o single) >> simp[]
QED

Theorem frame_reachable_decode_stop_fields:
  !vs C stk PG G tn fn inst s.
    frame_reachable retaint vs C stk PG G tn fn inst s ==>
    frame_reachable_while retaint (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn inst s \/
    ?G0 tn0 i0 s0 bb n.
      frame_reachable_while retaint (\G tn fn inst s. ~decode_stop G tn fn s)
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
      Cases_on `frame_reachable_while retaint (\G tn fn inst s. ~decode_stop G tn fn s)
                  vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s`
      >- (disj1_tac >> irule frame_reachable_while_next >> metis_tac[]) >>
      disj2_tac >>
      `?G0 tn0 i0 s0.
         frame_reachable_while retaint (\G tn fn inst s. ~decode_stop G tn fn s)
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

Theorem frame_reachable_until_decode:
  !vs C stk PG G tn fn inst s.
  frame_reachable retaint vs C stk PG G tn fn inst s ==>
  frame_reachable_while retaint (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s \/
  (?bb n. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
          (!b. MEM b fn.fn_blocks /\ b.bb_label = s.vs_current_bb ==>
               lookup_block s.vs_current_bb fn.fn_blocks = SOME b) /\
          pure_decode_run (TAKE n (DROP s.vs_inst_idx bb.bb_instructions)) s)
Proof
  rpt strip_tac >>
  drule_then strip_assume_tac frame_reachable_decode_stop_fields >>
  simp[] >> metis_tac[]
QED

Triviality frame_reachable_exit_while:
  frame_reachable retaint vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  (is_terminator inst.inst_opcode \/ inst.inst_opcode = INVOKE \/
   ?fuel r u. step_inst fuel C inst s = IntRet r u) ==>
  frame_reachable_while retaint (\G tn fn inst s. ~decode_stop G tn fn s)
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
  frame_reachable retaint vs C stk PG G tn fn inst s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  (!i. s.vs_inst_idx = SUC i ==>
     ~(pure_decode_opcode (EL i bb.bb_instructions).inst_opcode \/
       MEM (EL i bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP])) ==>
  frame_reachable_while retaint (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s
Proof
  strip_tac >>
  qpat_x_assum `frame_reachable retaint _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[Once frame_reachable_cases] >> strip_tac >> gvs[]
  >- metis_tac[frame_reachable_while_entry]
  >- (rename1 `step_inst fuel C mid pre = OK post` >>
      rename1 `frame_reachable retaint vs C stk PG GP tp fn mid pre` >>
      drule_all_then strip_assume_tac venomInstPropsTheory.step_preserves_control_flow >>
      `lookup_block pre.vs_current_bb fn.fn_blocks = SOME bb` by fs[] >>
      `¬(pure_decode_opcode (EL pre.vs_inst_idx bb.bb_instructions).inst_opcode \/
        MEM (EL pre.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP])`
        by fs[] >>
      `frame_reachable_while retaint (\G tn fn inst s. ~decode_stop G tn fn s)
        vs C stk PG GP tp fn mid pre /\ ~decode_stop GP tp fn pre` by
        (drule frame_reachable_until_decode >> strip_tac >>
         CCONTR_TAC >> fs[] >>
         `!b. MEM b fn.fn_blocks /\ b.bb_label = pre.vs_current_bb ==>
            lookup_block pre.vs_current_bb fn.fn_blocks = SOME b` by
           (fs[decode_stop_def] >> metis_tac[]) >>
         `mid = EL pre.vs_inst_idx bb.bb_instructions` by
           (drule_all active_inst_selected_block >> simp[get_instruction_def] >>
            metis_tac[optionTheory.SOME_11]) >>
         mp_tac (Q.INST [`G` |-> `GP`, `tn` |-> `tp`, `fn` |-> `fn`,
                        `inst` |-> `mid`, `s` |-> `pre`] decode_frame_window) >>
         (impl_tac >- metis_tac[]) >> fs[]) >>
      irule frame_reachable_while_next >> metis_tac[])
  >- (rename1 `step_inst fuel C mid pre = OK post` >>
      rename1 `frame_reachable retaint vs C stk PG GP tp fn mid pre` >>
      `frame_reachable_while retaint (\G tn fn inst s. ~decode_stop G tn fn s)
        vs C stk PG GP tp fn mid pre /\ ~decode_stop GP tp fn pre` by
        (irule frame_reachable_exit_while >> simp[] >> metis_tac[]) >>
      irule frame_reachable_while_block >> simp[] >> qexistsl_tac [`fuel`,`mid`,`pre`] >> simp[])
  >- (rename1 `decode_invoke mid = SOME (nm,ops)` >>
      rename1 `frame_reachable retaint vs C stk PG GP tp caller mid pre` >>
      `frame_reachable_while retaint (\G tn fn inst s. ~decode_stop G tn fn s)
        vs C stk PG GP tp caller mid pre /\ ~decode_stop GP tp caller pre` by
        (irule frame_reachable_exit_while >> simp[] >> metis_tac[]) >>
      irule frame_reachable_while_call >> metis_tac[])
  >> rename1 `step_inst fuel C mid pre = IntRet ret post` >>
  rename1 `frame_reachable retaint vs C (f::stk) PG GP tp caller mid pre` >>
  `frame_reachable_while retaint (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C (f::stk) PG GP tp caller mid pre /\ ~decode_stop GP tp caller pre` by
    (irule frame_reachable_exit_while >> simp[] >> metis_tac[]) >>
  irule frame_reachable_while_ret >> metis_tac[]
QED

Theorem frame_reachable_outside_decode_window:
  frame_reachable retaint vs C stk PG G tn fn inst s /\
  ~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  ~pure_decode_opcode inst.inst_opcode /\ inst.inst_opcode <> ASSERT /\
  ~(inst.inst_opcode = NOP /\ inst.inst_operands = [] /\ inst.inst_outputs = []) ==>
  frame_reachable_while retaint (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s
Proof
  strip_tac >>
  `active_inst fn inst s` by
    (qpat_x_assum `frame_reachable retaint _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[Once frame_reachable_cases] >> metis_tac[]) >>
  drule frame_reachable_until_decode >>
  metis_tac[decode_frame_window]
QED

Theorem frame_reachable_while_not_decode_stop:
  frame_reachable retaint vs C stk PG G tn fn inst s /\
  ~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  ~pure_decode_opcode inst.inst_opcode /\ inst.inst_opcode <> ASSERT /\
  inst.inst_opcode <> NOP ==>
  frame_reachable_while retaint (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s
Proof
  strip_tac >> irule frame_reachable_outside_decode_window >> simp[]
QED

Theorem empty_nop_ptr_state_ok:
  inst.inst_opcode = NOP /\ inst.inst_operands = [] /\ inst.inst_outputs = [] ==>
  access_ok lo G fn inst s /\ taint_ok fn tn inst s
Proof
  simp[access_ok_def, taint_ok_def, source_memory_read_ranges_def,
       codegenRelTheory.source_memory_write_ranges_def]
QED

Theorem frame_reachable_nonwindow_ptr_state_ok:
  ptr_discipline retaint lo C vs /\ frame_reachable retaint vs C stk PG G tn fn inst s /\
  active_inst fn inst s /\
  ~(pure_decode_opcode inst.inst_opcode \/
    MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) ==>
  access_ok lo G fn inst s /\ taint_ok fn tn inst s
Proof
  strip_tac >>
  Cases_on `inst.inst_opcode = NOP /\ inst.inst_operands = [] /\ inst.inst_outputs = []`
  >- metis_tac[empty_nop_ptr_state_ok] >>
  `~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
   ~pure_decode_opcode inst.inst_opcode /\ inst.inst_opcode <> ASSERT` by fs[] >>
  drule_all_then strip_assume_tac frame_reachable_outside_decode_window >>
  fs[ptr_discipline_def, ptr_state_ok_def] >> metis_tac[]
QED

Theorem decode_stop_without_assert:
  EVERY (\bb. EVERY (\i. i.inst_opcode <> ASSERT) bb.bb_instructions)
    fn.fn_blocks ==> ~decode_stop G tn fn s
Proof
  strip_tac >> strip_tac >>
  fs[decode_stop_def, decodeAbortDefsTheory.in_decode_abort_prefix_def] >>
  drule decode_abort_prefix_requires_assert >> strip_tac >>
  `MEM i bb.bb_instructions` by metis_tac[MEM_DROP_IMP] >>
  drule venomExecPropsTheory.lookup_block_MEM >> strip_tac >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem decode_abort_prefix_step_ok:
  get_instruction bb s.vs_inst_idx = SOME inst /\ decode_abort_prefix_at bb s /\
  step_inst fuel ctx inst s = OK t ==>
  t = s with vs_vars := t.vs_vars /\
  pure_decode_run (DROP (SUC s.vs_inst_idx) bb.bb_instructions)
    (t with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >> drule_all decode_abort_window >>
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  `inst.inst_opcode <> INVOKE` by metis_tac[read_window_opcode_facts, MEM] >>
  `step_inst_base inst s = OK t` by fs[step_inst_non_invoke] >>
  conj_tac
  >- metis_tac[decodeAbortDefsTheory.decode_window_step_vars] >>
  qpat_assum `!u. step_inst_base inst s = OK u ==> _`
    (qspec_then `t` (drule_then strip_assume_tac)) >>
  drule pure_decode_take_prefix >> simp[]
QED

Theorem decode_window_no_taint_observations:
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] \/
  pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT \/
  inst.inst_opcode = NOP ==>
  (!fuel u. step_inst fuel ctx inst s = OK u ==> u.vs_requests = s.vs_requests) /\
  (!fuel h. step_inst fuel ctx inst s <> Halt h)
Proof
  disch_tac >>
  `inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode` by
    metis_tac[read_window_opcode_facts, MEM] >>
  simp[step_inst_non_invoke] >> conj_tac
  >- (rpt strip_tac >> drule_all decodeAbortDefsTheory.decode_window_step_vars >>
      disch_then (pure_once_rewrite_tac o single) >> simp[]) >>
  metis_tac[opcodeClassTheory.step_inst_base_no_halt]
QED

Theorem decode_abort_prefix_step:
  get_instruction bb s.vs_inst_idx = SOME inst /\ decode_abort_prefix_at bb s ==>
  ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> GAS /\
  (!fuel ctx t. step_inst fuel ctx inst s = OK t ==>
    t.vs_current_bb = s.vs_current_bb /\ t.vs_requests = s.vs_requests /\
    decode_abort_prefix_at bb (t with vs_inst_idx := SUC s.vs_inst_idx))
Proof
  strip_tac >> drule_all decode_abort_window >>
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  `~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> GAS` by
    metis_tac[read_window_opcode_facts, MEM] >>
  simp[] >> rpt gen_tac >> strip_tac >>
  drule_all decode_abort_prefix_step_ok >> strip_tac >>
  conj_tac
  >- (qpat_assum `t = _ with vs_vars := _` (pure_once_rewrite_tac o single) >> simp[]) >>
  conj_tac
  >- (qpat_assum `t = _ with vs_vars := _` (pure_once_rewrite_tac o single) >> simp[]) >>
  irule pure_decode_run_abort_prefix_at >> simp[]
QED

Theorem frame_reachable_while_unrestricted:
  !Q vs ctx stk PG G tn fn inst s.
    frame_reachable_while retaint Q vs ctx stk PG G tn fn inst s ==>
    frame_reachable retaint vs ctx stk PG G tn fn inst s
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
    frame_reachable_while retaint (\G tn fn inst s. T) vs C stk PG G tn fn inst s <=>
    frame_reachable retaint vs C stk PG G tn fn inst s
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
  decodeAbortDefs$pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT \/
  (inst.inst_opcode = NOP /\ inst.inst_operands = [] /\ inst.inst_outputs = [])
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
  metis_tac[in_decode_abort_prefix_def, pure_decode_run_abort_prefix_at]
QED

Theorem decode_opcode_silent:
  pure_decode_opcode op \/ op = ASSERT \/ op = NOP ==>
  ~is_terminator op /\ op <> INVOKE /\ op <> GAS
Proof
  metis_tac[read_window_opcode_facts, MEM]
QED
