(* Branch reconstruction retaining the saved return package witnesses. *)
Theory lowerDloadReturnBranch
Ancestors
  lowerDloadReturnAlignment lowerDloadReturnOrdinary
  lowerDloadSafetyControlCoverage lowerDloadEnvelopeControl lowerDloadSafetyPhiEffects
  lowerDloadSafetyAmbient lowerDloadSafetyKernel lowerDloadSafetyLocations
  decodeStopReach ptrDiscipline venomExecProofs
  venomExecSemantics venomState venomInst list contextCodegenRel
Libs
  lowerDloadReturnPackageLib

Triviality decode_pure_window:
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

Triviality decode_read_result:
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  inst.inst_outputs = [out] /\ step_inst_base inst s = OK t ==>
  ?v. update_var out v t = t
Proof
  simp[] >> strip_tac >>
  gvs[step_inst_base_opcode_eqs, exec_read1_def, AllCaseEqs(), update_var_def] >>
  metis_tac[finite_mapTheory.FUPDATE_EQ]
QED

Triviality decode_abort_window:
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

Triviality decode_frame_window:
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

Triviality frame_reachable_until_decode:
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

Theorem ld_return_point_branch_entry_static:
  ^ld_covered_ambient_static lo C C' vs0 Sigma names fn fn' /\
  ^ld_stopped_probe_point lo P C C' vs0 stk fn fn' cs fs f0 A0 Sigma names bb t /\
  get_instruction bb t.vs_inst_idx = SOME ti /\
  MEM ti.inst_opcode [JMP; JNZ; DJMP] /\
  step_inst_base ti t = OK q /\ ~q.vs_halted ==>
  ^ld_probe_entry C' fn'
    (^ld_stopped_probe_point lo P C C' vs0 stk fn fn' cs fs f0 A0 Sigma names) q
Proof
  strip_tac >>
  drule_all ld_point_alignment_static >> strip_tac >>
  qpat_x_assum `^ld_stopped_probe_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` kall_tac >>
  `ti = EL h X` by metis_tac[optionTheory.SOME_11] >>
  `o1_ctx_shape C` by fs[] >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
    (drule_all ld_sync_fn_shape >> metis_tac[o1_fn_shape_components]) >>
  `inst.inst_opcode <> DLOAD /\ inst.inst_opcode <> DLOADBYTES` by
    (Cases_on `inst.inst_opcode = DLOAD \/ inst.inst_opcode = DLOADBYTES`
     >- (`~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE` by
           fs[is_terminator_def] >>
         drule_all ld_envelope_nonterminal >>
         simp[EVERY_EL] >> disch_then (qspec_then `h` mp_tac) >>
         fs[is_terminator_def]) >> fs[]) >>
  `X = [inst]` by (drule_all ld_envelope_ordinary >> simp[]) >>
  `h = 0` by fs[] >>
  `ti = inst /\ t0 = t` by fs[ld_prefix_zero] >>
  qpat_x_assum `ti = inst` SUBST_ALL_TAC >>
  qpat_x_assum `t0 = t` SUBST_ALL_TAC >>
  qpat_x_assum `inst = EL h X` kall_tac >>
  Cases_on `frames` >- fs[] >> rename1 `ld_sync _ _ _ _ _ _ _ _ _ _ _ _ _ (f::fs') _` >>
  `fs' = fs` by fs[] >> qpat_x_assum `fs' = fs` SUBST_ALL_TAC >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [HD, TL]) >>
  `inst.inst_opcode <> INVOKE` by
    (qpat_x_assum `MEM inst.inst_opcode [JMP; JNZ; DJMP]` mp_tac >>
     rpt (pop_assum kall_tac) >> simp[MEM] >> rpt strip_tac >> gvs[]) >>
  `step_inst 0 C' inst t = OK q` by
    (drule step_inst_non_invoke >> disch_then (qspecl_then [`0`,`C'`,`t`] mp_tac) >>
     asm_rewrite_tac[]) >>
  `~decode_stop G tn fn s` by
    (drule ld_sync_source >> strip_tac >>
     drule decodeStopReachTheory.frame_reachable_while_not_decode_stop >>
     impl_tac >-
       (qpat_x_assum `MEM inst.inst_opcode [JMP; JNZ; DJMP]` mp_tac >>
        simp[decodeAbortDefsTheory.pure_decode_opcode_def,
             decodeAbortDefsTheory.operand_only_opcode_def] >>
        strip_tac >> gvs[]) >>
     simp[]) >>
  `taint_ok fn tn inst s` by
    (`ptr_discipline lo C vs0` by fs[] >>
     drule_all lowerDloadSafetyAssemblyPremisesTheory.ld_sync_taint_ok >> simp[]) >>
  qabbrev_tac `Point = ^ld_stopped_probe_point lo P C C' vs0 stk fn fn' cs fs f0 A0 Sigma names` >>
  qabbrev_tac `Guard = ^ld_probe_guard` >>
  simp[NoAsms] >> rpt gen_tac >> strip_tac >>
  rename1 `Guard C' k nb (tp with vs_inst_idx := _)` >>
  qabbrev_tac `tentry = tp with vs_inst_idx := phi_prefix_length nb.bb_instructions` >>
  `^ld_probe_guard C' k nb tentry` by fs[Abbr `Guard`] >>
  `?tentryi. get_instruction nb tentry.vs_inst_idx = SOME tentryi` by
    (drule ld_successful_body_fetch >> simp[]) >>
  `enters_block (ld_image f) q tentry` by
    (simp[enters_block_def, Abbr `tentry`] >> metis_tac[]) >>
  `active_inst (ld_image f) tentryi tentry` by
    (qpat_x_assum `get_instruction nb _ = SOME tentryi` mp_tac >>
     qpat_x_assum `eval_phis q _ = OK tp` mp_tac >>
     qpat_x_assum `lookup_block q.vs_current_bb _ = SOME nb` mp_tac >>
     qpat_x_assum `fn' = ld_image f` mp_tac >>
     qpat_x_assum `Abbrev (tentry = _)` mp_tac >>
     rpt (pop_assum kall_tac) >>
     simp[markerTheory.Abbrev_def] >> rpt strip_tac >>
     gvs[] >> simp[active_inst_def] >> qexists_tac `nb` >>
     fs[get_instruction_def] >>
     drule ld_phis_only_vars >> disch_then SUBST1_TAC >> simp[] >>
     metis_tac[lookup_block_MEM, lookup_block_label]) >>
  `ld_global lo A (f::fs) /\
   EVERY (\f. f.lf_supply = Sigma f.lf_fn.fn_name) (f::fs) /\
   EVERY (\f. !j a. j < LENGTH f.lf_Q /\ EL j f.lf_Q = SOME a ==>
      j IN P f.lf_fn.fn_name) (f::fs) /\
   (!j k. j < k /\ k < LENGTH (f::fs) ==>
      list_precedes (EL j (f::fs)).lf_fn.fn_name
        (EL k (f::fs)).lf_fn.fn_name names)` by fs[] >>
  drule_all ld_sync_control_entry_exact >> strip_tac >>
  `^ld_probe_stable lo P Sigma names fs f0 A0 A (g::fs)` by
    (irule ld_stable_head_replace >> conj_tac >- asm_rewrite_tac[] >>
     qexists_tac `f` >> asm_rewrite_tac[] >>
     rpt (pop_assum kall_tac) >> simp[]) >>
  `is_terminator inst.inst_opcode` by
    (qpat_x_assum `MEM inst.inst_opcode [JMP; JNZ; DJMP]` mp_tac >>
     rpt (pop_assum kall_tac) >> simp[MEM] >> rpt strip_tac >> gvs[is_terminator_def]) >>
  `~(jump_to lbl s).vs_halted` by
    (qpat_assum `ld_sync _ _ _ _ _ _ _ _ _ _ s t _ (f::fs) _`
       (mp_then Any mp_tac ld_sync_memory) >> strip_tac >>
     qpat_x_assum `ld_nonghost tn s t` mp_tac >>
     qpat_x_assum `~q.vs_halted` mp_tac >>
     qpat_x_assum `q = jump_to lbl t` mp_tac >>
     rpt (pop_assum kall_tac) >>
     simp[lowerDloadSafetyKernelTheory.ld_nonghost_def, jump_to_def]) >>
  `ld_return_cont C fn cs s1` by (drule_all ld_return_cont_block >> simp[]) >>
  `active_inst fn ni s1` by metis_tac[ld_sync_source] >>
  `frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    vs0 C stk PG (entry_prov fn (jump_to lbl s) G)
    (entry_taint_vars fn (jump_to lbl s) tn) fn ni s1` by
    (irule frame_reachable_while_block >> simp[] >>
     qexistsl_tac [`0`,`inst`,`s`] >> simp[]) >>
  `lookup_block tentry.vs_current_bb fn'.fn_blocks = SOME nb` by
    (simp[NoAsms, Abbr `tentry`] >>
     drule ld_phis_only_vars >> disch_then SUBST1_TAC >>
     simp[NoAsms] >> asm_rewrite_tac[]) >>
  qunabbrev_tac `Point` >> simp[NoAsms] >>
  qexistsl_tac [`PG`,`entry_prov fn (jump_to lbl s) G`,
    `entry_taint_vars fn (jump_to lbl s) tn`,
    `ni`,`s1`,`tentry`,`A`,`g::fs`,`N`,`X'`,`tentry.vs_inst_idx`,`0`] >>
  qpat_x_assum `^ld_probe_stable _ _ _ _ _ _ _ _ (g::fs)` mp_tac >>
  qpat_x_assum `ld_sync _ _ _ _ _ _ _ _ _ _ s1 tentry _ _ _` mp_tac >>
  qpat_x_assum `frame_reachable_while _ _ _ _ _ _ _ _ _ s1` mp_tac >>
  qpat_x_assum `ld_envelope g.lf_supply _ _ _ _ _` mp_tac >>
  qpat_x_assum `ld_prefix _ _ X' _ _ _ _` mp_tac >>
  qpat_x_assum `fn' = ld_image f` mp_tac >>
  qpat_x_assum `ld_image f = ld_image g` mp_tac >>
  qpat_x_assum `lookup_block tentry.vs_current_bb _ = SOME nb` mp_tac >>
  qpat_x_assum `ld_return_cont C fn cs s1` mp_tac >>
  rpt (pop_assum kall_tac) >>
  simp[NoAsms] >> rpt strip_tac >> asm_rewrite_tac[] >> metis_tac[]
QED

Theorem ld_return_point_branch_entry:
  ^ld_covered_ambient lo C C' vs0 Sigma names fn fn' /\
  ^ld_stopped_probe_point lo P C C' vs0 stk fn fn' cs fs f0 A0 Sigma names bb t /\
  get_instruction bb t.vs_inst_idx = SOME ti /\
  MEM ti.inst_opcode [JMP; JNZ; DJMP] /\
  step_inst_base ti t = OK q /\ ~q.vs_halted ==>
  ^ld_probe_entry C' fn'
    (^ld_stopped_probe_point lo P C C' vs0 stk fn fn' cs fs f0 A0 Sigma names) q
Proof
  strip_tac >> irule ld_return_point_branch_entry_static >>
  simp[] >> rpt conj_tac >>
  gvs[o1PassContractTheory.o1_run_state_ok_def] >> metis_tac[]
QED

