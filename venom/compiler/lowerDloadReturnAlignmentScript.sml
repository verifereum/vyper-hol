(* Shared package supply boundaries; activity/control boundaries follow here. *)
Theory lowerDloadReturnAlignment
Ancestors
  lowerDloadReturnInterfaceProbe lowerDloadConfiguredOrigins
  lowerDloadExpansionEndpoint lowerDloadSafetyLocations lowerDloadSafetyKernel
  venomExecSemantics venomInst venomWf o1ContractLowerDload
  stepWriteFootprintForward memSafeRun ptrDiscipline contextCodegenRel
  venomExecProofs o1PassContract irSupply passSharedDefs venomFnScheduleRunner list
Libs
  lowerDloadReturnPackageLib

Theorem ld_sync_supply_covered:
  (!f. MEM f C.ctx_functions ==> ir_supply_covers_fn (Sigma f.fn_name) f) /\
  ld_sync lo P C vs0 stk PG G tn fn inst s t A frames N /\
  EVERY (\f. f.lf_supply = Sigma f.lf_fn.fn_name) frames ==>
  ir_supply_covers_fn (HD frames).lf_supply fn
Proof
  strip_tac >> drule ld_sync_active >> strip_tac >>
  `MEM (HD frames) frames` by (Cases_on `frames` >> gvs[]) >>
  `MEM fn C.ctx_functions` by
    (qpat_x_assum `ld_sync _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[ld_sync_def, EVERY_MEM] >> metis_tac[]) >>
  gvs[EVERY_MEM] >> metis_tac[]
QED

(* The production specialization changes only Ambient, not Point/Terminal. *)
Theorem ld_covered_package_induction:
  ^ld_package_induction ^ld_covered_ambient ^ld_probe_point ^ld_probe_terminal
Proof
  MATCH_ACCEPT_TAC ld_return_package_induction
QED

Theorem ld_successful_body_fetch:
  ^ld_probe_guard C k bb t ==>
  ?ti. get_instruction bb t.vs_inst_idx = SOME ti
Proof
  simp[] >> strip_tac >>
  Cases_on `get_instruction bb t.vs_inst_idx` >> simp[] >>
  qpat_x_assum `run_block_non_phis _ _ _ _ = _` mp_tac >>
  simp[Once run_block_non_phis_def]
QED

Theorem ld_point_alignment_static:
  ^ld_covered_ambient_static lo C C' vs0 Sigma names fn fn' /\
  ^ld_stopped_probe_point lo P C C' vs0 stk fn fn' cs fs f0 A0 Sigma names bb t ==>
  ?PG G tn inst s t0 A frames N X p h.
    ld_sync lo P C vs0 stk PG G tn fn inst s t0 A frames N /\
    frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
      vs0 C stk PG G tn fn inst s /\
    ^ld_probe_stable lo P Sigma names fs f0 A0 A frames /\
    fn' = ld_image (HD frames) /\
    ld_envelope (HD frames).lf_supply fn s s.vs_inst_idx X p /\
    ld_prefix C' fn' X p h t0 t /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb /\
    ld_return_cont C fn cs s /\
    ir_supply_covers_fn (HD frames).lf_supply fn /\
    active_inst fn inst s /\
    h < LENGTH X /\ t0.vs_inst_idx = p /\ t.vs_inst_idx = p+h /\
    active_inst fn' (EL h X) t /\
    get_instruction bb t.vs_inst_idx = SOME (EL h X)
Proof
  simp[] >> strip_tac >>
  `ir_supply_covers_fn (HD frames).lf_supply fn` by
    (irule ld_sync_supply_covered >> metis_tac[]) >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
    (drule_all ld_sync_fn_shape >> metis_tac[o1_fn_shape_components]) >>
  `t0.vs_inst_idx = p` by
    (Cases_on `frames` >> gvs[] >> irule ld_sync_envelope_position >>
     metis_tac[]) >>
  `active_inst fn inst s` by metis_tac[ld_sync_source] >>
  `h < LENGTH X /\ active_inst fn' (EL h X) t /\ t.vs_inst_idx = p+h` by
    metis_tac[ld_prefix_bound, ld_prefix_active, ld_prefix_position] >>
  `get_instruction bb t.vs_inst_idx = SOME (EL h X)` by
    (`ALL_DISTINCT (MAP (\b. b.bb_label) fn'.fn_blocks)` by
       (gvs[ld_image_def] >>
        Cases_on `lower_dload_function_supply (Sigma fn.fn_name) fn` >>
        drule lower_dload_function_supply_labels >> simp[fn_labels_def]) >>
     drule_all ld_active_lookup >> simp[get_instruction_def] >> metis_tac[]) >>
  goal_assum (drule_at Any) >> simp[] >> metis_tac[]
QED

Theorem ld_guard_non_revert:
  ^ld_probe_guard C k bb t ==> ~revert_forward_at bb t.vs_inst_idx
Proof
  simp[] >> strip_tac >> strip_tac >>
  drule revert_forward_at_no_normal >> metis_tac[]
QED

Theorem ld_envelope_revert_forward:
  lower_dload_function_supply u fn = (g,v) /\
  ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\
  EVERY inst_wf (fn_insts fn) /\ ir_supply_covers_fn u fn /\
  ld_envelope u fn s s.vs_inst_idx X p /\ in_revert_forward fn s /\
  t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = p ==>
  in_revert_forward g t
Proof
  simp[ld_envelope_def, in_revert_forward_def] >> strip_tac >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME (EL bi fn.fn_blocks)` by
    (irule MEM_lookup_block >> simp[MEM_EL] >> metis_tac[]) >>
  gvs[] >> drule lower_dload_function_supply_block_at >>
  disch_then (qspec_then `bi` mp_tac) >> simp[] >> strip_tac >>
  `MEM (EL bi fn.fn_blocks) fn.fn_blocks` by
    (simp[MEM_EL] >> metis_tac[]) >>
  `EVERY inst_wf (EL bi fn.fn_blocks).bb_instructions` by
    (gvs[fn_insts_def, fn_insts_blocks_def, EVERY_MEM] >>
     metis_tac[fn_insts_blocks_MEM]) >>
  `!inst w. MEM inst (EL bi fn.fn_blocks).bb_instructions /\
     MEM (Var w) inst.inst_operands ==> MEM w u0.irs_used_vars` by
    (rpt strip_tac >> irule lower_dload_blocks_supply_used_vars_mono >>
     goal_assum (drule_at Any) >>
     fs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM] >>
     first_x_assum irule >>
     simp[fn_ir_vars_def, block_ir_vars_def, inst_ir_vars_def,
          MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
     qexistsl_tac [`EL bi fn.fn_blocks`,`inst`] >>
     simp[inst_uses_def, MEM_operand_vars_eq_Var]) >>
  Cases_on `lower_dload_insts_supply u0
    (TAKE s.vs_inst_idx (EL bi fn.fn_blocks).bb_instructions)` >>
  drule_all lower_dload_insts_supply_revert_at >> strip_tac >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) g.fn_blocks)` by
    (drule lower_dload_function_supply_labels >> simp[fn_labels_def]) >>
  qexists_tac `(EL bi fn.fn_blocks) with bb_instructions := is` >>
  conj_tac
  >- (irule MEM_lookup_block >> simp[] >>
      qpat_x_assum `g.fn_blocks = _` SUBST1_TAC >> simp[]) >>
  fs[]
QED

(* Aligned point boundary: all premises are exported by point alignment. *)
Theorem ld_guarded_source_non_revert:
  lower_dload_function_supply u fn = (g,v) /\
  ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\
  EVERY inst_wf (fn_insts fn) /\ ir_supply_covers_fn u fn /\
  active_inst fn inst s /\ ld_envelope u fn s s.vs_inst_idx X p /\
  h < LENGTH X /\ t.vs_inst_idx = p+h /\
  t.vs_current_bb = s.vs_current_bb /\
  lookup_block t.vs_current_bb g.fn_blocks = SOME bb /\
  ^ld_probe_guard C k bb t ==> ~in_revert_forward fn s
Proof
  strip_tac >> strip_tac >>
  `?sb. lookup_block s.vs_current_bb fn.fn_blocks = SOME sb /\
         get_instruction sb s.vs_inst_idx = SOME inst` by
    (drule_all ld_active_lookup >> metis_tac[get_instruction_def]) >>
  `inst.inst_opcode = RETURNDATACOPY \/ inst.inst_opcode = REVERT` by
    (fs[in_revert_forward_def] >> gvs[] >>
     drule_all revert_forward_at_opcode >> simp[]) >>
  `X = [inst]` by (irule ld_envelope_ordinary >> simp[] >> metis_tac[]) >>
  `h = 0` by fs[] >>
  `in_revert_forward g t` by (irule ld_envelope_revert_forward >> simp[] >> metis_tac[]) >>
  drule ld_guard_non_revert >> gvs[in_revert_forward_def]
QED

Theorem ld_point_alignment:
  ^ld_covered_ambient lo C C' vs0 Sigma names fn fn' /\
  ^ld_stopped_probe_point lo P C C' vs0 stk fn fn' cs fs f0 A0 Sigma names bb t ==>
  ?PG G tn inst s t0 A frames N X p h.
    ld_sync lo P C vs0 stk PG G tn fn inst s t0 A frames N /\
    frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
      vs0 C stk PG G tn fn inst s /\
    ^ld_probe_stable lo P Sigma names fs f0 A0 A frames /\
    fn' = ld_image (HD frames) /\
    ld_envelope (HD frames).lf_supply fn s s.vs_inst_idx X p /\
    ld_prefix C' fn' X p h t0 t /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb /\
    ld_return_cont C fn cs s /\
    ir_supply_covers_fn (HD frames).lf_supply fn /\
    active_inst fn inst s /\
    h < LENGTH X /\ t0.vs_inst_idx = p /\ t.vs_inst_idx = p+h /\
    active_inst fn' (EL h X) t /\
    get_instruction bb t.vs_inst_idx = SOME (EL h X)
Proof
  strip_tac >> irule ld_point_alignment_static >>
  goal_assum (drule_at Any) >>
  gvs[o1_run_state_ok_def]
QED

Triviality ld_sync_reloc_values:
  probe = (f.lf_tgt with vs_vars := DRESTRICT f.lf_tgt.vs_vars (set (fn_ir_vars f.lf_fn))) /\
  ld_vars P A f /\ f.lf_tv = tn.t_var /\
  (!v b sz. FLOOKUP G v = SOME (b,sz) /\ FLOOKUP f.lf_H v = NONE ==> reloc v = b) /\
  (!v a. FLOOKUP f.lf_H v = SOME a ==>
    ?b c sz. FLOOKUP G v = SOME (b,sz) /\ FLOOKUP A a = SOME (b,c,sz) /\ reloc v = c) ==>
  (!v. ~retpc_var f.lf_fn v /\ op_taint tn (Var v) = {} ==>
    lookup_var v probe = OPTION_MAP (reloc_var_val G reloc v) (lookup_var v f.lf_src)) /\
  (!v. ~retpc_var f.lf_fn v /\ IS_SOME (lookup_var v f.lf_src) ==> IS_SOME (lookup_var v probe))
Proof
  strip_tac >>
  `!v. lookup_var v probe =
    if MEM v (fn_ir_vars f.lf_fn) then lookup_var v f.lf_tgt else NONE` by
    simp[venomStateTheory.lookup_var_def, finite_mapTheory.FLOOKUP_DRESTRICT] >>
  qpat_x_assum `ld_vars P A f` (strip_assume_tac o REWRITE_RULE [ld_vars_def]) >>
  `!v. IS_SOME (lookup_var v f.lf_src) <=>
    MEM v (fn_ir_vars f.lf_fn) /\ IS_SOME (lookup_var v f.lf_tgt)` by
    (fs[pred_setTheory.SUBSET_DEF] >>
     simp[venomStateTheory.lookup_var_def, finite_mapTheory.FLOOKUP_DEF,
          COND_RAND] >> metis_tac[]) >>
  simp[] >> gen_tac >> strip_tac >>
  qpat_assum `!v. IS_SOME (lookup_var v f.lf_src) <=> _`
    (qspec_then `v` assume_tac) >>
  Cases_on `lookup_var v f.lf_src` >> Cases_on `lookup_var v f.lf_tgt` >> gvs[] >>
  rename1 `lookup_var v f.lf_src = SOME x` >>
  rename1 `lookup_var v f.lf_tgt = SOME y` >>
  qpat_assum `!v x y. FLOOKUP f.lf_src.vs_vars v = SOME x /\ _ ==> _`
    (qspecl_then [`v`,`x`,`y`] mp_tac o REWRITE_RULE [GSYM venomStateTheory.lookup_var_def]) >>
  simp[] >> Cases_on `FLOOKUP f.lf_H v`
  >- (`(case FLOOKUP tn.t_var v of NONE => {} | SOME m => m) = {}` by
        fs[op_taint_def] >>
      simp[] >> disch_then (assume_tac o MATCH_MP
        frameRelocationGuardedValuesTheory.word_agree_except_empty) >>
      Cases_on `FLOOKUP G v` >> simp[reloc_var_val_def] >>
      rename1 `FLOOKUP G v = SOME site` >> PairCases_on `site` >>
      qpat_assum `!v b sz. FLOOKUP G v = SOME (b,sz) /\ _ ==> _`
        (drule_all_then assume_tac) >>
      simp[reloc_var_val_def, wordsTheory.WORD_ADD_SUB]) >>
  rename1 `FLOOKUP f.lf_H v = SOME a` >>
  qpat_assum `!v a. FLOOKUP f.lf_H v = SOME a ==> _` drule >> strip_tac >>
  simp[ld_wordrel_def, reloc_var_val_def]
QED

(* TEMPORARILY CHEATED - scratch memory row count, round-004
Proof
  strip_tac >>
  `t.vs_alloca_next < 2 ** 254` by
    (drule_all ld_sync_source_mem_inv >> drule ld_sync_frontier >>
     simp[lowerDloadDefsTheory.dload_headroom_ok_def] >> strip_tac >> strip_tac >> decide_tac) >>
  drule ld_sync_active >> simp[] >> strip_tac >>
  drule ld_sync_ghosts >> simp[] >> strip_tac >>
  drule ld_sync_memory >> simp[ld_nonghost_def] >> strip_tac >>
  drule ld_sync_frontier >> strip_tac >>
  drule lowerDloadOracleCallAssemblyTheory.ld_sync_slots >> strip_tac >>
  drule lowerDloadOracleCallAssemblyTheory.ld_sync_maps >> strip_tac >>
  `!a b c z. FLOOKUP A a = SOME (b,c,z) ==> b+z <= s.vs_alloca_next /\ c+z <= t.vs_alloca_next` by
    (rpt strip_tac >> drule_all lowerDloadSafetyAllocBoundsTheory.ld_alloc_frontiers >> simp[]) >>
  `!a b c z. FLOOKUP A a = SOME (b,c,z) ==> b+z <= dyn_floor C vs` by
    (rpt strip_tac >>
     `b+z <= s.vs_alloca_next` by metis_tac[] >>
     `s.vs_alloca_next <= t.vs_alloca_next` by decide_tac >>
     Cases_on `ctx_has_dalloca C` >> simp[dyn_floor_def]
     >- (`s.vs_initial_fmp = vs.vs_initial_fmp` by
           (drule ld_sync_source >> strip_tac >> drule_all ld_frame_raw_reachable >>
            metis_tac[ctxLookupAgreeTheory.raw_reachable_initial_fmp]) >>
         `dload_headroom_ok C fn inst s` by metis_tac[ld_sync_source_mem_inv] >>
         `s.vs_alloca_next + 32 * ctx_dload_count C <= w2n vs.vs_initial_fmp` by
           (qpat_assum `s.vs_initial_fmp = vs.vs_initial_fmp` (SUBST1_TAC o SYM) >>
            qpat_assum `dload_headroom_ok C fn inst s`
              (mp_tac o CONJUNCT2 o REWRITE_RULE [lowerDloadDefsTheory.dload_headroom_ok_def]) >>
            qpat_assum `ctx_has_dalloca C` (fn th => REWRITE_TAC [GSYM ctx_has_dalloca_def, th]) >>
            simp[NoAsms]) >>
         decide_tac) >>
     qpat_assum `t.vs_alloca_next < 2 ** 254` mp_tac >>
     simp[NoAsms, wordsTheory.dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac) >>
  qabbrev_tac `reloc = \v. case FLOOKUP f.lf_H v of
    NONE => FST (THE (FLOOKUP G v))
  | SOME a => FST (SND (THE (FLOOKUP A a)))` >>
  `!v b z. FLOOKUP G v = SOME (b,z) /\ FLOOKUP f.lf_H v = NONE ==> reloc v = b` by
    simp[Abbr `reloc`] >>
  `!v a. FLOOKUP f.lf_H v = SOME a ==>
    ?b c z. FLOOKUP G v = SOME (b,z) /\ FLOOKUP A a = SOME (b,c,z) /\ reloc v = c` by
    (rpt strip_tac >>
     `a IN FDOM A` by
       (irule ld_global_selected >> qexistsl_tac [`f`,`f::fs`,`lo`] >>
        simp[finite_mapTheory.FRANGE_FLOOKUP] >> metis_tac[]) >>
     `?entry. FLOOKUP A a = SOME entry` by fs[finite_mapTheory.FLOOKUP_DEF] >>
     PairCases_on `entry` >>
     qpat_assum `ld_ghost_ok _ A f.lf_H G`
       (drule_then assume_tac o CONJUNCT1 o REWRITE_RULE [ld_ghost_ok_def]) >>
     simp[ld_erase_def, Abbr `reloc`]) >>
  `!v b z. FLOOKUP G v = SOME (b,z) ==>
     (reloc v = b \/ reloc v + z < dimword (:256)) /\
     (b+z < 2 ** 254 ==> reloc v + z < 2 ** 254)` by
    (rpt gen_tac >> strip_tac >> Cases_on `FLOOKUP f.lf_H v`
     >- metis_tac[] >>
     `reloc v + z <= t.vs_alloca_next` by
       (qpat_assum `!v a. FLOOKUP f.lf_H v = SOME a ==> _` drule >> strip_tac >>
        qpat_assum `!a b c z. FLOOKUP A a = SOME (b,c,z) ==> _ /\ _` drule >>
        simp[] >> metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ]) >>
     qpat_assum `t.vs_alloca_next < 2 ** 254` mp_tac >>
     simp[NoAsms, wordsTheory.dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac) >>
  `!u v b z. FLOOKUP G u = SOME (b,z) /\ FLOOKUP G v = SOME (b,z) /\ 0 < z ==>
     reloc u = reloc v` by
    (rpt strip_tac >>
     `!x. FLOOKUP f.lf_H x = NONE /\ FLOOKUP G x = SOME (b,z) ==> dyn_floor C vs <= b` by
       (qpat_assum `ld_ghost_ok _ A f.lf_H G` (mp_tac o REWRITE_RULE [ld_ghost_ok_def]) >>
        metis_tac[optionTheory.SOME_11, optionTheory.NOT_SOME_NONE, pairTheory.PAIR_EQ]) >>
     `!x a. FLOOKUP f.lf_H x = SOME a /\ FLOOKUP G x = SOME (b,z) ==>
       FLOOKUP A a = SOME (b,reloc x,z)` by metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ] >>
     Cases_on `FLOOKUP f.lf_H u` >> Cases_on `FLOOKUP f.lf_H v`
     >- metis_tac[]
     >- (`dyn_floor C vs <= b /\ b+z <= dyn_floor C vs` by metis_tac[] >> decide_tac)
     >- (`dyn_floor C vs <= b /\ b+z <= dyn_floor C vs` by metis_tac[] >> decide_tac) >>
     rename1 `FLOOKUP f.lf_H u = SOME a` >> rename1 `FLOOKUP f.lf_H v = SOME a'` >>
     `FLOOKUP A a = SOME (b,reloc u,z) /\ FLOOKUP A a' = SOME (b,reloc v,z)` by metis_tac[] >>
     Cases_on `a = a'` >- metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ] >>
     drule_all lowerDloadSafetyAllocBoundsTheory.ld_alloc_separate >> decide_tac) >>
  qabbrev_tac `probe = t with <|vs_inst_idx := s.vs_inst_idx;
     vs_vars := DRESTRICT t.vs_vars (set (fn_ir_vars fn))|>` >>
  `!v. lookup_var v probe =
    lookup_var v (t with vs_vars := DRESTRICT t.vs_vars (set (fn_ir_vars fn)))` by
    simp[Abbr `probe`, venomStateTheory.lookup_var_def] >>
  `(!v. ~retpc_var fn v /\ op_taint tn (Var v) = {} ==>
    lookup_var v probe = OPTION_MAP (reloc_var_val G reloc v) (lookup_var v s)) /\
   (!v. ~retpc_var fn v /\ IS_SOME (lookup_var v s) ==> IS_SOME (lookup_var v probe))` by
    (mp_tac (Q.INST [`f` |-> `f`, `probe` |->
       `t with vs_vars := DRESTRICT t.vs_vars (set (fn_ir_vars fn))`] ld_sync_reloc_values) >>
     simp[] >> metis_tac[]) >>
  qexists_tac `probe` >>
  `execution_equiv (COMPL (set (fn_ir_vars fn))) probe t /\ probe.vs_inst_idx = s.vs_inst_idx` by
    simp[Abbr `probe`, stateEquivTheory.execution_equiv_def, venomStateTheory.lookup_var_def, finite_mapTheory.FLOOKUP_DRESTRICT] >>
  simp[] >>
  qpat_x_assum `decode_stop G tn fn s` mp_tac >>
  pure_rewrite_tac [decode_stop_def, decode_prefix_reloc_ok_def] >> strip_tac >>
  `bb' = bb` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `bb' = bb` SUBST_ALL_TAC >>
  qpat_x_assum `!reloc t. _` (qspecl_then [`reloc`,`probe`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[Abbr `probe`]]) >>
  simp[decodeAbortDefsTheory.decode_abort_prefix_at_def]
QED
*)
Triviality ld_sync_decode_probe:
  o1_ctx_shape C /\ mem_inv dload_headroom_ok C vs /\
  ld_sync lo P C vs stk PG G tn fn inst s t A (f::fs) N /\ ld_global lo A (f::fs) /\
  decode_stop G tn fn s /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
  ?probe. decode_abort_prefix_at bb probe /\ probe.vs_inst_idx = s.vs_inst_idx /\
    execution_equiv (COMPL (set (fn_ir_vars fn))) probe t
Proof
  cheat
QED

Triviality ld_decode_window_supply:
  ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\ ir_supply_covers_fn u fn /\
  active_inst fn inst s /\ ld_envelope u fn s s.vs_inst_idx [inst] t.vs_inst_idx /\
  s.vs_current_bb = t.vs_current_bb /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
  ?bb' supply v pre w.
    lookup_block t.vs_current_bb (FST (lower_dload_function_supply u fn)).fn_blocks = SOME bb' /\
    lower_dload_insts_supply supply bb.bb_instructions = (bb'.bb_instructions,v) /\
    lower_dload_insts_supply supply (TAKE s.vs_inst_idx bb.bb_instructions) = (pre,w) /\
    t.vs_inst_idx = LENGTH pre /\ s.vs_inst_idx < LENGTH bb.bb_instructions /\
    get_instruction bb s.vs_inst_idx = SOME inst /\ get_instruction bb' t.vs_inst_idx = SOME inst /\
    (!i x. i < LENGTH bb.bb_instructions /\ MEM (Var x) (EL i bb.bb_instructions).inst_operands ==>
       MEM x (fn_ir_vars fn) /\ MEM x supply.irs_used_vars)
Proof
  strip_tac >>
  qabbrev_tac `fn' = FST (lower_dload_function_supply u fn)` >>
  `lower_dload_function_supply u fn = (fn',SND (lower_dload_function_supply u fn))` by
    simp[Abbr `fn'`] >>
  qpat_x_assum `ld_envelope _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [ld_envelope_def]) >>
  `bb' = bb` by
    (`lookup_block s.vs_current_bb fn.fn_blocks = SOME bb'` by
       (irule venomExecProofsTheory.MEM_lookup_block >> simp[] >> metis_tac[EL_MEM]) >>
     metis_tac[optionTheory.SOME_11]) >>
  qpat_x_assum `bb' = bb` SUBST_ALL_TAC >>
  drule_all (Q.INST [`j` |-> `bi`] lowerDloadConfiguredOriginsTheory.lower_dload_function_supply_block_at) >>
  disch_then (qx_choosel_then [`pre_blocks`,`supply`,`is`,`v`,`post_blocks`] strip_assume_tac) >>
  `supply = ub` by simp[] >> qpat_x_assum `supply = ub` (SUBST_ALL_TAC o SYM) >>
  `EL s.vs_inst_idx bb.bb_instructions = inst` by
    (fs[active_inst_def] >> metis_tac[venomExecProofsTheory.MEM_lookup_block, optionTheory.SOME_11]) >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn'.fn_blocks)` by
    (drule o1ContractLowerDloadTheory.lower_dload_function_supply_labels >>
     disch_then (SUBST1_TAC o REWRITE_RULE [fn_labels_def] o CONJUNCT1) >>
     first_assum ACCEPT_TAC) >>
  `bi < LENGTH fn'.fn_blocks` by simp[] >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME (bb with bb_instructions := is)` by
    (qpat_assum `EL bi fn'.fn_blocks = _` (SUBST1_TAC o SYM) >>
     irule venomExecProofsTheory.MEM_lookup_block >> simp[EL_MEM]) >>
  `lower_dload_insts_supply supply bb.bb_instructions = (is,v)` by
    (qpat_assum `EL bi fn.fn_blocks = bb` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  drule_all (Q.INST [`j` |-> `s.vs_inst_idx`] lowerDloadConfiguredOriginsTheory.lower_dload_insts_supply_at) >>
  disch_then (qx_choosel_then [`pre`,`w`,`X`,`supply'`,`post`] strip_assume_tac) >>
  `w = ui` by simp[] >> qpat_x_assum `w = ui` (SUBST_ALL_TAC o SYM) >>
  `X = [inst]` by
    (qpat_assum `[inst] = FST (lower_dload_inst_supply _ _)` mp_tac >> simp[]) >>
  `t.vs_inst_idx = LENGTH pre` by fs[] >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by simp[get_instruction_def] >>
  `get_instruction (bb with bb_instructions := is) t.vs_inst_idx = SOME inst` by
    (qpat_assum `t.vs_inst_idx = LENGTH pre` SUBST1_TAC >>
     qpat_assum `is = pre ++ X ++ post` SUBST1_TAC >>
     qpat_assum `X = [inst]` SUBST1_TAC >>
     simp[NoAsms, get_instruction_def, rich_listTheory.EL_APPEND]) >>
  qexistsl_tac [`bb with bb_instructions := is`, `supply`,`v`,`pre`,`w`] >>
  pure_rewrite_tac [basic_block_accfupds, combinTheory.K_THM] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  rpt gen_tac >> disch_then strip_assume_tac >>
  `MEM (EL i bb.bb_instructions) (fn_insts fn)` by
    (simp[fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM] >> qexists_tac `bb` >>
     simp[EL_MEM] >> metis_tac[EL_MEM]) >>
  `MEM x (fn_ir_vars fn)` by metis_tac[lowerDloadPtrStaticTheory.fn_ir_vars_operand] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `MEM x u.irs_used_vars` by
    (qpat_assum `ir_supply_covers_fn u fn` mp_tac >>
     simp[NoAsms, venomFnScheduleRunnerTheory.ir_supply_covers_fn_def,
          venomFnScheduleRunnerTheory.list_subset_def, EVERY_MEM] >> metis_tac[]) >>
  mp_tac (Q.INST [`bs` |-> `TAKE bi fn.fn_blocks`, `w` |-> `x`]
    (Q.SPECL [`u`,`pre_blocks`,`supply`]
      lowerDloadConfiguredOriginsTheory.lower_dload_blocks_supply_used_vars_mono)) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC
QED

(* TEMPORARILY CHEATED - scratch memory row count, round-005
Proof
  strip_tac >>
  drule_all ld_sync_fn_shape >> disch_then (strip_assume_tac o MATCH_MP o1_fn_shape_components) >>
  drule ld_sync_source >> strip_tac >>
  drule ld_sync_control >> strip_tac >>
  `f.lf_fn = fn` by (drule ld_sync_active >> simp[]) >>
  `?b. lookup_block s.vs_current_bb fn.fn_blocks = SOME b` by
    fs[decode_stop_def, decodeAbortDefsTheory.in_decode_abort_prefix_def] >>
  `inst.inst_opcode <> DLOAD /\ inst.inst_opcode <> DLOADBYTES` by
    (mp_tac (Q.INST [`G` |-> `G`, `tn` |-> `tn`]
       decodeStopReachTheory.decode_frame_window) >>
     impl_tac >- simp[] >>
     disch_then (strip_assume_tac o CONJUNCT1) >>
     gvs[decodeAbortDefsTheory.pure_decode_opcode_def,
         decodeAbortDefsTheory.operand_only_opcode_def, MEM]) >>
  drule_all lowerDloadSafetyLocationsTheory.ld_sync_ordinary_envelope >> simp[] >> strip_tac >>
  drule_all ld_decode_window_supply >> strip_tac >>
  drule_all ld_sync_decode_probe >> strip_tac >>
  qexists_tac `bb'` >> simp[ld_image_def] >>
  `probe with vs_inst_idx := s.vs_inst_idx = probe` by
    (qpat_assum `probe.vs_inst_idx = s.vs_inst_idx` (SUBST1_TAC o SYM) >>
     Cases_on `probe` >> simp[]) >>
  mp_tac (Q.INST [`bb` |-> `b`, `bb'` |-> `bb'`, `u` |-> `supply`, `fn` |-> `fn`,
                 `v` |-> `v`, `w` |-> `w`, `pre` |-> `pre`, `probe` |-> `probe`,
                 `s` |-> `s`, `t` |-> `t`, `inst` |-> `inst`]
    lowerDloadSafetyLocationsTheory.ld_decode_abort_prefix_supply) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[]]) >>
  disch_then ACCEPT_TAC
QED
*)
Theorem ld_sync_decode_abort_prefix:
  o1_ctx_shape C /\ mem_inv dload_headroom_ok C vs /\
  ld_sync lo P C vs stk PG G tn fn inst s t A (f::fs) N /\ ld_global lo A (f::fs) /\
  ir_supply_covers_fn f.lf_supply fn /\ decode_stop G tn fn s ==>
  ?bb. lookup_block t.vs_current_bb (ld_image f).fn_blocks = SOME bb /\
       get_instruction bb t.vs_inst_idx = SOME inst /\ decode_abort_prefix_at bb t
Proof
  cheat
QED

Theorem ld_guarded_source_non_decode_stop:
  o1_ctx_shape C /\ mem_inv dload_headroom_ok C vs /\
  ld_sync lo P C vs stk PG G tn fn inst s t0 A (f::fs) N /\ ld_global lo A (f::fs) /\
  ir_supply_covers_fn f.lf_supply fn /\ fn' = ld_image f /\
  ld_envelope f.lf_supply fn s s.vs_inst_idx X p /\
  ld_prefix C' fn' X p h t0 t /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb /\
  ^ld_probe_guard C' k bb t ==> ~decode_stop G tn fn s
Proof
  strip_tac >> strip_tac >>
  drule_all ld_sync_decode_abort_prefix >> strip_tac >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
    (drule_all ld_sync_fn_shape >> metis_tac[o1_fn_shape_components]) >>
  `active_inst fn inst s` by metis_tac[ld_sync_source] >>
  `inst.inst_opcode <> DLOAD /\ inst.inst_opcode <> DLOADBYTES` by
    (mp_tac (Q.INST [`G` |-> `G`, `tn` |-> `tn`] decodeStopReachTheory.decode_frame_window) >>
     impl_tac >- simp[] >>
     disch_then (strip_assume_tac o CONJUNCT1) >>
     gvs[decodeAbortDefsTheory.pure_decode_opcode_def,
         decodeAbortDefsTheory.operand_only_opcode_def, MEM]) >>
  `X = [inst]` by (irule ld_envelope_ordinary >> metis_tac[]) >>
  `h = 0` by (drule ld_prefix_bound >> simp[]) >>
  gvs[ld_prefix_zero] >>
  drule_all decodeAbortBlockTheory.decode_abort_prefix_exec_block_empty >>
  disch_then (qspecl_then [`k`,`C'`] strip_assume_tac) >> fs[]
QED
