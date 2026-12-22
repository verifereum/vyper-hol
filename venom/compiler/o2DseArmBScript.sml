Theory o2DseArmB
Ancestors
  o2DseFreeSet o2DseAccessSupplier o2DseOneStore
  frameExecutionHistory frameHistoryDefinitions frameHistoryInstructions
  o2PtrProvenance frameHistoryCfg frameCfgBoundary venomInstProofs venomWfProps
  deadStoreElimDefs deadStoreElimRefDefs deadStoreElimLiveness relation
  venomFnInstsProofs venomInstIdsProps venomEffects basePtrProofs basePtrDefs memAliasDefs memLocDefs
  contextCodegenRel
  venomExecProofs venomWf venomInst venomState finite_map list rich_list
  pred_set arithmetic

Theorem dse_current_read_reachable[local]:
    idx < LENGTH bb.bb_instructions /\
    inst = EL idx bb.bb_instructions /\ inst.inst_id <> id /\
    dse_inst_reads_alias (dfg_build_function fn) aliases bp space loc inst ==>
    dse_read_reachable cfg aliases bp loc space fn id bb idx
Proof
  simp[dse_read_reachable_def] >> strip_tac >>
  disj1_tac >> qexists_tac `idx` >> gvs[]
QED

Theorem dse_arm_b_later_no_read[local]:
    frame_history vs C stk PG G tn fn inst s hs h /\ wf_function fn /\
    r < LENGTH h /\
    lookup_block (SND (EL r h)).vs_current_bb fn.fn_blocks = SOME rbb /\
    ~dse_read_reachable (cfg_analyze fn) FEMPTY bp loc AddrSp_Memory fn id
      rbb (SND (EL r h)).vs_inst_idx /\ inst.inst_id <> id ==>
    ~dse_inst_reads_alias (dfg_build_function fn) FEMPTY bp
      AddrSp_Memory loc inst
Proof
  strip_tac >> strip_tac >>
  drule_then (strip_assume_tac o REWRITE_RULE [active_inst_def])
    frame_history_active >>
  `dse_read_reachable (cfg_analyze fn) FEMPTY bp loc AddrSp_Memory fn id
     bb s.vs_inst_idx` by
    (irule dse_current_read_reachable >> metis_tac[]) >>
  `MEM (FST (EL r h),SND (EL r h)) h` by simp[EL_MEM] >>
  imp_res_tac lookup_block_MEM >>
  imp_res_tac lookup_block_label >>
  metis_tac[dse_read_reachable_from_history_cut]
QED

Theorem dse_pending_hist_kept_no_alias:
    frame_history vs C stk PG G tn fn inst s hs h /\ wf_function fn /\
    dse_pending_hist (cfg_analyze fn) bp dead_ids fn h s P /\
    inst.inst_id NOTIN dead_ids /\ MEM (loc,(a,n)) P ==>
    ~dse_inst_reads_alias (dfg_build_function fn) FEMPTY bp
      AddrSp_Memory loc inst
Proof
  strip_tac >>
  fs[dse_pending_hist_def, EVERY_MEM] >>
  qpat_x_assum `!entry. MEM entry P ==> _` drule >>
  simp[dse_entry_dead_def] >>
  disch_then (CONJUNCTS_THEN2 kall_tac (CONJUNCTS_THEN2 kall_tac
    (qx_choosel_then [`j`, `bbj`, `events`]
      (REPEAT_TCL CONJUNCTS_THEN assume_tac)))) >>
  `inst.inst_id <> (FST (EL j h)).inst_id` by metis_tac[] >>
  qpat_x_assum `_ \/ _` strip_assume_tac >>
  drule_then (strip_assume_tac o REWRITE_RULE [active_inst_def])
    frame_history_active
  >- (imp_res_tac lookup_block_MEM >>
      imp_res_tac lookup_block_label >>
      `bb = bb'` by metis_tac[same_label_same_block] >> gvs[] >>
      qpat_x_assum `dse_suffix_dead_except _ _ _ _ _ _ _ _ _` mp_tac >>
      simp[dse_suffix_dead_except_def] >> strip_tac >>
      first_x_assum (qspec_then `s.vs_inst_idx` mp_tac) >> simp[]) >>
  irule dse_arm_b_later_no_read >> simp[] >>
  qexistsl_tac [`C`, `G`, `PG`, `h`, `hs`, `(FST (EL j h)).inst_id`,
                `r`, `rbb`, `s`, `stk`, `tn`, `vs`] >> simp[]
QED

Theorem dse_pending_hist_empty_mask:
    frame_history vs C stk PG G tn fn inst s hs h /\ wf_function fn /\
    dse_pending_hist (cfg_analyze fn) bp dead_ids fn h s P /\
    inst.inst_id NOTIN dead_ids /\ EVERY (\(loc,(a,n)). 0 < n) P /\
    bp_get_read_location (dfg_build_function fn) bp inst AddrSp_Memory =
      ml_undefined ==>
    {i | ?loc a n. MEM (loc,(a,n)) P /\ a <= i /\ i < a + n} = {}
Proof
  strip_tac >> simp[EXTENSION] >> rpt gen_tac >> CCONTR_TAC >>
  fs[] >> pop_assum strip_assume_tac >>
  drule_all_then assume_tac dse_pending_hist_kept_no_alias >>
  `loc.ml_size <> SOME 0` by
    (fs[dse_pending_hist_def, EVERY_MEM] >>
     qpat_x_assum `!entry. MEM entry P ==> dse_entry_dead _ _ _ _ _ _ entry` drule >>
     simp[dse_entry_dead_def] >> strip_tac >> strip_tac >> fs[]) >>
  qpat_x_assum `~dse_inst_reads_alias _ _ _ _ _ _` mp_tac >>
  simp[dse_inst_reads_alias_def] >>
  simp[ma_may_alias_def, ml_undefined_def, may_overlap_def]
QED


Theorem dse_suffix_dead_except_after_store:
    ~dse_mem_def_live_with_rerun cfg aliases bp loc space fn bb idx ==>
    dse_suffix_dead_except cfg aliases bp loc (EL idx bb.bb_instructions).inst_id
      space fn bb (SUC idx)
Proof
  `!j. SUC idx <= j <=> idx < j` by decide_tac >>
  simp[dse_suffix_dead_except_def, dse_mem_def_live_with_rerun_def, GREATER_DEF] >>
  metis_tac[]
QED

Triviality dse_history_next_position:
    frame_history vs C stk PG G tn fn next t hs (h ++ [(next,t)]) /\
    wf_function fn /\ h <> [] /\ LAST h = (inst,s) /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb fn.fn_blocks = SOME nextbb ==>
    (nextbb = bb /\ t.vs_inst_idx = SUC s.vs_inst_idx) \/
    (MEM nextbb.bb_label (cfg_succs_of (cfg_analyze fn) bb.bb_label) /\
     SUC s.vs_inst_idx = LENGTH bb.bb_instructions /\
     t.vs_inst_idx = phi_prefix_length nextbb.bb_instructions)
Proof
  strip_tac >>
  qpat_x_assum `frame_history _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[Once frame_history_cases, GSYM SNOC_APPEND] >>
  rpt strip_tac >> gvs[SNOC_APPEND, LAST_APPEND]
  >- (drule frame_history_current_endpoint >> strip_tac >> gvs[] >>
      drule_all venomInstProofsTheory.step_preserves_control_flow >>
      strip_tac >> gvs[])
  >- (drule frame_history_current_endpoint >> strip_tac >> gvs[] >>
      drule_all active_terminator_cfg_transition >> strip_tac >>
      drule enters_block_entry_index >>
      disch_then (qx_choose_then `entered` strip_assume_tac) >>
      imp_res_tac lookup_block_MEM >> imp_res_tac lookup_block_label >>
      `entered = nextbb` by metis_tac[same_label_same_block] >> gvs[] >>
      disj2_tac >> conj_tac >- metis_tac[fn_cfg_edge_succs] >>
      qpat_x_assum `active_inst fn inst s`
        (qx_choose_then `b` strip_assume_tac o REWRITE_RULE [active_inst_def]) >>
      `b = bb` by metis_tac[same_label_same_block] >>
      pop_assum SUBST_ALL_TAC >> gvs[] >>
      `bb_well_formed bb` by metis_tac[wf_function_bb_well_formed] >>
      fs[bb_well_formed_def] >>
      `s.vs_inst_idx = PRE (LENGTH bb.bb_instructions)` by metis_tac[] >>
      decide_tac) >>
  drule frame_history_suspended_endpoints >> simp[] >> strip_tac >> gvs[] >>
  drule return_binding_current_bb >> strip_tac >> gvs[]
QED


Triviality dse_suffix_dead_except_next:
    frame_history vs C stk PG G tn fn next t hs (h ++ [(next,t)]) /\
    wf_function fn /\ h <> [] /\ LAST h = (inst,s) /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb fn.fn_blocks = SOME nextbb /\
    loc.ml_size <> SOME 0 /\
    ~dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory loc inst /\
    dse_suffix_dead_except (cfg_analyze fn) aliases bp loc id AddrSp_Memory fn bb
      s.vs_inst_idx ==>
    dse_suffix_dead_except (cfg_analyze fn) aliases bp loc id AddrSp_Memory fn nextbb
      t.vs_inst_idx
Proof
  strip_tac >>
  `EL s.vs_inst_idx bb.bb_instructions = inst` by
    (`PRE (LENGTH h) < LENGTH h` by (Cases_on `h` >> fs[]) >>
     `PRE (LENGTH h) < LENGTH (h ++ [(next,t)])` by simp[] >>
     `EL (PRE (LENGTH h)) (h ++ [(next,t)]) = (inst,s)` by
       (simp[EL_APPEND1] >> metis_tac[LAST_EL]) >>
     drule_all frame_history_prefix >> strip_tac >>
     drule_then (strip_assume_tac o REWRITE_RULE [active_inst_def])
       frame_history_active >>
     imp_res_tac lookup_block_MEM >> imp_res_tac lookup_block_label >>
     metis_tac[same_label_same_block]) >>
  imp_res_tac lookup_block_MEM >>
  drule_all dse_history_next_position >> strip_tac
  >- (gvs[dse_suffix_dead_except_def] >> conj_tac
      >- (gen_tac >> strip_tac >>
          `s.vs_inst_idx <= j` by decide_tac >>
          qpat_x_assum `!j. _ ==> ~dse_inst_reads_alias _ _ _ _ _ _` irule >>
          asm_simp_tac bool_ss [] >> rpt strip_tac >>
          `k = s.vs_inst_idx \/ SUC s.vs_inst_idx <= k` by decide_tac >> fs[] >> res_tac) >>
      strip_tac >>
      `!k. s.vs_inst_idx <= k /\ k < LENGTH bb.bb_instructions ==>
          ~dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory loc
            (EL k bb.bb_instructions)` suffices_by metis_tac[] >>
      rpt strip_tac >>
      `k = s.vs_inst_idx \/ SUC s.vs_inst_idx <= k` by decide_tac >> fs[] >> res_tac) >>
  `!k. k < t.vs_inst_idx ==>
      ~dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory loc
        (EL k nextbb.bb_instructions)` by
    metis_tac[dse_phi_no_clobber, phi_prefix_length_el_phi] >>
  fs[dse_suffix_dead_except_def] >>
  `!k. s.vs_inst_idx <= k /\ k < LENGTH bb.bb_instructions ==>
       ~dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory loc
         (EL k bb.bb_instructions)` by
    (rpt strip_tac >> `k = s.vs_inst_idx` by decide_tac >> gvs[]) >>
  qpat_x_assum `(_ ==> !succ target. _)` mp_tac >> simp[] >>
  disch_then (qspec_then `nextbb.bb_label` assume_tac) >>
  fs[] >> conj_tac
  >- (rpt strip_tac >>
      `dse_block_has_unclobbered_read_except id aliases bp AddrSp_Memory loc fn
          nextbb.bb_label` by
        (pure_rewrite_tac [dse_block_has_unclobbered_read_except_def, LET_THM] >> BETA_TAC >>
         qexistsl_tac [`nextbb`, `j`] >> simp[lookup_block_MEM] >>
         rpt strip_tac >> `k < t.vs_inst_idx \/ t.vs_inst_idx <= k` by decide_tac >>
         metis_tac[]) >>
      metis_tac[RTC_REFL]) >>
  rpt strip_tac >>
  `block_no_full_clobber bp AddrSp_Memory loc fn nextbb.bb_label` by
    (irule block_no_full_clobber_from_instructions >>
     simp[EVERY_EL, lookup_block_MEM] >> rpt strip_tac >>
     `n < t.vs_inst_idx \/ t.vs_inst_idx <= n` by decide_tac >> metis_tac[]) >>
  qpat_x_assum `!target. _ ==> ~dse_block_has_unclobbered_read_except _ _ _ _ _ _ _`
    (qspec_then `target` mp_tac) >>
  simp[] >>
  simp[Once RTC_CASES1] >> metis_tac[]
QED

Theorem dse_entry_dead_snoc:
    frame_history vs C stk PG G tn fn next t hs (h ++ [(next,t)]) /\
    wf_function fn /\ fn_inst_ids_distinct fn /\ h <> [] /\
    LAST h = (inst,s) /\ 0 < n /\
    dse_entry_dead (cfg_analyze fn) bp dead_ids fn h s (loc,(a,n)) /\
    ~dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory loc inst ==>
    dse_entry_dead (cfg_analyze fn) bp dead_ids fn (h ++ [(next,t)]) t
      (loc,(a,n))

Proof
  strip_tac >>
  qpat_x_assum `dse_entry_dead _ _ _ _ _ _ _` mp_tac >>
  simp[dse_entry_dead_def] >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`j`, `bbj`, `events`] strip_assume_tac))) >>
  drule_all_then strip_assume_tac dse_saved_entry_append >>
  qexistsl_tac [`j`, `bbj`, `events`] >>
  simp[EL_APPEND1] >>
  (conj_tac >- metis_tac[]) >>
  (conj_tac >- metis_tac[]) >>
  qpat_x_assum `ml_is_fixed loc \/ IS_SOME loc.ml_alloca` kall_tac
  >- (rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
      `loc.ml_size <> SOME 0` by metis_tac[NOT_ZERO_LT_ZERO] >>
      `!k. j < k /\ k < LENGTH h ==>
          ~dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory loc
            (FST (EL k h))` by
        (gen_tac >> strip_tac >> Cases_on `SUC k < LENGTH h` >- metis_tac[] >>
         `k = PRE (LENGTH h)` by decide_tac >>
         metis_tac[LAST_EL, pairTheory.FST]) >>
      drule_then (qx_choose_then `nb` strip_assume_tac o
        REWRITE_RULE [active_inst_def]) frame_history_active >>
      `lookup_block t.vs_current_bb fn.fn_blocks = SOME nb` by metis_tac[wf_lookup_block] >>
      Cases_on `dse_dynamic_root fn loc = SOME next.inst_id`
      >- (disj2_tac >> qexistsl_tac [`LENGTH h`, `nb`] >>
          simp[EL_APPEND1, EL_APPEND2] >>
          (conj_tac >- metis_tac[]) >>
          strip_tac >>
          `allocation_is_dynamic (dfg_build_function fn) (Allocation next.inst_id)` by
            (Cases_on `loc.ml_alloca` >> gvs[dse_dynamic_root_def] >>
             rename1 `loc.ml_alloca = SOME alloc` >>
             Cases_on `alloc` >> gvs[AllCaseEqs()]) >>
          drule bp_dynamic_root_instruction >> strip_tac >>
          `MEM next (fn_insts fn)` by metis_tac[MEM_fn_insts, EL_MEM] >>
          `next = root` by metis_tac[fn_inst_ids_distinct_inj] >>
          pop_assum SUBST_ALL_TAC >>
          `~dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory loc root` by
            (qpat_x_assum `MEM root.inst_opcode [DALLOCA;BUMP]` mp_tac >>
             simp[] >> strip_tac >>
             simp[dse_inst_clobbers_def, bp_get_write_location_def, write_effects_def,
                  is_raw_fmp_opcode_def, all_effects_def, empty_effects_def,
                  ml_empty_def, completely_contains_def] >>
             Cases_on `loc.ml_offset` >> Cases_on `loc.ml_size` >>
             fs[] >> decide_tac) >>
          `!k. j < k /\ k < LENGTH (h ++ [(root,t)]) ==>
              ~dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory loc
                (FST (EL k (h ++ [(root,t)])))` by
            (gen_tac >> strip_tac >> Cases_on `k < LENGTH h`
             >- simp[EL_APPEND1] >>
             `k = LENGTH h` by (fs[] >> decide_tac) >> simp[EL_APPEND2]) >>
          imp_res_tac lookup_block_MEM >> imp_res_tac lookup_block_label >>
          mp_tac (Q.INST [`j` |-> `j`, `h` |-> `h ++ [(root,t)]`,
            `s` |-> `SND (EL j h)`, `inst` |-> `FST (EL j h)`,
            `bb` |-> `bbj`, `rbb` |-> `nb`, `target` |-> `root`,
            `space` |-> `AddrSp_Memory`] dse_history_clobber_free_route) >>
          impl_tac >- simp[EL_APPEND1, GSYM ADD1] >>
          strip_tac >> fs[dse_mem_def_live_with_rerun_def] >> metis_tac[]) >>
      disj1_tac >>
      (conj_tac >- simp[EL_APPEND1]) >>
      (conj_tac >- (gen_tac >> strip_tac >> CCONTR_TAC >> fs[] >>
        Cases_on `k < LENGTH h`
        >- metis_tac[EL_APPEND1] >>
        `k = LENGTH h` by decide_tac >> fs[EL_APPEND2])) >>
      qexists_tac `nb` >> simp[] >>
      irule dse_suffix_dead_except_next >> metis_tac[]) >>
  disj2_tac >> qexistsl_tac [`r`, `rbb`] >>
  simp[EL_APPEND1] >> metis_tac[LESS_TRANS, EL_APPEND1]
QED
