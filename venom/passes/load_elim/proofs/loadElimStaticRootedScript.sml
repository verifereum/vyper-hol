Theory loadElimStaticRooted
Ancestors
  loadElimSites loadElimDynRooted loadElimRootDominance loadElimOccurrence
  loadElimTraceOccurrences loadElimReachableSSA
  o1PassLift o2DynRootsDefs concretizeAnalysisScan mmDfgProofs cfgNormBase
  basePtrConvergenceTransfer basePtrProofs basePtrDefs dfgDefs dfgCorrectnessProof
  venomExecSemantics venomExecProofs venomState venomInst venomWf venomWfProps
  venomInstIdsProps venomFnInstsProofs cfgDefs dftGasFromListTraceDefs
  finite_map list rich_list words pred_set alist
  o2RootOccurrence codegenRel memLocDefs contextCodegenRel arithmetic
  frameOriginCache allocaCacheProps lowerDloadDescriptorObservation o2FmpLoweringHandoffDefs

Overload static_tracked[local] = ``
  \fn v aid off.
    bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v = [Ptr (Allocation aid) off] /\
    ~bp_may_include_untracked_root (dfg_build_function fn)
      (bp_analyze (cfg_analyze fn) fn) [] v /\
    ~allocation_is_dynamic (dfg_build_function fn) (Allocation aid)
``

Overload static_value[local] = ``
  \fn s. !v aid off w. static_tracked fn v aid off /\ lookup_var v s = SOME w ==>
    aid IN le_static_ids fn /\ ?b z. FLOOKUP s.vs_allocas aid = SOME (b,z) /\
      !d. off = SOME d ==> w = n2w (b + d)
``

Triviality le_static_alloc_step:
  inst.inst_opcode = ALLOCA /\ step_inst fuel C inst s = OK t ==>
  (?out b z. inst.inst_outputs = [out] /\ lookup_var out t = SOME (n2w b) /\
            FLOOKUP t.vs_allocas inst.inst_id = SOME (b,z)) /\
  (!aid site. FLOOKUP s.vs_allocas aid = SOME site ==>
             FLOOKUP t.vs_allocas aid = SOME site)
Proof
  strip_tac >> qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  simp[step_inst_non_invoke, Once step_inst_base_def, exec_alloca_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
  rw[] >> gvs[] >> metis_tac[]
QED

Triviality le_occ_static_site_preserved:
  le_occ_valid C fn q /\ FLOOKUP (le_occ_pre q).vs_allocas aid = SOME site ==>
  FLOOKUP (le_occ_after q).vs_allocas aid = SOME site
Proof
  namedCases_on `q` ["bb n fuel u t", "bb u t"] >>
  simp[le_occ_valid_def, le_occ_pre_def, le_occ_after_def, COND_RAND] >>
  strip_tac
  >- (Cases_on `(EL n bb.bb_instructions).inst_opcode = INVOKE` >>
      metis_tac[step_inst_cache_preserved, invoke_success_allocas]) >>
  drule eval_phis_only_updates_vs_vars >> disch_then SUBST1_TAC >> simp[]
QED

Theorem le_occ_chain_static_site_preserved:
  !es u t. le_occ_chain u es t /\ EVERY (le_occ_valid C fn) es /\
    FLOOKUP u.vs_allocas aid = SOME site ==>
    FLOOKUP t.vs_allocas aid = SOME site
Proof
  Induct >> simp[le_occ_chain_def] >>
  metis_tac[le_occ_static_site_preserved]
QED

Theorem le_occ_prefix_static_site_preserved:
  le_occ_prefix C fn s0 (pre ++ g :: mid) i s /\
  ~allocation_is_dynamic dfg (Allocation aid) /\
  le_occ_site dfg fn (pre ++ [g]) (le_occ_after g) aid = SOME site ==>
  le_occ_site dfg fn (pre ++ g :: mid) s aid = SOME site
Proof
  strip_tac >>
  `le_occ_chain (le_occ_after g) mid s` by
    (drule le_occ_prefix_chain >> simp[le_occ_chain_append, le_occ_chain_def] >> metis_tac[]) >>
  `EVERY (le_occ_valid C fn) mid` by (drule le_occ_prefix_valid >> simp[]) >>
  fs[le_occ_site_def] >>
  metis_tac[le_occ_chain_static_site_preserved]
QED

Triviality le_static_site_persists:
  step_inst fuel C inst s = OK t /\ FLOOKUP s.vs_allocas aid = SOME site ==>
  FLOOKUP t.vs_allocas aid = SOME site
Proof
  strip_tac >> Cases_on `inst.inst_opcode = ALLOCA` >>
  metis_tac[le_static_alloc_step, step_inst_alloca_flookup]
QED

Triviality le_static_derived_operand:
  bp_write i bp [Ptr (Allocation aid) off] /\ inst_output i = SOME out /\
  ~MEM i.inst_opcode [ALLOCA; DALLOCA; BUMP] /\
  step_inst fuel C i s = OK t /\ lookup_var out t = SOME w ==>
  ?src src_off sw. MEM (Var src) i.inst_operands /\
    bp_get_ptrs bp src = [Ptr (Allocation aid) src_off] /\ lookup_var src s = SOME sw /\
    (i.inst_opcode = ASSIGN \/ i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\
    !b. (!d. src_off = SOME d ==> sw = n2w (b + d)) ==>
        !d. off = SOME d ==> w = n2w (b + d)
Proof
  strip_tac >> qpat_x_assum `bp_write _ _ _` mp_tac >>
  ONCE_REWRITE_TAC [bp_write_cases] >> strip_tac >> gvs[] >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  simp[step_inst_non_invoke] >> ONCE_REWRITE_TAC [step_inst_base_def] >>
  ASM_REWRITE_TAC [opcode_case_def] >>
  simp[exec_pure2_def, eval_operand_def, AllCaseEqs()] >> strip_tac >>
  gvs[inst_output_def, update_var_def, lookup_var_def, FLOOKUP_UPDATE]
  >- (qexists_tac `off` >> simp[] >> metis_tac[]) >>
  rename1 `bp_get_ptrs _ src = [p]` >>
  `?src_off. p = Ptr (Allocation aid) src_off` by
    (Cases_on `p` >> metis_tac[bp_offset_base, bp_sub_offset_base, ptr_base_def]) >>
  rename1 `FLOOKUP s.vs_vars src = SOME sw` >>
  TRY (qexistsl_tac [`src`,`src_off`,`sw`]) >>
  TRY (qexists_tac `src_off`) >> gvs[]
  >- metis_tac[le_ptr_add_value]
  >- metis_tac[le_ptr_add_value, WORD_ADD_COMM]
  >| [ALL_TAC, ALL_TAC, ALL_TAC, ALL_TAC, metis_tac[le_ptr_sub_value], ALL_TAC, ALL_TAC] >>
  `offset_by (Ptr (Allocation aid) src_off) NONE = Ptr (Allocation aid) NONE` by
    (Cases_on `src_off` >> simp[offset_by_dimword]) >>
  gvs[]
QED

Triviality le_static_step:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  MEM i (fn_insts fn) /\ static_value fn s /\ step_inst fuel C i s = OK t ==>
  static_value fn t
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `MEM v i.inst_outputs`
  >- suspend "output" >>
  `lookup_var v s = SOME w` by metis_tac[step_inst_preserves_lookup] >>
  metis_tac[le_static_site_persists]
QED

Resume le_static_step[output]:
  qabbrev_tac `bp = bp_analyze (cfg_analyze fn) fn` >>
  qabbrev_tac `dfg = dfg_build_function fn` >>
  `ssa_form fn /\ i.inst_opcode <> PHI` by
    metis_tac[wf_ssa_def, step_inst_ok_imp_not_phi] >>
  `dfg_get_def dfg v = SOME i` by metis_tac[le_ssa_output_def, markerTheory.Abbrev_def] >>
  `bp_inst_output i = SOME v` by
    (mp_tac (Q.INST [`visited` |-> `[]`, `w` |-> `v`] le_bp_tracked_singleton_origin) >>
     simp[Abbr `dfg`, Abbr `bp`] >> metis_tac[]) >>
  `bp_write i bp [Ptr (Allocation aid) off]` by metis_tac[le_bp_nonphi_final_write] >>
  Cases_on `MEM i.inst_opcode [ALLOCA; DALLOCA; BUMP]`
  >- suspend "alloc" >> suspend "derived"
QED

Resume le_static_step[alloc]:
  rpt strip_tac >>
  `aid = i.inst_id /\ off = SOME 0` by
    (qpat_x_assum `bp_write _ _ _` mp_tac >>
     simp[Once bp_write_cases, ptr_from_alloca_def] >> strip_tac >> gvs[]) >>
  `i.inst_opcode = ALLOCA` by
    (fs[] >> CCONTR_TAC >>
     `?di. dfg_get_inst_by_id dfg i.inst_id = SOME di` by
       metis_tac[dfg_build_function_ids_complete, markerTheory.Abbrev_def] >>
     `di = i` by metis_tac[dfg_build_function_ids_sound, mmDfgProofsTheory.function_ids_key,
                           fn_inst_ids_distinct_inj, wf_function_def, markerTheory.Abbrev_def] >>
     gvs[allocation_is_dynamic_def]) >>
  drule_all le_static_alloc_step >> strip_tac >>
  `aid IN le_static_ids fn` by (simp[le_static_ids_def] >> metis_tac[]) >>
  gvs[] >> metis_tac[]
QED

Resume le_static_step[derived]:
  rpt strip_tac >>
  `inst_output i = SOME v` by gvs[] >>
  drule_all le_static_derived_operand >> strip_tac >>
  `~bp_may_include_untracked_root dfg bp [v] src` by
    metis_tac[le_bp_guard_operand, NOT_CONS_NIL] >>
  `~bp_may_include_untracked_root dfg bp [] src` by
    metis_tac[le_untracked_root_visited, LIST_TO_SET, EMPTY_SUBSET] >>
  qpat_x_assum `!v aid off w. _` (qspecl_then [`src`,`aid`,`src_off`,`sw`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >> simp[] >>
  drule_all le_static_site_persists >> strip_tac >> qexistsl_tac [`b`,`z`] >> simp[] >>
  first_x_assum irule >> simp[]
QED

Finalise le_static_step[local]

Triviality le_static_phi:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  MEM bb fn.fn_blocks /\ static_value fn s /\ eval_phis s bb.bb_instructions = OK t ==>
  static_value fn t
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `t.vs_allocas = s.vs_allocas` by metis_tac[eval_phis_preserves_alloca_fields] >>
  drule eval_phis_lookup_cases >> disch_then (qspec_then `v` strip_assume_tac)
  >- metis_tac[] >>
  `ssa_form fn /\ phi_well_formed inst.inst_operands` by
    metis_tac[wf_ssa_def, le_wf_ssa_reachable, le_reachable_ssa_phi_shape] >>
  `?src. op = Var src /\ MEM (prev,src) (phi_pairs inst.inst_operands)` by
    (qpat_x_assum `resolve_phi _ _ = SOME _` mp_tac >>
     simp[resolve_phi_phi_pairs, AllCaseEqs()] >> metis_tac[ALOOKUP_MEM]) >>
  qabbrev_tac `bp = bp_analyze (cfg_analyze fn) fn` >>
  qabbrev_tac `dfg = dfg_build_function fn` >>
  `dfg_get_def dfg v = SOME inst` by
    (simp[Abbr `dfg`] >> metis_tac[le_ssa_output_def, MEM_fn_insts, MEM]) >>
  `?src_off. bp_get_ptrs bp src = [Ptr (Allocation aid) src_off] /\
     ~bp_may_include_untracked_root dfg bp [v] src` by
    (mp_tac (Q.INST [`visited` |-> `[]`, `w` |-> `v`] le_bp_tracked_singleton_origin) >>
     impl_tac >- simp[Abbr `bp`, Abbr `dfg`] >>
     strip_tac >> gvs[] >> metis_tac[]) >>
  `?j. MEM j (bp_scan_insts fn (cfg_analyze fn).cfg_dfs_pre) /\
       MEM v j.inst_outputs` by
    metis_tac[le_bp_analyze_scanned_output, Abbr `bp`, NOT_CONS_NIL] >>
  `dfg_get_def dfg v = SOME j` by
    metis_tac[bp_scan_insts_member, le_ssa_output_def, markerTheory.Abbrev_def] >>
  `FST (bp_handle_inst bp inst) = F` by
    metis_tac[le_bp_analyze_handle_stable, optionTheory.SOME_11, markerTheory.Abbrev_def] >>
  `off = src_off \/ off = NONE` by
    (mp_tac (Q.SPECL [`bp`,`inst`,`v`,`src`,`Ptr (Allocation aid) src_off`]
       bp_handle_inst_phi_stable) >>
     simp[ptr_base_def, inst_output_def, MEM_MAP] >> metis_tac[pairTheory.SND]) >>
  `static_tracked fn src aid src_off` by
    (simp[Abbr `bp`, Abbr `dfg`] >>
     metis_tac[le_untracked_root_visited, LIST_TO_SET, EMPTY_SUBSET]) >>
  `lookup_var src s = SOME w` by gvs[eval_operand_def] >>
  metis_tac[optionTheory.NOT_SOME_NONE]
QED

Triviality le_occ_prefix_static_value:
  !C fn s0 es i s. le_occ_prefix C fn s0 es i s ==>
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
    fn_entry_state fn s0 ==> static_value fn s
Proof
  ho_match_mp_tac le_occ_prefix_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac >> strip_tac
  >- (fs[fn_entry_state_def] >>
      `p.vs_vars = FEMPTY` by metis_tac[eval_phis_no_prev] >>
      simp[lookup_var_def]) >>
  `MEM i (fn_insts fn)` by metis_tac[lookup_block_MEM, EL_MEM, MEM_fn_insts] >>
  `static_value fn s` by (qpat_x_assum `wf_function fn /\ _ ==> _` mp_tac >> simp[]) >>
  `static_value fn u` by
    (mp_tac (Q.INST [`fuel` |-> `k`, `t` |-> `u`] le_static_step) >>
     impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >> simp[])
  >- (gvs[lookup_var_def] >> first_assum ACCEPT_TAC) >>
  `MEM next fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  mp_tac (Q.INST [`bb` |-> `next`, `s` |-> `u`, `t` |-> `p`] le_static_phi) >>
  impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >> simp[lookup_var_def]
QED

Theorem le_static_rooted_trace:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  fn_entry_state fn s /\ vs = frame_visits [] (trace_function fuel C fn s) /\
  k < LENGTH vs /\ EL k vs = (e,fn,inst,t) /\
  dfg = dfg_build_function fn /\ bp = bp_analyze (cfg_analyze fn) fn /\
  bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) off) /\
  ~bp_may_include_untracked_root dfg bp [] v /\
  ~allocation_is_dynamic dfg (Allocation aid) /\ lookup_var v t = SOME w ==>
  aid IN le_static_ids fn /\
  ?b z. le_site_at dfg vs k aid = SOME (b,z) /\
        !d. off = SOME d ==> w = n2w (b + d)
Proof
  strip_tac >>
  `?es. le_occ_prefix C fn s es inst t` by
    (mp_tac (Q.INST [`C` |-> `C`, `s0` |-> `s`, `fuel` |-> `fuel`,
       `P` |-> `\R i s. T`] le_frame_visits_occurrence) >> simp[] >> metis_tac[]) >>
  drule le_occ_prefix_static_value >> simp[] >> strip_tac >>
  gvs[le_site_at_def, bp_ptr_from_op_def, AllCaseEqs()] >> metis_tac[]
QED

(* An ASSIGN targeting an already visited variable cannot have a
   successful guard. Marking it visited adds no new failure. *)
Triviality le_static_guard_avoid_assign[local]:
  dfg_get_def dfg v = SOME i /\ i.inst_opcode = ASSIGN /\
  i.inst_operands = [Var w] ==>
  !xs x. (x = w \/ MEM w xs) /\ ~bp_may_include_untracked_root dfg bp xs x ==>
    ~bp_may_include_untracked_root dfg bp (v::xs) x
Proof
  strip_tac >>
  qsuff_tac `!m xs x.
    m = CARD (FDOM dfg.dfg_defs DIFF set xs) /\
    (x = w \/ MEM w xs) /\ ~bp_may_include_untracked_root dfg bp xs x ==>
    ~bp_may_include_untracked_root dfg bp (v::xs) x`
  >- metis_tac[] >>
  completeInduct_on `m` >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `~MEM x xs /\ bp_get_ptrs bp x <> [] /\ ?j. dfg_get_def dfg x = SOME j` by
    (qpat_x_assum `~bp_may_include_untracked_root _ _ _ _` mp_tac >>
     Cases_on `dfg_get_def dfg x` >> simp[Once bp_may_include_untracked_root_def]) >>
  pop_assum strip_assume_tac >>
  `x <> v` by
    (strip_tac >>
     `dfg_get_def dfg x = SOME i` by metis_tac[] >>
     `MEM w (x::xs)` by metis_tac[MEM] >>
     `bp_may_include_untracked_root dfg bp (x::xs) w` by
       (ONCE_REWRITE_TAC [bp_may_include_untracked_root_def] >> ASM_REWRITE_TAC []) >>
     qpat_x_assum `~bp_may_include_untracked_root _ _ xs x` mp_tac >>
     simp[Once bp_may_include_untracked_root_def] >> metis_tac[]) >>
  `CARD (FDOM dfg.dfg_defs DIFF set (x::xs)) < m` by
    (qpat_assum `m = _` (fn eq => PURE_REWRITE_TAC [eq]) >>
     irule CARD_PSUBSET >> simp[FINITE_DIFF] >>
     simp[PSUBSET_DEF, SUBSET_DEF, EXTENSION] >>
     qexists_tac `x` >> fs[dfg_get_def_def, FLOOKUP_DEF]) >>
  `!y. ~bp_may_include_untracked_root dfg bp (x::xs) y ==>
       ~bp_may_include_untracked_root dfg bp (x::v::xs) y` by
    (gen_tac >> strip_tac >> `MEM w (x::xs)` by metis_tac[MEM] >>
     `~bp_may_include_untracked_root dfg bp (v::x::xs) y` by
       (qpat_x_assum `!m'. m' < _ ==> _` drule >>
        disch_then (qspecl_then [`x::xs`, `y`] mp_tac) >> simp[Excl "CARD_DIFF"]) >>
     `set (x::v::xs) SUBSET set (v::x::xs)` by
       (simp[SUBSET_DEF] >> metis_tac[]) >>
     metis_tac[le_untracked_root_visited]) >>
  qpat_x_assum `!m'. m' < _ ==> _` kall_tac >>
  qpat_x_assum `x = w \/ MEM w xs` kall_tac >>
  qpat_x_assum `~bp_may_include_untracked_root _ _ xs x` mp_tac >>
  ONCE_REWRITE_TAC [bp_may_include_untracked_root_def] >>
  ASM_REWRITE_TAC [optionTheory.option_case_def, LET_THM] >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  Cases_on `j.inst_opcode = ASSIGN`
  >- (Cases_on `j.inst_operands` >> simp[] >> Cases_on `h` >> simp[] >>
      Cases_on `t` >> simp[]) >>
  Cases_on `j.inst_opcode` >> asm_rewrite_tac[opcode_case_def] >>
  gvs[EXISTS_MEM, EVERY_MEM] >> metis_tac[]
QED

Triviality le_static_guard_assign[local]:
  dfg_get_def dfg v = SOME i /\ i.inst_opcode = ASSIGN /\
  i.inst_operands = [Var w] /\ bp_get_ptrs bp v = bp_get_ptrs bp w ==>
  bp_may_include_untracked_root dfg bp [] v =
  bp_may_include_untracked_root dfg bp [] w
Proof
  strip_tac >> EQ_TAC
  >- (spose_not_then strip_assume_tac >>
      `bp_get_ptrs bp w <> []` by
        (qpat_x_assum `~bp_may_include_untracked_root _ _ _ _` mp_tac >>
         simp[Once bp_may_include_untracked_root_def]) >>
      `~bp_may_include_untracked_root dfg bp [v] w` by
        metis_tac[le_static_guard_avoid_assign] >>
      qpat_x_assum `bp_may_include_untracked_root _ _ [] v` mp_tac >>
      simp[Once bp_may_include_untracked_root_def] >> metis_tac[]) >>
  spose_not_then strip_assume_tac >>
  `~bp_may_include_untracked_root dfg bp [v] w` by
    (qpat_x_assum `~bp_may_include_untracked_root _ _ _ _` mp_tac >>
     simp[Once bp_may_include_untracked_root_def]) >>
  metis_tac[le_untracked_root_visited, LIST_TO_SET, EMPTY_SUBSET]
QED

Theorem le_static_address_access_geometry:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  fn_entry_state fn s /\ vs = frame_visits [] (trace_function fuel C fn s) /\
  k < LENGTH vs /\ EL k vs = (e,fn,inst,t) /\
  dfg = dfg_build_function fn /\ bp = bp_analyze (cfg_analyze fn) fn /\
  le_static_sites_ok fn vs k /\ le_static_access_ok fn inst t /\
  ~mem_check_exempt fn inst t /\
  (mem_write_ops inst = SOME ops /\ MEM (w2n w,len) (source_memory_write_ranges inst t) \/
   inst.inst_opcode <> ILOAD /\
   mem_read_ops inst = SOME ops /\ MEM (w2n w,len) (source_memory_read_ranges inst t)) /\
  0 < len /\ ops.iao_ofst = Var src /\ bp_get_ptrs bp src = bp_get_ptrs bp v /\
  lookup_var v t = SOME w /\
  bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) delta) /\
  ~bp_may_include_untracked_root dfg bp [] v /\
  ~bp_may_include_untracked_root dfg bp [] src /\
  ~allocation_is_dynamic dfg (Allocation aid) ==>
  aid IN le_static_ids fn /\
  ?b z. le_site_at dfg vs k aid = SOME (b,z) /\ b <= w2n w /\ w2n w + len <= b + z /\
        (!d. delta = SOME d ==> w2n w = b + d)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all le_static_rooted_trace >> strip_tac >> simp[] >>
  `bp_get_ptrs bp src = [Ptr (Allocation aid) delta]` by
    fs[bp_ptr_from_op_def, AllCaseEqs()] >>
  `?b' z'. FLOOKUP t.vs_allocas aid = SOME (b',z') /\ b' <= w2n w /\ w2n w + len <= b' + z'` by
    (qpat_x_assum `le_static_access_ok fn inst t` mp_tac >>
     PURE_REWRITE_TAC[le_static_access_ok_def] >>
     disch_then (drule_then (qspecl_then [`ops`, `src`, `aid`, `w2n w`, `len`] mp_tac)) >>
     gvs[] >> metis_tac[]) >>
  `FLOOKUP t.vs_allocas aid = SOME (b,z)` by gvs[le_site_at_def] >>
  `b + z < dimword (:256)` by
    (qpat_x_assum `le_static_sites_ok fn vs k` mp_tac >>
     simp[le_static_sites_ok_def] >> metis_tac[]) >>
  `b <= w2n w /\ w2n w + len <= b + z` by metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ] >>
  simp[] >> rpt strip_tac >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  `b + z <= dimword (:256)` by decide_tac >>
  `bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) (SOME d))` by metis_tac[] >>
  `w = n2w (b + d)` by metis_tac[] >>
  drule_all le_fixed_offset_within_site >> simp[]
QED

Theorem le_static_access_geometry:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  fn_entry_state fn s /\ vs = frame_visits [] (trace_function fuel C fn s) /\
  k < LENGTH vs /\ EL k vs = (e,fn,inst,t) /\
  dfg = dfg_build_function fn /\ bp = bp_analyze (cfg_analyze fn) fn /\
  le_static_sites_ok fn vs k /\ le_static_access_ok fn inst t /\
  ~mem_check_exempt fn inst t /\
  (mem_write_ops inst = SOME ops /\ MEM (w2n w,len) (source_memory_write_ranges inst t) \/
   inst.inst_opcode <> ILOAD /\
   mem_read_ops inst = SOME ops /\ MEM (w2n w,len) (source_memory_read_ranges inst t)) /\
  0 < len /\ ops.iao_ofst = Var v /\ lookup_var v t = SOME w /\
  bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) delta) /\
  ~bp_may_include_untracked_root dfg bp [] v /\
  ~allocation_is_dynamic dfg (Allocation aid) ==>
  aid IN le_static_ids fn /\
  ?b z. le_site_at dfg vs k aid = SOME (b,z) /\ b <= w2n w /\ w2n w + len <= b + z /\
        (!d. delta = SOME d ==> w2n w = b + d)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`src` |-> `v`] le_static_address_access_geometry) >> simp[]
QED

Theorem le_static_original_address_access_geometry:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  le_reachable_ssa fn /\ fn_entry_state fn s0 /\ fn_entry_label fn = SOME s0.vs_current_bb /\
  vs = frame_visits [] (trace_function fuel C fn s0) /\
  k < LENGTH vs /\ EL k vs = (e,fn,inst,s) /\
  le_occ_prefix C fn s0 es inst s /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  inst.inst_opcode <> PHI /\ MEM addr inst.inst_operands /\
  dfg = dfg_build_function fn /\ bp = bp_analyze (cfg_analyze fn) fn /\
  le_static_sites_ok fn vs k /\ le_static_access_ok fn inst s /\
  ~mem_check_exempt fn inst s /\
  (mem_write_ops inst = SOME ops /\ MEM (w2n w,len) (source_memory_write_ranges inst s) \/
   inst.inst_opcode <> ILOAD /\
   mem_read_ops inst = SOME ops /\ MEM (w2n w,len) (source_memory_read_ranges inst s)) /\
  0 < len /\ ops.iao_ofst = addr /\ eval_operand addr s = SOME w /\
  (addr = Var v \/ normalize_operand dfg [] addr = Var v) /\
  bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) delta) /\
  ~bp_may_include_untracked_root dfg bp [] v /\
  ~allocation_is_dynamic dfg (Allocation aid) ==>
  aid IN le_static_ids fn /\
  ?b z. le_site_at dfg vs k aid = SOME (b,z) /\ b <= w2n w /\ w2n w + len <= b + z /\
        (!d. delta = SOME d ==> w2n w = b + d)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `?src. addr = Var src /\ bp_get_ptrs bp src = bp_get_ptrs bp v /\
     lookup_var v s = SOME w /\ ~bp_may_include_untracked_root dfg bp [] src` by
    (qpat_x_assum `addr = Var v \/ _` strip_assume_tac
     >- (qexists_tac `v` >> fs[eval_operand_def]) >>
     mp_tac (Q.INST [`R` |-> `FOLDL (le_occ_root_step fn) empty_roots es`]
       le_occ_normalize_address_root) >>
     impl_tac >- (rpt conj_tac >> FIRST [REFL_TAC, first_assum ACCEPT_TAC]) >>
     strip_tac >>
     qexists_tac `src` >> fs[eval_operand_def] >>
     `MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label` by
       metis_tac[lookup_block_MEM, loadElimLastWriterTheory.le_occ_prefix_reachable] >>
     `MEM inst bb.bb_instructions` by metis_tac[le_occ_prefix_active, le_active_inst_lookup,
       optionTheory.SOME_11, EL_MEM] >>
     `def_available_at fn bb (SOME inst) src` by
       metis_tac[le_reachable_ssa_ordinary_available] >>
     `?u. Var src = Var u /\
       bp_may_include_untracked_root dfg bp [] u =
       bp_may_include_untracked_root dfg bp [] v` by
       (irule loadElimReachableNormalizeTheory.le_reachable_normalize_var_relation >>
        qexistsl [`bb`, `dfg`, `fn`, `inst`, `[]`] >> simp[] >>
        rpt strip_tac >> irule le_static_guard_assign >>
        simp[] >> metis_tac[le_bp_available_assign_ptrs, le_reachable_ssa_unique]) >>
     fs[] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `ops.iao_ofst = Var src` by metis_tac[] >>
  mp_tac (Q.INST [`s` |-> `s0`, `t` |-> `s`, `dfg` |-> `dfg`, `bp` |-> `bp`,
    `vs` |-> `vs`, `k` |-> `k`, `e` |-> `e`, `inst` |-> `inst`,
    `fuel` |-> `fuel`, `C` |-> `C`, `ops` |-> `ops`, `src` |-> `src`,
    `aid` |-> `aid`, `delta` |-> `delta`, `len` |-> `len`, `w` |-> `w`, `v` |-> `v`]
    le_static_address_access_geometry) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]
QED

Theorem le_original_memory_access_geometry:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  le_reachable_ssa fn /\ fn_entry_state fn s0 /\
  vs = frame_visits [] (trace_function fuel C fn s0) /\ le_sites_ok C fn s0 /\
  k < LENGTH vs /\ EL k vs = (e,fn,inst,s) /\
  le_occ_prefix C fn s0 es inst s /\ roots_at vs k = FOLDL (le_occ_root_step fn) empty_roots es /\
  le_dyn_rooted fn vs /\ ~mem_check_exempt fn inst s /\
  dfg = dfg_build_function fn /\ bp = bp_analyze (cfg_analyze fn) fn /\
  (mem_write_ops inst = SOME ops /\ MEM (w2n w,len) (source_memory_write_ranges inst s) \/
   inst.inst_opcode <> ILOAD /\
   mem_read_ops inst = SOME ops /\ MEM (w2n w,len) (source_memory_read_ranges inst s)) /\
  0 < len /\ eval_operand ops.iao_ofst s = SOME w /\
  (ops.iao_ofst = Var v \/ normalize_operand dfg [] ops.iao_ofst = Var v) /\
  bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) delta) /\
  ~bp_may_include_untracked_root dfg bp [] v ==>
  (?b z. le_site_at dfg vs k aid = SOME (b,z) /\ b <= w2n w /\ w2n w + len <= b + z /\
         (!d. delta = SOME d ==> w2n w = b + d)) /\
  (if allocation_is_dynamic dfg (Allocation aid) then
     ?n. FLOOKUP (roots_at vs k).re_counts aid = SOME n /\
         gen_access (roots_at vs k) (EL k vs) (aid,n) (w2n w,len)
   else aid IN le_static_ids fn)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `dyn_sep vs /\ le_static_sites_ok fn vs k /\ le_static_access_ok fn inst s` by
    (qpat_x_assum `le_sites_ok _ _ _` (qspec_then `fuel` mp_tac o REWRITE_RULE [le_sites_ok_def]) >>
     SIMP_TAC bool_ss [LET_THM] >> BETA_TAC >>
     qpat_assum `vs = _` (fn eq => PURE_REWRITE_TAC [GSYM eq]) >>
     disch_then (map_every assume_tac o CONJUNCTS) >> rpt conj_tac
     >- first_assum ACCEPT_TAC
     >- (first_x_assum irule >> first_assum ACCEPT_TAC) >>
     qpat_x_assum `EVERY _ vs` (qspec_then `k` mp_tac o REWRITE_RULE [EVERY_EL]) >>
     asm_rewrite_tac[] >> simp[]) >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    metis_tac[le_occ_prefix_active, le_active_inst_lookup] >>
  pop_assum strip_assume_tac >>
  `inst.inst_opcode <> PHI /\ MEM ops.iao_ofst inst.inst_operands` by
    (mp_tac (Q.INST [`inst` |-> `inst`, `ops` |-> `ops`] ld_descriptor_offset_operand) >>
     simp[] >> metis_tac[]) >>
  `fn_entry_label fn = SOME s0.vs_current_bb` by fs[fn_entry_state_def] >>
  Cases_on `allocation_is_dynamic dfg (Allocation aid)`
  >- suspend "dynamic" >>
  asm_rewrite_tac[] >>
  mp_tac (Q.INST [`addr` |-> `ops.iao_ofst`] le_static_original_address_access_geometry) >>
  impl_tac >- (rpt conj_tac >> FIRST [REFL_TAC, first_assum ACCEPT_TAC]) >>
  metis_tac[]
QED

Resume le_original_memory_access_geometry[dynamic]:
  SIMP_TAC bool_ss [ASSUME ``allocation_is_dynamic dfg (Allocation aid)``] >>
  drule_all (Q.INST [`addr` |-> `ops.iao_ofst`] le_dynamic_original_address_site) >>
  disch_then (qx_choosel_then [`src`, `n`, `b`, `z`] (map_every assume_tac o CONJUNCTS)) >>
  `~visit_exempt (EL k vs)` by fs[visit_exempt_def] >>
  `len <> 0` by decide_tac >>
  mp_tac (Q.INST [`off` |-> `w2n (w : 256 word)`] le_dynamic_access_contained) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (qx_choosel_then [`b'`, `z'`] strip_assume_tac)) >>
  `b' = b /\ z' = z` by metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ] >>
  qpat_x_assum `b' = b` SUBST_ALL_TAC >> qpat_x_assum `z' = z` SUBST_ALL_TAC >>
  conj_tac
  >- (qexistsl [`b`, `z`] >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >>
      rpt strip_tac >>
      `ssa_form fn` by fs[wf_ssa_def] >>
      `bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) (SOME d))` by metis_tac[] >>
      `w = n2w (b + d)` by metis_tac[] >>
      drule_all le_fixed_offset_within_site >> simp[]) >>
  qexists_tac `n` >> conj_tac >> first_assum ACCEPT_TAC
QED
Finalise le_original_memory_access_geometry
