Theory loadElimDynRooted
Ancestors
  loadElimTraceOccurrences loadElimFrameVisits loadElimDynArith loadElimRootDominance
  loadElimHistoryHelpers simplifyCfgAvailability singleUseExpansionSupplySim loadElimOccurrence loadElimLastWriter loadElimOperationalHistory loadElimReachableSSA loadElimOccurrenceCoverage loadElimTemporalStability
  concretizeAnalysisScan basePtrConvergenceTransfer basePtrProofs basePtrDefs dfgDefs cfgDefs o1FrameLockstep staticLayoutAllocatorProofs
  o1PassContract o1PassLift o2DynRootsDefs venomExecSemantics venomExecProofs cfgNormBase frameCfgBoundary venomFnInstsProofs venomInstProofs
  ptrDiscipline venomInst venomInstIdsProps venomState venomWf
  finite_map list rich_list words arithmetic pred_set
  o2RootOccurrence analysisSimProofsBase loadElimReachableNormalize

Definition le_dyn_value_def:
  le_dyn_value fn (vs : list_visit list) k <=>
    let dfg = dfg_build_function fn in
    let bp = bp_analyze (cfg_analyze fn) fn in
    !v aid off w e inst s.
      EL k vs = (e,fn,inst,s) /\
      bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) off) /\
      ~bp_may_include_untracked_root dfg bp [] v /\
      allocation_is_dynamic dfg (Allocation aid) /\
      lookup_var v s = SOME w ==>
      ?n b z.
        FLOOKUP (roots_at vs k).re_vars v = SOME (aid,n) /\
        FLOOKUP (roots_at vs k).re_sites (aid,n) = SOME (b,z) /\
        !d. off = SOME d ==> w = n2w (b + d)
End

Definition le_dyn_fresh_def:
  le_dyn_fresh fn (vs : list_visit list) k <=>
    let dfg = dfg_build_function fn in
    let bp = bp_analyze (cfg_analyze fn) fn in
    !v aid off n e inst s bb.
      EL k vs = (e,fn,inst,s) /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      def_available_at fn bb (SOME inst) v /\
      bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) off) /\
      ~bp_may_include_untracked_root dfg bp [] v /\
      allocation_is_dynamic dfg (Allocation aid) /\
      FLOOKUP (roots_at vs k).re_vars v = SOME (aid,n) ==>
      FLOOKUP (roots_at vs k).re_counts aid = SOME n
End

Definition le_dyn_rooted_def:
  le_dyn_rooted fn vs <=>
    !k. k < LENGTH vs ==> le_dyn_value fn vs k /\ le_dyn_fresh fn vs k
End

Definition le_dyn_tracked_def[local]:
  le_dyn_tracked fn v aid off <=>
    let dfg = dfg_build_function fn in
    let bp = bp_analyze (cfg_analyze fn) fn in
      bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) off) /\
      ~bp_may_include_untracked_root dfg bp [] v /\
      allocation_is_dynamic dfg (Allocation aid)
End

Definition le_dyn_value_at_def[local]:
  le_dyn_value_at fn R s <=>
    !v aid off w. le_dyn_tracked fn v aid off /\ lookup_var v s = SOME w ==>
      ?n b z.
        FLOOKUP R.re_vars v = SOME (aid,n) /\
        FLOOKUP R.re_sites (aid,n) = SOME (b,z) /\
        !d. off = SOME d ==> w = n2w (b + d)
End

Definition le_dyn_fresh_at_def[local]:
  le_dyn_fresh_at fn R bb i <=>
    !v aid off n.
      def_available_at fn bb (SOME i) v /\ le_dyn_tracked fn v aid off /\
      FLOOKUP R.re_vars v = SOME (aid,n) ==>
      FLOOKUP R.re_counts aid = SOME n
End

Definition le_dyn_arith_at_def[local]:
  le_dyn_arith_at fn R i s <=>
    !x y out aid off.
      i.inst_operands = [Var x; Var y] /\ i.inst_outputs = [out] /\
      le_dyn_tracked fn out aid off ==>
      (i.inst_opcode = ADD ==>
         op_root R.re_vars (Var x) = NONE \/ op_root R.re_vars (Var y) = NONE) /\
      (i.inst_opcode = SUB ==> op_root R.re_vars (Var y) = NONE)
End

Theorem le_dyn_arith_visits[local]:
  le_dyn_arith_ok fn vs /\ k < LENGTH vs /\ EL k vs = (e,fn,i,s) ==>
  le_dyn_arith_at fn (roots_at vs k) i s
Proof
  simp[le_dyn_arith_ok_def, le_dyn_arith_at_def, le_dyn_tracked_def] >> metis_tac[]
QED

Theorem le_dyn_alloc_site[local]:
  ALL_DISTINCT i.inst_outputs /\ MEM i.inst_opcode [DALLOCA; BUMP] /\
  step_inst fuel C i s = OK t ==>
  ?b z v vs.
    dyn_alloc_site i s = SOME (b,z) /\ i.inst_outputs = v::vs /\
    lookup_var v t = SOME (n2w b)
Proof
  strip_tac >> fs[] >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  simp[step_inst_non_invoke, Once step_inst_base_def, AllCaseEqs()] >>
  strip_tac >> gvs[dyn_alloc_site_def, lookup_var_def, update_var_def,
                    FLOOKUP_UPDATE, n2w_w2n]
QED

Theorem le_untracked_root_visited:
  !dfg bp xs v.
    ~bp_may_include_untracked_root dfg bp xs v ==>
    !ys. set ys SUBSET set xs ==> ~bp_may_include_untracked_root dfg bp ys v
Proof
  rpt gen_tac >>
  qsuff_tac `!m xs v.
    m = CARD (FDOM dfg.dfg_defs DIFF set xs) /\
    ~bp_may_include_untracked_root dfg bp xs v ==>
    !ys. set ys SUBSET set xs ==> ~bp_may_include_untracked_root dfg bp ys v`
  >- metis_tac[] >>
  completeInduct_on `m` >> rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  `~MEM v xs /\ bp_get_ptrs bp v <> [] /\ ?i. dfg_get_def dfg v = SOME i` by
    (qpat_x_assum `~bp_may_include_untracked_root _ _ _ _` mp_tac >>
     ONCE_REWRITE_TAC [bp_may_include_untracked_root_def] >>
     Cases_on `dfg_get_def dfg v` >> simp[] >>
     metis_tac[]) >>
  `~MEM v ys` by (fs[SUBSET_DEF] >> metis_tac[]) >>
  `CARD (FDOM dfg.dfg_defs DIFF set (v::xs)) < m` by
    (gvs[Excl "CARD_DIFF"] >> irule CARD_PSUBSET >> simp[FINITE_DIFF] >>
     simp[PSUBSET_DEF, SUBSET_DEF, EXTENSION] >>
     qexists_tac `v` >> fs[dfg_get_def_def, FLOOKUP_DEF]) >>
  `!u. ~bp_may_include_untracked_root dfg bp (v::xs) u ==>
       ~bp_may_include_untracked_root dfg bp (v::ys) u` by
    (gen_tac >> strip_tac >> first_x_assum drule >>
     disch_then (qspecl_then [`v::xs`,`u`] mp_tac) >> simp[Excl "CARD_DIFF"] >>
     disch_then irule >> fs[SUBSET_DEF] >> metis_tac[]) >>
  qpat_x_assum `!m'. m' < _ ==> _` kall_tac >>
  qpat_x_assum `~bp_may_include_untracked_root _ _ _ _` mp_tac >>
  ONCE_REWRITE_TAC [bp_may_include_untracked_root_def] >>
  ASM_REWRITE_TAC [optionTheory.option_case_def, LET_THM] >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  Cases_on `i.inst_opcode` >> ASM_REWRITE_TAC [opcode_case_def] >> simp[] >>
  rpt strip_tac >> gvs[EXISTS_MEM, EVERY_MEM]
  >- (rpt strip_tac >> metis_tac[])
  >- (rpt strip_tac >> metis_tac[]) >>
  Cases_on `i.inst_operands` >> fs[] >> Cases_on `h` >> fs[] >>
  Cases_on `t` >> fs[] >> metis_tac[]
QED

Theorem le_dyn_root_writer[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  le_dyn_tracked fn v aid off /\ MEM i (fn_insts fn) /\ MEM v i.inst_outputs ==>
  dfg_get_def (dfg_build_function fn) v = SOME i /\
  bp_inst_output i = SOME v /\
  (i.inst_opcode <> PHI ==>
    bp_write i (bp_analyze (cfg_analyze fn) fn) [Ptr (Allocation aid) off])
Proof
  simp[le_dyn_tracked_def, bp_ptr_from_op_def, AllCaseEqs()] >> strip_tac >>
  `dfg_get_def (dfg_build_function fn) v = SOME i` by
    metis_tac[le_ssa_output_def, wf_ssa_def] >>
  `bp_inst_output i = SOME v` by
    (mp_tac (Q.INST [`bp` |-> `bp_analyze (cfg_analyze fn) fn`,
       `dfg` |-> `dfg_build_function fn`, `w` |-> `v`, `visited` |-> `[]`]
       le_bp_tracked_singleton_origin) >> simp[]) >>
  simp[] >> strip_tac >>
  mp_tac (Q.INST [`bp` |-> `bp_analyze (cfg_analyze fn) fn`,
    `dfg` |-> `dfg_build_function fn`, `w` |-> `v`, `visited` |-> `[]`]
    le_bp_nonphi_final_write) >> simp[]
QED

Theorem le_dyn_tracked_operand[local]:
  le_dyn_tracked fn v aid off /\
  dfg_get_def (dfg_build_function fn) v = SOME i /\
  MEM (Var src) i.inst_operands /\
  (i.inst_opcode = ASSIGN \/ i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\
  bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) src = [Ptr (Allocation aid) src_off] ==>
  le_dyn_tracked fn src aid src_off
Proof
  simp[le_dyn_tracked_def, bp_ptr_from_op_def] >> strip_tac >>
  `~bp_may_include_untracked_root (dfg_build_function fn)
       (bp_analyze (cfg_analyze fn) fn) [v] src` by
    (irule le_bp_guard_operand >> metis_tac[NOT_CONS_NIL]) >>
  metis_tac[le_untracked_root_visited, LIST_TO_SET, EMPTY_SUBSET]
QED

Theorem le_ptr_add_value:
  offset_by (Ptr (Allocation aid) src_off) (SOME (w2n (x:256 word))) =
    Ptr (Allocation aid) off /\
  (!d. src_off = SOME d ==> w = n2w (b + d)) ==>
  !d. off = SOME d ==> w + x = n2w (b + d)
Proof
  Cases_on `src_off` >> simp[offset_by_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[GSYM word_add_n2w, n2w_w2n, WORD_ADD_ASSOC]
QED

Theorem le_ptr_sub_value:
  sub_offset_by (Ptr (Allocation aid) src_off) (SOME (w2n (x:256 word))) =
    Ptr (Allocation aid) off /\
  (!d. src_off = SOME d ==> w = n2w (b + d)) ==>
  !d. off = SOME d ==> w - x = n2w (b + d)
Proof
  Cases_on `src_off` >> simp[sub_offset_by_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  rename1 `w2n x <= src_delta` >>
  `b + (src_delta - w2n x) = b + src_delta - w2n x /\
   w2n x <= b + src_delta` by decide_tac >>
  simp[n2w_sub, n2w_w2n]
QED

Theorem le_dyn_offset_none[local,simp]:
  offset_by (Ptr alloc off) NONE = Ptr alloc NONE
Proof
  Cases_on `off` >> simp[offset_by_def]
QED

Theorem le_dyn_nonalloc_source[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  MEM i (fn_insts fn) /\ MEM v i.inst_outputs /\
  i.inst_opcode <> PHI /\ ~MEM i.inst_opcode [DALLOCA; BUMP] /\
  le_dyn_tracked fn v aid off /\ le_dyn_arith_at fn R i s /\
  step_inst fuel C i s = OK t /\ lookup_var v t = SOME w ==>
  ?src src_off sw.
    MEM (Var src) i.inst_operands /\ le_dyn_tracked fn src aid src_off /\
    lookup_var src s = SOME sw /\
    (!b. (!d. src_off = SOME d ==> sw = n2w (b + d)) ==>
         !d. off = SOME d ==> w = n2w (b + d)) /\
    !n. FLOOKUP R.re_vars src = SOME (aid,n) ==>
        FLOOKUP (gen_step i s R).re_vars v = SOME (aid,n)
Proof
  strip_tac >>
  drule_all le_dyn_root_writer >> strip_tac >>
  `!src src_off.
     MEM (Var src) i.inst_operands /\
     (i.inst_opcode = ASSIGN \/ i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\
     bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) src = [Ptr (Allocation aid) src_off] ==>
     le_dyn_tracked fn src aid src_off` by metis_tac[le_dyn_tracked_operand] >>
  qpat_x_assum `_ ==> bp_write _ _ _` (mp_tac o UNDISCH) >>
  ONCE_REWRITE_TAC [bp_write_cases] >> strip_tac >> gvs[]
  >- (gvs[ptr_from_alloca_def, le_dyn_tracked_def] >> metis_tac[alloca_inst_not_dynamic]) >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  simp[step_inst_non_invoke] >> ONCE_REWRITE_TAC [step_inst_base_def] >>
  ASM_REWRITE_TAC [opcode_case_def] >>
  simp[exec_pure2_def, eval_operand_def, AllCaseEqs()] >> strip_tac >>
  gvs[update_var_def, lookup_var_def, FLOOKUP_UPDATE]
  >- (
    rename1 `FLOOKUP s.vs_vars src = SOME _` >>
    qexists_tac `off` >>
    simp[lookup_var_def, gen_step_def, dyn_alloc_site_def, gen_derived_root_def,
         op_root_def, FLOOKUP_set_prov] >> metis_tac[]) >>
  rename1 `bp_get_ptrs _ src = [p]` >>
  `?src_off. p = Ptr (Allocation aid) src_off` by
    (Cases_on `p` >> metis_tac[bp_offset_base, bp_sub_offset_base, ptr_base_def]) >>
  rename1 `FLOOKUP s.vs_vars src = SOME sw`
  >- (qexists_tac `src_off` >>
      simp[gen_step_def, dyn_alloc_site_def, gen_derived_root_def, op_root_def, FLOOKUP_set_prov] >>
      metis_tac[le_ptr_add_value])
  >- (qexists_tac `src_off` >>
      simp[gen_step_def, dyn_alloc_site_def, gen_derived_root_def, op_root_def, FLOOKUP_set_prov] >>
      metis_tac[le_ptr_add_value, WORD_ADD_COMM])
  >- (qexistsl_tac [`src`,`src_off`,`sw`] >>
      gvs[gen_step_def, dyn_alloc_site_def, gen_derived_root_def, op_root_def, FLOOKUP_set_prov,
          le_dyn_arith_at_def] >>
      rpt strip_tac >> res_tac >> gvs[op_root_def])
  >- (qexistsl_tac [`src`,`src_off`,`sw`] >>
      gvs[gen_step_def, dyn_alloc_site_def, gen_derived_root_def, op_root_def, FLOOKUP_set_prov,
          le_dyn_arith_at_def] >>
      rpt strip_tac >> res_tac >> gvs[op_root_def])
  >- (qexists_tac `src_off` >>
      gvs[gen_step_def, dyn_alloc_site_def, gen_derived_root_def, op_root_def, FLOOKUP_set_prov])
  >- (qexists_tac `src_off` >>
      gvs[gen_step_def, dyn_alloc_site_def, gen_derived_root_def, op_root_def, FLOOKUP_set_prov])
  >- (qexists_tac `src_off` >>
      simp[gen_step_def, dyn_alloc_site_def, gen_derived_root_def, op_root_def, FLOOKUP_set_prov] >>
      metis_tac[le_ptr_sub_value])
  >- (qexistsl_tac [`src`,`src_off`,`sw`] >>
      gvs[gen_step_def, dyn_alloc_site_def, gen_derived_root_def, op_root_def, FLOOKUP_set_prov,
          le_dyn_arith_at_def] >>
      rpt strip_tac >> res_tac >> gvs[op_root_def]) >>
  qexists_tac `src_off` >>
  gvs[gen_step_def, dyn_alloc_site_def, gen_derived_root_def, op_root_def, FLOOKUP_set_prov]
QED

Theorem le_phi_roots_lookup[local]:
  !insts s t v. eval_phis s insts = OK t ==>
    (v NOTIN le_phi_outputs insts ==>
      lookup_var v t = lookup_var v s /\
      !G : string |-> num # num. FLOOKUP (phis_roots s.vs_prev_bb G insts) v = FLOOKUP G v) /\
    (v IN le_phi_outputs insts ==>
      ?i pred op w.
        MEM i (le_phi_prefix insts) /\ i.inst_opcode = PHI /\
        i.inst_outputs = [v] /\ s.vs_prev_bb = SOME pred /\
        resolve_phi pred i.inst_operands = SOME op /\
        eval_operand op s = SOME w /\ lookup_var v t = SOME w /\
        !G : string |-> num # num. FLOOKUP (phis_roots s.vs_prev_bb G insts) v = op_root G op)
Proof
  Induct >- simp[eval_phis_def, phis_roots_def, le_phi_outputs_def, le_phi_prefix_def] >>
  rpt gen_tac >> Cases_on `h.inst_opcode = PHI` >>
  simp[eval_phis_def, phis_roots_def, le_phi_outputs_def, le_phi_prefix_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  rename1 `eval_one_phi s h = SOME (out,w)` >>
  `h.inst_outputs = [out]` by metis_tac[eval_one_phi_imp_inst_outputs] >>
  first_x_assum drule >> disch_then (qspec_then `v` strip_assume_tac) >>
  Cases_on `v = out`
  >- (fs[eval_one_phi_def, AllCaseEqs()] >> gvs[] >>
      qexists_tac `h` >>
      simp[phi_root_def, FLOOKUP_set_prov, lookup_var_def, update_var_def, FLOOKUP_UPDATE]) >>
  gvs[phi_root_def, FLOOKUP_set_prov, lookup_var_def, update_var_def, FLOOKUP_UPDATE,
      le_phi_outputs_def] >>
  metis_tac[]
QED

Theorem le_dyn_phi_source[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  eval_phis s bb.bb_instructions = OK t /\
  v IN le_phi_outputs bb.bb_instructions /\ le_dyn_tracked fn v aid off /\
  lookup_var v t = SOME w ==>
  ?i pred src src_off.
    MEM i bb.bb_instructions /\ i.inst_opcode = PHI /\ s.vs_prev_bb = SOME pred /\
    MEM (pred,src) (phi_pairs i.inst_operands) /\ le_dyn_tracked fn src aid src_off /\
    lookup_var src s = SOME w /\
    (!d. off = SOME d ==> src_off = SOME d) /\
    !R. FLOOKUP (entry_roots fn t R).re_vars v = FLOOKUP R.re_vars src
Proof
  strip_tac >> drule le_phi_roots_lookup >>
  disch_then (qspec_then `v` mp_tac) >> simp[] >> strip_tac >>
  `MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions` by
    metis_tac[lookup_block_MEM, le_phi_prefix_take, MEM_TAKE] >>
  `phi_well_formed i.inst_operands` by
    metis_tac[le_wf_ssa_reachable, le_reachable_ssa_phi_shape] >>
  `?src. op = Var src /\ MEM (pred,src) (phi_pairs i.inst_operands)` by
    (qpat_x_assum `resolve_phi _ _ = SOME _` mp_tac >>
     simp[resolve_phi_phi_pairs, AllCaseEqs()] >>
     metis_tac[alistTheory.ALOOKUP_MEM]) >>
  `dfg_get_def (dfg_build_function fn) v = SOME i` by
    metis_tac[le_ssa_output_def, wf_ssa_def, MEM_fn_insts, MEM] >>
  qabbrev_tac `bp = bp_analyze (cfg_analyze fn) fn` >>
  qabbrev_tac `dfg = dfg_build_function fn` >>
  `bp_get_ptrs bp v = [Ptr (Allocation aid) off] /\
   ~bp_may_include_untracked_root dfg bp [] v /\ allocation_is_dynamic dfg (Allocation aid)` by
    (qpat_x_assum `le_dyn_tracked _ _ _ _` mp_tac >>
     simp[le_dyn_tracked_def, bp_ptr_from_op_def, AllCaseEqs(), Abbr`bp`, Abbr`dfg`]) >>
  `?src_off. bp_get_ptrs bp src = [Ptr (Allocation aid) src_off] /\
     ~bp_may_include_untracked_root dfg bp [v] src` by
    (mp_tac (Q.INST [`visited` |-> `[]`, `w` |-> `v`]
       le_bp_tracked_singleton_origin) >>
     impl_tac >- simp[Abbr`bp`, Abbr`dfg`] >>
     strip_tac >> gvs[] >> metis_tac[]) >>
  `ssa_form fn` by metis_tac[wf_ssa_def] >>
  `?j. MEM j (bp_scan_insts fn (cfg_analyze fn).cfg_dfs_pre) /\
       MEM v j.inst_outputs` by metis_tac[le_bp_analyze_scanned_output, Abbr`bp`, NOT_CONS_NIL] >>
  `dfg_get_def (dfg_build_function fn) v = SOME j` by
    metis_tac[bp_scan_insts_member, le_ssa_output_def] >>
  `i = j` by gvs[Abbr`dfg`] >>
  `FST (bp_handle_inst bp i) = F` by metis_tac[le_bp_analyze_handle_stable, Abbr`bp`] >>
  `inst_output i = SOME v /\ MEM src (MAP SND (phi_pairs i.inst_operands))` by
    (simp[inst_output_def, MEM_MAP] >> metis_tac[pairTheory.SND]) >>
  `off = src_off \/ off = NONE` by
    (mp_tac (Q.SPECL [`bp`,`i`,`v`,`src`,`Ptr (Allocation aid) src_off`]
       bp_handle_inst_phi_stable) >> simp[ptr_base_def]) >>
  `le_dyn_tracked fn src aid src_off` by
    (simp[le_dyn_tracked_def, bp_ptr_from_op_def, Abbr`bp`, Abbr`dfg`] >>
     metis_tac[le_untracked_root_visited, LIST_TO_SET, EMPTY_SUBSET]) >>
  `t.vs_current_bb = s.vs_current_bb /\ t.vs_prev_bb = s.vs_prev_bb` by
    metis_tac[eval_phis_preserves_current_bb, eval_phis_prev_bb] >>
  qexistsl_tac [`i`, `pred`, `src`, `src_off`] >>
  gvs[entry_roots_def, op_root_def, eval_operand_def] >>
  simp[]
QED

Definition le_dyn_sites_bounded_def[local]:
  le_dyn_sites_bounded R <=>
    !aid n site. FLOOKUP R.re_sites (aid,n) = SOME site ==>
      n <= option_CASE (FLOOKUP R.re_counts aid) 0 I
End

Theorem le_dyn_step_sites[local]:
  le_dyn_sites_bounded R ==>
  le_dyn_sites_bounded (gen_step i s R) /\
  !aid n site. FLOOKUP R.re_sites (aid,n) = SOME site ==>
    FLOOKUP (gen_step i s R).re_sites (aid,n) = SOME site
Proof
  Cases_on `dyn_alloc_site i s` >>
  simp[gen_step_def, le_dyn_sites_bounded_def, FLOOKUP_UPDATE] >>
  rpt strip_tac >>
  gvs[AllCaseEqs(), COND_RAND, COND_RATOR] >> rpt strip_tac >> gvs[] >>
  res_tac >> fs[LESS_OR_EQ]
QED

Theorem le_dyn_step_vars_unchanged[local]:
  ~MEM v i.inst_outputs ==>
  FLOOKUP (gen_step i s R).re_vars v = FLOOKUP R.re_vars v
Proof
  Cases_on `dyn_alloc_site i s` >>
  simp[gen_step_def, FLOOKUP_set_prov] >>
  Cases_on `i.inst_outputs` >>
  simp[FLOOKUP_UPDATE, FLOOKUP_DRESTRICT, COND_RAND, COND_RATOR]
QED

Theorem le_occ_root_fold_unchanged:
  !es R.
    EVERY (le_occ_valid C fn) es /\ EVERY (\q. v NOTIN le_occ_writes q) es ==>
    FLOOKUP (FOLDL (le_occ_root_step fn) R es).re_vars v = FLOOKUP R.re_vars v
Proof
  Induct >> simp[] >> rpt strip_tac >>
  first_x_assum drule_all >> disch_then (fn th => REWRITE_TAC[th]) >>
  Cases_on `h` >> gvs[le_occ_valid_def, le_occ_writes_def, le_occ_root_step_def]
  >- metis_tac[le_dyn_step_vars_unchanged] >>
  drule eval_phis_preserves_current_bb >> strip_tac >>
  drule le_phi_roots_lookup >>
  disch_then (qspec_then `v` mp_tac) >> simp[entry_roots_def] >>
  metis_tac[eval_phis_prev_bb]
QED

Triviality le_occ_available_assign_roots:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es inst s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  inst.inst_opcode <> PHI /\ def_available_at fn bb (SOME inst) v /\
  MEM db fn.fn_blocks /\ MEM di db.bb_instructions /\
  di.inst_opcode = ASSIGN /\ di.inst_operands = [Var src] /\ di.inst_outputs = [v] /\
  R = FOLDL (le_occ_root_step fn) empty_roots es ==>
  FLOOKUP R.re_vars v = FLOOKUP R.re_vars src
Proof
  strip_tac >> Cases_on `v = src` >> simp[] >>
  `ssa_form fn` by metis_tac[le_reachable_ssa_unique] >>
  drule_all le_occ_available_last_writer >> strip_tac >>
  `MEM v di.inst_outputs` by simp[] >>
  drule_all le_occ_writer_static_unique >>
  namedCases_on `e` ["eb n k u t", "eb u t"] >> simp[] >> strip_tac
  >- (
    `EVERY (\q. src NOTIN le_occ_writes q) suffix` by
      (irule le_occ_assign_source_no_write >> simp[] >>
       qexistsl [`C`, `bb`, `eb`, `fn`, `inst`, `k`, `n`, `pre`, `s`, `s0`, `t`, `u`, `v`] >>
       gvs[]) >>
    `EVERY (le_occ_valid C fn) suffix` by
      (drule le_occ_prefix_valid >> gvs[]) >>
    `src <> v` by metis_tac[] >>
    `!R x. (x = v \/ x = src) ==>
      FLOOKUP (FOLDL (le_occ_root_step fn) R suffix).re_vars x = FLOOKUP R.re_vars x` by
      (rpt strip_tac >> gvs[] >>
       metis_tac[le_occ_root_fold_unchanged]) >>
    gvs[FOLDL_APPEND, le_occ_root_step_def] >>
    simp[gen_step_def, dyn_alloc_site_def, gen_derived_root_def,
         op_root_def, FLOOKUP_set_prov]) >>
  mp_tac (Q.SPEC `eb.bb_instructions` phi_prefix_all_phi) >>
  simp[EVERY_MEM] >> disch_then (qspec_then `di` mp_tac) >> simp[]
QED

Theorem le_occ_available_normalize_roots:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\ le_occ_prefix C fn s0 es inst s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ inst.inst_opcode <> PHI /\
  (!u. op = Var u ==> def_available_at fn bb (SOME inst) u) /\
  normalize_operand (dfg_build_function fn) visited op = Var v /\
  R = FOLDL (le_occ_root_step fn) empty_roots es ==>
  ?u. op = Var u /\ FLOOKUP R.re_vars u = FLOOKUP R.re_vars v
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label` by
    metis_tac[lookup_block_MEM, le_occ_prefix_reachable] >>
  irule le_reachable_normalize_var_relation >>
  qexistsl [`bb`, `dfg_build_function fn`, `fn`, `inst`, `visited`] >> simp[] >>
  metis_tac[le_occ_available_assign_roots]
QED

Definition le_occ_allocates_def[local]:
  (le_occ_allocates aid (StepOcc bb n k s t) <=>
    (EL n bb.bb_instructions).inst_id = aid /\
    IS_SOME (dyn_alloc_site (EL n bb.bb_instructions) s)) /\
  (le_occ_allocates aid (PhiOcc bb s t) <=> F)
End

Definition le_occ_fresh_write_def[local]:
  (le_occ_fresh_write aid v [] <=> F) /\
  (le_occ_fresh_write aid v (e::es) <=>
    le_occ_fresh_write aid v es \/
    (v IN le_occ_writes e /\ EVERY (\q. ~le_occ_allocates aid q) es))
End

Theorem le_occ_fresh_write_append[local]:
  !es fs. le_occ_fresh_write aid v (es ++ fs) <=>
    le_occ_fresh_write aid v fs \/
    (le_occ_fresh_write aid v es /\ EVERY (\q. ~le_occ_allocates aid q) fs)
Proof
  Induct >> simp[le_occ_fresh_write_def] >> metis_tac[]
QED

Theorem le_occ_fresh_write_no_alloc[local]:
  !es. EVERY (\q. ~le_occ_allocates aid q) es ==>
    (le_occ_fresh_write aid v es <=> le_occ_wrote es v)
Proof
  Induct >> simp[le_occ_fresh_write_def, le_occ_wrote_def] >> metis_tac[]
QED

Theorem le_dyn_available_fresh_write[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  fn_entry_state fn s0 /\ le_occ_prefix C fn s0 es i s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ i.inst_opcode <> PHI /\
  def_available_at fn bb (SOME i) v /\ le_dyn_tracked fn v aid off ==>
  le_occ_fresh_write aid v es
Proof
  strip_tac >>
  `fn_entry_label fn = SOME s0.vs_current_bb` by fs[fn_entry_state_def] >>
  Cases_on `?e. MEM e es /\ le_occ_allocates aid e`
  >- (drule le_last_selected_split >> strip_tac >> gvs[] >>
      `le_occ_valid C fn e` by metis_tac[le_occ_prefix_member, MEM_APPEND, MEM] >>
      Cases_on `e` >> gvs[le_occ_allocates_def, le_occ_valid_def] >>
      qpat_x_assum `le_dyn_tracked _ _ _ _` mp_tac >>
      simp[le_dyn_tracked_def] >> strip_tac >>
      rename1 `le_occ_prefix C fn s0 (pre ++ StepOcc ab j fuel u t::suffix) i s` >>
      `MEM ab fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
      `v IN le_occ_writes (StepOcc ab j fuel u t) \/ le_occ_wrote suffix v` by
        metis_tac[le_occ_root_site_write] >>
      simp[le_occ_fresh_write_append, le_occ_fresh_write_def] >>
      metis_tac[le_occ_fresh_write_no_alloc]) >>
  `EVERY (\q. ~le_occ_allocates aid q) es` by (simp[EVERY_MEM] >> metis_tac[]) >>
  simp[le_occ_fresh_write_no_alloc] >>
  drule_all le_occ_available_last_writer >> strip_tac >>
  simp[le_occ_wrote_def, MEM_APPEND] >> metis_tac[]
QED

Definition le_dyn_written_fresh_def[local]:
  le_dyn_written_fresh fn es R <=>
    !v aid off n.
      le_dyn_tracked fn v aid off /\ FLOOKUP R.re_vars v = SOME (aid,n) /\
      le_occ_fresh_write aid v es ==>
      FLOOKUP R.re_counts aid = SOME n
End

Theorem le_dyn_fresh_available[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  fn_entry_state fn s0 /\ le_occ_prefix C fn s0 es i s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ i.inst_opcode <> PHI /\
  le_dyn_written_fresh fn es R ==>
  le_dyn_fresh_at fn R bb i
Proof
  simp[le_dyn_written_fresh_def, le_dyn_fresh_at_def] >>
  metis_tac[le_dyn_available_fresh_write]
QED

Theorem le_dyn_step_written[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\ fn_reachable fn bb.bb_label /\
  le_dyn_value_at fn R s /\ le_dyn_fresh_at fn R bb i /\ le_dyn_arith_at fn R i s /\
  step_inst fuel C i s = OK t ==>
  !v aid off. MEM v i.inst_outputs /\ le_dyn_tracked fn v aid off ==>
    ?w n b z. lookup_var v t = SOME w /\
    FLOOKUP (gen_step i s R).re_vars v = SOME (aid,n) /\
    FLOOKUP (gen_step i s R).re_sites (aid,n) = SOME (b,z) /\
    FLOOKUP (gen_step i s R).re_counts aid = SOME n /\
    !d. off = SOME d ==> w = n2w (b + d)
Proof
  rpt strip_tac >>
  `inst_wf i` by metis_tac[fn_inst_wf_def] >>
  `MEM i (fn_insts fn) /\ i.inst_opcode <> PHI` by
    metis_tac[MEM_fn_insts, step_inst_ok_imp_not_phi] >>
  Cases_on `MEM i.inst_opcode [DALLOCA; BUMP]`
  >- (
    `ALL_DISTINCT i.inst_outputs` by
      metis_tac[wf_ssa_def, ssa_form_def, all_distinct_flat_map_member] >>
    drule_all le_dyn_alloc_site >> strip_tac >>
    drule_all le_dyn_root_writer >> strip_tac >>
    qpat_x_assum `_ ==> bp_write _ _ _` (mp_tac o UNDISCH) >>
    simp[Once bp_write_cases] >> strip_tac >>
    gvs[ptr_from_alloca_def, bp_inst_output_def, inst_output_def, oHD_def] >>
    Cases_on `vs` >> gvs[gen_step_def, FLOOKUP_UPDATE]) >>
  `?w. lookup_var v t = SOME w` by metis_tac[scfg_step_outputs_defined, optionTheory.IS_SOME_EXISTS] >>
  drule_all le_dyn_nonalloc_source >> strip_tac >>
  `def_available_at fn bb (SOME i) src` by
    metis_tac[le_wf_ssa_reachable, le_reachable_ssa_ordinary_available] >>
  qpat_x_assum `le_dyn_value_at fn R s` mp_tac >>
  simp[le_dyn_value_at_def] >> disch_then drule_all >> strip_tac >>
  `FLOOKUP R.re_counts aid = SOME n` by
    (fs[le_dyn_fresh_at_def] >> metis_tac[]) >>
  `dyn_alloc_site i s = NONE` by gvs[dyn_alloc_site_def] >>
  gvs[gen_step_def]
QED

Theorem le_dyn_step_counts[local]:
  ~le_occ_allocates aid (StepOcc bb idx fuel s t) ==>
  FLOOKUP (gen_step (EL idx bb.bb_instructions) s R).re_counts aid =
  FLOOKUP R.re_counts aid
Proof
  simp[le_occ_allocates_def, gen_step_def, AllCaseEqs(), FLOOKUP_UPDATE] >>
  Cases_on `dyn_alloc_site (EL idx bb.bb_instructions) s` >> simp[FLOOKUP_UPDATE]
QED

Theorem le_dyn_step_invariant[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  MEM bb fn.fn_blocks /\ idx < LENGTH bb.bb_instructions /\
  i = EL idx bb.bb_instructions /\ fn_reachable fn bb.bb_label /\
  le_dyn_sites_bounded R /\ le_dyn_value_at fn R s /\
  le_dyn_written_fresh fn es R /\ le_dyn_fresh_at fn R bb i /\
  le_dyn_arith_at fn R i s /\ step_inst fuel C i s = OK t ==>
  le_dyn_sites_bounded (gen_step i s R) /\ le_dyn_value_at fn (gen_step i s R) t /\
  le_dyn_written_fresh fn (es ++ [StepOcc bb idx fuel s t]) (gen_step i s R)
Proof
  strip_tac >>
  `MEM i bb.bb_instructions` by metis_tac[MEM_EL] >>
  drule le_dyn_step_sites >> strip_tac >> simp[] >>
  `!v aid off. MEM v i.inst_outputs /\ le_dyn_tracked fn v aid off ==>
    ?w n b z. lookup_var v t = SOME w /\
      FLOOKUP (gen_step i s R).re_vars v = SOME (aid,n) /\
      FLOOKUP (gen_step i s R).re_sites (aid,n) = SOME (b,z) /\
      FLOOKUP (gen_step i s R).re_counts aid = SOME n /\
      !d. off = SOME d ==> w = n2w (b + d)` by
    (mp_tac (Q.INST [`fn` |-> `fn`, `bb` |-> `bb`, `i` |-> `i`, `s` |-> `s`,
       `t` |-> `t`, `fuel` |-> `fuel`, `C` |-> `C`, `R` |-> `R`] le_dyn_step_written) >>
     simp[]) >>
  `!v. ~MEM v i.inst_outputs ==> lookup_var v t = lookup_var v s` by
    metis_tac[le_step_inst_event, le_framed_history_def, MEM] >>
  conj_tac
  >- (simp[le_dyn_value_at_def] >> rpt strip_tac >>
      Cases_on `MEM v i.inst_outputs`
      >- (qpat_x_assum `!v aid off. _ ==> ?w n b z. _` drule_all >>
          strip_tac >> gvs[] >> metis_tac[]) >>
      `lookup_var v s = SOME w` by metis_tac[] >>
      qpat_x_assum `le_dyn_value_at fn R s` mp_tac >>
      simp[le_dyn_value_at_def] >> disch_then drule_all >> strip_tac >>
      metis_tac[le_dyn_step_vars_unchanged]) >>
  qpat_x_assum `i = EL _ _` SUBST_ALL_TAC >>
  simp[le_dyn_written_fresh_def, le_occ_fresh_write_append, le_occ_fresh_write_def, le_occ_writes_def] >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
  Cases_on `MEM v (EL idx bb.bb_instructions).inst_outputs`
  >- (qpat_x_assum `!v aid off. _ ==> ?w n b z. _` drule_all >>
      strip_tac >> gvs[]) >>
  gvs[] >>
  `FLOOKUP R.re_vars v = SOME (aid,n)` by metis_tac[le_dyn_step_vars_unchanged] >>
  `FLOOKUP R.re_counts aid = SOME n` by metis_tac[le_dyn_written_fresh_def] >>
  metis_tac[le_dyn_step_counts]
QED

Theorem le_dyn_prefix_index[local]:
  !C fn s0 es i s. le_occ_prefix C fn s0 es i s ==>
    wf_function fn ==>
    !bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
      phi_prefix_length bb.bb_instructions <= s.vs_inst_idx
Proof
  ho_match_mp_tac le_occ_prefix_strongind >> rpt conj_tac >> rpt strip_tac >> gvs[]
  >- (drule eval_phis_preserves_current_bb >> strip_tac >> gvs[])
  >- (`u.vs_current_bb = s.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
      gvs[] >> res_tac >> decide_tac) >>
  (drule eval_phis_preserves_current_bb >> strip_tac >> gvs[])
QED

Theorem le_dyn_prefix_nonphi[local]:
  wf_function fn /\ le_occ_prefix C fn s0 es i s ==> i.inst_opcode <> PHI
Proof
  strip_tac >>
  `active_inst fn i s` by metis_tac[le_occ_prefix_active] >>
  drule_all le_active_inst_lookup >> strip_tac >>
  `bb_well_formed bb` by metis_tac[lookup_block_MEM, wf_function_def] >>
  `phi_prefix_length bb.bb_instructions <= s.vs_inst_idx` by
    metis_tac[le_dyn_prefix_index] >>
  metis_tac[sue_phi_suffix_nonphi]
QED

Theorem le_dyn_entry_fields[local]:
  (entry_roots fn s R).re_sites = R.re_sites /\
  (entry_roots fn s R).re_counts = R.re_counts
Proof
  simp[entry_roots_def] >> CASE_TAC >> simp[]
QED

Theorem le_dyn_start_invariant[local]:
  fn_entry_state fn s0 /\ lookup_block s0.vs_current_bb fn.fn_blocks = SOME bb /\
  eval_phis s0 bb.bb_instructions = OK p ==>
  le_dyn_sites_bounded (entry_roots fn p empty_roots) /\
  le_dyn_value_at fn (entry_roots fn p empty_roots) (p with vs_inst_idx := n) /\
  le_dyn_written_fresh fn [PhiOcc bb s0 p] (entry_roots fn p empty_roots)
Proof
  strip_tac >> `s0.vs_prev_bb = NONE` by fs[fn_entry_state_def] >>
  drule_all eval_phis_no_prev >> strip_tac >> gvs[] >>
  `le_phi_prefix bb.bb_instructions = []` by simp[le_phi_prefix_take] >>
  simp[le_dyn_sites_bounded_def, le_dyn_entry_fields, empty_roots_def,
       le_dyn_written_fresh_def, le_occ_fresh_write_def, le_occ_writes_def,
       le_dyn_value_at_def, lookup_var_def, fn_entry_state_def] >>
  fs[le_phi_outputs_def, fn_entry_state_def]
QED

Theorem le_dyn_phi_invariant[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  lookup_block u.vs_current_bb fn.fn_blocks = SOME next /\
  eval_phis u next.bb_instructions = OK p /\
  u.vs_prev_bb = SOME bb.bb_label /\ MEM bb fn.fn_blocks /\
  fn_reachable fn bb.bb_label /\
  le_dyn_sites_bounded R /\ le_dyn_value_at fn R u /\
  le_dyn_written_fresh fn es R /\ le_dyn_fresh_at fn R bb (LAST bb.bb_instructions) ==>
  le_dyn_sites_bounded (entry_roots fn p R) /\
  le_dyn_value_at fn (entry_roots fn p R) (p with vs_inst_idx := n) /\
  le_dyn_written_fresh fn (es ++ [PhiOcc next u p]) (entry_roots fn p R)
Proof
  strip_tac >>
  `MEM next fn.fn_blocks /\ p.vs_current_bb = u.vs_current_bb /\
    p.vs_prev_bb = u.vs_prev_bb` by
    metis_tac[lookup_block_MEM, eval_phis_prev_bb, eval_phis_preserves_current_bb] >>
  `!v. v NOTIN le_phi_outputs next.bb_instructions ==>
       lookup_var v p = lookup_var v u /\
       FLOOKUP (entry_roots fn p R).re_vars v = FLOOKUP R.re_vars v` by
    (rpt strip_tac >> drule le_phi_roots_lookup >>
     disch_then (qspec_then `v` mp_tac) >> simp[entry_roots_def]) >>
  `!v aid off. v IN le_phi_outputs next.bb_instructions /\ le_dyn_tracked fn v aid off ==>
    ?w n b z. lookup_var v p = SOME w /\
      FLOOKUP (entry_roots fn p R).re_vars v = SOME (aid,n) /\
      FLOOKUP R.re_sites (aid,n) = SOME (b,z) /\
      FLOOKUP R.re_counts aid = SOME n /\ !d. off = SOME d ==> w = n2w (b + d)` by
    (rpt strip_tac >>
     `?w. lookup_var v p = SOME w` by
       (drule le_phi_roots_lookup >> disch_then (qspec_then `v` mp_tac) >>
        simp[] >> metis_tac[]) >>
     drule_all le_dyn_phi_source >> strip_tac >> gvs[] >>
     `?pb. MEM pb fn.fn_blocks /\ pb.bb_label = bb.bb_label /\
           def_available_at fn pb NONE src` by
       metis_tac[le_reachable_ssa_phi_available, le_wf_ssa_reachable] >>
     `pb = bb` by metis_tac[wf_lookup_block, optionTheory.SOME_11] >>
     `def_available_at fn bb (SOME (LAST bb.bb_instructions)) src` by
       metis_tac[sue_available_before_terminator] >>
     qpat_x_assum `le_dyn_value_at fn R u` mp_tac >>
     simp[le_dyn_value_at_def] >> disch_then drule_all >> strip_tac >>
     rename1 `FLOOKUP R.re_vars src = SOME (aid,g)` >>
     `FLOOKUP R.re_counts aid = SOME g` by
       (fs[le_dyn_fresh_at_def] >> metis_tac[]) >>
     qexistsl_tac [`g`, `b`, `z`] >> simp[] >> metis_tac[]) >>
  conj_tac >- fs[le_dyn_sites_bounded_def, le_dyn_entry_fields] >>
  `!v. lookup_var v (p with vs_inst_idx := n) = lookup_var v p` by simp[lookup_var_def] >>
  conj_tac
  >- (simp[le_dyn_value_at_def, le_dyn_entry_fields] >> rpt strip_tac >>
      Cases_on `v IN le_phi_outputs next.bb_instructions`
      >- (qpat_x_assum `!v aid off. _ ==> ?w g b z. _` drule_all >>
          strip_tac >> gvs[] >> metis_tac[]) >>
      `lookup_var v u = SOME w` by metis_tac[] >>
      qpat_x_assum `le_dyn_value_at fn R u` mp_tac >>
      simp[le_dyn_value_at_def] >> disch_then drule_all >> strip_tac >>
      metis_tac[]) >>
  simp[le_dyn_written_fresh_def, le_occ_fresh_write_append, le_occ_fresh_write_def,
       le_occ_allocates_def, le_occ_writes_def, le_dyn_entry_fields] >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
  Cases_on `v IN le_phi_outputs next.bb_instructions`
  >- (qpat_x_assum `!v aid off. _ ==> ?w g b z. _` drule_all >>
      strip_tac >> gvs[]) >>
  gvs[] >> metis_tac[le_dyn_written_fresh_def]
QED

Theorem le_dyn_terminator_invariant[local]:
  wf_function fn /\ fn_inst_wf fn /\
  MEM bb fn.fn_blocks /\ idx < LENGTH bb.bb_instructions /\
  i = EL idx bb.bb_instructions /\ is_terminator i.inst_opcode /\
  step_inst fuel C i s = OK t ==>
  i = LAST bb.bb_instructions /\ t.vs_prev_bb = SOME s.vs_current_bb /\
  gen_step i s R = R /\ le_dyn_value_at fn R s = le_dyn_value_at fn R t /\
  le_dyn_written_fresh fn (es ++ [StepOcc bb idx fuel s t]) R =
  le_dyn_written_fresh fn es R
Proof
  strip_tac >>
  `inst_wf i` by metis_tac[fn_inst_wf_def, MEM_EL] >>
  `i.inst_outputs = []` by metis_tac[terminator_no_outputs] >>
  `bb_well_formed bb` by metis_tac[wf_function_def] >>
  `idx = PRE (LENGTH bb.bb_instructions) /\ bb.bb_instructions <> []` by
    (gvs[bb_well_formed_def] >> res_tac) >>
  `i = LAST bb.bb_instructions` by metis_tac[LAST_EL] >>
  `i.inst_opcode <> INVOKE` by metis_tac[is_terminator_not_invoke] >>
  `t.vs_prev_bb = SOME s.vs_current_bb` by
    metis_tac[step_inst_base_term_prev_bb, step_inst_non_invoke] >>
  `!v. lookup_var v t = lookup_var v s` by metis_tac[step_terminator_preserves_vars] >>
  `dyn_alloc_site i s = NONE` by
    (Cases_on `i.inst_opcode` >> fs[is_terminator_def, dyn_alloc_site_def]) >>
  gvs[gen_step_def, set_prov_def, DRESTRICT_UNIV, le_dyn_value_at_def, le_dyn_written_fresh_def,
      le_occ_fresh_write_append, le_occ_fresh_write_def, le_occ_allocates_def, le_occ_writes_def]
QED

Theorem le_dyn_prefix_invariant[local]:
  !C fn s0 es i s. le_occ_prefix C fn s0 es i s ==>
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
    fn_entry_state fn s0 /\ le_occ_roots_ok (le_dyn_arith_at fn) fn empty_roots es ==>
    le_dyn_sites_bounded (FOLDL (le_occ_root_step fn) empty_roots es) /\
    le_dyn_value_at fn (FOLDL (le_occ_root_step fn) empty_roots es) s /\
    le_dyn_written_fresh fn es (FOLDL (le_occ_root_step fn) empty_roots es)
Proof
  ho_match_mp_tac le_occ_prefix_strongind >> rpt conj_tac
  >- (simp[le_occ_roots_ok_def, le_occ_root_step_def] >>
      metis_tac[le_dyn_start_invariant]) >>
  rpt gen_tac >> strip_tac >>
  simp[le_occ_roots_ok_append, le_occ_roots_ok_def, le_occ_root_step_def, FOLDL_APPEND] >>
  strip_tac >>
  qpat_x_assum `wf_function _ /\ _ ==> _` mp_tac >>
  simp[] >> strip_tac >>
  qabbrev_tac `R = FOLDL (le_occ_root_step fn) empty_roots es` >>
  `i = EL s.vs_inst_idx bb.bb_instructions` by metis_tac[] >>
  `fn_entry_label fn = SOME s0.vs_current_bb` by fs[fn_entry_state_def] >>
  `MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\ i.inst_opcode <> PHI` by
    metis_tac[lookup_block_MEM, le_occ_prefix_reachable, step_inst_ok_imp_not_phi] >>
  `le_dyn_fresh_at fn R bb i` by metis_tac[le_dyn_fresh_available]
  >- (drule_all le_dyn_step_invariant >>
      qpat_x_assum `EL _ _ = i` kall_tac >>
      simp[le_dyn_value_at_def, lookup_var_def]) >>
  drule_all le_dyn_terminator_invariant >>
  disch_then (qspecl_then [`es`, `R`] strip_assume_tac) >>
  `u.vs_prev_bb = SOME bb.bb_label` by metis_tac[lookup_block_label] >>
  `le_dyn_value_at fn R u /\
   le_dyn_written_fresh fn (es ++ [StepOcc bb s.vs_inst_idx k s u]) R` by metis_tac[] >>
  qpat_x_assum `EL _ _ = i` kall_tac >>
  qpat_x_assum `i = EL _ _` kall_tac >>
  qpat_x_assum `u.vs_prev_bb = SOME s.vs_current_bb` kall_tac >>
  `le_dyn_fresh_at fn R bb (LAST bb.bb_instructions)` by metis_tac[] >>
  mp_tac (Q.INST [`es` |-> `es ++ [StepOcc bb s.vs_inst_idx k s u]`,
                  `n` |-> `phi_prefix_length next.bb_instructions`] le_dyn_phi_invariant) >>
  REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >> simp[]
QED

Theorem le_dyn_rooted_trace:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  fn_entry_state fn s ==>
  !fuel X. le_dyn_arith_ok fn (frame_visits [] (trace_function fuel X fn s)) ==>
           le_dyn_rooted fn (frame_visits [] (trace_function fuel X fn s))
Proof
  rpt strip_tac >>
  qabbrev_tac `vs = frame_visits [] (trace_function fuel X fn s)` >>
  `!k e i u. k < LENGTH vs /\ EL k vs = (e,fn,i,u) ==>
    ?es. le_occ_prefix X fn s es i u /\
         roots_at vs k = FOLDL (le_occ_root_step fn) empty_roots es /\
         le_occ_roots_ok (le_dyn_arith_at fn) fn empty_roots es` by
    (mp_tac (Q.INST [`C` |-> `X`, `s0` |-> `s`, `P` |-> `le_dyn_arith_at fn`]
       le_frame_visits_occurrence) >>
     impl_tac
     >- (simp[] >> metis_tac[le_dyn_arith_visits]) >>
     simp[]) >>
  rw[le_dyn_rooted_def]
  >- (simp[le_dyn_value_def] >> rpt strip_tac >>
      rename1 `EL k vs = (e,fn,inst,u)` >>
      `?es. le_occ_prefix X fn s es inst u /\
         roots_at vs k = FOLDL (le_occ_root_step fn) empty_roots es /\
         le_occ_roots_ok (le_dyn_arith_at fn) fn empty_roots es` by metis_tac[] >>
      `le_dyn_value_at fn (roots_at vs k) u` by
        metis_tac[le_dyn_prefix_invariant] >>
      fs[le_dyn_value_at_def, le_dyn_tracked_def] >> metis_tac[]) >>
  simp[le_dyn_fresh_def] >> rpt strip_tac >>
  rename1 `EL k vs = (e,fn,inst,u)` >>
  `?es. le_occ_prefix X fn s es inst u /\
       roots_at vs k = FOLDL (le_occ_root_step fn) empty_roots es /\
       le_occ_roots_ok (le_dyn_arith_at fn) fn empty_roots es` by metis_tac[] >>
  `le_dyn_written_fresh fn es (roots_at vs k)` by
    metis_tac[le_dyn_prefix_invariant] >>
  `inst.inst_opcode <> PHI` by metis_tac[le_dyn_prefix_nonphi] >>
  `le_dyn_fresh_at fn (roots_at vs k) bb inst` by
    metis_tac[le_dyn_fresh_available] >>
  fs[le_dyn_fresh_at_def, le_dyn_tracked_def] >> metis_tac[]
QED

Triviality visit_roots_fields:
  (visit_roots R visit).re_counts = R.re_counts /\
  (visit_roots R visit).re_sites = R.re_sites
Proof
  PairCases_on `visit` >>
  simp[visit_roots_def, entry_roots_def] >>
  rpt CASE_TAC >> simp[]
QED

Theorem dyn_root_fold_count:
  !vs aid.
  option_CASE (FLOOKUP (FOLDL visit_step empty_roots vs).re_counts aid) 0 I =
  LENGTH (FILTER (\(e',f',i',s'). i'.inst_id = aid /\
                              IS_SOME (dyn_alloc_site i' s')) vs)
Proof
  Induct_on `vs` using SNOC_INDUCT
  >- simp[empty_roots_def] >>
  simp[SNOC_APPEND, FOLDL_APPEND, FILTER_APPEND_DISTRIB] >>
  rpt gen_tac >>
  rename1 `visit_step (FOLDL visit_step empty_roots vs) visit` >>
  PairCases_on `visit` >>
  simp[visit_step_def, gen_step_def] >>
  Cases_on `dyn_alloc_site visit4 visit5` >>
  simp[visit_roots_fields, FLOOKUP_UPDATE] >>
  Cases_on `visit4.inst_id = aid` >> simp[]
QED

Theorem dyn_root_fold_site:
  !vs aid n b z.
  FLOOKUP (FOLDL visit_step empty_roots vs).re_sites (aid,n) = SOME (b,z) ==>
  ?i ea fa ia sa.
    i < LENGTH vs /\ EL i vs = (ea,fa,ia,sa) /\ ia.inst_id = aid /\
    dyn_alloc_site ia sa = SOME (b,z) /\
    LENGTH (FILTER (\(e',f',i',s'). i'.inst_id = aid /\
                                IS_SOME (dyn_alloc_site i' s'))
                   (TAKE (SUC i) vs)) = n
Proof
  Induct_on `vs` using SNOC_INDUCT
  >- simp[empty_roots_def] >>
  simp[SNOC_APPEND, FOLDL_APPEND] >>
  rpt gen_tac >>
  rename1 `visit_step (FOLDL visit_step empty_roots vs) visit` >>
  PairCases_on `visit` >>
  simp[visit_step_def] >>
  Cases_on `dyn_alloc_site visit4 visit5` >>
  simp[gen_step_def, visit_roots_fields, FLOOKUP_UPDATE, dyn_root_fold_count] >>
  rpt strip_tac >>
  gvs[AllCaseEqs()]
  >~ [`LENGTH (FILTER _ (TAKE _ _)) = SUC (LENGTH (FILTER _ vs))`]
  >- (qexists_tac `LENGTH vs` >>
      simp[EL_APPEND_EQN, TAKE_APPEND, TAKE_LENGTH_TOO_LONG, FILTER_APPEND_DISTRIB, ADD1]) >>
  first_x_assum drule >> strip_tac >>
  qexists_tac `i` >>
  simp[EL_APPEND_EQN, TAKE_APPEND1] >>
  metis_tac[]
QED

Triviality filter_prefix_equal:
  n <= j /\ j < k /\ k <= LENGTH xs /\
  LENGTH (FILTER P (TAKE n xs)) = LENGTH (FILTER P (TAKE k xs)) ==>
  ~P (EL j xs)
Proof
  strip_tac >>
  `n <= k` by decide_tac >>
  `LENGTH (FILTER P (DROP n (TAKE k xs))) = 0` by
    (mp_tac (Q.SPECL [`n`, `TAKE k xs`] TAKE_DROP) >>
     disch_then (mp_tac o AP_TERM ``\ys. LENGTH (FILTER P ys)``) >>
     simp[Excl "TAKE_DROP", FILTER_APPEND_DISTRIB, TAKE_TAKE_T]) >>
  `FILTER P (DROP n (TAKE k xs)) = []` by metis_tac[LENGTH_NIL] >>
  `j - n < LENGTH (DROP n (TAKE k xs)) /\ j - n + n = j` by
    (simp[LENGTH_TAKE] >> decide_tac) >>
  `MEM (EL j xs) (DROP n (TAKE k xs))` by
    (simp[MEM_EL] >> qexists_tac `j - n` >>
     simp[EL_DROP, EL_TAKE, LENGTH_TAKE]) >>
  fs[FILTER_EQ_NIL, EVERY_MEM]
QED

Triviality le_roots_at_count_stable:
  k <= m /\ m < j /\ j <= LENGTH vs /\
  FLOOKUP (roots_at vs k).re_counts aid = FLOOKUP (roots_at vs j).re_counts aid /\
  EL m vs = (e,fn,inst,t) /\ inst.inst_id = aid ==>
  dyn_alloc_site inst t = NONE
Proof
  strip_tac >>
  qabbrev_tac `(P : list_visit -> bool) =
    \(e',f',i',s'). i'.inst_id = aid /\ IS_SOME (dyn_alloc_site i' s')` >>
  `LENGTH (FILTER P (TAKE k vs)) = LENGTH (FILTER P (TAKE j vs))` by
    (qpat_x_assum `FLOOKUP _ aid = FLOOKUP _ aid` mp_tac >>
     disch_then (mp_tac o AP_TERM ``\count:num option. option_CASE count 0 I``) >>
     simp[roots_at_def, visit_roots_fields, dyn_root_fold_count, Abbr `P`]) >>
  `~P (EL m vs)` by (irule filter_prefix_equal >> metis_tac[]) >>
  gvs[Abbr `P`]
QED

Theorem le_roots_at_stable_sites:
  j < LENGTH vs /\
  FLOOKUP (roots_at vs k).re_counts aid = FLOOKUP (roots_at vs j).re_counts aid ==>
  !m. k <= m /\ m <= j ==>
    FLOOKUP (roots_at vs m).re_counts aid = FLOOKUP (roots_at vs k).re_counts aid /\
    FLOOKUP (roots_at vs m).re_sites (aid,n) = FLOOKUP (roots_at vs k).re_sites (aid,n)
Proof
  strip_tac >> Induct >- (strip_tac >> `k = 0` by decide_tac >> gvs[]) >>
  strip_tac >> Cases_on `k = SUC m` >- gvs[] >>
  `k <= m /\ m <= j /\ m < j /\ m < LENGTH vs /\ j <= LENGTH vs` by decide_tac >>
  qpat_x_assum `k <= m /\ m <= j ==> _` drule_all >> strip_tac >>
  qabbrev_tac `visit = EL m vs` >> PairCases_on `visit` >>
  `EL m vs = ((visit0,visit1,visit2),visit3,visit4,visit5)` by
    fs[markerTheory.Abbrev_def] >>
  `roots_at vs (SUC m) = visit_roots (gen_step visit4 visit5 (roots_at vs m)) (EL (SUC m) vs)` by
    simp[roots_at_def, TAKE_SUC, FOLDL_APPEND, visit_step_def] >>
  `visit4.inst_id = aid ==> dyn_alloc_site visit4 visit5 = NONE` by
    (strip_tac >> irule le_roots_at_count_stable >>
     qexistsl [`aid`, `(visit0,visit1,visit2)`, `visit3`, `j`, `k`, `m`, `vs`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  Cases_on `dyn_alloc_site visit4 visit5` >>
  gvs[visit_roots_fields, gen_step_def, FLOOKUP_UPDATE, pairTheory.PAIR_EQ]
QED

Theorem le_dyn_retained_operand_sites:
  le_dyn_rooted fn vs /\ k <= j /\ j < LENGTH vs /\
  EL k vs = (e,fn,inst,u) /\ EL j vs = (e',fn,inst',t) /\
  lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb fn.fn_blocks = SOME bb' /\
  def_available_at fn bb (SOME inst) v /\ def_available_at fn bb' (SOME inst') v /\
  bp = bp_analyze (cfg_analyze fn) fn /\ dfg = dfg_build_function fn /\
  bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) delta) /\
  ~bp_may_include_untracked_root dfg bp [] v /\ allocation_is_dynamic dfg (Allocation aid) /\
  env = FOLDL (le_occ_root_step fn) empty_roots h /\
  roots_at vs k = env /\
  roots_at vs j = FOLDL (le_occ_root_step fn) empty_roots (h ++ mid) /\
  FLOOKUP env.re_vars v = SOME (aid,n) /\
  EVERY (le_occ_valid C fn) mid /\ EVERY (\q. v NOTIN le_occ_writes q) mid ==>
  !m. k <= m /\ m <= j ==>
    FLOOKUP (roots_at vs m).re_counts aid = SOME n /\
    FLOOKUP (roots_at vs m).re_sites (aid,n) = FLOOKUP env.re_sites (aid,n)
Proof
  strip_tac >>
  `FLOOKUP (roots_at vs j).re_vars v = SOME (aid,n)` by
    (qpat_assum `roots_at vs j = _` (fn th => PURE_REWRITE_TAC[th, FOLDL_APPEND]) >>
     metis_tac[le_occ_root_fold_unchanged]) >>
  `k < LENGTH vs` by decide_tac >>
  `FLOOKUP (roots_at vs k).re_counts aid = SOME n` by
    (qpat_assum `le_dyn_rooted fn vs` (mp_tac o REWRITE_RULE[le_dyn_rooted_def]) >>
     disch_then (qspec_then `k` mp_tac) >> simp[le_dyn_fresh_def] >> metis_tac[]) >>
  `FLOOKUP (roots_at vs j).re_counts aid = SOME n` by
    (qpat_assum `le_dyn_rooted fn vs` (mp_tac o REWRITE_RULE[le_dyn_rooted_def]) >>
     disch_then (qspec_then `j` mp_tac) >> simp[le_dyn_fresh_def] >> metis_tac[]) >>
  `FLOOKUP (roots_at vs k).re_counts aid = FLOOKUP (roots_at vs j).re_counts aid` by
    metis_tac[] >>
  mp_tac (Q.INST [`vs` |-> `vs`, `k` |-> `k`, `j` |-> `j`, `aid` |-> `aid`,
    `n` |-> `n`] le_roots_at_stable_sites) >>
  impl_tac >- metis_tac[] >>
  qpat_x_assum `roots_at vs k = env` (fn th => REWRITE_TAC[th] >> assume_tac th) >>
  metis_tac[]
QED

Theorem dyn_root_event_value:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  fn_entry_state fn s /\
  le_dyn_arith_ok fn (frame_visits [] (trace_function fuel X fn s)) /\
  vs = frame_visits [] (trace_function fuel X fn s) /\
  k < LENGTH vs /\ EL k vs = (e,fn,inst,t) /\
  bp_ptr_from_op (bp_analyze (cfg_analyze fn) fn) (Var v) =
    SOME (Ptr (Allocation aid) off) /\
  ~bp_may_include_untracked_root (dfg_build_function fn)
     (bp_analyze (cfg_analyze fn) fn) [] v /\
  allocation_is_dynamic (dfg_build_function fn) (Allocation aid) /\
  lookup_var v t = SOME w ==>
  ?i n ea ia sa b z.
    i < k /\ EL i vs = (ea,fn,ia,sa) /\ ia.inst_id = aid /\
    dyn_alloc_site ia sa = SOME (b,z) /\
    FLOOKUP (roots_at vs k).re_vars v = SOME (aid,n) /\
    LENGTH (FILTER (\(e',f',i',s'). i'.inst_id = aid /\ IS_SOME (dyn_alloc_site i' s'))
                   (TAKE (SUC i) vs)) = n /\
    (inst.inst_opcode <> PHI /\ MEM (Var v) inst.inst_operands ==>
     !j ej ij sj. i < j /\ j < k /\ EL j vs = (ej,fn,ij,sj) /\
       ij.inst_id = aid ==> dyn_alloc_site ij sj = NONE) /\
    !d. off = SOME d ==> w = n2w (b + d)
Proof
  strip_tac >>
  `le_dyn_rooted fn vs` by metis_tac[le_dyn_rooted_trace] >>
  `le_dyn_value fn vs k /\ le_dyn_fresh fn vs k` by fs[le_dyn_rooted_def] >>
  qpat_x_assum `le_dyn_value fn vs k` mp_tac >>
  simp[le_dyn_value_def] >>
  disch_then drule_all >> strip_tac >>
  `FLOOKUP (FOLDL visit_step empty_roots (TAKE k vs)).re_sites (aid,n) =
      SOME (b,z)` by fs[roots_at_def, visit_roots_fields] >>
  drule dyn_root_fold_site >> strip_tac >>
  `i < k` by metis_tac[LENGTH_TAKE, LESS_IMP_LESS_OR_EQ] >>
  `EL i vs = (ea,fa,ia,sa)` by metis_tac[EL_TAKE] >>
  `MEM (ea,fa,ia,sa) vs` by metis_tac[EL_MEM, LESS_TRANS] >>
  `fa = fn` by metis_tac[le_frame_visits_insts] >>
  `SUC i <= k` by simp[] >>
  fs[TAKE_TAKE_T] >>
  sg `inst.inst_opcode <> PHI /\ MEM (Var v) inst.inst_operands ==>
      !j ej ij sj. i < j /\ j < k /\ EL j vs = (ej,fn,ij,sj) /\
      ij.inst_id = aid ==> dyn_alloc_site ij sj = NONE`
  >- (strip_tac >>
      `?bb. lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
            t.vs_inst_idx < LENGTH bb.bb_instructions /\
            EL t.vs_inst_idx bb.bb_instructions = inst` by
        (drule_all le_frame_visits_execution >> strip_tac >>
         first_x_assum drule >> strip_tac >> gvs[] >> metis_tac[]) >>
      `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
      `MEM inst bb.bb_instructions` by metis_tac[EL_MEM] >>
      `def_available_at fn bb (SOME inst) v` by
        (fs[wf_ssa_def, def_dominates_uses_def] >> metis_tac[]) >>
      `FLOOKUP (roots_at vs k).re_counts aid = SOME n` by
        (qpat_x_assum `le_dyn_fresh fn vs k` mp_tac >>
         simp[le_dyn_fresh_def] >> disch_then drule_all >> simp[]) >>
      `LENGTH (FILTER (\(e',f',i',s'). i'.inst_id = aid /\
                IS_SOME (dyn_alloc_site i' s')) (TAKE k vs)) = n` by
        (mp_tac (Q.SPECL [`TAKE k vs`, `aid`] dyn_root_fold_count) >>
         fs[roots_at_def, visit_roots_fields]) >>
      rpt strip_tac >>
      qabbrev_tac `(P : list_visit -> bool) = \(e',f',i',s'). i'.inst_id = aid /\
                             IS_SOME (dyn_alloc_site i' s')` >>
      `~P (EL j vs)` by
        (irule filter_prefix_equal >>
         qexistsl_tac [`k`, `SUC i`] >> gvs[LESS_IMP_LESS_OR_EQ]) >>
      gvs[Abbr`P`]) >>
  qexistsl_tac [`i`, `ea`, `ia`, `sa`, `b`, `z`] >>
  gvs[] >> first_assum ACCEPT_TAC
QED

Theorem dyn_root_event_no_visit:
  wf_function fn /\ fn_entry_state fn s /\
  vs = frame_visits [] (trace_function fuel X fn s) /\
  k < LENGTH vs /\ EL i vs = (ea,fn,ia,sa) /\
  ia.inst_id = aid /\ IS_SOME (dyn_alloc_site ia sa) /\
  (!j ej ij sj. i < j /\ j < k /\ EL j vs = (ej,fn,ij,sj) /\
     ij.inst_id = aid ==> dyn_alloc_site ij sj = NONE) ==>
  !j ej ij sj. i < j /\ j < k /\ EL j vs = (ej,fn,ij,sj) ==>
    ij.inst_id <> aid
Proof
  rpt strip_tac >>
  `i < LENGTH vs /\ j < LENGTH vs /\ SUC j < LENGTH vs` by decide_tac >>
  `MEM (ea,fn,ia,sa) vs /\ MEM (ej,fn,ij,sj) vs` by metis_tac[EL_MEM] >>
  `MEM ia (fn_insts fn) /\ MEM ij (fn_insts fn)` by
    metis_tac[le_frame_visits_insts] >>
  `ij = ia` by metis_tac[wf_function_def, fn_inst_ids_distinct_inj] >>
  `dyn_alloc_site ij sj = NONE` by metis_tac[] >>
  `MEM ij.inst_opcode [DALLOCA; BUMP]` by
    (Cases_on `ia.inst_opcode = DALLOCA` >>
     Cases_on `ia.inst_opcode = BUMP` >>
     gvs[dyn_alloc_site_def]) >>
  `?fuel' u. step_inst fuel' X ij sj = OK u` by
    (drule_all le_frame_visits_execution >> strip_tac >>
     qpat_x_assum `!j. j < LENGTH vs ==> _` (qspec_then `j` mp_tac) >>
     simp[] >> metis_tac[]) >>
  fs[] >>
  qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
  simp[step_inst_non_invoke, Once step_inst_base_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[dyn_alloc_site_def]
QED
