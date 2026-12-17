Theory functionInlinerSiteGuardedMemory
Ancestors
  functionInlinerRestoreContract functionInlinerSiteInv loweringBudgetDallocaWindows
  fmpRestoreRuntime fmpRestoreEraseProps fmpRestoreCheck venomInstProps
  frameHistoryCfg frameReachableAssignAlias ptrDisciplineControl frameRawProjection venomWf contextActiveInstProps fnBlockStepHelpers functionInlinerSiteReachFrameFmp
  functionInlinerSiteGuard functionInlinerSiteAccessAllocation functionInlinerSiteShape
  lowerDloadDescriptorObservation
  frameActivationSeparation ctxLookupAgreeHelpers
  frameAllocationOwnership fmpStageReclaimSound
  allocaBudgetProps allocaFrontierBound venomMemProps venomMemDefs
  fmpStageDallocaInput lowerDloadLifetime rawReachableFmp
  taintAgree venomRetProps o1FrameLockstep
  o1PassContract contextCodegenRel venomExecProofs venomExecSemantics
  venomState venomInst unitTransformDefs ptrDiscipline words arithmetic list
  functionInlinerContract decodeStopReach decodeAbortDefs finite_map pred_set

(* Bounds of an entire provenance site, not just of the word held by a
   variable. Parameters may name sites allocated in a suspended caller. *)
Definition guarded_memory_site_def:
  guarded_memory_site s (b,z) <=>
    b + z <= s.vs_alloca_next \/
    w2n s.vs_initial_fmp <= b /\ b + z <= w2n s.vs_fmp
End

Definition guarded_memory_frame_def:
  guarded_memory_frame floor PG G s <=>
    floor <= s.vs_alloca_next /\ s.vs_alloca_next < dimword (:256) /\
    w2n s.vs_initial_fmp <= w2n s.vs_fmp /\ alloca_inv s /\
    (!v site. FLOOKUP G v = SOME site ==> guarded_memory_site s site) /\
    EVERY (\p. !site. p = SOME site ==> guarded_memory_site s site) PG
End

Theorem guarded_memory_alloca_frontier[local]:
  step_inst fuel C inst s = OK t /\ inst.inst_opcode <> INVOKE /\
  inliner_allocation_fits vs C inst s /\ s.vs_alloca_next < dimword (:256) ==>
  t.vs_alloca_next < dimword (:256)
Proof
  strip_tac >> `step_inst_base inst s = OK t` by fs[step_inst_non_invoke] >>
  Cases_on `inst.inst_opcode = ALLOCA`
  >- (drule_all step_inst_base_alloca_effect >>
      Cases_on `inst.inst_id IN FDOM s.vs_allocas` >>
      gvs[inliner_allocation_fits_def, FLOOKUP_DEF]) >>
  metis_tac[venomMemProofsTheory.step_inst_base_preserves_alloca_fields]
QED

Triviality guarded_memory_access_ranges:
  access_ok lo G fn inst s /\ lo <= s.vs_alloca_next /\
  (!v site. MEM (Var v) inst.inst_operands /\ FLOOKUP G v = SOME site ==>
            guarded_memory_site s site) ==>
  inst_mem_below_frontiers inst s \/ in_revert_forward fn s
Proof
  strip_tac >> Cases_on `in_revert_forward fn s` >- simp[] >>
  `!off len. len = 0 \/ off + len <= lo \/
     (?v b z. MEM (Var v) inst.inst_operands /\ FLOOKUP G v = SOME (b,z) /\
              b <= off /\ off + len <= b + z) ==>
     len = 0 \/ guarded_memory_site s (off,len)` by
    (rpt strip_tac >> gs[guarded_memory_site_def] >>
     first_x_assum drule_all >> simp[guarded_memory_site_def] >> decide_tac) >>
  simp[inst_mem_below_frontiers_def, EVERY_MEM, pairTheory.FORALL_PROD,
       guarded_memory_site_def] >>
  fs[access_ok_def, guarded_memory_site_def] >> conj_tac >>
  (rpt gen_tac >> strip_tac >> rename1 `MEM (off,len) _` >>
   Cases_on `len = 0` >> simp[] >>
   Cases_on `off + len <= lo`
   >- (simp[guarded_memory_site_def] >> decide_tac) >>
   `lo < len + off` by decide_tac >>
   metis_tac[ld_descriptor_offset_operand])
QED

Theorem guarded_memory_site_mono[local]:
  s.vs_alloca_next <= t.vs_alloca_next /\
  s.vs_initial_fmp = t.vs_initial_fmp /\ w2n s.vs_fmp <= w2n t.vs_fmp /\
  guarded_memory_site s site ==> guarded_memory_site t site
Proof
  PairCases_on `site` >> rw[guarded_memory_site_def] >> gvs[] >> decide_tac
QED

Theorem guarded_memory_out[local]:
  inliner_allocation_fits vs C inst s /\ step_inst fuel C inst s = OK t /\
  w2n t.vs_initial_fmp <= w2n s.vs_fmp /\ alloca_inv t /\
  (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA) ==>
  !site. out_prov PG G inst t = SOME site ==> guarded_memory_site t site
Proof
  strip_tac
  >- (simp[out_prov_def] >> gen_tac >> PairCases_on `site` >> strip_tac >>
      fs[alloca_inv_def, alloca_next_valid_def, guarded_memory_site_def] >>
      metis_tac[]) >>
  `dalloca_no_wrap inst s` by fs[inliner_allocation_fits_def] >>
  `terminates (OK t)` by simp[passSimulationDefsTheory.terminates_def] >>
  drule_all fmp_dalloca_source >> strip_tac >> fs[] >>
  `step_inst_base inst s = OK t` by fs[step_inst_non_invoke] >>
  `out_prov PG G inst t = SOME (w2n s.vs_fmp,venomLayout$ceil32 (w2n sz))` by
    (irule ld_dalloca_provenance >> simp[] >> metis_tac[]) >>
  gvs[guarded_memory_site_def, update_var_def, w2n_n2w, LESS_MOD]
QED

Theorem guarded_memory_advance[local]:
  guarded_memory_frame floor PG G s /\
  inst.inst_opcode <> INVOKE /\ pre_fmp_opcode inst.inst_opcode /\
  inliner_allocation_fits vs C inst s /\ step_inst fuel C inst s = OK t ==>
  guarded_memory_frame floor PG G t /\ w2n t.vs_initial_fmp <= w2n s.vs_fmp
Proof
  strip_tac >>
  `s.vs_alloca_next <= t.vs_alloca_next` by metis_tac[noninvoke_frontier_mono] >>
  `t.vs_initial_fmp = s.vs_initial_fmp` by metis_tac[step_inst_initial_fmp] >>
  `w2n s.vs_fmp <= w2n t.vs_fmp` by metis_tac[guarded_pre_fmp_step] >>
  fs[guarded_memory_frame_def] >>
  `t.vs_alloca_next < dimword (:256)` by metis_tac[guarded_memory_alloca_frontier] >>
  `alloca_inv t` by metis_tac[alloca_inv_step_inst] >>
  `floor <= t.vs_alloca_next /\ w2n s.vs_initial_fmp <= w2n t.vs_fmp` by decide_tac >>
  simp[] >> conj_tac
  >- metis_tac[guarded_memory_site_mono] >>
  fs[EVERY_MEM] >> metis_tac[guarded_memory_site_mono]
QED

Theorem guarded_memory_same_fields[local]:
  t.vs_allocas = s.vs_allocas /\ t.vs_alloca_next = s.vs_alloca_next /\
  t.vs_initial_fmp = s.vs_initial_fmp /\ t.vs_fmp = s.vs_fmp ==>
  (guarded_memory_frame floor PG G t <=> guarded_memory_frame floor PG G s)
Proof
  strip_tac >>
  `guarded_memory_site t = guarded_memory_site s` by
    (simp[FUN_EQ_THM, pairTheory.FORALL_PROD, guarded_memory_site_def]) >>
  simp[guarded_memory_frame_def, alloca_inv_def, alloca_next_valid_def,
       allocas_non_overlapping_def]
QED

Theorem guarded_memory_idx[local,simp]:
  guarded_memory_frame floor PG G (s with vs_inst_idx := k) <=>
  guarded_memory_frame floor PG G s
Proof
  irule guarded_memory_same_fields >> simp[]
QED

Theorem guarded_memory_return_fields[local]:
  pre_fmp_opcode inst.inst_opcode /\ step_inst fuel C inst s = IntRet ret s_end /\
  bind_outputs outs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state caller s_end)) = SOME t ==>
  t.vs_allocas = caller.vs_allocas /\ t.vs_alloca_next = caller.vs_alloca_next /\
  t.vs_initial_fmp = caller.vs_initial_fmp /\ t.vs_fmp = caller.vs_fmp
Proof
  strip_tac >>
  `ret.iret_adopt_fmp = NONE` by
    (drule (CONJUNCT1 run_defs_adopt_fmp_none) >> fs[fmpRestoreCheckTheory.pre_fmp_opcode_def]) >>
  drule return_bind_allocation_frame >> strip_tac >> simp[] >>
  drule bind_outputs_initial_fmp >>
  drule ptrDisciplineEmptyTaintTheory.bind_outputs_allocation_frame >>
  simp[adopt_return_fmp_def]
QED

Theorem guarded_memory_active_pre_fmp[local]:
  guarded_frame_reachable vs C stk PG G tn fn inst s /\
  inliner_shape_ok C /\ fmp_free_ctx C /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> SETFMP) (fn_insts fn))
    (reachable_ctx C).ctx_functions ==> pre_fmp_opcode inst.inst_opcode
Proof
  strip_tac >>
  `ctx_wf C /\ EVERY wf_function C.ctx_functions` by
    metis_tac[inliner_shape_ctx_wf, inliner_shape_context_functions] >>
  drule guarded_frame_reachable_plain >> strip_tac >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  `inst.inst_opcode <> SETFMP` by metis_tac[raw_prefix_no_setfmp] >>
  metis_tac[inl_guarded_active_pre_fmp]
QED

(* Save each caller's bounds at call time. On return the allocator fields
   of that caller are restored; the callee's provenance is discarded. *)
Theorem guarded_frame_reachable_memory_bounds[local]:
  !vs C stk PG G tn fn inst s.
    guarded_frame_reachable vs C stk PG G tn fn inst s ==>
    inliner_shape_ok C /\
    EVERY (\fn. EVERY (\inst. inst.inst_opcode <> SETFMP) (fn_insts fn))
      (reachable_ctx C).ctx_functions /\
    fmp_free_ctx C /\ vs.vs_allocas = FEMPTY /\ vs.vs_fmp = vs.vs_initial_fmp ==>
    guarded_memory_frame vs.vs_alloca_next PG G s /\
    EVERY (\f. guarded_memory_frame vs.vs_alloca_next
                       f.cf_params f.cf_prov f.cf_state) stk
Proof
  ho_match_mp_tac guarded_frame_reachable_strongind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> strip_tac >>
      drule enters_block_allocation_frame >> drule enters_block_initial_fmp >>
      drule fmp_enters_block_frontier >>
      simp[guarded_memory_frame_def] >> metis_tac[alloca_inv_empty])
  >- suspend "next"
  >- suspend "block"
  >- suspend "call"
  >> suspend "ret"
QED

Resume guarded_frame_reachable_memory_bounds[next]:
  rpt gen_tac >> strip_tac >> strip_tac >> fs[] >>
  `pre_fmp_opcode inst.inst_opcode` by metis_tac[guarded_memory_active_pre_fmp] >>
  drule_all guarded_memory_advance >> strip_tac >>
  fs[guarded_memory_frame_def] >> simp[GSYM prov_sites_def] >>
  Cases_on `inst.inst_opcode = ALLOCA`
  >- (simp[step_prov_def] >> irule prov_sites_set >> simp[prov_sites_def] >>
      rpt strip_tac >> metis_tac[guarded_memory_out]) >>
  irule fmp_sites_step >> simp[prov_sites_def, param_sites_def] >>
  fs[EVERY_MEM] >> rpt strip_tac >> metis_tac[guarded_memory_out]
QED

Resume guarded_frame_reachable_memory_bounds[block]:
  rpt gen_tac >> strip_tac >> strip_tac >> fs[] >>
  `pre_fmp_opcode inst.inst_opcode` by metis_tac[guarded_memory_active_pre_fmp] >>
  `inst.inst_opcode <> INVOKE` by metis_tac[venomExecProofsTheory.is_terminator_not_invoke] >>
  drule_all guarded_memory_advance >> strip_tac >>
  drule enters_block_allocation_frame >> drule enters_block_initial_fmp >>
  drule fmp_enters_block_frontier >> rpt strip_tac >>
  `guarded_memory_frame vs.vs_alloca_next PG G s''` by
    metis_tac[guarded_memory_same_fields] >>
  fs[guarded_memory_frame_def] >> simp[GSYM prov_sites_def] >>
  irule prov_sites_entry >> simp[prov_sites_def] >> first_assum ACCEPT_TAC
QED

Resume guarded_frame_reachable_memory_bounds[call]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  drule setup_callee_allocation_frame >>
  drule setup_callee_initial_fmp >> drule setup_callee_frame >>
  drule enters_block_allocation_frame >> drule enters_block_initial_fmp >>
  drule fmp_enters_block_frontier >> rpt strip_tac >>
  fs[guarded_memory_frame_def] >> simp[EVERY_MAP, combinTheory.o_DEF, alloca_inv_empty] >>
  fs[EVERY_MEM, GSYM prov_sites_def] >> rpt strip_tac >>
  irule guarded_memory_site_mono >> qexists `s` >>
  simp[] >> drule_all prov_sites_op >> simp[]
QED

Resume guarded_frame_reachable_memory_bounds[ret]:
  rpt gen_tac >> strip_tac >> strip_tac >> fs[] >>
  `pre_fmp_opcode inst.inst_opcode` by metis_tac[guarded_memory_active_pre_fmp] >>
  drule_all guarded_memory_return_fields >> strip_tac >> simp[] >>
  `guarded_memory_frame vs.vs_alloca_next f.cf_params f.cf_prov s'` by
    metis_tac[guarded_memory_same_fields] >>
  fs[guarded_memory_frame_def] >> simp[GSYM prov_sites_def] >>
  irule prov_sites_restrict >> simp[prov_sites_def] >> first_assum ACCEPT_TAC
QED

Finalise guarded_frame_reachable_memory_bounds[local]

Theorem guarded_memory_dynamic_prov:
  guarded_frame_reachable vs C stk PG G tn fn inst s /\
  o1_run_state_ok vs /\ inliner_shape_ok C /\ fmp_free_ctx C /\
  EVERY (\fn. EVERY (\inst. inst.inst_opcode <> SETFMP) (fn_insts fn))
    (reachable_ctx C).ctx_functions /\
  ctx_has_dalloca C /\
  FLOOKUP G v = SOME (b,z) ==> b + z <= w2n s.vs_fmp
Proof
  strip_tac >>
  `vs.vs_allocas = FEMPTY /\ vs.vs_fmp = vs.vs_initial_fmp` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `guarded_memory_frame vs.vs_alloca_next PG G s` by
    metis_tac[guarded_frame_reachable_memory_bounds] >>
  `inl_guarded_cache 0 vs C s` by
    (drule inl_guarded_prefix_cache >> simp[]) >>
  `s.vs_initial_fmp = vs.vs_initial_fmp` by
    metis_tac[guarded_frame_reachable_plain, ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp] >>
  `guarded_memory_site s (b,z)` by (fs[guarded_memory_frame_def] >> metis_tac[]) >>
  gs[guarded_memory_frame_def, guarded_memory_site_def, inl_guarded_cache_def] >> decide_tac
QED

Theorem guarded_decode_stop_memory:
  active_inst fn inst s /\ cut_safe_decode_stop G tn fn s ==>
  inst_mem_below_frontiers inst s \/ cut_safe_decode_read_at fn inst s
Proof
  strip_tac >>
  `decode_stop G tn fn s` by fs[cut_safe_decode_stop_def] >>
  Cases_on `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]`
  >- (disj2_tac >> rewrite_tac[cut_safe_decode_read_at_def] >> conj_tac
      >- (fs[decode_stop_def, in_decode_abort_prefix_def, decode_read_at_def,
             active_inst_def, get_instruction_def] >>
          metis_tac[optionTheory.SOME_11]) >>
      rpt strip_tac >> fs[cut_safe_decode_stop_def] >>
      first_x_assum (drule_all_then strip_assume_tac) >> fs[LET_THM]) >>
  `pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT` by
    (mp_tac (Q.INST [`G` |-> `G`, `tn` |-> `tn`, `fn` |-> `fn`,
                     `inst` |-> `inst`, `s` |-> `s`] decode_frame_window) >>
     simp[]) >>
  fs[pure_decode_opcode_def, operand_only_opcode_def,
     inst_mem_below_frontiers_def, source_memory_read_ranges_def,
     codegenRelTheory.source_memory_write_ranges_def]
QED

Theorem guarded_site_frame_memory_ok:
  o1_run_state_ok vs /\ inliner_shape_ok C /\ fmp_free_ctx C /\
  EVERY (\fn. EVERY (\inst. inst.inst_opcode <> SETFMP) (fn_insts fn))
    (reachable_ctx C).ctx_functions /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\ inliner_guarded_access lo C vs /\
  guarded_frame_reachable vs C stk PG G tn fn inst s ==>
  s.vs_alloca_next < dimword (:256) /\
  w2n s.vs_initial_fmp <= w2n s.vs_fmp /\
  (inliner_checked_reachable vs C stk PG G tn fn inst s /\
   inliner_headroom_at C s /\ ~cut_safe_decode_stop G tn fn s ==>
   inst_mem_below_frontiers inst s \/ in_revert_forward fn s)
Proof
  strip_tac >>
  `guarded_memory_frame vs.vs_alloca_next PG G s` by
    (drule guarded_frame_reachable_memory_bounds >>
     fs[o1_run_state_ok_def, o1_initial_state_ok_def]) >>
  fs[guarded_memory_frame_def] >> rpt strip_tac >>
  `lo <= vs.vs_alloca_next /\ access_ok lo G fn inst s` by
    (drule_all_then strip_assume_tac inliner_guarded_frame_access >>
     fs[inliner_guarded_access_def]) >>
  irule guarded_memory_access_ranges >>
  `lo <= s.vs_alloca_next` by decide_tac >> metis_tac[]
QED

(* A restore can drop the end of a dead allocation. Its base still fits:
   the window adds exactly one dynamic site, at the saved frontier. *)
Overload guarded_base_site[local] =
  ``\s lim (b,z). b + z <= s.vs_alloca_next \/
       w2n s.vs_initial_fmp <= b /\ b <= lim``

Overload guarded_base_maps[local] =
  ``\s lim PG (G:string |-> num # num). prov_sites (guarded_base_site s lim) G /\
                 param_sites (guarded_base_site s lim) PG``

Overload guarded_restore_cursor[local] =
  ``\fn ob k mids cb r s.
    ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      if ob = cb then bb = ob /\ k < s.vs_inst_idx /\ s.vs_inst_idx <= r
      else (bb = ob /\ k < s.vs_inst_idx) \/ MEM bb mids \/
           (bb = cb /\ s.vs_inst_idx <= r)``

Overload guarded_window_bases[local] =
  ``\fn PG G s.
    !ob k mids cb r v. extend_restore_ok fn.fn_blocks ob k mids cb r /\
      (EL k ob.bb_instructions).inst_outputs = [v] /\
      guarded_restore_cursor fn ob k mids cb r s ==>
    ?w. lookup_var v s = SOME w /\ w2n s.vs_initial_fmp <= w2n w /\
        w2n w <= w2n s.vs_fmp /\ guarded_base_maps s (w2n w) PG G``

Triviality guarded_base_maps_mono:
  guarded_base_maps s lim PG G /\
  s.vs_alloca_next <= t.vs_alloca_next /\ s.vs_initial_fmp = t.vs_initial_fmp /\
  lim <= lim' ==> guarded_base_maps t lim' PG G
Proof
  simp[prov_sites_def, param_sites_def, pairTheory.FORALL_PROD] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  conj_tac >> rpt strip_tac >> res_tac >> metis_tac[LESS_EQ_TRANS]
QED

Triviality guarded_base_maps_step:
  guarded_base_maps s lim PG G /\
  inliner_allocation_fits vs C i s /\ step_inst fuel C i s = OK t /\
  i.inst_opcode <> INVOKE /\ alloca_inv t /\
  (i.inst_opcode = DALLOCA ==> w2n s.vs_initial_fmp <= w2n s.vs_fmp /\ w2n s.vs_fmp <= lim) ==>
  guarded_base_maps t lim PG (step_prov PG G i t)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `s.vs_alloca_next <= t.vs_alloca_next /\ t.vs_initial_fmp = s.vs_initial_fmp` by
    metis_tac[noninvoke_frontier_mono, step_inst_initial_fmp] >>
  mp_tac (Q.INST [`lim'` |-> `lim`]
    (SPEC_ALL guarded_base_maps_mono)) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_assum `t.vs_initial_fmp = s.vs_initial_fmp`
    (fn th => PURE_ONCE_REWRITE_TAC [th] >> RULE_ASSUM_TAC (PURE_REWRITE_RULE [th])) >>
  BETA_TAC >> reverse conj_tac >- simp[] >>
  Cases_on `i.inst_opcode = ALLOCA`
  >- (simp[step_prov_def] >> irule prov_sites_set >> simp[] >>
      Cases >> simp[out_prov_def] >> rpt strip_tac >>
      fs[alloca_inv_def, alloca_next_valid_def] >> metis_tac[]) >>
  irule fmp_sites_step >> simp[] >> strip_tac >>
  `dalloca_no_wrap i s` by fs[inliner_allocation_fits_def] >>
  `terminates (OK t)` by simp[passSimulationDefsTheory.terminates_def] >>
  drule_all fmp_dalloca_source >> strip_tac >>
  `step_inst_base i s = OK t` by metis_tac[step_inst_non_invoke] >>
  `out_prov PG G i t = SOME (w2n s.vs_fmp, venomLayout$ceil32 (w2n sz))` by
    (irule ld_dalloca_provenance >> simp[] >> metis_tac[]) >>
  fs[]
QED

Triviality guarded_base_restore_step:
  guarded_frame_reachable vs C stk PG G tn fn i s /\
  inliner_shape_ok C /\ fmp_free_ctx C /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  guarded_window_bases fn PG G s /\ i.inst_opcode = SETFMP /\
  step_inst fuel C i s = OK t ==>
  guarded_base_maps t (w2n t.vs_fmp) PG G
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_then strip_assume_tac guarded_frame_reachable_members >>
  drule guarded_frame_reachable_plain >> strip_tac >>
  `EVERY wf_function C.ctx_functions /\ ctx_wf C` by
    metis_tac[inliner_shape_ctx_wf, inliner_shape_context_functions] >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  drule_all raw_prefix_in_reachable_ctx >> strip_tac >>
  `inl_restore_discipline fn /\ ALL_DISTINCT (fn_labels fn) /\ pre_fmp_syntax_ok fn` by
    (fs[EVERY_MEM, wf_function_def, fmp_free_ctx_def] >> metis_tac[]) >>
  drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> strip_tac >>
  `MEM bb fn.fn_blocks /\ s.vs_inst_idx < LENGTH bb.bb_instructions /\
   EL s.vs_inst_idx bb.bb_instructions = i` by
    (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[lookup_block_MEM]) >>
  qpat_x_assum `inl_restore_discipline fn`
    (qspecl_then [`bb`, `s.vs_inst_idx`] mp_tac o PURE_REWRITE_RULE [inl_restore_discipline_def]) >>
  simp[] >> strip_tac >>
  `i.inst_operands = [Var v] /\ guarded_restore_cursor fn opening a mids bb s.vs_inst_idx s` by
    (mp_tac (BETA_RULE (Q.INST [`b0` |-> `opening`, `bk` |-> `bb`, `r` |-> `s.vs_inst_idx`]
      (SPEC_ALL lower_budget_extend_cursor_opcodes))) >> simp[]) >>
  `i.inst_outputs = []` by
    metis_tac[pre_fmp_syntax_ok_restore, active_inst_mem_fn_insts] >>
  `?w. lookup_var v s = SOME w /\ guarded_base_maps s (w2n w) PG G` by
    (qpat_assum `!ob k mids cb r v. _`
       (qspecl_then [`opening`, `a`, `mids`, `bb`, `s.vs_inst_idx`, `v`] mp_tac) >>
     simp[] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `i.inst_opcode <> INVOKE` by simp[] >>
  `step_inst_base i s = OK t` by metis_tac[step_inst_non_invoke] >>
  `t = s with vs_fmp := w` by
    (drule_all setfmp_var_execution >> disch_then (qspecl_then [`s`, `t`] mp_tac) >> simp[]) >>
  fs[prov_sites_def, param_sites_def, pairTheory.FORALL_PROD] >> first_assum ACCEPT_TAC
QED

Triviality guarded_base_maps_pc:
  guarded_base_maps (s with vs_inst_idx := k) lim PG G <=> guarded_base_maps s lim PG G
Proof
  simp[]
QED

Triviality guarded_window_bases_next:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  (pre_fmp_opcode i.inst_opcode \/ i.inst_opcode = SETFMP) /\
  inliner_allocation_fits vs C i s /\ step_inst fuel C i s = OK t /\
  u = t with vs_inst_idx := SUC s.vs_inst_idx /\
  alloca_inv t /\ w2n s.vs_initial_fmp <= w2n s.vs_fmp /\
  guarded_base_maps s (w2n s.vs_fmp) PG G /\ guarded_window_bases fn PG G s ==>
  guarded_window_bases fn PG (step_prov PG G i t) u
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (BETA_RULE (Q.INST [`b0` |-> `ob`, `a` |-> `k`, `bk` |-> `cb`,
      `u` |-> `t`, `t` |-> `u`, `ctx` |-> `C`] (SPEC_ALL lower_budget_extend_next_control))) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `t.vs_initial_fmp = s.vs_initial_fmp` by metis_tac[step_inst_initial_fmp] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks = SOME ob /\ s.vs_inst_idx = k`
  >- (`i.inst_opcode = DALLOCA /\ i.inst_outputs = [v]` by
        (mp_tac (BETA_RULE (Q.INST [`b0` |-> `ob`, `a` |-> `k`, `bk` |-> `cb`]
          (SPEC_ALL lower_budget_extend_cursor_opcodes))) >> simp[]) >>
      `dalloca_no_wrap i s` by fs[inliner_allocation_fits_def] >>
      `terminates (OK t)` by simp[passSimulationDefsTheory.terminates_def] >>
      drule_all fmp_dalloca_source >> strip_tac >>
      `w2n s.vs_fmp <= w2n t.vs_fmp` by
        metis_tac[guarded_pre_fmp_step, EVAL ``pre_fmp_opcode DALLOCA``] >>
      qexists_tac `s.vs_fmp` >>
      simp[guarded_base_maps_pc] >> conj_tac
      >- fs[lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
      mp_tac (Q.INST [`lim` |-> `w2n s.vs_fmp`] (SPEC_ALL guarded_base_maps_step)) >>
      simp[]) >>
  SUBGOAL_THEN ``guarded_restore_cursor fn ob k mids cb r s /\
    ~(lookup_block s.vs_current_bb fn.fn_blocks = SOME cb /\ s.vs_inst_idx = r)``
    (MAP_EVERY assume_tac o CONJUNCTS)
  >- metis_tac[] >>
  `i.inst_opcode <> DALLOCA /\ i.inst_opcode <> SETFMP /\ lookup_var v u = lookup_var v s` by
    (qpat_assum `!w. (EL k ob.bb_instructions).inst_outputs = [w] /\ _ ==> _`
       (qspec_then `v` mp_tac) >> impl_tac >- asm_rewrite_tac[] >> simp[]) >>
  `w2n s.vs_fmp <= w2n t.vs_fmp` by metis_tac[guarded_pre_fmp_step] >>
  qpat_x_assum `!ob k mids cb r v. _ ==> ?w. _`
    (qspecl_then [`ob`, `k`, `mids`, `cb`, `r`, `v`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qexists_tac `w` >> simp[guarded_base_maps_pc] >>
  mp_tac (Q.INST [`lim` |-> `w2n (w:256 word)`] (SPEC_ALL guarded_base_maps_step)) >>
  impl_tac >- (BETA_TAC >> asm_rewrite_tac[]) >> simp[]
QED

Triviality guarded_base_maps_entry:
  enters_block fn s t /\ guarded_base_maps s lim PG G ==>
  guarded_base_maps t lim PG (entry_prov fn s G)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule enters_block_allocation_frame >> strip_tac >>
  drule enters_block_initial_fmp >> strip_tac >>
  simp[] >> irule prov_sites_entry >> simp[]
QED

Triviality guarded_window_bases_block:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s /\
  is_terminator i.inst_opcode /\ step_inst fuel C i s = OK t /\
  inliner_allocation_fits vs C i s /\ ~t.vs_halted /\ enters_block fn t u /\
  guarded_window_bases fn PG G s ==>
  guarded_window_bases fn PG (entry_prov fn t G) u
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (BETA_RULE (Q.INST [`b0` |-> `ob`, `a` |-> `k`, `bk` |-> `cb`,
    `u` |-> `t`, `t` |-> `u`, `ctx` |-> `C`]
    (SPEC_ALL lower_budget_extend_block_control))) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  SUBGOAL_THEN ``guarded_restore_cursor fn ob k mids cb r s /\ u.vs_vars = t.vs_vars``
    (MAP_EVERY assume_tac o CONJUNCTS)
  >- metis_tac[] >>
  drule_all step_terminator_preserves_vars >> strip_tac >>
  qpat_x_assum `!ob k mids cb r v. _ ==> ?w. _`
    (qspecl_then [`ob`, `k`, `mids`, `cb`, `r`, `v`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  drule enters_block_initial_fmp >> strip_tac >>
  drule fmp_enters_block_frontier >> strip_tac >>
  `i.inst_opcode <> INVOKE /\ pre_fmp_opcode i.inst_opcode` by
    (drule_all step_inst_ok_terminator_jump >> strip_tac >> asm_rewrite_tac[pre_fmp_opcode_def] >> simp[]) >>
  `s.vs_alloca_next <= t.vs_alloca_next /\ t.vs_initial_fmp = s.vs_initial_fmp /\
   w2n s.vs_fmp <= w2n t.vs_fmp` by
    metis_tac[noninvoke_frontier_mono, step_inst_initial_fmp, guarded_pre_fmp_step] >>
  `lookup_var v u = SOME w` by fs[lookup_var_def] >>
  qexists_tac `w` >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- metis_tac[] >>
  conj_tac >- metis_tac[LESS_EQ_TRANS] >>
  irule guarded_base_maps_entry >> simp[] >>
  mp_tac (Q.INST [`lim` |-> `w2n (w:256 word)`, `lim'` |-> `w2n (w:256 word)`]
    (SPEC_ALL guarded_base_maps_mono)) >>
  simp[]
QED
Triviality guarded_window_bases_entry:
  ALL_DISTINCT (fn_labels fn) /\ fn_entry_label fn = SOME s.vs_current_bb /\
  enters_block fn s t ==> guarded_window_bases fn PG G t
Proof
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (BETA_RULE (Q.INST [`b0` |-> `ob`, `a` |-> `k`, `bk` |-> `cb`]
    (SPEC_ALL lower_budget_extend_entry_outside))) >> asm_rewrite_tac[]
QED

Triviality guarded_base_maps_fields:
  t.vs_initial_fmp = s.vs_initial_fmp /\ t.vs_fmp = s.vs_fmp /\
  t.vs_alloca_next = s.vs_alloca_next ==>
  (guarded_base_maps t (w2n t.vs_fmp) PG G <=>
   guarded_base_maps s (w2n s.vs_fmp) PG G)
Proof
  strip_tac >> simp[]
QED

Triviality guarded_base_advance:
  inliner_allocation_fits vs C i s /\ step_inst fuel C i s = OK t /\
  i.inst_opcode <> INVOKE /\ pre_fmp_opcode i.inst_opcode /\
  w2n s.vs_initial_fmp <= w2n s.vs_fmp /\ alloca_inv t /\
  guarded_base_maps s (w2n s.vs_fmp) PG G ==>
  guarded_base_maps t (w2n t.vs_fmp) PG (step_prov PG G i t)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `w2n s.vs_fmp <= w2n t.vs_fmp` by metis_tac[guarded_pre_fmp_step] >>
  irule guarded_base_maps_step >> rpt (goal_assum drule) >> simp[] >>
  mp_tac (Q.INST [`t` |-> `s`, `lim` |-> `w2n s.vs_fmp`,
                   `lim'` |-> `w2n t.vs_fmp`] (SPEC_ALL guarded_base_maps_mono)) >> simp[] >> metis_tac[]
QED

Triviality guarded_base_state_bounds:
  guarded_frame_reachable vs C stk PG G tn fn i s /\
  o1_run_state_ok vs /\ fmp_free_ctx C ==>
  alloca_inv s /\ w2n s.vs_initial_fmp <= w2n s.vs_fmp
Proof
  strip_tac >> fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  drule_all inl_guarded_prefix_fmp >> strip_tac >> simp[] >>
  drule inl_guarded_prefix_cache >> disch_then (qspec_then `0` mp_tac) >>
  simp[inl_guarded_cache_def]
QED

Triviality guarded_base_distinct:
  guarded_frame_reachable vs C stk PG G tn fn i s /\ inliner_shape_ok C ==>
  ALL_DISTINCT (fn_labels fn)
Proof
  strip_tac >> drule_then strip_assume_tac guarded_frame_reachable_members >>
  drule inliner_shape_context_functions >> fs[EVERY_MEM, wf_function_def] >>
  metis_tac[]
QED

Triviality guarded_frame_reachable_base_bounds:
  !vs C stk PG G tn fn inst s.
    guarded_frame_reachable vs C stk PG G tn fn inst s ==>
    o1_run_state_ok vs /\ inliner_shape_ok C /\ fmp_free_ctx C /\
    EVERY inl_restore_discipline (reachable_ctx C).ctx_functions ==>
    guarded_base_maps s (w2n s.vs_fmp) PG G /\
    guarded_window_bases fn PG G s /\
    EVERY (\f. guarded_base_maps f.cf_state (w2n f.cf_state.vs_fmp)
                       f.cf_params f.cf_prov) stk
Proof
  ho_match_mp_tac guarded_frame_reachable_strongind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> strip_tac >>
      SUBGOAL_THEN ``guarded_window_bases fn [] FEMPTY s`` assume_tac
      >- (mp_tac (BETA_RULE (Q.INST [`s` |-> `vs with
              <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>`,
              `t` |-> `s`, `PG` |-> `[]:(num # num) option list`,
              `G` |-> `FEMPTY:string |-> num # num`]
              (SPEC_ALL guarded_window_bases_entry))) >>
          impl_tac >- (simp[] >> imp_res_tac lookup_function_MEM >>
            drule inliner_shape_context_functions >> fs[EVERY_MEM, wf_function_def] >>
            metis_tac[]) >>
          disch_then ACCEPT_TAC) >>
      pop_assum mp_tac >> simp[prov_sites_def, param_sites_def])
  >- suspend "next"
  >- suspend "block"
  >- suspend "call"
  >> suspend "ret"
QED

Resume guarded_frame_reachable_base_bounds[next]:
  rpt gen_tac >> strip_tac >> strip_tac >> fs[] >>
  SUBGOAL_THEN ``pre_fmp_opcode inst.inst_opcode \/ inst.inst_opcode = SETFMP`` assume_tac
  >- metis_tac[inl_guarded_active_pre_fmp] >>
  `ALL_DISTINCT (fn_labels fn)` by metis_tac[guarded_base_distinct] >>
  `alloca_inv s /\ w2n s.vs_initial_fmp <= w2n s.vs_fmp` by
    metis_tac[guarded_base_state_bounds] >>
  `alloca_inv s'` by metis_tac[alloca_inv_step_inst] >>
  SUBGOAL_THEN ``guarded_window_bases fn PG (step_prov PG G inst s')
    (s' with vs_inst_idx := SUC s.vs_inst_idx)`` assume_tac
  >- (mp_tac (BETA_RULE (Q.INST [`i` |-> `inst`, `t` |-> `s'`,
         `u` |-> `s' with vs_inst_idx := SUC s.vs_inst_idx`]
       (SPEC_ALL guarded_window_bases_next))) >>
      impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  pop_assum mp_tac >> simp[guarded_base_maps_pc] >> disch_tac >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  Cases_on `inst.inst_opcode = SETFMP`
  >- (`MEM fn C.ctx_functions` by metis_tac[guarded_frame_reachable_members] >>
      `inst.inst_outputs = []` by
        (fs[fmp_free_ctx_def, EVERY_MEM] >>
         metis_tac[pre_fmp_syntax_ok_restore, active_inst_mem_fn_insts]) >>
      simp[step_prov_def, set_prov_def, DRESTRICT_UNIV] >>
      irule guarded_base_restore_step >> simp[] >> metis_tac[]) >>
  irule guarded_base_advance >> simp[] >> metis_tac[]
QED

Resume guarded_frame_reachable_base_bounds[block]:
  rpt gen_tac >> strip_tac >> strip_tac >> fs[] >>
  `ALL_DISTINCT (fn_labels fn)` by metis_tac[guarded_base_distinct] >>
  SUBGOAL_THEN ``guarded_window_bases fn PG (entry_prov fn s' G) s''`` assume_tac
  >- (mp_tac (BETA_RULE (Q.INST [`i` |-> `inst`, `t` |-> `s'`, `u` |-> `s''`]
       (SPEC_ALL guarded_window_bases_block))) >>
      impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  pop_assum mp_tac >> simp[] >> disch_tac >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  `inst.inst_opcode = JMP \/ inst.inst_opcode = JNZ \/ inst.inst_opcode = DJMP` by
    metis_tac[step_inst_ok_terminator_jump] >>
  `inst.inst_opcode <> INVOKE /\ pre_fmp_opcode inst.inst_opcode` by
    (pop_assum strip_assume_tac >> simp[pre_fmp_opcode_def]) >>
  `s.vs_alloca_next <= s'.vs_alloca_next /\ s'.vs_initial_fmp = s.vs_initial_fmp /\
    w2n s.vs_fmp <= w2n s'.vs_fmp` by
    metis_tac[noninvoke_frontier_mono, step_inst_initial_fmp, guarded_pre_fmp_step] >>
  drule fmp_enters_block_frontier >> strip_tac >> simp[] >>
  irule guarded_base_maps_entry >> simp[] >>
  mp_tac (Q.INST [`t` |-> `s'`, `lim` |-> `w2n s.vs_fmp`,
                   `lim'` |-> `w2n s'.vs_fmp`] (SPEC_ALL guarded_base_maps_mono)) >> simp[]
QED

Resume guarded_frame_reachable_base_bounds[call]:
  rpt gen_tac >> strip_tac >> strip_tac >> fs[] >>
  drule setup_callee_allocation_frame >> drule setup_callee_initial_fmp >>
  drule setup_callee_frame >> drule enters_block_allocation_frame >>
  drule enters_block_initial_fmp >> drule fmp_enters_block_frontier >>
  ntac 6 (disch_then (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `ALL_DISTINCT (fn_labels fn')` by
    (imp_res_tac lookup_function_MEM >>
     drule inliner_shape_context_functions >> fs[EVERY_MEM, wf_function_def] >>
     metis_tac[]) >>
  `fn_entry_label fn' = SOME cs.vs_current_bb` by
    metis_tac[setup_enters_block_entry, enters_block_current_bb] >>
  simp[prov_sites_def, param_sites_def, EVERY_MAP, EVERY_MEM] >>
  rpt strip_tac
  >- (fs[MEM_MAP] >> rename1 `SOME site = op_prov G arg` >>
      mp_tac (BETA_RULE (Q.INST [`P` |-> `guarded_base_site s (w2n s.vs_fmp)`, `op` |-> `arg`]
        (SPEC_ALL prov_sites_op))) >> simp[]) >>
  mp_tac (BETA_RULE (Q.INST [`b0` |-> `ob`, `a` |-> `k`, `bk` |-> `cb`,
             `fn` |-> `fn'`, `s` |-> `cs`, `t` |-> `s''`]
        (SPEC_ALL lower_budget_extend_entry_outside))) >>
  asm_rewrite_tac[] >> disch_then (mp_tac o NOT_ELIM) >>
  impl_tac >- (qexists_tac `bb` >> Cases_on `ob = cb` >> fs[]) >> simp[]
QED

Resume guarded_frame_reachable_base_bounds[ret]:
  rpt gen_tac >> strip_tac >> strip_tac >> fs[] >>
  rename1 `step_inst fuel C rinst s = IntRet ret s_end` >>
  SUBGOAL_THEN ``pre_fmp_opcode rinst.inst_opcode \/ rinst.inst_opcode = SETFMP`` assume_tac
  >- metis_tac[inl_guarded_active_pre_fmp] >>
  `pre_fmp_opcode rinst.inst_opcode` by
    (drule step_inst_IntRet_opcode >>
     simp[callLayoutDefsTheory.is_raw_return_opcode_def] >> strip_tac >> fs[]) >>
  drule_all guarded_memory_return_fields >> strip_tac >>
  simp[guarded_base_maps_pc] >> conj_tac
  >- (`guarded_base_maps s' (w2n s'.vs_fmp) f.cf_params f.cf_prov` by
        metis_tac[guarded_base_maps_fields] >>
      irule prov_sites_restrict >> simp[]) >>
  drule return_binding_current_bb >> strip_tac >>
  drule guarded_frame_reachable_plain >>
  disch_then (strip_assume_tac o MATCH_MP frame_alias_reachable_invariant) >>
  fs[] >>
  `ALL_DISTINCT (fn_labels f.cf_fn)` by
    (drule inliner_shape_context_functions >> fs[EVERY_MEM, wf_function_def] >> metis_tac[]) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (BETA_RULE (Q.INST [`b0` |-> `ob`, `a` |-> `k`, `bk` |-> `cb`,
        `fn` |-> `f.cf_fn`, `call_inst` |-> `f.cf_inst`, `s` |-> `f.cf_state`,
        `t` |-> `s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx`]
    (SPEC_ALL lower_budget_extend_call_resume_outside))) >>
  impl_tac >- simp[] >>
  qpat_x_assum `?bb. lookup_block f.cf_state.vs_current_bb f.cf_fn.fn_blocks = SOME bb /\ _`
    (qx_choose_then `cursor` strip_assume_tac) >>
  disch_then (mp_tac o NOT_ELIM) >>
  impl_tac >- (qexists_tac `cursor` >> Cases_on `ob = cb` >> fs[]) >> simp[]
QED

Finalise guarded_frame_reachable_base_bounds

Theorem guarded_memory_dynamic_base:
  guarded_frame_reachable vs C stk PG G tn fn inst s /\
  o1_run_state_ok vs /\ inliner_shape_ok C /\ fmp_free_ctx C /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\ ctx_has_dalloca C /\
  FLOOKUP G v = SOME (b,z) ==> b <= w2n s.vs_fmp
Proof
  strip_tac >>
  `guarded_base_maps s (w2n s.vs_fmp) PG G` by
    metis_tac[guarded_frame_reachable_base_bounds] >>
  `inl_guarded_cache 0 vs C s` by
    (drule inl_guarded_prefix_cache >>
     fs[o1_run_state_ok_def, o1_initial_state_ok_def]) >>
  `s.vs_initial_fmp = vs.vs_initial_fmp /\ w2n vs.vs_initial_fmp <= w2n s.vs_fmp` by
    (drule inl_guarded_prefix_fmp >>
     fs[o1_run_state_ok_def, o1_initial_state_ok_def]) >>
  qpat_x_assum `prov_sites _ G`
     (mp_tac o REWRITE_RULE[prov_sites_def]) >>
  disch_then (qspecl_then [`v`, `(b,z)`] mp_tac) >>
  fs[inl_guarded_cache_def] >> strip_tac >> simp[] >>
  `s.vs_alloca_next <= w2n vs.vs_initial_fmp` by metis_tac[] >>
  decide_tac
QED
