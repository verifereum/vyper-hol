Theory functionInlinerSiteGuardedMemory
Ancestors
  functionInlinerSiteGuard functionInlinerSiteAccessAllocation functionInlinerSiteShape
  frameActivationSeparation ctxLookupAgreeHelpers
  frameAllocationOwnership fmpStageReclaimSound
  allocaBudgetProps allocaFrontierBound venomMemProps venomMemDefs
  fmpStageDallocaInput lowerDloadLifetime rawReachableFmp
  taintAgree venomRetProps o1FrameLockstep
  o1PassContract contextCodegenRel venomExecProofs venomExecSemantics
  venomState venomInst unitTransformDefs ptrDiscipline words arithmetic list
  functionInlinerContract functionInlinerRestoreContract loweringCallBudgetHistory
  pointerConfinedDefs relation decodeStopReach decodeAbortDefs finite_map pred_set

(* Bounds of an entire provenance site, not just of the word held by a
   variable. Parameters may name sites allocated in a suspended caller. *)
Definition guarded_memory_site_def:
  guarded_memory_site s (b,z) <=>
    b + z <= s.vs_alloca_next \/
    w2n s.vs_initial_fmp <= b /\ b + z <= w2n s.vs_fmp
End

Definition inl_restore_stale_at_def:
  inl_restore_stale_at fn s w <=>
    ?opening a mids closing r v.
      extend_restore_ok fn.fn_blocks opening a mids closing r /\
      (EL a opening.bb_instructions).inst_outputs = [v] /\
      w IN pointer_derived_vars fn {v} /\
      RTC (inl_restore_unwritten_edge fn w)
        (closing.bb_label,SUC r) (s.vs_current_bb,s.vs_inst_idx)
End

Definition guarded_memory_frame_def:
  guarded_memory_frame floor PG G fn s <=>
    floor <= s.vs_alloca_next /\ s.vs_alloca_next < dimword (:256) /\
    w2n s.vs_initial_fmp <= w2n s.vs_fmp /\ alloca_inv s /\
    (!v site. FLOOKUP G v = SOME site ==>
       guarded_memory_site s (if inl_restore_stale_at fn s v then (FST site,0) else site)) /\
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

Theorem guarded_memory_access_ranges[local]:
  access_ok lo G fn inst s /\ lo <= s.vs_alloca_next /\
  (!v site. MEM (Var v) inst.inst_operands /\ FLOOKUP G v = SOME site ==>
     guarded_memory_site s site) ==>
  inst_mem_below_frontiers inst s \/ in_revert_forward fn s
Proof
  strip_tac >> Cases_on `in_revert_forward fn s`
  >- simp[] >>
  `!off len. len = 0 \/ off + len <= lo \/
     (?v b z. FLOOKUP G v = SOME (b,z) /\
              b <= off /\ off + len <= b + z) ==>
     len = 0 \/ guarded_memory_site s (off,len)` by
    (rpt strip_tac >> gs[guarded_memory_site_def] >>
     first_x_assum drule >> simp[guarded_memory_site_def] >> decide_tac) >>
  simp[inst_mem_below_frontiers_def, EVERY_MEM, pairTheory.FORALL_PROD,
       guarded_memory_site_def] >>
  fs[access_ok_def, guarded_memory_site_def] >> conj_tac >>
  (rpt gen_tac >> strip_tac >> rename1 `MEM (off,len) _` >>
   Cases_on `len = 0` >> simp[] >>
   Cases_on `off + len <= lo`
   >- (simp[guarded_memory_site_def] >> decide_tac) >>
   `lo < len + off` by decide_tac >> metis_tac[])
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
  guarded_memory_frame floor PG G fn s /\
  inst.inst_opcode <> INVOKE /\ pre_fmp_opcode inst.inst_opcode /\
  inliner_allocation_fits vs C inst s /\ step_inst fuel C inst s = OK t /\
  (!v. inl_restore_stale_at fn t v <=> inl_restore_stale_at fn s v) ==>
  guarded_memory_frame floor PG G fn t /\ w2n t.vs_initial_fmp <= w2n s.vs_fmp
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
  t.vs_initial_fmp = s.vs_initial_fmp /\ t.vs_fmp = s.vs_fmp /\
  (!v. inl_restore_stale_at fn t v <=> inl_restore_stale_at fn s v) ==>
  (guarded_memory_frame floor PG G fn t <=> guarded_memory_frame floor PG G fn s)
Proof
  strip_tac >>
  `guarded_memory_site t = guarded_memory_site s` by
    (simp[FUN_EQ_THM, pairTheory.FORALL_PROD, guarded_memory_site_def]) >>
  simp[guarded_memory_frame_def, alloca_inv_def, alloca_next_valid_def,
       allocas_non_overlapping_def]
QED

Theorem guarded_memory_idx[local,simp]:
  (!v. inl_restore_stale_at fn (s with vs_inst_idx := k) v <=>
       inl_restore_stale_at fn s v) ==>
  (guarded_memory_frame floor PG G fn (s with vs_inst_idx := k) <=>
  guarded_memory_frame floor PG G fn s)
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
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions ==>
  pre_fmp_opcode inst.inst_opcode \/ inst.inst_opcode = SETFMP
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
    EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
    fmp_free_ctx C /\ vs.vs_allocas = FEMPTY /\ vs.vs_fmp = vs.vs_initial_fmp ==>
    guarded_memory_frame vs.vs_alloca_next PG G fn s /\
    EVERY (\f. guarded_memory_frame vs.vs_alloca_next
                       f.cf_params f.cf_prov f.cf_fn f.cf_state) stk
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
  `guarded_memory_frame vs.vs_alloca_next PG G fn s''` by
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
  `guarded_memory_frame vs.vs_alloca_next f.cf_params f.cf_prov f.cf_fn s'` by
    metis_tac[guarded_memory_same_fields] >>
  fs[guarded_memory_frame_def] >> simp[GSYM prov_sites_def] >>
  irule prov_sites_restrict >> simp[prov_sites_def] >> first_assum ACCEPT_TAC
QED

Finalise guarded_frame_reachable_memory_bounds[local]

Theorem guarded_memory_dynamic_prov:
  guarded_frame_reachable vs C stk PG G tn fn inst s /\
  o1_run_state_ok vs /\ inliner_shape_ok C /\ fmp_free_ctx C /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  ctx_has_dalloca C /\
  FLOOKUP G v = SOME (b,0) ==> b <= w2n s.vs_fmp
Proof
  strip_tac >>
  `vs.vs_allocas = FEMPTY /\ vs.vs_fmp = vs.vs_initial_fmp` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `guarded_memory_frame vs.vs_alloca_next PG G fn s` by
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
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\ inliner_guarded_access lo C vs /\
  guarded_frame_reachable vs C stk PG G tn fn inst s ==>
  s.vs_alloca_next < dimword (:256) /\
  w2n s.vs_initial_fmp <= w2n s.vs_fmp /\
  (inliner_checked_reachable vs C stk PG G tn fn inst s /\
   inliner_headroom_at C s /\ ~cut_safe_decode_stop G tn fn s ==>
   inst_mem_below_frontiers inst s \/ in_revert_forward fn s)
Proof
  strip_tac >>
  `guarded_memory_frame vs.vs_alloca_next PG G fn s` by
    (drule guarded_frame_reachable_memory_bounds >>
     fs[o1_run_state_ok_def, o1_initial_state_ok_def]) >>
  fs[guarded_memory_frame_def] >> rpt strip_tac >>
  `lo <= vs.vs_alloca_next /\ access_ok lo G fn inst s` by
    (drule_all_then strip_assume_tac inliner_guarded_frame_access >>
     fs[inliner_guarded_access_def]) >>
  irule guarded_memory_access_ranges >>
  `lo <= s.vs_alloca_next` by decide_tac >> metis_tac[]
QED
