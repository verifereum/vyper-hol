Theory functionInlinerSiteAccessAllocation
Ancestors
  functionInlinerSiteGuard functionInlinerSiteAccessShape o1PassContract
  frameActivationSeparation frameAllocationEffects rawReachableFmp fmpStageReclaimSound
  ptrDisciplineEmptyTaint runtimeProvenanceSources ctxLookupAgreeHelpers
  venomExecSemantics venomExecProofs venomMemProps venomInstProofs1
  unitTransformDefs allocaCacheProps vyperCompiler finite_map list words arithmetic
  ptrDiscipline localPtrsProps venomMemDefs venomInst venomState venomLayout contextCodegenRel

(* A pop restores the caller's frontier as well as its cache, so both
   bounds must hold in suspended frames too. *)
Definition inl_guarded_cache_def:
  inl_guarded_cache lo vs C s <=>
    lo <= s.vs_alloca_next /\ s.vs_alloca_next < dimword (:256) /\
    (ctx_has_dalloca C ==> s.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
    allocas_from lo s /\ alloca_inv s
End

Theorem inl_guarded_cache_fields[local]:
  t.vs_allocas = s.vs_allocas /\ t.vs_alloca_next = s.vs_alloca_next /\
  inl_guarded_cache lo vs C s ==> inl_guarded_cache lo vs C t
Proof
  rw[inl_guarded_cache_def, allocas_from_def] >> metis_tac[alloca_inv_fields]
QED

Theorem inl_guarded_cache_idx[local,simp]:
  inl_guarded_cache lo vs C (s with vs_inst_idx := k) <=>
  inl_guarded_cache lo vs C s
Proof
  simp[inl_guarded_cache_def, allocas_from_def, alloca_inv_def,
       alloca_next_valid_def, allocas_non_overlapping_def]
QED

Theorem inl_guarded_cache_enter[local]:
  enters_block fn s t /\ inl_guarded_cache lo vs C s ==>
  inl_guarded_cache lo vs C t
Proof
  metis_tac[inl_guarded_cache_fields, enters_block_allocation_frame]
QED

Theorem inl_guarded_cache_empty[local]:
  s.vs_allocas = FEMPTY /\ lo <= s.vs_alloca_next /\
  s.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> s.vs_alloca_next <= w2n vs.vs_initial_fmp) ==>
  inl_guarded_cache lo vs C s
Proof
  simp[inl_guarded_cache_def, allocas_from_def, alloca_inv_empty]
QED

Theorem inl_guarded_cache_step[local]:
  step_inst fuel C i s = OK t /\ i.inst_opcode <> INVOKE /\
  inliner_allocation_fits vs C i s /\ inl_guarded_cache lo vs C s ==>
  inl_guarded_cache lo vs C t
Proof
  strip_tac >> fs[inl_guarded_cache_def] >>
  `allocas_from lo t` by metis_tac[allocas_from_step] >>
  `alloca_inv t` by metis_tac[alloca_inv_step_inst] >>
  `s.vs_alloca_next <= t.vs_alloca_next` by metis_tac[noninvoke_frontier_mono] >>
  `lo <= t.vs_alloca_next` by decide_tac >>
  simp[] >> fs[step_inst_non_invoke] >> Cases_on `i.inst_opcode = ALLOCA`
  >- (drule_all_then strip_assume_tac alloca_success_literal >>
      gvs[step_inst_base_opcode_eqs, exec_alloca_def, eval_operand_def,
          update_var_def, alloca_size_def, AllCaseEqs(), inliner_allocation_fits_def]) >>
  `t.vs_alloca_next = s.vs_alloca_next` by
    metis_tac[step_inst_base_preserves_alloca_next] >> simp[]
QED

Theorem inl_guarded_prefix_cache[local]:
  !vs C stk PG G tn fn i s.
    guarded_frame_reachable vs C stk PG G tn fn i s ==>
    !lo. vs.vs_allocas = FEMPTY /\ lo <= vs.vs_alloca_next ==>
    inl_guarded_cache lo vs C s /\ EVERY (\f. inl_guarded_cache lo vs C f.cf_state) stk
Proof
  ho_match_mp_tac guarded_frame_reachable_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >> res_tac >> simp[]
  >- (irule inl_guarded_cache_enter >> goal_assum (drule_at Any) >>
      irule inl_guarded_cache_empty >> simp[])
  >- metis_tac[inl_guarded_cache_step]
  >- metis_tac[inl_guarded_cache_enter, inl_guarded_cache_step, is_terminator_not_invoke]
  >- (drule setup_callee_allocation_frame >> strip_tac >>
      `inl_guarded_cache lo vs C cs` by
        (irule inl_guarded_cache_empty >> fs[inl_guarded_cache_def]) >>
      metis_tac[inl_guarded_cache_enter]) >>
  drule return_bind_allocation_frame >> fs[] >>
  metis_tac[inl_guarded_cache_fields]
QED

Theorem inl_guarded_active_pre_fmp[local]:
  guarded_frame_reachable vs C stk PG G tn fn i s /\ fmp_free_ctx C ==>
  pre_fmp_opcode i.inst_opcode
Proof
  strip_tac >> drule_then strip_assume_tac guarded_frame_reachable_members >>
  imp_res_tac allocaFrontierBoundTheory.active_inst_mem_fn_insts >>
  fs[fmp_free_ctx_def, pre_fmp_ops_def, EVERY_MEM] >> res_tac
QED

Theorem inl_guarded_step_fmp[local]:
  step_inst fuel C i s = OK t /\ i.inst_opcode <> INVOKE /\
  inliner_allocation_fits vs C i s /\ pre_fmp_opcode i.inst_opcode ==>
  w2n s.vs_fmp <= w2n t.vs_fmp
Proof
  strip_tac >> Cases_on `i.inst_opcode = DALLOCA`
  >- (gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs(),
          inliner_allocation_fits_def, dalloca_no_wrap_def, update_var_def] >>
      rename1 `eval_operand _ s = SOME sz` >>
      `venomLayout$ceil32 (w2n sz) < dimword (:256)` by decide_tac >>
      simp[word_add_def, w2n_n2w, ADD_COMM]) >>
  Cases_on `i.inst_opcode = ALLOCA`
  >- (gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs()] >>
      drule exec_alloca_preserves_fmp >> simp[]) >>
  `allocation_free_opcode i.inst_opcode` by
    fs[allocation_free_opcode_def, pre_fmp_opcode_def] >>
  drule_all allocation_free_step_fmp_ok >> simp[]
QED

Theorem inl_guarded_prefix_fmp[local]:
  !vs C stk PG G tn fn i s.
    guarded_frame_reachable vs C stk PG G tn fn i s ==>
    fmp_free_ctx C /\ vs.vs_fmp = vs.vs_initial_fmp ==>
    s.vs_initial_fmp = vs.vs_initial_fmp /\ w2n vs.vs_initial_fmp <= w2n s.vs_fmp /\
    EVERY (\f. f.cf_state.vs_initial_fmp = vs.vs_initial_fmp /\
                w2n vs.vs_initial_fmp <= w2n f.cf_state.vs_fmp) stk
Proof
  ho_match_mp_tac guarded_frame_reachable_strongind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> strip_tac >> res_tac >> simp[]
  >- (drule fmp_enters_block_frontier >> drule enters_block_initial_fmp >> simp[])
  >- (drule_all inl_guarded_active_pre_fmp >> strip_tac >>
      drule_all inl_guarded_step_fmp >> strip_tac >>
      drule step_inst_initial_fmp >> simp[] >> decide_tac)
  >- (`i.inst_opcode <> INVOKE` by metis_tac[is_terminator_not_invoke] >>
      drule_all inl_guarded_active_pre_fmp >> strip_tac >>
      drule_all inl_guarded_step_fmp >> strip_tac >>
      drule step_inst_initial_fmp >> strip_tac >>
      drule fmp_enters_block_frontier >> drule enters_block_initial_fmp >> simp[] >> decide_tac)
  >- (drule fmp_enters_block_frontier >> drule enters_block_initial_fmp >>
      drule setup_callee_frame >> drule setup_callee_initial_fmp >> simp[]) >>
  drule_all inl_guarded_active_pre_fmp >> strip_tac >>
  `ret.iret_adopt_fmp = NONE` by
    (fs[pre_fmp_opcode_def] >> metis_tac[CONJUNCT1 run_defs_no_adopt_fmp]) >>
  fs[adopt_return_fmp_def] >>
  drule bind_outputs_initial_fmp >> drule bind_outputs_allocation_frame >> simp[]
QED

Theorem inl_guarded_prefix_allocas:
  guarded_frame_reachable vs C stk PG G tn fn i s /\
  o1_run_state_ok vs /\ fmp_free_ctx C /\ lo <= vs.vs_alloca_next ==>
  allocas_from lo s /\ (ctx_has_dalloca C ==> allocas_below_fmp s)
Proof
  strip_tac >> fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  drule inl_guarded_prefix_cache >> disch_then (qspec_then `lo` mp_tac) >>
  simp[inl_guarded_cache_def] >> strip_tac >>
  drule_all inl_guarded_prefix_fmp >> strip_tac >>
  simp[allocas_below_fmp_def] >> rpt strip_tac >>
  fs[alloca_inv_def, alloca_next_valid_def] >>
  res_tac >> decide_tac
QED

Definition inl_prov_bound_def:
  inl_prov_bound G <=> !v b z. FLOOKUP G v = SOME (b,z) ==> b + z < dimword (:256)
End

Definition inl_param_bound_def:
  inl_param_bound PG <=> !b z. MEM (SOME (b,z)) PG ==> b + z < dimword (:256)
End

Theorem inl_op_prov_bound[local]:
  inl_prov_bound G /\ op_prov G op = SOME (b,z) ==> b + z < dimword (:256)
Proof
  Cases_on `op` >> simp[op_prov_def, inl_prov_bound_def] >> metis_tac[]
QED

Theorem inl_entry_prov_bound[local]:
  inl_prov_bound G ==> inl_prov_bound (entry_prov fn s G)
Proof
  strip_tac >> simp[entry_prov_def] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >>
  simp[inl_prov_bound_def] >> rpt strip_tac >>
  drule phis_prov_source >> strip_tac
  >- (fs[inl_prov_bound_def] >> res_tac) >>
  metis_tac[inl_op_prov_bound]
QED

Theorem inl_out_prov_bound[local]:
  inl_prov_bound G /\ inl_param_bound PG /\ inl_guarded_cache lo vs C s /\
  out_prov PG G i s = SOME (b,z) ==> b + z < dimword (:256)
Proof
  strip_tac >> Cases_on `i.inst_opcode = ALLOCA`
  >- (fs[out_prov_def, inl_guarded_cache_def, alloca_inv_def, alloca_next_valid_def] >>
      res_tac >> decide_tac) >>
  Cases_on `i.inst_opcode = DALLOCA`
  >- (gvs[out_prov_def, AllCaseEqs()] >>
      rename1 `lookup_var _ s = SOME a` >>
      `w2n (a:256 word) < dimword (:256)` by irule w2n_lt >>
      `w2n s.vs_fmp < dimword (:256)` by irule w2n_lt >> decide_tac) >>
  Cases_on `i.inst_opcode = PARAM`
  >- (gvs[out_prov_def, AllCaseEqs(), inl_param_bound_def] >>
      metis_tac[EL_MEM]) >>
  gvs[out_prov_def, AllCaseEqs()] >>
  imp_res_tac first_prov_origin >> fs[inl_prov_bound_def] >> res_tac
QED

Theorem inl_step_prov_bound[local]:
  inl_prov_bound G /\ inl_param_bound PG /\ inl_guarded_cache lo vs C s ==>
  inl_prov_bound (step_prov PG G i s)
Proof
  strip_tac >> simp[step_prov_def, inl_prov_bound_def] >> rpt strip_tac >>
  drule set_prov_source >> strip_tac
  >- (fs[inl_prov_bound_def] >> res_tac) >>
  metis_tac[inl_out_prov_bound]
QED

Theorem inl_guarded_prefix_prov_bound[local]:
  !vs C stk PG G tn fn i s.
    guarded_frame_reachable vs C stk PG G tn fn i s ==>
    vs.vs_allocas = FEMPTY ==>
    inl_prov_bound G /\ inl_param_bound PG /\
    EVERY (\f. inl_prov_bound f.cf_prov /\ inl_param_bound f.cf_params) stk
Proof
  ho_match_mp_tac guarded_frame_reachable_strongind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> strip_tac >> res_tac >> simp[]
  >- simp[inl_prov_bound_def, inl_param_bound_def]
  >- (`inl_guarded_cache 0 vs C s` by
        (drule inl_guarded_prefix_cache >> simp[]) >>
      metis_tac[inl_step_prov_bound, inl_guarded_cache_step])
  >- metis_tac[inl_entry_prov_bound]
  >- (simp[inl_prov_bound_def, inl_param_bound_def, MEM_MAP] >>
      metis_tac[inl_op_prov_bound]) >>
  fs[] >> simp[inl_prov_bound_def, FLOOKUP_DRESTRICT, AllCaseEqs()] >>
  fs[inl_prov_bound_def] >> metis_tac[]
QED

Theorem inl_guarded_prov_endpoint:
  guarded_frame_reachable vs C stk PG G tn fn i s /\
  vs.vs_allocas = FEMPTY /\ op_prov G op = SOME (b,z) ==>
  b + z < dimword (:256)
Proof
  metis_tac[inl_guarded_prefix_prov_bound, inl_op_prov_bound]
QED
