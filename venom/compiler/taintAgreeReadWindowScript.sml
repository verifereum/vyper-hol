Theory taintAgreeReadWindow
Ancestors
  o1LowerDloadStackFrontier o1LowerDloadOccurrence frameAllocationOwnership
  decodeStopReach[qualified] ptrDiscipline contextCodegenRel venomExecSemantics
  venomMemProps venomMemProofs venomExecProofs allocaFrontierBound
  localPtrsProps venomInstProofs1 venomInst finite_map words pred_set list

Definition ptr_discipline_of_def:
  ptr_discipline_of retaint P (lo:num) ctx vs <=>
    lo <= vs.vs_alloca_next /\
    ?pmap. EVERY (\fn. P pmap fn /\ P pmap (reachable_fn fn))
          ctx.ctx_functions /\
        !stk PG G tn fn inst s.
          frame_reachable_while retaint (\G tn fn inst s. ~decode_stop G tn fn s)
            vs ctx stk PG G tn fn inst s ==>
          (ptr_state_ok lo G tn fn inst s \/ decode_stop G tn fn s) /\
          allocas_from lo s /\
          (ctx_has_dalloca ctx ==> allocas_below_fmp s)
End

Theorem ptr_discipline_of_fn_ptr_ok:
  ptr_discipline_of retaint fn_ptr_ok lo C vs <=> ptr_discipline retaint lo C vs
Proof
  simp[ptr_discipline_of_def, ptr_discipline_def]
QED

Definition taint_agree_ptr_policy_def:
  taint_agree_ptr_policy P <=>
    !pmap fn inst. P pmap fn /\ MEM inst (fn_insts fn) /\
      inst.inst_opcode <> SETFMP ==>
      inst.inst_opcode <> MEMTOP /\ inst.inst_opcode <> DRET /\
      inst.inst_opcode <> GETFMP /\ inst.inst_opcode <> RETFMP /\
      inst.inst_opcode <> FMP_PARAM
End

Theorem taint_agree_ptr_policy_fn_ptr_ok:
  taint_agree_ptr_policy fn_ptr_ok
Proof
  rw[taint_agree_ptr_policy_def] >> drule_all fn_ptr_ok_non_setfmp >> simp[]
QED

(* A dynamic site's base stays above the initial FMP. Its end need not
   track the current FMP after a restore. *)
Theorem ld_guarded_frame_sites:
  !Guard vs C stk PG G tn fn inst s.
  frame_reachable_while F Guard vs C stk PG G tn fn inst s ==>
  Guard = (\G tn fn inst s. ~decode_stop G tn fn s) /\
  ptr_discipline_of F P lo C vs ==>
  frame_sites (dyn_site C vs) stk PG G s /\ saved_sites (dyn_site C vs) stk
Proof
  ho_match_mp_tac frame_reachable_while_strongind >> rpt conj_tac
  >- simp[frame_sites_def, param_sites_def, prov_sites_def, saved_sites_def]
  >- (rpt strip_tac >> gvs[] >>
      `inst.inst_opcode = DALLOCA ==>
       !site. out_prov PG G inst s' = SOME site ==> dyn_site C vs site` by
        (rpt strip_tac >>
         `frame_reachable F vs C stk PG G tn fn inst s` by
           metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
         `ctx_has_dalloca C` by metis_tac[frame_reachable_dalloca] >>
         `allocas_below_fmp s` by (fs[ptr_discipline_of_def] >> metis_tac[]) >>
         `s.vs_initial_fmp = vs.vs_initial_fmp` by
           metis_tac[ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp] >>
         qpat_x_assum `out_prov _ _ _ _ = _` mp_tac >>
         simp[out_prov_def, dyn_site_def, AllCaseEqs()] >> rw[] >>
         simp[] >> metis_tac[resolved_dalloca_output, allocas_below_fmp_def]) >>
      metis_tac[frame_sites_step])
  >- (rpt strip_tac >> gvs[] >>
      `inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> ALLOCA` by
        (Cases_on `inst.inst_opcode` >> gvs[is_terminator_def]) >>
      `s'.vs_allocas = s.vs_allocas` by
        (gvs[step_inst_non_invoke] >> metis_tac[step_inst_base_preserves_allocas]) >>
      metis_tac[frame_sites_transport, frame_sites_entry])
  >- (rpt strip_tac >> gvs[saved_sites_def] >> metis_tac[frame_sites_call]) >>
  rpt strip_tac >> gvs[saved_sites_def] >> metis_tac[frame_sites_return]
QED

Theorem ld_cache_or_saved_site_bound:
  frame_reachable F vs C stk PG G tn fn inst s /\ vs.vs_allocas = FEMPTY /\
  (cache_has_site s (b,sz) \/ saved_has_site stk (b,sz)) ==>
  b + sz <= s.vs_alloca_next
Proof
  strip_tac >>
  `alloca_inv s /\ EVERY (\f. alloca_inv f.cf_state) stk` by
    metis_tac[ld_frame_reachable_current_alloca_inv,
              ld_frame_reachable_saved_alloca_inv] >>
  drule frame_reachable_occurrence_lift >> strip_tac >>
  drule ld_occ_saved_frontiers >> strip_tac >>
  gvs[cache_has_site_def, saved_has_site_def]
  >- metis_tac[venomMemDefsTheory.alloca_inv_def,
               venomMemDefsTheory.alloca_next_valid_def] >>
  `alloca_inv (EL k stk).cf_state /\
   (EL k stk).cf_state.vs_alloca_next <= s.vs_alloca_next` by gvs[EVERY_EL] >>
  `b + sz <= (EL k stk).cf_state.vs_alloca_next` by
    metis_tac[venomMemDefsTheory.alloca_inv_def,
              venomMemDefsTheory.alloca_next_valid_def] >>
  decide_tac
QED

Theorem ld_frame_reachable_access_read_byte_window_from_sites:
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  vs.vs_allocas = FEMPTY /\ lo <= vs.vs_alloca_next /\
  frame_sites (dyn_site C vs) stk PG G s /\
  ~in_revert_forward fn s /\ access_ok lo G fn inst s /\
  MEM (off,len) (source_memory_read_ranges inst s) /\
  off <= i /\ i < off + len ==>
  i < s.vs_alloca_next \/ (ctx_has_dalloca C /\ w2n s.vs_initial_fmp <= i)
Proof
  strip_tac >>
  drule_then assume_tac decodeStopReachTheory.frame_reachable_while_unrestricted >>
  `vs.vs_alloca_next <= s.vs_alloca_next` by
    metis_tac[ld_frame_reachable_current_initial_frontier] >>
  Cases_on `off + len <= lo` >- decide_tac >>
  `len <> 0 /\ lo < off + len` by decide_tac >>
  gvs[access_ok_def] >>
  qpat_x_assum `!off len. MEM (off,len) (source_memory_read_ranges inst s) /\ _ ==> _`
    (qspecl_then [`off`, `len`] mp_tac) >>
  simp[] >> strip_tac >>
  Cases_on `dyn_site C vs (b,sz)`
  >- (`s.vs_initial_fmp = vs.vs_initial_fmp` by
        metis_tac[ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp] >>
      fs[dyn_site_def] >> decide_tac) >>
  `b + sz <= s.vs_alloca_next` by
    (irule ld_cache_or_saved_site_bound >>
     qpat_assum `frame_reachable F _ _ _ _ _ _ _ _ _` (irule_at Any) >>
     fs[frame_sites_def, prov_sites_def] >> metis_tac[]) >>
  decide_tac
QED

Theorem ld_frame_reachable_access_read_byte_window:
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  vs.vs_allocas = FEMPTY /\ ptr_discipline_of F P lo C vs /\
  ~in_revert_forward fn s /\ access_ok lo G fn inst s /\
  MEM (off,len) (source_memory_read_ranges inst s) /\
  off <= i /\ i < off + len ==>
  i < s.vs_alloca_next \/ (ctx_has_dalloca C /\ w2n s.vs_initial_fmp <= i)
Proof
  strip_tac >> irule ld_frame_reachable_access_read_byte_window_from_sites >>
  goal_assum (drule_at (Pos hd)) >> goal_assum (drule_at Any) >> simp[] >>
  drule ld_guarded_frame_sites >> simp[] >> fs[ptr_discipline_of_def] >> metis_tac[]
QED

Theorem ld_frame_reachable_read_byte_window:
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
  vs.vs_allocas = FEMPTY /\ ptr_discipline_of F P lo C vs /\
  ~in_revert_forward fn s /\
  MEM (off,len) (source_memory_read_ranges inst s) /\
  off <= i /\ i < off + len ==>
  i < s.vs_alloca_next \/ (ctx_has_dalloca C /\ w2n s.vs_initial_fmp <= i)
Proof
  strip_tac >>
  `access_ok lo G fn inst s` by
    (fs[ptr_discipline_of_def, ptr_state_ok_def] >> metis_tac[]) >>
  irule ld_frame_reachable_access_read_byte_window >> metis_tac[]
QED

Theorem ld_frame_reachable_access_read_range:
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  vs.vs_allocas = FEMPTY /\ ptr_discipline_of F P lo C vs /\
  ~in_revert_forward fn s /\ access_ok lo G fn inst s /\
  MEM (off,len) (source_memory_read_ranges inst s) ==>
  len = 0 \/ off + len <= s.vs_alloca_next \/
  (ctx_has_dalloca C /\ w2n s.vs_initial_fmp <= off)
Proof
  strip_tac >> Cases_on `len = 0` >> simp[] >>
  drule_then assume_tac decodeStopReachTheory.frame_reachable_while_unrestricted >>
  `lo <= vs.vs_alloca_next` by fs[ptr_discipline_of_def] >>
  `vs.vs_alloca_next <= s.vs_alloca_next` by
    metis_tac[ld_frame_reachable_current_initial_frontier] >>
  Cases_on `off + len <= lo` >- decide_tac >>
  `len <> 0 /\ lo < off + len` by decide_tac >>
  `frame_sites (dyn_site C vs) stk PG G s` by
    (drule ld_guarded_frame_sites >> simp[] >> metis_tac[]) >>
  gvs[access_ok_def] >>
  qpat_x_assum `!off len. MEM (off,len) (source_memory_read_ranges inst s) /\ _ ==> _`
    (qspecl_then [`off`, `len`] mp_tac) >>
  simp[] >> strip_tac >>
  Cases_on `dyn_site C vs (b,sz)`
  >- (`s.vs_initial_fmp = vs.vs_initial_fmp` by
        metis_tac[ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp] >>
      fs[dyn_site_def] >> decide_tac) >>
  `b + sz <= s.vs_alloca_next` by
    (irule ld_cache_or_saved_site_bound >>
     qpat_assum `frame_reachable F _ _ _ _ _ _ _ _ _` (irule_at Any) >>
     fs[frame_sites_def, prov_sites_def] >> metis_tac[]) >>
  decide_tac
QED
