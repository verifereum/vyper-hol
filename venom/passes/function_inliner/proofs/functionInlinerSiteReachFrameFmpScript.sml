Theory functionInlinerSiteReachFrameFmp
Ancestors
  functionInlinerSiteGuard fmpRestoreEraseProps fmpRestoreCheck
  o1PassContract rawReachableFmp
  ptrDisciplineEmptyTaint ctxLookupAgreeHelpers
  contextActiveInstProps contextCodegenRel venomExecProofs venomExecProps
  venomExecSemantics dftGasInvCallPartner venomInstProofs unitShapeDefs
  venomState venomInst unitTransformDefs sorting words
  finite_map list arithmetic

(* A unique DALLOCA output holds the frontier at that allocation, so
   restoring it cannot cross the frame's entry frontier. *)
Definition inl_restore_floor_def:
  inl_restore_floor fn lo s <=>
    lo <= w2n s.vs_fmp /\
    !v alloc w. FILTER (\i. MEM v i.inst_outputs) (fn_insts fn) = [alloc] /\
       alloc.inst_opcode = DALLOCA /\ lookup_var v s = SOME w ==> lo <= w2n w
End

Theorem inl_unique_dalloca_output[local]:
  FILTER (\i. MEM v i.inst_outputs) (fn_insts fn) = [alloc] /\
  MEM i (fn_insts fn) /\ MEM v i.inst_outputs ==> i = alloc
Proof
  strip_tac >> qpat_x_assum `FILTER _ _ = [alloc]`
    (mp_tac o Q.AP_TERM `MEM i`) >> simp[MEM_FILTER]
QED

Theorem inl_restore_floor_empty[local]:
  (s.vs_vars = FEMPTY /\ lo <= w2n s.vs_fmp \/ lo = 0) ==>
  inl_restore_floor fn lo s
Proof
  simp[inl_restore_floor_def, lookup_var_def] >>
  strip_tac >> asm_rewrite_tac[] >> simp[]
QED

Theorem inl_restore_floor_idx[local,simp]:
  inl_restore_floor fn lo (s with vs_inst_idx := k) <=> inl_restore_floor fn lo s
Proof
  simp[inl_restore_floor_def, lookup_var_def]
QED

Theorem inl_restore_floor_enter[local]:
  enters_block fn s t /\ inl_restore_floor fn lo s ==> inl_restore_floor fn lo t
Proof
  rw[enters_block_def, inl_restore_floor_def]
  >- (drule eval_phis_only_updates_vs_vars >>
      disch_then (mp_tac o Q.AP_TERM `\s. s.vs_fmp`) >> simp[]) >>
  fs[lookup_var_def] >>
  `MEM bb fn.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `FLOOKUP s_phi.vs_vars v = FLOOKUP s.vs_vars v` by
    (irule eval_phis_flookup_not_phi_output >>
     goal_assum (drule_at Any) >> rpt strip_tac >>
     `MEM inst (fn_insts fn)` by metis_tac[fn_insts_def, MEM_fn_insts_blocks_iff] >>
     `inst = alloc` by metis_tac[inl_unique_dalloca_output] >> gvs[]) >>
  metis_tac[]
QED

Theorem inl_restore_floor_step[local]:
  pre_fmp_syntax_ok fn /\ active_inst fn i s /\ i.inst_opcode <> INVOKE /\
  inliner_allocation_fits vs C i s /\ step_inst fuel C i s = OK t /\
  inl_restore_floor fn lo s ==> inl_restore_floor fn lo t
Proof
  strip_tac >> drule active_inst_mem_fn_insts >> strip_tac >>
  fs[inl_restore_floor_def] >> conj_tac
  >- (Cases_on `i.inst_opcode = SETFMP`
      >- (drule_all pre_fmp_syntax_ok_restore >> strip_tac >>
          gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs(),
             eval_operand_def] >> metis_tac[]) >>
      `pre_fmp_opcode i.inst_opcode` by metis_tac[pre_fmp_syntax_ok_opcode] >>
      drule_all guarded_pre_fmp_step >> decide_tac) >>
  rpt strip_tac >> Cases_on `MEM v i.inst_outputs`
  >- (`i = alloc` by metis_tac[inl_unique_dalloca_output] >>
      gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs(),
          lookup_var_def, update_var_def, FLOOKUP_UPDATE]) >>
  `lookup_var v t = lookup_var v s` by
    (Cases_on `is_terminator i.inst_opcode` >>
     metis_tac[step_terminator_preserves_vars, step_preserves_non_output_vars]) >>
  metis_tac[]
QED

Theorem inl_restore_floor_return[local]:
  i.inst_opcode = INVOKE /\ MEM i (fn_insts fn) /\
  ret.iret_adopt_fmp = NONE /\
  bind_outputs i.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state caller callee)) = SOME t /\
  inl_restore_floor fn lo caller ==> inl_restore_floor fn lo t
Proof
  strip_tac >> drule bind_outputs_allocation_frame >>
  simp[adopt_return_fmp_def] >> strip_tac >> fs[inl_restore_floor_def] >>
  rpt strip_tac >>
  `~MEM v i.inst_outputs` by
    (strip_tac >> `i = alloc` by metis_tac[inl_unique_dalloca_output] >> gvs[]) >>
  drule_all inv_bind_outputs_lookup_outside >>
  simp[adopt_return_fmp_def, merge_callee_state_def, lookup_var_def] >>
  strip_tac >> fs[lookup_var_def] >> metis_tac[]
QED

Theorem inl_guarded_saved_invoke[local]:
  !vs C stk PG G tn fn i s. guarded_frame_reachable vs C stk PG G tn fn i s ==>
    EVERY (\f. f.cf_inst.inst_opcode = INVOKE /\
      MEM f.cf_inst (fn_insts f.cf_fn)) stk
Proof
  ho_match_mp_tac guarded_frame_reachable_ind >> simp[] >>
  metis_tac[active_inst_mem_fn_insts]
QED

Theorem inl_guarded_stack_restore_floor[local]:
  !vs C stk PG G tn fn i s. guarded_frame_reachable vs C stk PG G tn fn i s ==>
    !lo. fmp_free_ctx C /\ (lo = 0 \/ vs.vs_vars = FEMPTY /\ lo <= w2n vs.vs_fmp) ==>
    LIST_REL (\(fn,s) floor. inl_restore_floor fn floor s)
      ((fn,s)::MAP (\cf. (cf.cf_fn,cf.cf_state)) stk)
      (MAP (\cf. w2n cf.cf_state.vs_fmp) stk ++ [lo])
Proof
  ho_match_mp_tac guarded_frame_reachable_strongind >> rpt conj_tac
  >- (rpt strip_tac >> simp[] >> irule inl_restore_floor_enter >>
      goal_assum (drule_at Any) >> irule inl_restore_floor_empty >> simp[] >> metis_tac[])
  >- (rpt strip_tac >> res_tac >> Cases_on `stk` >> fs[] >>
      drule_all guarded_frame_reachable_members >> strip_tac >>
      `pre_fmp_syntax_ok fn` by fs[fmp_free_ctx_def, EVERY_MEM] >>
      metis_tac[inl_restore_floor_step])
  >- (rpt strip_tac >> res_tac >> Cases_on `stk` >> fs[] >>
      drule_all guarded_frame_reachable_members >> strip_tac >>
      `pre_fmp_syntax_ok fn` by fs[fmp_free_ctx_def, EVERY_MEM] >>
      `i.inst_opcode <> INVOKE` by metis_tac[is_terminator_not_invoke] >>
      metis_tac[inl_restore_floor_step, inl_restore_floor_enter])
  >- (rpt strip_tac >> res_tac >> Cases_on `stk` >> fs[] >>
      irule inl_restore_floor_enter >> goal_assum (drule_at Any) >>
      irule inl_restore_floor_empty >>
      drule setup_callee_frame >> drule setup_callee_props >>
      simp[FDOM_EQ_EMPTY]) >>
  rpt strip_tac >> res_tac >> fs[] >>
  drule inl_guarded_saved_invoke >> simp[] >> strip_tac >>
  drule_all inl_guarded_active_pre_fmp >> strip_tac >>
  `i.inst_opcode <> RETFMP /\ i.inst_opcode <> DRET` by
    fs[pre_fmp_opcode_def] >>
  drule_all (CONJUNCT1 run_defs_adopt_fmp_none) >> strip_tac >>
  Cases_on `stk` >> fs[] >> metis_tac[inl_restore_floor_return]
QED

Theorem inl_restore_floor_order[local]:
  !stk fn s lo.
    LIST_REL (\(fn,s) floor. inl_restore_floor fn floor s)
      ((fn,s)::MAP (\cf. (cf.cf_fn,cf.cf_state)) stk)
      (MAP (\cf. w2n cf.cf_state.vs_fmp) stk ++ [lo]) ==>
    lo <= w2n s.vs_fmp /\ EVERY (\f. lo <= w2n f.cf_state.vs_fmp) stk /\
    SORTED (\f g. w2n g.vs_fmp <= w2n f.vs_fmp) (s::MAP (\cf. cf.cf_state) stk)
Proof
  Induct >- simp[inl_restore_floor_def] >>
  rpt gen_tac >> simp[] >> strip_tac >>
  last_x_assum (qspecl_then [`h.cf_fn`, `h.cf_state`, `lo`] mp_tac) >>
  simp[] >>
  fs[inl_restore_floor_def] >> decide_tac
QED

Theorem inl_guarded_initial_fields[local]:
  !vs C stk PG G tn fn i s. guarded_frame_reachable vs C stk PG G tn fn i s ==>
    s.vs_initial_fmp = vs.vs_initial_fmp /\
    EVERY (\f. f.cf_state.vs_initial_fmp = vs.vs_initial_fmp) stk
Proof
  ho_match_mp_tac guarded_frame_reachable_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> simp[]
  >- (drule enters_block_initial_fmp >> simp[])
  >- metis_tac[step_inst_initial_fmp]
  >- metis_tac[step_inst_initial_fmp, enters_block_initial_fmp]
  >- metis_tac[setup_callee_initial_fmp, enters_block_initial_fmp] >>
  drule bind_outputs_initial_fmp >> fs[]
QED

Theorem inl_guarded_prefix_fmp:
  !vs C stk PG G tn fn i s.
    guarded_frame_reachable vs C stk PG G tn fn i s ==>
    fmp_free_ctx C /\ vs.vs_fmp = vs.vs_initial_fmp /\ vs.vs_vars = FEMPTY ==>
    s.vs_initial_fmp = vs.vs_initial_fmp /\ w2n vs.vs_initial_fmp <= w2n s.vs_fmp /\
    EVERY (\f. f.cf_state.vs_initial_fmp = vs.vs_initial_fmp /\
                w2n vs.vs_initial_fmp <= w2n f.cf_state.vs_fmp) stk
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  drule inl_guarded_initial_fields >> strip_tac >> simp[] >>
  drule inl_guarded_stack_restore_floor >>
  disch_then (qspec_then `w2n vs.vs_initial_fmp` mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (mp_tac o MATCH_MP inl_restore_floor_order) >>
  fs[EVERY_MEM]
QED

Theorem inl_reach_guarded_stack_fmp:
  !vs C stk PG G tn fn i s. guarded_frame_reachable vs C stk PG G tn fn i s ==>
    fmp_free_ctx C ==>
    MEM fn C.ctx_functions /\ EVERY (\cf. MEM cf.cf_fn C.ctx_functions) stk /\
    SORTED (\f g. w2n g.vs_fmp <= w2n f.vs_fmp) (s::MAP (\cf. cf.cf_state) stk)
Proof
  rpt strip_tac >> drule guarded_frame_reachable_members >> strip_tac >> simp[] >>
  drule inl_guarded_stack_restore_floor >> disch_then (qspec_then `0` mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (mp_tac o MATCH_MP inl_restore_floor_order) >> simp[]
QED
