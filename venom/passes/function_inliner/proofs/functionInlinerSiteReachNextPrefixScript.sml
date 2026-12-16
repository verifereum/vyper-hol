Theory functionInlinerSiteReachNextPrefix
Ancestors
  functionInlinerSiteReachScalarPrefix functionInlinerSiteReachAllocatePrefix
  functionInlinerSiteReachEffectPrefix functionInlinerSiteReachForwardPrefix
  functionInlinerSiteReachCopyPrefix functionInlinerSiteReachParamPrefix
  functionInlinerSiteReachFetchPrefix functionInlinerSiteReachPrefixSource
  functionInlinerSiteReachSync functionInlinerSiteReachPrefix functionInlinerSiteReachScalar
  functionInlinerSiteScalarStep functionInlinerSiteGuard functionInlinerSiteRun functionInlinerDefs
  frameRelocationScalarSteps o1PassContract unitShapeDefs venomExecProofs venomInst list

Theorem inl_reach_pre_fmp_nonadministrative[local]:
  pre_fmp_opcode op /\ ~MEM op [PARAM;RETPC_PARAM;RET;RETFMP] ==>
  ~is_param_opcode op /\ op <> RET /\ op <> RETFMP
Proof
  Cases_on `op` >> simp[MEM,is_param_opcode_def,fmpRestoreCheckTheory.pre_fmp_opcode_def]
QED

(* Away from cloned parameter and return rewrites, a non-jump at the
   aligned target is the original opcode. *)
Theorem inl_reach_prefix_next_retained_opcode[local]:
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  inliner_guarded_site_inv D C vs ist /\ o1_run_state_ok vs /\
  inl_reach_aligned vs C C' lo D site s t w /\ t.rc_inst.inst_opcode <> JMP /\
  (w.rw_coframes <> [] ==> ~MEM s.rc_inst.inst_opcode [PARAM;RETPC_PARAM;RET;RETFMP]) ==>
  t.rc_inst.inst_opcode = s.rc_inst.inst_opcode
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_reach_prefix_source >> strip_tac >>
  Cases_on `w.rw_coframes = []`
  >- (Cases_on `s.rc_fn = site.site_caller`
      >- (drule_all inl_reach_prefix_source_nonphi >> strip_tac >>
          drule_all inl_reach_prefix_fetch_caller >> simp[AllCaseEqs()] >> metis_tac[]) >>
      drule_all inl_reach_prefix_fetch_other >> simp[]) >>
  `~MEM s.rc_inst.inst_opcode [PARAM;RETPC_PARAM;RET;RETFMP]` by metis_tac[] >>
  drule_all inl_reach_pre_fmp_nonadministrative >> strip_tac >>
  drule_all inl_reach_prefix_fetch_clone_opcode >> simp[]
QED

Theorem inl_reach_next_retained_scalar_opcode[local]:
  pre_fmp_opcode op /\ op <> MEMTOP /\ op <> OFFSET /\ op <> PHI /\
  ~is_terminator op /\ op <> INVOKE /\
  ~MEM op [ALLOCA;DALLOCA] /\
  ~MEM op [MLOAD;MSTORE;MSTORE8;MCOPY;CALLDATACOPY;CODECOPY;RETURNDATACOPY;
    DLOADBYTES;EXTCODECOPY;SHA3;LOG;SLOAD;TLOAD;ILOAD;SSTORE;TSTORE;ISTORE] /\
  ~MEM op [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] ==> inl_scalar_opcode op
Proof
  Cases_on `op` >> simp[fmpRestoreCheckTheory.pre_fmp_opcode_def,is_terminator_def,inl_scalar_opcode_def,
                        scalar_binary_opcode_def,is_read0_opcode_def]
QED

Theorem inl_reach_prefix_next_aligned:
  inline_at_site reach callee id C.ctx_functions ist = (fns,ist') /\
  C' = C with ctx_functions := fns /\ inl_site_layout C C' id ist ist' site /\
  fn_entry_label site.site_callee = SOME lbl /\ inliner_guarded_site_inv D C vs ist /\
  o1_run_state_ok vs /\ inliner_guarded_access lo C vs /\
  inl_reach_aligned vs C C' lo D site s t w /\
  inliner_headroom_at C s.rc_state /\
  ~cut_safe_decode_stop s.rc_prov s.rc_taint s.rc_fn s.rc_state /\ inl_reach_guarded vs C' t /\
  inl_reach_live_clone_ledger vs C C' lo D site s t w L A snap /\
  ALL_DISTINCT (fn_labels t.rc_fn) /\ inliner_allocation_fits vs C' t.rc_inst t.rc_state /\
  ~is_terminator t.rc_inst.inst_opcode /\ t.rc_inst.inst_opcode <> INVOKE /\
  step_inst fuel C' t.rc_inst t.rc_state = OK raw /\
  active_inst t.rc_fn ti (raw with vs_inst_idx := SUC t.rc_state.vs_inst_idx) ==>
  inl_reach_prefix vs C C' lo D site (inl_reach_scalar_advance t ti raw)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `w.rw_coframes <> [] /\ MEM s.rc_inst.inst_opcode [PARAM;RETPC_PARAM]`
  >- (pop_assum strip_assume_tac >> drule_all inl_reach_prefix_clone_param >> simp[]) >>
  Cases_on `w.rw_coframes <> [] /\ MEM s.rc_inst.inst_opcode [RET;RETFMP]`
  >- (pop_assum strip_assume_tac >> drule_all inl_reach_return_copy_begin >> strip_tac >>
      drule_all inl_reach_prefix_copy_next >> simp[]) >>
  Cases_on `MEM t.rc_inst.inst_opcode [ALLOCA;DALLOCA]`
  >- (drule_all inl_reach_prefix_allocate >> simp[]) >>
  Cases_on `MEM t.rc_inst.inst_opcode [MLOAD;MSTORE;MSTORE8;MCOPY;CALLDATACOPY;CODECOPY;RETURNDATACOPY;
    DLOADBYTES;EXTCODECOPY;SHA3;LOG;SLOAD;TLOAD;ILOAD;SSTORE;TSTORE;ISTORE]`
  >- (drule_all inl_reach_prefix_memory_or_forward >> simp[]) >>
  Cases_on `MEM t.rc_inst.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2]`
  >- (drule_all inl_reach_prefix_effect >> simp[]) >>
  `t.rc_inst.inst_opcode <> JMP` by (strip_tac >> fs[is_terminator_def]) >>
  `w.rw_coframes <> [] ==> ~MEM s.rc_inst.inst_opcode [PARAM;RETPC_PARAM;RET;RETFMP]` by
    (fs[MEM] >> metis_tac[]) >>
  drule_all inl_reach_prefix_next_retained_opcode >> disch_then assume_tac >>
  drule_all inl_reach_prefix_source >> strip_tac >>
  drule_all inl_reach_prefix_source_inst >> strip_tac >>
  `s.rc_inst.inst_opcode <> PHI` by metis_tac[step_inst_ok_imp_not_phi] >>
  `inl_scalar_opcode s.rc_inst.inst_opcode` by
    (irule inl_reach_next_retained_scalar_opcode >> fs[]) >>
  `w.rw_coframes <> [] ==> ~is_param_opcode s.rc_inst.inst_opcode` by
    metis_tac[inl_reach_pre_fmp_nonadministrative] >>
  drule_all inl_reach_prefix_scalar >> simp[]
QED
