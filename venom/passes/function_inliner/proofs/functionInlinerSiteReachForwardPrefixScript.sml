Theory functionInlinerSiteReachForwardPrefix
Ancestors
  functionInlinerSiteReachMemoryPrefix functionInlinerSiteReachForward
  functionInlinerSiteReachPrefixSource functionInlinerSiteReachPrefix functionInlinerSiteReachSync
  functionInlinerSiteReachOperands functionInlinerSiteGuard functionInlinerSiteRun functionInlinerContract
  functionInlinerSiteReachScalar contextCodegenRel lowerDloadPtrForward lowerDloadPtrRawReachable
  venomWf venomInst list arithmetic

Theorem inl_reach_prefix_memory_or_forward:
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  inliner_guarded_site_inv D C vs ist /\ o1_run_state_ok vs /\ inliner_guarded_access lo C vs /\
  inl_reach_aligned vs C C' lo D site s t w /\ inl_reach_guarded vs C' t /\
  inliner_headroom_at C s.rc_state /\
  ~cut_safe_decode_stop s.rc_prov s.rc_taint s.rc_fn s.rc_state /\
  inl_reach_live_clone_ledger vs C C' lo D site s t w L A snap /\
  MEM t.rc_inst.inst_opcode [MLOAD;MSTORE;MSTORE8;MCOPY;CALLDATACOPY;CODECOPY;RETURNDATACOPY;
    DLOADBYTES;EXTCODECOPY;SHA3;LOG;SLOAD;TLOAD;ILOAD;SSTORE;TSTORE;ISTORE] /\
  step_inst fuel C' t.rc_inst t.rc_state = OK raw /\
  active_inst t.rc_fn ti (raw with vs_inst_idx := SUC t.rc_state.vs_inst_idx) ==>
  inl_reach_prefix vs C C' lo D site (inl_reach_scalar_advance t ti raw)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `~in_revert_forward s.rc_fn s.rc_state \/ ~rfp_cut_safe_at s.rc_fn s.rc_state`
  >- (drule_all inl_reach_prefix_memory >> simp[]) >>
  `in_revert_forward s.rc_fn s.rc_state /\ rfp_cut_safe_at s.rc_fn s.rc_state` by metis_tac[] >>
  qpat_x_assum `in_revert_forward _ _`
    (strip_assume_tac o REWRITE_RULE[in_revert_forward_def,revert_forward_at_def]) >>
  `inliner_shape_ok C` by fs[inliner_guarded_site_inv_def] >>
  drule_all inl_reach_prefix_source >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `revert_forward_pair bb s.rc_state.vs_inst_idx j`
  >- (`inl_site_frame_position site w.rw_frame w.rw_coframes w.rw_activation /\
       w.rw_frame.if_fn = s.rc_fn /\ w.rw_frame.if_state = s.rc_state /\
       t.rc_fn = w.rw_activation.ia_fn /\ t.rc_state = w.rw_activation.ia_state /\
       inl_reach_active t` by fs[inl_reach_aligned_def,inl_site_boundary_def] >>
      simp[inl_reach_prefix_def] >> disj2_tac >> disj2_tac >>
      irule inl_reach_forward_enter >>
      qexistsl_tac [`C`,`C'`,`w.rw_activation`,`bb`,`w.rw_frame`,`w.rw_coframes`,
        `fuel`,`id`,`ist`,`ist'`,`j`,`raw`,`site`,`t`] >>
      simp[inl_reach_scalar_advance_def] >> metis_tac[]) >>
  `revert_forward_pair bb j s.rc_state.vs_inst_idx` by metis_tac[] >>
  `j < s.rc_state.vs_inst_idx` by
    (qpat_assum `revert_forward_pair bb j s.rc_state.vs_inst_idx`
       (mp_tac o PURE_REWRITE_RULE[revert_forward_pair_def]) >> simp[]) >>
  `get_instruction bb s.rc_state.vs_inst_idx = SOME s.rc_inst` by
    (`ALL_DISTINCT (fn_labels s.rc_fn) /\ active_inst s.rc_fn s.rc_inst s.rc_state` by
       fs[inl_reach_aligned_def,inl_reach_active_def,wf_function_def] >>
     metis_tac[active_inst_block_lookup,optionTheory.SOME_11]) >>
  `s.rc_inst.inst_opcode = REVERT` by
    (`j <= s.rc_state.vs_inst_idx /\ s.rc_state.vs_inst_idx <= s.rc_state.vs_inst_idx` by decide_tac >>
     drule_all revert_forward_pair_interval_opcode >> simp[] >> decide_tac) >>
  `~MEM t.rc_inst.inst_opcode [ASSIGN;JMP;PHI] /\ t.rc_inst.inst_opcode <> REVERT` by fs[MEM] >>
  drule_all inl_reach_aligned_operands >> simp[LET_THM]
QED
