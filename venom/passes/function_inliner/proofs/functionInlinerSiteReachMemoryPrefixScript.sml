Theory functionInlinerSiteReachMemoryPrefix
Ancestors
  functionInlinerSiteReachPrefix functionInlinerSiteReachSync
  functionInlinerSiteReachMemoryInputBridge functionInlinerSiteReachMemoryBytes
  functionInlinerSiteReachMemoryObserveInputs functionInlinerSiteReachMemorySharedInputs
  functionInlinerSiteReachMemoryStep functionInlinerSiteReachScalar
  functionInlinerSiteRun venomWf venomInst list ptrDisciplineControl

Theorem inl_reach_prefix_memory:
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  inliner_guarded_site_inv D C vs ist /\ o1_run_state_ok vs /\ inliner_guarded_access lo C vs /\
  inl_reach_aligned vs C C' lo D site s t w /\ inl_reach_guarded vs C' t /\
  inliner_headroom_at C s.rc_state /\
  ~cut_safe_decode_stop s.rc_prov s.rc_taint s.rc_fn s.rc_state /\
  inl_reach_live_clone_ledger vs C C' lo D site s t w L A snap /\
  (~in_revert_forward s.rc_fn s.rc_state \/ ~rfp_cut_safe_at s.rc_fn s.rc_state) /\
  MEM t.rc_inst.inst_opcode
    [MLOAD;MSTORE;MSTORE8;MCOPY;CALLDATACOPY;CODECOPY;RETURNDATACOPY;
     DLOADBYTES;EXTCODECOPY;SHA3;LOG;SLOAD;TLOAD;ILOAD;SSTORE;TSTORE;ISTORE] /\
  step_inst fuel C' t.rc_inst t.rc_state = OK raw /\
  active_inst t.rc_fn ti (raw with vs_inst_idx := SUC t.rc_state.vs_inst_idx) ==>
  inl_reach_prefix vs C C' lo D site (inl_reach_scalar_advance t ti raw)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inliner_checked_reachable vs C s.rc_stack s.rc_params s.rc_prov s.rc_taint
     s.rc_fn s.rc_inst s.rc_state` by fs[inl_reach_aligned_def] >>
  drule_all inl_reach_aligned_memory_shape >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `MEM s.rc_inst.inst_opcode
    [MLOAD;MSTORE;MSTORE8;MCOPY;CALLDATACOPY;CODECOPY;RETURNDATACOPY;
     DLOADBYTES;EXTCODECOPY;SHA3;LOG;SLOAD;TLOAD;ILOAD;SSTORE;TSTORE;ISTORE]` by metis_tac[] >>
  drule_all inl_reach_aligned_memory_values >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inl_reach_memory_inputs (inl_memory_demand w.rw_sites w.rw_dyn lo {})
    s.rc_taint s.rc_inst s.rc_state t.rc_inst t.rc_state` by
    (Cases_on `MEM s.rc_inst.inst_opcode [SHA3;LOG]`
     >- (irule (SIMP_RULE bool_ss [LET_THM] inl_reach_memory_inputs_observed) >>
         rpt (goal_assum (drule_at Any)) >> simp[] >>
         reverse conj_tac >- (qexistsl_tac [`C'`,`fuel`,`raw`] >> simp[]) >>
         qpat_assum `!a y. _ ==> op_prov _ a = NONE /\ _` mp_tac >>
         simp[MEM] >> metis_tac[]) >>
     Cases_on `MEM s.rc_inst.inst_opcode [SLOAD;TLOAD;ILOAD;SSTORE;TSTORE;ISTORE]`
     >- (irule (Q.INST_TYPE [`:'a` |-> `:ir_function`] inl_reach_memory_inputs_shared) >>
         rpt (goal_assum (drule_at Any)) >> simp[] >>
         conj_tac >- (qexistsl_tac [`C'`,`fuel`,`raw`] >> simp[]) >>
         reverse conj_tac >- (qexists_tac `s.rc_fn` >> simp[]) >>
         qexistsl_tac [`s.rc_prov`,`inl_map_operand w.rw_frame.if_var`] >>
         conj_tac
         >- (qpat_assum `!writing io x y len. _` mp_tac >>
             simp[arithmeticTheory.ADD_COMM] >> metis_tac[]) >>
         qpat_assum `!a y. _ ==> op_prov _ a = NONE /\ _` mp_tac >>
         simp[MEM] >> metis_tac[]) >>
     `MEM s.rc_inst.inst_opcode
       [MLOAD;MSTORE;MSTORE8;MCOPY;CALLDATACOPY;CODECOPY;RETURNDATACOPY;
        DLOADBYTES;EXTCODECOPY]` by fs[MEM] >>
     irule (SIMP_RULE bool_ss [LET_THM] inl_reach_memory_inputs_bytes) >>
     rpt (goal_assum (drule_at Any)) >> simp[] >>
     reverse conj_tac >- (qexistsl_tac [`C'`,`fuel`,`raw`] >> simp[]) >>
     qpat_assum `!a y. _ ==> op_prov _ a = NONE /\ _` mp_tac >>
     simp[MEM] >> metis_tac[]) >>
  drule_all inl_reach_next_memory_post >> strip_tac >>
  drule_all inl_reach_prefix_pack_ordinary >>
  simp[inl_reach_scalar_advance_def, inl_reach_cursor_component_equality]
QED
