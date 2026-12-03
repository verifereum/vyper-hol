Theory functionInlinerSiteReachMemoryInputBridge
Ancestors
  functionInlinerSiteReachEffectInputs functionInlinerSiteReachOperands
  functionInlinerSiteReachSync functionInlinerSiteFitStatic
  functionInlinerSiteFitVarSupport functionInlinerSiteGuard functionInlinerSiteInv
  functionInlinerSiteRun functionInlinerSiteRel functionInlinerSiteStep
  functionInlinerContract o1PassContract o1LowerDloadOccurrence
  o1LowerDloadGhost o1LowerDloadJointScalar o1LowerDloadJointRelation
  allocaFrontierBound ptrDiscipline memLocDefs unitShapeDefs
  unitTransformDefs pointerConfinedDefs contextCodegenRel
  venomExecSemantics venomExecProofs venomWf venomState venomInst
  finite_map list pred_set arithmetic words option pair

Theorem memory_opcode_qualifiers[local]:
  MEM i.inst_opcode
    [MLOAD;MSTORE;MSTORE8;MCOPY;CALLDATACOPY;CODECOPY;RETURNDATACOPY;
     DLOADBYTES;EXTCODECOPY;SHA3;LOG;SLOAD;TLOAD;ILOAD;SSTORE;TSTORE;ISTORE] ==>
  ~MEM i.inst_opcode [ASSIGN;JMP;PHI;JNZ;DJMP;INVOKE;RET;RETFMP;DRET;LT;GT;EQ] /\
  ~is_param_opcode i.inst_opcode /\ ~is_pointer_preserving_op i.inst_opcode /\
  (!v. ~retpc_use_ok i v)
Proof
  simp[MEM] >> strip_tac >>
  simp[is_param_opcode_def, is_pointer_preserving_op_def, retpc_use_ok_def]
QED

(* LOG's leading literal is invariant, while all other cases only need
   operand and output lengths (or empty outputs). *)
Theorem memory_mapped_inst_wf[local]:
  MEM i.inst_opcode
    [MLOAD;MSTORE;MSTORE8;MCOPY;CALLDATACOPY;CODECOPY;RETURNDATACOPY;
     DLOADBYTES;EXTCODECOPY;SHA3;LOG;SLOAD;TLOAD;ILOAD;SSTORE;TSTORE;ISTORE] /\
  j.inst_opcode = i.inst_opcode /\ inst_wf i /\
  j.inst_operands = MAP (inl_map_operand ren) i.inst_operands /\
  j.inst_outputs = MAP ren i.inst_outputs ==>
  inst_wf j
Proof
  simp[MEM] >> strip_tac >> gvs[inst_wf_def, inl_map_operand_def]
QED

Theorem inl_reach_aligned_memory_shape:
  inl_site_layout C C' id ist ist' site /\ o1_run_state_ok vs /\
  inliner_guarded_site_inv D C vs ist /\ inliner_guarded_access lo C vs /\
  inl_reach_aligned vs C C' lo D site s t w /\
  MEM t.rc_inst.inst_opcode
    [MLOAD;MSTORE;MSTORE8;MCOPY;CALLDATACOPY;CODECOPY;RETURNDATACOPY;
     DLOADBYTES;EXTCODECOPY;SHA3;LOG;SLOAD;TLOAD;ILOAD;SSTORE;TSTORE;ISTORE] ==>
  t.rc_inst.inst_opcode = s.rc_inst.inst_opcode /\
  t.rc_inst.inst_operands = MAP (inl_map_operand w.rw_frame.if_var) s.rc_inst.inst_operands /\
  wf_function s.rc_fn /\ ALL_DISTINCT (fn_labels t.rc_fn) /\
  inst_wf s.rc_inst /\ inst_wf t.rc_inst /\
  taint_ok s.rc_fn s.rc_taint s.rc_inst s.rc_state /\
  inl_effect_outputs w.rw_frame w.rw_coframes s.rc_inst t.rc_inst /\
  LIST_REL (\a b. op_taint t.rc_taint b SUBSET op_taint s.rc_taint a)
    s.rc_inst.inst_operands t.rc_inst.inst_operands /\
  inl_site_memory_agree w.rw_sites w.rw_dyn lo s.rc_taint.t_mem
    s.rc_state.vs_memory t.rc_state.vs_memory /\
  (!a b a' b'. inl_memory_demand w.rw_sites w.rw_dyn lo {} a b /\
    inl_memory_demand w.rw_sites w.rw_dyn lo {} a' b' ==> (a = a' <=> b = b'))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inliner_shape_ok C /\ inliner_site_fresh C ist` by fs[inliner_guarded_site_inv_def] >>
  `EVERY wf_function C.ctx_functions` by fs[inliner_shape_ok_def, LET_THM] >>
  `vs.vs_vars = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  drule_all inl_reach_aligned_operands >>
  disch_then (strip_assume_tac o BETA_RULE o REWRITE_RULE[LET_THM]) >>
  drule memory_opcode_qualifiers >> disch_then (strip_assume_tac o REWRITE_RULE[MEM, DE_MORGAN_THM]) >>
  `t.rc_inst.inst_opcode = s.rc_inst.inst_opcode` by fs[] >>
  `MEM s.rc_inst.inst_opcode
    [MLOAD;MSTORE;MSTORE8;MCOPY;CALLDATACOPY;CODECOPY;RETURNDATACOPY;
     DLOADBYTES;EXTCODECOPY;SHA3;LOG;SLOAD;TLOAD;ILOAD;SSTORE;TSTORE;ISTORE]` by metis_tac[] >>
  `s.rc_inst.inst_opcode <> PHI /\
   ~MEM s.rc_inst.inst_opcode [JMP;JNZ;PHI;INVOKE;RET;RETFMP] /\
   ~is_param_opcode s.rc_inst.inst_opcode` by fs[MEM] >>
  `!op. MEM op s.rc_inst.inst_operands ==>
    op_taint t.rc_taint (inl_map_operand w.rw_frame.if_var op) SUBSET op_taint s.rc_taint op` by
    (rpt strip_tac >>
     `inl_map_operand w.rw_frame.if_var op =
      (case op of Var v => Var (w.rw_frame.if_var v) | _ => op)` by
       (Cases_on `op` >> simp[inl_map_operand_def]) >>
     qpat_assum `_ ==> t.rc_inst.inst_operands = _ /\ _` mp_tac >>
     simp[MEM] >> disch_then (qspec_then `op` mp_tac) >> simp[]) >>
  qpat_x_assum `_ ==> t.rc_inst.inst_operands = _ /\ _` kall_tac >>
  qpat_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_reach_aligned_def]) >>
  drule_at (Pat `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`) inl_fit_boundary_value_inst >>
  disch_then (qspecl_then [`ist'`, `ist`, `id`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  drule_all_then strip_assume_tac inl_fit_distinct_local_names >>
  qhdtm_assum `inl_site_boundary`
    (strip_assume_tac o REWRITE_RULE[inl_site_boundary_def]) >>
  drule occ_frame_reachable_projection >> strip_tac >>
  drule_all_then strip_assume_tac aligned_effect_source >>
  qpat_x_assum `w.rw_activation.ia_inst = t.rc_inst` SUBST_ALL_TAC >>
  qpat_x_assum `w.rw_activation.ia_fn = t.rc_fn` SUBST_ALL_TAC >>
  qhdtm_x_assum `inl_operands_mapped`
    (assume_tac o REWRITE_RULE[inl_operands_mapped_def]) >>
  `inst_wf t.rc_inst` by
    (irule memory_mapped_inst_wf >> qexistsl_tac [`s.rc_inst`, `w.rw_frame.if_var`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `taint_ok s.rc_fn s.rc_taint s.rc_inst s.rc_state` by
    (qhdtm_assum `inliner_guarded_access` (strip_assume_tac o REWRITE_RULE[inliner_guarded_access_def]) >>
     qpat_assum `!stk PG G tn fn i st. guarded_frame_reachable _ _ _ _ _ _ _ _ _ ==> _` drule >>
     strip_tac >> first_assum ACCEPT_TAC) >>
  `ALL_DISTINCT (fn_labels t.rc_fn)` by
    (qpat_assum `wf_function t.rc_fn` (strip_assume_tac o REWRITE_RULE[wf_function_def]) >>
     first_assum ACCEPT_TAC) >>
  `inl_site_memory_agree w.rw_sites w.rw_dyn lo s.rc_taint.t_mem
    s.rc_state.vs_memory t.rc_state.vs_memory` by
    (qpat_assum `inl_R _ _ _ _ _ _ _ t.rc_state` mp_tac >>
     simp_tac std_ss [inl_R_def, LET_THM, HD] >>
     qpat_assum `w.rw_frame.if_state = s.rc_state` (PURE_ONCE_REWRITE_TAC o single) >>
     strip_tac >> first_assum ACCEPT_TAC) >>
  `inl_effect_outputs w.rw_frame w.rw_coframes s.rc_inst t.rc_inst` by
    (pure_rewrite_tac[inl_effect_outputs_def] >> rpt conj_tac
     >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >>
     rpt gen_tac >> strip_tac >> qpat_assum `!g u v. _ ==> g.if_var u <> _` irule >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
  >- (qpat_assum `t.rc_inst.inst_operands = MAP _ _` (PURE_ONCE_REWRITE_TAC o single) >>
      simp_tac std_ss [LIST_REL_MAP2] >> irule EVERY2_refl >>
      CONV_TAC (DEPTH_CONV BETA_CONV) >> first_assum ACCEPT_TAC) >>
  rpt gen_tac >> strip_tac >> drule_all_then ACCEPT_TAC aligned_effect_empty_mask_injective
QED
