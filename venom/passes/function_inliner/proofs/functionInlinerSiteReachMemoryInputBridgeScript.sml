Theory functionInlinerSiteReachMemoryInputBridge
Ancestors
  functionInlinerSiteReachEffectInputs functionInlinerSiteReachOperands
  functionInlinerSiteReachSync functionInlinerSiteFitStatic
  functionInlinerSiteFitVarSupport functionInlinerSiteGuard functionInlinerSiteInv
  functionInlinerSiteRun functionInlinerSiteRel functionInlinerSiteStep
  functionInlinerContract o1PassContract o1LowerDloadOccurrence
  o1LowerDloadGhost o1LowerDloadJointScalar o1LowerDloadJointRelation
  lowerDloadDescriptorObservation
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

Theorem memory_immutable_prov[local]:
  frame_reachable vs C stk PG G tn fn i st /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\ active_inst fn i st /\
  MEM i.inst_opcode [ILOAD;ISTORE] /\ MEM a i.inst_operands ==>
  op_prov G a = NONE
Proof
  disch_then (MAP_EVERY strip_assume_tac o CONJUNCTS) >>
  drule frame_reachable_prov_support >>
  disch_then (qspec_then `P` mp_tac) >> simp[] >> strip_tac >>
  `fn_ptr_ok P fn /\ MEM i (fn_insts fn)` by
    metis_tac[EVERY_MEM, active_inst_mem_fn_insts] >>
  `!v. MEM (Var v) i.inst_operands ==> v NOTIN fn_pv P fn` by
    (qpat_assum `fn_ptr_ok P fn` mp_tac >>
     simp_tac (srw_ss()) [fn_ptr_ok_def] >> strip_tac >>
     first_x_assum (qspec_then `i` mp_tac) >> simp[] >> fs[MEM] >> metis_tac[]) >>
  Cases_on `a` >> simp[op_prov_def] >>
  fs[SUBSET_DEF, FLOOKUP_DEF] >> metis_tac[]
QED

(* Recover the source value even on empty accesses. Keep its original mask
   until the use site decides whether it needs a scalar or an offset. *)
Theorem memory_aligned_value_pair[local]:
  inl_reach_aligned vs C C' lo D site s t w /\
  (!v. a = Var v ==> IS_SOME (lookup_var v s.rc_state) /\ ~retpc_var s.rc_fn v) /\
  eval_operand (inl_map_operand w.rw_frame.if_var a) t.rc_state = SOME y ==>
  ?x. eval_operand a s.rc_state = SOME x /\
      inl_value_agree w.rw_sites w.rw_dyn
        (op_prov w.rw_occ a) (op_prov s.rc_prov a) (op_taint s.rc_taint a) x y
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inl_vars_agree w.rw_sites w.rw_dyn w.rw_frame t.rc_state /\
   w.rw_frame.if_state = s.rc_state /\ w.rw_frame.if_fn = s.rc_fn /\
   w.rw_frame.if_occ = w.rw_occ /\ w.rw_frame.if_prov = s.rc_prov /\
   w.rw_frame.if_tvar = s.rc_taint.t_var /\ s.rc_state.vs_labels = t.rc_state.vs_labels` by
    gvs[inl_reach_aligned_def, inl_site_boundary_def, inl_R_def, LET_THM] >>
  `?x. eval_operand a s.rc_state = SOME x` by
    (Cases_on `a` >> gvs[eval_operand_def, inl_map_operand_def, IS_SOME_EXISTS]) >>
  `eval_operand a w.rw_frame.if_state = SOME x /\
   w.rw_frame.if_state.vs_labels = t.rc_state.vs_labels /\
   (!v. a = Var v ==> ~retpc_var w.rw_frame.if_fn v)` by simp[] >>
  `(s.rc_taint with t_var := w.rw_frame.if_tvar) = s.rc_taint` by
    simp[taint_component_equality] >>
  drule_all inl_eval_operand >> disch_then (qspec_then `s.rc_taint` mp_tac) >>
  Cases_on `a` >> gvs[inl_map_operand_def]
QED

Theorem memory_scalar_range_low[local]:
  access_ok lo G f i st /\ ~in_revert_forward f st /\
  (if writing then mem_write_ops i else mem_read_ops i) = SOME io /\
  MEM (off,len) ((if writing then source_memory_write_ranges else source_memory_read_ranges) i st) /\
  len <> 0 /\ op_prov G io.iao_ofst = NONE ==>
  off + len <= lo
Proof
  strip_tac >> CCONTR_TAC >> `lo < off + len` by decide_tac >>
  Cases_on `writing` >> fs[access_ok_def] >>
  qpat_assum `!p n. MEM (p,n) _ /\ n <> 0 /\ lo < n+p ==> _`
    (qspecl_then [`off`, `len`] mp_tac) >>
  (impl_tac >- simp[]) >>
  disch_then strip_assume_tac >> gvs[op_prov_def]
QED

(* The block-cleared function enforces access discipline at an uncut
   forwarding position. The alignment and accessed range are not changed. *)
Theorem memory_aligned_range_bytes[local]:
  inl_reach_aligned vs C C' lo D site s t w /\
  inliner_guarded_access lo C vs /\
  (~in_revert_forward s.rc_fn s.rc_state \/ ~rfp_cut_safe_at s.rc_fn s.rc_state) /\
  (if writing then mem_write_ops s.rc_inst else mem_read_ops s.rc_inst) = SOME io /\
  MEM (w2n x,len) ((if writing then source_memory_write_ranges else source_memory_read_ranges)
     s.rc_inst s.rc_state) /\
  inl_value_agree w.rw_sites w.rw_dyn
    (op_prov w.rw_occ io.iao_ofst) (op_prov s.rc_prov io.iao_ofst) {} x y ==>
  (len <> 0 /\ op_prov s.rc_prov io.iao_ofst = NONE ==> w2n x + len <= lo) /\
  !k m. k < len /\ w2n x+k NOTIN m ==>
    inl_memory_demand w.rw_sites w.rw_dyn lo m (w2n x+k) (w2n y+k)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `access_ok lo s.rc_prov s.rc_fn s.rc_inst s.rc_state /\
   (~rfp_cut_safe_at s.rc_fn s.rc_state ==>
    access_ok lo s.rc_prov (s.rc_fn with fn_blocks := []) s.rc_inst s.rc_state)` by
    metis_tac[inl_reach_aligned_def, inl_reach_guarded_def, inliner_guarded_access_def] >>
  Cases_on `in_revert_forward s.rc_fn s.rc_state`
  >- (qabbrev_tac `f = s.rc_fn with fn_blocks := []` >>
      `access_ok lo s.rc_prov f s.rc_inst s.rc_state /\ ~in_revert_forward f s.rc_state` by
        fs[Abbr `f`, in_revert_forward_def, lookup_block_def, FIND_thm] >>
      conj_tac >- (strip_tac >> drule_all memory_scalar_range_low >> simp[]) >>
      qhdtm_x_assum `inl_reach_aligned`
        (strip_assume_tac o REWRITE_RULE[inl_reach_aligned_def, inl_site_boundary_def]) >>
      `occurrence_env_ok (dyn_floor C vs) w.rw_births
        (w.rw_owner::MAP (\u. u.of_owner) w.rw_occ_stack) w.rw_occ s.rc_prov` by
        fs[occurrence_annotation_ok_def] >>
      `!b c z. FLOOKUP w.rw_dyn (b,z) = SOME c ==>
        b+z < dimword (:256) /\ c+z < dimword (:256)` by
        (fs[inl_dynamic_geometry_def] >> metis_tac[w2n_lt, LESS_EQ_LESS_TRANS]) >>
      `len = 0 \/ (w2n x = w2n y /\ w2n x + len <= lo) \/
       (?id b c z j. FLOOKUP w.rw_sites id = SOME (b,c,z) /\
                     j+len <= z /\ w2n x = b+j /\ w2n y = c+j) \/
       (?b c z j. FLOOKUP w.rw_dyn (b,z) = SOME c /\
                  j+len <= z /\ w2n x = b+j /\ w2n y = c+j)` suffices_by
        (disch_tac >> rpt gen_tac >> strip_tac >> irule inl_range_demands >>
         conj_tac >- first_assum ACCEPT_TAC >> qexists_tac `len` >>
         conj_tac >> first_assum ACCEPT_TAC) >>
      irule inl_access_range >> goal_assum (drule_at Any) >> simp[] >>
      goal_assum (drule_at Any) >> simp[] >>
      qexistsl_tac [`f`, `s.rc_inst`, `io`, `s.rc_state`] >> simp[] >>
      Cases_on `writing` >> fs[ld_joint_geometry_def] >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >- (strip_tac >> drule_all memory_scalar_range_low >> simp[]) >>
  rpt gen_tac >> strip_tac >> irule aligned_effect_bytes >>
  rpt (goal_assum (drule_at Any)) >> simp[]
QED

Theorem inl_reach_aligned_memory_values:
  inl_site_layout C C' id ist ist' site /\ o1_run_state_ok vs /\
  inliner_guarded_site_inv D C vs ist /\ inliner_guarded_access lo C vs /\
  inl_reach_aligned vs C C' lo D site s t w /\
  MEM s.rc_inst.inst_opcode
    [MLOAD;MSTORE;MSTORE8;MCOPY;CALLDATACOPY;CODECOPY;RETURNDATACOPY;
     DLOADBYTES;EXTCODECOPY;SHA3;LOG;SLOAD;TLOAD;ILOAD;SSTORE;TSTORE;ISTORE] /\
  (~in_revert_forward s.rc_fn s.rc_state \/ ~rfp_cut_safe_at s.rc_fn s.rc_state) ==>
  (!a y. MEM a s.rc_inst.inst_operands /\
    eval_operand (inl_map_operand w.rw_frame.if_var a) t.rc_state = SOME y ==>
    ?x. eval_operand a s.rc_state = SOME x) /\
  (!a y. MEM a s.rc_inst.inst_operands /\
    eval_operand (inl_map_operand w.rw_frame.if_var a) t.rc_state = SOME y /\
    (MEM s.rc_inst.inst_opcode [ILOAD;ISTORE] \/
     (FILTER ($= a) s.rc_inst.inst_operands = [a] ==>
      !io. mem_read_ops s.rc_inst = SOME io \/ mem_write_ops s.rc_inst = SOME io ==>
           io.iao_ofst <> a)) ==>
    op_prov s.rc_prov a = NONE /\
    ?x. eval_operand a s.rc_state = SOME x /\ word_agree_except (op_taint s.rc_taint a) x y) /\
  (!writing io x y len.
    (if writing then mem_write_ops s.rc_inst else mem_read_ops s.rc_inst) = SOME io /\
    eval_operand io.iao_ofst s.rc_state = SOME x /\
    eval_operand (inl_map_operand w.rw_frame.if_var io.iao_ofst) t.rc_state = SOME y /\
    op_taint s.rc_taint io.iao_ofst = {} /\
    MEM (w2n x,len) ((if writing then source_memory_write_ranges else source_memory_read_ranges)
       s.rc_inst s.rc_state) ==>
    (len <> 0 /\ op_prov s.rc_prov io.iao_ofst = NONE ==> w2n x + len <= lo) /\
    !k m. k < len /\ w2n x+k NOTIN m ==>
      inl_memory_demand w.rw_sites w.rw_dyn lo m (w2n x+k) (w2n y+k))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule memory_opcode_qualifiers >>
  disch_then (strip_assume_tac o REWRITE_RULE[MEM, DE_MORGAN_THM]) >>
  `~MEM s.rc_inst.inst_opcode [INVOKE;LT;GT;EQ]` by simp[MEM] >>
  `?P. EVERY (fn_ptr_ok P) C.ctx_functions` by
    (qhdtm_assum `inliner_guarded_site_inv` mp_tac >>
     simp_tac (srw_ss()) [inliner_guarded_site_inv_def, EVERY_MEM] >> metis_tac[]) >>
  qhdtm_assum `inl_reach_aligned`
    (strip_assume_tac o REWRITE_RULE[inl_reach_aligned_def, inl_reach_active_def,
                                     inl_site_boundary_def]) >>
  drule occ_frame_reachable_projection >> strip_tac >>
  drule_all_then strip_assume_tac aligned_effect_source >>
  `occurrence_env_ok (dyn_floor C vs) w.rw_births
    (w.rw_owner::MAP (\u. u.of_owner) w.rw_occ_stack) w.rw_occ s.rc_prov` by
    fs[occurrence_annotation_ok_def] >>
  `!a y. MEM a s.rc_inst.inst_operands /\
    eval_operand (inl_map_operand w.rw_frame.if_var a) t.rc_state = SOME y ==>
    ?x. eval_operand a s.rc_state = SOME x /\
        inl_value_agree w.rw_sites w.rw_dyn
          (op_prov w.rw_occ a) (op_prov s.rc_prov a) (op_taint s.rc_taint a) x y` by
    (rpt gen_tac >> strip_tac >> irule memory_aligned_value_pair >> conj_tac
     >- (gen_tac >> disch_then SUBST_ALL_TAC >> conj_tac
         >- (first_x_assum drule >> first_assum ACCEPT_TAC ORELSE metis_tac[]) >>
         drule_all_then ACCEPT_TAC ld_active_operand_non_retpc) >>
     rpt (goal_assum (drule_at Any)) >> simp[]) >>
  conj_tac >- (rpt gen_tac >> strip_tac >> first_x_assum drule >> simp[] >> metis_tac[]) >>
  conj_tac
  >- (rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      `op_prov s.rc_prov a = NONE` by
        (qpat_x_assum `MEM s.rc_inst.inst_opcode [ILOAD;ISTORE] \/ _` strip_assume_tac
         >- (irule memory_immutable_prov >> rpt (goal_assum (drule_at Any)) >> metis_tac[]) >>
         drule inl_scalar_operand_provenance >> disch_then (qspec_then `a` mp_tac) >>
         (impl_tac >- metis_tac[]) >> disch_then (ACCEPT_TAC o CONJUNCT1)) >>
      `op_prov w.rw_occ a = NONE` by
        (drule occurrence_op_erasure >> disch_then (qspec_then `a` mp_tac) >>
         simp[occurrence_param_ok_def]) >>
      first_x_assum drule >> simp[inl_value_agree_def]) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `MEM io.iao_ofst s.rc_inst.inst_operands` by
    (Cases_on `writing` >> fs[] >> metis_tac[ld_descriptor_offset_operand]) >>
  `inl_value_agree w.rw_sites w.rw_dyn
    (op_prov w.rw_occ io.iao_ofst) (op_prov s.rc_prov io.iao_ofst) {} x y` by
    (first_x_assum drule >> simp[]) >>
  irule memory_aligned_range_bytes >> rpt (goal_assum (drule_at Any)) >>
  conj_tac >- (qexists_tac `writing` >> conj_tac >> first_assum ACCEPT_TAC) >>
  rpt (goal_assum (drule_at Any)) >> simp[]
QED
