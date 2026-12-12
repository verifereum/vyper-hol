Theory functionInlinerSiteReachScalarBinaryInputs
Ancestors
  functionInlinerSiteFitOrdinarySupport
  functionInlinerSiteScalarStep functionInlinerSiteReachSync
  functionInlinerSiteRun functionInlinerSiteStep functionInlinerSiteRel
  functionInlinerSiteGuard functionInlinerContract functionInlinerSiteFitDynamic
  frameRawProjection contextRawReachable contextCodegenRel o1PassContract
  o1LowerDloadGhost o1LowerDloadOccurrence o1LowerDloadJointScalar
  o1LowerDloadJointRelation o1LowerDloadRelocationKernel
  frameRelocationGuardedValues lowerDloadSafetyValues
  allocaFrontierBound ptrDiscipline pointerConfinedDefs unitShapeDefs
  unitTransformDefs memLocDefs venomWf venomInst venomState
  words finite_map pred_set arithmetic list option

Theorem inl_reach_aligned_scalar_binary_inputs:
  inl_site_layout C C' id ist ist' site /\ o1_run_state_ok vs /\
  inliner_guarded_site_inv D C vs ist /\ inliner_guarded_access lo C vs /\
  inl_reach_aligned vs C C' lo D site s t w /\
  inliner_checked_reachable vs C s.rc_stack s.rc_params s.rc_prov s.rc_taint
    s.rc_fn s.rc_inst s.rc_state /\
  inliner_headroom_at C s.rc_state /\
  ~cut_safe_decode_stop s.rc_prov s.rc_taint s.rc_fn s.rc_state /\
  t.rc_inst.inst_opcode = s.rc_inst.inst_opcode ==>
  (inl_scalar_affine s.rc_inst.inst_opcode \/
   inl_scalar_compare s.rc_inst.inst_opcode \/
   inl_scalar_masked s.rc_inst.inst_opcode) ==>
  !a b x z y q.
    s.rc_inst.inst_operands = [a;b] /\
    eval_operand a w.rw_frame.if_state = SOME x /\
    eval_operand b w.rw_frame.if_state = SOME z /\
    eval_operand (inl_map_operand w.rw_frame.if_var a) t.rc_state = SOME y /\
    eval_operand (inl_map_operand w.rw_frame.if_var b) t.rc_state = SOME q ==>
    inl_scalar_binary_inputs w.rw_sites w.rw_dyn (w2n t.rc_state.vs_fmp) w.rw_frame s.rc_taint
      s.rc_inst.inst_opcode a b x z y q
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  disch_tac >> rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inliner_shape_ok C /\ ?P. EVERY (fn_ptr_ok P) C.ctx_functions` by
    metis_tac[inliner_guarded_shape_ptr] >>
  qpat_x_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_reach_aligned_def, inl_site_boundary_def,
                                     inl_reach_guarded_def, inl_reach_active_def]) >>
  `access_ok lo s.rc_prov s.rc_fn s.rc_inst s.rc_state /\
   taint_ok s.rc_fn s.rc_taint s.rc_inst s.rc_state` by
    metis_tac[inliner_guarded_access_def] >>
  drule occ_frame_reachable_projection >> strip_tac >>
  `opaque_use_ok s.rc_fn /\ MEM s.rc_inst (fn_insts s.rc_fn)` by
    metis_tac[inl_reach_source_shape] >>
  `!v. ~retpc_use_ok s.rc_inst v` by
    fs[retpc_use_ok_def, inl_scalar_affine_def, inl_scalar_compare_def, inl_scalar_masked_def] >>
  `!op v. MEM op s.rc_inst.inst_operands /\ op = Var v ==> ~retpc_var s.rc_fn v` by
    metis_tac[ld_active_operand_non_retpc] >>
  `occurrence_env_ok (dyn_floor C vs) w.rw_births
    (w.rw_owner::MAP (\u. u.of_owner) w.rw_occ_stack) w.rw_occ s.rc_prov` by
    fs[occurrence_annotation_ok_def] >>
  `!op. occurrence_param_ok (dyn_floor C vs) w.rw_births
    (w.rw_owner::MAP (\u. u.of_owner) w.rw_occ_stack)
    (op_prov w.rw_frame.if_occ op) (op_prov w.rw_frame.if_prov op)` by
    (simp[] >> metis_tac[occurrence_op_erasure]) >>
  `!op. op_prov w.rw_frame.if_prov op = NONE ==> op_prov w.rw_frame.if_occ op = NONE` by
    (gen_tac >> first_x_assum (qspec_then `op` mp_tac) >>
     Cases_on `op_prov w.rw_frame.if_occ op` >> simp[occurrence_param_ok_def] >>
     strip_tac >> simp[]) >>
  `!op x y. MEM op s.rc_inst.inst_operands /\ eval_operand op w.rw_frame.if_state = SOME x /\
             eval_operand (inl_map_operand w.rw_frame.if_var op) t.rc_state = SOME y ==>
     inl_value_agree_bounded w.rw_sites w.rw_dyn (w2n t.rc_state.vs_fmp)
       (op_prov w.rw_frame.if_occ op) (op_prov w.rw_frame.if_prov op)
       (op_taint s.rc_taint op) x y` by
    (rpt strip_tac >>
     `!v. op = Var v ==> ~retpc_var w.rw_frame.if_fn v` by metis_tac[] >>
     drule_all inl_eval_mapped_operand_bounded >> metis_tac[optionTheory.SOME_11]) >>
  `inl_value_agree_bounded w.rw_sites w.rw_dyn (w2n t.rc_state.vs_fmp)
       (op_prov w.rw_frame.if_occ a) (op_prov w.rw_frame.if_prov a)
       (op_taint s.rc_taint a) x y /\
   inl_value_agree_bounded w.rw_sites w.rw_dyn (w2n t.rc_state.vs_fmp)
       (op_prov w.rw_frame.if_occ b) (op_prov w.rw_frame.if_prov b)
       (op_taint s.rc_taint b) z q` by simp[] >>
  `MEM a s.rc_inst.inst_operands /\ MEM b s.rc_inst.inst_operands` by simp[] >>
  `eval_operand a s.rc_state = SOME x /\ eval_operand b s.rc_state = SOME z` by
    metis_tac[] >>
  `inl_scalar_affine s.rc_inst.inst_opcode \/ inl_scalar_compare s.rc_inst.inst_opcode ==>
   op_taint s.rc_taint a = {} /\ op_taint s.rc_taint b = {}` by
    (strip_tac >>
     `~MEM s.rc_inst.inst_opcode [ASSIGN; MUL; SHL; SHR; SAR; MSTORE; SSTORE; TSTORE; ISTORE]` by
       fs[inl_scalar_affine_def, inl_scalar_compare_def] >>
     metis_tac[ld_numeric_operand_untainted]) >>
  simp[inl_scalar_binary_inputs_def] >> rpt conj_tac
  >- suspend "affine"
  >- suspend "compare"
  >> suspend "masked"
QED

Resume inl_reach_aligned_scalar_binary_inputs[affine]:
  strip_tac >>
  `op_taint s.rc_taint a = {} /\ op_taint s.rc_taint b = {}` by metis_tac[] >>
  `MEM s.rc_inst.inst_opcode [ADD;SUB]` by fs[inl_scalar_affine_def, MEM] >>
  drule_all inl_fit_affine_prov >>
  simp[] >> metis_tac[]
QED

Resume inl_reach_aligned_scalar_binary_inputs[compare]:
  strip_tac >>
  `op_taint s.rc_taint a = {} /\ op_taint s.rc_taint b = {}` by metis_tac[] >>
  sg `(op_prov s.rc_prov a = NONE /\ op_prov s.rc_prov b = NONE) \/
    ?base size. op_prov s.rc_prov a = SOME (base,size) /\
      op_prov s.rc_prov b = SOME (base,size) /\ 0 < size /\
      base <= w2n x /\ w2n x <= base + size /\
      base <= w2n z /\ w2n z <= base + size`
  >- (`MEM s.rc_inst.inst_opcode [EQ;LT;GT]` by fs[inl_scalar_compare_def, MEM] >>
     drule_all inl_fit_comparison_provenance >> strip_tac >>
     metis_tac[optionTheory.SOME_11]) >>
  fs[inl_value_agree_bounded_def] >>
  pop_assum strip_assume_tac
  >- (gvs[inl_value_agree_def] >> metis_tac[word_agree_except_empty]) >>
  qpat_assum `!op. occurrence_param_ok _ _ _ _ _` (fn th =>
    MAP_EVERY (fn tm => assume_tac (Q.SPEC tm th)) [`a`,`b`]) >>
  qmatch_asmsub_rename_tac `SOME (pb0:num,extent0:num)` >>
  irule inl_fit_compare_same_prov >>
  qexistsl_tac [`w.rw_births`, `C`, `pb0`, `w.rw_dyn`,
    `op_prov w.rw_frame.if_occ a`, `op_prov w.rw_frame.if_occ b`,
    `lo`, `w.rw_owner::MAP (\u. u.of_owner) w.rw_occ_stack`,
    `s.rc_state`, `w.rw_sites`, `w.rw_activation.ia_state`, `vs`, `extent0`] >>
  gvs[] >> rpt conj_tac
  >- (fs[ld_dyn_floor_ok_def] >> metis_tac[])
  >- (fs[ld_joint_geometry_def] >> metis_tac[]) >>
  metis_tac[]
QED

Resume inl_reach_aligned_scalar_binary_inputs[masked]:
  strip_tac >>
  `~MEM s.rc_inst.inst_opcode [INVOKE; LT; GT; EQ; SETFMP] /\
   ~is_pointer_preserving_op s.rc_inst.inst_opcode /\
   mem_read_ops s.rc_inst = NONE /\ mem_write_ops s.rc_inst = NONE` by
    (gvs[inl_scalar_masked_def] >>
     simp[is_pointer_preserving_op_def, mem_read_ops_def, mem_write_ops_def]) >>
  `!op. MEM op s.rc_inst.inst_operands ==> op_prov s.rc_prov op = NONE /\
                                           op_prov w.rw_occ op = NONE` by
    (gen_tac >> strip_tac >> irule inl_annotated_scalar_operand_provenance >>
     qexistsl_tac [`w.rw_births`, `C`, `w.rw_occ_params`, `s.rc_params`,
       `w.rw_occ_stack`, `w.rw_owner`, `s.rc_fn`, `s.rc_inst`, `w.rw_next`,
       `s.rc_state`, `s.rc_stack`, `s.rc_taint`, `vs`] >>
     simp[] >> metis_tac[]) >>
  `MEM s.rc_inst.inst_opcode [SHL;SHR;SAR;MUL]` by
    (qpat_assum `inl_scalar_masked _` (ACCEPT_TAC o REWRITE_RULE[inl_scalar_masked_def])) >>
  drule_all inl_fit_masked_binary_side >>
  gvs[inl_value_agree_bounded_def, inl_value_agree_def] >> metis_tac[word_agree_except_empty]
QED

Finalise inl_reach_aligned_scalar_binary_inputs
