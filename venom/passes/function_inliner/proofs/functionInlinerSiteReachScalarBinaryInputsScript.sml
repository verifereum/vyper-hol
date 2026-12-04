Theory functionInlinerSiteReachScalarBinaryInputs
Ancestors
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

Theorem scalar_active_source[local]:
  inliner_shape_ok C /\ EVERY (fn_ptr_ok P) C.ctx_functions /\
  frame_reachable vs C stk PG G tn fn i st ==>
  opaque_use_ok fn /\ fn_ptr_ok P fn /\ FDOM G SUBSET fn_pv P fn
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `EVERY wf_function C.ctx_functions /\ ctx_wf C` by
    (fs[inliner_shape_ok_def, LET_THM, o1_ctx_shape_def, ctx_wf_def,
        ctx_distinct_fn_names_def, ctx_has_entry_def, ctx_fn_names_def,
        reachable_ctx_def, MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  `MEM fn (reachable_ctx C).ctx_functions` by metis_tac[functionInlinerSiteShapeTheory.raw_prefix_in_reachable_ctx] >>
  drule_at (Pat `frame_reachable _ _ _ _ _ _ _ _ _`) frame_reachable_prov_support >>
  disch_then (qspec_then `P` mp_tac) >> simp[] >> strip_tac >>
  fs[inliner_shape_ok_def, LET_THM, EVERY_MEM] >> metis_tac[]
QED

Theorem scalar_evaluated_agreement[local]:
  inl_R lo D tn sites dyn clones (f::fs) t /\ f.if_tvar = tn.t_var /\
  (!v. op = Var v ==> ~retpc_var f.if_fn v) /\
  eval_operand op f.if_state = SOME x /\
  eval_operand (inl_map_operand f.if_var op) t = SOME y ==>
  inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op)
    (op_taint tn op) x y
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inl_vars_agree sites dyn f t /\ f.if_state.vs_labels = t.vs_labels` by
    fs[inl_R_def, LET_THM] >>
  `(tn with t_var := f.if_tvar) = tn` by simp[taint_component_equality] >>
  drule_all inl_eval_operand >> disch_then (qspec_then `tn` mp_tac) >>
  Cases_on `op` >> gvs[inl_map_operand_def]
QED

Theorem scalar_affine_nonpointer[local]:
  fn_ptr_ok P fn /\ FDOM G SUBSET fn_pv P fn /\ active_inst fn i st /\
  inl_scalar_affine i.inst_opcode /\ i.inst_operands = [a;b] ==>
  op_prov G b = NONE \/ i.inst_opcode = ADD /\ op_prov G a = NONE
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `?bb. MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions` by
    (fs[active_inst_def] >> metis_tac[EL_MEM]) >>
  `(!u v. a = Var u /\ b = Var v /\ u IN fn_pv P fn ==> v NOTIN fn_pv P fn) /\
   (i.inst_opcode = SUB ==> !v. b = Var v ==> v NOTIN fn_pv P fn)` by
    (fs[inl_scalar_affine_def, fn_ptr_ok_def, affine_pointer_ops_def, fn_pv_def, LET_THM] >>
     metis_tac[]) >>
  Cases_on `b` >> simp[op_prov_def, FLOOKUP_DEF] >>
  Cases_on `a` >> fs[op_prov_def, FLOOKUP_DEF, SUBSET_DEF, inl_scalar_affine_def] >>
  metis_tac[]
QED

Theorem scalar_compare_source[local]:
  ptr_use_ok P pv i /\ FDOM G SUBSET pv /\ access_ok lo G fn i st /\
  inl_scalar_compare i.inst_opcode /\ i.inst_operands = [a;b] /\
  eval_operand a st = SOME x /\ eval_operand b st = SOME z ==>
  (op_prov G a = NONE /\ op_prov G b = NONE) \/
  ?base size. op_prov G a = SOME (base,size) /\ op_prov G b = SOME (base,size) /\
    0 < size /\ base <= w2n x /\ w2n x <= base + size /\
    base <= w2n z /\ w2n z <= base + size
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `op_prov G a = NONE /\ op_prov G b = NONE` >> simp[] >>
  `?v. MEM (Var v) i.inst_operands /\ v IN FDOM G` by
    (Cases_on `a` >> Cases_on `b` >> fs[op_prov_def, FLOOKUP_DEF] >> metis_tac[]) >>
  `v IN pv` by fs[SUBSET_DEF] >>
  `mem_read_ops i = NONE /\ mem_write_ops i = NONE /\
   i.inst_opcode <> INVOKE /\ ~is_pointer_preserving_op i.inst_opcode` by
    (gvs[inl_scalar_compare_def] >>
     simp[mem_read_ops_def, mem_write_ops_def, is_pointer_preserving_op_def]) >>
  `?u w. i.inst_operands = [Var u; Var w]` by
    (qpat_assum `ptr_use_ok _ _ _` (mp_tac o REWRITE_RULE[ptr_use_ok_def]) >>
     simp[] >> disch_then (qspec_then `v` mp_tac) >>
     qpat_x_assum `MEM (Var v) _` mp_tac >> simp[] >> metis_tac[]) >>
  qpat_x_assum `access_ok _ _ _ _ _` (mp_tac o CONJUNCT2 o REWRITE_RULE[access_ok_def]) >>
  disch_then (qspecl_then [`u`, `w`] mp_tac) >>
  qpat_x_assum `MEM (Var v) _` mp_tac >>
  gvs[inl_scalar_compare_def, op_prov_def] >> metis_tac[]
QED

Theorem scalar_compare_relocated[local]:
  inl_value_agree sites dyn h1 (SOME (b,sz)) {} x y /\
  inl_value_agree sites dyn h2 (SOME (b,sz)) {} z q /\
  occurrence_param_ok (dyn_floor C vs) B owners h1 (SOME (b,sz)) /\
  occurrence_param_ok (dyn_floor C vs) B owners h2 (SOME (b,sz)) /\
  ld_joint_erasure sites B /\ ld_joint_geometry sites (FEMPTY : (num # num) |-> (num # num)) lo owners /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites (FEMPTY : (num # num) |-> (num # num))) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn st tt /\
  0 < sz /\ b <= w2n x /\ w2n x <= b + sz /\ b <= w2n z /\ w2n z <= b + sz ==>
  (x = z <=> y = q) /\ (w2n x < w2n z <=> w2n y < w2n q) /\
  (w2n z < w2n x <=> w2n q < w2n y)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `!base size c. FLOOKUP dyn (base,size) = SOME c ==>
     base+size < dimword (:256) /\ c+size < dimword (:256)` by
    (fs[inl_dynamic_geometry_def] >> metis_tac[w2n_lt, LESS_EQ_LESS_TRANS]) >>
  `ld_dyn_floor_ok (dyn_floor C vs) lo sites (FEMPTY : (num # num) |-> (num # num))` by
    (Cases_on `ctx_has_dalloca C`
     >- metis_tac[] >>
     `?id. h1 = SOME id` by
       (Cases_on `h1` >> gvs[dyn_floor_def, occurrence_param_ok_def] >> decide_tac) >>
     `?b1 c sz1. FLOOKUP sites id = SOME (b1,c,sz1)` by
       fs[inl_value_agree_def, ld_value_agree_pointer] >>
     fs[dyn_floor_def, ld_dyn_floor_ok_def, ld_joint_geometry_def] >>
     `lo <= b1 /\ b1 + sz1 < dimword (:256)` by metis_tac[] >>
     conj_tac >- decide_tac >> rpt strip_tac >>
     metis_tac[LESS_IMP_LESS_OR_EQ]) >>
  irule inl_same_site_comparisons >>
  qexistsl_tac [`B`, `b`, `dyn`, `dyn_floor C vs`, `h1`, `h2`, `lo`, `owners`, `sites`, `sz`] >>
  fs[ld_dyn_floor_ok_def, ld_joint_geometry_def] >> metis_tac[]
QED

Theorem scalar_masked_selectors[local]:
  taint_ok fn tn i st /\ inl_scalar_masked i.inst_opcode /\
  i.inst_operands = [a;b] /\ eval_operand a st = SOME x /\ eval_operand b st = SOME z ==>
  (i.inst_opcode <> MUL ==> op_taint tn a = {}) /\
  (i.inst_opcode = MUL ==>
    (op_taint tn a = {} \/ (op_taint tn b = {} /\ (z = 0w \/ z = 1w))) /\
    (op_taint tn b = {} \/ (op_taint tn a = {} /\ (x = 0w \/ x = 1w))))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `taint_ok _ _ _ _`
    (assume_tac o CONJUNCT1 o REWRITE_RULE[taint_ok_def]) >>
  Cases_on `i.inst_opcode = MUL`
  >- (simp[] >> conj_tac
      >- (first_x_assum (qspec_then `a` mp_tac) >> simp[] >>
          metis_tac[optionTheory.SOME_11]) >>
      first_x_assum (qspec_then `b` mp_tac) >> simp[] >>
      metis_tac[optionTheory.SOME_11]) >>
  gvs[inl_scalar_masked_def] >>
  first_x_assum (qspec_then `a` mp_tac) >> simp[] >> metis_tac[]
QED

Theorem inl_reach_aligned_scalar_binary_inputs:
  inl_site_layout C C' id ist ist' site /\ o1_run_state_ok vs /\
  inliner_guarded_site_inv D C vs ist /\ inliner_guarded_access lo C vs /\
  inl_reach_aligned vs C C' lo D site s t w /\ t.rc_inst.inst_opcode = s.rc_inst.inst_opcode ==>
  (inl_scalar_affine s.rc_inst.inst_opcode \/
   inl_scalar_compare s.rc_inst.inst_opcode \/
   inl_scalar_masked s.rc_inst.inst_opcode) ==>
  !a b x z y q.
    s.rc_inst.inst_operands = [a;b] /\
    eval_operand a w.rw_frame.if_state = SOME x /\
    eval_operand b w.rw_frame.if_state = SOME z /\
    eval_operand (inl_map_operand w.rw_frame.if_var a) t.rc_state = SOME y /\
    eval_operand (inl_map_operand w.rw_frame.if_var b) t.rc_state = SOME q ==>
    inl_scalar_binary_inputs w.rw_sites w.rw_dyn w.rw_frame s.rc_taint
      s.rc_inst.inst_opcode a b x z y q
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  disch_tac >> rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inliner_shape_ok C /\ ?P. EVERY (fn_ptr_ok P) C.ctx_functions` by
    (fs[inliner_guarded_site_inv_def, EVERY_MEM] >> metis_tac[]) >>
  qpat_x_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_reach_aligned_def, inl_site_boundary_def,
                                     inl_reach_guarded_def, inl_reach_active_def]) >>
  `access_ok lo s.rc_prov s.rc_fn s.rc_inst s.rc_state /\
   taint_ok s.rc_fn s.rc_taint s.rc_inst s.rc_state` by
    metis_tac[inliner_guarded_access_def] >>
  drule occ_frame_reachable_projection >> strip_tac >>
  drule_all scalar_active_source >> strip_tac >>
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
     inl_value_agree w.rw_sites w.rw_dyn
       (op_prov w.rw_frame.if_occ op) (op_prov w.rw_frame.if_prov op)
       (op_taint s.rc_taint op) x y` by
    (rpt strip_tac >> irule scalar_evaluated_agreement >>
     `!v. op = Var v ==> ~retpc_var w.rw_frame.if_fn v` by metis_tac[] >>
     simp[] >> metis_tac[]) >>
  `inl_value_agree w.rw_sites w.rw_dyn
       (op_prov w.rw_frame.if_occ a) (op_prov w.rw_frame.if_prov a)
       (op_taint s.rc_taint a) x y /\
   inl_value_agree w.rw_sites w.rw_dyn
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
  drule_all scalar_affine_nonpointer >>
  simp[] >> metis_tac[]
QED

Resume inl_reach_aligned_scalar_binary_inputs[compare]:
  strip_tac >>
  `op_taint s.rc_taint a = {} /\ op_taint s.rc_taint b = {}` by metis_tac[] >>
  `ptr_use_ok P (fn_pv P s.rc_fn) s.rc_inst` by
    (fs[fn_ptr_ok_def] >> metis_tac[active_inst_mem_fn_insts]) >>
  drule_all scalar_compare_source >> strip_tac
  >- (gvs[inl_value_agree_def] >> metis_tac[word_agree_except_empty]) >>
  qmatch_asmsub_rename_tac `SOME (pb0:num,extent0:num)` >>
  irule scalar_compare_relocated >>
  qexistsl_tac [`w.rw_births`, `C`, `pb0`, `w.rw_dyn`,
    `op_prov w.rw_frame.if_occ a`, `op_prov w.rw_frame.if_occ b`,
    `lo`, `w.rw_owner::MAP (\u. u.of_owner) w.rw_occ_stack`,
    `w.rw_sites`, `s.rc_state`, `extent0`, `w.rw_activation.ia_state`, `vs`] >>
  gvs[] >> metis_tac[]
QED

Resume inl_reach_aligned_scalar_binary_inputs[masked]:
  strip_tac >>
  `~MEM s.rc_inst.inst_opcode [INVOKE; LT; GT; EQ] /\
   ~is_pointer_preserving_op s.rc_inst.inst_opcode /\
   mem_read_ops s.rc_inst = NONE /\ mem_write_ops s.rc_inst = NONE` by
    (gvs[inl_scalar_masked_def] >>
     simp[is_pointer_preserving_op_def, mem_read_ops_def, mem_write_ops_def]) >>
  `!op. MEM op s.rc_inst.inst_operands ==> op_prov s.rc_prov op = NONE /\
                                           op_prov w.rw_occ op = NONE` by
    (gen_tac >> strip_tac >> irule inl_scalar_operand_provenance >>
     qexistsl_tac [`w.rw_births`, `C`, `w.rw_occ_params`, `s.rc_params`,
       `w.rw_occ_stack`, `w.rw_owner`, `s.rc_fn`, `s.rc_inst`, `w.rw_next`,
       `s.rc_state`, `s.rc_stack`, `s.rc_taint`, `vs`] >>
     simp[] >> metis_tac[]) >>
  drule_all scalar_masked_selectors >>
  gvs[inl_value_agree_def] >> metis_tac[word_agree_except_empty]
QED

Finalise inl_reach_aligned_scalar_binary_inputs
