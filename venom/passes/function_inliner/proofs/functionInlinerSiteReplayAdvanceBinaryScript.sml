Theory functionInlinerSiteReplayAdvanceBinary
Ancestors
  functionInlinerSiteReplayAdvanceCode functionInlinerSiteStep functionInlinerSiteRel
  functionInlinerSiteRun ptrDiscipline pointerConfinedDefs o1LowerDloadOccurrence
  o1LowerDloadGhost o1LowerDloadJointScalar frameRelocationGuardedValues unitShapeDefs venomWf
  allocaFrontierBound venomInst venomInstProofs venomState venomExecSemantics
  finite_map list pred_set memLocDefs arithmetic o1LowerDloadJointRelation

(* Fetch the two evaluated values only for a successful execution. Neither
   value needs to be equal yet: the transport may move its pointer site or
   carry the exact tracked byte mask. *)
Theorem inl_advance_binary_values:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  MEM i.inst_opcode [ADD;SUB;EQ;LT;GT;SHL;SHR;SAR;MUL] /\
  step_inst_base i f.if_state = OK post ==>
  ?a b v x z y w. i.inst_operands = [a;b] /\ i.inst_outputs = [v] /\
    j.inst_operands = [inl_map_operand f.if_var a; inl_map_operand f.if_var b] /\
    j.inst_outputs = [f.if_var v] /\ INJ f.if_var UNIV UNIV /\
    (!g u. MEM g rest /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) /\
    eval_operand a f.if_state = SOME x /\ eval_operand b f.if_state = SOME z /\
    eval_operand (inl_map_operand f.if_var a) t = SOME y /\
    eval_operand (inl_map_operand f.if_var b) t = SOME w /\
    inl_value_agree sites dyn (op_prov f.if_occ a) (op_prov f.if_prov a) (op_taint tn a) x y /\
    inl_value_agree sites dyn (op_prov f.if_occ b) (op_prov f.if_prov b) (op_taint tn b) z w
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?a b v. i.inst_operands = [a;b] /\ i.inst_outputs = [v]` by
    (qpat_x_assum `inst_wf i` mp_tac >> qpat_x_assum `MEM i.inst_opcode _` mp_tac >>
     simp[] >> strip_tac >> simp[inst_wf_def, LENGTH_EQ_NUM_compute, PULL_EXISTS]) >>
  `?x z. eval_operand a f.if_state = SOME x /\ eval_operand b f.if_state = SOME z` by
    (qpat_x_assum `step_inst_base i _ = _` mp_tac >> qpat_x_assum `MEM i.inst_opcode _` mp_tac >>
     simp[] >> strip_tac >> simp[step_inst_base_opcode_eqs, exec_pure2_def, AllCaseEqs(), PULL_EXISTS] >>
     rpt strip_tac >> simp[]) >>
  `!op v. MEM op i.inst_operands /\ op = Var v ==> ~retpc_var f.if_fn v` by
    (`!v. ~retpc_use_ok i v` by fs[retpc_use_ok_def] >>
     metis_tac[ld_active_operand_non_retpc]) >>
  `?y. eval_operand (inl_map_operand f.if_var a) t = SOME y /\
       inl_value_agree sites dyn (op_prov f.if_occ a) (op_prov f.if_prov a) (op_taint tn a) x y` by
    (irule inl_replay_value_operand >> simp[] >> metis_tac[MEM]) >>
  `?w. eval_operand (inl_map_operand f.if_var b) t = SOME w /\
       inl_value_agree sites dyn (op_prov f.if_occ b) (op_prov f.if_prov b) (op_taint tn b) z w` by
    (irule inl_replay_value_operand >> simp[] >> metis_tac[MEM]) >>
  fs[inl_effect_outputs_def, inl_operands_mapped_def] >> metis_tac[]
QED

Triviality inl_advance_affine_provenance:
  frame_reachable vs C stk PG G tn fn i s /\ EVERY (fn_ptr_ok P) C.ctx_functions /\
  active_inst fn i s /\ MEM i.inst_opcode [ADD;SUB] /\ i.inst_operands = [a;b] ==>
  op_prov G b = NONE \/ i.inst_opcode = ADD /\ op_prov G a = NONE
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule frame_reachable_prov_support >> disch_then drule >> strip_tac >>
  `affine_pointer_ops fn (ptr_roots P fn)` by fs[EVERY_MEM, fn_ptr_ok_def] >>
  `?bb. MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions` by
    (drule active_inst_mem_fn_insts >> simp[fn_insts_def, MEM_fn_insts_blocks_iff]) >>
  `i.inst_opcode = ADD \/ i.inst_opcode = SUB` by fs[] >>
  qpat_x_assum `affine_pointer_ops _ _` (mp_tac o SIMP_RULE bool_ss [affine_pointer_ops_def, LET_THM]) >>
  disch_then (qspecl_then [`bb`, `i`, `a`, `b`] mp_tac) >>
  Cases_on `a` >> Cases_on `b` >> gvs[op_prov_def, fn_pv_def, SUBSET_DEF, FLOOKUP_DEF] >>
  metis_tac[]
QED

Theorem inl_advance_affine_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\ MEM i.inst_opcode [ADD;SUB] /\
  frame_reachable vs C stk PG f.if_prov tn f.if_fn i f.if_state /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\ taint_ok f.if_fn tn i f.if_state /\
  occurrence_env_ok (dyn_floor C vs) B owners f.if_occ f.if_prov /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK post) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `MEM i.inst_opcode [ADD;SUB;EQ;LT;GT;SHL;SHR;SAR;MUL]` by fs[] >>
  drule_all inl_advance_binary_values >> strip_tac >>
  qpat_x_assum `MEM _ [ADD;SUB;EQ;LT;GT;SHL;SHR;SAR;MUL]` kall_tac >>
  drule_all inl_advance_affine_provenance >> disch_then assume_tac >>
  `op_taint tn a = {} /\ op_taint tn b = {}` by
    (conj_tac
     >- (qpat_assum `taint_ok _ _ _ _`
           (qspec_then `a` mp_tac o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >> fs[]) >>
     qpat_assum `taint_ok _ _ _ _`
       (qspec_then `b` mp_tac o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >> fs[]) >>
  `!op. op_prov f.if_prov op = NONE ==> op_prov f.if_occ op = NONE` by
    (drule occurrence_op_erasure >> simp[occurrence_param_ok_def] >>
     strip_tac >> qx_gen_tac `op` >> disch_tac >>
     first_x_assum (qspec_then `op` mp_tac) >> simp[]) >>
  simp[inl_effect_result_def, LET_THM] >>
  irule (SIMP_RULE bool_ss [LET_THM] inl_affine_step) >>
  fs[] >> metis_tac[]
QED

Theorem inl_advance_masked_binary_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\ MEM i.inst_opcode [SHL;SHR;SAR;MUL] /\
  occ_frame_reachable vs C stk PG f.if_prov tn f.if_fn i f.if_state n owner U B HP f.if_occ /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\ taint_ok f.if_fn tn i f.if_state /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) f.if_occ f.if_prov /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK post) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `MEM i.inst_opcode [ADD;SUB;EQ;LT;GT;SHL;SHR;SAR;MUL]` by fs[] >>
  drule_all inl_advance_binary_values >> strip_tac >>
  qpat_x_assum `MEM _ [ADD;SUB;EQ;LT;GT;SHL;SHR;SAR;MUL]` kall_tac >>
  `!op. MEM op i.inst_operands ==> op_prov f.if_prov op = NONE /\ op_prov f.if_occ op = NONE` by
    (rpt gen_tac >> disch_tac >>
     `mem_read_ops i = NONE /\ mem_write_ops i = NONE /\
      ~is_pointer_preserving_op i.inst_opcode /\ ~MEM i.inst_opcode [INVOKE;LT;GT;EQ]` by
       (qpat_x_assum `MEM i.inst_opcode [SHL;SHR;SAR;MUL]` mp_tac >> simp[] >> strip_tac >>
        simp[mem_read_ops_def, mem_write_ops_def, is_pointer_preserving_op_def]) >>
     drule inl_scalar_operand_provenance >> disch_then (qspec_then `op` mp_tac) >>
     simp[] >> metis_tac[]) >>
  `word_agree_except (op_taint tn a) x y /\ word_agree_except (op_taint tn b) z w` by
    (qpat_x_assum `!op. MEM op _ ==> _` mp_tac >> simp[] >> strip_tac >> fs[inl_value_agree_def]) >>
  `i.inst_opcode <> MUL ==> x = y` by
    (strip_tac >>
     `op_taint tn a = {}` by
       (qpat_assum `taint_ok _ _ _ _`
         (qspec_then `a` mp_tac o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >> fs[] >> metis_tac[]) >>
     fs[word_agree_except_empty]) >>
  `i.inst_opcode = MUL ==>
     (op_taint tn a = {} \/ op_taint tn b = {} /\ (z = 0w \/ z = 1w)) /\
     (op_taint tn b = {} \/ op_taint tn a = {} /\ (x = 0w \/ x = 1w))` by
    (strip_tac >> conj_tac
      >- (Cases_on `op_taint tn a = {}` >> simp[] >>
          qpat_assum `taint_ok _ _ _ _`
           (qspec_then `a` mp_tac o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >> simp[] >>
          strip_tac >> gvs[]) >>
     Cases_on `op_taint tn b = {}` >> simp[] >>
     qpat_assum `taint_ok _ _ _ _`
       (qspec_then `b` mp_tac o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >> simp[] >>
     strip_tac >> gvs[]) >>
  simp[inl_effect_result_def, LET_THM] >>
  irule (SIMP_RULE bool_ss [LET_THM] inl_masked_binary_step) >> fs[] >>
  simp[word_agree_except_def]
QED

Theorem inl_advance_compare_provenance[local]:
  frame_reachable vs C stk PG G tn fn i s /\ EVERY (fn_ptr_ok P) C.ctx_functions /\
  active_inst fn i s /\ MEM i.inst_opcode [EQ;LT;GT] /\ i.inst_operands = [a;b] /\
  access_ok lo G f0 i s /\ eval_operand a s = SOME x /\ eval_operand b s = SOME z ==>
  (op_prov G a = NONE /\ op_prov G b = NONE) \/
  ?base span. op_prov G a = SOME (base,span) /\ op_prov G b = SOME (base,span) /\
    0 < span /\ base <= w2n x /\ w2n x <= base + span /\
    base <= w2n z /\ w2n z <= base + span
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `op_prov G a = NONE /\ op_prov G b = NONE` >- metis_tac[] >>
  `?p. MEM p i.inst_operands /\ op_prov G p <> NONE` by (simp[] >> metis_tac[]) >>
  disj2_tac >>
  `?v. p = Var v /\ v IN FDOM G` by (Cases_on `p` >> fs[op_prov_def, FLOOKUP_DEF]) >>
  `mem_read_ops i = NONE /\ mem_write_ops i = NONE /\
   ~is_pointer_preserving_op i.inst_opcode /\ i.inst_opcode <> INVOKE` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[] >> strip_tac >>
     simp[mem_read_ops_def, mem_write_ops_def, is_pointer_preserving_op_def]) >>
  `MEM fn C.ctx_functions /\ FDOM G SUBSET fn_pv P fn` by
    (drule_then (qspec_then `P` mp_tac) frame_reachable_prov_support >> simp[]) >>
  `fn_ptr_ok P fn` by metis_tac[EVERY_MEM] >>
  `MEM i (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `ptr_use_ok P (fn_pv P fn) i` by (fs[fn_ptr_ok_def] >> metis_tac[]) >>
  `v IN fn_pv P fn` by metis_tac[SUBSET_DEF] >>
  `?u w. i.inst_operands = [Var u; Var w]` by
    (qpat_x_assum `ptr_use_ok _ _ _`
       (qspec_then `v` mp_tac o CONJUNCT2 o REWRITE_RULE [ptr_use_ok_def]) >>
     asm_rewrite_tac[optionTheory.NOT_SOME_NONE, optionTheory.NOT_NONE_SOME] >> metis_tac[]) >>
  `i.inst_opcode = LT \/ i.inst_opcode = GT \/ i.inst_opcode = EQ` by fs[] >>
  qpat_x_assum `access_ok _ _ _ _ _`
    (qspecl_then [`u`,`w`] mp_tac o CONJUNCT2 o REWRITE_RULE [access_ok_def]) >>
  gvs[op_prov_def, FLOOKUP_DEF] >> metis_tac[]
QED

Theorem inl_advance_compare_values[local]:
  occurrence_env_ok (dyn_floor C vs) B owners f.if_occ f.if_prov /\
  ld_joint_erasure sites B /\ ld_joint_geometry sites FEMPTY lo owners /\ lo <= dimword (:256) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites FEMPTY) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t /\
  inl_value_agree sites dyn (op_prov f.if_occ a) (op_prov f.if_prov a) {} x y /\
  inl_value_agree sites dyn (op_prov f.if_occ b) (op_prov f.if_prov b) {} z w /\
  (op_prov f.if_prov a = NONE /\ op_prov f.if_prov b = NONE \/
   ?base span. op_prov f.if_prov a = SOME (base,span) /\ op_prov f.if_prov b = SOME (base,span) /\
     0 < span /\ base <= w2n x /\ w2n x <= base + span /\ base <= w2n z /\ w2n z <= base + span) ==>
  (x = z <=> y = w) /\ (w2n x < w2n z <=> w2n y < w2n w) /\ (w2n z < w2n x <=> w2n w < w2n y)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `!op. occurrence_param_ok (dyn_floor C vs) B owners (op_prov f.if_occ op) (op_prov f.if_prov op)` by
    metis_tac[occurrence_op_erasure] >>
  qpat_x_assum `_ \/ ?base span. _` strip_assume_tac
  >- (first_x_assum (fn th => MAP_EVERY mp_tac [Q.SPEC `a` th,Q.SPEC `b` th]) >>
      simp[occurrence_param_ok_def] >> rpt strip_tac >>
      fs[inl_value_agree_def] >> imp_res_tac word_agree_except_empty >> gvs[]) >>
  `ld_dyn_floor_ok (dyn_floor C vs) lo sites (FEMPTY : (num # num) |-> (num # num))` by
    (Cases_on `ctx_has_dalloca C` >> simp[] >>
     fs[dyn_floor_def, ld_dyn_floor_ok_def, ld_joint_geometry_def] >> metis_tac[LESS_IMP_LESS_OR_EQ]) >>
  `!b c z. FLOOKUP dyn (b,z) = SOME c ==> b+z < dimword (:256) /\ c+z < dimword (:256)` by
    (qpat_x_assum `inl_dynamic_geometry _ _ _ _`
      (assume_tac o CONJUNCT1 o REWRITE_RULE [inl_dynamic_geometry_def]) >>
     rpt gen_tac >> strip_tac >> first_x_assum drule >> strip_tac >>
     metis_tac[wordsTheory.w2n_lt, LESS_EQ_LESS_TRANS]) >>
  rename1 `op_prov f.if_prov a = SOME (base_addr,span)` >>
  `occurrence_param_ok (dyn_floor C vs) B owners (op_prov f.if_occ a) (SOME (base_addr,span)) /\
   occurrence_param_ok (dyn_floor C vs) B owners (op_prov f.if_occ b) (SOME (base_addr,span))` by metis_tac[] >>
  `inl_value_agree sites dyn (op_prov f.if_occ a) (SOME (base_addr,span)) {} x y /\
   inl_value_agree sites dyn (op_prov f.if_occ b) (SOME (base_addr,span)) {} z w` by fs[] >>
  irule inl_same_site_comparisons >>
  map_every qexists_tac [`B`, `base_addr`, `dyn`, `dyn_floor C vs`, `op_prov f.if_occ a`,
                         `op_prov f.if_occ b`, `lo`, `owners`, `sites`, `span`] >>
  fs[ld_dyn_floor_ok_def] >> metis_tac[]
QED

Theorem inl_advance_compare_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\ MEM i.inst_opcode [EQ;LT;GT] /\
  frame_reachable vs C stk PG f.if_prov tn f.if_fn i f.if_state /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\ access_ok lo f.if_prov f0 i f.if_state /\
  taint_ok f.if_fn tn i f.if_state /\
  occurrence_env_ok (dyn_floor C vs) B owners f.if_occ f.if_prov /\
  ld_joint_erasure sites B /\ ld_joint_geometry sites FEMPTY lo owners /\ lo <= dimword (:256) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites FEMPTY) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK post) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `MEM i.inst_opcode [ADD;SUB;EQ;LT;GT;SHL;SHR;SAR;MUL]` by fs[] >>
  drule_all inl_advance_binary_values >> strip_tac >>
  qpat_x_assum `MEM _ [ADD;SUB;EQ;LT;GT;SHL;SHR;SAR;MUL]` kall_tac >>
  drule_all inl_advance_compare_provenance >> disch_then assume_tac >>
  `op_taint tn a = {} /\ op_taint tn b = {}` by
    (conj_tac
     >- (qpat_assum `taint_ok _ _ _ _`
           (qspec_then `a` mp_tac o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >> fs[]) >>
     qpat_assum `taint_ok _ _ _ _`
       (qspec_then `b` mp_tac o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >> fs[]) >>
  `inl_value_agree sites dyn (op_prov f.if_occ a) (op_prov f.if_prov a) {} x y /\
   inl_value_agree sites dyn (op_prov f.if_occ b) (op_prov f.if_prov b) {} z w` by fs[] >>
  drule_all inl_advance_compare_values >> strip_tac >>
  simp[inl_effect_result_def, LET_THM] >>
  irule (SIMP_RULE bool_ss [LET_THM] inl_compare_step) >> fs[]
QED
