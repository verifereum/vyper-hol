Theory functionInlinerSiteReplayAdvanceBinary
Ancestors
  functionInlinerSiteReplayAdvanceCode functionInlinerSiteStep functionInlinerSiteRel
  functionInlinerSiteRun ptrDiscipline pointerConfinedDefs o1LowerDloadOccurrence
  o1LowerDloadGhost o1LowerDloadJointScalar frameRelocationGuardedValues unitShapeDefs venomWf
  allocaFrontierBound venomInst venomInstProofs venomState venomExecSemantics
  finite_map list pred_set memLocDefs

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
