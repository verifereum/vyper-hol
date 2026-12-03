Theory functionInlinerSiteReplayAdvanceMemoryWrites
Ancestors
  functionInlinerSiteReplayAdvanceMemoryArgs functionInlinerSiteReplayAdvanceRanges
  functionInlinerSiteStep functionInlinerSiteRun functionInlinerSiteRel
  o1LowerDloadOccurrence o1LowerDloadJointRelation ptrDiscipline unitShapeDefs
  contextCodegenRel codegenRel memLocDefs venomWf venomInst venomExecSemantics
  finite_map list pred_set arithmetic pointerConfinedDefs

Theorem inl_advance_mstore_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_operands_mapped f.if_var i j /\ j.inst_opcode = i.inst_opcode /\ inst_wf i /\
  i.inst_opcode = MSTORE /\ active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\
  taint_ok f.if_fn tn i f.if_state /\
  occ_frame_reachable vs C stk PG f.if_prov tn f.if_fn i f.if_state n owner U B HP f.if_occ /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) f.if_occ f.if_prov /\
  ld_joint_erasure sites B /\ ld_joint_geometry sites FEMPTY lo (owner::MAP (\u. u.of_owner) U) /\
  lo <= dimword (:256) /\ (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites FEMPTY) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t /\ step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK post) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?d v. i.inst_operands = [d;v] /\ i.inst_outputs = []` by
    fs[inst_wf_def, LENGTH_EQ_NUM_compute, PULL_EXISTS] >>
  `?x w. eval_operand d f.if_state = SOME x /\ eval_operand v f.if_state = SOME w` by
    (qpat_x_assum `step_inst_base i _ = _` mp_tac >>
     simp[step_inst_base_opcode_eqs, exec_write2_def, AllCaseEqs()] >> metis_tac[]) >>
  `~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET;INVOKE;LT;GT;EQ] /\
   ~is_pointer_preserving_op i.inst_opcode /\ MEM d i.inst_operands /\ MEM v i.inst_operands` by
    simp[is_pointer_preserving_op_def] >>
  `(FILTER ($= v) i.inst_operands = [v] ==>
    !io. mem_read_ops i = SOME io \/ mem_write_ops i = SOME io ==> io.iao_ofst <> v)` by
    (Cases_on `d = v` >> simp[mem_read_ops_def, mem_write_ops_def]) >>
  drule_all inl_advance_scalar_memory_argument >> strip_tac >>
  `op_taint tn d = {}` by
    (Cases_on `d = v` >>
     qpat_assum `taint_ok _ _ _ _`
       (qspec_then `d` mp_tac o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >> fs[]) >>
  `?io. mem_write_ops i = SOME io /\ io.iao_ofst = d` by simp[mem_write_ops_def] >>
  `MEM (w2n x,32) (source_memory_write_ranges i f.if_state)` by
    simp[source_memory_write_ranges_def, fixed_source_write_range_def] >>
  `~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET]` by simp[] >>
  drule_all (SIMP_RULE bool_ss [] (Q.INST [`wr` |-> `T`] inl_advance_address_argument)) >> strip_tac >>
  `!a b a' b'. inl_memory_demand sites dyn lo {} a b /\ inl_memory_demand sites dyn lo {} a' b' ==>
     (a = a' <=> b = b')` by metis_tac[inl_advance_memory_injective] >>
  fs[inl_operands_mapped_def] >>
  rename1 `eval_operand (inl_map_operand f.if_var d) t = SOME dst_t` >>
  `!k. k < 32 ==> inl_memory_demand sites dyn lo {} (w2n x+k) (w2n dst_t+k)` by
    (ONCE_REWRITE_TAC[ADD_COMM] >> metis_tac[pred_setTheory.NOT_IN_EMPTY]) >>
  drule_all inl_mstore_step >> strip_tac >>
  gvs[] >> irule inl_advance_nooutput_effect >> simp[]
QED

Theorem inl_advance_mcopy_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_operands_mapped f.if_var i j /\ j.inst_opcode = i.inst_opcode /\ inst_wf i /\
  i.inst_opcode = MCOPY /\ active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\
  taint_ok f.if_fn tn i f.if_state /\
  occ_frame_reachable vs C stk PG f.if_prov tn f.if_fn i f.if_state n owner U B HP f.if_occ /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) f.if_occ f.if_prov /\
  ld_joint_erasure sites B /\ ld_joint_geometry sites FEMPTY lo (owner::MAP (\u. u.of_owner) U) /\
  lo <= dimword (:256) /\ (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites FEMPTY) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t /\ step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK post) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?d r l. i.inst_operands = [d;r;l] /\ i.inst_outputs = []` by
    fs[inst_wf_def, LENGTH_EQ_NUM_compute, PULL_EXISTS] >>
  `?x z sz. eval_operand d f.if_state = SOME x /\ eval_operand r f.if_state = SOME z /\
            eval_operand l f.if_state = SOME sz` by
    (qpat_x_assum `step_inst_base i _ = _` mp_tac >>
     simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]) >>
  `~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET;INVOKE;LT;GT;EQ] /\
   ~is_pointer_preserving_op i.inst_opcode /\ MEM d i.inst_operands /\ MEM r i.inst_operands /\ MEM l i.inst_operands` by
    simp[is_pointer_preserving_op_def] >>
  `(FILTER ($= l) i.inst_operands = [l] ==>
    !io. mem_read_ops i = SOME io \/ mem_write_ops i = SOME io ==> io.iao_ofst <> l)` by
    (Cases_on `d = l` >> Cases_on `r = l` >> simp[mem_read_ops_def, mem_write_ops_def] >>
     rpt strip_tac >> gvs[]) >>
  drule_all inl_advance_scalar_memory_argument >> strip_tac >>
  `!op. MEM op i.inst_operands ==> op_taint tn op = {}` by
    (qpat_x_assum `taint_ok _ _ _ _` (mp_tac o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >>
     simp[] >> metis_tac[]) >>
  `op_taint tn d = {} /\ op_taint tn r = {} /\ op_taint tn l = {}` by metis_tac[] >>
  `?dio. mem_write_ops i = SOME dio /\ dio.iao_ofst = d` by simp[mem_write_ops_def] >>
  `?rio. mem_read_ops i = SOME rio /\ rio.iao_ofst = r` by simp[mem_read_ops_def] >>
  `MEM (w2n x,w2n sz) (source_memory_write_ranges i f.if_state) /\
   MEM (w2n z,w2n sz) (source_memory_read_ranges i f.if_state)` by
    simp[source_memory_write_ranges_def, sized_source_write_range_def, source_memory_read_ranges_def] >>
  `~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET]` by simp[] >>
  drule_all (SIMP_RULE bool_ss [] (Q.INST [`wr` |-> `T`] inl_advance_address_argument)) >> strip_tac >>
  drule_all (SIMP_RULE bool_ss [] (Q.INST [`wr` |-> `F`] inl_advance_address_argument)) >> strip_tac >>
  `!a b a' b'. inl_memory_demand sites dyn lo {} a b /\ inl_memory_demand sites dyn lo {} a' b' ==>
     (a = a' <=> b = b')` by metis_tac[inl_advance_memory_injective] >>
  fs[inl_operands_mapped_def] >>
  rename1 `eval_operand (inl_map_operand f.if_var d) t = SOME dst_t` >>
  rename1 `eval_operand (inl_map_operand f.if_var r) t = SOME src_t` >>
  rename1 `eval_operand (inl_map_operand f.if_var l) t = SOME len_t` >>
  qpat_x_assum `sz = len_t` (SUBST_ALL_TAC o SYM) >>
  `!k. k < w2n sz ==> inl_memory_demand sites dyn lo {} (w2n x+k) (w2n dst_t+k)` by
    (ONCE_REWRITE_TAC[ADD_COMM] >> metis_tac[pred_setTheory.NOT_IN_EMPTY]) >>
  `!k. k < w2n sz /\ w2n z+k NOTIN tn.t_mem ==>
     inl_memory_demand sites dyn lo tn.t_mem (w2n z+k) (w2n src_t+k)` by
    (ONCE_REWRITE_TAC[ADD_COMM] >> metis_tac[]) >>
  drule_all inl_mcopy_step >> strip_tac >>
  gvs[] >> irule inl_advance_nooutput_effect >> simp[]
QED
