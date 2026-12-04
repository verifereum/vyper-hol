Theory functionInlinerSiteReplayAdvanceMemoryWrites
Ancestors
  functionInlinerSiteReplayAdvanceMemoryArgs functionInlinerSiteReplayAdvanceRanges
  functionInlinerSiteStep functionInlinerSiteRun functionInlinerSiteRel
  o1LowerDloadOccurrence o1LowerDloadJointRelation ptrDiscipline unitShapeDefs
  frameRelocationCleanOperands
  contextCodegenRel codegenRel memLocDefs venomWf venomInst venomExecSemantics
  finite_map list pred_set arithmetic pointerConfinedDefs
  algebraicOptMainCallProofs[qualified]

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
     (a = a' <=> b = b')` by metis_tac[inl_empty_mask_injective] >>
  fs[inl_operands_mapped_def] >>
  rename1 `eval_operand (inl_map_operand f.if_var d) t = SOME dst_t` >>
  `!k. k < 32 ==> inl_memory_demand sites dyn lo {} (w2n x+k) (w2n dst_t+k)` by
    (ONCE_REWRITE_TAC[ADD_COMM] >> metis_tac[pred_setTheory.NOT_IN_EMPTY]) >>
  drule_all inl_mstore_step >> strip_tac >>
  gvs[] >> irule inl_nooutput_effect >> simp[]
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
  `~MEM i.inst_opcode [ASSIGN;MUL;SHL;SHR;SAR;MSTORE;SSTORE;TSTORE;ISTORE]` by simp[] >>
  `!op. MEM op i.inst_operands ==> op_taint tn op = {}` by
    (rpt strip_tac >> drule_all taint_ok_operand_exclusion >> simp[]) >>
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
     (a = a' <=> b = b')` by metis_tac[inl_empty_mask_injective] >>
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
  gvs[] >> irule inl_nooutput_effect >> simp[]
QED

Theorem inl_advance_clean_write_arguments[local]:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_operands_mapped f.if_var i j /\
  MEM i.inst_opcode [MSTORE8;CALLDATACOPY;CODECOPY;RETURNDATACOPY;DLOADBYTES;EXTCODECOPY] /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\
  taint_ok f.if_fn tn i f.if_state /\
  occ_frame_reachable vs C stk PG f.if_prov tn f.if_fn i f.if_state n owner U B HP f.if_occ /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) f.if_occ f.if_prov /\
  ld_joint_erasure sites B /\ ld_joint_geometry sites FEMPTY lo (owner::MAP (\u. u.of_owner) U) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t /\
  i.inst_operands = pre ++ [d] ++ suffix /\
  eval_operands pre f.if_state = SOME pre_v /\ eval_operands suffix f.if_state = SOME suf_v /\
  eval_operand d f.if_state = SOME x /\ mem_write_ops i = SOME io /\ io.iao_ofst = d /\
  MEM (w2n x,len) (source_memory_write_ranges i f.if_state) ==>
  ?y. eval_operands j.inst_operands t = SOME (pre_v ++ [y] ++ suf_v) /\
    !k. k < len ==> inl_memory_demand sites dyn lo {} (w2n x+k) (w2n y+k)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET;INVOKE;LT;GT;EQ] /\
   ~is_pointer_preserving_op i.inst_opcode /\ mem_read_ops i = NONE /\
   ~MEM i.inst_opcode [ASSIGN;MUL;SHL;SHR;SAR;MSTORE;SSTORE;TSTORE;ISTORE]` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[] >> strip_tac >>
     simp[is_pointer_preserving_op_def, mem_read_ops_def]) >>
  `!op. MEM op i.inst_operands ==> op_taint tn op = {}` by
    (rpt strip_tac >> drule_all taint_ok_operand_exclusion >> simp[]) >>
  `!op x. MEM op (pre ++ suffix) /\ eval_operand op f.if_state = SOME x ==>
     eval_operand (inl_map_operand f.if_var op) t = SOME x` by
    (rpt gen_tac >> strip_tac >>
     `MEM op i.inst_operands /\ op_taint tn op = {}` by fs[MEM_APPEND] >>
     `(FILTER ($= op) i.inst_operands = [op] ==>
      !io. mem_read_ops i = SOME io \/ mem_write_ops i = SOME io ==> io.iao_ofst <> op)` by
       (`FILTER ($= op) i.inst_operands = [op] ==> op <> d` by
           (qpat_assum `i.inst_operands = _` (pure_rewrite_tac o single) >>
            disch_tac >> drule_all inl_advance_operand_elsewhere >> simp[]) >>
        simp[] >> metis_tac[]) >>
     drule_all inl_advance_clean_memory_argument >> simp[]) >>
  `eval_operands (MAP (inl_map_operand f.if_var) pre) t = SOME pre_v /\
   eval_operands (MAP (inl_map_operand f.if_var) suffix) t = SOME suf_v` by
    metis_tac[algebraicOptMainCallProofsTheory.ao_main_eval_operands_map, MEM_APPEND] >>
  `~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET] /\ MEM d i.inst_operands /\ op_taint tn d = {}` by
    fs[MEM_APPEND] >>
  drule_all (SIMP_RULE bool_ss [] (Q.INST [`wr` |-> `T`] inl_advance_address_argument)) >> strip_tac >>
  qexists_tac `y` >>
  (conj_tac >- fs[inl_operands_mapped_def, MAP_APPEND, venomOperandPropsTheory.eval_operands_append,
                   venomStateTheory.eval_operands_def]) >>
  metis_tac[pred_setTheory.NOT_IN_EMPTY]
QED

Theorem inl_advance_clean_write_layout[local]:
  inst_wf i /\ MEM i.inst_opcode [MSTORE8;CALLDATACOPY;CODECOPY;RETURNDATACOPY;DLOADBYTES;EXTCODECOPY] /\
  step_inst_base i s = OK post ==>
  ?pre d suf pre_v x suf_v io len.
    i.inst_outputs = [] /\ i.inst_operands = pre ++ [d] ++ suf /\
    eval_operands pre s = SOME pre_v /\ eval_operand d s = SOME x /\ eval_operands suf s = SOME suf_v /\
    mem_write_ops i = SOME io /\ io.iao_ofst = d /\
    MEM (w2n x,len) (source_memory_write_ranges i s) /\
    ((i.inst_opcode = MSTORE8 /\ pre_v = [] /\ len = 1 /\ ?v. suf_v = [v]) \/
     (MEM i.inst_opcode [CALLDATACOPY;CODECOPY;RETURNDATACOPY;DLOADBYTES] /\ pre_v = [] /\
       ?a w. suf_v = [a;w] /\ len = w2n w) \/
     (i.inst_opcode = EXTCODECOPY /\ ?a b w. pre_v = [a] /\ suf_v = [b;w] /\ len = w2n w))
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `i.inst_opcode = MSTORE8`
  >- (`?d v. i.inst_operands = [d;v] /\ i.inst_outputs = []` by
        fs[inst_wf_def, LENGTH_EQ_NUM_compute, PULL_EXISTS] >>
      `?x w. eval_operand d s = SOME x /\ eval_operand v s = SOME w` by
        (qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
         simp[step_inst_base_opcode_eqs, exec_write2_def, AllCaseEqs()] >> metis_tac[]) >>
      qexistsl_tac [`[]`,`d`,`[v]`,`[]`,`x`,`[w]`] >>
      simp[venomStateTheory.eval_operands_def, mem_write_ops_def, source_memory_write_ranges_def,
           fixed_source_write_range_def]) >>
  Cases_on `i.inst_opcode = EXTCODECOPY`
  >- (`?a d b l. i.inst_operands = [a;d;b;l] /\ i.inst_outputs = []` by
        fs[inst_wf_def, LENGTH_EQ_NUM_compute, PULL_EXISTS] >>
      `?u x y w. eval_operand a s = SOME u /\ eval_operand d s = SOME x /\
                 eval_operand b s = SOME y /\ eval_operand l s = SOME w` by
        (qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
         simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]) >>
      qexistsl_tac [`[a]`,`d`,`[b;l]`,`[u]`,`x`,`[y;w]`] >>
      simp[venomStateTheory.eval_operands_def, mem_write_ops_def, source_memory_write_ranges_def,
           sized_source_write_range_def]) >>
  qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[] >> strip_tac >>
  `?d b l. i.inst_operands = [d;b;l] /\ i.inst_outputs = []` by
    fs[inst_wf_def, LENGTH_EQ_NUM_compute, PULL_EXISTS] >>
  `?x y w. eval_operand d s = SOME x /\ eval_operand b s = SOME y /\ eval_operand l s = SOME w` by
    (qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
     simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]) >>
  qexistsl_tac [`[]`,`[b;l]`,`x`,`[y;w]`] >>
  simp[venomStateTheory.eval_operands_def, mem_write_ops_def, source_memory_write_ranges_def,
       sized_source_write_range_def]
QED

Theorem inl_advance_clean_write_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_operands_mapped f.if_var i j /\ j.inst_opcode = i.inst_opcode /\ inst_wf i /\
  MEM i.inst_opcode [MSTORE8;CALLDATACOPY;CODECOPY;RETURNDATACOPY;DLOADBYTES;EXTCODECOPY] /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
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
  `!a b a' b'. inl_memory_demand sites dyn lo {} a b /\ inl_memory_demand sites dyn lo {} a' b' ==>
     (a = a' <=> b = b')` by metis_tac[inl_empty_mask_injective] >>
  drule_all inl_advance_clean_write_layout >> strip_tac >>
  drule_all inl_advance_clean_write_arguments >> strip_tac >>
  `eval_operands i.inst_operands f.if_state = SOME (pre_v ++ [x] ++ suf_v)` by
    simp[venomOperandPropsTheory.eval_operands_append, venomStateTheory.eval_operands_def] >>
  irule inl_clean_write_step >> simp[] >> fs[] >>
  qpat_assum `!k. _ ==> inl_memory_demand _ _ _ _ _ _` (qspec_then `0` mp_tac) >> simp[]
  >> (bossLib.gvs [])
QED
