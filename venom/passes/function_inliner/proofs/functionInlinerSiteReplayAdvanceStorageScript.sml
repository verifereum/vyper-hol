Theory functionInlinerSiteReplayAdvanceStorage
Ancestors
  functionInlinerSiteReplayAdvanceMemoryArgs functionInlinerSiteReplayAdvanceRanges
  functionInlinerSiteStep functionInlinerSiteRun functionInlinerSiteRel
  o1LowerDloadOccurrence o1LowerDloadGhost o1LowerDloadJointRelation ptrDiscipline pointerConfinedDefs
  contextCodegenRel codegenRel allocaFrontierBound memLocDefs venomWf venomInst venomExecSemantics
  venomState frameRelocationGuardedValues finite_map list pred_set arithmetic

Theorem inl_advance_storage_no_prov[local]:
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  active_inst fn i s /\ MEM op i.inst_operands /\
  MEM i.inst_opcode [SLOAD;TLOAD;ILOAD;SSTORE;TSTORE;ISTORE] ==>
  op_prov G op = NONE /\ op_prov H op = NONE
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `MEM i.inst_opcode [ILOAD;ISTORE]`
  >- (drule occ_frame_reachable_projection >> strip_tac >>
      drule frame_reachable_prov_support >> disch_then (qspec_then `P` mp_tac) >> simp[] >> strip_tac >>
      `fn_ptr_ok P fn /\ MEM i (fn_insts fn)` by metis_tac[EVERY_MEM, active_inst_mem_fn_insts] >>
      `!v. MEM (Var v) i.inst_operands ==> v NOTIN fn_pv P fn` by
        (qpat_x_assum `fn_ptr_ok P fn`
           (qspec_then `i` mp_tac o el 2 o CONJUNCTS o REWRITE_RULE [fn_ptr_ok_def]) >>
         fs[] >> metis_tac[]) >>
      `op_prov G op = NONE` by
        (Cases_on `op` >> simp[op_prov_def, FLOOKUP_DEF] >> fs[SUBSET_DEF] >> metis_tac[]) >>
      drule occurrence_op_erasure >> disch_then (qspec_then `op` mp_tac) >>
      simp[occurrence_param_ok_def]) >>
  `mem_read_ops i = NONE /\ mem_write_ops i = NONE /\
   ~is_pointer_preserving_op i.inst_opcode /\ ~MEM i.inst_opcode [INVOKE;LT;GT;EQ]` by
    (qpat_x_assum `MEM i.inst_opcode [SLOAD;TLOAD;ILOAD;SSTORE;TSTORE;ISTORE]` mp_tac >>
     simp[] >> strip_tac >> fs[mem_read_ops_def, mem_write_ops_def, is_pointer_preserving_op_def]) >>
  drule inl_scalar_operand_provenance >> disch_then (qspec_then `op` mp_tac) >> simp[] >> metis_tac[]
QED

Theorem inl_advance_storage_argument[local]:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  opaque_use_ok f.if_fn /\ active_inst f.if_fn i f.if_state /\
  MEM i.inst_opcode [SLOAD;TLOAD;ILOAD;SSTORE;TSTORE;ISTORE] /\ MEM op i.inst_operands /\
  occ_frame_reachable vs C stk PG f.if_prov tn f.if_fn i f.if_state n owner U B HP f.if_occ /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) f.if_occ f.if_prov /\
  eval_operand op f.if_state = SOME x ==>
  op_prov f.if_prov op = NONE /\
  ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
      word_agree_except (op_taint tn op) x y /\ (op_taint tn op = {} ==> x = y)
Proof
  strip_tac >> drule_all inl_advance_storage_no_prov >> strip_tac >>
  `~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET]` by fs[] >>
  drule_all inl_advance_memory_argument >> strip_tac >>
  qpat_x_assum `inl_value_agree _ _ _ _ _ _ _` mp_tac >>
  simp[inl_value_agree_def] >> metis_tac[word_agree_except_empty]
QED

Theorem inl_advance_storage_key[local]:
  taint_ok (fn:ir_function) tn i s /\
  ((MEM i.inst_opcode [SLOAD;TLOAD;ILOAD] /\ i.inst_operands = [a]) \/
   (MEM i.inst_opcode [SSTORE;TSTORE;ISTORE] /\ i.inst_operands = [a;w])) ==>
  op_taint tn a = {}
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `taint_ok _ _ _ _`
    (qspec_then `a` mp_tac o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >>
  Cases_on `a = w` >> fs[] >> metis_tac[]
QED

Theorem inl_advance_immutable_demand[local]:
  access_ok lo G (fn with fn_blocks := []) i s /\ op_prov G a = NONE /\
  eval_operand a s = SOME off /\
  ((i.inst_opcode = ILOAD /\ i.inst_operands = [a]) \/
   (i.inst_opcode = ISTORE /\ i.inst_operands = [a;w] /\ ?val. eval_operand w s = SOME val)) ==>
  !k. k < 32 ==> inl_memory_demand sites dyn lo {} (w2n off+k) (w2n off+k)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `w2n off + 32 <= lo` by
    (qpat_x_assum `access_ok _ _ _ _ _` mp_tac >>
     qpat_x_assum `_ \/ _` (DISJ_CASES_THEN strip_assume_tac)
     >- (simp[access_ok_def, in_revert_forward_def, lookup_block_def, FIND_thm,
              source_memory_read_ranges_def, mem_read_ops_def] >>
         strip_tac >> CCONTR_TAC >>
         `lo < w2n off + 32` by decide_tac >>
         qpat_x_assum `_ ==> ?v b sz. _` drule >> strip_tac >> gvs[op_prov_def]) >>
     simp[access_ok_def, in_revert_forward_def, lookup_block_def, FIND_thm,
          source_memory_write_ranges_def, fixed_source_write_range_def, mem_write_ops_def] >>
     strip_tac >> CCONTR_TAC >>
     `lo < w2n off + 32` by decide_tac >>
     qpat_x_assum `_ ==> ?v b sz. _` drule >> strip_tac >> gvs[op_prov_def]) >>
  rpt strip_tac >> simp[inl_memory_demand_def] >> disj1_tac >> decide_tac
QED

Theorem inl_advance_storage_read_effect[local]:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\
  MEM i.inst_opcode [SLOAD;TLOAD;ILOAD] /\ active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\ taint_ok f.if_fn tn i f.if_state /\
  occ_frame_reachable vs C stk PG f.if_prov tn f.if_fn i f.if_state n owner U B HP f.if_occ /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) f.if_occ f.if_prov /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK post) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?a v. i.inst_operands = [a] /\ i.inst_outputs = [v]` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[] >> strip_tac >>
     fs[inst_wf_def, LENGTH_EQ_NUM_compute, PULL_EXISTS]) >>
  `?key. eval_operand a f.if_state = SOME key` by
    (qpat_x_assum `step_inst_base i _ = _` mp_tac >>
     qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[] >> strip_tac >>
     simp[step_inst_base_opcode_eqs, exec_read1_def, AllCaseEqs()] >> metis_tac[]) >>
  `op_taint tn a = {}` by (irule inl_advance_storage_key >>
     map_every qexists [`f.if_fn`, `i`, `f.if_state`] >> simp[]) >>
  `MEM i.inst_opcode [SLOAD;TLOAD;ILOAD;SSTORE;TSTORE;ISTORE] /\ MEM a i.inst_operands` by fs[] >>
  `op_prov f.if_prov a = NONE /\ eval_operand (inl_map_operand f.if_var a) t = SOME key` by
    (drule_all inl_advance_storage_argument >> metis_tac[]) >>
  `eval_operands i.inst_operands f.if_state = SOME [key] /\ eval_operands j.inst_operands t = SOME [key]` by
    fs[inl_operands_mapped_def, eval_operands_def] >>
  Cases_on `i.inst_opcode = ILOAD`
  >- (`!k. k < 32 ==> inl_memory_demand sites dyn lo {} (w2n key+k) (w2n key+k)` by
        (rpt strip_tac >> irule inl_advance_immutable_demand >> metis_tac[]) >>
      irule inl_immutable_step >> metis_tac[]) >>
  irule inl_storage_step >> gvs[] >> metis_tac[]
QED

Theorem inl_advance_storage_write_effect[local]:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\
  MEM i.inst_opcode [SSTORE;TSTORE;ISTORE] /\ active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\ taint_ok f.if_fn tn i f.if_state /\
  occ_frame_reachable vs C stk PG f.if_prov tn f.if_fn i f.if_state n owner U B HP f.if_occ /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) f.if_occ f.if_prov /\
  ld_joint_geometry sites FEMPTY lo (owner::MAP (\u. u.of_owner) U) /\ lo <= dimword (:256) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites FEMPTY) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK post) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?a w. i.inst_operands = [a;w] /\ i.inst_outputs = []` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[] >> strip_tac >>
     fs[inst_wf_def, LENGTH_EQ_NUM_compute, PULL_EXISTS]) >>
  `?key x. eval_operand a f.if_state = SOME key /\ eval_operand w f.if_state = SOME x` by
    (qpat_x_assum `step_inst_base i _ = _` mp_tac >>
     qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[] >> strip_tac >>
     simp[step_inst_base_opcode_eqs, exec_write2_def, AllCaseEqs()] >> metis_tac[]) >>
  `op_taint tn a = {}` by (irule inl_advance_storage_key >>
     map_every qexists [`f.if_fn`, `i`, `f.if_state`] >> simp[]) >>
  `MEM i.inst_opcode [SLOAD;TLOAD;ILOAD;SSTORE;TSTORE;ISTORE] /\ MEM a i.inst_operands /\ MEM w i.inst_operands` by fs[] >>
  `op_prov f.if_prov a = NONE /\ eval_operand (inl_map_operand f.if_var a) t = SOME key` by
    (qpat_x_assum `eval_operand w _ = _` kall_tac >>
     drule_all inl_advance_storage_argument >> metis_tac[]) >>
  `?y. eval_operand (inl_map_operand f.if_var w) t = SOME y /\ word_agree_except (op_taint tn w) x y` by
    (qpat_x_assum `eval_operand a _ = _` kall_tac >>
     drule_all inl_advance_storage_argument >> metis_tac[]) >>
  `eval_operands i.inst_operands f.if_state = SOME [key;x] /\ eval_operands j.inst_operands t = SOME [key;y]` by
    fs[inl_operands_mapped_def, eval_operands_def] >>
  Cases_on `i.inst_opcode = ISTORE`
  >- (`!k. k < 32 ==> inl_memory_demand sites dyn lo {} (w2n key+k) (w2n key+k)` by
        (rpt strip_tac >> irule inl_advance_immutable_demand >> metis_tac[]) >>
      `!a b a' b'. inl_memory_demand sites dyn lo {} a b /\ inl_memory_demand sites dyn lo {} a' b' ==>
         (a = a' <=> b = b')` by metis_tac[inl_advance_memory_injective] >>
      irule inl_immutable_step >> metis_tac[]) >>
  irule inl_storage_step >> gvs[] >> metis_tac[]
QED

Theorem inl_advance_storage_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\
  MEM i.inst_opcode [SLOAD;TLOAD;ILOAD;SSTORE;TSTORE;ISTORE] /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\ taint_ok f.if_fn tn i f.if_state /\
  occ_frame_reachable vs C stk PG f.if_prov tn f.if_fn i f.if_state n owner U B HP f.if_occ /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) f.if_occ f.if_prov /\
  ld_joint_geometry sites FEMPTY lo (owner::MAP (\u. u.of_owner) U) /\ lo <= dimword (:256) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites FEMPTY) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t /\ step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK post) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `MEM i.inst_opcode [SLOAD;TLOAD;ILOAD]`
  >- metis_tac[inl_advance_storage_read_effect] >>
  `MEM i.inst_opcode [SSTORE;TSTORE;ISTORE]` by fs[] >>
  metis_tac[inl_advance_storage_write_effect]
QED
