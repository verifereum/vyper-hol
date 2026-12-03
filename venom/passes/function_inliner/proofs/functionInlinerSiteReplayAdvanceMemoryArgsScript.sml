Theory functionInlinerSiteReplayAdvanceMemoryArgs
Ancestors
  functionInlinerSiteReplayAdvanceCode functionInlinerSiteReplayAdvanceRanges
  functionInlinerSiteStep functionInlinerSiteRun functionInlinerSiteRel
  o1LowerDloadOccurrence o1LowerDloadJointScalar o1LowerDloadJointRelation ptrDiscipline
  unitShapeDefs contextCodegenRel venomExecSemantics venomInst venomWf venomState
  frameRelocationGuardedValues finite_map list pred_set arithmetic

Theorem inl_advance_nooutput_effect:
  i.inst_outputs = [] /\ f.if_tvar = tn.t_var /\
  inl_R lo D (step_taint i f.if_state post tn) sites dyn clone_ids ((f with if_state := post)::rest) tp ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK post) (OK tp)
Proof
  strip_tac >> simp[inl_effect_result_def, LET_THM] >>
  `((f with if_state := post) =
    f with <|if_state := post; if_occ := occurrence_step f.if_owner HP f.if_occ i post;
             if_prov := step_prov PG f.if_prov i post;
             if_tvar := (step_taint i f.if_state post tn).t_var|>)` suffices_by metis_tac[] >>
  simp[inl_frame_component_equality, occurrence_step_def, step_prov_def, set_prov_def,
       step_taint_def, set_var_taint_def, DRESTRICT_UNIV]
QED

Theorem inl_advance_memory_argument:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  opaque_use_ok f.if_fn /\ active_inst f.if_fn i f.if_state /\
  ~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET] /\ MEM op i.inst_operands /\
  eval_operand op f.if_state = SOME x ==>
  ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
      inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op) (op_taint tn op) x y
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `!v. ~retpc_use_ok i v` by fs[retpc_use_ok_def] >>
  irule inl_replay_value_operand >> simp[] >> metis_tac[ld_active_operand_non_retpc]
QED

Theorem inl_advance_scalar_memory_argument:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  opaque_use_ok f.if_fn /\ active_inst f.if_fn i f.if_state /\
  ~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET;INVOKE;LT;GT;EQ] /\
  ~is_pointer_preserving_op i.inst_opcode /\ MEM op i.inst_operands /\
  occ_frame_reachable vs C stk PG f.if_prov tn f.if_fn i f.if_state n owner U B HP f.if_occ /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) f.if_occ f.if_prov /\
  (FILTER ($= op) i.inst_operands = [op] ==>
    !io. mem_read_ops i = SOME io \/ mem_write_ops i = SOME io ==> io.iao_ofst <> op) /\
  eval_operand op f.if_state = SOME x ==>
  ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
      word_agree_except (op_taint tn op) x y /\ (op_taint tn op = {} ==> x = y)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET]` by fs[] >>
  drule_all inl_advance_memory_argument >> strip_tac >>
  `op_prov f.if_prov op = NONE /\ op_prov f.if_occ op = NONE` by
    (drule inl_scalar_operand_provenance >> disch_then (qspec_then `op` mp_tac) >> fs[] >> metis_tac[]) >>
  fs[inl_value_agree_def] >> metis_tac[word_agree_except_empty]
QED

Theorem inl_advance_mload_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inst_wf i /\ i.inst_opcode = MLOAD /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\
  taint_ok f.if_fn tn i f.if_state /\ occurrence_env_ok fl B owners f.if_occ f.if_prov /\
  ld_joint_erasure sites B /\ ld_joint_geometry sites FEMPTY lo owners /\
  inl_dynamic_geometry fl dyn f.if_state t /\ step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK post) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?op v. i.inst_operands = [op] /\ i.inst_outputs = [v]` by
    fs[inst_wf_def, LENGTH_EQ_NUM_compute, PULL_EXISTS] >>
  `?x. eval_operand op f.if_state = SOME x` by
    (qpat_x_assum `step_inst_base i _ = _` mp_tac >>
     simp[step_inst_base_opcode_eqs, exec_read1_def, AllCaseEqs()] >> metis_tac[]) >>
  `~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET] /\ MEM op i.inst_operands` by simp[] >>
  drule_all inl_advance_memory_argument >> strip_tac >>
  `op_taint tn op = {}` by
    (qpat_assum `taint_ok _ _ _ _`
       (qspec_then `op` mp_tac o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >> simp[]) >>
  `?io. mem_read_ops i = SOME io /\ io.iao_ofst = op` by simp[memLocDefsTheory.mem_read_ops_def] >>
  `MEM (w2n x,32) (source_memory_read_ranges i f.if_state)` by simp[source_memory_read_ranges_def] >>
  `inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op) {} x y` by fs[] >>
  `!k mask. k < 32 /\ w2n x+k NOTIN mask ==>
     inl_memory_demand sites dyn lo mask (w2n x+k) (w2n y+k)` by
    (rpt strip_tac >> irule (SIMP_RULE bool_ss [] (Q.INST [`wr` |-> `F`] inl_advance_direction_demands)) >>
     (conj_tac >- first_assum ACCEPT_TAC) >>
     qexistsl_tac [`B`, `f.if_prov`, `f.if_occ`, `fl`, `f.if_fn`, `i`, `io`,
                   `32`, `op`, `owners`, `f.if_state`, `t`] >> fs[ld_joint_geometry_def] >> metis_tac[]) >>
  fs[inl_effect_outputs_def, inl_operands_mapped_def] >>
  `!k. k < 32 /\ w2n x+k NOTIN tn.t_mem ==>
     inl_memory_demand sites dyn lo tn.t_mem (w2n x+k) (w2n y+k)` by
    (ONCE_REWRITE_TAC[ADD_COMM] >> metis_tac[]) >>
  drule_all (SIMP_RULE bool_ss [LET_THM] inl_mload_step) >>
  simp[inl_effect_result_def, LET_THM]
QED

(* An address is justified by an actual source range, not by a numeric bound
   on the target address alone. Return the mapped evaluation and a demand for
   every observed byte, with the consumer selecting the old taint mask. *)
Theorem inl_advance_address_argument:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  opaque_use_ok f.if_fn /\ active_inst f.if_fn i f.if_state /\
  ~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET] /\ MEM op i.inst_operands /\
  eval_operand op f.if_state = SOME x /\ op_taint tn op = {} /\
  MEM (w2n x,len) ((if wr then source_memory_write_ranges else source_memory_read_ranges) i f.if_state) /\
  (if wr then mem_write_ops else mem_read_ops) i = SOME io /\ io.iao_ofst = op /\
  access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\
  occurrence_env_ok fl B owners f.if_occ f.if_prov /\ ld_joint_erasure sites B /\
  ld_joint_geometry sites FEMPTY lo owners /\ inl_dynamic_geometry fl dyn f.if_state t ==>
  ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
      !k mask. k < len /\ w2n x+k NOTIN mask ==>
        inl_memory_demand sites dyn lo mask (w2n x+k) (w2n y+k)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_advance_memory_argument >> strip_tac >>
  qexists_tac `y` >> (conj_tac >- first_assum ACCEPT_TAC) >>
  rpt strip_tac >> irule inl_advance_direction_demands >>
  (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl_tac [`B`, `f.if_prov`, `f.if_occ`, `fl`, `f.if_fn`, `i`, `io`,
                `len`, `op`, `owners`, `f.if_state`, `t`, `wr`] >>
  fs[ld_joint_geometry_def] >> metis_tac[]
QED

(* On an operand position outside the access slots, an equal address operand
   would occur twice. Thus the syntactic singleton requirement is sufficient
   even when the instruction names the same variable in multiple positions. *)
Theorem inl_advance_operand_elsewhere:
  MEM op (pre ++ post) /\ FILTER ($= op) (pre ++ [d] ++ post) = [op] ==> op <> d
Proof
  Cases_on `op = d` >> simp[rich_listTheory.FILTER_APPEND] >> gvs[] >>
  Cases_on `FILTER ($= d) pre` >> Cases_on `FILTER ($= d) post` >> gvs[] >>
  fs[FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[]
QED

Theorem inl_advance_eval_operands_map:
  !ops vals. eval_operands ops s = SOME vals /\
    (!op x. MEM op ops /\ eval_operand op s = SOME x ==> eval_operand (m op) t = SOME x) ==>
    eval_operands (MAP m ops) t = SOME vals
Proof
  Induct >> simp[eval_operands_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem inl_advance_clean_memory_argument:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  opaque_use_ok f.if_fn /\ active_inst f.if_fn i f.if_state /\
  ~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET;INVOKE;LT;GT;EQ] /\
  ~is_pointer_preserving_op i.inst_opcode /\ MEM op i.inst_operands /\
  occ_frame_reachable vs C stk PG f.if_prov tn f.if_fn i f.if_state n owner U B HP f.if_occ /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) f.if_occ f.if_prov /\
  (FILTER ($= op) i.inst_operands = [op] ==>
    !io. mem_read_ops i = SOME io \/ mem_write_ops i = SOME io ==> io.iao_ofst <> op) /\
  eval_operand op f.if_state = SOME x /\ op_taint tn op = {} ==>
  eval_operand (inl_map_operand f.if_var op) t = SOME x
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_advance_scalar_memory_argument >> strip_tac >> gvs[]
QED
