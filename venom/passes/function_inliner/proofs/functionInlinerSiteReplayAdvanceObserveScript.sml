Theory functionInlinerSiteReplayAdvanceObserve
Ancestors
  functionInlinerSiteReplayAdvanceMemoryArgs functionInlinerSiteStep functionInlinerSiteRel
  o1LowerDloadOccurrence o1LowerDloadRangeTransport ptrDiscipline contextCodegenRel pointerConfinedDefs
  memLocDefs venomWf venomInst venomExecSemantics venomState frameRelocationDemand
  finite_map list pred_set arithmetic

Theorem inl_advance_request_scope:
  taint_within D C vs /\ frame_reachable vs C stk PG G tn fn i s /\
  active_inst fn i s /\ i.inst_opcode <> INVOKE /\ step_inst_base i s = OK post ==>
  inl_effect_request_scope D tn s (OK post)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `step_inst 0 C i s = OK post` by simp[step_inst_non_invoke] >>
  simp[inl_effect_request_scope_def] >> strip_tac >>
  qpat_x_assum `taint_within _ _ _` (mp_tac o CONJUNCT1 o REWRITE_RULE [taint_within_def]) >>
  metis_tac[]
QED

Theorem inl_advance_observed_clean:
  taint_ok (fn:ir_function) tn i s /\
  MEM i.inst_opcode [SHA3;LOG;CREATE;CREATE2;CALL;STATICCALL;DELEGATECALL] ==>
  (!op. MEM op i.inst_operands ==> op_taint tn op = {}) /\
  !off len k. MEM (off,len) (source_memory_read_ranges i s) /\ k < len ==> off+k NOTIN tn.t_mem
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `taint_ok _ _ _ _` mp_tac >> simp[taint_ok_def] >> strip_tac >>
  conj_tac
  >- (rpt strip_tac >> CCONTR_TAC >> res_tac >> gvs[]) >>
  rpt strip_tac >>
  `off <= k + off /\ k + off < len + off` by decide_tac >>
  qpat_x_assum `!off len j. _ ==> _`
    (qspecl_then [`off`, `len`, `k + off`] mp_tac) >> simp[] >>
  qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[] >> strip_tac >> simp[]
QED

Theorem inl_advance_observed_bytes:
  inl_site_memory_agree sites dyn lo tn.t_mem s.vs_memory t.vs_memory /\
  (!k. k < len ==> inl_memory_demand sites dyn lo tn.t_mem (p+k) (q+k)) ==>
  read_memory p len s = read_memory q len t
Proof
  simp[inl_site_memory_demand, demand_agree_def] >> strip_tac >>
  irule LIST_EQ >> simp[ld_read_memory_length, ld_read_memory_element] >>
  ONCE_REWRITE_TAC[ADD_COMM] >> metis_tac[]
QED

Theorem inl_advance_observed_read_argument:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  opaque_use_ok f.if_fn /\ active_inst f.if_fn i f.if_state /\
  MEM i.inst_opcode [SHA3;LOG;CREATE;CREATE2;CALL;STATICCALL;DELEGATECALL] /\
  taint_ok f.if_fn tn i f.if_state /\ MEM op i.inst_operands /\ eval_operand op f.if_state = SOME x /\
  MEM (w2n x,len) (source_memory_read_ranges i f.if_state) /\
  mem_read_ops i = SOME io /\ io.iao_ofst = op /\
  access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\
  occurrence_env_ok fl B owners f.if_occ f.if_prov /\ ld_joint_erasure sites B /\
  ld_joint_geometry sites FEMPTY lo owners /\ inl_dynamic_geometry fl dyn f.if_state t ==>
  ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
      read_memory (w2n x) len f.if_state = read_memory (w2n y) len t
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_advance_observed_clean >> strip_tac >>
  `op_taint tn op = {} /\ ~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET]` by
    (conj_tac >- metis_tac[] >> fs[]) >>
  drule_all (SIMP_RULE bool_ss [] (Q.INST [`wr` |-> `F`] inl_advance_address_argument)) >> strip_tac >>
  qexists `y` >> simp[] >> irule inl_advance_observed_bytes >>
  map_every qexists [`dyn`, `lo`, `sites`, `tn`] >> conj_tac
  >- (rpt strip_tac >> metis_tac[]) >>
  fs[inl_R_def, LET_THM]
QED

Theorem inl_advance_observed_scalar_arguments:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  opaque_use_ok f.if_fn /\ active_inst f.if_fn i f.if_state /\
  MEM i.inst_opcode [SHA3;LOG;CREATE;CREATE2;CALL;STATICCALL;DELEGATECALL] /\
  taint_ok f.if_fn tn i f.if_state /\
  occ_frame_reachable vs C stk PG f.if_prov tn f.if_fn i f.if_state n owner U B HP f.if_occ /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) f.if_occ f.if_prov /\
  (!op. MEM op ops ==> MEM op i.inst_operands) /\
  (!op io. MEM op ops /\ FILTER ($= op) i.inst_operands = [op] /\
    (mem_read_ops i = SOME io \/ mem_write_ops i = SOME io) ==> io.iao_ofst <> op) ==>
  !op x. MEM op ops /\ eval_operand op f.if_state = SOME x ==>
    eval_operand (inl_map_operand f.if_var op) t = SOME x
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_advance_observed_clean >> strip_tac >>
  `~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET;INVOKE;LT;GT;EQ] /\
   ~is_pointer_preserving_op i.inst_opcode` by fs[is_pointer_preserving_op_def] >>
  rpt strip_tac >>
  `MEM op i.inst_operands /\ op_taint tn op = {}` by metis_tac[] >>
  `(FILTER ($= op) i.inst_operands = [op] ==>
     !io. mem_read_ops i = SOME io \/ mem_write_ops i = SOME io ==> io.iao_ofst <> op)` by metis_tac[] >>
  drule_all inl_advance_clean_memory_argument >> simp[]
QED
