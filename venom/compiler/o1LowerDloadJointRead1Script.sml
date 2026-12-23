(* Environmental read1 observations ignore storage differences. *)
Theory o1LowerDloadJointRead1
Ancestors
  o1SafeUpto
  o1LowerDloadJointRead0 o1LowerDloadJointScalar o1LowerDloadJointAssign
  o1LowerDloadShared o1LowerDloadJointRelation o1LowerDloadOccurrence
  o1LowerDloadEnvironment ptrDiscipline venomExecSemantics venomState
  venomInst o1PassContract list finite_map vfmState pointerConfinedDefs
  memLocDefs unitShapeDefs

Theorem ld_shared_account_observations:
  ld_shared_agree D A tn s t ==>
  !addr. (lookup_account addr s.vs_accounts).balance =
           (lookup_account addr t.vs_accounts).balance /\
         (lookup_account addr s.vs_accounts).code =
           (lookup_account addr t.vs_accounts).code /\
         account_empty (lookup_account addr s.vs_accounts) =
           account_empty (lookup_account addr t.vs_accounts)
Proof
  strip_tac >> drule ld_shared_accounts_fields >> strip_tac >> gen_tac >>
  `s.vs_accounts addr with storage := (t.vs_accounts addr).storage =
   t.vs_accounts addr` by simp[] >>
  qpat_x_assum `!a. _` kall_tac >>
  qpat_x_assum `ld_shared_agree _ _ _ _ _` kall_tac >>
  simp[lookup_account_def] >>
  qsuff_tac
    `(s.vs_accounts addr with storage := (t.vs_accounts addr).storage).balance =
       (t.vs_accounts addr).balance /\
     (s.vs_accounts addr with storage := (t.vs_accounts addr).storage).code =
       (t.vs_accounts addr).code /\
     account_empty (s.vs_accounts addr with storage := (t.vs_accounts addr).storage) =
       account_empty (t.vs_accounts addr)`
  >- simp[account_empty_def] >>
  rpt conj_tac >> AP_TERM_TAC >> simp[]
QED

Theorem ld_joint_read1_operands_clean:
  ld_joint_core fl lo D owners B H G sites func tn s t /\
  ptr_state_ok lo G tn fn inst s /\
  (!op. MEM op inst.inst_operands ==> op_prov G op = NONE) /\
  (!v. MEM (Var v) inst.inst_operands ==> MEM v (fn_ir_vars func) /\ ~retpc_var func v) /\
  MEM inst.inst_opcode
    [BLOCKHASH; BLOBHASH; BALANCE; EXTCODESIZE; EXTCODEHASH; CALLDATALOAD; DLOAD] ==>
  !op. MEM op inst.inst_operands ==>
    op_prov H op = NONE /\ op_taint tn op = {} /\
    eval_operand op s = eval_operand op t
Proof
  strip_tac >>
  drule ld_core_scalar_operands_clean >>
  disch_then (drule_at (Pat `ptr_state_ok _ _ _ _ _ _`)) >>
  gvs[MEM, taint_ok_def] >> metis_tac[]
QED

Theorem ld_joint_read1_data_step:
  ld_joint_core fl lo D owners B H G sites func tn s t /\
  ptr_state_ok lo G tn fn inst s /\
  (!op. MEM op inst.inst_operands ==> op_prov G op = NONE) /\
  (!v. MEM (Var v) inst.inst_operands ==> MEM v (fn_ir_vars func) /\ ~retpc_var func v) /\
  MEM inst.inst_opcode
    [BLOCKHASH; BLOBHASH; BALANCE; EXTCODESIZE; EXTCODEHASH; CALLDATALOAD; DLOAD] /\
  step_inst fuel C inst s = OK s1 ==>
  ?out x. inst.inst_outputs = [out] /\ s1 = update_var out x s /\
    step_inst fuel C' inst t = OK (update_var out x t) /\
    ld_env_agree sites func (occurrence_step a HP H inst s1)
      (step_taint inst s s1 tn) s1 (update_var out x t)
Proof
  strip_tac >>
  `!op. MEM op inst.inst_operands ==> eval_operand op s = eval_operand op t` by
    metis_tac[ld_joint_read1_operands_clean] >>
  `ld_joint_local_fields s t /\
   ld_shared_agree D s.vs_call_ctx.cc_address tn s t` by
    fs[ld_joint_core_def] >>
  `ld_env_agree sites func H tn s t` by fs[ld_joint_core_def] >>
  drule ld_shared_account_observations >> strip_tac >>
  fs[ld_joint_local_fields_def, MEM] >>
  (qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
   simp[step_inst_non_invoke] >>
   asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
   simp[exec_read1_def, AllCaseEqs()] >> strip_tac >>
   rename1 `eval_operand op s = SOME arg` >>
   `eval_operand op t = SOME arg` by metis_tac[MEM] >>
   gvs[] >>
   qmatch_goalsub_abbrev_tac `update_var out value s` >>
   qexists_tac `value` >> simp[] >>
   irule ld_env_clean_update >> simp[] >>
   simp[occurrence_out_def, out_prov_def] >>
   irule ld_out_taint_default >> simp[])
QED

Theorem ld_joint_read1_step:
  ld_joint_core fl lo D owners B H G sites func tn s t /\
  ptr_state_ok lo G tn fn inst s /\
  (!op. MEM op inst.inst_operands ==> op_prov G op = NONE) /\
  (!v. MEM (Var v) inst.inst_operands ==> MEM v (fn_ir_vars func) /\ ~retpc_var func v) /\
  MEM inst.inst_opcode
    [BLOCKHASH; BLOBHASH; BALANCE; EXTCODESIZE; EXTCODEHASH; CALLDATALOAD] /\
  step_inst fuel C inst s = OK s1 ==>
  ?out x. inst.inst_outputs = [out] /\ s1 = update_var out x s /\
    step_inst fuel C' inst t = OK (update_var out x t) /\
    ld_env_agree sites func (occurrence_step a HP H inst s1)
      (step_taint inst s s1 tn) s1 (update_var out x t)
Proof
  strip_tac >>
  `MEM inst.inst_opcode
    [BLOCKHASH; BLOBHASH; BALANCE; EXTCODESIZE; EXTCODEHASH; CALLDATALOAD; DLOAD]` by fs[MEM] >>
  drule_all ld_joint_read1_data_step >>
  disch_then (qspecl_then [`a`,`HP`,`C'`] ACCEPT_TAC)
QED

Theorem ld_joint_read1_next:
  ld_joint_boundary vs C C' lo D stk PG G tn fn inst s t
    n a U B HP H sites X ts /\ o1_ctx_shape C /\
  ptr_discipline_upto F lo ncut C vs /\ gas_cut ncut vs s /\ opaque_use_ok fn /\ active_inst fn inst s /\
  MEM inst.inst_opcode
    [BLOCKHASH; BLOBHASH; BALANCE; EXTCODESIZE; EXTCODEHASH; CALLDATALOAD] /\
  step_inst fuel C inst s = OK s1 /\
  active_inst fn inst2 (s1 with vs_inst_idx := SUC s.vs_inst_idx) ==>
  ?t1 u fn'. step_inst fuel C' inst t = OK t1 /\
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    ld_joint_control u fn fn' s t /\ active_inst fn' inst t /\
    ld_joint_boundary vs C C' lo D stk PG (step_prov PG G inst s1)
      (step_taint inst s s1 tn) fn inst2
      (s1 with vs_inst_idx := SUC s.vs_inst_idx)
      (t1 with vs_inst_idx := SUC t.vs_inst_idx)
      n a U B HP (occurrence_step a HP H inst s1) sites X ts
Proof
  strip_tac >>
  `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s` by
    (qpat_x_assum `MEM inst.inst_opcode _` (strip_assume_tac o REWRITE_RULE [MEM]) >>
     irule ld_joint_nonwindow_before_decode >>
     simp[MEM, decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def] >> metis_tac[]) >>
  drule ld_joint_scalar_operand_premises >>
  disch_then (drule_at (Pat `ptr_discipline_upto _ _ _ _ _`)) >>
  (impl_tac >- gvs[MEM, is_pointer_preserving_op_def, mem_read_ops_def,
                   mem_write_ops_def, retpc_use_ok_def]) >>
  strip_tac >> drule_all ld_joint_read1_step >>
  disch_then (qspecl_then [`a`,`HP`,`C'`] strip_assume_tac) >>
  `occ_frame_reachable vs C stk PG G tn fn inst s n a U B HP H` by
    metis_tac[ld_joint_source] >>
  `occurrence_annotation_ok (dyn_floor C vs) n a U B HP H stk PG G s` by
    gvs[ld_joint_boundary_def] >>
  `~MEM inst.inst_opcode [DLOAD; DLOADBYTES]` by gvs[] >>
  `~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE` by
    gvs[is_terminator_def, MEM] >>
  `occ_frame_reachable vs C stk PG (step_prov PG G inst s1)
     (step_taint inst s s1 tn) fn inst2
     (s1 with vs_inst_idx := SUC s.vs_inst_idx) n a U B HP
     (occurrence_step a HP H inst s1)` by
    (drule_all occ_frame_reachable_next >> simp[occurrence_sites_step_def] >> gvs[]) >>
  `occurrence_annotation_ok (dyn_floor C vs) n a U B HP (occurrence_step a HP H inst s1)
     stk PG (step_prov PG G inst s1) (s1 with vs_inst_idx := SUC s.vs_inst_idx)` by
    (drule occurrence_annotation_next >>
     disch_then (qspecl_then [`s1`,`inst`,`SUC s.vs_inst_idx`,`fuel`,`C`] mp_tac) >>
     simp[occurrence_sites_step_def] >> gvs[]) >>
  qexists_tac `update_var out x t` >> simp[] >>
  qpat_x_assum `s1 = _` SUBST_ALL_TAC >>
  irule ld_joint_var_update_next >> simp[] >>
  conj_tac >- (qexistsl [`out`,`s.vs_gas_readings`,`x`,`x`] >>
    fs[update_var_def, venom_state_component_equality,
       ld_joint_boundary_def, o1LowerDloadSharedTheory.ld_shared_agree_def]) >>
  qexistsl_tac [`G`,`H`,`tn`] >> simp[] >>
  fs[MEM] >>
  simp[step_taint_def, mem_taint_def, store_taint_def, adopt_reset_def,
       imm_taint_def, update_var_def, new_site_bytes_def, written_taint_def,
       step_writes_def, codegenRelTheory.source_memory_write_ranges_def,
       range_bytes_def, FLOOKUP_DEF, SF CONJ_ss] >>
  rpt (pop_assum kall_tac) >>
  namedCases_on `inst.inst_operands` ["", "h tail"] >> simp[] >>
  namedCases_on `tail` ["", "h2 tail2"] >> simp[] >>
  namedCases_on `tail2` ["", "h3 tail3"] >> simp[] >>
  Cases_on `tail3` >> simp[]
QED
