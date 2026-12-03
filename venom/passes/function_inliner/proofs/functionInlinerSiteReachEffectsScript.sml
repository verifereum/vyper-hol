Theory functionInlinerSiteReachEffects
Ancestors
  functionInlinerSiteReachSync functionInlinerSiteStep
  venomExecSemantics venomCallOracleDefs extCallOracle
  frameRelocationMemory functionInlinerSiteRel o1LowerDloadShared list rich_list
  venomState venomInst ptrDiscipline codegenRel pred_set finite_map
  venomInstProofs1 venomExecProps venomMemProps o1LowerDloadOccurrence
  functionInlinerSiteRun functionInlinerSiteGuard frameExecutionPrefix
  contextCodegenRel venomWf

(* Decoded effects: only memory offsets may be different. The read and
   write obligations are conditional on success at the source. *)
Definition inl_reach_effect_inputs_def:
  inl_reach_effect_inputs lo sites dyn i s j t r <=>
    (?gas addr value p q n d e z.
       ((i.inst_opcode = CALL /\
         eval_operands i.inst_operands s = SOME [gas;addr;value;p;n;d;z] /\
         eval_operands j.inst_operands t = SOME [gas;addr;value;q;n;e;z]) \/
        (MEM i.inst_opcode [STATICCALL;DELEGATECALL] /\
         eval_operands i.inst_operands s = SOME [gas;addr;p;n;d;z] /\
         eval_operands j.inst_operands t = SOME [gas;addr;q;n;e;z])) /\
       (!s'. r = OK s' ==>
         read_memory (w2n p) (w2n n) s = read_memory (w2n q) (w2n n) t /\
         !k. k < w2n z ==>
           inl_memory_demand sites dyn lo {} (w2n d+k) (w2n e+k)) /\
       (!a b a' b'. inl_memory_demand sites dyn lo {} a b /\
                    inl_memory_demand sites dyn lo {} a' b' ==>
                    (a = a' <=> b = b'))) \/
    (?value p q n salt.
       ((i.inst_opcode = CREATE /\
         eval_operands i.inst_operands s = SOME [value;p;n] /\
         eval_operands j.inst_operands t = SOME [value;q;n]) \/
        (i.inst_opcode = CREATE2 /\
         eval_operands i.inst_operands s = SOME [value;p;n;salt] /\
         eval_operands j.inst_operands t = SOME [value;q;n;salt])) /\
       !s'. r = OK s' ==>
         read_memory (w2n p) (w2n n) s = read_memory (w2n q) (w2n n) t)
End

Theorem inl_reach_effect_sim[local]:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  i.inst_outputs = [v] /\
  inl_effect_request_scope D tn f.if_state (step_inst_base i f.if_state) /\
  inl_reach_effect_inputs lo sites dyn i f.if_state j t
    (step_inst_base i f.if_state) ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i
    (step_inst_base i f.if_state) (step_inst_base j t)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qpat_x_assum `inl_reach_effect_inputs _ _ _ _ _ _ _ _`
    (DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN
                      (REPEAT_TCL CONJUNCTS_THEN assume_tac)) o
     REWRITE_RULE [inl_reach_effect_inputs_def])
  >- (irule inl_external_call_step >> asm_rewrite_tac[] >>
      conj_tac >- (qexists_tac `v` >> simp[]) >>
      qexistsl_tac [`addr`,`d`,`e`,`gas`,`n`,`p`,`q`,`value`,`z`] >> simp[]) >>
  irule inl_create_step >> asm_rewrite_tac[] >>
  conj_tac >- (qexists_tac `v` >> simp[]) >>
  qexistsl_tac [`n`,`p`,`q`,`salt`,`value`] >> simp[]
QED

Theorem inl_reach_effect_request_length[local]:
  inl_R lo D tn sites dyn ids (f::fs) t ==>
  LENGTH f.if_state.vs_requests = LENGTH t.vs_requests
Proof
  simp[inl_R_def, LET_THM, ld_shared_agree_def] >> metis_tac[LIST_REL_LENGTH]
QED

Theorem inl_reach_effect_ok:
  inl_R lo D tn sites dyn ids (f::fs) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f fs i j /\ j.inst_opcode = i.inst_opcode /\
  i.inst_outputs = [v] /\
  inl_effect_request_scope D tn f.if_state (step_inst_base i f.if_state) /\
  inl_reach_effect_inputs lo sites dyn i f.if_state j t
    (step_inst_base i f.if_state) /\
  step_inst_base j t = OK tp ==>
  ?sp. step_inst_base i f.if_state = OK sp /\
       inl_effect_result lo D tn sites dyn ids f fs HP PG i (OK sp) (OK tp) /\
       (LENGTH t.vs_requests < LENGTH tp.vs_requests <=>
        LENGTH f.if_state.vs_requests < LENGTH sp.vs_requests)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule_all inl_reach_effect_sim >>
  disch_then (qspecl_then [`PG`,`HP`] assume_tac) >>
  Cases_on `step_inst_base i f.if_state` >> gvs[inl_effect_result_def, LET_THM] >>
  imp_res_tac inl_reach_effect_request_length >> gvs[]
QED

(* Even the computed-precompile branch appends a request. *)
Theorem inl_reach_effect_record[local]:
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  step_inst_base i s = OK sp ==>
  ?rq. sp.vs_requests = s.vs_requests ++ [rq]
Proof
  simp[MEM, LEFT_AND_OVER_OR, DISJ_IMP_THM, FORALL_AND_THM] >>
  rpt strip_tac >>
  qpat_x_assum `step_inst_base _ _ = OK _` mp_tac >>
  qpat_assum `i.inst_opcode = _`
    (fn th => PURE_ONCE_REWRITE_TAC
      [MATCH_MP (first (fn eq => can (MATCH_MP eq) th)
                      (CONJUNCTS step_inst_base_opcode_eqs)) th]) >>
  simp[exec_ext_call_def, exec_delegatecall_def, exec_create_def, LET_THM,
       pairTheory.ELIM_UNCURRY, consume_call_outcome_eq, consume_create_outcome_def,
       venomStateTheory.update_var_def, record_request_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >> metis_tac[]
QED

Theorem inl_reach_effect_shared[local]:
  inl_reach_shared_taint tn tt /\
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  j.inst_opcode = i.inst_opcode /\
  step_inst_base i s = OK sp /\ step_inst_base j t = OK tp /\
  s.vs_call_ctx = t.vs_call_ctx /\
  s.vs_outcomes = t.vs_outcomes /\ sp.vs_outcomes = tp.vs_outcomes /\
  LIST_REL (request_agree_except D) sp.vs_requests tp.vs_requests ==>
  inl_reach_shared_taint (step_taint i s sp tn) (step_taint j t tp tt)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `MEM j.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2]` by
    asm_rewrite_tac[] >>
  imp_res_tac inl_reach_effect_record >>
  `computed_precompile (LAST sp.vs_requests) =
   computed_precompile (LAST tp.vs_requests)` by
    (fs[LIST_REL_APPEND_SING, request_agree_except_def] >>
     qpat_x_assum `_ with <|cr_accounts := _; cr_tStorage := _|> = _`
       (SUBST_ALL_TAC o SYM) >> simp[computed_precompile_def]) >>
  `sp.vs_requests <> s.vs_requests /\ tp.vs_requests <> t.vs_requests` by fs[] >>
  qpat_x_assum `MEM i.inst_opcode _` (strip_assume_tac o REWRITE_RULE [MEM]) >>
  gvs[inl_reach_shared_taint_def, step_taint_def, adopt_reset_def,
      store_taint_def, imm_taint_def] >>
  IF_CASES_TAC >> simp[]
QED

(* Express the target mask in terms of actual reads and writes, not the
   input's maximum requested return-buffer length. *)
Theorem inl_reach_effect_mask[local]:
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  i.inst_outputs = [v] /\ step_inst_base i s = OK sp ==>
  (step_taint i s sp tn).t_mem = tn.t_mem DIFF range_bytes (step_writes i s sp) /\
  (step_taint i s sp tn).t_var = tn.t_var |+ (v,{})
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `s.vs_allocas = sp.vs_allocas /\ s.vs_fmp = sp.vs_fmp` by
    (`~is_terminator i.inst_opcode /\ ~is_alloca_op i.inst_opcode /\
      i.inst_opcode <> SETFMP /\ i.inst_opcode <> DALLOCA` by
       fs[MEM, is_terminator_def, is_alloca_op_def] >>
     drule_all step_inst_base_preserves_all >> strip_tac >>
     drule_all step_inst_base_preserves_alloca_state >> simp[]) >>
  `new_site_bytes s sp = {}` by metis_tac[new_site_bytes_unchanged] >>
  qpat_x_assum `MEM i.inst_opcode _` (strip_assume_tac o REWRITE_RULE [MEM]) >>
  simp[step_taint_def, mem_taint_def, set_var_taint_def,
       out_taint_def, written_taint_def] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[]
QED

Theorem inl_reach_effect_call_writes[local]:
  ((i.inst_opcode = CALL /\
    eval_operands i.inst_operands s = SOME [gas;addr;value;p;n;d;z]) \/
   (MEM i.inst_opcode [STATICCALL;DELEGATECALL] /\
    eval_operands i.inst_operands s = SOME [gas;addr;p;n;d;z])) ==>
  step_writes i s sp = [(w2n d, MIN (w2n z) (LENGTH sp.vs_returndata))]
Proof
  simp[MEM, LEFT_AND_OVER_OR, DISJ_IMP_THM, FORALL_AND_THM] >>
  rpt strip_tac >> simp[step_writes_def, source_memory_write_ranges_def] >>
  rpt (qmatch_asmsub_rename_tac `eval_operands ops s` >>
       Cases_on `ops` >> gvs[Once eval_operands_def, AllCaseEqs()])
QED

Theorem inl_reach_byte_demand[local]:
  inl_reach_mem_taint lo sites dyn tn tt <=>
  !a b. inl_memory_demand sites dyn lo {} a b /\ b IN tt.t_mem ==> a IN tn.t_mem
Proof
  simp[inl_reach_mem_taint_def, inl_memory_demand_def] >>
  metis_tac[arithmeticTheory.ADD_COMM]
QED

Theorem inl_reach_effect_write_cong[local]:
  inl_reach_effect_inputs lo sites dyn i s j t (OK sp) /\
  j.inst_opcode = i.inst_opcode /\ sp.vs_returndata = tp.vs_returndata /\
  inl_memory_demand sites dyn lo {} a b /\
  a IN range_bytes (step_writes i s sp) ==>
  b IN range_bytes (step_writes j t tp)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qpat_x_assum `inl_reach_effect_inputs _ _ _ _ _ _ _ _`
    (DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN
                      (REPEAT_TCL CONJUNCTS_THEN assume_tac)) o
     REWRITE_RULE [inl_reach_effect_inputs_def])
  >- (`step_writes i s sp = [(w2n d, MIN (w2n z) (LENGTH sp.vs_returndata))] /\
       step_writes j t tp = [(w2n e, MIN (w2n z) (LENGTH tp.vs_returndata))]` by
       (rpt conj_tac >> irule inl_reach_effect_call_writes >> metis_tac[]) >>
      fs[range_bytes_def] >>
      `?k. a = w2n d + k /\ k < MIN (w2n z) (LENGTH tp.vs_returndata)` by
       (qexists_tac `a - w2n d` >>
        qpat_assum `sp.vs_returndata = _` (fs o single) >> Omega.OMEGA_TAC) >>
      `k < w2n z` by (fs[arithmeticTheory.MIN_DEF] >> Omega.OMEGA_TAC) >>
      `b = w2n e + k` by metis_tac[arithmeticTheory.ADD_COMM] >>
      simp[] >> Omega.OMEGA_TAC) >>
  gvs[step_writes_def, source_memory_write_ranges_def, range_bytes_def]
QED

Theorem inl_reach_effect_mem[local]:
  inl_reach_mem_taint lo sites dyn tn tt /\
  inl_reach_effect_inputs lo sites dyn i s j t (OK sp) /\
  j.inst_opcode = i.inst_opcode /\ sp.vs_returndata = tp.vs_returndata /\
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  i.inst_outputs = [v] /\ j.inst_outputs = [tv] /\
  step_inst_base i s = OK sp /\ step_inst_base j t = OK tp ==>
  inl_reach_mem_taint lo sites dyn (step_taint i s sp tn) (step_taint j t tp tt)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `MEM j.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2]` by
    asm_rewrite_tac[] >>
  imp_res_tac inl_reach_effect_mask >>
  fs[inl_reach_byte_demand] >> rpt strip_tac >>
  metis_tac[inl_reach_effect_write_cong]
QED

Theorem inl_reach_effect_top_ghost[local]:
  inl_reach_frame_ghost sites dyn f tG tt.t_var /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f fs i j /\ j.inst_opcode = i.inst_opcode /\
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  i.inst_outputs = [v] /\ inst_wf i /\
  step_inst_base i f.if_state = OK sp /\ step_inst_base j t = OK tp ==>
  inl_reach_frame_ghost sites dyn
    (f with <|if_state := sp with vs_inst_idx := k;
              if_occ := occurrence_step f.if_owner HP f.if_occ i sp;
              if_prov := step_prov PG f.if_prov i sp;
              if_tvar := (step_taint i f.if_state sp tn).t_var|>)
    (step_prov tPG tG j tp) (step_taint j t tp tt).t_var
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `j.inst_outputs = [f.if_var v] /\ INJ f.if_var UNIV UNIV` by
    fs[inl_effect_outputs_def] >>
  `MEM j.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2]` by
    asm_rewrite_tac[] >>
  `i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode` by
    fs[MEM, is_terminator_def] >>
  drule_all step_inst_base_fdom >> disch_then assume_tac >>
  imp_res_tac inl_reach_effect_mask >>
  `out_prov PG f.if_prov i sp = NONE /\ out_prov tPG tG j tp = NONE /\
   occurrence_out f.if_owner HP f.if_occ i sp = NONE` by
    fs[MEM, out_prov_def, occurrence_out_def] >>
  fs[inl_reach_frame_ghost_def, occurrence_step_def, step_prov_def,
     set_prov_def, FLOOKUP_DRESTRICT, FLOOKUP_UPDATE] >>
  gen_tac >> strip_tac >>
  Cases_on `v' = v` >>
  gvs[inl_reach_prov_def, op_taint_def, FLOOKUP_UPDATE, INJ_DEF] >>
  `f.if_var v' <> f.if_var v` by
    (qpat_assum `!x y. f.if_var x = f.if_var y ==> _`
       (qspecl_then [`v'`,`v`] mp_tac) >> simp[]) >>
  qpat_x_assum `!x. x IN FDOM f.if_state.vs_vars ==> _`
    (qspec_then `v'` mp_tac) >> simp[]
QED

Theorem inl_reach_effect_coframe_ghost[local]:
  EVERY (\g. inl_reach_frame_ghost sites dyn g tG tt.t_var) fs /\
  inl_effect_outputs f fs i j /\ j.inst_opcode = i.inst_opcode /\
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  i.inst_outputs = [v] /\ step_inst_base j t = OK tp ==>
  EVERY (\g. inl_reach_frame_ghost sites dyn g (step_prov tPG tG j tp)
                (step_taint j t tp tt).t_var) fs
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `j.inst_outputs = [f.if_var v]` by fs[inl_effect_outputs_def] >>
  `MEM j.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2]` by
    asm_rewrite_tac[] >>
  `(step_taint j t tp tt).t_var = tt.t_var |+ (f.if_var v,{})` by
    (qpat_x_assum `MEM i.inst_opcode _` kall_tac >>
     drule_all inl_reach_effect_mask >> simp[]) >>
  `out_prov tPG tG j tp = NONE` by fs[MEM, out_prov_def] >>
  fs[EVERY_MEM, inl_reach_frame_ghost_def, inl_effect_outputs_def,
     step_prov_def, set_prov_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  `g.if_var v' <> f.if_var v` by metis_tac[] >>
  qpat_x_assum `!g. MEM g fs ==> _` (qspec_then `g` mp_tac) >>
  simp[FLOOKUP_DRESTRICT, FLOOKUP_UPDATE, op_taint_def] >>
  metis_tac[]
QED
