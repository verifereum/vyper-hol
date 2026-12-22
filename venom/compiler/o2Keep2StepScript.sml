Theory o2Keep2Step
Ancestors
  o2RunKeepBoundary assignElimStep stateFrame stateEquiv finite_map list pred_set
  o1FrameLockstep codegenRel ptrDiscipline
  venomState venomInst venomExecSemantics instIdxIndep runInstsExecBlockProps

Theorem keep2_state_lookup:
  keep2_state_agrees fn fn' s t <=>
  execution_frame (s with vs_gas_readings := []) =
    execution_frame (t with vs_gas_readings := []) /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
  (!v. MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn') ==>
      lookup_var v s = lookup_var v t)
Proof
  PURE_REWRITE_TAC [keep2_state_agrees_def] >> EQ_TAC >> strip_tac >> asm_rewrite_tac[]
  >- (rpt strip_tac >>
      qpat_assum `DRESTRICT _ _ = DRESTRICT _ _`
        (mp_tac o Q.AP_TERM `\m. FLOOKUP m v`) >>
      simp[FLOOKUP_DRESTRICT,lookup_var_def] >> metis_tac[]) >>
  simp[fmap_eq_flookup,FLOOKUP_DRESTRICT] >>
  rpt strip_tac >> Cases_on `MEM x (fn_ir_vars fn) /\ MEM x (fn_ir_vars fn')` >>
  simp[] >> metis_tac[lookup_var_def]
QED

Theorem keep2_state_full_frame:
  keep2_state_agrees fn fn' s t /\ s.vs_gas_readings = t.vs_gas_readings ==>
  execution_frame s = execution_frame t
Proof
  simp[keep2_state_agrees_def] >> strip_tac >>
  qpat_assum `execution_frame _ = execution_frame _`
    (mp_tac o Q.AP_TERM `\x. x with vs_gas_readings := s.vs_gas_readings`) >>
  simp[execution_frame_def]
QED

Theorem keep2_step_result:
  keep2_state_agrees fn fn' s t /\ s.vs_gas_readings = t.vs_gas_readings /\
  (!v. MEM (Var v) j.inst_operands ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')) ==>
  result_equiv (COMPL (set (fn_ir_vars fn) INTER set (fn_ir_vars fn')))
    (result_idx_zero (step_inst fuel C j s))
    (result_idx_zero (step_inst fuel C j t))
Proof
  strip_tac >> irule assign_elim_step_idx_equiv >> conj_tac
  >- (simp[] >> metis_tac[]) >>
  `execution_frame s = execution_frame t` by metis_tac[keep2_state_full_frame] >>
  fs[keep2_state_lookup] >>
  simp[state_equiv_def,execution_equiv_def,lookup_var_def]
QED

Theorem keep2_result_full_frame:
  result_equiv (COMPL (set (fn_ir_vars fn) INTER set (fn_ir_vars fn')))
    (result_idx_zero r) (result_idx_zero r') ==>
  (!s t. r = OK s /\ r' = OK t ==>
     keep2_state_agrees fn fn' s t /\ execution_frame s = execution_frame t /\
     s.vs_gas_readings = t.vs_gas_readings) /\
  (!s t. r = Halt s /\ r' = Halt t ==> execution_frame s = execution_frame t) /\
  (!v w s t. r = IntRet v s /\ r' = IntRet w t ==>
     v = w /\ execution_frame s = execution_frame t /\ s.vs_gas_readings = t.vs_gas_readings)
Proof
  Cases_on `r` >> Cases_on `r'` >>
  simp[result_idx_zero_def,exec_result_map_def,result_equiv_def,state_equiv_def,
    execution_equiv_def,keep2_state_lookup,execution_frame_def,lookup_var_def] >>
  rpt strip_tac >> metis_tac[]
QED

Theorem keep2_write_ranges[local]:
  i.inst_opcode <> DRET /\
  j = i with inst_operands := MAP f i.inst_operands /\
  (!op. MEM op i.inst_operands ==> eval_operand (f op) t = eval_operand op s) ==>
  source_memory_write_ranges j t = source_memory_write_ranges i s
Proof
  strip_tac >> gvs[] >>
  Cases_on `i.inst_opcode` >> gvs[source_memory_write_ranges_def] >>
  simp[fixed_source_write_range_def,sized_source_write_range_def] >>
  namedCases_on `i.inst_operands` ["","a xs"] >> gvs[DISJ_IMP_THM,FORALL_AND_THM] >>
  namedCases_on `xs` ["","b ys"] >> gvs[DISJ_IMP_THM,FORALL_AND_THM] >>
  namedCases_on `ys` ["","c zs"] >> gvs[DISJ_IMP_THM,FORALL_AND_THM] >>
  namedCases_on `zs` ["","d us"] >> gvs[DISJ_IMP_THM,FORALL_AND_THM] >>
  namedCases_on `us` ["","e vs"] >> gvs[DISJ_IMP_THM,FORALL_AND_THM] >>
  namedCases_on `vs` ["","g ws"] >> gvs[DISJ_IMP_THM,FORALL_AND_THM] >>
  namedCases_on `ws` ["","h rest"] >> gvs[DISJ_IMP_THM,FORALL_AND_THM] >>
  Cases_on `rest` >> gvs[DISJ_IMP_THM,FORALL_AND_THM]
QED

Theorem keep2_taint_outputs[local]:
  j = i with inst_operands := MAP f i.inst_operands /\
  tn' with t_var := FEMPTY = tn with t_var := FEMPTY /\
  (!op. MEM op i.inst_operands ==>
    eval_operand (f op) t = eval_operand op s /\
    op_taint tn' (f op) = op_taint tn op) ==>
  out_taint tn' j t = out_taint tn i s /\
  written_taint tn' j t = written_taint tn i s /\
  (!opc X. store_taint opc tn' j t X = store_taint opc tn i s X) /\
  imm_taint tn' j t = imm_taint tn i s /\ ret_taint tn' j t = ret_taint tn i s
Proof
  strip_tac >> gvs[taint_component_equality] >>
  simp[out_taint_def,written_taint_def,store_taint_def,imm_taint_def,ret_taint_def] >>
  namedCases_on `i.inst_operands` ["","a xs"] >> gvs[DISJ_IMP_THM,FORALL_AND_THM] >>
  namedCases_on `xs` ["","b ys"] >> gvs[DISJ_IMP_THM,FORALL_AND_THM] >>
  namedCases_on `ys` ["","c zs"] >> gvs[DISJ_IMP_THM,FORALL_AND_THM] >>
  Cases_on `zs` >> gvs[DISJ_IMP_THM,FORALL_AND_THM]
QED

Theorem keep2_taint_step:
  i.inst_opcode <> DRET /\
  j = i with inst_operands := MAP f i.inst_operands /\
  tn' with t_var := FEMPTY = tn with t_var := FEMPTY /\
  execution_frame s = execution_frame t /\
  execution_frame s1 = execution_frame t1 /\
  (!op. MEM op i.inst_operands ==>
    eval_operand (f op) t = eval_operand op s /\
    op_taint tn' (f op) = op_taint tn op) ==>
  out_taint tn' j t = out_taint tn i s /\
  step_taint j t t1 tn' with t_var := FEMPTY =
    step_taint i s s1 tn with t_var := FEMPTY /\
  ret_taint tn' j t = ret_taint tn i s
Proof
  strip_tac >> drule_all keep2_taint_outputs >> strip_tac >>
  `source_memory_write_ranges j t = source_memory_write_ranges i s` by
    (irule keep2_write_ranges >> metis_tac[]) >>
  `new_site_bytes t t1 = new_site_bytes s s1` by
    metis_tac[new_site_bytes_frame] >>
  imp_res_tac execution_frame_fields >>
  gvs[taint_component_equality,step_taint_def,mem_taint_def,step_writes_def,adopt_reset_def]
QED

Theorem keep2_first_prov[local]:
  !ops. (!op. MEM op ops ==> op_prov G' (f op) = op_prov G op) ==>
       first_prov G' (MAP f ops) = first_prov G ops
Proof
  Induct >> simp[first_prov_def,DISJ_IMP_THM,FORALL_AND_THM]
QED

Theorem keep2_out_prov[local]:
  j = i with inst_operands := MAP f i.inst_operands /\
  (i.inst_opcode = PARAM ==> j.inst_operands = i.inst_operands) /\
  execution_frame s1 = execution_frame t1 /\
  (!v. MEM v i.inst_outputs ==> lookup_var v s1 = lookup_var v t1) /\
  (!op. MEM op i.inst_operands ==> op_prov G' (f op) = op_prov G op) ==>
  out_prov PG G' j t1 = out_prov PG G i s1
Proof
  strip_tac >> imp_res_tac execution_frame_fields >>
  `first_prov G' (MAP f i.inst_operands) = first_prov G i.inst_operands` by
    metis_tac[keep2_first_prov] >>
  gvs[out_prov_def] >>
  Cases_on `i.inst_opcode = ALLOCA` >> gvs[] >>
  Cases_on `i.inst_opcode = DALLOCA` >> gvs[]
  >- (Cases_on `i.inst_outputs` >> gvs[] >>
      Cases_on `t` >> gvs[]) >>
  Cases_on `i.inst_opcode = PARAM` >> gvs[]
QED

Theorem FLOOKUP_set_var_taint:
  FLOOKUP (set_var_taint tv outs m) y =
    if MEM y outs then (if outs = [y] then SOME m else NONE) else FLOOKUP tv y
Proof
  Cases_on `outs` >> simp[set_var_taint_def,FLOOKUP_DRESTRICT] >>
  Cases_on `t` >> simp[set_var_taint_def,FLOOKUP_DRESTRICT,FLOOKUP_UPDATE] >>
  rw[] >> gvs[]
QED

Theorem keep2_step_ghosts:
  keep2_ghosts fn fn' G tn G' tn' /\
  (!v. MEM v (fn_ir_vars fn') ==> MEM v (fn_ir_vars fn)) /\
  j = i with inst_operands := MAP f i.inst_operands /\
  (i.inst_opcode = PARAM ==> j.inst_operands = i.inst_operands) /\
  i.inst_opcode <> DRET /\
  (!v. MEM v i.inst_outputs ==> MEM v (fn_ir_vars fn')) /\
  execution_frame s = execution_frame t /\ execution_frame s1 = execution_frame t1 /\
  (!v. MEM v i.inst_outputs ==> lookup_var v s1 = lookup_var v t1) /\
  (!op. MEM op i.inst_operands ==>
    eval_operand (f op) t = eval_operand op s /\
    op_prov G' (f op) = op_prov G op /\ op_taint tn' (f op) = op_taint tn op) ==>
  keep2_ghosts fn fn' (step_prov PG G i s1) (step_taint i s s1 tn)
    (step_prov PG G' j t1) (step_taint j t t1 tn')
Proof
  strip_tac >>
  `out_prov PG G' j t1 = out_prov PG G i s1` by
    (irule keep2_out_prov >> metis_tac[]) >>
  `out_taint tn' j t = out_taint tn i s /\
   step_taint j t t1 tn' with t_var := FEMPTY =
     step_taint i s s1 tn with t_var := FEMPTY` by
    (mp_tac (Q.INST [`j` |-> `j`,`i` |-> `i`,`f` |-> `f`,
       `s` |-> `s`,`t` |-> `t`,`s1` |-> `s1`,`t1` |-> `t1`,
       `tn` |-> `tn`,`tn'` |-> `tn'`] keep2_taint_step) >>
     impl_tac >- fs[keep2_ghosts_def] >> simp[]) >>
  fs[keep2_ghosts_def] >>
  simp[step_prov_def,step_taint_def,FLOOKUP_set_prov,FLOOKUP_set_var_taint] >>
  rpt strip_tac >> Cases_on `MEM v i.inst_outputs` >>
  gvs[] >> metis_tac[]
QED
