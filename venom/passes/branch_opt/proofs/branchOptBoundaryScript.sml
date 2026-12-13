Theory branchOptBoundary
Ancestors
  ssaBoundaryState dfgAnalysisProps dfgDefs venomFnInstsProofs
  venomWfProps venomWf venomInst venomExecProofs venomExecSemantics
  venomState finite_map
  branchOptDefs stateEquiv stateEquivProps execEquivProofs ssaAvailablePred list

Definition bo_iszero_fact_def:
  bo_iszero_fact fn v s <=>
    !inst op.
      dfg_get_def (dfg_build_function fn) v = SOME inst /\
      inst.inst_opcode = ISZERO /\ inst.inst_operands = [op] ==>
      ?x. eval_operand op s = SOME x /\
          lookup_var v s = SOME (bool_to_word (x = 0w))
End

Theorem iszero_definition_agrees[local]:
  ssa_form fn /\ MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
  MEM v inst.inst_outputs /\ dfg_get_def (dfg_build_function fn) v = SOME di ==>
  di = inst
Proof
  strip_tac >>
  drule dfg_build_function_correct >> strip_tac >>
  drule fn_insts_mem_block >> strip_tac >>
  metis_tac[ssa_unique_output_block]
QED

Theorem iszero_fact_frame[local]:
  wf_ssa fn /\ MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
  MEM v inst.inst_outputs /\ s'.vs_labels = s.vs_labels /\
  lookup_var v s' = lookup_var v s /\
  (!u. def_available_at fn bb (SOME inst) u ==>
       lookup_var u s' = lookup_var u s) ==>
  (bo_iszero_fact fn v s' <=> bo_iszero_fact fn v s)
Proof
  strip_tac >>
  simp[bo_iszero_fact_def] >>
  ‘!di. dfg_get_def (dfg_build_function fn) v = SOME di ==> di = inst’
    by metis_tac[iszero_definition_agrees, wf_ssa_def] >>
  ‘!op. inst.inst_opcode = ISZERO /\ inst.inst_operands = [op] ==>
        eval_operand op s' = eval_operand op s’ by
    (Cases >> simp[eval_operand_def] >> strip_tac >>
     fs[wf_ssa_def, def_dominates_uses_def] >>
     qpat_x_assum ‘!bb inst. _ ==> if _ then _ else _’
       (qspecl_then [‘bb’, ‘inst’] mp_tac) >> simp[]) >>
  metis_tac[]
QED

Theorem iszero_step_fact[local]:
  wf_ssa fn /\ wf_function fn /\ MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
  MEM v inst.inst_outputs /\ step_inst fuel ctx inst s = OK s' ==>
  bo_iszero_fact fn v s'
Proof
  strip_tac >> simp[bo_iszero_fact_def] >> rpt strip_tac >>
  ‘inst' = inst’ by metis_tac[iszero_definition_agrees, wf_ssa_def] >>
  ‘op <> Var v’ by
    (strip_tac >> gvs[wf_ssa_def, def_dominates_uses_def, wf_function_def] >>
     ‘def_available_at fn bb (SOME inst) v’ by
       (qpat_x_assum ‘!bb inst. _ ==> if _ then _ else _’
          (qspecl_then [‘bb’, ‘inst’] mp_tac) >> simp[]) >>
     fs[def_available_at_def] >>
     ‘def_bb = bb /\ def_inst = inst’ by metis_tac[ssa_unique_output_block] >>
     gvs[] >>
     ‘i < LENGTH bb.bb_instructions’ by decide_tac >>
     ‘i = j’ by metis_tac[inst_ids_el_eq] >> decide_tac) >>
  gvs[step_inst_non_invoke, step_inst_base_ISZERO, exec_pure1_def, AllCaseEqs()] >>
  Cases_on ‘op’ >>
  gvs[eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE]
QED

Theorem bo_iszero_local_fact:
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn ==>
  fn_local_fact fn (bo_iszero_fact fn)
Proof
  simp[fn_local_fact_def] >> rpt strip_tac
  >- metis_tac[iszero_fact_frame]
  >- metis_tac[iszero_step_fact, listTheory.EL_MEM] >>
  simp[bo_iszero_fact_def] >> rpt strip_tac >>
  ‘inst' = inst’ by metis_tac[iszero_definition_agrees, wf_ssa_def] >>
  ‘inst_wf inst’ by metis_tac[fn_inst_wf_def] >>
  gvs[inst_wf_def]
QED

Definition bo_related_boundary_def:
  bo_related_boundary fn vars st <=>
    ?src. boundary_state fn (bo_iszero_fact fn) src /\
          state_equiv vars st src
End

Theorem bo_related_boundary_step:
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\
  lookup_block st.vs_current_bb fn.fn_blocks = SOME bb /\
  bo_related_boundary fn vars st /\ st.vs_inst_idx < LENGTH bb.bb_instructions /\
  inst = EL st.vs_inst_idx bb.bb_instructions /\
  ~is_terminator inst.inst_opcode /\
  (!x. MEM (Var x) inst.inst_operands ==> x NOTIN vars) /\
  step_inst fuel ctx inst st = OK st' ==>
  bo_related_boundary fn vars (st' with vs_inst_idx := SUC st.vs_inst_idx)
Proof
  strip_tac >> fs[bo_related_boundary_def] >>
  drule_all step_inst_result_equiv_full >>
  disch_then (qspecl_then [‘fuel’, ‘ctx’] mp_tac) >>
  Cases_on ‘step_inst fuel ctx inst src’ >> gvs[result_equiv_def] >> strip_tac >>
  rename1 ‘step_inst _ _ _ src = OK src'’ >>
  qexists_tac ‘src' with vs_inst_idx := SUC st.vs_inst_idx’ >>
  conj_tac >- (
    ‘src.vs_current_bb = st.vs_current_bb /\ src.vs_inst_idx = st.vs_inst_idx’
      by fs[state_equiv_def] >>
    ‘(EL st.vs_inst_idx bb.bb_instructions).inst_opcode <> PHI’ by
      metis_tac[step_inst_ok_imp_not_phi] >>
    ‘boundary_state fn (bo_iszero_fact fn)
       (src' with vs_inst_idx := SUC src.vs_inst_idx)’ by
      (irule boundary_state_step >> simp[bo_iszero_local_fact] >>
       metis_tac[]) >>
    metis_tac[]) >>
  metis_tac[state_equiv_inst_idx]
QED

Theorem bo_related_boundary_phis:
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\
  lookup_block st.vs_current_bb fn.fn_blocks = SOME bb /\
  bo_related_boundary fn vars st /\
  EVERY (\inst. inst.inst_opcode = PHI ==>
                !x. MEM (Var x) inst.inst_operands ==> x NOTIN vars)
    bb.bb_instructions /\
  eval_phis st bb.bb_instructions = OK st' ==>
  bo_related_boundary fn vars (st' with vs_inst_idx := phi_prefix_length bb.bb_instructions)
Proof
  strip_tac >> fs[bo_related_boundary_def] >>
  drule_all eval_phis_state_equiv >> strip_tac >>
  rename1 ‘eval_phis src bb.bb_instructions = OK src'’ >>
  qexists_tac ‘src' with vs_inst_idx := phi_prefix_length bb.bb_instructions’ >>
  conj_tac >- (
    ‘lookup_block src.vs_current_bb fn.fn_blocks = SOME bb’ by fs[state_equiv_def] >>
    metis_tac[boundary_state_phis, bo_iszero_local_fact]) >>
  metis_tac[state_equiv_inst_idx]
QED

Theorem bo_related_boundary_jnz:
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\
  lookup_block st.vs_current_bb fn.fn_blocks = SOME bb /\
  bo_related_boundary fn vars st /\
  st.vs_inst_idx < LENGTH bb.bb_instructions /\
  term = EL st.vs_inst_idx bb.bb_instructions /\ term.inst_opcode = JNZ /\
  MEM (Var v) term.inst_operands /\ v NOTIN vars /\
  dfg_get_def (dfg_build_function fn) v = SOME iz /\
  iz.inst_opcode = ISZERO /\ iz.inst_operands = [op] /\
  (!x. op = Var x ==> x NOTIN vars) ==>
  ?val. eval_operand op st = SOME val /\ lookup_var v st = SOME (bool_to_word (val = 0w))
Proof
  strip_tac >> fs[bo_related_boundary_def] >>
  ‘src.vs_current_bb = st.vs_current_bb /\ src.vs_inst_idx = st.vs_inst_idx’
    by fs[state_equiv_def] >>
  ‘MEM bb fn.fn_blocks’ by metis_tac[lookup_block_MEM] >>
  ‘boundary_pred fn bb st.vs_inst_idx
     (\v. IS_SOME (lookup_var v src) /\ bo_iszero_fact fn v src)’
    by fs[boundary_state_def, fn_boundary_def] >>
  ‘(EL st.vs_inst_idx bb.bb_instructions).inst_opcode <> PHI /\
    MEM (Var v) (EL st.vs_inst_idx bb.bb_instructions).inst_operands’ by gvs[] >>
  drule_all boundary_pred_operand >> simp[bo_iszero_fact_def] >>
  strip_tac >>
  ‘eval_operand op st = eval_operand op src’ by metis_tac[eval_operand_equiv] >>
  ‘lookup_var v st = lookup_var v src’ by fs[state_equiv_def, execution_equiv_def] >>
  metis_tac[]
QED
