Theory fmpAliasProps
Ancestors
  fmpAliasDefs basePtrDefs arithmetic list finite_map dfHelperProofs livenessTransferProofs pointerConfinedDefs

Theorem fmp_capture_step_preserves:
  !insts vars v. MEM v vars ==> MEM v (fmp_capture_step insts vars)
Proof
  Induct >> simp[fmp_capture_step_def] >> rpt gen_tac >> strip_tac >>
  first_x_assum irule >>
  simp[] >> IF_CASES_TAC >> simp[list_union_mem]
QED

Theorem fmp_capture_rounds_preserve:
  !n insts vars v. MEM v vars ==>
    MEM v (FUNPOW (fmp_capture_step insts) n vars)
Proof
  Induct >> simp[FUNPOW_SUC] >> metis_tac[fmp_capture_step_preserves]
QED

Theorem fmp_capture_closure_root:
  fmp_capture_closure insts root = SOME vars ==> MEM root vars
Proof
  simp[fmp_capture_closure_def] >>
  strip_tac >> gvs[] >>
  irule fmp_capture_rounds_preserve >> simp[]
QED

Theorem fmp_capture_closure_closed:
  fmp_capture_closure insts root = SOME vars ==>
  fmp_capture_closed insts vars
Proof
  simp[fmp_capture_closure_def] >> strip_tac >> gvs[]
QED

Theorem fmp_capture_closure_propagates:
  fmp_capture_closure insts root = SOME vars /\ MEM inst insts /\
  fmp_transparent_opcode inst.inst_opcode /\
  LENGTH inst.inst_outputs = 1 /\ fmp_inst_uses_any vars inst /\
  MEM out inst.inst_outputs ==> MEM out vars
Proof
  strip_tac >> drule fmp_capture_closure_closed >>
  simp[fmp_capture_closed_def, EVERY_MEM] >> metis_tac[]
QED

Theorem fmp_live_capture_veto:
  fmp_capture_closure insts root = SOME vars /\
  MEM v vars /\ MEM v live ==> fmp_capture_query_veto insts live root
Proof
  simp[fmp_capture_query_veto_def, EXISTS_MEM] >> metis_tac[]
QED

Theorem fmp_unknown_capture_veto:
  fmp_capture_closure insts root = NONE ==>
  fmp_capture_query_veto insts live root
Proof
  simp[fmp_capture_query_veto_def]
QED

Theorem fmp_escaping_occurrence:
  MEM v (fmp_escaping_operands inst) <=>
  ~fmp_pointer_propagation inst.inst_opcode /\
  ~fmp_comparison_opcode inst.inst_opcode /\ MEM v (inst_uses inst) /\
  LENGTH (FILTER ($= (Var v)) (fmp_safe_operands inst)) <
  LENGTH (FILTER ($= v) (inst_uses inst))
Proof
  simp[fmp_escaping_operands_def] >> IF_CASES_TAC >> gvs[MEM_FILTER] >> metis_tac[]
QED

Theorem fmp_bases_accumulate:
  MEM id (fmp_bases (fmp_accumulate_bases env out ids) v) <=>
  MEM id (fmp_bases env v) \/ (v = out /\ MEM id ids)
Proof
  Cases_on `v = out` >>
  simp[fmp_accumulate_bases_def, fmp_bases_def, FLOOKUP_UPDATE,
       list_union_mem] >> metis_tac[]
QED

Theorem fmp_base_transfer_preserves:
  MEM id (fmp_bases env v) ==>
  MEM id (fmp_bases (fmp_base_transfer inst env) v)
Proof
  simp[fmp_base_transfer_def] >>
  Cases_on `fmp_base_output inst` >> simp[fmp_bases_accumulate]
QED

Theorem fmp_base_sweep_preserves:
  !insts env v id. MEM id (fmp_bases env v) ==>
  MEM id (fmp_bases (fmp_base_sweep insts env) v)
Proof
  Induct >> simp[fmp_base_sweep_def] >>
  metis_tac[fmp_base_transfer_preserves]
QED

Theorem fmp_base_analyze_closed:
  fmp_base_analyze insts = SOME env ==> fmp_base_closed insts env
Proof
  simp[fmp_base_analyze_def] >> strip_tac >> gvs[]
QED

Theorem fmp_base_analyze_stable:
  fmp_base_analyze insts = SOME env ==>
  fmp_base_env_eq insts (fmp_base_sweep insts env) env
Proof
  simp[fmp_base_analyze_def] >> strip_tac >> gvs[]
QED

Theorem fmp_base_analyze_unique_sites:
  fmp_base_analyze insts = SOME env ==>
  ALL_DISTINCT (MAP (\inst. inst.inst_id) insts)
Proof
  simp[fmp_base_analyze_def] >> strip_tac >> gvs[]
QED

Theorem fmp_base_env_eq_membership:
  fmp_base_env_eq insts env1 env2 /\
  MEM v (FLAT (MAP (\inst. inst.inst_outputs) insts)) ==>
  (MEM id (fmp_bases env1 v) <=> MEM id (fmp_bases env2 v))
Proof
  simp[fmp_base_env_eq_def, EVERY_MEM] >> metis_tac[]
QED

Theorem fmp_base_analyze_propagates:
  fmp_base_analyze insts = SOME env /\ MEM inst insts /\
  fmp_base_output inst = SOME out /\
  MEM id (fmp_generated_bases env inst) ==> MEM id (fmp_bases env out)
Proof
  strip_tac >> drule fmp_base_analyze_closed >>
  simp[fmp_base_closed_def, EVERY_MEM] >>
  disch_then (qspec_then `inst` mp_tac) >> simp[]
QED

Theorem reclaim_operand_origin[local]:
  MEM id (fmp_operand_bases env op) ==>
  ?u. op = Var u /\ MEM id (fmp_bases env u)
Proof
  Cases_on `op` >> simp[fmp_operand_bases_def]
QED

Theorem reclaim_generated_origin:
  ~MEM inst.inst_opcode [ALLOCA; DALLOCA; BUMP] /\
  MEM id (fmp_generated_bases env inst) ==>
  is_pointer_preserving_op inst.inst_opcode /\
  ?u. MEM (Var u) inst.inst_operands /\ MEM id (fmp_bases env u)
Proof
  strip_tac >>
  Cases_on `inst.inst_opcode = ASSIGN`
  >- (gvs[fmp_generated_bases_def, is_pointer_preserving_op_def] >>
      Cases_on `inst.inst_operands` >> gvs[] >>
      rename1 `MEM id (case rest of [] => _ | _ => _)` >>
      Cases_on `rest` >> gvs[] >> metis_tac[reclaim_operand_origin]) >>
  Cases_on `inst.inst_opcode = PHI`
  >- (gvs[fmp_generated_bases_def, is_pointer_preserving_op_def,
          mem_foldl_list_union, MEM_MAP] >>
      metis_tac[reclaim_operand_origin]) >>
  Cases_on `inst.inst_opcode = ADD \/ inst.inst_opcode = SUB` >>
  gvs[fmp_generated_bases_def] >>
  Cases_on `inst.inst_operands` >> gvs[] >>
  rename1 `inst.inst_operands = lhs::rest` >>
  Cases_on `rest` >> gvs[] >>
  rename1 `inst.inst_operands = lhs::rhs::tail` >>
  Cases_on `tail` >> gvs[] >>
  Cases_on `fmp_operand_bases env lhs = []` >>
  Cases_on `fmp_operand_bases env rhs = []` >>
  gvs[fmp_arithmetic_bases_def, is_pointer_preserving_op_def] >>
  metis_tac[reclaim_operand_origin]
QED

Triviality fmp_generated_bases_origin:
  MEM id (fmp_generated_bases env i) ==>
  (MEM i.inst_opcode [ALLOCA; DALLOCA; BUMP] /\ id = i.inst_id) \/
  ?u. MEM (Var u) i.inst_operands /\ MEM id (fmp_bases env u)
Proof
  Cases_on `MEM i.inst_opcode [ALLOCA; DALLOCA; BUMP]`
  >- simp[fmp_generated_bases_def] >>
  strip_tac >> drule_all reclaim_generated_origin >> simp[]
QED

Triviality fmp_base_transfer_origin:
  (!v id. MEM id (fmp_bases env v) ==>
     ?i. MEM i insts /\ fmp_base_output i = SOME v /\
       ((MEM i.inst_opcode [ALLOCA; DALLOCA; BUMP] /\ id = i.inst_id) \/
        ?u. MEM (Var u) i.inst_operands /\ MEM id (fmp_bases env u))) /\
  MEM inst insts /\ MEM id (fmp_bases (fmp_base_transfer inst env) v) ==>
  ?i. MEM i insts /\ fmp_base_output i = SOME v /\
    ((MEM i.inst_opcode [ALLOCA; DALLOCA; BUMP] /\ id = i.inst_id) \/
     ?u. MEM (Var u) i.inst_operands /\
         MEM id (fmp_bases (fmp_base_transfer inst env) u))
Proof
  strip_tac >>
  Cases_on `fmp_base_output inst` >> fs[fmp_base_transfer_def, fmp_bases_accumulate]
  >- metis_tac[] >>
  Cases_on `MEM id (fmp_bases env v)`
  >- (qpat_assum `!v id. MEM id (fmp_bases env v) ==> _` drule >> strip_tac >>
      qexists_tac `i` >> simp[] >> metis_tac[]) >>
  fs[] >> qexists_tac `inst` >> simp[] >>
  drule fmp_generated_bases_origin >> strip_tac
  >- fs[] >>
  disj2_tac >> qexists_tac `u` >> simp[]
QED

Triviality fmp_base_sweep_origin:
  !scan env. EVERY (\i. MEM i insts) scan /\
    (!v id. MEM id (fmp_bases env v) ==>
       ?i. MEM i insts /\ fmp_base_output i = SOME v /\
         ((MEM i.inst_opcode [ALLOCA; DALLOCA; BUMP] /\ id = i.inst_id) \/
          ?u. MEM (Var u) i.inst_operands /\ MEM id (fmp_bases env u))) ==>
    !v id. MEM id (fmp_bases (fmp_base_sweep scan env) v) ==>
       ?i. MEM i insts /\ fmp_base_output i = SOME v /\
         ((MEM i.inst_opcode [ALLOCA; DALLOCA; BUMP] /\ id = i.inst_id) \/
          ?u. MEM (Var u) i.inst_operands /\
              MEM id (fmp_bases (fmp_base_sweep scan env) u))
Proof
  Induct >> simp[fmp_base_sweep_def] >> rpt strip_tac >>
  qpat_assum `!e. EVERY _ scan /\ _ ==> _`
    (qspec_then `fmp_base_transfer h env` mp_tac) >>
  impl_tac
  >- (simp[] >> rpt strip_tac >>
      irule (SRULE [] fmp_base_transfer_origin) >> simp[]) >>
  simp[]
QED

Triviality fmp_base_iter_origin:
  !fuel env.
    (!v id. MEM id (fmp_bases env v) ==>
       ?i. MEM i insts /\ fmp_base_output i = SOME v /\
         ((MEM i.inst_opcode [ALLOCA; DALLOCA; BUMP] /\ id = i.inst_id) \/
          ?u. MEM (Var u) i.inst_operands /\ MEM id (fmp_bases env u))) ==>
    !v id. MEM id (fmp_bases (fmp_base_iter fuel insts env) v) ==>
       ?i. MEM i insts /\ fmp_base_output i = SOME v /\
         ((MEM i.inst_opcode [ALLOCA; DALLOCA; BUMP] /\ id = i.inst_id) \/
          ?u. MEM (Var u) i.inst_operands /\
              MEM id (fmp_bases (fmp_base_iter fuel insts env) u))
Proof
  Induct >> simp[fmp_base_iter_def] >> rpt gen_tac >> strip_tac >>
  IF_CASES_TAC >> simp[] >>
  qpat_assum `!e. _ ==> !v id. MEM id (fmp_bases (fmp_base_iter fuel insts e) v) ==> _`
    (qspec_then `fmp_base_sweep insts env` mp_tac) >>
  impl_tac
  >- (mp_tac (Q.SPECL [`insts`, `env`] fmp_base_sweep_origin) >>
      simp[EVERY_MEM]) >>
  simp[]
QED

Theorem fmp_base_output_member:
  fmp_base_output j = SOME v ==> MEM v j.inst_outputs
Proof
  simp[fmp_base_output_def, fmp_single_output_def] >>
  Cases_on `j.inst_opcode = BUMP` >> simp[] >>
  Cases_on `j.inst_outputs` >> simp[] >>
  Cases_on `t` >> simp[] >> Cases_on `t'` >> simp[]
QED

Theorem fmp_base_analyze_origin:
  fmp_base_analyze insts = SOME env /\ MEM id (fmp_bases env v) ==>
  ?i. MEM i insts /\ fmp_base_output i = SOME v /\
    ((MEM i.inst_opcode [ALLOCA; DALLOCA; BUMP] /\ id = i.inst_id) \/
     ?u. MEM (Var u) i.inst_operands /\ MEM id (fmp_bases env u))
Proof
  simp[fmp_base_analyze_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  irule (SRULE [] fmp_base_iter_origin) >> simp[fmp_bases_def]
QED

Theorem fmp_dalloca_query_exact:
  fmp_dalloca_query insts env v = SOME id <=>
  fmp_bases env v = [id] /\
  EXISTS (\inst. inst.inst_id = id /\ inst.inst_opcode = DALLOCA) insts
Proof
  Cases_on `fmp_bases env v` >> simp[fmp_dalloca_query_def] >>
  Cases_on `t` >> simp[] >> metis_tac[]
QED

Theorem fmp_allocation_live_variable:
  MEM v live /\ MEM id (fmp_bases env v) ==>
  fmp_allocation_live env insts live id
Proof
  simp[fmp_allocation_live_def, EXISTS_MEM] >> metis_tac[]
QED

Theorem fmp_allocation_live_escape:
  MEM inst insts /\ MEM v (fmp_escaping_operands inst) /\
  MEM id (fmp_bases env v) ==> fmp_allocation_live env insts live id
Proof
  simp[fmp_allocation_live_def, EXISTS_MEM] >> metis_tac[]
QED
