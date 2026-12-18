Theory gasOriginPtrLabels
Ancestors
  fragGasOriginPtrLoop fragGasOriginPtrExec fragGasOrigin fragGasOriginPtr fragExec
  venomExecProps venomExecSemantics venomState venomVarDomain[qualified]
  ptrSafetyTransport[qualified] ptrDiscipline

Theorem gas_origin_edge_preserves_labels[local]:
  gas_origin_edge memory explicit ctx func s marks (OK t) ==>
  t.vs_labels = s.vs_labels
Proof
  rw[gas_origin_edge_def] >> gvs[exit_result_def] >>
  imp_res_tac step_inst_preserves_labels_always >>
  imp_res_tac eval_phis_preserves_labels >>
  gvs[jump_to_def] >> metis_tac[step_inst_preserves_labels_always]
QED

Theorem gas_origin_path_preserves_labels:
  !memory explicit ctx func s marks r.
    gas_origin_path memory explicit ctx func s marks r ==>
    !t. r = OK t ==> t.vs_labels = s.vs_labels
Proof
  ho_match_mp_tac gas_origin_path_ind >> rpt conj_tac >>
  rpt strip_tac >> gvs[]
  >- metis_tac[gas_origin_edge_preserves_labels]
  >> gvs[exit_result_def]
QED

Theorem gas_origin_ptr_path_preserves_labels:
  gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
    (s,G,tn) marks (OK t,G',tn') ==> t.vs_labels = s.vs_labels
Proof
  metis_tac[gas_origin_ptr_path_projections, gas_origin_path_preserves_labels]
QED

Theorem gas_origin_edge_vars_grow[local]:
  gas_origin_edge memory explicit ctx func s marks (OK t) ==>
  FDOM s.vs_vars SUBSET FDOM t.vs_vars
Proof
  rw[gas_origin_edge_def] >> gvs[exit_result_def, jump_to_def] >>
  imp_res_tac venomVarDomainTheory.step_inst_vars_grow >>
  imp_res_tac venomExecProofsTheory.eval_phis_vars_grow
  >- (irule pred_setTheory.SUBSET_TRANS >> goal_assum (drule_at Any) >> simp[]) >>
  qpat_x_assum `OK _ = step_inst _ _ _ _` (SUBST_ALL_TAC o SYM) >>
  fs[exit_result_def]
QED

Theorem gas_origin_path_vars_grow[local]:
  !memory explicit ctx func s marks r.
    gas_origin_path memory explicit ctx func s marks r ==>
    !t. r = OK t ==> FDOM s.vs_vars SUBSET FDOM t.vs_vars
Proof
  ho_match_mp_tac gas_origin_path_ind >> rpt conj_tac >>
  rpt strip_tac >> gvs[]
  >- (drule gas_origin_edge_vars_grow >> strip_tac >>
      irule pred_setTheory.SUBSET_TRANS >> goal_assum (drule_at Any) >> simp[]) >>
  gvs[exit_result_def]
QED

Theorem gas_origin_path_defined_operands:
  gas_origin_path memory explicit ctx func s marks (OK t) /\
  EVERY (\op. IS_SOME (eval_operand op s)) refs ==>
  EVERY (\op. IS_SOME (eval_operand op t)) refs
Proof
  strip_tac >>
  drule gas_origin_path_preserves_labels >> simp[] >> strip_tac >>
  drule gas_origin_path_vars_grow >> simp[] >> strip_tac >>
  gvs[listTheory.EVERY_MEM] >> gen_tac >> strip_tac >>
  qpat_assum `!op. MEM op refs ==> _` (drule_then assume_tac) >>
  Cases_on `op` >>
  fs[eval_operand_def, lookup_var_def, finite_mapTheory.FLOOKUP_DEF,
     pred_setTheory.SUBSET_DEF] >>
  first_x_assum irule >> first_assum ACCEPT_TAC
QED

Theorem gas_origin_ptr_path_defined_operands:
  gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
    (s,G,tn) marks (OK t,G',tn') /\
  EVERY (\op. IS_SOME (eval_operand op s)) refs ==>
  EVERY (\op. IS_SOME (eval_operand op t)) refs
Proof
  strip_tac >> drule gas_origin_ptr_path_projections >> strip_tac >>
  drule_all gas_origin_path_defined_operands >> simp[]
QED

Theorem member_origin_allocas_from:
  gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
    (s,G,tn) marks (OK t,G',tn') /\
  allocas_from lower s /\ lower <= s.vs_alloca_next /\ lo <= lower ==>
  allocas_from lower t /\ lower <= t.vs_alloca_next
Proof
  strip_tac >> drule gas_origin_ptr_path_projections >> strip_tac >>
  drule ptrSafetyTransportTheory.member_path_allocas_from >> simp[]
QED
