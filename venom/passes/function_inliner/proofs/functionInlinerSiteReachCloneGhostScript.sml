Theory functionInlinerSiteReachCloneGhost
Ancestors
  functionInlinerSiteReachSync functionInlinerSiteReachCalls ptrDiscipline
  venomState venomExecSemantics tailMergeStep finite_map pred_set list

Theorem clone_return_prov_restrict[local]:
  sites0 SUBMAP sites /\ dyn0 SUBMAP dyn /\
  inl_reach_prov sites0 dyn0 h g tg0 /\ inl_reach_prov sites dyn h g tg ==>
  inl_reach_prov sites0 dyn0 h g tg
Proof
  Cases_on `g` >> Cases_on `h` >> simp[inl_reach_prov_def, pairTheory.FORALL_PROD] >>
  TRY (PairCases_on `x'` >> simp[]) >> TRY (PairCases_on `x` >> simp[]) >>
  metis_tac[FLOOKUP_SUBMAP, optionTheory.SOME_11]
QED

Theorem inl_reach_clone_return_live_ghost:
  sites0 SUBMAP sites /\ dyn0 SUBMAP dyn /\
  inl_reach_live_ghost discarded sites0 dyn0 g G0 tv0 /\
  inl_reach_live_ghost discarded sites dyn g G tt.t_var /\ g.if_var = I /\
  bind_outputs outs vals (merge_callee_state g.if_state s) = SOME sp /\
  G' = DRESTRICT G (COMPL (set outs)) /\
  (!v. op_taint tt' (Var v) = if MEM v outs then {} else op_taint tt (Var v)) ==>
  inl_reach_live_ghost (discarded DIFF set outs) sites0 dyn0
    (inl_reach_return_frame g outs (sp with vs_inst_idx := idx)) G' tt'.t_var
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  PURE_REWRITE_TAC [inl_reach_live_ghost_def] >>
  gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `v IN FDOM _` (assume_tac o SIMP_RULE (srw_ss()) [inl_reach_return_frame_def, LET_THM]) >>
  simp_tac (srw_ss()) [inl_reach_return_frame_def, LET_THM,
    ASSUME ``g.if_var = (I : string -> string)``] >>
  qpat_assum `!v. op_taint tt' (Var v) = _` (qspec_then `v` assume_tac) >>
  Cases_on `MEM v outs`
  >- gvs[op_taint_def, FLOOKUP_DRESTRICT, inl_reach_prov_def] >>
  `v NOTIN discarded` by gvs[] >>
  `v IN FDOM g.if_state.vs_vars` by
    (`lookup_var v sp = lookup_var v (merge_callee_state g.if_state s)` by
       metis_tac[bind_outputs_lookup_outside] >>
     Cases_on `v IN FDOM g.if_state.vs_vars` >>
     gvs[lookup_var_def, merge_callee_state_def, FLOOKUP_DEF]) >>
  qpat_x_assum `inl_reach_live_ghost discarded sites0 dyn0 g G0 tv0`
    (qspec_then `v` mp_tac o REWRITE_RULE[inl_reach_live_ghost_def]) >>
  qpat_x_assum `inl_reach_live_ghost discarded sites dyn g G tt.t_var`
    (qspec_then `v` mp_tac o REWRITE_RULE[inl_reach_live_ghost_def]) >>
  gvs[FLOOKUP_DRESTRICT, op_taint_def] >>
  rpt strip_tac >> metis_tac[clone_return_prov_restrict]
QED

Theorem inl_reach_clone_return_ghost:
  sites0 SUBMAP sites /\ dyn0 SUBMAP dyn /\
  inl_reach_frame_ghost sites0 dyn0 g G0 tv0 /\
  inl_reach_frame_ghost sites dyn g G tt.t_var /\ g.if_var = I /\
  bind_outputs outs vals (merge_callee_state g.if_state s) = SOME sp /\
  G' = DRESTRICT G (COMPL (set outs)) /\
  (!v. op_taint tt' (Var v) = if MEM v outs then {} else op_taint tt (Var v)) ==>
  inl_reach_frame_ghost sites0 dyn0
    (inl_reach_return_frame g outs (sp with vs_inst_idx := idx)) G' tt'.t_var
Proof
  mp_tac (Q.INST [`discarded` |-> `{}:string set`] (SPEC_ALL inl_reach_clone_return_live_ghost)) >>
  simp_tac (srw_ss()) [inl_reach_live_ghost_def, inl_reach_frame_ghost_def]
QED
