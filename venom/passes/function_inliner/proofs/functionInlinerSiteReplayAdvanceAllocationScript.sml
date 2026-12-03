Theory functionInlinerSiteReplayAdvanceAllocation
Ancestors
  functionInlinerSiteReplayAdvanceCode functionInlinerSiteRun functionInlinerSiteStep
  functionInlinerSiteRel functionInlinerSiteInv functionInlinerContract
  o1LowerDloadOccurrence ptrDiscipline unitShapeDefs unitTransformDefs
  memLocDefs pointerConfinedDefs o1LowerDloadShared contextCodegenRel
  venomWf venomInst venomInstProofs venomState venomExecSemantics venomExecProofs
  allocaFrontierBound finite_map list pred_set arithmetic words

Triviality inl_replay_grow_dynamic:
  inl_dynamic_geometry fl dyn s t /\ fl <= w2n s.vs_fmp /\ fl <= w2n t.vs_fmp /\
  w2n sp.vs_fmp = w2n s.vs_fmp + z /\ w2n tp.vs_fmp = w2n t.vs_fmp + z ==>
  let b = w2n s.vs_fmp; c = w2n t.vs_fmp;
      dyn' = if z = 0 then dyn else dyn |+ ((b,z),c)
  in dyn SUBMAP dyn' /\ inl_dynamic_geometry fl dyn' sp tp
Proof
  simp[LET_THM] >> disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `z = 0`
  >- (qpat_x_assum `inl_dynamic_geometry _ _ _ _` mp_tac >>
      asm_rewrite_tac[inl_dynamic_geometry_def, SUBMAP_REFL, ADD_CLAUSES]) >>
  `FLOOKUP dyn (w2n s.vs_fmp,z) = NONE` by
    (Cases_on `FLOOKUP dyn (w2n s.vs_fmp,z)` >> fs[inl_dynamic_geometry_def] >>
     qpat_assum `!b z c. FLOOKUP dyn (b,z) = SOME c ==> _` drule >> decide_tac) >>
  fs[inl_dynamic_geometry_def, SUBMAP_FLOOKUP_EQN, FLOOKUP_UPDATE] >>
  rpt conj_tac
  >- (rpt strip_tac >> IF_CASES_TAC >> fs[]) >>
  rpt gen_tac >> simp[AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  TRY (first_x_assum drule_all >> simp[] >> NO_TAC) >>
  metis_tac[LESS_EQ_TRANS, LESS_EQ_ADD]
QED

Triviality inl_replay_dynamic_fresh:
  inl_dynamic_geometry fl dyn s t /\ z <> 0 ==>
  FLOOKUP dyn (w2n s.vs_fmp,z) = NONE
Proof
  simp[inl_dynamic_geometry_def] >> strip_tac >>
  Cases_on `FLOOKUP dyn (w2n s.vs_fmp,z)` >> simp[] >>
  qpat_assum `!b z c. FLOOKUP dyn (b,z) = SOME c ==> _` drule >> decide_tac
QED

Theorem inl_advance_dalloca_local:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_dynamic_geometry fl dyn f.if_state t /\ fl <= w2n f.if_state.vs_fmp /\
  i.inst_opcode = DALLOCA /\ i.inst_operands = [op] /\ i.inst_outputs = [v] /\
  j.inst_opcode = DALLOCA /\ j.inst_operands = [op'] /\ j.inst_outputs = [f.if_var v] /\
  eval_operand op f.if_state = SOME sz /\ eval_operand op' t = SOME sz /\
  dalloca_no_wrap j t /\ inl_effect_outputs f rest i j /\
  step_inst_base i f.if_state = OK sp ==>
  ?tp dyn'. step_inst_base j t = OK tp /\
    inl_R lo D (step_taint i f.if_state sp tn) sites dyn' clone_ids
      ((f with <|if_state := sp; if_occ := occurrence_step f.if_owner HP f.if_occ i sp;
       if_prov := step_prov PG f.if_prov i sp; if_tvar := (step_taint i f.if_state sp tn).t_var|>)::rest) tp /\
    dyn SUBMAP dyn' /\ inl_dynamic_geometry fl dyn' sp tp
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qabbrev_tac `z = venomLayout$ceil32 (w2n (sz:bytes32))` >>
  qabbrev_tac `b = w2n f.if_state.vs_fmp` >>
  qabbrev_tac `c = w2n t.vs_fmp` >>
  qabbrev_tac `dyn' = if z = 0 then dyn else dyn |+ ((b,z),c)` >>
  `b <= c` by fs[Abbr`b`, Abbr`c`, inl_R_def, LET_THM] >>
  `c+z < dimword (:256)` by
    (qpat_x_assum `dalloca_no_wrap j t` mp_tac >> simp[dalloca_no_wrap_def, Abbr`c`, Abbr`z`]) >>
  `b+z < dimword (:256) /\ fl <= c` by decide_tac >>
  `(!u. f.if_var u = f.if_var v ==> u = v) /\
   (!g u. MEM g rest /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v)` by
    fs[inl_effect_outputs_def, INJ_DEF] >>
  `venomLayout$ceil32 (w2n sz) <> 0 ==> FLOOKUP dyn (w2n f.if_state.vs_fmp,venomLayout$ceil32 (w2n sz)) = NONE` by
    (disch_tac >> irule inl_replay_dynamic_fresh >> metis_tac[]) >>
  drule_all inl_dalloca_relation_step >> simp[LET_THM] >>
  disch_then (qspecl_then [`PG`, `HP`] (qx_choose_then `tp` strip_assume_tac)) >>
  `w2n f.if_state.vs_fmp <= w2n t.vs_fmp` by fs[Abbr`b`, Abbr`c`] >>
  `w2n sp.vs_fmp = w2n f.if_state.vs_fmp + z /\ w2n tp.vs_fmp = w2n t.vs_fmp + z` by
    (drule_all inl_dalloca_step >> simp[LET_THM, Abbr`z`] >> metis_tac[]) >>
  `fl <= w2n f.if_state.vs_fmp /\ fl <= w2n t.vs_fmp` by fs[Abbr`b`, Abbr`c`] >>
  drule_all inl_replay_grow_dynamic >> simp[LET_THM] >> strip_tac >>
  qexists_tac `dyn'` >> simp[]
QED

(* Spend target headroom only at the instruction certified by the active
   execution prefix. The source floor comes from the source memory invariant. *)
Theorem inl_advance_dalloca_effect:
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\ ptr_discipline lo C vs /\ inlined_dallocas_fit vs C' /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f rest a suspended sites dyn /\
  active_inst fn i s /\ i.inst_opcode = DALLOCA /\ step_inst_base i s = OK sp ==>
  a.ia_inst.inst_opcode = DALLOCA /\
  ?tp dyn'. step_inst_base a.ia_inst a.ia_state = OK tp /\
    inl_R lo D (step_taint i s sp tn) sites dyn' (inl_site_clone_ids site)
      ((f with <|if_state := sp; if_occ := occurrence_step owner HP H i sp;
       if_prov := step_prov PG G i sp; if_tvar := (step_taint i s sp tn).t_var|>)::rest) tp /\
    dyn SUBMAP dyn' /\ inl_dynamic_geometry (dyn_floor C vs) dyn' sp tp /\
    inl_effect_outputs f rest i a.ia_inst
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `inliner_shape_ok C /\ mem_inv raw_mem_ok C vs /\ inliner_site_fresh C ist` by fs[inliner_site_inv_def] >>
  `vs.vs_vars = FEMPTY` by fs[o1PassContractTheory.o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `!g u v. MEM g rest /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v` by
    (rpt gen_tac >> disch_tac >> irule inl_site_replay_disjoint >> metis_tac[]) >>
  drule inl_site_boundary_frontier >> strip_tac >>
  `dalloca_no_wrap a.ia_inst a.ia_state` by
    (qpat_assum `inlined_dallocas_fit _ _` (irule o REWRITE_RULE [inlined_dallocas_fit_def]) >> metis_tac[]) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  drule occ_frame_reachable_projection >> strip_tac >>
  drule_all inl_advance_source_code >> strip_tac >>
  drule_all inl_advance_occurrence_env >> strip_tac >>
  `dyn_floor C vs <= w2n s.vs_fmp` by
    (`EVERY wf_function C.ctx_functions` by fs[inliner_shape_ok_def, LET_THM] >>
     drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
     `raw_mem_ok C fn i s` by fs[unitMemInvTheory.mem_inv_raw_reachable] >>
     `ctx_has_dalloca C` by metis_tac[frameAllocationOwnershipTheory.frame_reachable_dalloca] >>
     fs[dyn_floor_def, unitMemInvTheory.raw_mem_ok_def] >>
     metis_tac[ctxLookupAgreeTheory.raw_reachable_initial_fmp]) >>
  `wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
   ~MEM i.inst_opcode [JMP; JNZ; PHI; INVOKE; RET; RETFMP] /\ ~is_param_opcode i.inst_opcode` by
    simp[is_param_opcode_def] >>
  drule_all inl_site_replay_value_code >> strip_tac >>
  drule_all inl_site_position_wf >> strip_tac >>
  `inl_effect_outputs f rest i a.ia_inst` by simp[inl_effect_outputs_def] >>
  `?op v. i.inst_operands = [op] /\ i.inst_outputs = [v]` by
    (qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def, LENGTH_EQ_NUM_compute] >> metis_tac[]) >>
  `?sz. eval_operand op s = SOME sz` by
    (qpat_x_assum `step_inst_base i s = OK sp` mp_tac >>
     asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]) >>
  `MEM op i.inst_operands /\ ~is_pointer_preserving_op i.inst_opcode /\
   ~MEM i.inst_opcode [INVOKE; LT; GT; EQ; ASSIGN; PHI; RET; RETFMP; DRET;
                        MUL; SHL; SHR; SAR; MSTORE; SSTORE; TSTORE; ISTORE] /\
   (FILTER ($= op) i.inst_operands = [op] ==>
     !io. mem_read_ops i = SOME io \/ mem_write_ops i = SOME io ==> io.iao_ofst <> op)` by
    simp[is_pointer_preserving_op_def, mem_read_ops_def, mem_write_ops_def] >>
  `eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME sz` by metis_tac[inl_replay_scalar_exact] >>
  `a.ia_inst.inst_opcode = DALLOCA /\ a.ia_inst.inst_operands = [inl_map_operand f.if_var op] /\
   a.ia_inst.inst_outputs = [f.if_var v] /\
   step_inst_base i f.if_state = OK sp /\ eval_operand op f.if_state = SOME sz /\
   inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state a.ia_state /\
   dyn_floor C vs <= w2n f.if_state.vs_fmp` by fs[inl_operands_mapped_def] >>
  drule_all inl_advance_dalloca_local >>
  disch_then (qspecl_then [`PG`, `HP`] strip_assume_tac) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`tp`, `dyn'`] >> simp[] >>
  qpat_x_assum `inl_R _ _ (step_taint _ _ _ _) _ _ _ _ _` mp_tac >> simp[]
QED
