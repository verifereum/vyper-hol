Theory functionInlinerSiteReplayAdvanceAllocation
Ancestors
  functionInlinerSiteReplayAdvanceCode functionInlinerSiteRun functionInlinerSiteStep
  functionInlinerSiteRel functionInlinerSiteInv functionInlinerContract
  o1LowerDloadOccurrence o1LowerDloadJointRelation ptrDiscipline unitShapeDefs unitTransformDefs
  memLocDefs pointerConfinedDefs o1LowerDloadShared contextCodegenRel
  venomWf venomInst venomInstProofs venomState venomExecSemantics venomExecProofs
  allocaFrontierBound frameAllocationEffects functionInlinerSiteFitStatic
  functionInlinerSiteFitAllocGeometry vyperCompiler finite_map list pred_set arithmetic words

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

Triviality inl_replay_allocation_update:
  ld_joint_erasure sites B ==>
  ld_joint_erasure (sites |+ (id,(b,c,z))) (B |+ (id,(b,z)))
Proof
  strip_tac >> fs[ld_joint_erasure_def, FLOOKUP_UPDATE] >>
  rpt gen_tac >> IF_CASES_TAC >> fs[]
QED

Triviality inl_replay_alloca_witness:
  i.inst_opcode = ALLOCA /\ i.inst_operands = [Lit sz] /\
  step_inst_base i s = OK sp /\ FLOOKUP sp.vs_allocas i.inst_id = SOME (b,z) ==>
  sp.vs_fmp = s.vs_fmp /\
  (case FLOOKUP s.vs_allocas i.inst_id of
    NONE => b = s.vs_alloca_next /\ z = alloca_size i
  | SOME p => p = (b,z))
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
  asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
  simp[exec_alloca_def, AllCaseEqs(), LET_THM] >>
  rpt strip_tac >> gvs[update_var_def, FLOOKUP_UPDATE, alloca_size_def]
QED

(* Re-executing a cached allocation leaves its occurrence entry exactly
   unchanged. Only a genuinely new occurrence needs a geometry proof. *)
Triviality inl_replay_alloca_ledger:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f rest a suspended sites dyn /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  vs.vs_allocas = FEMPTY /\ lo <= vs.vs_alloca_next /\
  EVERY wf_function C.ctx_functions /\ inlined_frames_fit vs C /\ inlined_frames_fit vs C' /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  i.inst_opcode = ALLOCA /\ i.inst_operands = [Lit sz] /\
  a.ia_inst.inst_opcode = ALLOCA /\ a.ia_inst.inst_operands = [Lit sz] /\
  a.ia_inst.inst_id = f.if_alloca_id i.inst_id /\
  (FLOOKUP s.vs_allocas i.inst_id = NONE ==> a.ia_inst.inst_id NOTIN inl_paid_allocas (f::rest)) /\
  step_inst_base i s = OK sp /\ step_inst_base a.ia_inst a.ia_state = OK tp /\
  FLOOKUP sp.vs_allocas i.inst_id = SOME (b,z) /\
  FLOOKUP tp.vs_allocas a.ia_inst.inst_id = SOME (c,z) ==>
  let sites' = sites |+ ((owner,i.inst_id),(b,c,z)) in
  sites SUBMAP sites' /\ ld_joint_erasure sites' (occurrence_sites_step owner B i sp) /\
  ld_joint_geometry sites' (FEMPTY : (num # num) |-> (num # num)) lo (owner::MAP (\u. u.of_owner) U) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites'
     (FEMPTY : (num # num) |-> (num # num))) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn sp tp
Proof
  simp[LET_THM] >> disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  `sp.vs_fmp = s.vs_fmp /\
   (case FLOOKUP s.vs_allocas i.inst_id of
     NONE => b = s.vs_alloca_next /\ z = alloca_size i
   | SOME p => p = (b,z))` by metis_tac[inl_replay_alloca_witness] >>
  `tp.vs_fmp = a.ia_state.vs_fmp /\
   (case FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id of
     NONE => c = a.ia_state.vs_alloca_next /\ z = alloca_size a.ia_inst
   | SOME p => p = (c,z))` by metis_tac[inl_replay_alloca_witness] >>
  `inl_dynamic_geometry (dyn_floor C vs) dyn sp tp` by
    (qpat_x_assum `inl_dynamic_geometry _ dyn s _` mp_tac >>
     asm_rewrite_tac[inl_dynamic_geometry_def]) >>
  `FLOOKUP B (owner,i.inst_id) = FLOOKUP s.vs_allocas i.inst_id` by
    fs[occurrence_annotation_ok_def, occurrence_allocas_ok_def] >>
  Cases_on `FLOOKUP s.vs_allocas i.inst_id` >> fs[]
  >- (`FLOOKUP sites (owner,i.inst_id) = NONE` by
        fs[ld_joint_erasure_def, flookup_thm] >>
      `raw_reachable vs C fn i s` by
        metis_tac[occ_frame_reachable_projection, frameRawProjectionTheory.frame_reachable_raw] >>
      `s.vs_alloca_next + alloca_size i < dimword (:256) /\
       (ctx_has_dalloca C ==> s.vs_alloca_next + alloca_size i <= w2n vs.vs_initial_fmp)` by
        (qpat_x_assum `inlined_frames_fit vs C` (strip_assume_tac o PURE_REWRITE_RULE [inlined_frames_fit_def]) >>
         first_x_assum drule >> simp[]) >>
      `step_inst 0 C' a.ia_inst a.ia_state = OK tp` by simp[step_inst_non_invoke] >>
      `ld_joint_geometry (sites |+ ((owner,i.inst_id),(s.vs_alloca_next,c,alloca_size i)))
         (FEMPTY : (num # num) |-> (num # num)) lo (owner::MAP (\u. u.of_owner) U) /\
       (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo
         (sites |+ ((owner,i.inst_id),(s.vs_alloca_next,c,alloca_size i)))
         (FEMPTY : (num # num) |-> (num # num)))` by
        (drule inl_fit_alloca_fresh_geometry >>
         disch_then (qspecl_then [`alloca_size i`, `tp`, `0`, `c`, `s.vs_alloca_next`] mp_tac) >>
         qpat_x_assum `(case FLOOKUP _ _ of NONE => _ | SOME _ => _)` mp_tac >> simp[]) >>
      simp[occurrence_sites_step_def] >> conj_tac
      >- fs[flookup_thm] >>
      irule inl_replay_allocation_update >> simp[]) >>
  `?c0. FLOOKUP sites (owner,i.inst_id) = SOME (b,c0,z) /\
        FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id = SOME (c0,z)` by
    (qpat_x_assum `inl_R _ _ _ _ _ _ _ _` mp_tac >>
     simp[inl_R_def, LET_THM] >> strip_tac >>
     qpat_x_assum `!a b z. FLOOKUP _ a = SOME (b,z) ==> _`
       (qspecl_then [`i.inst_id`, `b`, `z`] mp_tac) >> fs[]) >>
  `FLOOKUP sites (owner,i.inst_id) = SOME (b,c,z)` by fs[] >>
  `sites |+ ((owner,i.inst_id),(b,c,z)) = sites` by
    (simp[Once FLOOKUP_EXT, FUN_EQ_THM, FLOOKUP_UPDATE] >>
     rpt strip_tac >> IF_CASES_TAC >> fs[]) >>
  `B |+ ((owner,i.inst_id),(b,z)) = B` by
    (simp[Once FLOOKUP_EXT, FUN_EQ_THM, FLOOKUP_UPDATE] >>
     rpt strip_tac >> IF_CASES_TAC >> fs[]) >>
  simp[occurrence_sites_step_def, SUBMAP_REFL] >> fs[flookup_thm]
QED

Theorem inl_advance_alloca_effect:
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\ ptr_discipline lo C vs /\ lo <= vs.vs_alloca_next /\
  inlined_frames_fit vs C /\ inlined_frames_fit vs C' /\ (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f rest a suspended sites dyn /\
  active_inst fn i s /\ i.inst_opcode = ALLOCA /\ step_inst_base i s = OK sp ==>
  a.ia_inst.inst_opcode = ALLOCA /\ inst_wf a.ia_inst /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
  ?tp sites'. step_inst_base a.ia_inst a.ia_state = OK tp /\
    inl_R lo D (step_taint i s sp tn) sites' dyn (inl_site_clone_ids site)
      ((f with <|if_state := sp; if_occ := occurrence_step owner HP H i sp;
         if_prov := step_prov PG G i sp; if_tvar := (step_taint i s sp tn).t_var|>)::rest) tp /\
    sites SUBMAP sites' /\ ld_joint_erasure sites' (occurrence_sites_step owner B i sp) /\
    ld_joint_geometry sites' (FEMPTY : (num # num) |-> (num # num)) lo
      (owner::MAP (\u. u.of_owner) U) /\
    (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites'
      (FEMPTY : (num # num) |-> (num # num))) /\
    inl_dynamic_geometry (dyn_floor C vs) dyn sp tp
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `inliner_shape_ok C /\ mem_inv raw_mem_ok C vs /\ inliner_site_fresh C ist` by fs[inliner_site_inv_def] >>
  `EVERY wf_function C.ctx_functions` by fs[inliner_shape_ok_def, LET_THM] >>
  `vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY` by
    fs[o1PassContractTheory.o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `!g u v. MEM g rest /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v` by
    (rpt gen_tac >> disch_tac >> irule inl_site_replay_disjoint >> metis_tac[]) >>
  `~MEM i.inst_opcode [JMP; JNZ; PHI; INVOKE; RET; RETFMP] /\ ~is_param_opcode i.inst_opcode` by
    simp[is_param_opcode_def] >>
  drule_all inl_fit_boundary_value_inst >> strip_tac >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  drule occ_frame_reachable_projection >> strip_tac >>
  drule_all inl_advance_source_code >> strip_tac >>
  `?sz v. i.inst_operands = [Lit sz] /\ i.inst_outputs = [v]` by
    (qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def, LENGTH_EQ_NUM_compute] >> metis_tac[]) >>
  `a.ia_inst.inst_opcode = ALLOCA /\ a.ia_inst.inst_operands = [Lit sz] /\
   a.ia_inst.inst_outputs = [f.if_var v]` by fs[inl_operands_mapped_def, inl_map_operand_def] >>
  `INJ f.if_var UNIV UNIV` by metis_tac[inl_site_position_wf] >>
  `occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s` by
    metis_tac[occ_frame_reachable_annotation] >>
  `(FLOOKUP s.vs_allocas i.inst_id = NONE ==>
    FLOOKUP sites (owner,i.inst_id) = NONE /\
    a.ia_inst.inst_id NOTIN inl_paid_allocas (f::rest) /\
    !c z. FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id = SOME (c,z) ==> z = w2n sz)` by
    (strip_tac >> drule_all inl_fit_static_cache_credit >> strip_tac >>
     conj_tac >-
       (`FLOOKUP B (owner,i.inst_id) = NONE` by
          (qpat_x_assum `occurrence_annotation_ok _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
           simp[occurrence_annotation_ok_def, occurrence_allocas_ok_def] >> metis_tac[]) >>
        fs[ld_joint_erasure_def, flookup_thm]) >>
     `alloca_size i = w2n sz` by asm_simp_tac (srw_ss()) [alloca_size_def] >> metis_tac[]) >>
  `!u. f.if_var u = f.if_var v ==> u = v` by fs[INJ_DEF] >>
  `!g u. MEM g rest /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v` by metis_tac[] >>
  `(FLOOKUP f.if_state.vs_allocas i.inst_id = NONE ==>
    FLOOKUP sites (f.if_owner,i.inst_id) = NONE /\
    a.ia_inst.inst_id NOTIN inl_paid_allocas (f::rest) /\
    !c z. FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id = SOME (c,z) ==> z = w2n sz)` by metis_tac[] >>
  `a.ia_inst.inst_id = f.if_alloca_id i.inst_id` by metis_tac[] >>
  drule_all inl_alloca_step >> simp_tac bool_ss [LET_THM] >> strip_tac >>
  `s' = sp` by metis_tac[exec_result_11] >> qpat_x_assum `s' = sp` SUBST_ALL_TAC >>
  `FLOOKUP s.vs_allocas i.inst_id = NONE ==> a.ia_inst.inst_id NOTIN inl_paid_allocas (f::rest)` by
    metis_tac[] >>
  drule_all inl_replay_alloca_ledger >> simp_tac bool_ss [LET_THM] >> strip_tac >>
  `inst_wf a.ia_inst` by
    (qpat_assum `a.ia_inst.inst_opcode = ALLOCA` mp_tac >>
     qpat_assum `a.ia_inst.inst_operands = [Lit sz]` mp_tac >>
     qpat_assum `a.ia_inst.inst_outputs = [f.if_var v]` mp_tac >>
     simp_tac (srw_ss()) [inst_wf_def] >> metis_tac[]) >>
  asm_rewrite_tac[listTheory.MAP] >>
  qexistsl_tac [`t'`, `sites |+ ((owner,i.inst_id),(b,c,z))`] >>
  asm_rewrite_tac[occurrence_step_def, occurrence_out_def, step_prov_def, out_prov_def,
    set_prov_def, optionTheory.OPTION_MAP_DEF, listTheory.list_case_def, pairTheory.pair_case_def] >>
  simp_tac (srw_ss()) [] >>
  qpat_x_assum `inl_R _ _ (step_taint _ _ _ _) _ _ _ _ _` mp_tac >> asm_rewrite_tac[]
QED
