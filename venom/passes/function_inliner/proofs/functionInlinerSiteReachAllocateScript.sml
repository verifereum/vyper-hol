Theory functionInlinerSiteReachAllocate
Ancestors
  functionInlinerSiteReachSync functionInlinerSiteReachOperands
  functionInlinerSiteFitStatic functionInlinerSiteFitDynamic functionInlinerSiteFitVarSupport
  functionInlinerSiteRun functionInlinerSiteStep functionInlinerSiteGuard
  functionInlinerContract functionInlinerSiteRel functionInlinerSiteReplayAdvance
  o1LowerDloadOccurrence o1LowerDloadJointRelation allocaCacheProps
  functionInlinerSiteReachAllocationGeometry frameActivationSeparation
  fnFrameRequestPrefix venomExecProofs venomInstProofs lowerDloadPtrRawReachable
  oracleExecProps lowerDloadReachableFloor o1LowerDloadStackFrontier ptrDisciplineEmptyTaint
  contextRawReachable contextCodegenRel o1PassContract venomWf venomInst
  venomState venomExecSemantics unitTransformDefs ptrDiscipline vyperCompiler
  finite_map pred_set words list arithmetic

(* Consume the layout's mapped IDs, not an equality of the source and
   target cache domains. In particular a cached clone site can be unpaid. *)
Theorem inl_reach_allocate_mapped[local]:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inl_reach_aligned vs C C' lo D site s t w /\
  MEM s.rc_inst.inst_opcode [ALLOCA; DALLOCA] ==>
  t.rc_inst.inst_opcode = s.rc_inst.inst_opcode /\
  inl_operands_mapped w.rw_frame.if_var s.rc_inst t.rc_inst /\
  t.rc_inst.inst_outputs = MAP w.rw_frame.if_var s.rc_inst.inst_outputs /\
  (s.rc_inst.inst_opcode = ALLOCA ==>
   t.rc_inst.inst_id = w.rw_frame.if_alloca_id s.rc_inst.inst_id)
Proof
  strip_tac >>
  fs[inl_reach_aligned_def] >>
  `~MEM s.rc_inst.inst_opcode [JMP; JNZ; PHI; INVOKE; RET; RETFMP] /\
   ~is_param_opcode s.rc_inst.inst_opcode` by gvs[is_param_opcode_def] >>
  drule_all inl_fit_boundary_value_inst >> simp[]
QED

Theorem inl_reach_allocate_static[local]:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  vs.vs_allocas = FEMPTY /\ inl_reach_aligned vs C C' lo D site s t w /\
  s.rc_inst.inst_opcode = ALLOCA /\
  FLOOKUP s.rc_state.vs_allocas s.rc_inst.inst_id = NONE ==>
  FLOOKUP w.rw_sites (w.rw_owner,s.rc_inst.inst_id) = NONE /\
  t.rc_inst.inst_id NOTIN inl_paid_allocas (w.rw_frame::w.rw_coframes) /\
  (!b z. FLOOKUP t.rc_state.vs_allocas t.rc_inst.inst_id = SOME (b,z) ==>
         z = alloca_size s.rc_inst)
Proof
  strip_tac >> fs[inl_reach_aligned_def] >>
  drule_all inl_fit_static_cache_credit >> strip_tac >>
  `FLOOKUP w.rw_births (w.rw_owner,s.rc_inst.inst_id) = NONE` by
    fs[occurrence_annotation_ok_def, occurrence_allocas_ok_def] >>
  `FDOM w.rw_sites = FDOM w.rw_births` by
    fs[inl_site_boundary_def, ld_joint_erasure_def] >>
  `FLOOKUP w.rw_sites (w.rw_owner,s.rc_inst.inst_id) = NONE` by
    fs[FLOOKUP_DEF] >>
  metis_tac[]
QED

Theorem inl_reach_allocate_dynamic[local]:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  o1_run_state_ok vs /\ inliner_guarded_access lo C vs /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  inl_reach_aligned vs C C' lo D site s t w /\
  s.rc_inst.inst_opcode = DALLOCA /\ s.rc_inst.inst_operands = [op] ==>
  t.rc_inst.inst_operands = [inl_map_operand w.rw_frame.if_var op] /\
  eval_operand (inl_map_operand w.rw_frame.if_var op) t.rc_state =
    eval_operand op s.rc_state
Proof
  strip_tac >>
  `MEM s.rc_inst.inst_opcode [ALLOCA; DALLOCA]` by simp[] >>
  drule_all inl_reach_allocate_mapped >> strip_tac >>
  drule_all inl_reach_aligned_operands >> simp[LET_THM] >> strip_tac >>
  gvs[inl_reach_aligned_def, inl_site_boundary_def] >>
  `EVERY wf_function C.ctx_functions` by fs[inliner_shape_ok_def, LET_THM] >>
  `raw_reachable vs C s.rc_fn s.rc_inst s.rc_state` by
    metis_tac[occ_frame_reachable_projection, frameRawProjectionTheory.frame_reachable_raw] >>
  `opaque_use_ok s.rc_fn` by metis_tac[inl_fit_raw_opaque] >>
  `taint_ok s.rc_fn s.rc_taint s.rc_inst s.rc_state` by
    (fs[inliner_guarded_access_def] >> metis_tac[]) >>
  drule_all inl_fit_dalloca_scalar >> strip_tac >>
  `inl_map_operand w.rw_frame.if_var op =
    (case op of Var v => Var (w.rw_frame.if_var v) | _ => op)` by
      (Cases_on `op` >> simp[inl_map_operand_def]) >>
  fs[] >> metis_tac[]
QED

Theorem inl_reach_allocation_inputs:
  inl_site_layout C C' id ist ist' site /\ inliner_guarded_site_inv D C vs ist /\
  o1_run_state_ok vs /\ inliner_guarded_access lo C vs /\
  inl_reach_aligned vs C C' lo D site s t w /\
  MEM s.rc_inst.inst_opcode [ALLOCA; DALLOCA] ==>
  t.rc_inst.inst_opcode = s.rc_inst.inst_opcode /\
  t.rc_inst.inst_outputs = MAP w.rw_frame.if_var s.rc_inst.inst_outputs /\
  (s.rc_inst.inst_opcode = ALLOCA ==>
    t.rc_inst.inst_id = w.rw_frame.if_alloca_id s.rc_inst.inst_id /\
    alloca_size t.rc_inst = alloca_size s.rc_inst /\
    (FLOOKUP s.rc_state.vs_allocas s.rc_inst.inst_id = NONE ==>
      FLOOKUP w.rw_sites (w.rw_owner,s.rc_inst.inst_id) = NONE /\
      t.rc_inst.inst_id NOTIN inl_paid_allocas (w.rw_frame::w.rw_coframes) /\
      !b z. FLOOKUP t.rc_state.vs_allocas t.rc_inst.inst_id = SOME (b,z) ==>
            z = alloca_size s.rc_inst)) /\
  (s.rc_inst.inst_opcode = DALLOCA ==>
    !op. s.rc_inst.inst_operands = [op] ==>
      t.rc_inst.inst_operands = [inl_map_operand w.rw_frame.if_var op] /\
      eval_operand (inl_map_operand w.rw_frame.if_var op) t.rc_state =
        eval_operand op s.rc_state)
Proof
  strip_tac >>
  `inliner_shape_ok C /\ (?P. EVERY (fn_ptr_ok P) C.ctx_functions)` by
    (fs[inliner_guarded_site_inv_def, EVERY_MEM] >> metis_tac[]) >>
  `vs.vs_allocas = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  drule_all inl_reach_allocate_mapped >> strip_tac >> simp[] >>
  conj_tac
  >- (strip_tac >> conj_tac
      >- (fs[inl_operands_mapped_def, alloca_size_def] >>
          Cases_on `s.rc_inst.inst_operands` >> simp[] >>
          Cases_on `t'` >> simp[] >> Cases_on `h` >> simp[inl_map_operand_def]) >>
      metis_tac[inl_reach_allocate_static]) >>
  metis_tac[inl_reach_allocate_dynamic]
QED

Theorem inl_reach_alloc_exec[local]:
  i.inst_opcode = ALLOCA /\ i.inst_operands = [Lit sz] ==>
  step_inst_base i s = exec_alloca i s sz
Proof
  strip_tac >> asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs]
QED

Theorem inl_reach_alloc_success[local]:
  i.inst_opcode = ALLOCA /\ step_inst_base i s = OK sp ==>
  ?sz v. i.inst_operands = [Lit sz] /\ i.inst_outputs = [v]
Proof
  strip_tac >> drule_all alloca_success_literal >> strip_tac >>
  `exec_alloca i s size_word = OK sp` by metis_tac[inl_reach_alloc_exec] >>
  Cases_on `i.inst_outputs` >> gvs[exec_alloca_def, AllCaseEqs()]
QED

Theorem inl_reach_dalloc_success[local]:
  i.inst_opcode = DALLOCA /\ step_inst_base i s = OK sp ==>
  ?op v sz. i.inst_operands = [op] /\ i.inst_outputs = [v] /\
    eval_operand op s = SOME sz /\
    sp = update_var v s.vs_fmp
      (s with vs_fmp := s.vs_fmp + n2w (venomLayout$ceil32 (w2n sz)))
Proof
  strip_tac >> qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
  asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]
QED

Theorem inl_reach_alloc_fields[local]:
  i.inst_opcode = ALLOCA /\ i.inst_operands = [Lit sz] /\ i.inst_outputs = [v] /\
  step_inst_base i s = OK sp /\ FLOOKUP sp.vs_allocas i.inst_id = SOME (b,z) ==>
  sp.vs_allocas = s.vs_allocas |+ (i.inst_id,(b,z)) /\
  sp.vs_fmp = s.vs_fmp /\ sp.vs_params = s.vs_params /\ sp.vs_labels = s.vs_labels /\
  sp.vs_vars = s.vs_vars |+ (v,n2w b) /\
  (FLOOKUP s.vs_allocas i.inst_id = NONE ==>
    b = s.vs_alloca_next /\ z = w2n sz /\ sp.vs_alloca_next = b+z /\
    new_site_bytes s sp = {a | b <= a /\ a < b+z}) /\
  (!p q. FLOOKUP s.vs_allocas i.inst_id = SOME (p,q) ==>
    b = p /\ z = q /\ sp.vs_alloca_next = s.vs_alloca_next /\
    new_site_bytes s sp = {})
Proof
  strip_tac >>
  `exec_alloca i s sz = OK sp` by metis_tac[inl_reach_alloc_exec] >>
  Cases_on `FLOOKUP s.vs_allocas i.inst_id`
  >- (drule_all lowerDloadPtrAllocTransportTheory.exec_alloca_fresh_new_bytes >>
      gvs[exec_alloca_def, LET_THM, update_var_def, FLOOKUP_UPDATE]) >>
  PairCases_on `x` >>
  drule_all lowerDloadPtrAllocTransportTheory.exec_alloca_repeated_new_bytes >>
  gvs[exec_alloca_def, update_var_def] >>
  simp[TO_FLOOKUP, FUN_EQ_THM, FLOOKUP_UPDATE] >> metis_tac[]
QED

Theorem inl_reach_alloc_taint[local]:
  MEM i.inst_opcode [ALLOCA; DALLOCA] /\ i.inst_operands = [op] /\
  i.inst_outputs = [v] ==>
  step_taint i s sp tn = tn with <| t_mem := tn.t_mem UNION new_site_bytes s sp;
                                     t_var := tn.t_var |+ (v,{}) |>
Proof
  strip_tac >> gvs[step_taint_def, mem_taint_def, written_taint_def, step_writes_def,
       codegenRelTheory.source_memory_write_ranges_def, range_bytes_def,
       store_taint_def, adopt_reset_def, imm_taint_def, out_taint_def,
       taint_component_equality, set_var_taint_def] >>
  Cases_on `eval_operand op s` >> simp[EXTENSION]
QED

(* Domain and unchanged bindings suffice for the frame-ghost update; the
   new pointer itself uses either a static occurrence key or a dynamic span. *)
Theorem inl_reach_alloc_ghost[local]:
  EVERY (\g. inl_reach_frame_ghost sites dyn g tG tv) (f::fs) /\
  sites SUBMAP sites' /\ dyn SUBMAP dyn' /\
  f'.if_state.vs_vars = f.if_state.vs_vars |+ (v,x) /\ f'.if_var = f.if_var /\
  f'.if_prov = f.if_prov |+ (v,gp) /\ f'.if_tvar = f.if_tvar |+ (v,{}) /\
  (!u. u <> v ==> FLOOKUP f'.if_occ u = FLOOKUP f.if_occ u) /\
  inl_reach_prov sites' dyn' (FLOOKUP f'.if_occ v) (SOME gp) (SOME tp) /\
  (!u. f.if_var u = f.if_var v ==> u = v) /\
  (!g u. MEM g fs /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v) ==>
  EVERY (\g. inl_reach_frame_ghost sites' dyn' g
                (tG |+ (f.if_var v,tp)) (tv |+ (f.if_var v,{}))) (f'::fs)
Proof
  strip_tac >>
  `!h g q. inl_reach_prov sites dyn h g q ==> inl_reach_prov sites' dyn' h g q` by
    (rpt gen_tac >> Cases_on `g` >> simp[inl_reach_prov_def] >>
     PairCases_on `x'` >> Cases_on `h` >> simp[inl_reach_prov_def] >>
     fs[SUBMAP_FLOOKUP_EQN] >> metis_tac[]) >>
  fs[EVERY_MEM, inl_reach_frame_ghost_def] >> conj_tac
  >- (qx_gen_tac `u` >> Cases_on `u = v`
      >- (fs[FLOOKUP_UPDATE, op_taint_def] >> NO_TAC) >>
      `f.if_var u <> f.if_var v` by metis_tac[] >>
      `u IN FDOM f.if_state.vs_vars ==> inl_reach_prov sites dyn
          (FLOOKUP f.if_occ u) (FLOOKUP f.if_prov u) (FLOOKUP tG (f.if_var u)) /\
         op_taint (entry_taint with t_var := tv) (Var (f.if_var u)) SUBSET
         op_taint (entry_taint with t_var := f.if_tvar) (Var u)` by metis_tac[] >>
      qpat_x_assum `!u. f.if_var u = _ ==> _` kall_tac >>
      simp[FLOOKUP_UPDATE, op_taint_def] >> fs[op_taint_def] >> metis_tac[]) >>
  qx_gen_tac `g` >> strip_tac >> qx_gen_tac `u` >> strip_tac >>
  `g.if_var u <> f.if_var v` by metis_tac[] >>
  qpat_x_assum `!u. f.if_var u = _ ==> _` kall_tac >>
  simp[FLOOKUP_UPDATE, op_taint_def] >> fs[op_taint_def] >> metis_tac[]
QED

Theorem inl_reach_alloc_run[local]:
  inl_R lo D tn sites dyn ids (f::fs) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f fs i j /\
  i.inst_opcode = ALLOCA /\ j.inst_opcode = ALLOCA /\
  inl_operands_mapped f.if_var i j /\ j.inst_id = f.if_alloca_id i.inst_id /\
  (FLOOKUP f.if_state.vs_allocas i.inst_id = NONE ==>
    FLOOKUP sites (f.if_owner,i.inst_id) = NONE /\
    j.inst_id NOTIN inl_paid_allocas (f::fs) /\
    !b z. FLOOKUP t.vs_allocas j.inst_id = SOME (b,z) ==> z = alloca_size i) /\
  step_inst_base j t = OK tp ==>
  ?sp sz v b c z.
    i.inst_operands = [Lit sz] /\ j.inst_operands = [Lit sz] /\
    i.inst_outputs = [v] /\ j.inst_outputs = [f.if_var v] /\
    step_inst_base i f.if_state = OK sp /\
    FLOOKUP sp.vs_allocas i.inst_id = SOME (b,z) /\
    FLOOKUP tp.vs_allocas j.inst_id = SOME (c,z) /\
    inl_R lo D (step_taint i f.if_state sp tn)
      (sites |+ ((f.if_owner,i.inst_id),(b,c,z))) dyn ids
      ((f with <| if_state := sp; if_occ := occurrence_step f.if_owner HP f.if_occ i sp;
        if_prov := step_prov PG f.if_prov i sp;
        if_tvar := (step_taint i f.if_state sp tn).t_var |>)::fs) tp
Proof
  strip_tac >> drule_all inl_reach_alloc_success >> strip_tac >>
  `i.inst_operands = [Lit sz]` by
    (fs[inl_operands_mapped_def] >>
     Cases_on `i.inst_operands` >> gvs[] >>
     Cases_on `h` >> gvs[inl_map_operand_def]) >>
  `?out. i.inst_outputs = [out]` by
    (fs[inl_effect_outputs_def] >> Cases_on `i.inst_outputs` >> fs[]) >>
  pop_assum strip_assume_tac >>
  `j.inst_outputs = [f.if_var out]` by fs[inl_effect_outputs_def] >>
  `!u. f.if_var u = f.if_var out ==> u = out` by fs[inl_effect_outputs_def, INJ_DEF] >>
  `!g u. MEM g fs /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var out` by
    fs[inl_effect_outputs_def] >>
  `FLOOKUP f.if_state.vs_allocas i.inst_id = NONE ==>
    FLOOKUP sites (f.if_owner,i.inst_id) = NONE /\
    j.inst_id NOTIN inl_paid_allocas (f::fs) /\
    !b z. FLOOKUP t.vs_allocas j.inst_id = SOME (b,z) ==> z = w2n sz` by
    fs[alloca_size_def] >>
  drule_all inl_alloca_step >> PURE_REWRITE_TAC [LET_THM] >> strip_tac >>
  qpat_x_assum `!u. f.if_var u = _ ==> _` kall_tac >>
  `t' = tp` by fs[] >>
  qexistsl_tac [`s'`,`sz`,`out`,`b`,`c`,`z`] >>
  qpat_x_assum `t' = tp` SUBST_ALL_TAC >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  pure_rewrite_tac[occurrence_step_def, occurrence_out_def, step_prov_def,
                   out_prov_def, set_prov_def] >>
  MAP_EVERY (fn pat => qpat_assum pat (PURE_REWRITE_TAC o single))
    [`i.inst_opcode = ALLOCA`, `i.inst_outputs = [out]`,
     `FLOOKUP s'.vs_allocas i.inst_id = SOME (b,z)`] >>
  simp_tac (srw_ss()) [] >> first_assum (ACCEPT_TAC o BETA_RULE)
QED

Theorem inl_reach_dalloc_run[local]:
  inl_R lo D tn sites dyn ids (f::fs) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f fs i j /\
  inl_dynamic_geometry fl dyn f.if_state t /\
  i.inst_opcode = DALLOCA /\ j.inst_opcode = DALLOCA /\ inl_operands_mapped f.if_var i j /\
  (!op. i.inst_operands = [op] ==>
    eval_operand (inl_map_operand f.if_var op) t = eval_operand op f.if_state) /\
  dalloca_no_wrap j t /\ step_inst_base j t = OK tp ==>
  ?sp op v sz.
    i.inst_operands = [op] /\ j.inst_operands = [inl_map_operand f.if_var op] /\
    i.inst_outputs = [v] /\ j.inst_outputs = [f.if_var v] /\
    eval_operand op f.if_state = SOME sz /\ eval_operand (inl_map_operand f.if_var op) t = SOME sz /\
    step_inst_base i f.if_state = OK sp /\
    let b = w2n f.if_state.vs_fmp; c = w2n t.vs_fmp; z = venomLayout$ceil32 (w2n sz);
        dyn' = if z = 0 then dyn else dyn |+ ((b,z),c) in
    w2n sp.vs_fmp = b+z /\ w2n tp.vs_fmp = c+z /\
    inl_R lo D (step_taint i f.if_state sp tn) sites dyn' ids
      ((f with <| if_state := sp; if_occ := occurrence_step f.if_owner HP f.if_occ i sp;
        if_prov := step_prov PG f.if_prov i sp;
        if_tvar := (step_taint i f.if_state sp tn).t_var |>)::fs) tp
Proof
  strip_tac >> drule_all inl_reach_dalloc_success >> strip_tac >>
  `?a. i.inst_operands = [a] /\ op = inl_map_operand f.if_var a` by
    (fs[inl_operands_mapped_def] >> Cases_on `i.inst_operands` >> fs[]) >>
  pop_assum strip_assume_tac >>
  `?out. i.inst_outputs = [out]` by
    (fs[inl_effect_outputs_def] >> Cases_on `i.inst_outputs` >> fs[]) >>
  pop_assum strip_assume_tac >>
  `eval_operand a f.if_state = SOME sz` by metis_tac[] >>
  `j.inst_outputs = [f.if_var out]` by fs[inl_effect_outputs_def] >>
  `!u. f.if_var u = f.if_var out ==> u = out` by fs[inl_effect_outputs_def, INJ_DEF] >>
  `!g u. MEM g fs /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var out` by
    fs[inl_effect_outputs_def] >>
  `venomLayout$ceil32 (w2n sz) <> 0 ==>
   FLOOKUP dyn (w2n f.if_state.vs_fmp,venomLayout$ceil32 (w2n sz)) = NONE` by
    (strip_tac >> Cases_on `FLOOKUP dyn (w2n f.if_state.vs_fmp,venomLayout$ceil32 (w2n sz))` >>
     gvs[inl_dynamic_geometry_def] >>
     qpat_assum `!b z c. FLOOKUP dyn (b,z) = SOME c ==> _` drule >> decide_tac) >>
  drule_all inl_dalloca_relation_step >>
  disch_then (qspecl_then [`PG`,`HP`] (strip_assume_tac o BETA_RULE o REWRITE_RULE [LET_THM])) >>
  qpat_x_assum `!u. f.if_var u = _ ==> _` kall_tac >>
  `w2n f.if_state.vs_fmp <= w2n t.vs_fmp` by fs[inl_R_def, LET_THM] >>
  drule_all inl_dalloca_step >>
  disch_then (strip_assume_tac o BETA_RULE o REWRITE_RULE [LET_THM]) >>
  qexistsl_tac [`s'`, `a`, `out`, `sz`] >>
  `s'' = s' /\ t'' = tp /\ t' = tp` by fs[] >>
  gvs[LET_THM]
QED

(* On an old slice, the target cannot acquire fresh taint. On a new
   slice the source has marked every byte, including when the target reused
   a cached slot. The two maps need not grow together. *)
Theorem inl_reach_alloc_mem[local]:
  inl_reach_mem_taint lo sites dyn tn tt /\
  tn'.t_mem = tn.t_mem UNION ns /\ tt'.t_mem = tt.t_mem UNION freshT /\
  (!a. a < lo ==> a NOTIN freshT) /\
  (!id b c z j. FLOOKUP sites' id = SOME (b,c,z) /\ j < z ==>
     b+j IN ns \/ (FLOOKUP sites id = SOME (b,c,z) /\ c+j NOTIN freshT)) /\
  (!b c z j. FLOOKUP dyn' (b,z) = SOME c /\ j < z ==>
     b+j IN ns \/ (FLOOKUP dyn (b,z) = SOME c /\ c+j NOTIN freshT)) ==>
  inl_reach_mem_taint lo sites' dyn' tn' tt'
Proof
  fs[inl_reach_mem_taint_def, IN_UNION] >> metis_tac[]
QED

Theorem inl_reach_prov_submaps[local]:
  sites SUBMAP sites' /\ dyn SUBMAP dyn' /\ inl_reach_prov sites dyn h g q ==>
  inl_reach_prov sites' dyn' h g q
Proof
  Cases_on `g` >> simp[inl_reach_prov_def] >>
  PairCases_on `x` >> Cases_on `h` >> simp[inl_reach_prov_def] >>
  fs[SUBMAP_FLOOKUP_EQN] >> metis_tac[]
QED

Theorem inl_reach_alloc_dynamic_grow[local]:
  inl_dynamic_geometry fl dyn s t /\ b = w2n s.vs_fmp /\ c = w2n t.vs_fmp /\
  fl <= b /\ fl <= c /\ w2n sp.vs_fmp = b+z /\ w2n tp.vs_fmp = c+z ==>
  let dyn' = if z = 0 then dyn else dyn |+ ((b,z),c) in
  dyn SUBMAP dyn' /\ inl_dynamic_geometry fl dyn' sp tp
Proof
  strip_tac >> pure_rewrite_tac[LET_THM] >> Cases_on `z = 0`
  >- (gvs[inl_dynamic_geometry_def] >> metis_tac[]) >>
  simp[] >>
  `FLOOKUP dyn (b,z) = NONE` by
    (Cases_on `FLOOKUP dyn (b,z)` >> simp[] >>
     fs[inl_dynamic_geometry_def] >>
     qpat_assum `!b z c. FLOOKUP dyn (b,z) = SOME c ==> _` drule >> decide_tac) >>
  conj_tac >- gvs[SUBMAP_FUPDATE_FLOOKUP, FLOOKUP_DEF] >>
  fs[inl_dynamic_geometry_def] >> conj_tac
  >- (rpt gen_tac >> simp[FLOOKUP_UPDATE] >> IF_CASES_TAC >> gvs[] >>
      strip_tac >> qpat_assum `!b z c. FLOOKUP dyn (b,z) = SOME c ==> _` drule >>
      decide_tac) >>
  rpt gen_tac >> simp[FLOOKUP_UPDATE] >> rpt (IF_CASES_TAC >> gvs[]) >>
  rpt strip_tac >>
  TRY (qpat_assum `!b z c. FLOOKUP dyn (b,z) = SOME c ==> _` drule >> decide_tac) >>
  metis_tac[]
QED

Theorem inl_reach_alloc_param_values[local]:
  inl_param_values sites dyn HP PG ps qs /\ sites SUBMAP sites' /\ dyn SUBMAP dyn' ==>
  inl_param_values sites' dyn' HP PG ps qs
Proof
  simp[inl_param_values_def] >> strip_tac >> qx_gen_tac `k` >> strip_tac >>
  first_x_assum (qspec_then `k` mp_tac) >>
  simp[inl_value_agree_def, o1LowerDloadRelocationKernelTheory.ld_value_agree_def] >>
  rpt (CASE_TAC >> simp[]) >> fs[SUBMAP_FLOOKUP_EQN] >> metis_tac[]
QED

Theorem inl_reach_alloc_param_ghost[local]:
  inl_reach_param_ghost sites dyn HP PG tPG /\ sites SUBMAP sites' /\ dyn SUBMAP dyn' ==>
  inl_reach_param_ghost sites' dyn' HP PG tPG
Proof
  simp[inl_reach_param_ghost_def] >> strip_tac >> irule LIST_REL_mono >>
  goal_assum (drule_at Any) >> simp[pairTheory.FORALL_PROD] >>
  metis_tac[inl_reach_prov_submaps]
QED

Theorem inl_reach_alloc_old_frames[local]:
  EVERY (\f. inl_reach_frame_ghost sites dyn f G tv) fs /\
  sites SUBMAP sites' /\ dyn SUBMAP dyn' ==>
  EVERY (\f. inl_reach_frame_ghost sites' dyn' f G tv) fs
Proof
  simp[EVERY_MEM, inl_reach_frame_ghost_def] >> metis_tac[inl_reach_prov_submaps]
QED

Theorem inl_reach_alloc_saved_ghosts[local]:
  !suspended stk U tstk.
    inl_reach_saved sites dyn stk U suspended tstk /\
    sites SUBMAP sites' /\ dyn SUBMAP dyn' ==>
    inl_reach_saved sites' dyn' stk U suspended tstk
Proof
  Induct >> simp[inl_reach_saved_def] >>
  gen_tac >> PairCases_on `h` >> simp[inl_reach_saved_def] >> rpt gen_tac >>
  strip_tac >> gvs[] >>
  `EVERY (\g. inl_reach_frame_ghost sites' dyn' g tf.cf_prov tf.cf_tvar) (h0::h1)` by
    (irule inl_reach_alloc_old_frames >> simp[] >> metis_tac[]) >>
  Cases_on `h1` >> gvs[] >- metis_tac[inl_reach_alloc_param_ghost] >>
  rename1 `case rest of [] => _ | _ => _` >>
  Cases_on `rest` >> gvs[] >> metis_tac[inl_reach_alloc_param_ghost]
QED

Theorem inl_reach_alloc_available[local]:
  EVERY (\g. inl_available g.if_var g.if_state t) (f::fs) /\
  f'.if_state.vs_vars = f.if_state.vs_vars |+ (v,x) /\ f'.if_var = f.if_var /\
  f'.if_state.vs_labels = f.if_state.vs_labels /\ tp.vs_labels = t.vs_labels /\
  tp.vs_vars = t.vs_vars |+ (f.if_var v,y) ==>
  EVERY (\g. inl_available g.if_var g.if_state tp) (f'::fs)
Proof
  simp[EVERY_MEM, inl_available_def, lookup_var_def, FLOOKUP_UPDATE] >>
  strip_tac >> gvs[] >> rpt strip_tac >>
  rpt (IF_CASES_TAC >> gvs[]) >> metis_tac[]
QED

Theorem inl_reach_dalloc_fields[local]:
  i.inst_opcode = DALLOCA /\ i.inst_operands = [op] /\ i.inst_outputs = [v] /\
  eval_operand op s = SOME sz /\ step_inst_base i s = OK sp /\
  w2n sp.vs_fmp = w2n s.vs_fmp + z ==>
  sp.vs_allocas = s.vs_allocas /\ sp.vs_params = s.vs_params /\
  sp.vs_labels = s.vs_labels /\ sp.vs_vars = s.vs_vars |+ (v,s.vs_fmp) /\
  step_prov PG G i sp = G |+ (v,(w2n s.vs_fmp,z)) /\
  occurrence_step own HP H i sp = DRESTRICT H (COMPL {v}) /\
  new_site_bytes s sp = {a | w2n s.vs_fmp <= a /\ a < w2n s.vs_fmp + z}
Proof
  strip_tac >> drule_all inl_reach_dalloc_success >> strip_tac >>
  gvs[update_var_def, step_prov_def, out_prov_def, lookup_var_def, FLOOKUP_UPDATE,
      occurrence_step_def, occurrence_out_def, set_prov_def] >>
  simp[new_site_bytes_def, EXTENSION, FLOOKUP_DEF] >> metis_tac[]
QED

Theorem inl_reach_alloc_control[local]:
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  inl_site_frame_position site f fs a /\ inl_at_activation vs C' a /\
  wf_function f.if_fn /\ ALL_DISTINCT (fn_labels a.ia_fn) /\
  active_inst f.if_fn i f.if_state /\ MEM i.inst_opcode [ALLOCA;DALLOCA] /\
  a.ia_inst.inst_opcode = i.inst_opcode /\
  step_inst 0 C i f.if_state = OK sp /\ step_inst fuel C' a.ia_inst a.ia_state = OK tp /\
  active_inst a.ia_fn nj (tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx) ==>
  ?ni a'. active_inst f.if_fn ni (sp with vs_inst_idx := SUC f.if_state.vs_inst_idx) /\
    inl_at_activation vs C' a' /\ a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
    a'.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\ a'.ia_inst = nj /\
    inl_site_frame_position site (f with if_state := sp with vs_inst_idx := SUC f.if_state.vs_inst_idx) fs a'
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `~is_terminator i.inst_opcode /\ ~is_terminator a.ia_inst.inst_opcode /\ i.inst_opcode <> INVOKE`
    by fs[is_terminator_def] >>
  drule_all active_inst_next_nonterminator >> strip_tac >>
  `inst'.inst_opcode <> PHI` by
    (strip_tac >> `sp.vs_current_bb = f.if_state.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
     `ALL_DISTINCT (fn_labels f.if_fn)` by fs[wf_function_def] >>
     imp_res_tac active_inst_block_lookup >>
     gvs[get_instruction_def, AllCaseEqs()] >>
     `bb_well_formed bb` by (fs[wf_function_def, EVERY_MEM] >> metis_tac[lookup_block_MEM]) >>
     `f.if_state.vs_inst_idx < LENGTH bb.bb_instructions` by decide_tac >>
     ` (EL (SUC f.if_state.vs_inst_idx) bb.bb_instructions).inst_opcode = PHI /\
       (EL f.if_state.vs_inst_idx bb.bb_instructions).inst_opcode <> PHI` by simp[] >>
     drule_all phi_before_non_phi >> decide_tac) >>
  drule_all inl_site_replay_next_activation >> strip_tac >>
  `active_inst b.ia_fn b.ia_inst b.ia_state` by
    (fs[inl_at_activation_def] >> metis_tac[frameExecutionPrefixTheory.execution_prefix_active]) >>
  `b.ia_inst = nj` by
    (`active_inst a.ia_fn b.ia_inst (tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx)` by metis_tac[] >>
     imp_res_tac active_inst_block_lookup >> metis_tac[optionTheory.SOME_11]) >>
  metis_tac[]
QED

Theorem inl_reach_alloc_R_idx[local]:
  inl_R lo D tn sites dyn ids (f::fs) t /\ k = f.if_state.vs_inst_idx /\ j = t.vs_inst_idx ==>
  inl_R lo D tn sites dyn ids ((f with if_state := f.if_state with vs_inst_idx := SUC k)::fs)
    (t with vs_inst_idx := SUC j)
Proof
  strip_tac >> drule inl_R_next_inst >> simp[next_inst_def, GSYM ADD1]
QED
