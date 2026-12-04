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
  let b = w2n s.vs_fmp; c = w2n t.vs_fmp;
      dyn' = if z = 0 then dyn else dyn |+ ((b,z),c) in
  inl_dynamic_geometry fl dyn s t /\
  fl <= b /\ fl <= c /\ w2n sp.vs_fmp = b+z /\ w2n tp.vs_fmp = c+z ==>
  dyn SUBMAP dyn' /\ inl_dynamic_geometry fl dyn' sp tp
Proof
  simp_tac bool_ss [LET_THM] >>
  qabbrev_tac `b = w2n s.vs_fmp` >> qabbrev_tac `c = w2n t.vs_fmp` >>
  `b = w2n s.vs_fmp /\ c = w2n t.vs_fmp` by simp[Abbr `b`, Abbr `c`] >>
  qpat_x_assum `Abbrev (b = _)` kall_tac >> qpat_x_assum `Abbrev (c = _)` kall_tac >>
  strip_tac >> Cases_on `z = 0`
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

Theorem inl_reach_alloc_post_cache[local]:
  guarded_frame_reachable vs C stk PG G tn fn i s /\
  vs.vs_allocas = FEMPTY /\ lo <= vs.vs_alloca_next /\
  i.inst_opcode <> INVOKE /\ step_inst fuel C i s = OK sp ==>
  frame_cache_separated stk sp /\ allocas_from lo sp
Proof
  strip_tac >> drule_all inl_reach_alloc_cache_stack >> strip_tac >>
  drule guarded_frame_reachable_plain >> strip_tac >>
  `lo <= s.vs_alloca_next` by metis_tac[ld_frame_reachable_current_initial_frontier, LESS_EQ_TRANS] >>
  `allocas_from lo vs` by simp[allocas_from_def] >>
  `allocas_from lo s` by metis_tac[ld_frame_reachable_allocas_floor] >>
  metis_tac[frame_cache_separated_step, allocas_from_step]
QED

Theorem inl_reach_alloc_cached[local]:
  inl_R lo D tn sites dyn ids (f::fs) t /\
  FLOOKUP f.if_state.vs_allocas id = SOME (b,z) /\ tid = f.if_alloca_id id ==>
  ?c. FLOOKUP sites (f.if_owner,id) = SOME (b,c,z) /\
      FLOOKUP t.vs_allocas tid = SOME (c,z)
Proof
  simp[inl_R_def, LET_THM] >> metis_tac[]
QED

Theorem inl_reach_alloc_erasure_insert[local]:
  ld_joint_erasure sites B ==>
  ld_joint_erasure (sites |+ (id,(b,c,z))) (B |+ (id,(b,z)))
Proof
  simp[ld_joint_erasure_def, FLOOKUP_UPDATE] >> strip_tac >>
  rpt gen_tac >> IF_CASES_TAC >> gvs[] >> metis_tac[]
QED

Theorem inl_reach_alloc_nodynamic[local]:
  ~ctx_has_dalloca C /\ inl_dynamic_geometry (dyn_floor C vs) dyn s t ==>
  dyn = FEMPTY
Proof
  strip_tac >>
  simp[TO_FLOOKUP, FUN_EQ_THM] >> PairCases >>
  rename1 `FLOOKUP dyn (b,z) = NONE` >> Cases_on `FLOOKUP dyn (b,z)` >> simp[] >>
  fs[dyn_floor_def, inl_dynamic_geometry_def] >>
  qpat_assum `!b z c. FLOOKUP dyn (b,z) = SOME c ==> _` drule >>
  strip_tac >>
  qpat_x_assum `(if ctx_has_dalloca C then _ else _) <= b` mp_tac >> simp[] >>
  `w2n s.vs_fmp < dimword (:256)` by simp[w2n_lt] >> decide_tac
QED

Theorem inl_reach_alloc_static_mem[local]:
  inl_reach_mem_taint lo sites dyn tn tt /\
  tn'.t_mem = tn.t_mem UNION freshS /\ tt'.t_mem = tt.t_mem UNION freshT /\
  lo <= c /\
  (freshT = {} \/ freshT = {a | c <= a /\ a < c+z}) /\
  (!d e l. FLOOKUP dyn (d,l) = SOME e ==> c+z <= e) /\
  (FLOOKUP sites id = SOME (b,c,z) /\ freshT = {} \/
   FLOOKUP sites id = NONE /\ freshS = {a | b <= a /\ a < b+z} /\
   !jd d e l. FLOOKUP sites jd = SOME (d,e,l) ==> c+z <= e \/ e+l <= c) ==>
  inl_reach_mem_taint lo (sites |+ (id,(b,c,z))) dyn tn' tt'
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  irule inl_reach_alloc_mem >>
  qexistsl_tac [`dyn`,`freshT`,`freshS`,`sites`,`tn`,`tt`] >>
  qpat_x_assum `FLOOKUP sites id = SOME _ /\ _ \/ _` (DISJ_CASES_THEN strip_assume_tac)
  >- (fs[FLOOKUP_UPDATE] >> rpt gen_tac >> IF_CASES_TAC >> gvs[]) >>
  qpat_x_assum `freshT = _ \/ _` (DISJ_CASES_THEN assume_tac) >>
  gvs[FLOOKUP_UPDATE] >> rpt conj_tac >> rpt gen_tac >>
  TRY (IF_CASES_TAC >> gvs[]) >> rpt strip_tac >>
  TRY (qpat_assum `!jd d e l. FLOOKUP sites jd = SOME (d,e,l) ==> _` drule) >>
  TRY (qpat_assum `!d e l. FLOOKUP dyn (d,l) = SOME e ==> _` drule) >> decide_tac
QED

Theorem inl_reach_alloc_dynamic_mem[local]:
  inl_reach_mem_taint lo sites dyn tn tt /\
  tn'.t_mem = tn.t_mem UNION {a | b <= a /\ a < b+z} /\
  tt'.t_mem = tt.t_mem UNION {a | c <= a /\ a < c+z} /\
  lo <= c /\
  (!id d e l. FLOOKUP sites id = SOME (d,e,l) ==> e+l <= c) /\
  (!d e l. FLOOKUP dyn (d,l) = SOME e ==> e+l <= c) ==>
  inl_reach_mem_taint lo sites (if z = 0 then dyn else dyn |+ ((b,z),c)) tn' tt'
Proof
  strip_tac >> irule inl_reach_alloc_mem >>
  qexistsl_tac [`dyn`,`{a | c <= a /\ a < c+z}`,`{a | b <= a /\ a < b+z}`,`sites`,`tn`,`tt`] >>
  Cases_on `z = 0` >> gvs[FLOOKUP_UPDATE] >>
  rpt conj_tac >> rpt gen_tac >> TRY (IF_CASES_TAC >> gvs[]) >> rpt strip_tac >>
  TRY (qpat_assum `!id d e l. FLOOKUP sites id = SOME (d,e,l) ==> _` drule) >>
  TRY (qpat_assum `!d e l. FLOOKUP dyn (d,l) = SOME e ==> _` drule) >> decide_tac
QED

Theorem inl_reach_alloc_boundary[local]:
  inl_site_boundary vs C C' lo D site
    (JointConfig stk PG G tn fn i s [] FEMPTY [] []) n owner U B HP H f fs a susp sites dyn /\
  occ_frame_reachable vs C stk PG G' tn' fn ni sn n owner U B' HP H' /\
  fnw = f with <|if_state := sn; if_occ := H'; if_prov := G'; if_tvar := tn'.t_var|> /\
  inl_at_activation vs C' a' /\ inl_site_frame_position site fnw fs a' /\
  a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
  sn.vs_params = s.vs_params /\ a'.ia_state.vs_params = a.ia_state.vs_params /\
  inl_R lo D tn' sites' dyn' (inl_site_clone_ids site) (fnw::fs) a'.ia_state /\
  EVERY (\g. inl_available g.if_var g.if_state a'.ia_state) (fnw::fs) /\
  sites SUBMAP sites' /\ dyn SUBMAP dyn' /\ ld_joint_erasure sites' B' /\
  ld_joint_geometry sites' (FEMPTY : (num # num) |-> (num # num)) lo (owner::MAP (\u. u.of_owner) U) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites' (FEMPTY : (num # num) |-> (num # num))) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn' sn a'.ia_state ==>
  inl_site_boundary vs C C' lo D site
    (JointConfig stk PG G' tn' fn ni sn [] FEMPTY [] []) n owner U B' HP H' fnw fs a' susp sites' dyn'
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  fs[inl_site_boundary_def] >> conj_tac
  >- metis_tac[inl_reach_alloc_param_values] >>
  Cases_on `fs` >> fs[] >- metis_tac[inl_saved_activations_advance] >>
  rename1 `case rest of [] => _ | _ => _` >> Cases_on `rest` >> fs[] >>
  metis_tac[inl_saved_activations_advance, inl_reach_alloc_param_values]
QED

Theorem inl_reach_alloc_advance_saved[local]:
  inl_reach_aligned vs C C' lo D site s t w /\ w.rw_sites SUBMAP sites' /\ w.rw_dyn SUBMAP dyn' ==>
  case w.rw_coframes of
    [] => inl_reach_param_ghost sites' dyn' w.rw_occ_params s.rc_params t.rc_params /\
          inl_reach_saved sites' dyn' s.rc_stack w.rw_occ_stack w.rw_suspended t.rc_stack
  | [g] => ?cf stk ofr U. s.rc_stack = cf::stk /\ w.rw_occ_stack = ofr::U /\
            inl_saved_frame g cf ofr /\ inl_reach_param_ghost sites' dyn' ofr.of_params cf.cf_params t.rc_params /\
            inl_reach_saved sites' dyn' stk U w.rw_suspended t.rc_stack
  | _ => F
Proof
  strip_tac >> fs[inl_reach_aligned_def] >>
  Cases_on `w.rw_coframes` >> fs[]
  >- metis_tac[inl_reach_alloc_param_ghost, inl_reach_alloc_saved_ghosts] >>
  rename1 `case rest of [] => _ | _ => _` >> Cases_on `rest` >> fs[] >>
  metis_tac[inl_reach_alloc_param_ghost, inl_reach_alloc_saved_ghosts]
QED

(* All field expressions here refer to the unadvanced results of the two
   instruction steps. Only the execution and boundary witnesses advance PC. *)
Theorem inl_reach_alloc_finish[local]:
  let f = w.rw_frame; fs = w.rw_coframes; a = w.rw_activation;
      i = s.rc_inst; j = t.rc_inst;
      tn' = step_taint i s.rc_state sp s.rc_taint;
      tt' = step_taint j t.rc_state tp t.rc_taint;
      G' = step_prov s.rc_params s.rc_prov i sp;
      tG' = step_prov t.rc_params t.rc_prov j tp;
      H' = occurrence_step w.rw_owner w.rw_occ_params w.rw_occ i sp;
      B' = occurrence_sites_step w.rw_owner w.rw_births i sp;
      fp = f with <|if_state := sp; if_occ := H'; if_prov := G'; if_tvar := tn'.t_var|>
  in
  inl_reach_aligned vs C C' lo D site s t w /\
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  wf_function s.rc_fn /\ ALL_DISTINCT (fn_labels t.rc_fn) /\
  MEM i.inst_opcode [ALLOCA;DALLOCA] /\ j.inst_opcode = i.inst_opcode /\
  inliner_allocation_fits vs C i s.rc_state /\
  (i.inst_opcode = DALLOCA ==> dyn_floor C vs <= w2n s.rc_state.vs_fmp) /\
  step_inst 0 C i s.rc_state = OK sp /\ step_inst fuel C' j t.rc_state = OK tp /\
  active_inst t.rc_fn nj (tp with vs_inst_idx := SUC t.rc_state.vs_inst_idx) /\
  sp.vs_params = s.rc_state.vs_params /\ tp.vs_params = t.rc_state.vs_params /\
  inl_R lo D tn' sites' dyn' (inl_site_clone_ids site) (fp::fs) tp /\
  EVERY (\g. inl_available g.if_var g.if_state tp) (fp::fs) /\
  w.rw_sites SUBMAP sites' /\ w.rw_dyn SUBMAP dyn' /\ ld_joint_erasure sites' B' /\
  ld_joint_geometry sites' (FEMPTY : (num # num) |-> (num # num)) lo
    (w.rw_owner::MAP (\u. u.of_owner) w.rw_occ_stack) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites' (FEMPTY : (num # num) |-> (num # num))) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn' sp tp /\
  EVERY (\g. inl_reach_frame_ghost sites' dyn' g tG' tt'.t_var) (fp::fs) /\
  inl_reach_shared_taint tn' tt' /\ inl_reach_mem_taint lo sites' dyn' tn' tt' ==>
  ?ni w'. inl_reach_aligned vs C C' lo D site
    (s with <|rc_state := sp with vs_inst_idx := SUC s.rc_state.vs_inst_idx;
       rc_inst := ni; rc_prov := G'; rc_taint := tn'|>)
    (t with <|rc_state := tp with vs_inst_idx := SUC t.rc_state.vs_inst_idx;
       rc_inst := nj; rc_prov := tG'; rc_taint := tt'|>) w'
Proof
  simp_tac bool_ss [LET_THM] >> disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_reach_alloc_advance_saved >> strip_tac >>
  qabbrev_tac `f = w.rw_frame` >> qabbrev_tac `fs = w.rw_coframes` >>
  qabbrev_tac `a = w.rw_activation` >>
  qabbrev_tac `tn' = step_taint s.rc_inst s.rc_state sp s.rc_taint` >>
  qabbrev_tac `tt' = step_taint t.rc_inst t.rc_state tp t.rc_taint` >>
  qabbrev_tac `G' = step_prov s.rc_params s.rc_prov s.rc_inst sp` >>
  qabbrev_tac `tG' = step_prov t.rc_params t.rc_prov t.rc_inst tp` >>
  qabbrev_tac `H' = occurrence_step w.rw_owner w.rw_occ_params w.rw_occ s.rc_inst sp` >>
  qabbrev_tac `B' = occurrence_sites_step w.rw_owner w.rw_births s.rc_inst sp` >>
  qabbrev_tac `fp = f with <|if_state := sp; if_occ := H'; if_prov := G'; if_tvar := tn'.t_var|>` >>
  fs[inl_reach_aligned_def, inl_reach_guarded_def, inl_reach_active_def] >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  `~is_terminator s.rc_inst.inst_opcode /\ s.rc_inst.inst_opcode <> INVOKE`
    by fs[is_terminator_def] >>
  `step_inst 0 C s.rc_inst f.if_state = OK sp /\
   step_inst fuel C' a.ia_inst a.ia_state = OK tp /\
   active_inst a.ia_fn nj (tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx) /\
   active_inst f.if_fn s.rc_inst f.if_state /\ wf_function f.if_fn /\
   ALL_DISTINCT (fn_labels a.ia_fn) /\ a.ia_inst.inst_opcode = s.rc_inst.inst_opcode` by simp[] >>
  `MEM s.rc_inst.inst_opcode [ALLOCA;DALLOCA]` by simp[] >>
  drule_all inl_reach_alloc_control >> strip_tac >>
  qabbrev_tac `sn = sp with vs_inst_idx := SUC s.rc_state.vs_inst_idx` >>
  qabbrev_tac `tnw = tp with vs_inst_idx := SUC t.rc_state.vs_inst_idx` >>
  qabbrev_tac `fnw = fp with if_state := sn` >>
  `a'.ia_state = tnw /\ active_inst s.rc_fn ni sn` by
    (simp[Abbr `tnw`, Abbr `sn`] >> metis_tac[]) >>
  `active_inst s.rc_fn ni (sp with vs_inst_idx := SUC s.rc_state.vs_inst_idx)` by
    (qpat_assum `active_inst s.rc_fn ni sn` mp_tac >> simp[Abbr `sn`]) >>
  `guarded_frame_reachable vs C s.rc_stack s.rc_params G' tn' s.rc_fn ni sn` by
    (drule_all guarded_frame_reachable_next >> simp[Abbr `G'`, Abbr `tn'`, Abbr `sn`]) >>
  `occ_frame_reachable vs C s.rc_stack s.rc_params G' tn' s.rc_fn ni sn
    w.rw_next w.rw_owner w.rw_occ_stack B' w.rw_occ_params H'` by
    (drule_all occ_frame_reachable_next >>
     simp[Abbr `G'`, Abbr `tn'`, Abbr `sn`, Abbr `B'`, Abbr `H'`]) >>
  `occurrence_annotation_ok (dyn_floor C vs) w.rw_next w.rw_owner w.rw_occ_stack B'
    w.rw_occ_params H' s.rc_stack s.rc_params G' sn` by
    (simp[Abbr `G'`, Abbr `H'`, Abbr `B'`, Abbr `sn`] >>
     irule occurrence_annotation_next >> simp[] >>
     qexistsl_tac [`C`,`0`,`s.rc_state`] >> simp[]) >>
  `sp.vs_inst_idx = s.rc_state.vs_inst_idx /\ tp.vs_inst_idx = t.rc_state.vs_inst_idx`
    by metis_tac[step_preserves_control_flow] >>
  `inl_R lo D tn' sites' dyn' (inl_site_clone_ids site) (fnw::fs) tnw` by
    (qpat_assum `inl_R _ _ tn' sites' dyn' _ (fp::fs) tp`
       (mp_tac o MATCH_MP inl_R_next_inst) >>
     simp[next_inst_def, GSYM ADD1, Abbr `fnw`, Abbr `fp`, Abbr `sn`, Abbr `tnw`]) >>
  `EVERY (\g. inl_available g.if_var g.if_state tnw) (fnw::fs)` by
    (qpat_assum `inl_available fp.if_var fp.if_state tp` mp_tac >>
     qpat_assum `EVERY (\g. inl_available _ _ tp) fs` mp_tac >>
     simp_tac (srw_ss()) [Abbr `fnw`, Abbr `fp`, Abbr `sn`, Abbr `tnw`, EVERY_MEM,
          inl_available_def, lookup_var_def]) >>
  `inl_site_frame_position site fnw fs a'` by
    (qpat_x_assum `inl_site_frame_position site (f with if_state := _) fs a'` mp_tac >>
     Cases_on `fs` >> simp[inl_site_frame_position_def, Abbr `fnw`, Abbr `fp`, Abbr `sn`]) >>
  `inl_dynamic_geometry (dyn_floor C vs) dyn' sn tnw` by
    (qpat_assum `inl_dynamic_geometry _ dyn' sp tp` mp_tac >>
     simp_tac (srw_ss()) [Abbr `sn`, Abbr `tnw`, inl_dynamic_geometry_def] >> metis_tac[]) >>
  `inl_site_boundary vs C C' lo D site
      (JointConfig s.rc_stack s.rc_params G' tn' s.rc_fn ni sn [] FEMPTY [] [])
      w.rw_next w.rw_owner w.rw_occ_stack B' w.rw_occ_params H' fnw fs a' w.rw_suspended sites' dyn'` by
    (irule inl_reach_alloc_boundary >>
     qpat_assum `a'.ia_state = tnw` (PURE_REWRITE_TAC o single) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     qexistsl_tac [`w.rw_births`,`s.rc_prov`,`w.rw_occ`,`a`,`w.rw_dyn`,`f`,
                   `s.rc_inst`,`s.rc_state`,`w.rw_sites`,`s.rc_taint`] >>
     simp[Abbr `fnw`, Abbr `fp`, Abbr `sn`, Abbr `tnw`]) >>
  `inl_reach_frame_ghost sites' dyn' fnw tG' tt'.t_var` by
    (qpat_assum `inl_reach_frame_ghost sites' dyn' fp _ _` mp_tac >>
     simp_tac (srw_ss()) [Abbr `fnw`, Abbr `fp`, Abbr `sn`, inl_reach_frame_ghost_def]) >>
  qexistsl_tac [`ni`, `w with <|rw_frame := fnw; rw_births := B'; rw_occ := H'; rw_activation := a';
                               rw_sites := sites'; rw_dyn := dyn'|>`] >> simp[]
QED

Theorem inl_reach_alloc_bindings[local]:
  let tn' = step_taint i f.if_state sp tn;
      tt' = step_taint j t tp tt;
      H' = occurrence_step f.if_owner HP f.if_occ i sp;
      G' = step_prov PG f.if_prov i sp;
      tG' = step_prov tPG tG j tp;
      fp = f with <|if_state := sp; if_occ := H'; if_prov := G'; if_tvar := tn'.t_var|>
  in
  EVERY (\g. inl_available g.if_var g.if_state t) (f::fs) /\
  EVERY (\g. inl_reach_frame_ghost sites dyn g tG tt.t_var) (f::fs) /\
  inl_reach_shared_taint tn tt /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f fs i j /\
  MEM i.inst_opcode [ALLOCA;DALLOCA] /\ j.inst_opcode = i.inst_opcode /\
  i.inst_operands = [op] /\ j.inst_operands = [top] /\ i.inst_outputs = [v] /\
  sp.vs_labels = f.if_state.vs_labels /\ tp.vs_labels = t.vs_labels /\
  sp.vs_vars = f.if_state.vs_vars |+ (v,x) /\ tp.vs_vars = t.vs_vars |+ (f.if_var v,y) /\
  G' = f.if_prov |+ (v,gp) /\ tG' = tG |+ (f.if_var v,gt) /\
  (!u. u <> v ==> FLOOKUP H' u = FLOOKUP f.if_occ u) /\
  inl_reach_prov sites' dyn' (FLOOKUP H' v) (SOME gp) (SOME gt) /\
  sites SUBMAP sites' /\ dyn SUBMAP dyn' ==>
  EVERY (\g. inl_available g.if_var g.if_state tp) (fp::fs) /\
  EVERY (\g. inl_reach_frame_ghost sites' dyn' g tG' tt'.t_var) (fp::fs) /\
  inl_reach_shared_taint tn' tt'
Proof
  simp_tac bool_ss [LET_THM] >> disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `j.inst_outputs = [f.if_var v] /\ (!u. f.if_var u = f.if_var v ==> u = v) /\
   (!g u. MEM g fs /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v)` by
    fs[inl_effect_outputs_def, INJ_DEF] >>
  `MEM j.inst_opcode [ALLOCA;DALLOCA]` by metis_tac[] >>
  `step_taint i f.if_state sp tn = tn with <|t_mem := tn.t_mem UNION new_site_bytes f.if_state sp;
                                            t_var := tn.t_var |+ (v,{})|>` by
    (irule inl_reach_alloc_taint >> metis_tac[]) >>
  `step_taint j t tp tt = tt with <|t_mem := tt.t_mem UNION new_site_bytes t tp;
                                    t_var := tt.t_var |+ (f.if_var v,{})|>` by
    (irule inl_reach_alloc_taint >> metis_tac[]) >>
  rpt conj_tac
  >- (irule inl_reach_alloc_available >> qexistsl_tac [`f`,`t`,`v`,`x`,`y`] >>
      qpat_assum `EVERY (\g. inl_available _ _ t) (f::fs)` mp_tac >> simp_tac (srw_ss()) [] >> simp[])
  >- (MAP_EVERY (fn pat => qpat_assum pat (PURE_REWRITE_TAC o single))
        [`step_taint j t tp tt = _`,`step_prov tPG tG j tp = _`] >>
      simp_tac (srw_ss()) [Excl "EVERY_DEF"] >>
      irule inl_reach_alloc_ghost >> simp[Excl "EVERY_DEF"] >>
      rpt conj_tac >> TRY (qexistsl_tac [`dyn`,`sites`] >> simp[] >> NO_TAC) >>
      metis_tac[]) >>
  fs[inl_reach_shared_taint_def]
QED

Theorem inl_reach_alloc_frontier[local]:
  i.inst_opcode = ALLOCA /\ i.inst_operands = [Lit sz] /\ i.inst_outputs = [v] /\
  step_inst_base i s = OK sp /\ FLOOKUP sp.vs_allocas i.inst_id = SOME (b,z) /\
  inliner_allocation_fits vs C i s /\ s.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> s.vs_alloca_next <= w2n vs.vs_initial_fmp) ==>
  sp.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> sp.vs_alloca_next <= w2n vs.vs_initial_fmp)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_reach_alloc_fields >> strip_tac >>
  Cases_on `FLOOKUP s.vs_allocas i.inst_id` >>
  gvs[inliner_allocation_fits_def, alloca_size_def] >>
  PairCases_on `x` >> gvs[]
QED

Theorem inl_reach_alloc_taint_mem[local]:
  MEM i.inst_opcode [ALLOCA;DALLOCA] /\ i.inst_operands = [op] /\ i.inst_outputs = [v] ==>
  (step_taint i s sp tn).t_mem = tn.t_mem UNION new_site_bytes s sp
Proof
  strip_tac >> drule_all inl_reach_alloc_taint >> simp[]
QED

Theorem inl_reach_alloc_ledger[local]:
  let i = s.rc_inst; j = t.rc_inst;
      sk = (w.rw_owner,i.inst_id); sites = w.rw_sites; dyn = w.rw_dyn;
      sites' = sites |+ (sk,(b,c,z));
      tn' = step_taint i s.rc_state sp s.rc_taint;
      tt' = step_taint j t.rc_state tp t.rc_taint
  in
  inl_reach_aligned vs C C' lo D site s t w /\ inl_reach_guarded vs C' t /\
  vs.vs_allocas = FEMPTY /\ lo <= vs.vs_alloca_next /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  i.inst_opcode = ALLOCA /\ j.inst_opcode = ALLOCA /\
  i.inst_operands = [Lit sz] /\ j.inst_operands = [Lit sz] /\
  i.inst_outputs = [v] /\ j.inst_outputs = [w.rw_frame.if_var v] /\
  j.inst_id = w.rw_frame.if_alloca_id i.inst_id /\
  (FLOOKUP s.rc_state.vs_allocas i.inst_id = NONE ==>
    FLOOKUP sites sk = NONE /\ j.inst_id NOTIN inl_paid_allocas (w.rw_frame::w.rw_coframes)) /\
  step_inst_base i s.rc_state = OK sp /\ step_inst_base j t.rc_state = OK tp /\
  FLOOKUP sp.vs_allocas i.inst_id = SOME (b,z) /\ FLOOKUP tp.vs_allocas j.inst_id = SOME (c,z) /\
  sp.vs_alloca_next < dimword (:256) /\ tp.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> sp.vs_alloca_next <= w2n vs.vs_initial_fmp /\ tp.vs_alloca_next <= w2n vs.vs_initial_fmp) ==>
  sites SUBMAP sites' /\ ld_joint_erasure sites' (occurrence_sites_step w.rw_owner w.rw_births i sp) /\
  ld_joint_geometry sites' (FEMPTY : (num # num) |-> (num # num)) lo
    (w.rw_owner::MAP (\u. u.of_owner) w.rw_occ_stack) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites' (FEMPTY : (num # num) |-> (num # num))) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn sp tp /\
  inl_reach_mem_taint lo sites' dyn tn' tt'
Proof
  simp_tac bool_ss [LET_THM] >> disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qabbrev_tac `f = w.rw_frame` >> qabbrev_tac `fs = w.rw_coframes` >>
  qabbrev_tac `sites = w.rw_sites` >> qabbrev_tac `dyn = w.rw_dyn` >>
  qabbrev_tac `i = s.rc_inst` >> qabbrev_tac `j = t.rc_inst` >>
  qabbrev_tac `sk = (w.rw_owner,i.inst_id)` >> qabbrev_tac `sites' = sites |+ (sk,(b,c,z))` >>
  `step_inst 0 C i s.rc_state = OK sp /\ step_inst 0 C' j t.rc_state = OK tp` by
    simp[step_inst_non_invoke] >>
  `inl_R lo D s.rc_taint sites dyn (inl_site_clone_ids site) (f::fs) t.rc_state /\
   f.if_state = s.rc_state /\ f.if_owner = w.rw_owner /\
   inl_dynamic_geometry (dyn_floor C vs) dyn s.rc_state t.rc_state /\
   ld_joint_erasure sites w.rw_births /\
   ld_joint_geometry sites (FEMPTY : (num # num) |-> (num # num)) lo
     (w.rw_owner::MAP (\u. u.of_owner) w.rw_occ_stack) /\
   (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites (FEMPTY : (num # num) |-> (num # num))) /\
   inl_reach_mem_taint lo sites dyn s.rc_taint t.rc_taint /\ inl_reach_guarded vs C s` by
    (fs[inl_reach_aligned_def, inl_site_boundary_def] >> metis_tac[]) >>
  qpat_assum `inl_reach_guarded vs C s` (strip_assume_tac o REWRITE_RULE [inl_reach_guarded_def]) >>
  qpat_assum `inl_reach_guarded vs C' t` (strip_assume_tac o REWRITE_RULE [inl_reach_guarded_def]) >>
  `i.inst_opcode <> INVOKE /\ j.inst_opcode <> INVOKE` by simp[] >>
  `frame_cache_separated s.rc_stack sp /\ allocas_from lo sp` by
    (fs[Abbr `i`] >> metis_tac[inl_reach_alloc_post_cache]) >>
  `frame_cache_separated t.rc_stack tp /\ allocas_from lo tp` by
    (fs[Abbr `j`] >> metis_tac[inl_reach_alloc_post_cache]) >>
  `lo <= b /\ b+z <= sp.vs_alloca_next /\ lo <= c /\ c+z <= tp.vs_alloca_next` by
    metis_tac[inl_reach_alloc_current_bounds] >>
  `b+z < dimword (:256) /\ c+z < dimword (:256) /\
   (ctx_has_dalloca C ==> b+z <= dyn_floor C vs /\ c+z <= dyn_floor C vs)` by
    (conj_tac >- decide_tac >> conj_tac >- decide_tac >>
     strip_tac >> gvs[dyn_floor_def] >> decide_tac) >>
  `!d e l. FLOOKUP dyn (d,l) = SOME e ==> c+z <= e` by
    (Cases_on `ctx_has_dalloca C` >- (fs[inl_dynamic_geometry_def] >> metis_tac[LESS_EQ_TRANS]) >>
     drule_all inl_reach_alloc_nodynamic >> simp[]) >>
  `ld_joint_erasure sites' (occurrence_sites_step w.rw_owner w.rw_births i sp)` by
    (simp[occurrence_sites_step_def, Abbr `sites'`, Abbr `sk`] >>
     irule inl_reach_alloc_erasure_insert >> simp[]) >>
  drule_all inl_reach_alloc_fields >> strip_tac >>
  qpat_x_assum `FLOOKUP tp.vs_allocas j.inst_id = SOME _` kall_tac >>
  drule_all inl_reach_alloc_fields >> strip_tac >>
  `inl_dynamic_geometry (dyn_floor C vs) dyn sp tp` by
    (qpat_x_assum `inl_dynamic_geometry _ dyn s.rc_state t.rc_state` mp_tac >>
     pure_rewrite_tac[inl_dynamic_geometry_def] >>
     qpat_x_assum `_ .vs_fmp = _` (PURE_REWRITE_TAC o single) >>
     qpat_x_assum `_ .vs_fmp = _` (PURE_REWRITE_TAC o single) >> simp[]) >>
  `MEM i.inst_opcode [ALLOCA;DALLOCA] /\ MEM j.inst_opcode [ALLOCA;DALLOCA]` by simp[] >>
  `(step_taint i s.rc_state sp s.rc_taint).t_mem = s.rc_taint.t_mem UNION new_site_bytes s.rc_state sp /\
   (step_taint j t.rc_state tp t.rc_taint).t_mem = t.rc_taint.t_mem UNION new_site_bytes t.rc_state tp` by
    (conj_tac >> irule inl_reach_alloc_taint_mem >> metis_tac[]) >>
  Cases_on `FLOOKUP s.rc_state.vs_allocas i.inst_id`
  >- (`FLOOKUP sites sk = NONE /\ j.inst_id NOTIN inl_paid_allocas (f::fs)` by fs[] >>
      `!jd d e l. FLOOKUP sites jd = SOME (d,e,l) ==>
         (b+z <= d \/ d+l <= b) /\ (c+z <= e \/ e+l <= c)` by
        (unabbrev_all_tac >> gen_tac >> rpt gen_tac >> strip_tac >>
         drule_all inl_reach_alloc_fresh_disjoint >> metis_tac[]) >>
      `sites SUBMAP sites' /\ ld_joint_geometry sites' (FEMPTY : (num # num) |-> (num # num)) lo
         (w.rw_owner::MAP (\u. u.of_owner) w.rw_occ_stack) /\
        (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites' (FEMPTY : (num # num) |-> (num # num)))` by
        (`FLOOKUP sites (w.rw_owner,i.inst_id) = NONE` by
           (qpat_assum `FLOOKUP sites sk = NONE` mp_tac >> simp_tac (srw_ss()) [Abbr `sk`]) >>
         drule_all inl_reach_alloc_grow_geometry >> simp[Abbr `sites'`, Abbr `sk`]) >>
      `inl_reach_mem_taint lo (sites |+ (sk,(b,c,z))) dyn
        (step_taint i s.rc_state sp s.rc_taint) (step_taint j t.rc_state tp t.rc_taint)` by
        (irule inl_reach_alloc_static_mem >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
         qexistsl_tac [`new_site_bytes s.rc_state sp`,`new_site_bytes t.rc_state tp`,`s.rc_taint`,`t.rc_taint`] >>
         `new_site_bytes s.rc_state sp = {a | b <= a /\ a < b+z}` by metis_tac[] >>
         `new_site_bytes t.rc_state tp = {} \/ new_site_bytes t.rc_state tp = {a | c <= a /\ a < c+z}` by
           (Cases_on `FLOOKUP t.rc_state.vs_allocas j.inst_id` >> fs[] >>
            PairCases_on `x` >> fs[]) >>
         metis_tac[]) >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr `sites'`]) >>
  PairCases_on `x` >>
  `FLOOKUP f.if_state.vs_allocas i.inst_id = SOME (b,z) /\ new_site_bytes s.rc_state sp = {}` by
    (simp[] >> fs[]) >>
  `?c'. FLOOKUP sites sk = SOME (b,c',z) /\ FLOOKUP t.rc_state.vs_allocas j.inst_id = SOME (c',z)` by
    (drule_all inl_reach_alloc_cached >> simp[Abbr `sk`]) >>
  `c' = c /\ new_site_bytes t.rc_state tp = {}` by fs[] >>
  `sites' = sites` by
    (simp[Abbr `sites'`, TO_FLOOKUP, FUN_EQ_THM, FLOOKUP_UPDATE] >>
     gen_tac >> IF_CASES_TAC >> gvs[]) >>
  `inl_reach_mem_taint lo sites dyn (step_taint i s.rc_state sp s.rc_taint)
    (step_taint j t.rc_state tp t.rc_taint)` by
    (qpat_x_assum `inl_reach_mem_taint lo sites dyn _ _` mp_tac >>
     simp_tac (srw_ss()) [inl_reach_mem_taint_def] >>
     MAP_EVERY (fn pat => qpat_x_assum pat (PURE_REWRITE_TAC o single))
       [`(step_taint _ _ _ _).t_mem = _`,`(step_taint _ _ _ _).t_mem = _`] >>
     simp[] >> strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[]
QED

Theorem inl_reach_dalloc_ledger[local]:
  let i = s.rc_inst; j = t.rc_inst;
      b = w2n s.rc_state.vs_fmp; c = w2n t.rc_state.vs_fmp;
      sites = w.rw_sites; dyn = w.rw_dyn;
      dyn' = if z = 0 then dyn else dyn |+ ((b,z),c);
      tn' = step_taint i s.rc_state sp s.rc_taint;
      tt' = step_taint j t.rc_state tp t.rc_taint
  in
  inl_reach_aligned vs C C' lo D site s t w /\ ctx_has_dalloca C /\
  i.inst_opcode = DALLOCA /\ dyn_floor C vs <= b /\ dyn_floor C vs <= c /\
  w2n sp.vs_fmp = b+z /\ w2n tp.vs_fmp = c+z /\
  tn'.t_mem = s.rc_taint.t_mem UNION {a | b <= a /\ a < b+z} /\
  tt'.t_mem = t.rc_taint.t_mem UNION {a | c <= a /\ a < c+z} ==>
  dyn SUBMAP dyn' /\ ld_joint_erasure sites (occurrence_sites_step w.rw_owner w.rw_births i sp) /\
  ld_joint_geometry sites (FEMPTY : (num # num) |-> (num # num)) lo
    (w.rw_owner::MAP (\u. u.of_owner) w.rw_occ_stack) /\
  ld_dyn_floor_ok (dyn_floor C vs) lo sites (FEMPTY : (num # num) |-> (num # num)) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn' sp tp /\
  inl_reach_mem_taint lo sites dyn' tn' tt'
Proof
  simp_tac bool_ss [LET_THM] >> disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_reach_aligned_def]) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  `inl_dynamic_geometry (dyn_floor C vs) w.rw_dyn s.rc_state t.rc_state` by metis_tac[] >>
  drule_all (SIMP_RULE bool_ss [LET_THM] inl_reach_alloc_dynamic_grow) >> strip_tac >>
  `lo <= w2n t.rc_state.vs_fmp /\
   (!id d e l. FLOOKUP w.rw_sites id = SOME (d,e,l) ==> e+l <= w2n t.rc_state.vs_fmp)` by
    (fs[ld_dyn_floor_ok_def] >> metis_tac[LESS_EQ_TRANS]) >>
  `!d e l. FLOOKUP w.rw_dyn (d,l) = SOME e ==> e+l <= w2n t.rc_state.vs_fmp` by
    (qpat_assum `inl_dynamic_geometry _ w.rw_dyn s.rc_state t.rc_state` mp_tac >>
     simp_tac (srw_ss()) [inl_dynamic_geometry_def] >> metis_tac[]) >>
  drule_all inl_reach_alloc_dynamic_mem >>
  simp[occurrence_sites_step_def]
QED

Theorem inl_reach_alloc_output[local]:
  i.inst_opcode = ALLOCA /\ i.inst_outputs = [v] /\
  FLOOKUP sp.vs_allocas i.inst_id = SOME (b,z) ==>
  step_prov PG G i sp = G |+ (v,(b,z)) /\
  occurrence_step own HP H i sp = H |+ (v,(own,i.inst_id))
Proof
  simp[step_prov_def, out_prov_def, set_prov_def, occurrence_step_def,
       occurrence_out_def]
QED

Theorem inl_reach_alloc_pre[local]:
  inl_reach_aligned vs C C' lo D site s t w ==>
  let f = w.rw_frame; fs = w.rw_coframes in
  f.if_state = s.rc_state /\ f.if_prov = s.rc_prov /\ f.if_tvar = s.rc_taint.t_var /\
  f.if_occ = w.rw_occ /\ f.if_owner = w.rw_owner /\
  inl_R lo D s.rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site) (f::fs) t.rc_state /\
  inl_dynamic_geometry (dyn_floor C vs) w.rw_dyn s.rc_state t.rc_state /\
  EVERY (\g. inl_available g.if_var g.if_state t.rc_state) (f::fs) /\
  EVERY (\g. inl_reach_frame_ghost w.rw_sites w.rw_dyn g t.rc_prov t.rc_taint.t_var) (f::fs) /\
  inl_reach_shared_taint s.rc_taint t.rc_taint /\ inl_reach_guarded vs C s
Proof
  simp_tac bool_ss [LET_THM] >>
  simp_tac (srw_ss()) [inl_reach_aligned_def, inl_site_boundary_def] >>
  strip_tac >> fs[] >> metis_tac[]
QED

Theorem inl_reach_dalloc_floor[local]:
  inliner_guarded_site_inv D C vs ist /\ inl_reach_guarded vs C s /\
  s.rc_inst.inst_opcode = DALLOCA ==>
  ctx_has_dalloca C /\ dyn_floor C vs <= w2n s.rc_state.vs_fmp
Proof
  strip_tac >> fs[inl_reach_guarded_def] >>
  drule guarded_frame_reachable_plain >> strip_tac >>
  drule frame_reachable_initial_fmp >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by fs[inliner_guarded_site_inv_def, inliner_shape_ok_def, LET_THM] >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  drule raw_reachable_members >> strip_tac >>
  `ctx_has_dalloca C` by (simp[ctx_has_dalloca_def, EXISTS_MEM] >> metis_tac[]) >>
  fs[dyn_floor_def, inliner_guarded_site_inv_def] >> metis_tac[]
QED

(* Consume the two ledgers and the precise output binding at a common
   continuation, so both opcodes use the same guarded/occurrence advance. *)
Theorem inl_reach_alloc_continue[local]:
  let f = w.rw_frame; fs = w.rw_coframes; i = s.rc_inst; j = t.rc_inst;
      tn' = step_taint i s.rc_state sp s.rc_taint;
      tt' = step_taint j t.rc_state tp t.rc_taint;
      G' = step_prov s.rc_params s.rc_prov i sp;
      tG' = step_prov t.rc_params t.rc_prov j tp;
      H' = occurrence_step w.rw_owner w.rw_occ_params w.rw_occ i sp
  in
  inl_reach_aligned vs C C' lo D site s t w /\
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  wf_function s.rc_fn /\ ALL_DISTINCT (fn_labels t.rc_fn) /\
  MEM i.inst_opcode [ALLOCA;DALLOCA] /\ j.inst_opcode = i.inst_opcode /\
  inl_effect_outputs f fs i j /\
  inliner_allocation_fits vs C i s.rc_state /\
  (i.inst_opcode = DALLOCA ==> dyn_floor C vs <= w2n s.rc_state.vs_fmp) /\
  step_inst_base i s.rc_state = OK sp /\ step_inst fuel C' j t.rc_state = OK tp /\
  active_inst t.rc_fn nj (tp with vs_inst_idx := SUC t.rc_state.vs_inst_idx) /\
  i.inst_operands = [op] /\ j.inst_operands = [top] /\ i.inst_outputs = [v] /\
  sp.vs_params = s.rc_state.vs_params /\ tp.vs_params = t.rc_state.vs_params /\
  sp.vs_labels = s.rc_state.vs_labels /\ tp.vs_labels = t.rc_state.vs_labels /\
  sp.vs_vars = s.rc_state.vs_vars |+ (v,x) /\ tp.vs_vars = t.rc_state.vs_vars |+ (f.if_var v,y) /\
  G' = s.rc_prov |+ (v,gp) /\ tG' = t.rc_prov |+ (f.if_var v,gt) /\
  (!u. u <> v ==> FLOOKUP H' u = FLOOKUP w.rw_occ u) /\
  inl_reach_prov sites' dyn' (FLOOKUP H' v) (SOME gp) (SOME gt) /\
  inl_R lo D tn' sites' dyn' (inl_site_clone_ids site)
    ((f with <|if_state := sp; if_occ := H'; if_prov := G'; if_tvar := tn'.t_var|>)::fs) tp /\
  w.rw_sites SUBMAP sites' /\ w.rw_dyn SUBMAP dyn' /\
  ld_joint_erasure sites' (occurrence_sites_step w.rw_owner w.rw_births i sp) /\
  ld_joint_geometry sites' (FEMPTY : (num # num) |-> (num # num)) lo
    (w.rw_owner::MAP (\u. u.of_owner) w.rw_occ_stack) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites' (FEMPTY : (num # num) |-> (num # num))) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn' sp tp /\
  inl_reach_mem_taint lo sites' dyn' tn' tt' ==>
  ?sp ni w'. step_inst 0 C s.rc_inst s.rc_state = OK sp /\
    inl_reach_aligned vs C C' lo D site
      (s with <|rc_state := sp with vs_inst_idx := SUC s.rc_state.vs_inst_idx;
           rc_inst := ni; rc_prov := step_prov s.rc_params s.rc_prov s.rc_inst sp;
           rc_taint := step_taint s.rc_inst s.rc_state sp s.rc_taint|>)
      (t with <|rc_state := tp with vs_inst_idx := SUC t.rc_state.vs_inst_idx;
           rc_inst := nj; rc_prov := step_prov t.rc_params t.rc_prov t.rc_inst tp;
           rc_taint := step_taint t.rc_inst t.rc_state tp t.rc_taint|>) w'
Proof
  simp_tac bool_ss [LET_THM] >> disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule inl_reach_alloc_pre >> simp_tac bool_ss [LET_THM] >> strip_tac >>
  `step_inst 0 C s.rc_inst s.rc_state = OK sp` by fs[step_inst_non_invoke] >>
  qabbrev_tac `f = w.rw_frame` >>
  qabbrev_tac `fp = f with <|if_state := sp;
    if_occ := occurrence_step f.if_owner w.rw_occ_params f.if_occ s.rc_inst sp;
    if_prov := step_prov s.rc_params f.if_prov s.rc_inst sp;
    if_tvar := (step_taint s.rc_inst f.if_state sp s.rc_taint).t_var|>` >>
  `EVERY (\g. inl_available g.if_var g.if_state tp) (fp::w.rw_coframes) /\
   EVERY (\g. inl_reach_frame_ghost sites' dyn' g (step_prov t.rc_params t.rc_prov t.rc_inst tp)
                                    (step_taint t.rc_inst t.rc_state tp t.rc_taint).t_var)
     (fp::w.rw_coframes) /\
   inl_reach_shared_taint (step_taint s.rc_inst f.if_state sp s.rc_taint)
                         (step_taint t.rc_inst t.rc_state tp t.rc_taint)` by
    (simp_tac bool_ss [Abbr `fp`] >>
     match_mp_tac (BETA_RULE (REWRITE_RULE [LET_THM] (Q.INST
       [`dyn` |-> `w.rw_dyn`, `sites` |-> `w.rw_sites`] inl_reach_alloc_bindings))) >>
     simp[Excl "EVERY_DEF"]) >>
  qunabbrev_tac `fp` >> qunabbrev_tac `f` >>
  MAP_EVERY (fn pat => qpat_assum pat (RULE_ASSUM_TAC o PURE_REWRITE_RULE o single))
    [`w.rw_frame.if_state = _`, `w.rw_frame.if_prov = _`, `w.rw_frame.if_occ = _`,
     `w.rw_frame.if_owner = _`] >>
  drule_all (SIMP_RULE bool_ss [LET_THM] inl_reach_alloc_finish) >>
  metis_tac[]
QED

Theorem inl_reach_next_allocate:
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  inliner_guarded_site_inv D C vs ist /\ o1_run_state_ok vs /\
  inliner_guarded_access lo C vs /\ lo <= vs.vs_alloca_next /\
  inl_reach_aligned vs C C' lo D site src tgt w /\ inl_reach_guarded vs C' tgt /\
  wf_function src.rc_fn /\ ALL_DISTINCT (fn_labels tgt.rc_fn) /\
  MEM src.rc_inst.inst_opcode [ALLOCA;DALLOCA] /\
  inliner_allocation_fits vs C src.rc_inst src.rc_state /\
  inliner_allocation_fits vs C' tgt.rc_inst tgt.rc_state /\
  src.rc_state.vs_alloca_next < dimword (:256) /\ tgt.rc_state.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  (ctx_has_dalloca C ==> src.rc_state.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
  (ctx_has_dalloca C' ==> tgt.rc_state.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
  step_inst fuel C' tgt.rc_inst tgt.rc_state = OK tp /\
  active_inst tgt.rc_fn nj (tp with vs_inst_idx := SUC tgt.rc_state.vs_inst_idx) ==>
  tp.vs_requests = tgt.rc_state.vs_requests /\
  ?sp ni w'. step_inst 0 C src.rc_inst src.rc_state = OK sp /\
    inl_reach_aligned vs C C' lo D site
      (src with <|rc_state := sp with vs_inst_idx := SUC src.rc_state.vs_inst_idx;
           rc_inst := ni; rc_prov := step_prov src.rc_params src.rc_prov src.rc_inst sp;
           rc_taint := step_taint src.rc_inst src.rc_state sp src.rc_taint|>)
      (tgt with <|rc_state := tp with vs_inst_idx := SUC tgt.rc_state.vs_inst_idx;
           rc_inst := nj; rc_prov := step_prov tgt.rc_params tgt.rc_prov tgt.rc_inst tp;
           rc_taint := step_taint tgt.rc_inst tgt.rc_state tp tgt.rc_taint|>) w'
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `inliner_shape_ok C /\ inliner_site_fresh C ist` by fs[inliner_guarded_site_inv_def] >>
  `EVERY wf_function C.ctx_functions` by fs[inliner_shape_ok_def, LET_THM] >>
  `vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  drule_all inl_reach_allocate_mapped >> strip_tac >>
  drule_all inl_reach_allocation_inputs >> strip_tac >>
  `inl_effect_outputs w.rw_frame w.rw_coframes src.rc_inst tgt.rc_inst` by
    (qpat_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [inl_reach_aligned_def]) >>
     drule_all inl_fit_distinct_local_names >>
     simp[inl_effect_outputs_def] >> metis_tac[]) >>
  `tgt.rc_inst.inst_opcode <> INVOKE` by fs[] >>
  conj_tac
  >- (`tgt.rc_inst.inst_opcode <> CALL /\ tgt.rc_inst.inst_opcode <> STATICCALL /\
       tgt.rc_inst.inst_opcode <> CREATE /\ tgt.rc_inst.inst_opcode <> CREATE2 /\
       tgt.rc_inst.inst_opcode <> DELEGATECALL` by fs[] >>
      drule_all step_inst_noninvoke_oracle >> simp[]) >>
  `step_inst_base tgt.rc_inst tgt.rc_state = OK tp` by fs[step_inst_non_invoke] >>
  drule inl_reach_alloc_pre >> simp_tac bool_ss [LET_THM] >> strip_tac >>
  Cases_on `src.rc_inst.inst_opcode = ALLOCA`
  >- (`tgt.rc_inst.inst_opcode = ALLOCA /\
       tgt.rc_inst.inst_id = w.rw_frame.if_alloca_id src.rc_inst.inst_id` by simp[] >>
      `FLOOKUP w.rw_frame.if_state.vs_allocas src.rc_inst.inst_id = NONE ==>
       FLOOKUP w.rw_sites (w.rw_frame.if_owner,src.rc_inst.inst_id) = NONE /\
       tgt.rc_inst.inst_id NOTIN inl_paid_allocas (w.rw_frame::w.rw_coframes) /\
       !b z. FLOOKUP tgt.rc_state.vs_allocas tgt.rc_inst.inst_id = SOME (b,z) ==> z = alloca_size src.rc_inst`
        by (qpat_assum `src.rc_inst.inst_opcode = ALLOCA ==> _ /\ _` (drule_then strip_assume_tac) >>
            MAP_EVERY (fn pat => qpat_assum pat (PURE_REWRITE_TAC o single))
              [`w.rw_frame.if_state = _`,`w.rw_frame.if_owner = _`] >> first_assum ACCEPT_TAC) >>
      drule_all inl_reach_alloc_run >>
      disch_then (qspecl_then [`src.rc_params`,`w.rw_occ_params`] strip_assume_tac) >>
      MAP_EVERY (fn pat => qpat_assum pat (RULE_ASSUM_TAC o PURE_REWRITE_RULE o single))
        [`w.rw_frame.if_state = _`, `w.rw_frame.if_prov = _`, `w.rw_frame.if_occ = _`,
         `w.rw_frame.if_owner = _`] >>
      `sp.vs_alloca_next < dimword (:256) /\
       (ctx_has_dalloca C ==> sp.vs_alloca_next <= w2n vs.vs_initial_fmp)` by
        (match_mp_tac (Q.INST [`i` |-> `src.rc_inst`,`s` |-> `src.rc_state`]
                              inl_reach_alloc_frontier) >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
      `tp.vs_alloca_next < dimword (:256) /\
       (ctx_has_dalloca C' ==> tp.vs_alloca_next <= w2n vs.vs_initial_fmp)` by
        (match_mp_tac (Q.INST [`i` |-> `tgt.rc_inst`,`s` |-> `tgt.rc_state`,
                               `v` |-> `w.rw_frame.if_var v`, `b` |-> `c`]
                              inl_reach_alloc_frontier) >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
      `(ctx_has_dalloca C ==> sp.vs_alloca_next <= w2n vs.vs_initial_fmp /\
         tp.vs_alloca_next <= w2n vs.vs_initial_fmp)` by metis_tac[] >>
      `FLOOKUP src.rc_state.vs_allocas src.rc_inst.inst_id = NONE ==>
       FLOOKUP w.rw_sites (w.rw_owner,src.rc_inst.inst_id) = NONE /\
       tgt.rc_inst.inst_id NOTIN inl_paid_allocas (w.rw_frame::w.rw_coframes)` by metis_tac[] >>
      drule_all (SIMP_RULE bool_ss [LET_THM] inl_reach_alloc_ledger) >> strip_tac >>
      qpat_assum `step_inst_base src.rc_inst _ = _` (mp_then Any drule_all inl_reach_alloc_fields) >> strip_tac >>
      qpat_assum `step_inst_base tgt.rc_inst _ = _` (mp_then Any drule_all inl_reach_alloc_fields) >> strip_tac >>
      qpat_assum `FLOOKUP sp.vs_allocas _ = SOME _` (mp_then Any drule_all inl_reach_alloc_output) >>
      disch_then (qspecl_then [`w.rw_owner`,`src.rc_params`,`w.rw_occ_params`,`w.rw_occ`,`src.rc_prov`] strip_assume_tac) >>
      qpat_assum `FLOOKUP tp.vs_allocas _ = SOME _` (mp_then Any drule_all inl_reach_alloc_output) >>
      disch_then (qspecl_then [`w.rw_owner`,`tgt.rc_params`,`w.rw_occ_params`,`w.rw_occ`,`tgt.rc_prov`] strip_assume_tac) >>
      qabbrev_tac `sites' = w.rw_sites |+ ((w.rw_owner,src.rc_inst.inst_id),(b,c,z))` >>
      `(!u. u <> v ==> FLOOKUP (occurrence_step w.rw_owner w.rw_occ_params w.rw_occ src.rc_inst sp) u = FLOOKUP w.rw_occ u) /\
       inl_reach_prov sites' w.rw_dyn
         (FLOOKUP (occurrence_step w.rw_owner w.rw_occ_params w.rw_occ src.rc_inst sp) v)
         (SOME (b,z)) (SOME (c,z))` by
        (qpat_assum `occurrence_step _ _ _ src.rc_inst sp = _` (PURE_REWRITE_TAC o single) >>
         simp_tac (srw_ss()) [Abbr `sites'`, inl_reach_prov_def, FLOOKUP_UPDATE]) >>
      `src.rc_inst.inst_opcode = DALLOCA ==> dyn_floor C vs <= w2n src.rc_state.vs_fmp` by
        (qpat_assum `src.rc_inst.inst_opcode = ALLOCA` (simp_tac (srw_ss()) o single)) >>
      `w.rw_dyn SUBMAP w.rw_dyn` by simp_tac (srw_ss()) [] >>
      drule_all (BETA_RULE (REWRITE_RULE [LET_THM] inl_reach_alloc_continue)) >>
      disch_then ACCEPT_TAC) >>
  `src.rc_inst.inst_opcode = DALLOCA /\ tgt.rc_inst.inst_opcode = DALLOCA` by fs[] >>
  `dalloca_no_wrap tgt.rc_inst tgt.rc_state` by fs[inliner_allocation_fits_def] >>
  `!op. src.rc_inst.inst_operands = [op] ==>
     eval_operand (inl_map_operand w.rw_frame.if_var op) tgt.rc_state = eval_operand op w.rw_frame.if_state` by
    (qpat_assum `w.rw_frame.if_state = _` (PURE_REWRITE_TAC o single) >> metis_tac[]) >>
  `inl_dynamic_geometry (dyn_floor C vs) w.rw_dyn w.rw_frame.if_state tgt.rc_state` by
    (qpat_assum `w.rw_frame.if_state = _` (PURE_REWRITE_TAC o single) >> first_assum ACCEPT_TAC) >>
  drule_all inl_reach_dalloc_floor >> strip_tac >>
  `dyn_floor C vs <= w2n tgt.rc_state.vs_fmp` by
    (qpat_assum `inl_R _ _ _ _ _ _ _ _` mp_tac >>
     simp_tac (srw_ss()) [inl_R_def, LET_THM] >> metis_tac[LESS_EQ_TRANS]) >>
  drule_all inl_reach_dalloc_run >>
  disch_then (qspecl_then [`src.rc_params`,`w.rw_occ_params`]
    (strip_assume_tac o BETA_RULE o REWRITE_RULE [LET_THM])) >>
  MAP_EVERY (fn pat => qpat_assum pat (RULE_ASSUM_TAC o PURE_REWRITE_RULE o single))
    [`w.rw_frame.if_state = _`, `w.rw_frame.if_prov = _`, `w.rw_frame.if_occ = _`,
     `w.rw_frame.if_owner = _`] >>
  qpat_assum `step_inst_base src.rc_inst _ = _` (mp_then Any drule_all inl_reach_dalloc_fields) >>
  disch_then (qspecl_then [`w.rw_owner`,`src.rc_params`,`w.rw_occ_params`,`w.rw_occ`,`src.rc_prov`] strip_assume_tac) >>
  qpat_assum `step_inst_base tgt.rc_inst _ = _` (mp_then Any drule_all inl_reach_dalloc_fields) >>
  disch_then (qspecl_then [`w.rw_owner`,`tgt.rc_params`,`w.rw_occ_params`,`w.rw_occ`,`tgt.rc_prov`] strip_assume_tac) >>
  qabbrev_tac `b = w2n src.rc_state.vs_fmp` >> qabbrev_tac `c = w2n tgt.rc_state.vs_fmp` >>
  qabbrev_tac `z = venomLayout$ceil32 (w2n sz)` >>
  `MEM tgt.rc_inst.inst_opcode [ALLOCA;DALLOCA]` by simp[] >>
  `(step_taint src.rc_inst src.rc_state sp src.rc_taint).t_mem =
   src.rc_taint.t_mem UNION {a | b <= a /\ a < b+z}` by
    (qpat_assum `src.rc_inst.inst_operands = _` (mp_then Any drule_all inl_reach_alloc_taint_mem) >>
     qpat_assum `new_site_bytes src.rc_state sp = _` (PURE_REWRITE_TAC o single) >> simp[]) >>
  `(step_taint tgt.rc_inst tgt.rc_state tp tgt.rc_taint).t_mem =
   tgt.rc_taint.t_mem UNION {a | c <= a /\ a < c+z}` by
    (qpat_assum `tgt.rc_inst.inst_operands = _` (mp_then Any drule_all inl_reach_alloc_taint_mem) >>
     qpat_assum `new_site_bytes tgt.rc_state tp = _` (PURE_REWRITE_TAC o single) >> simp[]) >>
  `src.rc_inst.inst_opcode = DALLOCA ==> dyn_floor C vs <= w2n src.rc_state.vs_fmp` by
    (simp[Abbr `b`]) >>
  MAP_EVERY qunabbrev_tac [`b`,`c`,`z`] >>
  drule_all (BETA_RULE (REWRITE_RULE [LET_THM] inl_reach_dalloc_ledger)) >> strip_tac >>
  qabbrev_tac `b = w2n src.rc_state.vs_fmp` >> qabbrev_tac `c = w2n tgt.rc_state.vs_fmp` >>
  qabbrev_tac `z = venomLayout$ceil32 (w2n sz)` >>
  qabbrev_tac `dyn' = if z = 0 then w.rw_dyn else w.rw_dyn |+ ((b,z),c)` >>
  `(!u. u <> v ==> FLOOKUP (occurrence_step w.rw_owner w.rw_occ_params w.rw_occ src.rc_inst sp) u = FLOOKUP w.rw_occ u) /\
   inl_reach_prov w.rw_sites dyn'
     (FLOOKUP (occurrence_step w.rw_owner w.rw_occ_params w.rw_occ src.rc_inst sp) v)
     (SOME (b,z)) (SOME (c,z))` by
    (qpat_assum `occurrence_step _ _ _ src.rc_inst sp = _` (PURE_REWRITE_TAC o single) >>
     Cases_on `z = 0` >> pop_assum (fn hz =>
       simp_tac (srw_ss()) [hz, Abbr `dyn'`, inl_reach_prov_def, FLOOKUP_DRESTRICT, FLOOKUP_UPDATE])) >>
  `(ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo w.rw_sites
                               (FEMPTY : (num # num) |-> (num # num)))` by metis_tac[] >>
  `w.rw_sites SUBMAP w.rw_sites` by simp_tac (srw_ss()) [] >>
  qunabbrev_tac `b` >>
  drule_all (BETA_RULE (REWRITE_RULE [LET_THM] inl_reach_alloc_continue)) >>
  disch_then ACCEPT_TAC
QED

(* Pack the ledger and output-binding facts at their own maps. In contrast
   to existential continuation, the record here uses exactly those maps. *)
Theorem inl_reach_alloc_pack_at_maps[local]:
  let f = w.rw_frame; fs = w.rw_coframes; i = s.rc_inst; j = t.rc_inst;
      tn' = step_taint i s.rc_state sp s.rc_taint;
      tt' = step_taint j t.rc_state tp t.rc_taint;
      G' = step_prov s.rc_params s.rc_prov i sp;
      tG' = step_prov t.rc_params t.rc_prov j tp;
      H' = occurrence_step w.rw_owner w.rw_occ_params w.rw_occ i sp;
      B' = occurrence_sites_step w.rw_owner w.rw_births i sp;
      fp = f with <|if_state := sp; if_occ := H'; if_prov := G'; if_tvar := tn'.t_var|>;
      sn = sp with vs_inst_idx := SUC s.rc_state.vs_inst_idx;
      tw = tp with vs_inst_idx := SUC t.rc_state.vs_inst_idx;
      fw = fp with if_state := sn
  in
  inl_reach_aligned vs C C' lo D site s t w /\
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  wf_function s.rc_fn /\ ALL_DISTINCT (fn_labels t.rc_fn) /\
  MEM i.inst_opcode [ALLOCA;DALLOCA] /\ j.inst_opcode = i.inst_opcode /\
  inl_effect_outputs f fs i j /\
  inliner_allocation_fits vs C i s.rc_state /\
  (i.inst_opcode = DALLOCA ==> dyn_floor C vs <= w2n s.rc_state.vs_fmp) /\
  step_inst_base i s.rc_state = OK sp /\ step_inst fuel C' j t.rc_state = OK tp /\
  active_inst t.rc_fn nj tw /\
  i.inst_operands = [op] /\ j.inst_operands = [top] /\ i.inst_outputs = [v] /\
  sp.vs_params = s.rc_state.vs_params /\ tp.vs_params = t.rc_state.vs_params /\
  sp.vs_labels = s.rc_state.vs_labels /\ tp.vs_labels = t.rc_state.vs_labels /\
  sp.vs_vars = s.rc_state.vs_vars |+ (v,x) /\ tp.vs_vars = t.rc_state.vs_vars |+ (f.if_var v,y) /\
  G' = s.rc_prov |+ (v,gp) /\ tG' = t.rc_prov |+ (f.if_var v,gt) /\
  (!u. u <> v ==> FLOOKUP H' u = FLOOKUP w.rw_occ u) /\
  inl_reach_prov sites' dyn' (FLOOKUP H' v) (SOME gp) (SOME gt) /\
  inl_R lo D tn' sites' dyn' (inl_site_clone_ids site) (fp::fs) tp /\
  w.rw_sites SUBMAP sites' /\ w.rw_dyn SUBMAP dyn' /\ ld_joint_erasure sites' B' /\
  ld_joint_geometry sites' (FEMPTY : (num # num) |-> (num # num)) lo
    (w.rw_owner::MAP (\u. u.of_owner) w.rw_occ_stack) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites' (FEMPTY : (num # num) |-> (num # num))) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn' sp tp /\
  inl_reach_mem_taint lo sites' dyn' tn' tt' ==>
  step_inst 0 C i s.rc_state = OK sp /\
  ?ni a'.
    inl_reach_aligned vs C C' lo D site
      (s with <|rc_state := sn; rc_inst := ni; rc_prov := G'; rc_taint := tn'|>)
      (t with <|rc_state := tw; rc_inst := nj; rc_prov := tG'; rc_taint := tt'|>)
      (w with <|rw_frame := fw; rw_births := B'; rw_occ := H'; rw_activation := a';
                rw_sites := sites'; rw_dyn := dyn'|>) /\
    a'.ia_fn = w.rw_activation.ia_fn /\ a'.ia_entry = w.rw_activation.ia_entry
Proof
  simp_tac bool_ss [LET_THM] >> disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule inl_reach_alloc_pre >> simp_tac bool_ss [LET_THM] >> strip_tac >>
  `step_inst 0 C s.rc_inst s.rc_state = OK sp` by fs[step_inst_non_invoke] >>
  (conj_tac >- first_assum ACCEPT_TAC) >>
  qabbrev_tac `f = w.rw_frame` >>
  qabbrev_tac `fp = f with <|if_state := sp;
    if_occ := occurrence_step f.if_owner w.rw_occ_params f.if_occ s.rc_inst sp;
    if_prov := step_prov s.rc_params f.if_prov s.rc_inst sp;
    if_tvar := (step_taint s.rc_inst f.if_state sp s.rc_taint).t_var|>` >>
  `EVERY (\g. inl_available g.if_var g.if_state tp) (fp::w.rw_coframes) /\
   EVERY (\g. inl_reach_frame_ghost sites' dyn' g (step_prov t.rc_params t.rc_prov t.rc_inst tp)
                                    (step_taint t.rc_inst t.rc_state tp t.rc_taint).t_var)
     (fp::w.rw_coframes) /\
   inl_reach_shared_taint (step_taint s.rc_inst f.if_state sp s.rc_taint)
                         (step_taint t.rc_inst t.rc_state tp t.rc_taint)` by
    (simp_tac bool_ss [Abbr `fp`] >>
     match_mp_tac (BETA_RULE (REWRITE_RULE [LET_THM] (Q.INST
       [`dyn` |-> `w.rw_dyn`, `sites` |-> `w.rw_sites`] inl_reach_alloc_bindings))) >>
     simp[Excl "EVERY_DEF"]) >>
  qpat_x_assum `step_prov s.rc_params s.rc_prov s.rc_inst sp = _` (mk_asm "alloc_source_prov") >>
  qpat_x_assum `step_prov t.rc_params t.rc_prov t.rc_inst tp = _` (mk_asm "alloc_target_prov") >>
  qunabbrev_tac `fp` >> qunabbrev_tac `f` >>
  MAP_EVERY (fn pat => qpat_assum pat (RULE_ASSUM_TAC o PURE_REWRITE_RULE o single))
    [`w.rw_frame.if_state = _`, `w.rw_frame.if_prov = _`, `w.rw_frame.if_occ = _`,
     `w.rw_frame.if_owner = _`] >>
  drule_all inl_reach_alloc_advance_saved >> strip_tac >>
  qabbrev_tac `f = w.rw_frame` >> qabbrev_tac `fs = w.rw_coframes` >>
  qabbrev_tac `a = w.rw_activation` >>
  qabbrev_tac `tn' = step_taint s.rc_inst s.rc_state sp s.rc_taint` >>
  qabbrev_tac `tt' = step_taint t.rc_inst t.rc_state tp t.rc_taint` >>
  qabbrev_tac `G' = step_prov s.rc_params s.rc_prov s.rc_inst sp` >>
  qabbrev_tac `tG' = step_prov t.rc_params t.rc_prov t.rc_inst tp` >>
  qabbrev_tac `H' = occurrence_step w.rw_owner w.rw_occ_params w.rw_occ s.rc_inst sp` >>
  qabbrev_tac `B' = occurrence_sites_step w.rw_owner w.rw_births s.rc_inst sp` >>
  qabbrev_tac `fp = f with <|if_state := sp; if_occ := H'; if_prov := G'; if_tvar := tn'.t_var|>` >>
  qabbrev_tac `sn = sp with vs_inst_idx := SUC s.rc_state.vs_inst_idx` >>
  qabbrev_tac `tw = tp with vs_inst_idx := SUC t.rc_state.vs_inst_idx` >>
  qabbrev_tac `fw = fp with if_state := sn` >>
  fs[inl_reach_aligned_def, inl_reach_guarded_def, inl_reach_active_def] >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  `~is_terminator s.rc_inst.inst_opcode /\ s.rc_inst.inst_opcode <> INVOKE`
    by fs[is_terminator_def] >>
  `step_inst 0 C s.rc_inst f.if_state = OK sp /\
   step_inst fuel C' a.ia_inst a.ia_state = OK tp /\
   active_inst a.ia_fn nj (tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx) /\
   active_inst f.if_fn s.rc_inst f.if_state /\ wf_function f.if_fn /\
   ALL_DISTINCT (fn_labels a.ia_fn) /\ a.ia_inst.inst_opcode = s.rc_inst.inst_opcode` by
    simp[Abbr `tw`] >>
  `MEM s.rc_inst.inst_opcode [ALLOCA;DALLOCA]` by simp[] >>
  drule_all inl_reach_alloc_control >> strip_tac >>
  `a'.ia_state = tw /\ active_inst s.rc_fn ni sn` by
    (simp[Abbr `tw`, Abbr `sn`] >> metis_tac[]) >>
  `active_inst s.rc_fn ni (sp with vs_inst_idx := SUC s.rc_state.vs_inst_idx)` by
    (qpat_assum `active_inst s.rc_fn ni sn` mp_tac >> simp[Abbr `sn`]) >>
  `guarded_frame_reachable vs C s.rc_stack s.rc_params G' tn' s.rc_fn ni sn` by
    (drule_all guarded_frame_reachable_next >> simp[Abbr `G'`, Abbr `tn'`, Abbr `sn`]) >>
  `occ_frame_reachable vs C s.rc_stack s.rc_params G' tn' s.rc_fn ni sn
    w.rw_next w.rw_owner w.rw_occ_stack B' w.rw_occ_params H'` by
    (drule_all occ_frame_reachable_next >>
     simp[Abbr `G'`, Abbr `tn'`, Abbr `sn`, Abbr `B'`, Abbr `H'`]) >>
  `occurrence_annotation_ok (dyn_floor C vs) w.rw_next w.rw_owner w.rw_occ_stack B'
    w.rw_occ_params H' s.rc_stack s.rc_params G' sn` by
    (simp[Abbr `G'`, Abbr `H'`, Abbr `B'`, Abbr `sn`] >>
     irule occurrence_annotation_next >> simp[] >>
     qexistsl_tac [`C`,`0`,`s.rc_state`] >> simp[]) >>
  `sp.vs_inst_idx = s.rc_state.vs_inst_idx /\ tp.vs_inst_idx = t.rc_state.vs_inst_idx`
    by metis_tac[step_preserves_control_flow] >>
  `inl_R lo D tn' sites' dyn' (inl_site_clone_ids site) (fw::fs) tw` by
    (qpat_assum `inl_R _ _ tn' sites' dyn' _ (fp::fs) tp`
       (mp_tac o MATCH_MP inl_R_next_inst) >>
     simp[next_inst_def, GSYM ADD1, Abbr `fw`, Abbr `fp`, Abbr `sn`, Abbr `tw`]) >>
  `EVERY (\g. inl_available g.if_var g.if_state tw) (fw::fs)` by
    (qpat_assum `inl_available fp.if_var fp.if_state tp` mp_tac >>
     qpat_assum `EVERY (\g. inl_available _ _ tp) fs` mp_tac >>
     simp_tac (srw_ss()) [Abbr `fw`, Abbr `fp`, Abbr `sn`, Abbr `tw`, EVERY_MEM,
          inl_available_def, lookup_var_def]) >>
  `inl_site_frame_position site fw fs a'` by
    (qpat_x_assum `inl_site_frame_position site (f with if_state := _) fs a'` mp_tac >>
     Cases_on `fs` >> simp[inl_site_frame_position_def, Abbr `fw`, Abbr `fp`, Abbr `sn`]) >>
  `inl_dynamic_geometry (dyn_floor C vs) dyn' sn tw` by
    (qpat_assum `inl_dynamic_geometry _ dyn' sp tp` mp_tac >>
     simp_tac (srw_ss()) [Abbr `sn`, Abbr `tw`, inl_dynamic_geometry_def] >> metis_tac[]) >>
  `inl_site_boundary vs C C' lo D site
      (JointConfig s.rc_stack s.rc_params G' tn' s.rc_fn ni sn [] FEMPTY [] [])
      w.rw_next w.rw_owner w.rw_occ_stack B' w.rw_occ_params H' fw fs a' w.rw_suspended sites' dyn'` by
    (irule inl_reach_alloc_boundary >>
     qpat_assum `a'.ia_state = tw` (PURE_REWRITE_TAC o single) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     qexistsl_tac [`w.rw_births`,`s.rc_prov`,`w.rw_occ`,`a`,`w.rw_dyn`,`f`,
                   `s.rc_inst`,`s.rc_state`,`w.rw_sites`,`s.rc_taint`] >>
     simp[Abbr `fw`, Abbr `fp`, Abbr `sn`, Abbr `tw`]) >>
  `inl_reach_frame_ghost sites' dyn' fw tG' tt'.t_var` by
    (qpat_assum `inl_reach_frame_ghost sites' dyn' fp _ _` mp_tac >>
     simp_tac (srw_ss()) [Abbr `fw`, Abbr `fp`, Abbr `sn`, inl_reach_frame_ghost_def]) >>
  qexistsl_tac [`ni`,`a'`] >>
  asm_x "alloc_source_prov" assume_tac >> asm_x "alloc_target_prov" assume_tac >>
  gvs[Abbr `fw`, Abbr `fp`, Abbr `G'`, Abbr `tG'`]
QED

(* The successor used for guarded alignment is also the one used for saved
   ledger transport. In particular a cache hit installs no new site entry. *)
Theorem inl_reach_next_allocate_select:
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  inliner_guarded_site_inv D C vs ist /\ o1_run_state_ok vs /\
  inliner_guarded_access lo C vs /\ lo <= vs.vs_alloca_next /\
  inl_reach_aligned vs C C' lo D site src tgt w /\ inl_reach_guarded vs C' tgt /\
  wf_function src.rc_fn /\ ALL_DISTINCT (fn_labels tgt.rc_fn) /\
  MEM src.rc_inst.inst_opcode [ALLOCA;DALLOCA] /\
  inliner_allocation_fits vs C src.rc_inst src.rc_state /\
  inliner_allocation_fits vs C' tgt.rc_inst tgt.rc_state /\
  src.rc_state.vs_alloca_next < dimword (:256) /\ tgt.rc_state.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  (ctx_has_dalloca C ==> src.rc_state.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
  (ctx_has_dalloca C' ==> tgt.rc_state.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
  step_inst fuel C' tgt.rc_inst tgt.rc_state = OK tp /\
  active_inst tgt.rc_fn nj (tp with vs_inst_idx := SUC tgt.rc_state.vs_inst_idx) ==>
  tp.vs_requests = tgt.rc_state.vs_requests /\
  ?sp ni w'. step_inst 0 C src.rc_inst src.rc_state = OK sp /\
    inl_reach_aligned vs C C' lo D site
      (src with <|rc_state := sp with vs_inst_idx := SUC src.rc_state.vs_inst_idx;
           rc_inst := ni; rc_prov := step_prov src.rc_params src.rc_prov src.rc_inst sp;
           rc_taint := step_taint src.rc_inst src.rc_state sp src.rc_taint|>)
      (tgt with <|rc_state := tp with vs_inst_idx := SUC tgt.rc_state.vs_inst_idx;
           rc_inst := nj; rc_prov := step_prov tgt.rc_params tgt.rc_prov tgt.rc_inst tp;
           rc_taint := step_taint tgt.rc_inst tgt.rc_state tp tgt.rc_taint|>) w' /\
    w'.rw_coframes = w.rw_coframes /\ w'.rw_occ_stack = w.rw_occ_stack /\
    w'.rw_suspended = w.rw_suspended /\ w'.rw_occ_params = w.rw_occ_params /\
    w'.rw_owner = w.rw_owner /\ w'.rw_next = w.rw_next /\
    w'.rw_activation.ia_fn = w.rw_activation.ia_fn /\
    w'.rw_activation.ia_entry = w.rw_activation.ia_entry /\
    sp.vs_params = src.rc_state.vs_params /\ tp.vs_params = tgt.rc_state.vs_params /\
    (src.rc_inst.inst_opcode = ALLOCA ==>
      ?b c z. FLOOKUP sp.vs_allocas src.rc_inst.inst_id = SOME (b,z) /\
        FLOOKUP tp.vs_allocas tgt.rc_inst.inst_id = SOME (c,z) /\
        w'.rw_sites = w.rw_sites |+ ((w.rw_owner,src.rc_inst.inst_id),(b,c,z)) /\
        w'.rw_dyn = w.rw_dyn /\
        (IS_SOME (FLOOKUP src.rc_state.vs_allocas src.rc_inst.inst_id) ==>
          FLOOKUP w.rw_sites (w.rw_owner,src.rc_inst.inst_id) = SOME (b,c,z) /\
          w'.rw_sites = w.rw_sites)) /\
    (src.rc_inst.inst_opcode = DALLOCA ==>
      ?op sz. src.rc_inst.inst_operands = [op] /\ eval_operand op src.rc_state = SOME sz /\
        let b = w2n src.rc_state.vs_fmp; c = w2n tgt.rc_state.vs_fmp;
            z = venomLayout$ceil32 (w2n sz) in
          w2n sp.vs_fmp = b+z /\ w2n tp.vs_fmp = c+z /\ w'.rw_sites = w.rw_sites /\
          w'.rw_dyn = if z = 0 then w.rw_dyn else w.rw_dyn |+ ((b,z),c)) /\
    DRESTRICT w'.rw_sites {key | FST key <> w.rw_owner} =
      DRESTRICT w.rw_sites {key | FST key <> w.rw_owner} /\
    (!U. ~MEM w.rw_owner (MAP (\u. u.of_owner) U) ==>
      DRESTRICT w'.rw_sites {key | MEM (FST key) (MAP (\u. u.of_owner) U)} =
      DRESTRICT w.rw_sites {key | MEM (FST key) (MAP (\u. u.of_owner) U)}) /\
    w.rw_dyn SUBMAP w'.rw_dyn
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `inliner_shape_ok C /\ inliner_site_fresh C ist` by fs[inliner_guarded_site_inv_def] >>
  `EVERY wf_function C.ctx_functions` by fs[inliner_shape_ok_def, LET_THM] >>
  `vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  drule_all inl_reach_allocate_mapped >> strip_tac >>
  drule_all inl_reach_allocation_inputs >> strip_tac >>
  `inl_effect_outputs w.rw_frame w.rw_coframes src.rc_inst tgt.rc_inst` by
    (qpat_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [inl_reach_aligned_def]) >>
     drule_all inl_fit_distinct_local_names >>
     simp[inl_effect_outputs_def] >> metis_tac[]) >>
  `tgt.rc_inst.inst_opcode <> INVOKE` by fs[] >>
  conj_tac
  >- (`tgt.rc_inst.inst_opcode <> CALL /\ tgt.rc_inst.inst_opcode <> STATICCALL /\
       tgt.rc_inst.inst_opcode <> CREATE /\ tgt.rc_inst.inst_opcode <> CREATE2 /\
       tgt.rc_inst.inst_opcode <> DELEGATECALL` by fs[] >>
      drule_all step_inst_noninvoke_oracle >> simp[]) >>
  `step_inst_base tgt.rc_inst tgt.rc_state = OK tp` by fs[step_inst_non_invoke] >>
  drule inl_reach_alloc_pre >> simp_tac bool_ss [LET_THM] >> strip_tac >>
  Cases_on `src.rc_inst.inst_opcode = ALLOCA` >- suspend "static" >>
  suspend "dynamic"
QED

Resume inl_reach_next_allocate_select[static]:
  `tgt.rc_inst.inst_opcode = ALLOCA /\
   tgt.rc_inst.inst_id = w.rw_frame.if_alloca_id src.rc_inst.inst_id` by simp[] >>
  `FLOOKUP w.rw_frame.if_state.vs_allocas src.rc_inst.inst_id = NONE ==>
   FLOOKUP w.rw_sites (w.rw_frame.if_owner,src.rc_inst.inst_id) = NONE /\
   tgt.rc_inst.inst_id NOTIN inl_paid_allocas (w.rw_frame::w.rw_coframes) /\
   !b z. FLOOKUP tgt.rc_state.vs_allocas tgt.rc_inst.inst_id = SOME (b,z) ==> z = alloca_size src.rc_inst`
    by (qpat_assum `src.rc_inst.inst_opcode = ALLOCA ==> _ /\ _` (drule_then strip_assume_tac) >>
        MAP_EVERY (fn pat => qpat_assum pat (PURE_REWRITE_TAC o single))
          [`w.rw_frame.if_state = _`,`w.rw_frame.if_owner = _`] >> first_assum ACCEPT_TAC) >>
  drule_all inl_reach_alloc_run >>
  disch_then (qspecl_then [`src.rc_params`,`w.rw_occ_params`] strip_assume_tac) >>
  MAP_EVERY (fn pat => qpat_assum pat (RULE_ASSUM_TAC o PURE_REWRITE_RULE o single))
    [`w.rw_frame.if_state = _`, `w.rw_frame.if_prov = _`, `w.rw_frame.if_occ = _`,
     `w.rw_frame.if_owner = _`] >>
  `sp.vs_alloca_next < dimword (:256) /\
   (ctx_has_dalloca C ==> sp.vs_alloca_next <= w2n vs.vs_initial_fmp)` by
    (match_mp_tac (Q.INST [`i` |-> `src.rc_inst`,`s` |-> `src.rc_state`]
                          inl_reach_alloc_frontier) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `tp.vs_alloca_next < dimword (:256) /\
   (ctx_has_dalloca C' ==> tp.vs_alloca_next <= w2n vs.vs_initial_fmp)` by
    (match_mp_tac (Q.INST [`i` |-> `tgt.rc_inst`,`s` |-> `tgt.rc_state`,
                           `v` |-> `w.rw_frame.if_var v`, `b` |-> `c`]
                          inl_reach_alloc_frontier) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `(ctx_has_dalloca C ==> sp.vs_alloca_next <= w2n vs.vs_initial_fmp /\
     tp.vs_alloca_next <= w2n vs.vs_initial_fmp)` by metis_tac[] >>
  `FLOOKUP src.rc_state.vs_allocas src.rc_inst.inst_id = NONE ==>
   FLOOKUP w.rw_sites (w.rw_owner,src.rc_inst.inst_id) = NONE /\
   tgt.rc_inst.inst_id NOTIN inl_paid_allocas (w.rw_frame::w.rw_coframes)` by metis_tac[] >>
  drule_all (SIMP_RULE bool_ss [LET_THM] inl_reach_alloc_ledger) >> strip_tac >>
  qpat_assum `step_inst_base src.rc_inst _ = _` (mp_then Any drule_all inl_reach_alloc_fields) >> strip_tac >>
  qpat_assum `step_inst_base tgt.rc_inst _ = _` (mp_then Any drule_all inl_reach_alloc_fields) >> strip_tac >>
  qpat_assum `FLOOKUP sp.vs_allocas _ = SOME _` (mp_then Any drule_all inl_reach_alloc_output) >>
  disch_then (qspecl_then [`w.rw_owner`,`src.rc_params`,`w.rw_occ_params`,`w.rw_occ`,`src.rc_prov`] strip_assume_tac) >>
  qpat_assum `FLOOKUP tp.vs_allocas _ = SOME _` (mp_then Any drule_all inl_reach_alloc_output) >>
  disch_then (qspecl_then [`w.rw_owner`,`tgt.rc_params`,`w.rw_occ_params`,`w.rw_occ`,`tgt.rc_prov`] strip_assume_tac) >>
  qabbrev_tac `sites' = w.rw_sites |+ ((w.rw_owner,src.rc_inst.inst_id),(b,c,z))` >>
  `(!u. u <> v ==> FLOOKUP (occurrence_step w.rw_owner w.rw_occ_params w.rw_occ src.rc_inst sp) u = FLOOKUP w.rw_occ u) /\
   inl_reach_prov sites' w.rw_dyn
     (FLOOKUP (occurrence_step w.rw_owner w.rw_occ_params w.rw_occ src.rc_inst sp) v)
     (SOME (b,z)) (SOME (c,z))` by
    (qpat_assum `occurrence_step _ _ _ src.rc_inst sp = _` (PURE_REWRITE_TAC o single) >>
     simp_tac (srw_ss()) [Abbr `sites'`, inl_reach_prov_def, FLOOKUP_UPDATE]) >>
  `src.rc_inst.inst_opcode = DALLOCA ==> dyn_floor C vs <= w2n src.rc_state.vs_fmp` by
    (qpat_assum `src.rc_inst.inst_opcode = ALLOCA` (simp_tac (srw_ss()) o single)) >>
  `w.rw_dyn SUBMAP w.rw_dyn` by simp_tac (srw_ss()) [] >>
  drule_all (BETA_RULE (REWRITE_RULE [LET_THM] inl_reach_alloc_pack_at_maps)) >> strip_tac >>
  `IS_SOME (FLOOKUP src.rc_state.vs_allocas src.rc_inst.inst_id) ==>
   FLOOKUP w.rw_sites (w.rw_owner,src.rc_inst.inst_id) = SOME (b,c,z) /\ sites' = w.rw_sites` by
    (Cases_on `FLOOKUP src.rc_state.vs_allocas src.rc_inst.inst_id`
     >- simp_tac (srw_ss()) [] >>
     simp_tac (srw_ss()) [] >> PairCases_on `x` >>
     qpat_assum `!p q. SOME _ = SOME (p,q) ==> _`
       (qspecl_then [`x0`,`x1`] mp_tac) >>
     simp_tac (srw_ss()) [] >> strip_tac >>
     `w.rw_frame.if_state = src.rc_state /\ w.rw_frame.if_owner = w.rw_owner` by
       (qpat_assum `inl_reach_aligned _ _ _ _ _ _ src tgt w`
          (mp_tac o MATCH_MP inl_reach_alloc_pre) >>
        simp_tac bool_ss [LET_THM] >> strip_tac >> conj_tac >> first_assum ACCEPT_TAC) >>
     `FLOOKUP w.rw_frame.if_state.vs_allocas src.rc_inst.inst_id = SOME (b,z)` by
       (MAP_EVERY (fn pat => qpat_assum pat (PURE_REWRITE_TAC o single))
          [`w.rw_frame.if_state = _`, `FLOOKUP src.rc_state.vs_allocas _ = _`, `b = _`, `z = _`] >>
        REFL_TAC) >>
     drule_all inl_reach_alloc_cached >> strip_tac >>
     `FLOOKUP w.rw_sites (w.rw_owner,src.rc_inst.inst_id) = SOME (b,c,z)` by
       metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ] >>
     conj_tac
     >- (MAP_EVERY (fn pat => qpat_assum pat (PURE_REWRITE_TAC o single o SYM))
           [`b = x0`, `z = x1`] >> first_assum ACCEPT_TAC) >>
     simp_tac (srw_ss()) [Abbr `sites'`] >> irule FUPDATE_ELIM >>
     qpat_assum `FLOOKUP w.rw_sites (w.rw_owner,src.rc_inst.inst_id) = SOME (b,c,z)` mp_tac >>
     simp_tac (srw_ss()) [flookup_thm]) >>
  qpat_assum `inl_reach_aligned _ _ _ _ _ _
    (src with <|rc_state := _; rc_inst := _; rc_prov := _; rc_taint := _|>) _ _`
    (fn th => qexistsl_tac [`sp`, `ni`] >> irule_at Any th) >>
  simp_tac (srw_ss()) [] >>
  MAP_EVERY (fn pat => qpat_assum pat (PURE_REWRITE_TAC o single))
    [`step_inst 0 C src.rc_inst src.rc_state = OK sp`,
     `a'.ia_fn = _`, `a'.ia_entry = _`, `sp.vs_params = _`, `tp.vs_params = _`,
     `src.rc_inst.inst_opcode = ALLOCA`] >>
  simp_tac (srw_ss()) [] >> conj_tac
  >- (qexistsl_tac [`b`,`c`,`z`] >> rpt conj_tac >>
      TRY (first_assum ACCEPT_TAC) >> simp_tac (srw_ss()) [Abbr `sites'`]) >>
  simp_tac (srw_ss()) [Abbr `sites'`]
QED

Resume inl_reach_next_allocate_select[dynamic]:
  `src.rc_inst.inst_opcode = DALLOCA /\ tgt.rc_inst.inst_opcode = DALLOCA` by fs[] >>
  `dalloca_no_wrap tgt.rc_inst tgt.rc_state` by fs[inliner_allocation_fits_def] >>
  `!op. src.rc_inst.inst_operands = [op] ==>
     eval_operand (inl_map_operand w.rw_frame.if_var op) tgt.rc_state = eval_operand op w.rw_frame.if_state` by
    (qpat_assum `w.rw_frame.if_state = _` (PURE_REWRITE_TAC o single) >> metis_tac[]) >>
  `inl_dynamic_geometry (dyn_floor C vs) w.rw_dyn w.rw_frame.if_state tgt.rc_state` by
    (qpat_assum `w.rw_frame.if_state = _` (PURE_REWRITE_TAC o single) >> first_assum ACCEPT_TAC) >>
  drule_all inl_reach_dalloc_floor >> strip_tac >>
  `dyn_floor C vs <= w2n tgt.rc_state.vs_fmp` by
    (qpat_assum `inl_R _ _ _ _ _ _ _ _` mp_tac >>
     simp_tac (srw_ss()) [inl_R_def, LET_THM] >> metis_tac[LESS_EQ_TRANS]) >>
  drule_all inl_reach_dalloc_run >>
  disch_then (qspecl_then [`src.rc_params`,`w.rw_occ_params`]
    (strip_assume_tac o BETA_RULE o REWRITE_RULE [LET_THM])) >>
  MAP_EVERY (fn pat => qpat_assum pat (RULE_ASSUM_TAC o PURE_REWRITE_RULE o single))
    [`w.rw_frame.if_state = _`, `w.rw_frame.if_prov = _`, `w.rw_frame.if_occ = _`,
     `w.rw_frame.if_owner = _`] >>
  qpat_assum `step_inst_base src.rc_inst _ = _` (mp_then Any drule_all inl_reach_dalloc_fields) >>
  disch_then (qspecl_then [`w.rw_owner`,`src.rc_params`,`w.rw_occ_params`,`w.rw_occ`,`src.rc_prov`] strip_assume_tac) >>
  qpat_assum `step_inst_base tgt.rc_inst _ = _` (mp_then Any drule_all inl_reach_dalloc_fields) >>
  disch_then (qspecl_then [`w.rw_owner`,`tgt.rc_params`,`w.rw_occ_params`,`w.rw_occ`,`tgt.rc_prov`] strip_assume_tac) >>
  qabbrev_tac `b = w2n src.rc_state.vs_fmp` >> qabbrev_tac `c = w2n tgt.rc_state.vs_fmp` >>
  qabbrev_tac `z = venomLayout$ceil32 (w2n sz)` >>
  `MEM tgt.rc_inst.inst_opcode [ALLOCA;DALLOCA]` by simp[] >>
  `(step_taint src.rc_inst src.rc_state sp src.rc_taint).t_mem =
   src.rc_taint.t_mem UNION {a | b <= a /\ a < b+z}` by
    (qpat_assum `src.rc_inst.inst_operands = _` (mp_then Any drule_all inl_reach_alloc_taint_mem) >>
     qpat_assum `new_site_bytes src.rc_state sp = _` (PURE_REWRITE_TAC o single) >> simp[]) >>
  `(step_taint tgt.rc_inst tgt.rc_state tp tgt.rc_taint).t_mem =
   tgt.rc_taint.t_mem UNION {a | c <= a /\ a < c+z}` by
    (qpat_assum `tgt.rc_inst.inst_operands = _` (mp_then Any drule_all inl_reach_alloc_taint_mem) >>
     qpat_assum `new_site_bytes tgt.rc_state tp = _` (PURE_REWRITE_TAC o single) >> simp[]) >>
  `src.rc_inst.inst_opcode = DALLOCA ==> dyn_floor C vs <= w2n src.rc_state.vs_fmp` by
    (simp[Abbr `b`]) >>
  MAP_EVERY qunabbrev_tac [`b`,`c`,`z`] >>
  drule_all (BETA_RULE (REWRITE_RULE [LET_THM] inl_reach_dalloc_ledger)) >> strip_tac >>
  qabbrev_tac `b = w2n src.rc_state.vs_fmp` >> qabbrev_tac `c = w2n tgt.rc_state.vs_fmp` >>
  qabbrev_tac `z = venomLayout$ceil32 (w2n sz)` >>
  qabbrev_tac `dyn' = if z = 0 then w.rw_dyn else w.rw_dyn |+ ((b,z),c)` >>
  `(!u. u <> v ==> FLOOKUP (occurrence_step w.rw_owner w.rw_occ_params w.rw_occ src.rc_inst sp) u = FLOOKUP w.rw_occ u) /\
   inl_reach_prov w.rw_sites dyn'
     (FLOOKUP (occurrence_step w.rw_owner w.rw_occ_params w.rw_occ src.rc_inst sp) v)
     (SOME (b,z)) (SOME (c,z))` by
    (qpat_assum `occurrence_step _ _ _ src.rc_inst sp = _` (PURE_REWRITE_TAC o single) >>
     Cases_on `z = 0` >> pop_assum (fn hz =>
       simp_tac (srw_ss()) [hz, Abbr `dyn'`, inl_reach_prov_def, FLOOKUP_DRESTRICT, FLOOKUP_UPDATE])) >>
  `(ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo w.rw_sites
                               (FEMPTY : (num # num) |-> (num # num)))` by metis_tac[] >>
  `w.rw_sites SUBMAP w.rw_sites` by simp_tac (srw_ss()) [] >>
  qunabbrev_tac `b` >>
  drule_all (BETA_RULE (REWRITE_RULE [LET_THM] inl_reach_alloc_pack_at_maps)) >> strip_tac >>
  qpat_assum `inl_reach_aligned _ _ _ _ _ _
    (src with <|rc_state := _; rc_inst := _; rc_prov := _; rc_taint := _|>) _ _`
    (fn th => qexistsl_tac [`sp`, `ni`] >> irule_at Any th) >>
  simp[LET_THM] >> qexistsl_tac [`op`,`sz`] >> simp[Abbr `dyn'`, Abbr `c`, Abbr `z`]
QED

Finalise inl_reach_next_allocate_select
