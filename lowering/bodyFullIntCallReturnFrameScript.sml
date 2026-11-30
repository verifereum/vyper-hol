(* Caller-local boundaries used by the joint internal-call return frame. *)
Theory bodyFullIntCallReturnFrame
Ancestors
  bodyInvSplit bodyInvCodeProps immutableRegionTypingProps immutableRegionDeadProps
  exprSimHypsDefs bodySim bodyFullIntCallDefs exprLoweringProps ctorDeployDeadSection
  immutableLocationProps vyperTypeContract abiCallerTypeEnv vyperContext finite_map alist
  bodySimLogArgs stateRelProj fnRunFields
  bodyStorageMetadata compileVyper list bodyPtrDefs ptrDiscipline intCallFrame
  bodyPtrMakeArrayMemoryFrame intCallReturn vyperImmutableMetadataFrame
  execMemoryLength placeMemoryProtectedFrame intCallReturnImmutableFrame bodyMemoryDefs exprSimOperands

Theorem return_stmt_immutable_sep:
  stmt_state_rel H ctx func cenv cx vs ss ==>
  immutable_alloca_sep func cenv cx vs ss
Proof
  simp_tac bool_ss [stmt_state_rel_def]
QED

Theorem intcall_immutable_decl_metadata_mods:
  contract_inv mods exps ctx cenv cx /\
  expr_sim_inv_mods mods cenv cx env es /\
  immutable_region_mods mods src name off bytes ==>
  FLOOKUP cenv.ce_module_vars (src,name) = SOME (ImmutableLoc off) /\
  ?ty tv. cenv.ce_module_var_type (src,name) = SOME ty /\
    evaluate_type (get_tenv cx) ty = SOME tv /\ bytes = type_memory_size tv
Proof
  strip_tac >> drule_all_then strip_assume_tac immutable_region_mods_type >>
  drule_then assume_tac contract_inv_immutable_section_layout >>
  fs[immutable_section_layout_mods_def] >> metis_tac[]
QED

Theorem intcall_evaluated_immutable_coverage_mods:
  contract_inv mods exps ctx cenv cx /\ expr_sim_inv_mods mods cenv cx env es /\
  i < imm_len_mods mods ==>
  ?src name off ty tv.
    immutable_region_mods mods src name off (type_memory_size tv) /\
    FLOOKUP cenv.ce_module_vars (src,name) = SOME (ImmutableLoc off) /\
    cenv.ce_module_var_type (src,name) = SOME ty /\
    evaluate_type (get_tenv cx) ty = SOME tv /\
    off <= i /\ i < off + type_memory_size tv
Proof
  strip_tac >>
  drule_then assume_tac contract_inv_immutable_section_layout >>
  `?src name off bytes. immutable_region_mods mods src name off bytes /\
      off <= i /\ i < off + bytes` by fs[immutable_section_layout_mods_def] >>
  drule_all_then strip_assume_tac intcall_immutable_decl_metadata_mods >>
  metis_tac[]
QED

Theorem intcall_immutable_region_disjoint[local]:
  contract_inv mods exps ctx cenv cx /\ expr_sim_inv_mods mods cenv cx env es /\
  cenv.ce_is_ctor /\ immutable_region_mods mods src id off bytes /\
  immutable_decl_sep_mods cenv cx scopes t.vs_vars t.vs_allocas t.vs_alloca_next /\
  (local_region cenv scopes t name b sz \/ FLOOKUP t.vs_allocas aid = SOME (b,sz)) ==>
  regions_disjoint off bytes b sz
Proof
  REWRITE_TAC [GSYM AND_IMP_INTRO] >> rpt disch_tac >>
  drule_all_then strip_assume_tac intcall_immutable_decl_metadata_mods >>
  drule_then assume_tac contract_inv_cenv_modules >>
  `?tops. ALOOKUP mods src = SOME tops` by
    fs[immutable_region_mods_def] >>
  qpat_x_assum `immutable_decl_sep_mods _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [immutable_decl_sep_mods_def]) >>
  disch_then (qspecl_then [`src`, `tops`] mp_tac) >>
  simp[immutable_decl_sep_alt] >> disch_then drule >>
  simp[loweringStateRelDefsTheory.local_region_def] >>
  fs[loweringStateRelDefsTheory.local_region_def] >> metis_tac[]
QED

Theorem intcall_local_immutable_dead_disjoint_mods:
  contract_inv mods exps ctx cenv cx /\ expr_sim_inv_mods mods cenv cx env es /\
  cenv.ce_is_ctor /\
  immutable_decl_sep_mods cenv cx scopes t.vs_vars t.vs_allocas t.vs_alloca_next /\
  local_region cenv scopes t name b sz /\ b <= i /\ i < b + sz ==>
  ~imm_section_dead_mods cenv sec i
Proof
  rpt strip_tac >>
  drule_all_then (fn th => fs[th]) imm_section_dead_mods_regions >>
  `regions_disjoint off (type_memory_size tv) b sz` by
    (irule intcall_immutable_region_disjoint >> rpt (goal_assum (drule_at Any)) >>
     qexistsl [`ARB`, `name`] >> simp[]) >>
  fs[loweringStateRelDefsTheory.regions_disjoint_def] >>
  drule (cj 1 mem_dead_bytes_range) >> decide_tac
QED

Theorem intcall_local_immutable_prefix_disjoint_mods:
  contract_inv mods exps ctx cenv cx /\ expr_sim_inv_mods mods cenv cx env es /\
  cenv.ce_is_ctor /\
  immutable_decl_sep_mods cenv cx scopes t.vs_vars t.vs_allocas t.vs_alloca_next /\
  local_region cenv scopes t name b sz /\ b <= i /\ i < b + sz ==>
  imm_len_mods mods <= i
Proof
  rpt strip_tac >> spose_not_then assume_tac >>
  `i < imm_len_mods mods` by decide_tac >>
  drule_all_then strip_assume_tac intcall_evaluated_immutable_coverage_mods >>
  `regions_disjoint off (type_memory_size tv) b sz` by
    (irule intcall_immutable_region_disjoint >> rpt (goal_assum (drule_at Any)) >>
     qexistsl [`ARB`, `name`] >> simp[]) >>
  fs[loweringStateRelDefsTheory.regions_disjoint_def] >> decide_tac
QED

Theorem intcall_alloca_immutable_prefix_disjoint_mods:
  contract_inv mods exps ctx cenv cx /\ expr_sim_inv_mods mods cenv cx env es /\
  cenv.ce_is_ctor /\
  immutable_decl_sep_mods cenv cx scopes t.vs_vars t.vs_allocas t.vs_alloca_next /\
  FLOOKUP t.vs_allocas aid = SOME (b,sz) /\ b <= i /\ i < b + sz ==>
  imm_len_mods mods <= i
Proof
  rpt strip_tac >> spose_not_then assume_tac >>
  `i < imm_len_mods mods` by decide_tac >>
  drule_all_then strip_assume_tac intcall_evaluated_immutable_coverage_mods >>
  `regions_disjoint off (type_memory_size tv) b sz` by
    (irule intcall_immutable_region_disjoint >> rpt (goal_assum (drule_at Any)) >>
     qexistsl [`aid`, `ARB`] >> simp[]) >>
  fs[loweringStateRelDefsTheory.regions_disjoint_def] >> decide_tac
QED

Theorem intcall_immutable_sep_singleton[local]:
  body_inv tops ctx cenv cx /\
  immutable_decl_sep cenv cx scopes vars allocas next ==>
  immutable_decl_sep_mods cenv cx scopes vars allocas next
Proof
  strip_tac >>
  drule_then assume_tac body_inv_contract >>
  drule_then assume_tac contract_inv_cenv_modules >>
  drule_then strip_assume_tac body_inv_module_locations >>
  `cenv with ce_module := NONE = cenv` by
    (simp[compileEnvTheory.compile_env_component_equality] >>
     qpat_assum `cenv.ce_module = NONE` (fn th => simp[th])) >>
  fs[immutable_decl_sep_mods_def, ALOOKUP_def, AllCaseEqs()]
QED

Theorem intcall_return_ghost_inv:
  !mods exps caller_src caller_tops src callee_tops ctx cenv cx H DF lo sa mut nr rtv rc rb sm t tn v ee Gc tc ir cs
   outs out d func tenv name es vv s0 es0 G0 tn0 args ret ss rr prev penv es1 G.
  (contract_inv mods exps ctx cenv cx /\
  module_body_inv mods caller_src caller_tops cenv cx) /\
  ALOOKUP mods src = SOME callee_tops /\
  dead_lo_ok H (DF H) lo cenv cx /\ local_ptrs_reserved cenv sa /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  intcall_entry_full_mods (DF,lo,d) H mods src callee_tops ctx func cenv cx tenv name es sa sm vv
    s0 es0 G0 tn0 (mut,nr,args,ret,ss,rr) prev penv rtv es1 t G tn /\
  intcall_callee_exit_full_mods mods (DF,lo) H func cenv cx mut nr rtv rc rb
    sa.cs_next_id sm.cs_next_id t tn (INL v) ee (Gc,tc) (IntRet ir cs) /\
  bind_outputs outs ir.iret_values
    (adopt_return_fmp ir (merge_callee_state t cs)) = SOME out /\
  (!x. MEM x outs ==> ~not_fresh_at sa x) ==>
  ghost_inv_at (DF H) lo d cenv cx (es1 with scopes := prev)
    (DRESTRICT G (COMPL (set outs)))
    (tc with t_var := DRESTRICT tn.t_var (COMPL (set outs))) out
Proof
  rpt gen_tac >> strip_tac >>
  drule_then strip_assume_tac intCallFrameTheory.invoke_return_frame >>
  drule_then assume_tac contract_inv_cenv_modules >>
  `cenv with ce_modules := mods = cenv` by
    simp[compileEnvTheory.compile_env_component_equality] >>
  `ghost_inv_at (DF H) lo d cenv cx (es1 with scopes := prev) G tn t /\
   stmt_state_rel H ctx func cenv cx (es1 with scopes := prev) t /\
   expr_sim_inv_mods mods cenv cx tenv (es1 with scopes := prev) /\
   (!n b sz aid off asz. local_region cenv prev t n b sz /\
     FLOOKUP t.vs_allocas aid = SOME (off,asz) /\
     sa.cs_next_id <= aid /\ aid < sm.cs_next_id ==>
     regions_disjoint b sz off asz)` by
    (qhdtm_assum `intcall_entry_full_mods`
       (strip_assume_tac o REWRITE_RULE [intcall_entry_full_mods_def]) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qhdtm_x_assum `intcall_entry_full_mods` kall_tac >>
  qhdtm_x_assum `intcall_callee_exit_full_mods` mp_tac >>
  simp[intcall_callee_exit_full_mods_def, bodyIntCallSeamsTheory.intcall_callee_exit_mods_def,
       exprSimDefsTheory.expr_exit_def] >> strip_tac >>
  simp[ghost_inv_at_def] >> rpt conj_tac
  >- suspend "locals"
  >- suspend "buffer"
  >- suspend "pc"
  >- suspend "storage"
  >- suspend "base"
  >> fs[ghost_inv_at_def, allocas_from_def] >> first_assum ACCEPT_TAC
QED

Resume intcall_return_ghost_inv[locals]:
  rpt gen_tac >> strip_tac >>
  rename1 `lookup_scopes nm prev = SOME entry` >>
  `not_fresh_at sa p` by
    (fs[loweringStateRelDefsTheory.local_ptrs_reserved_def] >>
     qpat_x_assum `!n1 n2 p sz1 sz2. _` drule >> simp[]) >>
  `~MEM p outs` by metis_tac[] >>
  `lookup_var p out = lookup_var p t` by metis_tac[] >>
  `ptr_covers G tn p t sz /\
   !w mem. lookup_var p t = SOME w /\
     mem_agree_outside tn.t_mem t.vs_memory mem ==>
     val_in_memory entry.type entry.value (w2n w) mem` by
    (fs[ghost_inv_at_def] >> metis_tac[]) >>
  conj_tac
  >- gvs[ptr_covers_def, op_taint_def, FLOOKUP_DRESTRICT] >>
  rpt strip_tac >>
  `local_region cenv prev t nm (w2n w) sz` by
    (simp[loweringStateRelDefsTheory.local_region_def] >> metis_tac[]) >>
  `w2n w + sz <= t.vs_alloca_next /\ type_memory_size entry.type <= sz /\
   val_wf entry.type entry.value` by
    (drule stmt_state_rel_local_ptrs_alloca >> strip_tac >>
     fs[loweringStateRelDefsTheory.local_ptrs_rel_def] >>
     qpat_x_assum `!n e p sz. _ ==> ?w. _` drule_all >>
     strip_tac >> gvs[]) >>
  `immutable_decl_sep_mods cenv cx prev t.vs_vars t.vs_allocas t.vs_alloca_next` by
    (rw[immutable_decl_sep_mods_def] >>
     `immutable_alloca_sep func (cenv with ce_module := src') cx
        (es1 with scopes := prev) t` by
       (irule stmt_state_rel_immutable_alloca_sep_source >>
        simp[] >> qexistsl [`H`, `ctx`] >> simp[]) >>
     fs[immutable_alloca_sep_def]) >>
  `!i. w2n w <= i /\ i < w2n w + sz ==> lo <= i` by
    (rpt strip_tac >> Cases_on `cenv.ce_is_ctor` >> gvs[dead_lo_ok_def] >>
     drule_all (ONCE_REWRITE_RULE [arithmeticTheory.ADD_COMM]
       intcall_local_immutable_prefix_disjoint_mods) >> simp[]) >>
  `!aid off asz. FLOOKUP t.vs_allocas aid = SOME (off,asz) /\
      sa.cs_next_id <= aid /\ aid < sm.cs_next_id ==>
      regions_disjoint (w2n w) sz off asz` by metis_tac[] >>
  `mem_bytes_at (w2n w) sz cs.vs_memory = mem_bytes_at (w2n w) sz t.vs_memory` by
    (Cases_on `sz = 0` >- simp[valueEncodingDefsTheory.mem_bytes_at_def] >>
     `cenv.ce_is_ctor ==> imm_len_mods mods <= w2n w` by
       (strip_tac >>
        qpat_assum `!i. w2n w <= i /\ _ ==> lo <= i`
          (qspec_then `w2n w` mp_tac) >> gvs[dead_lo_ok_def]) >>
     qpat_x_assum `!b sz. _ ==> mem_bytes_at b sz _ = _` irule >>
     simp[] >> rpt strip_tac >> metis_tac[]) >>
  `!i. w2n w <= i /\ i < w2n w + sz /\ i IN tc.t_mem ==> i IN tn.t_mem` by
    (rpt strip_tac >> qpat_x_assum `!i. lo <= i /\ _ ==> _` irule >>
     `lo <= i` by metis_tac[] >> `i < t.vs_alloca_next` by decide_tac >>
     simp[] >> rpt strip_tac >>
     `regions_disjoint (w2n w) sz off asz` by metis_tac[] >>
     fs[loweringStateRelDefsTheory.regions_disjoint_def] >> decide_tac) >>
  irule bodyPtrMakeArrayMemoryFrameTheory.robust_val_in_memory_shrinking_frame >>
  simp[] >> qexistsl [`tn.t_mem`, `tc.t_mem`, `t.vs_memory`, `cs.vs_memory`, `sz`] >>
  simp[] >> metis_tac[exprSimPropsTheory.val_footprint_le, arithmeticTheory.LESS_EQ_TRANS]
QED

Resume intcall_return_ghost_inv[buffer]:
  Cases_on `d` >- simp[return_buf_ptr_def] >>
  rename1 `return_buf_ptr (SOME pair) _ _ _ _` >> PairCases_on `pair` >>
  fs[ghost_inv_at_def, return_buf_ptr_def] >>
  `not_fresh_at sa x` by metis_tac[] >>
  `~MEM x outs` by metis_tac[] >>
  gvs[ptr_covers_def, op_taint_def, FLOOKUP_DRESTRICT]
QED

Resume intcall_return_ghost_inv[pc]:
  rpt strip_tac >>
  `not_fresh_at sa x` by metis_tac[] >>
  `~MEM x outs` by metis_tac[] >>
  fs[ghost_inv_at_def, op_taint_def, FLOOKUP_DRESTRICT]
QED

Resume intcall_return_ghost_inv[storage]:
  `t.vs_call_ctx.cc_address = cx.txn.target` by
    (drule stmt_state_rel_state_rel >>
     disch_then (mp_tac o MATCH_MP state_rel_call_ctx_rel) >>
     simp[loweringStateRelDefsTheory.call_ctx_rel_def]) >>
  `cs.vs_call_ctx.cc_address = cx.txn.target` by
    (drule state_rel_call_ctx_rel >>
     simp[loweringStateRelDefsTheory.call_ctx_rel_def]) >>
  fs[venomExecSemanticsTheory.bind_outputs_def] >>
  qspec_then `ZIP (outs,ir.iret_values)`
    (qspec_then `adopt_return_fmp ir (merge_callee_state t cs)` strip_assume_tac)
    intCallFrameTheory.foldl_update_var_frame >>
  gvs[venomExecSemanticsTheory.adopt_return_fmp_def,
      venomExecSemanticsTheory.merge_callee_state_def,
      stor_taint_ok_at_def]
QED

Resume intcall_return_ghost_inv[base]:
  rpt strip_tac >>
  `not_fresh_at sa x` by
    fs[loweringStateRelDefsTheory.local_ptrs_reserved_def] >>
  `~MEM x outs` by metis_tac[] >>
  gvs[ghost_inv_at_def, op_taint_def, FLOOKUP_DRESTRICT]
QED

Finalise intcall_return_ghost_inv

Theorem intcall_return_ghost_kept:
  !mods exps caller_src caller_tops src callee_tops ctx cenv cx H DF lo sa mut nr rtv rc rb sm t tn v ee Gc tc ir cs
   outs out d func tenv name es vv s0 es0 G0 tn0 args ret ss rr prev penv es1 G.
  (contract_inv mods exps ctx cenv cx /\
  module_body_inv mods caller_src caller_tops cenv cx) /\
  ALOOKUP mods src = SOME callee_tops /\
  dead_lo_ok H (DF H) lo cenv cx /\ local_ptrs_reserved cenv sa /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  intcall_entry_full_mods (DF,lo,d) H mods src callee_tops ctx func cenv cx tenv name es sa sm vv
    s0 es0 G0 tn0 (mut,nr,args,ret,ss,rr) prev penv rtv es1 t G tn /\
  intcall_callee_exit_full_mods mods (DF,lo) H func cenv cx mut nr rtv rc rb
    sa.cs_next_id sm.cs_next_id t tn (INL v) ee (Gc,tc) (IntRet ir cs) /\
  bind_outputs outs ir.iret_values
    (adopt_return_fmp ir (merge_callee_state t cs)) = SOME out /\
  (!x. MEM x outs ==> ~not_fresh_at sa x) ==>
  ghost_kept_at lo cenv es0 sa G0 tn0 s0
    (DRESTRICT G (COMPL (set outs)))
    (tc with t_var := DRESTRICT tn.t_var (COMPL (set outs)))
Proof
  rpt strip_tac >>
  drule_then assume_tac contract_inv_cenv_modules >>
  `lo = (if cenv.ce_is_ctor then imm_len_mods mods else 0)` by
    fs[dead_lo_ok_def] >>
  `ghost_kept_at lo cenv es0 sa G0 tn0 s0 G tn /\
   stmt_state_rel H ctx func cenv cx (es1 with scopes := prev) t /\
   expr_sim_inv_mods mods cenv cx tenv (es1 with scopes := prev)` by
    fs[intcall_entry_full_mods_def] >>
  `immutable_decl_sep_mods cenv cx prev t.vs_vars t.vs_allocas t.vs_alloca_next` by
    (rw[immutable_decl_sep_mods_def] >>
     `immutable_alloca_sep func (cenv with ce_module := src') cx
        (es1 with scopes := prev) t` by
       (drule placeMemoryProtectedFrameTheory.stmt_state_rel_immutable_alloca_sep_source >>
        disch_then (qspec_then `src'` mp_tac) >> simp[]) >>
     fs[immutable_alloca_sep_def]) >>
  `!i. lo <= i /\ i < t.vs_alloca_next /\ i IN tc.t_mem /\
       (!aid off asz. FLOOKUP t.vs_allocas aid = SOME (off,asz) /\
          sa.cs_next_id <= aid /\ aid < sm.cs_next_id ==> i < off \/ off + asz <= i) ==>
       i IN tn.t_mem` by
    (qhdtm_assum `intcall_callee_exit_full_mods`
       (mp_tac o SIMP_RULE (srw_ss()) [intcall_callee_exit_full_mods_def]) >>
     simp[arithmeticTheory.ADD_COMM] >> strip_tac >> first_assum ACCEPT_TAC) >>
  simp[ghost_kept_at_def] >> rpt conj_tac
  >- (rpt strip_tac >> `~MEM x outs` by metis_tac[] >>
      gvs[ghost_kept_at_def, op_taint_def, FLOOKUP_DRESTRICT])
  >- (rpt strip_tac >>
      `FLOOKUP t.vs_allocas aid = SOME (off,sz)` by
        (fs[intcall_entry_full_mods_def] >> metis_tac[]) >>
      `off + sz <= t.vs_alloca_next` by
        (drule stmt_state_rel_local_ptrs_alloca >> strip_tac >>
         fs[venomMemDefsTheory.alloca_inv_def, venomMemDefsTheory.alloca_next_valid_def] >>
         metis_tac[]) >>
      `lo <= i` by
        (Cases_on `cenv.ce_is_ctor` >> simp[] >>
         drule_all intcall_alloca_immutable_prefix_disjoint_mods >> simp[]) >>
      `i IN tn.t_mem` by
        (qpat_x_assum `!j. lo <= j /\ _ ==> j IN tn.t_mem` irule >> simp[] >>
         rpt strip_tac >>
         drule stmt_state_rel_local_ptrs_alloca >> strip_tac >>
         fs[venomMemDefsTheory.alloca_inv_def,
            venomMemDefsTheory.allocas_non_overlapping_def,
            venomMemDefsTheory.regions_disjoint_def] >>
         `aid <> aid'` by decide_tac >>
         first_x_assum drule_all >> decide_tac) >>
      fs[ghost_kept_at_def] >> metis_tac[]) >>
  rpt strip_tac >>
  `local_region cenv prev t n b sz` by
    (irule exprSimPropsTheory.local_region_frame_fwd >>
     qexistsl [`s0`, `sa`, `es0.scopes`] >>
     fs[intcall_entry_full_mods_def, loweringPostsTheory.locals_kept_def]) >>
  `b + sz <= t.vs_alloca_next` by
    (drule stmt_state_rel_local_ptrs_alloca >> strip_tac >>
     fs[loweringStateRelDefsTheory.local_region_def,
        loweringStateRelDefsTheory.local_ptrs_rel_def] >>
     qpat_x_assum `!n e p sz. _ ==> ?w. _` drule_all >> strip_tac >> gvs[]) >>
  `lo <= i` by
    (Cases_on `cenv.ce_is_ctor` >> simp[] >>
     drule_all intcall_local_immutable_prefix_disjoint_mods >> simp[]) >>
  `i IN tn.t_mem` by
    (qpat_x_assum `!j. lo <= j /\ _ ==> j IN tn.t_mem` irule >> simp[] >>
     rpt strip_tac >>
     `regions_disjoint b sz off asz` by
       (fs[intcall_entry_full_mods_def] >> metis_tac[]) >>
     fs[loweringStateRelDefsTheory.regions_disjoint_def] >> decide_tac) >>
  fs[ghost_kept_at_def] >> metis_tac[]
QED

Theorem intcall_return_stmt_state_rel:
  !mods exps caller_src caller_tops src callee_tops ctx cenv cx H DF lo sa mut nr rtv rc rb sm t tn v ee Gc tc ir cs
   outs returned out d func tenv name es vv s0 es0 G0 tn0 args ret ss rr prev penv es1 G
   fuel callee argv setup obs inst.
  (contract_inv mods exps ctx cenv cx /\
  module_body_inv mods caller_src caller_tops cenv cx) /\
  ALOOKUP mods src = SOME callee_tops /\
  dead_lo_ok H (DF H) lo cenv cx /\ local_ptrs_reserved cenv sa /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  intcall_entry_full_mods (DF,lo,d) H mods src callee_tops ctx func cenv cx tenv name es sa sm vv
    s0 es0 G0 tn0 (mut,nr,args,ret,ss,rr) prev penv rtv es1 t G tn /\
  intcall_callee_exit_full_mods mods (DF,lo) H func cenv cx mut nr rtv rc rb
    sa.cs_next_id sm.cs_next_id t tn (INL v) ee (Gc,tc) (IntRet ir cs) /\
  unlock_if_nr cx nr (is_view_mut mut) ee = (INL (),out) /\
  intcall_callee_src_at cx src name mut nr ss (es1 with gas_obs := obs) = (INL v,ee) /\
  setup_callee callee argv t = SOME setup /\
  run_blocks fuel ctx callee setup = IntRet ir cs /\
  step_inst fuel ctx inst t = OK returned /\
  bind_outputs outs ir.iret_values
    (adopt_return_fmp ir (merge_callee_state t cs)) = SOME returned /\
  (!x. MEM x outs ==> ~not_fresh_at sa x) ==>
  stmt_state_rel H ctx func cenv cx (out with scopes := prev) returned
Proof
  rpt strip_tac >>
  `stmt_state_rel H ctx func cenv cx (es1 with scopes := prev) t` by
    fs[intcall_entry_full_mods_def] >>
  `state_rel H func cenv cx (out with scopes := []) cs /\
   ir.iret_adopt_fmp = NONE` by
    (fs[intcall_callee_exit_full_mods_def, bodyIntCallSeamsTheory.intcall_callee_exit_mods_def,
        exprSimDefsTheory.expr_exit_def] >> gvs[]) >>
  drule_then strip_assume_tac intCallFrameTheory.invoke_return_frame >>
  qspecl_then [`ZIP (outs, ir.iret_values)`,
    `adopt_return_fmp ir (merge_callee_state t cs)`]
    strip_assume_tac foldl_update_var_frame >>
  `returned = (adopt_return_fmp ir (merge_callee_state t cs)) with vs_vars := vars` by
    (fs[venomExecSemanticsTheory.bind_outputs_def] >> metis_tac[]) >>
  pop_assum $ mk_asm "returned_fields" >>
  `!x. not_fresh_at sa x ==> lookup_var x returned = lookup_var x t` by metis_tac[] >>
  `immutable_alloca_sep func cenv cx (out with scopes := prev) returned /\
   (!src ts. ALOOKUP cenv.ce_modules src = SOME ts ==>
     immutable_alloca_sep func (cenv with ce_module := src) cx
       (out with scopes := prev) returned)` by suspend "separation" >>
  `local_ptrs_rel func cenv prev returned` by suspend "locals" >>
  `state_rel H func cenv cx (out with scopes := prev) returned` by suspend "state" >>
  `immutable_base_zero cenv returned` by suspend "base" >>
  `returned.vs_fmp = t.vs_fmp /\ returned.vs_initial_fmp = t.vs_initial_fmp` by
    (asm "returned_fields" (fn th =>
       simp[th, venomExecSemanticsTheory.adopt_return_fmp_def,
            venomExecSemanticsTheory.merge_callee_state_def])) >>
  drule_then assume_tac step_inst_memory_length >>
  irule stmt_state_rel_allocas_frame >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl [`es1 with scopes := prev`, `t`] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  simp[NoAsms] >> metis_tac[]
QED

Resume intcall_return_stmt_state_rel[separation]:
  drule_all_then assume_tac intcall_return_immutable_metadata >>
  `immutable_metadata_frame (es1 with scopes := prev) (out with scopes := prev)` by
    (qpat_x_assum `immutable_metadata_frame _ _` mp_tac >>
     simp_tac (srw_ss()) [immutable_metadata_frame_def] >>
     strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `!id b sz. local_region cenv prev returned id b sz ==>
             local_region cenv prev t id b sz` by
    (simp[loweringStateRelDefsTheory.local_region_def] >> rpt strip_tac >>
     `not_fresh_at sa p` by
       (fs[loweringStateRelDefsTheory.local_ptrs_reserved_def] >> metis_tac[]) >>
     metis_tac[]) >>
  conj_tac
  >- (irule immutable_alloca_sep_metadata_fields >>
      qexistsl [`es1 with scopes := prev`, `t`] >>
      drule_then assume_tac return_stmt_immutable_sep >> simp[]) >>
  rpt strip_tac >>
  irule immutable_alloca_sep_metadata_fields >>
  qexistsl [`es1 with scopes := prev`, `t`] >>
  fs[loweringStateRelDefsTheory.local_region_def] >>
  irule stmt_state_rel_immutable_alloca_sep_source >> simp[] >> metis_tac[]
QED

Resume intcall_return_stmt_state_rel[locals]:
  `local_ptrs_rel func cenv prev t` by
    (drule_then strip_assume_tac stmt_state_rel_local_ptrs_alloca >> fs[]) >>
  irule invoke_return_local_ptrs_rel >>
  goal_assum (drule_at Any) >>
  goal_assum (drule_at Any) >>
  reverse conj_tac
  >- (simp[EVERY_MEM] >> metis_tac[fresh_not_local_ptr]) >>
  rpt strip_tac >>
  rename1 `local_region cenv prev t id b sz` >>
  Cases_on `sz = 0` >- gvs[valueEncodingDefsTheory.mem_bytes_at_def] >>
  `b + sz <= t.vs_alloca_next` by
    (`local_region cenv (es1 with scopes := prev).scopes t id b sz` by simp[] >>
     drule_all body_local_region_frontier >> simp[]) >>
  `cenv.ce_is_ctor ==> imm_len_mods mods <= b` by
    (strip_tac >>
     `expr_sim_inv_mods mods cenv cx tenv (es1 with scopes := prev)` by
       fs[intcall_entry_full_mods_def] >>
     drule_then (assume_tac o SIMP_RULE (srw_ss()) []) intcall_return_decl_sep_mods >>
     irule intcall_local_immutable_prefix_disjoint_mods >>
     rpt (goal_assum (drule_at Any)) >> decide_tac) >>
  qhdtm_assum `intcall_callee_exit_full_mods`
    (strip_assume_tac o SIMP_RULE (srw_ss())
      [intcall_callee_exit_full_mods_def, bodyIntCallSeamsTheory.intcall_callee_exit_mods_def,
       exprSimDefsTheory.expr_exit_def]) >>
  sym_tac >> first_x_assum irule >> simp[] >> rpt strip_tac >>
  fs[intcall_entry_full_mods_def] >> metis_tac[]
QED

Resume intcall_return_stmt_state_rel[state]:
  `cs.vs_call_ctx = t.vs_call_ctx /\ cs.vs_tx_ctx = t.vs_tx_ctx /\
   cs.vs_block_ctx = t.vs_block_ctx /\ cs.vs_code = t.vs_code /\
   cs.vs_data_section = t.vs_data_section` by
    (drule_then strip_assume_tac run_blocks_intret_fields >>
     drule_then assume_tac run_blocks_intret_data_section >>
     gvs[venomExecSemanticsTheory.setup_callee_def, AllCaseEqs()]) >>
  irule state_rel_frame >>
  conj_tac >- (simp_tac (srw_ss()) [] >> first_assum ACCEPT_TAC) >>
  qexistsl [`out with scopes := []`, `cs`] >>
  asm "returned_fields" (fn th =>
    simp[th, venomExecSemanticsTheory.adopt_return_fmp_def,
         venomExecSemanticsTheory.merge_callee_state_def]) >>
  qx_gen_tac `owner` >> disch_tac >>
  `immutables_rel cenv cx.txn.target owner cenv.ce_is_ctor (out with scopes := []) cs` by
    (qpat_assum `state_rel H func cenv cx (out with scopes := []) cs`
       (mp_tac o REWRITE_RULE [loweringStateRelDefsTheory.state_rel_def]) >>
     metis_tac[optionTheory.IS_SOME_EXISTS]) >>
  qpat_x_assum `immutables_rel _ _ owner _ _ _` mp_tac >>
  simp[loweringStateRelDefsTheory.immutables_rel_def]
QED

Resume intcall_return_stmt_state_rel[base]:
  irule immutable_base_zero_frame >> qexists `t` >>
  `immutable_base_zero cenv t` by
    (drule stmt_state_rel_immutable_base_zero >> simp[]) >>
  `returned.vs_labels = t.vs_labels` by
    (asm "returned_fields" (fn th =>
       simp[th, venomExecSemanticsTheory.adopt_return_fmp_def,
            venomExecSemanticsTheory.merge_callee_state_def])) >>
  simp[] >>
  fs[loweringStateRelDefsTheory.local_ptrs_reserved_def] >> metis_tac[]
QED

Finalise intcall_return_stmt_state_rel
