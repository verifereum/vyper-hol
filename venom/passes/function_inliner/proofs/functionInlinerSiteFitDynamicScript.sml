Theory functionInlinerSiteFitDynamic
Ancestors
  functionInlinerSiteFitStatic functionInlinerSiteGuard functionInlinerSiteRun
  functionInlinerSiteShape functionInlinerSiteStep functionInlinerSiteRel
  functionInlinerContract frameRawProjection contextRawReachable ctxLookupAgree
  ctxLookupAgreeHelpers allocaFrontierBound
  o1PassContract o1LowerDloadOccurrence o1LowerDloadJointScalar
  frameRelocationGuardedValues ptrDiscipline pointerConfinedDefs memLocDefs
  unitShapeDefs unitTransformDefs venomWf venomInst venomExecSemantics words list

(* Reachable-context shape applies at any finite source prefix, without a
   memory invariant for source prefixes that have not yet been replayed. *)

Theorem inl_fit_dalloca_scalar:
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  taint_ok fn tn i s /\ active_inst fn i s /\ opaque_use_ok fn /\
  i.inst_opcode = DALLOCA /\ i.inst_operands = [op] ==>
  op_prov G op = NONE /\ op_prov H op = NONE /\ op_taint tn op = {} /\
  (!v. op = Var v ==> ~retpc_var fn v)
Proof
  strip_tac >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G` by
    fs[occurrence_annotation_ok_def] >>
  `op_prov G op = NONE /\ op_prov H op = NONE` by
    (drule inl_scalar_operand_provenance >>
     disch_then (qspec_then `op` mp_tac) >>
     simp[is_pointer_preserving_op_def, mem_read_ops_def, mem_write_ops_def] >>
     metis_tac[]) >>
  `op_taint tn op = {}` by
    (qpat_assum `taint_ok fn tn i s`
       (qspec_then `op` mp_tac o CONJUNCT1 o PURE_REWRITE_RULE [taint_ok_def]) >>
     simp[]) >>
  simp[] >> gen_tac >> disch_tac >> irule ld_active_operand_non_retpc >>
  conj_tac >- simp[] >>
  qexistsl_tac [`i`, `s`] >> gvs[retpc_use_ok_def]
QED

Theorem inl_fit_raw_reachable_member:
  !vs C fn i s. raw_reachable vs C fn i s ==>
    ctx_wf C ==> MEM fn (reachable_ctx C).ctx_functions
Proof
  ho_match_mp_tac raw_reachable_ind >> rpt conj_tac >> rpt gen_tac
  >- (rpt strip_tac >> simp[reachable_ctx_def, MEM_FILTER] >>
      metis_tac[lookup_function_MEM, lookup_function_selected_name,
                fcg_analyze_entry_reachable])
  >- simp[]
  >- simp[] >>
  rpt strip_tac >>
  rename1 `decode_invoke call_inst = SOME (nm,ops)` >>
  rename1 `lookup_function nm C.ctx_functions = SOME callee` >>
  rename1 `active_inst caller call_inst _` >>
  `call_inst.inst_operands = Label nm::ops` by fs[decode_invoke_def, AllCaseEqs()] >>
  `callee.fn_name = nm /\ MEM callee C.ctx_functions` by
    metis_tac[lookup_function_MEM, lookup_function_selected_name] >>
  `MEM nm (ctx_fn_names C)` by (simp[ctx_fn_names_def, MEM_MAP] >> metis_tac[]) >>
  `MEM call_inst (fn_insts caller)` by metis_tac[active_inst_mem_fn_insts] >>
  `MEM caller (reachable_ctx C).ctx_functions` by simp[] >>
  drule_all reachable_ctx_call_target >> simp[reachable_ctx_def, MEM_FILTER]
QED

Theorem inl_fit_raw_opaque:
  raw_reachable vs C fn i s /\ inliner_shape_ok C ==> opaque_use_ok fn
Proof
  strip_tac >>
  `ctx_wf C` by
    (qpat_x_assum `inliner_shape_ok C` mp_tac >>
     simp[inliner_shape_ok_def, o1_ctx_shape_def, LET_THM, ctx_wf_def,
          ctx_distinct_fn_names_def, ctx_has_entry_def, ctx_fn_names_def,
          reachable_ctx_def, MEM_MAP, MEM_FILTER, PULL_EXISTS] >> metis_tac[]) >>
  drule_all inl_fit_raw_reachable_member >> strip_tac >>
  fs[inliner_shape_ok_def, LET_THM, EVERY_MEM] >> metis_tac[]
QED

Theorem inl_fit_dynamic_size:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_guarded_access lo C vs /\ guarded_frame_reachable vs C stk PG G tn fn i s /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  i.inst_opcode = DALLOCA /\ i.inst_operands = [op] /\ eval_operand op s = SOME sz ==>
  raw_reachable vs C' a.ia_fn a.ia_inst a.ia_state /\
  active_inst a.ia_fn a.ia_inst a.ia_state /\ a.ia_inst.inst_opcode = DALLOCA /\
  a.ia_inst.inst_operands = [inl_map_operand f.if_var op] /\
  eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME sz /\
  w2n s.vs_fmp <= w2n a.ia_state.vs_fmp
Proof
  strip_tac >>
  `~MEM i.inst_opcode [JMP; JNZ; PHI; INVOKE; RET; RETFMP] /\
   ~is_param_opcode i.inst_opcode` by simp[is_param_opcode_def] >>
  drule_all inl_fit_boundary_value_inst >> strip_tac >>
  `active_inst a.ia_fn a.ia_inst a.ia_state` by metis_tac[raw_reachable_active] >>
  qhdtm_x_assum `inl_site_boundary`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  `EVERY wf_function C.ctx_functions` by fs[inliner_shape_ok_def, LET_THM] >>
  `raw_reachable vs C fn i s` by
    metis_tac[occ_frame_reachable_projection, frameRawProjectionTheory.frame_reachable_raw] >>
  `active_inst fn i s` by metis_tac[raw_reachable_active] >>
  drule_all inl_fit_raw_opaque >> strip_tac >>
  `taint_ok fn tn i s` by (fs[inliner_guarded_access_def] >> metis_tac[]) >>
  drule_all inl_fit_dalloca_scalar >> strip_tac >>
  `inl_vars_agree sites dyn f a.ia_state /\
   f.if_state.vs_labels = a.ia_state.vs_labels /\
   w2n f.if_state.vs_fmp <= w2n a.ia_state.vs_fmp` by fs[inl_R_def, LET_THM] >>
  `w2n s.vs_fmp <= w2n a.ia_state.vs_fmp` by metis_tac[] >>
  fs[inl_operands_mapped_def] >>
  `eval_operand op f.if_state = SOME sz` by simp[] >>
  `!v. op = Var v ==> ~retpc_var f.if_fn v` by simp[] >>
  drule_all inl_eval_operand >> disch_then (qspec_then `tn` strip_assume_tac) >>
  `op_taint (tn with t_var := f.if_tvar) op = {}` by
    fs[op_taint_def] >>
  `inl_map_operand f.if_var op = (case op of Var v => Var (f.if_var v) | _ => op)` by
    (Cases_on `op` >> simp[inl_map_operand_def]) >>
  gvs[inl_value_agree_def] >> metis_tac[word_agree_except_empty]
QED

