Theory functionInlinerSiteFitDynamic
Ancestors
  functionInlinerSiteFitStatic functionInlinerSiteGuard functionInlinerSiteRun
  functionInlinerSiteShape functionInlinerSiteStep functionInlinerSiteRel
  functionInlinerContract frameRawProjection contextRawReachable ctxLookupAgree
  ctxLookupAgreeHelpers allocaFrontierBound
  o1PassContract o1LowerDloadOccurrence o1LowerDloadJointScalar
  frameRelocationCleanOperands frameRelocationGuardedValues ptrDiscipline pointerConfinedDefs memLocDefs
  unitShapeDefs unitTransformDefs venomWf venomInst venomExecSemantics words list

(* Reachable-context shape applies at any finite source prefix, without a
   memory invariant for source prefixes that have not yet been replayed. *)
Theorem inl_fit_reachable_fn_shape:
  inliner_shape_ok C /\ raw_reachable vs C fn i s ==>
  o1_fn_shape (reachable_ctx C) fn /\ opaque_use_ok fn /\
  canonical_param_prefix fn /\ retpc_shape_ok fn /\
  EVERY (\j.
    (j.inst_opcode = PHI ==>
     EVERY (\op. !l. op = Label l ==> MEM l (fn_labels fn)) j.inst_operands) /\
    (j.inst_opcode = INVOKE ==> ALL_DISTINCT j.inst_outputs)) (fn_insts fn)
Proof
  strip_tac >>
  `ctx_wf C` by metis_tac[inliner_shape_ctx_wf] >>
  drule_all raw_prefix_in_reachable_ctx >> strip_tac >>
  fs[inliner_shape_ok_def, o1_ctx_shape_def, LET_THM, EVERY_MEM] >>
  rpt conj_tac >> rpt strip_tac >> metis_tac[]
QED

Theorem inl_fit_ordinary_scalar_operand:
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  taint_ok fn tn i s /\ opaque_use_ok fn /\ active_inst fn i s /\
  MEM op i.inst_operands /\
  ~MEM i.inst_opcode [INVOKE;LT;GT;EQ;ASSIGN;PHI;RET;RETFMP;DRET] /\
  ~is_pointer_preserving_op i.inst_opcode /\
  (FILTER ($= op) i.inst_operands = [op] ==>
   !ops. mem_read_ops i = SOME ops \/ mem_write_ops i = SOME ops ==> ops.iao_ofst <> op) /\
  ~MEM i.inst_opcode [MUL;SHL;SHR;SAR;MSTORE;SSTORE;TSTORE;ISTORE] ==>
  op_prov G op = NONE /\ op_prov H op = NONE /\ op_taint tn op = {} /\
  (!v. op = Var v ==> ~retpc_var fn v)
Proof
  strip_tac >>
  `op_prov G op = NONE /\ op_prov H op = NONE` by
    (drule inl_annotated_scalar_operand_provenance >> disch_then (qspec_then `op` mp_tac) >>
     impl_tac >- (fs[] >> metis_tac[]) >> simp[]) >>
  `~MEM i.inst_opcode [ASSIGN;MUL;SHL;SHR;SAR;MSTORE;SSTORE;TSTORE;ISTORE]` by fs[MEM] >>
  drule_all taint_ok_operand_exclusion >> strip_tac >>
  simp[] >> gen_tac >> disch_tac >> irule ld_active_operand_non_retpc >>
  simp[] >> qexistsl_tac [`i`,`s`] >> fs[retpc_use_ok_def]
QED

Theorem inl_fit_branch_alloc_operand_clean:
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  taint_ok fn tn i s /\ active_inst fn i s /\ opaque_use_ok fn /\
  MEM i.inst_opcode [JNZ;DALLOCA] /\ MEM op i.inst_operands ==>
  op_prov G op = NONE /\ op_prov H op = NONE /\ op_taint tn op = {} /\
  (!v. op = Var v ==> ~retpc_var fn v)
Proof
  strip_tac >> drule inl_fit_ordinary_scalar_operand >> disch_then irule >>
  fs[MEM] >> simp[is_pointer_preserving_op_def, mem_read_ops_def, mem_write_ops_def] >>
  metis_tac[]
QED

Theorem inl_fit_branch_alloc_operand_eval:
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  taint_ok fn tn i s /\ active_inst fn i s /\ opaque_use_ok fn /\
  MEM i.inst_opcode [JNZ;DALLOCA] /\ MEM op i.inst_operands /\ eval_operand op s = SOME x /\
  f.if_state = s /\ f.if_fn = fn /\ f.if_occ = H /\ f.if_prov = G /\ f.if_tvar = tn.t_var /\
  inl_vars_agree sites dyn f t /\ s.vs_labels = t.vs_labels ==>
  eval_operand (inl_map_operand f.if_var op) t = SOME x
Proof
  strip_tac >>
  drule_all inl_fit_branch_alloc_operand_clean >> strip_tac >>
  `eval_operand op f.if_state = SOME x /\ f.if_state.vs_labels = t.vs_labels /\
   (!v. op = Var v ==> ~retpc_var f.if_fn v)` by simp[] >>
  drule_all inl_eval_mapped_operand_vars >> strip_tac >>
  gvs[inl_value_agree_def, word_agree_except_empty]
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
   ~is_param_opcode i.inst_opcode` by (irule inl_allocation_value_opcode >> simp[]) >>
  drule_all inl_fit_boundary_value_inst >> strip_tac >>
  `active_inst a.ia_fn a.ia_inst a.ia_state` by metis_tac[raw_reachable_active] >>
  qhdtm_x_assum `inl_site_boundary`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions] >>
  `raw_reachable vs C fn i s` by
    metis_tac[occ_frame_reachable_projection, frameRawProjectionTheory.frame_reachable_raw] >>
  `active_inst fn i s` by metis_tac[raw_reachable_active] >>
  `opaque_use_ok fn` by (drule_all inl_fit_reachable_fn_shape >> simp[]) >>
  `taint_ok fn tn i s` by
    (`frame_reachable vs C stk PG G tn fn i s` by
       metis_tac[guarded_frame_reachable_plain] >>
     drule decodeStopReachTheory.frame_reachable_while_not_decode_stop >>
     simp[decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def] >>
     strip_tac >> metis_tac[inliner_guarded_frame_access]) >>
  `MEM i.inst_opcode [JNZ;DALLOCA] /\ MEM op i.inst_operands` by simp[] >>
  `inl_vars_agree sites dyn f a.ia_state /\ s.vs_labels = a.ia_state.vs_labels` by
    (drule inl_R_vars_labels >> simp[]) >>
  `w2n f.if_state.vs_fmp <= w2n a.ia_state.vs_fmp` by
    fs[inl_R_def, LET_THM] >>
  `eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME sz` by
    (irule inl_fit_branch_alloc_operand_eval >>
     conj_tac >- (qexistsl_tac [`dyn`,`sites`] >> simp[]) >>
     qexistsl_tac [`B`,`C`,`G`,`H`,`HP`,`PG`,`U`,`fn`,`i`,`n`,`owner`,`s`,`stk`,`tn`,`vs`] >>
     asm_rewrite_tac[] >> qexists_tac `P` >> simp[]) >>
  fs[inl_operands_mapped_def] >> metis_tac[]
QED

Theorem inl_fit_dynamic_pending:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_guarded_access lo C vs /\ guarded_frame_reachable vs C stk PG G tn fn i s /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  inlined_dallocas_fit vs C' ==> dalloca_no_wrap i s
Proof
  strip_tac >> simp[dalloca_no_wrap_def] >> rpt strip_tac >>
  drule_all inl_fit_dynamic_size >> strip_tac >>
  qpat_x_assum `inlined_dallocas_fit _ _`
    (drule_then mp_tac o REWRITE_RULE [inlined_dallocas_fit_def]) >>
  simp[dalloca_no_wrap_def] >> strip_tac >>
  decide_tac
QED
