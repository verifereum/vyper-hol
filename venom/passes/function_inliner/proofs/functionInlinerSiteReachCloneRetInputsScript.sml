Theory functionInlinerSiteReachCloneRetInputs
Ancestors
  functionInlinerSiteReachCalls functionInlinerSiteReachSync
  functionInlinerSiteRun functionInlinerDefs functionInlinerContract
  functionInlinerSiteGuard o1PassContract o1LowerDloadOccurrence
  ptrDiscipline venomState venomInst finite_map pred_set list

(* Clean user results, unlike the final return-PC operand, survive cloning
   as ordinary values. Their occurrence tags and target ghosts are empty. *)
Theorem inl_reach_clone_ret_clean:
  inliner_shape_ok C /\ o1_run_state_ok vs /\ inliner_guarded_access lo C vs /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\ MEM s.rc_fn (reachable_ctx C).ctx_functions /\
  inl_reach_aligned vs C C' lo D site s t w /\ w.rw_coframes = [g] /\
  s.rc_inst.inst_opcode = RET /\ s.rc_inst.inst_operands = ops ++ [pc] ==>
  (!v. MEM (Var v) ops ==>
    ~retpc_var w.rw_frame.if_fn v /\ FLOOKUP w.rw_frame.if_occ v = NONE /\
    FLOOKUP w.rw_frame.if_prov v = NONE /\
    op_taint (entry_taint with t_var := w.rw_frame.if_tvar) (Var v) = {}) /\
  (!a. MEM a (MAP (clone_operand site.site_prefix labs) ops) ==>
    op_prov t.rc_prov a = NONE /\ op_taint t.rc_taint a = {})
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `!op. MEM op ops ==> op_prov s.rc_prov op = NONE /\ op_taint s.rc_taint op = {} /\
    (!v. op = Var v ==> ~retpc_var s.rc_fn v)` by
    (rpt strip_tac >> drule_all inl_reach_return_clean >> simp[]) >>
  `inl_reach_active s /\ inl_reach_guarded vs C s` by fs[inl_reach_aligned_def] >>
  `!op. MEM op ops ==> IS_SOME (eval_operand op s.rc_state)` by
    (rpt strip_tac >> irule inl_reach_return_operand_defined >> simp[] >>
     qexistsl_tac [`C`,`vs`] >> fs[inl_reach_aligned_def]) >>
  `!v id. FLOOKUP w.rw_occ v = SOME id ==> IS_SOME (FLOOKUP s.rc_prov v)` by
    (fs[inl_reach_aligned_def, occurrence_annotation_ok_def, occurrence_env_ok_def] >>
     metis_tac[optionTheory.IS_SOME_EXISTS]) >>
  fs[inl_reach_aligned_def, inl_site_boundary_def, inl_site_frame_position_def] >>
  conj_asm1_tac >-
    (gen_tac >> disch_tac >>
     qpat_assum `!a. MEM a ops ==> op_prov _ a = NONE /\ _`
       (drule_then strip_assume_tac) >> fs[op_prov_def, op_taint_def] >>
     Cases_on `FLOOKUP w.rw_occ v` >> simp[] >>
     qpat_x_assum `!x id. FLOOKUP w.rw_occ x = SOME id ==> _` drule >> simp[]) >>
  simp[MEM_MAP, PULL_EXISTS] >> Cases >> simp[clone_operand_def, op_prov_def, op_taint_def]
  >- (disch_tac >> rename1 `MEM (Var v) ops` >>
      `v IN FDOM s.rc_state.vs_vars` by
        (qpat_x_assum `!a. MEM a ops ==> IS_SOME (eval_operand _ _)`
           (qspec_then `Var v` mp_tac) >> simp[eval_operand_def, lookup_var_def, FLOOKUP_DEF]) >>
      qpat_assum `!v. MEM (Var v) ops ==> _` (drule_then strip_assume_tac) >>
      qpat_x_assum `inl_reach_frame_ghost _ _ w.rw_frame _ _`
        (mp_tac o Q.SPEC `v` o REWRITE_RULE [inl_reach_frame_ghost_def]) >>
      fs[inl_reach_prov_def, op_taint_def]) >>
  Cases_on `MEM s' labs` >> simp[]
QED
