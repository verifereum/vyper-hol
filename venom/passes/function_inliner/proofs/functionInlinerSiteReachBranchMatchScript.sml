Theory functionInlinerSiteReachBranchMatch
Ancestors
  functionInlinerSiteReachBranch functionInlinerSiteReachSync
  functionInlinerSiteRun functionInlinerSiteStep functionInlinerSiteRel
  functionInlinerSiteGuard functionInlinerSiteLayout functionInlinerDefs
  functionInlinerSiteFitDynamic functionInlinerContract
  o1LowerDloadOccurrence o1LowerDloadJointScalar lowerDloadSafetyValues
  o1ContractSimplifyCfgSrcFrame simplifyCfgFramePrefixes simplifyCfgMergeSemantics cfgNormSupplySim
  simplifyCfgAvailability simplifyCfgStruct
  frameRawProjection contextRawReachable lowerDloadPtrRawReachable
  o1PassContract lowerDloadNormalJump ptrDiscipline stackPlanTypes
  pointerConfinedDefs memLocDefs frameRelocationGuardedValues
  unitShapeDefs unitTransformDefs venomWf venomInst venomState venomExecSemantics
  venomExecProofs list option string combin arithmetic

(* Every label of a retained terminator is a CFG successor, not a
   context label. In particular both arms of a JNZ get the clone prefix. *)
Theorem retained_branch_labels[local]:
  wf_function fn /\ lookup_block l fn.fn_blocks = SOME bb /\
  get_instruction bb k = SOME i /\ is_terminator i.inst_opcode /\
  MEM (Label a) i.inst_operands ==> MEM a (fn_labels fn)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions` by
    (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[lookup_block_MEM, EL_MEM]) >>
  `i = LAST bb.bb_instructions` by
    metis_tac[wf_function_def, bb_well_formed_terminator_last] >>
  rpt strip_tac >>
  `MEM a (bb_succs bb)` suffices_by metis_tac[wf_function_def, fn_succs_closed_def] >>
  `bb.bb_instructions <> []` by (Cases_on `bb.bb_instructions` >> fs[]) >>
  simp[bb_succs_def, list_CASES, MEM_nub] >>
  Cases_on `bb.bb_instructions` >>
  gvs[bb_succs_def, MEM_nub, get_successors_def, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
  metis_tac[get_label_def, option_CLAUSES]
QED

Theorem retained_branch_fields[local]:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f fs a /\
  wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
  active_inst a.ia_fn j a.ia_state /\ i.inst_opcode <> PHI /\
  is_terminator j.inst_opcode /\
  ~(fs = [] /\ f.if_fn = site.site_caller /\
    f.if_state.vs_current_bb = site.site_block.bb_label /\
    f.if_state.vs_inst_idx = site.site_index) /\
  (fs <> [] ==> ~is_param_opcode i.inst_opcode /\
                 i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP) ==>
  j.inst_opcode = i.inst_opcode /\
  j.inst_operands = MAP (\op. case op of Var v => Var (f.if_var v)
                            | Label l => Label (f.if_var l) | Lit x => Lit x)
                        i.inst_operands
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `wf_function site.site_target` by fs[inl_site_layout_def, LET_THM] >>
  `?bb. lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME bb /\
        get_instruction bb f.if_state.vs_inst_idx = SOME i` by
    metis_tac[wf_function_def, active_inst_block_lookup] >>
  `(\op. case op of Var v => Var (I v) | Label l => Label (I l) | Lit x => Lit x) = I` by
    (simp[FUN_EQ_THM] >> Cases >> simp[]) >>
  Cases_on `fs`
  >- (fs[inl_site_frame_position_def] >> Cases_on `f.if_fn = site.site_caller`
      >- (gvs[] >>
          `?tb. lookup_block a.ia_state.vs_current_bb site.site_target.fn_blocks = SOME tb /\
                get_instruction tb a.ia_state.vs_inst_idx = SOME i` by
            (fs[inl_caller_pc_def, LET_THM] >>
             drule_all inl_site_layout_caller_inst >> simp[LET_THM]) >>
          `j = i` by metis_tac[active_inst_block_lookup, wf_function_def, option_CLAUSES] >>
          simp[MAP_ID]) >>
      gvs[] >>
      `j = i` by metis_tac[active_inst_block_lookup, wf_function_def, option_CLAUSES] >>
      simp[MAP_ID]) >>
  gvs[inl_site_frame_position_def, inl_clone_pc_def] >>
  drule_all inl_site_layout_clone_inst >>
  disch_then (qx_choose_then `tb` (qx_choose_then `k` strip_assume_tac)) >>
  `k = j` by metis_tac[active_inst_block_lookup, wf_function_def, option_CLAUSES] >>
  gvs[inline_inst_fields_def, clone_instruction_def] >>
  `!nm. MEM (Label nm) i.inst_operands ==> MEM nm (fn_labels site.site_callee)` by
    metis_tac[retained_branch_labels] >>
  irule MAP_CONG >> simp[] >> Cases >> simp[clone_operand_def]
QED

Theorem retained_branch_decode[local]:
  j.inst_opcode = i.inst_opcode /\ is_terminator j.inst_opcode /\
  inst_wf i /\ label_positions_ok i /\ step_inst fuel C j t = OK tp /\
  j.inst_operands = MAP (\op. case op of Var v => Var (ren v)
                          | Label l => Label (ren l) | Lit x => Lit x) i.inst_operands /\
  (i.inst_opcode = JNZ ==> !op x. MEM op i.inst_operands /\ ~is_label_operand op /\
          eval_operand (inl_map_operand ren op) t = SOME x ==> eval_operand op s = SOME x) ==>
  MEM i.inst_opcode [JMP; JNZ] /\ inl_reach_branch_match ren i j s t
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `MEM j.inst_opcode [JMP; JNZ; DJMP]` by metis_tac[ld_successful_terminator_branch] >>
  `i.inst_opcode = JMP \/ i.inst_opcode = JNZ` by
    (Cases_on `j.inst_opcode = DJMP`
     >- (`label_positions_ok j` by
           (gvs[label_positions_ok_def, EVERY_MAP, EVERY_MEM] >>
            rpt strip_tac >> gvs[MEM_MAP, PULL_EXISTS] >>
            rename1 `MEM op i.inst_operands` >> Cases_on `op` >> gvs[is_label_operand_def] >>
            qpat_x_assum `!op. MEM op _ ==> ~is_label_operand op` drule >>
            simp[is_label_operand_def]) >>
         metis_tac[inl_reach_shaped_branch, EVAL ``DJMP <> JMP /\ DJMP <> JNZ``]) >>
     fs[] >> metis_tac[])
  >- (gvs[inst_wf_def, inl_reach_branch_match_def] >> metis_tac[]) >>
  `?sc a b. i.inst_operands = [sc; Label a; Label b] /\ ~is_label_operand sc` by
    metis_tac[supply_label_safe_JNZ_shape] >>
  `j.inst_operands = [inl_map_operand ren sc; Label (ren a); Label (ren b)]` by
    (Cases_on `sc` >> gvs[is_label_operand_def, inl_map_operand_def]) >>
  `j.inst_opcode = JNZ` by simp[] >>
  `?x. eval_operand (inl_map_operand ren sc) t = SOME x` by
    (Cases_on `eval_operand (inl_map_operand ren sc) t` >> simp[] >>
     qpat_x_assum `j.inst_operands = MAP _ _` kall_tac >>
     qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
     simp[step_inst_non_invoke, step_inst_base_opcode_eqs]) >>
  `?x. eval_operand (inl_map_operand ren sc) t = SOME x /\ eval_operand sc s = SOME x` by
    (qexists_tac `x` >> simp[]) >>
  simp[inl_reach_branch_match_def] >> metis_tac[]
QED

Theorem inl_reach_aligned_branch_match:
  inl_site_layout C C' id ist ist' site /\
  inliner_guarded_site_inv D C vs ist /\ inliner_guarded_access lo C vs /\
  o1_run_state_ok vs /\ inl_reach_aligned vs C C' lo D site s t w /\
  is_terminator t.rc_inst.inst_opcode /\ step_inst fuel C' t.rc_inst t.rc_state = OK tp /\
  ~(w.rw_coframes = [] /\ s.rc_fn = site.site_caller /\
    s.rc_state.vs_current_bb = site.site_block.bb_label /\ s.rc_state.vs_inst_idx = site.site_index) /\
  (w.rw_coframes <> [] ==> ~is_param_opcode s.rc_inst.inst_opcode /\
    s.rc_inst.inst_opcode <> RET /\ s.rc_inst.inst_opcode <> RETFMP) ==>
  wf_function s.rc_fn /\ MEM s.rc_inst.inst_opcode [JMP; JNZ] /\
  inl_reach_branch_match (if w.rw_coframes = [] then I else STRCAT site.site_prefix)
    s.rc_inst t.rc_inst s.rc_state t.rc_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inliner_shape_ok C /\ (?P. EVERY (fn_ptr_ok P) C.ctx_functions)` by
    (fs[inliner_guarded_site_inv_def, EVERY_MEM] >> metis_tac[]) >>
  `EVERY wf_function C.ctx_functions /\ ctx_wf C` by
    (fs[inliner_shape_ok_def, LET_THM, o1_ctx_shape_def, ctx_wf_def,
        ctx_distinct_fn_names_def, ctx_has_entry_def, ctx_fn_names_def,
        reachable_ctx_def, MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
  qpat_x_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_reach_aligned_def, inl_site_boundary_def,
                                     inl_reach_guarded_def, inl_reach_active_def]) >>
  drule occ_frame_reachable_projection >> strip_tac >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  `MEM s.rc_fn (reachable_ctx C).ctx_functions /\ MEM s.rc_inst (fn_insts s.rc_fn)` by
    metis_tac[functionInlinerSiteShapeTheory.raw_prefix_in_reachable_ctx, raw_reachable_members] >>
  `wf_function s.rc_fn /\ fn_inst_wf s.rc_fn /\ fn_defs_reach_uses s.rc_fn /\
   opaque_use_ok s.rc_fn /\ label_positions_ok s.rc_inst` by
    (fs[inliner_shape_ok_def, LET_THM, EVERY_MEM, o1_ctx_shape_def, o1_fn_shape_def] >>
     metis_tac[]) >>
  `inst_wf s.rc_inst` by
    metis_tac[fn_inst_wf_def, fn_insts_def, fn_insts_blocks_MEM] >>
  `?r. fn_entry_state s.rc_fn r /\ frame_reach C s.rc_fn r s.rc_inst s.rc_state` by
    (irule scfg_frame_reachable_entry_root >>
     fs[o1_run_state_ok_def, o1_initial_state_ok_def, EVERY_MEM] >>
     metis_tac[lookup_function_MEM]) >>
  `s.rc_inst.inst_opcode <> PHI` by
    (drule_all scfg_frame_reach_decompose >> strip_tac >>
     metis_tac[scfg_wf_prefix_instruction_nonphi]) >>
  `w.rw_frame.if_var = (if w.rw_coframes = [] then I else STRCAT site.site_prefix)` by
    (Cases_on `w.rw_coframes` >> gvs[inl_site_frame_position_def, AllCaseEqs()]) >>
  `t.rc_inst.inst_opcode = s.rc_inst.inst_opcode /\
   t.rc_inst.inst_operands = MAP (\op. case op of Var v => Var (w.rw_frame.if_var v)
                                  | Label l => Label (w.rw_frame.if_var l) | Lit x => Lit x)
                               s.rc_inst.inst_operands` by
    (irule retained_branch_fields >> simp[] >>
     qexistsl_tac [`C`, `C'`, `w.rw_activation`, `w.rw_coframes`, `id`, `ist`, `ist'`, `site`] >>
     simp[] >> metis_tac[]) >>
  qpat_x_assum `w.rw_frame.if_var = _` (fn th => pure_once_rewrite_tac[GSYM th]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  irule retained_branch_decode >> simp[] >> conj_tac
  >- metis_tac[] >>
  suspend "selector"
QED

Resume inl_reach_aligned_branch_match[selector]:
  disch_tac >> Cases >> simp[is_label_operand_def, eval_operand_def, inl_map_operand_def] >>
  rename1 `MEM (Var v) s.rc_inst.inst_operands` >>
  gen_tac >> strip_tac >>
  `?y. lookup_var v s.rc_state = SOME y` by
    metis_tac[scfg_frame_operand_defined, optionTheory.IS_SOME_EXISTS] >>
  `!u. ~retpc_use_ok s.rc_inst u` by simp[retpc_use_ok_def] >>
  `~retpc_var s.rc_fn v` by metis_tac[ld_active_operand_non_retpc] >>
  `taint_ok s.rc_fn s.rc_taint s.rc_inst s.rc_state` by
    metis_tac[inliner_guarded_access_def] >>
  `op_taint s.rc_taint (Var v) = {}` by
    (drule ld_numeric_operand_untainted >>
     disch_then (qspec_then `Var v` mp_tac) >> simp[]) >>
  `~MEM s.rc_inst.inst_opcode [INVOKE; LT; GT; EQ] /\
   ~is_pointer_preserving_op s.rc_inst.inst_opcode /\
   (!ops. mem_read_ops s.rc_inst = SOME ops \/ mem_write_ops s.rc_inst = SOME ops ==>
          ops.iao_ofst <> Var v)` by
    simp[is_pointer_preserving_op_def, mem_read_ops_def, mem_write_ops_def] >>
  `occurrence_env_ok (dyn_floor C vs) w.rw_births
    (w.rw_owner::MAP (\u. u.of_owner) w.rw_occ_stack) w.rw_occ s.rc_prov` by
    fs[occurrence_annotation_ok_def] >>
  `op_prov s.rc_prov (Var v) = NONE /\ op_prov w.rw_occ (Var v) = NONE` by
    metis_tac[inl_scalar_operand_provenance] >>
  `inl_vars_agree w.rw_sites w.rw_dyn w.rw_frame t.rc_state /\
   w.rw_frame.if_state.vs_labels = t.rc_state.vs_labels` by fs[inl_R_def, LET_THM] >>
  `(s.rc_taint with t_var := w.rw_frame.if_tvar) = s.rc_taint` by
    simp[taint_component_equality] >>
  `!u. Var v = Var u ==> ~retpc_var w.rw_frame.if_fn u` by simp[] >>
  `eval_operand (Var v) w.rw_frame.if_state = SOME y` by simp[eval_operand_def] >>
  drule_all inl_eval_operand >> disch_then (qspec_then `s.rc_taint` mp_tac) >>
  simp[eval_operand_def, inl_value_agree_def] >> metis_tac[word_agree_except_empty]
QED

Finalise inl_reach_aligned_branch_match
