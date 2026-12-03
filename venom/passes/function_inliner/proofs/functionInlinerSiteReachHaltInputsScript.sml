Theory functionInlinerSiteReachHaltInputs
Ancestors
  functionInlinerSiteReachOperands functionInlinerSiteReachMemoryStep
  functionInlinerSiteReachSync functionInlinerSiteStep functionInlinerSiteRun
  functionInlinerSiteRel functionInlinerSiteGuard functionInlinerContract
  functionInlinerSiteShape frameRawProjection contextRawReachable fcgDefs
  ctxLookupAgree ctxLookupAgreeHelpers allocaFrontierBound pointerConfinedDefs
  o1PassContract o1ContractSimplifyCfgSrcFrame simplifyCfgAvailability
  unitShapeDefs unitTransformDefs o1LowerDloadOccurrence
  o1LowerDloadJointScalar o1LowerDloadJointRelation
  lowerDloadSafetyValues lowerDloadPtrRawReachable
  frameRelocationCopyTaint opcodeClass venomExecSemantics venomExecProofs
  contextCodegenRel memSafeRun memLocDefs ptrDiscipline venomState venomWf
  venomInst words finite_map pred_set arithmetic list option

Theorem halt_source_shape[local]:
  inliner_shape_ok C /\ o1_run_state_ok vs /\ i.inst_opcode <> PHI /\
  frame_reachable vs C stk PG G tn fn i st ==>
  wf_function fn /\ opaque_use_ok fn /\
  !v. MEM (Var v) i.inst_operands ==> IS_SOME (lookup_var v st)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `EVERY wf_function C.ctx_functions` by fs[inliner_shape_ok_def, LET_THM] >>
  `ctx_wf C` by
    (fs[inliner_shape_ok_def, LET_THM, o1_ctx_shape_def, ctx_wf_def,
        ctx_distinct_fn_names_def, ctx_has_entry_def, ctx_fn_names_def,
        reachable_ctx_def, MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  `MEM fn (reachable_ctx C).ctx_functions` by
    (qpat_assum `ctx_wf C` mp_tac >>
     qpat_assum `raw_reachable _ _ _ _ _` mp_tac >>
     POP_ASSUM_LIST kall_tac >>
     qid_spec_tac `st` >> qid_spec_tac `i` >> qid_spec_tac `fn` >>
     qid_spec_tac `C` >> qid_spec_tac `vs` >>
     ho_match_mp_tac raw_reachable_strongind >> simp[] >> rpt conj_tac
     >- (rpt strip_tac >> simp[reachable_ctx_def, MEM_FILTER] >>
         metis_tac[lookup_function_MEM, lookup_function_selected_name,
                   fcg_analyze_entry_reachable]) >>
     rpt strip_tac >> rename1 `lookup_function nm C.ctx_functions = SOME callee` >>
     `MEM callee C.ctx_functions /\ callee.fn_name = nm` by
       metis_tac[lookup_function_MEM, lookup_function_selected_name] >>
     simp[reachable_ctx_def, MEM_FILTER] >>
     irule reachable_ctx_call_target >>
     fs[ctx_fn_names_def, MEM_MAP, decode_invoke_def, AllCaseEqs()] >>
     metis_tac[active_inst_mem_fn_insts]) >>
  `wf_function fn /\ fn_inst_wf fn /\ fn_defs_reach_uses fn /\ opaque_use_ok fn` by
    (fs[inliner_shape_ok_def, LET_THM, o1_ctx_shape_def, EVERY_MEM] >>
     metis_tac[o1_fn_shape_def]) >>
  `?r. fn_entry_state fn r /\ frame_reach C fn r i st` by
    (irule scfg_frame_reachable_entry_root >>
     fs[o1_run_state_ok_def, o1_initial_state_ok_def, EVERY_MEM] >>
     metis_tac[lookup_function_MEM]) >>
  simp[] >> metis_tac[scfg_frame_operand_defined]
QED

Theorem halt_aligned_mapped[local]:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  o1_run_state_ok vs /\ inl_reach_aligned vs C C' lo D site s t w /\
  step_inst_base t.rc_inst t.rc_state = Halt th ==>
  s.rc_inst.inst_opcode = t.rc_inst.inst_opcode /\
  t.rc_inst.inst_operands = MAP (inl_map_operand w.rw_frame.if_var) s.rc_inst.inst_operands /\
  !op. MEM op s.rc_inst.inst_operands /\ op_prov s.rc_prov op = NONE /\
       op_taint s.rc_taint op = {} /\ (!v. op = Var v ==> ~retpc_var s.rc_fn v) ==>
       eval_operand (inl_map_operand w.rw_frame.if_var op) t.rc_state = eval_operand op s.rc_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule step_inst_base_halt_opcodes >> strip_tac >>
  drule_all inl_reach_aligned_operands >>
  simp[LET_THM] >> strip_tac >>
  `inl_map_operand w.rw_frame.if_var =
   (\op. case op of Var v => Var (w.rw_frame.if_var v) | _ => op)` by
    (simp[FUN_EQ_THM] >> Cases >> simp[inl_map_operand_def]) >>
  simp[] >> metis_tac[]
QED

Theorem halt_source_qualify[local]:
  inl_reach_aligned vs C C' lo D site s t w /\
  o1_run_state_ok vs /\ inliner_guarded_site_inv D C vs ist /\
  inliner_guarded_access lo C vs /\
  MEM s.rc_inst.inst_opcode [RETURN; SELFDESTRUCT] ==>
  access_ok lo s.rc_prov s.rc_fn s.rc_inst s.rc_state /\
  ~in_revert_forward s.rc_fn s.rc_state /\
  (!v. MEM (Var v) s.rc_inst.inst_operands ==> IS_SOME (lookup_var v s.rc_state)) /\
  !op. MEM op s.rc_inst.inst_operands ==>
    op_taint s.rc_taint op = {} /\ (!v. op = Var v ==> ~retpc_var s.rc_fn v) /\
    ((FILTER ($= op) s.rc_inst.inst_operands = [op] ==>
      !io. mem_read_ops s.rc_inst = SOME io \/ mem_write_ops s.rc_inst = SOME io ==>
           io.iao_ofst <> op) ==> op_prov s.rc_prov op = NONE)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inliner_shape_ok C /\ (?P. EVERY (fn_ptr_ok P) C.ctx_functions)` by
    (fs[inliner_guarded_site_inv_def, EVERY_MEM] >> metis_tac[]) >>
  qpat_x_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_reach_aligned_def, inl_site_boundary_def,
                                    inl_reach_guarded_def, inl_reach_active_def]) >>
  `s.rc_inst.inst_opcode <> PHI` by fs[] >>
  drule occ_frame_reachable_projection >> strip_tac >>
  drule_all halt_source_shape >> strip_tac >>
  `access_ok lo s.rc_prov s.rc_fn s.rc_inst s.rc_state /\
   taint_ok s.rc_fn s.rc_taint s.rc_inst s.rc_state` by
    metis_tac[inliner_guarded_access_def] >>
  `~in_revert_forward s.rc_fn s.rc_state` by
    (strip_tac >> fs[wf_function_def, in_revert_forward_def] >>
     drule_all active_inst_block_lookup >> strip_tac >>
     `s.rc_inst.inst_opcode = RETURNDATACOPY \/ s.rc_inst.inst_opcode = REVERT` by
       metis_tac[revert_forward_at_opcode, SOME_11] >> fs[]) >>
  `occurrence_env_ok (dyn_floor C vs) w.rw_births
    (w.rw_owner::MAP (\u. u.of_owner) w.rw_occ_stack) w.rw_occ s.rc_prov` by
    fs[occurrence_annotation_ok_def] >>
  simp[] >> rpt strip_tac
  >- (`~MEM s.rc_inst.inst_opcode [ASSIGN; MUL; SHL; SHR; SAR; MSTORE; SSTORE; TSTORE; ISTORE]` by fs[] >>
      drule_all ld_numeric_operand_untainted >> simp[])
  >- (`!v. ~retpc_use_ok s.rc_inst v` by fs[retpc_use_ok_def] >>
      `MEM (Var v) s.rc_inst.inst_operands` by fs[] >>
      metis_tac[ld_active_operand_non_retpc]) >>
  `~MEM s.rc_inst.inst_opcode [INVOKE;LT;GT;EQ] /\
   ~is_pointer_preserving_op s.rc_inst.inst_opcode` by fs[is_pointer_preserving_op_def] >>
  metis_tac[inl_scalar_operand_provenance]
QED

(* Even an empty RETURN evaluates its address, which may be a relocated pointer. *)
Theorem halt_address_pair[local]:
  inl_reach_aligned vs C C' lo D site s t w /\
  (!v. a = Var v ==> IS_SOME (lookup_var v s.rc_state) /\ ~retpc_var s.rc_fn v) /\
  op_taint s.rc_taint a = {} /\
  eval_operand (inl_map_operand w.rw_frame.if_var a) t.rc_state = SOME y ==>
  ?x. eval_operand a s.rc_state = SOME x /\
      inl_value_agree w.rw_sites w.rw_dyn
        (op_prov w.rw_occ a) (op_prov s.rc_prov a) {} x y
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inl_vars_agree w.rw_sites w.rw_dyn w.rw_frame t.rc_state /\
   w.rw_frame.if_state = s.rc_state /\ w.rw_frame.if_fn = s.rc_fn /\
   w.rw_frame.if_occ = w.rw_occ /\ w.rw_frame.if_prov = s.rc_prov /\
   w.rw_frame.if_tvar = s.rc_taint.t_var /\ s.rc_state.vs_labels = t.rc_state.vs_labels` by
    gvs[inl_reach_aligned_def, inl_site_boundary_def, inl_R_def, LET_THM] >>
  `?x. eval_operand a s.rc_state = SOME x` by
    (Cases_on `a` >> gvs[eval_operand_def, inl_map_operand_def, IS_SOME_EXISTS]) >>
  `eval_operand a w.rw_frame.if_state = SOME x /\
   w.rw_frame.if_state.vs_labels = t.rc_state.vs_labels /\
   (!v. a = Var v ==> ~retpc_var w.rw_frame.if_fn v)` by simp[] >>
  `(s.rc_taint with t_var := w.rw_frame.if_tvar) = s.rc_taint` by
    simp[taint_component_equality] >>
  drule_all inl_eval_operand >> disch_then (qspec_then `s.rc_taint` mp_tac) >>
  Cases_on `a` >> gvs[inl_map_operand_def]
QED

(* Select one relocation from the source RETURN access.  The unmasked demand
   for that same relocation also pairs bytes whose values need not agree. *)
Theorem halt_return_bytes[local]:
  inl_reach_aligned vs C C' lo D site s t w /\
  access_ok lo s.rc_prov s.rc_fn s.rc_inst s.rc_state /\
  ~in_revert_forward s.rc_fn s.rc_state /\
  s.rc_inst.inst_opcode = RETURN /\ s.rc_inst.inst_operands = [a;n] /\
  eval_operand a s.rc_state = SOME x /\ eval_operand n s.rc_state = SOME z /\
  inl_value_agree w.rw_sites w.rw_dyn
    (op_prov w.rw_occ a) (op_prov s.rc_prov a) {} x y ==>
  (!k. k < w2n z /\ w2n x+k NOTIN s.rc_taint.t_mem ==>
       inl_memory_demand w.rw_sites w.rw_dyn lo s.rc_taint.t_mem (w2n x+k) (w2n y+k)) /\
  (!k. k < w2n z /\ w2n y+k IN t.rc_taint.t_mem ==> w2n x+k IN s.rc_taint.t_mem)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_reach_aligned_def, inl_site_boundary_def]) >>
  `occurrence_env_ok (dyn_floor C vs) w.rw_births
    (w.rw_owner::MAP (\u. u.of_owner) w.rw_occ_stack) w.rw_occ s.rc_prov` by
    fs[occurrence_annotation_ok_def] >>
  `!b c z. FLOOKUP w.rw_dyn (b,z) = SOME c ==>
    b+z < dimword (:256) /\ c+z < dimword (:256)` by
    (fs[inl_dynamic_geometry_def] >> metis_tac[w2n_lt, LESS_EQ_LESS_TRANS]) >>
  `?io. MEM (w2n x,w2n z) (source_memory_read_ranges s.rc_inst s.rc_state) /\
        mem_read_ops s.rc_inst = SOME io /\ io.iao_ofst = a` by
    (qexists_tac `<|iao_ofst := a; iao_size := SOME n; iao_max_size := SOME n|>` >>
     simp[source_memory_read_ranges_def, memory_range_of_operands_def, mem_read_ops_def]) >>
  `w2n z = 0 \/ (w2n x = w2n y /\ w2n x + w2n z <= lo) \/
   (?id b c sz j. FLOOKUP w.rw_sites id = SOME (b,c,sz) /\
                 j+w2n z <= sz /\ w2n x = b+j /\ w2n y = c+j) \/
   (?b c sz j. FLOOKUP w.rw_dyn (b,sz) = SOME c /\
              j+w2n z <= sz /\ w2n x = b+j /\ w2n y = c+j)` suffices_by
    (disch_tac >> conj_tac
     >- (rpt strip_tac >> irule inl_range_demands >> conj_tac >- simp[] >>
        qexists_tac `w2n z` >> conj_tac >- simp[] >> first_assum ACCEPT_TAC) >>
     rpt strip_tac >>
     `inl_memory_demand w.rw_sites w.rw_dyn lo {} (w2n x+k) (w2n y+k)` by
       (irule inl_range_demands >> conj_tac >- simp[] >>
        qexists_tac `w2n z` >> conj_tac >- simp[] >> first_assum ACCEPT_TAC) >>
     qpat_x_assum `inl_reach_mem_taint _ _ _ _ _`
       (irule o REWRITE_RULE[inl_reach_mem_taint_demand, demand_taint_def]) >>
     qexists_tac `w2n y+k` >> conj_tac >> first_assum ACCEPT_TAC) >>
  irule inl_access_range >> goal_assum (drule_at Any) >> simp[] >>
  goal_assum (drule_at Any) >> simp[] >>
  qexistsl_tac [`s.rc_fn`, `s.rc_inst`, `io`, `s.rc_state`] >> simp[] >>
  (* With no extra sites, the geometry is independent of the empty map's value type. *)
  fs[ld_joint_geometry_def] >> conj_tac >> first_assum ACCEPT_TAC
QED

Theorem halt_return_inputs[local]:
  inl_reach_aligned vs C C' lo D site s t w /\
  o1_run_state_ok vs /\ inliner_guarded_site_inv D C vs ist /\
  inliner_guarded_access lo C vs /\
  step_inst_base t.rc_inst t.rc_state = Halt th /\
  s.rc_inst.inst_opcode = RETURN /\ t.rc_inst.inst_opcode = RETURN /\
  t.rc_inst.inst_operands = MAP (inl_map_operand w.rw_frame.if_var) s.rc_inst.inst_operands /\
  (!op. MEM op s.rc_inst.inst_operands /\ op_prov s.rc_prov op = NONE /\
        op_taint s.rc_taint op = {} /\ (!v. op = Var v ==> ~retpc_var s.rc_fn v) ==>
        eval_operand (inl_map_operand w.rw_frame.if_var op) t.rc_state = eval_operand op s.rc_state) ==>
  ?a n b n' x y z.
    s.rc_inst.inst_operands = [a;n] /\ t.rc_inst.inst_operands = [b;n'] /\
    eval_operand a s.rc_state = SOME x /\ eval_operand b t.rc_state = SOME y /\
    eval_operand n s.rc_state = SOME z /\ eval_operand n' t.rc_state = SOME z /\
    (!k. k < w2n z /\ w2n x+k NOTIN s.rc_taint.t_mem ==>
         inl_memory_demand w.rw_sites w.rw_dyn lo s.rc_taint.t_mem (w2n x+k) (w2n y+k)) /\
    (!k. k < w2n z /\ w2n y+k IN t.rc_taint.t_mem ==> w2n x+k IN s.rc_taint.t_mem)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `MEM s.rc_inst.inst_opcode [RETURN; SELFDESTRUCT]` by simp[] >>
  drule_all halt_source_qualify >> strip_tac >>
  `?b n' y z. t.rc_inst.inst_operands = [b;n'] /\
      eval_operand b t.rc_state = SOME y /\ eval_operand n' t.rc_state = SOME z` by
    (qpat_x_assum `step_inst_base _ _ = Halt _` mp_tac >>
     simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]) >>
  `?a n. s.rc_inst.inst_operands = [a;n] /\
    b = inl_map_operand w.rw_frame.if_var a /\ n' = inl_map_operand w.rw_frame.if_var n` by
    (qpat_x_assum `t.rc_inst.inst_operands = MAP _ _` (mp_tac o SYM) >>
     simp[MAP_EQ_CONS, MAP_EQ_NIL] >> metis_tac[]) >>
  (* If the two operands coincide, the length still has a non-address use. *)
  `eval_operand n s.rc_state = SOME z` by
    (`FILTER ($= n) s.rc_inst.inst_operands = [n] ==>
      !io. mem_read_ops s.rc_inst = SOME io \/ mem_write_ops s.rc_inst = SOME io ==>
           io.iao_ofst <> n` by
       (Cases_on `a = n` >> simp[mem_read_ops_def, mem_write_ops_def]) >>
     `MEM n s.rc_inst.inst_operands` by simp[] >> metis_tac[]) >>
  `!v. a = Var v ==> IS_SOME (lookup_var v s.rc_state) /\ ~retpc_var s.rc_fn v` by
    (`MEM a s.rc_inst.inst_operands` by simp[] >> metis_tac[]) >>
  `op_taint s.rc_taint a = {} /\
   eval_operand (inl_map_operand w.rw_frame.if_var a) t.rc_state = SOME y` by
    (`MEM a s.rc_inst.inst_operands` by simp[] >> metis_tac[]) >>
  drule_all halt_address_pair >> strip_tac >>
  qexistsl_tac [`a`,`n`,`b`,`n'`,`x`,`y`,`z`] >> simp[] >>
  drule_all halt_return_bytes >> simp[]
QED

Theorem halt_selfdestruct_inputs[local]:
  inl_reach_aligned vs C C' lo D site s t w /\
  o1_run_state_ok vs /\ inliner_guarded_site_inv D C vs ist /\
  inliner_guarded_access lo C vs /\
  step_inst_base t.rc_inst t.rc_state = Halt th /\
  s.rc_inst.inst_opcode = SELFDESTRUCT /\ t.rc_inst.inst_opcode = SELFDESTRUCT /\
  t.rc_inst.inst_operands = MAP (inl_map_operand w.rw_frame.if_var) s.rc_inst.inst_operands /\
  (!op. MEM op s.rc_inst.inst_operands /\ op_prov s.rc_prov op = NONE /\
        op_taint s.rc_taint op = {} /\ (!v. op = Var v ==> ~retpc_var s.rc_fn v) ==>
        eval_operand (inl_map_operand w.rw_frame.if_var op) t.rc_state = eval_operand op s.rc_state) ==>
  eval_operands s.rc_inst.inst_operands s.rc_state =
  eval_operands t.rc_inst.inst_operands t.rc_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `MEM s.rc_inst.inst_opcode [RETURN; SELFDESTRUCT]` by simp[] >>
  drule_all halt_source_qualify >> strip_tac >>
  `?b. t.rc_inst.inst_operands = [b]` by
    (qpat_x_assum `step_inst_base _ _ = Halt _` mp_tac >>
     simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]) >>
  `?a. s.rc_inst.inst_operands = [a] /\ b = inl_map_operand w.rw_frame.if_var a` by
    (qpat_x_assum `t.rc_inst.inst_operands = MAP _ _` (mp_tac o SYM) >>
     simp[MAP_EQ_CONS, MAP_EQ_NIL] >> metis_tac[]) >>
  `FILTER ($= a) s.rc_inst.inst_operands = [a] ==>
    !io. mem_read_ops s.rc_inst = SOME io \/ mem_write_ops s.rc_inst = SOME io ==>
         io.iao_ofst <> a` by simp[mem_read_ops_def, mem_write_ops_def] >>
  `MEM a s.rc_inst.inst_operands` by simp[] >>
  `eval_operand (inl_map_operand w.rw_frame.if_var a) t.rc_state = eval_operand a s.rc_state` by
    metis_tac[] >>
  simp[eval_operands_def]
QED

Theorem inl_reach_aligned_halt_inputs:
  inl_site_layout C C' id ist ist' site /\
  o1_run_state_ok vs /\ inliner_guarded_site_inv D C vs ist /\
  inliner_guarded_access lo C vs /\
  inl_reach_aligned vs C C' lo D site s t w /\
  t.rc_inst.inst_opcode <> INVOKE /\
  step_inst fuel C' t.rc_inst t.rc_state = Halt th ==>
  s.rc_inst.inst_opcode = t.rc_inst.inst_opcode /\
  (t.rc_inst.inst_opcode = RETURN ==>
   ?a n b n' x y z.
     s.rc_inst.inst_operands = [a;n] /\ t.rc_inst.inst_operands = [b;n'] /\
     eval_operand a s.rc_state = SOME x /\ eval_operand b t.rc_state = SOME y /\
     eval_operand n s.rc_state = SOME z /\ eval_operand n' t.rc_state = SOME z /\
     (!k. k < w2n z /\ w2n x+k NOTIN s.rc_taint.t_mem ==>
          inl_memory_demand w.rw_sites w.rw_dyn lo s.rc_taint.t_mem
            (w2n x+k) (w2n y+k)) /\
     (!k. k < w2n z /\ w2n y+k IN t.rc_taint.t_mem ==> w2n x+k IN s.rc_taint.t_mem)) /\
  (t.rc_inst.inst_opcode = SELFDESTRUCT ==>
   eval_operands s.rc_inst.inst_operands s.rc_state =
   eval_operands t.rc_inst.inst_operands t.rc_state)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `step_inst_base t.rc_inst t.rc_state = Halt th` by metis_tac[step_inst_non_invoke] >>
  `inliner_shape_ok C` by fs[inliner_guarded_site_inv_def] >>
  drule_all halt_aligned_mapped >> strip_tac >> simp[] >> conj_tac
  >- (strip_tac >>
      `s.rc_inst.inst_opcode = RETURN` by simp[] >>
      drule_all halt_return_inputs >> simp[]) >>
  strip_tac >> `s.rc_inst.inst_opcode = SELFDESTRUCT` by simp[] >>
  drule_all halt_selfdestruct_inputs >> simp[]
QED
