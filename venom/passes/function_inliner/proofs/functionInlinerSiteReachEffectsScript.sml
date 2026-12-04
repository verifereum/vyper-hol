Theory functionInlinerSiteReachEffects
Ancestors
  functionInlinerSiteReachSync functionInlinerSiteStep
  venomExecSemantics venomCallOracleDefs extCallOracle
  frameRelocationMemory functionInlinerSiteRel o1LowerDloadShared list rich_list
  venomState venomInst ptrDiscipline codegenRel pred_set finite_map
  venomInstProofs1 venomExecProps venomMemProps o1LowerDloadOccurrence
  functionInlinerSiteRun functionInlinerSiteGuard frameExecutionPrefix
  contextCodegenRel venomWf functionInlinerSiteReplayAdvance
  frameJointTransition unitTransformDefs fnFrameRequestPrefix
  lowerDloadPtrRawReachable venomExecProofs arithmetic
  functionInlinerSiteReachOrdinaryPost

(* Decoded effects: only memory offsets may be different. The read and
   write obligations are conditional on success at the source. *)
Definition inl_reach_effect_inputs_def:
  inl_reach_effect_inputs lo sites dyn i s j t r <=>
    (?gas addr value p q n d e z.
       ((i.inst_opcode = CALL /\
         eval_operands i.inst_operands s = SOME [gas;addr;value;p;n;d;z] /\
         eval_operands j.inst_operands t = SOME [gas;addr;value;q;n;e;z]) \/
        (MEM i.inst_opcode [STATICCALL;DELEGATECALL] /\
         eval_operands i.inst_operands s = SOME [gas;addr;p;n;d;z] /\
         eval_operands j.inst_operands t = SOME [gas;addr;q;n;e;z])) /\
       (!s'. r = OK s' ==>
         read_memory (w2n p) (w2n n) s = read_memory (w2n q) (w2n n) t /\
         !k. k < w2n z ==>
           inl_memory_demand sites dyn lo {} (w2n d+k) (w2n e+k)) /\
       (!a b a' b'. inl_memory_demand sites dyn lo {} a b /\
                    inl_memory_demand sites dyn lo {} a' b' ==>
                    (a = a' <=> b = b'))) \/
    (?value p q n salt.
       ((i.inst_opcode = CREATE /\
         eval_operands i.inst_operands s = SOME [value;p;n] /\
         eval_operands j.inst_operands t = SOME [value;q;n]) \/
        (i.inst_opcode = CREATE2 /\
         eval_operands i.inst_operands s = SOME [value;p;n;salt] /\
         eval_operands j.inst_operands t = SOME [value;q;n;salt])) /\
       !s'. r = OK s' ==>
         read_memory (w2n p) (w2n n) s = read_memory (w2n q) (w2n n) t)
End

Theorem inl_reach_effect_sim[local]:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\ j.inst_opcode = i.inst_opcode /\
  i.inst_outputs = [v] /\
  inl_effect_request_scope D tn f.if_state (step_inst_base i f.if_state) /\
  inl_reach_effect_inputs lo sites dyn i f.if_state j t
    (step_inst_base i f.if_state) ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i
    (step_inst_base i f.if_state) (step_inst_base j t)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qpat_x_assum `inl_reach_effect_inputs _ _ _ _ _ _ _ _`
    (DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN
                      (REPEAT_TCL CONJUNCTS_THEN assume_tac)) o
     REWRITE_RULE [inl_reach_effect_inputs_def])
  >- (irule inl_external_call_step >> asm_rewrite_tac[] >>
      conj_tac >- (qexists_tac `v` >> simp[]) >>
      qexistsl_tac [`addr`,`d`,`e`,`gas`,`n`,`p`,`q`,`value`,`z`] >> simp[]) >>
  irule inl_create_step >> asm_rewrite_tac[] >>
  conj_tac >- (qexists_tac `v` >> simp[]) >>
  qexistsl_tac [`n`,`p`,`q`,`salt`,`value`] >> simp[]
QED

Theorem inl_reach_effect_request_length[local]:
  inl_R lo D tn sites dyn ids (f::fs) t ==>
  LENGTH f.if_state.vs_requests = LENGTH t.vs_requests
Proof
  simp[inl_R_def, LET_THM, ld_shared_agree_def] >> metis_tac[LIST_REL_LENGTH]
QED

Theorem inl_reach_effect_ok:
  inl_R lo D tn sites dyn ids (f::fs) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f fs i j /\ j.inst_opcode = i.inst_opcode /\
  i.inst_outputs = [v] /\
  inl_effect_request_scope D tn f.if_state (step_inst_base i f.if_state) /\
  inl_reach_effect_inputs lo sites dyn i f.if_state j t
    (step_inst_base i f.if_state) /\
  step_inst_base j t = OK tp ==>
  ?sp. step_inst_base i f.if_state = OK sp /\
       inl_effect_result lo D tn sites dyn ids f fs HP PG i (OK sp) (OK tp) /\
       (LENGTH t.vs_requests < LENGTH tp.vs_requests <=>
        LENGTH f.if_state.vs_requests < LENGTH sp.vs_requests)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule_all inl_reach_effect_sim >>
  disch_then (qspecl_then [`PG`,`HP`] assume_tac) >>
  Cases_on `step_inst_base i f.if_state` >> gvs[inl_effect_result_def, LET_THM] >>
  imp_res_tac inl_reach_effect_request_length >> gvs[]
QED

(* Even the computed-precompile branch appends a request. *)
Theorem inl_reach_effect_record[local]:
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  step_inst_base i s = OK sp ==>
  ?rq. sp.vs_requests = s.vs_requests ++ [rq]
Proof
  simp[MEM, LEFT_AND_OVER_OR, DISJ_IMP_THM, FORALL_AND_THM] >>
  rpt strip_tac >>
  qpat_x_assum `step_inst_base _ _ = OK _` mp_tac >>
  qpat_assum `i.inst_opcode = _`
    (fn th => PURE_ONCE_REWRITE_TAC
      [MATCH_MP (first (fn eq => can (MATCH_MP eq) th)
                      (CONJUNCTS step_inst_base_opcode_eqs)) th]) >>
  simp[exec_ext_call_def, exec_delegatecall_def, exec_create_def, LET_THM,
       pairTheory.ELIM_UNCURRY, consume_call_outcome_eq, consume_create_outcome_def,
       venomStateTheory.update_var_def, record_request_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >> metis_tac[]
QED

Theorem inl_reach_effect_shared[local]:
  inl_reach_shared_taint tn tt /\
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  j.inst_opcode = i.inst_opcode /\
  step_inst_base i s = OK sp /\ step_inst_base j t = OK tp /\
  s.vs_call_ctx = t.vs_call_ctx /\
  s.vs_outcomes = t.vs_outcomes /\ sp.vs_outcomes = tp.vs_outcomes /\
  LIST_REL (request_agree_except D) sp.vs_requests tp.vs_requests ==>
  inl_reach_shared_taint (step_taint i s sp tn) (step_taint j t tp tt)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `MEM j.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2]` by
    asm_rewrite_tac[] >>
  imp_res_tac inl_reach_effect_record >>
  `computed_precompile (LAST sp.vs_requests) =
   computed_precompile (LAST tp.vs_requests)` by
    (fs[LIST_REL_APPEND_SING, request_agree_except_def] >>
     qpat_x_assum `_ with <|cr_accounts := _; cr_tStorage := _|> = _`
       (SUBST_ALL_TAC o SYM) >> simp[computed_precompile_def]) >>
  `sp.vs_requests <> s.vs_requests /\ tp.vs_requests <> t.vs_requests` by fs[] >>
  qpat_x_assum `MEM i.inst_opcode _` (strip_assume_tac o REWRITE_RULE [MEM]) >>
  gvs[inl_reach_shared_taint_def, step_taint_def, adopt_reset_def,
      store_taint_def, imm_taint_def] >>
  IF_CASES_TAC >> simp[]
QED

(* Express the target mask in terms of actual reads and writes, not the
   input's maximum requested return-buffer length. *)
Theorem inl_reach_effect_mask[local]:
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  i.inst_outputs = [v] /\ step_inst_base i s = OK sp ==>
  (step_taint i s sp tn).t_mem = tn.t_mem DIFF range_bytes (step_writes i s sp) /\
  (step_taint i s sp tn).t_var = tn.t_var |+ (v,{})
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `s.vs_allocas = sp.vs_allocas /\ s.vs_fmp = sp.vs_fmp` by
    (`~is_terminator i.inst_opcode /\ ~is_alloca_op i.inst_opcode /\
      i.inst_opcode <> SETFMP /\ i.inst_opcode <> DALLOCA` by
       fs[MEM, is_terminator_def, is_alloca_op_def] >>
     drule_all step_inst_base_preserves_all >> strip_tac >>
     drule_all step_inst_base_preserves_alloca_state >> simp[]) >>
  `new_site_bytes s sp = {}` by metis_tac[new_site_bytes_unchanged] >>
  qpat_x_assum `MEM i.inst_opcode _` (strip_assume_tac o REWRITE_RULE [MEM]) >>
  simp[step_taint_def, mem_taint_def, set_var_taint_def,
       out_taint_def, written_taint_def] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[]
QED

Theorem inl_reach_effect_call_writes[local]:
  ((i.inst_opcode = CALL /\
    eval_operands i.inst_operands s = SOME [gas;addr;value;p;n;d;z]) \/
   (MEM i.inst_opcode [STATICCALL;DELEGATECALL] /\
    eval_operands i.inst_operands s = SOME [gas;addr;p;n;d;z])) ==>
  step_writes i s sp = [(w2n d, MIN (w2n z) (LENGTH sp.vs_returndata))]
Proof
  simp[MEM, LEFT_AND_OVER_OR, DISJ_IMP_THM, FORALL_AND_THM] >>
  rpt strip_tac >> simp[step_writes_def, source_memory_write_ranges_def] >>
  rpt (qmatch_asmsub_rename_tac `eval_operands ops s` >>
       Cases_on `ops` >> gvs[Once eval_operands_def, AllCaseEqs()])
QED

Theorem inl_reach_byte_demand[local]:
  inl_reach_mem_taint lo sites dyn tn tt <=>
  !a b. inl_memory_demand sites dyn lo {} a b /\ b IN tt.t_mem ==> a IN tn.t_mem
Proof
  simp[inl_reach_mem_taint_def, inl_memory_demand_def] >>
  metis_tac[arithmeticTheory.ADD_COMM]
QED

Theorem inl_reach_effect_write_cong[local]:
  inl_reach_effect_inputs lo sites dyn i s j t (OK sp) /\
  j.inst_opcode = i.inst_opcode /\ sp.vs_returndata = tp.vs_returndata /\
  inl_memory_demand sites dyn lo {} a b /\
  a IN range_bytes (step_writes i s sp) ==>
  b IN range_bytes (step_writes j t tp)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qpat_x_assum `inl_reach_effect_inputs _ _ _ _ _ _ _ _`
    (DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN
                      (REPEAT_TCL CONJUNCTS_THEN assume_tac)) o
     REWRITE_RULE [inl_reach_effect_inputs_def])
  >- (`step_writes i s sp = [(w2n d, MIN (w2n z) (LENGTH sp.vs_returndata))] /\
       step_writes j t tp = [(w2n e, MIN (w2n z) (LENGTH tp.vs_returndata))]` by
       (rpt conj_tac >> irule inl_reach_effect_call_writes >> metis_tac[]) >>
      fs[range_bytes_def] >>
      `?k. a = w2n d + k /\ k < MIN (w2n z) (LENGTH tp.vs_returndata)` by
       (qexists_tac `a - w2n d` >>
        qpat_assum `sp.vs_returndata = _` (fs o single) >> Omega.OMEGA_TAC) >>
      `k < w2n z` by (fs[arithmeticTheory.MIN_DEF] >> Omega.OMEGA_TAC) >>
      `b = w2n e + k` by metis_tac[arithmeticTheory.ADD_COMM] >>
      simp[] >> Omega.OMEGA_TAC) >>
  gvs[step_writes_def, source_memory_write_ranges_def, range_bytes_def]
QED

Theorem inl_reach_effect_mem[local]:
  inl_reach_mem_taint lo sites dyn tn tt /\
  inl_reach_effect_inputs lo sites dyn i s j t (OK sp) /\
  j.inst_opcode = i.inst_opcode /\ sp.vs_returndata = tp.vs_returndata /\
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  i.inst_outputs = [v] /\ j.inst_outputs = [tv] /\
  step_inst_base i s = OK sp /\ step_inst_base j t = OK tp ==>
  inl_reach_mem_taint lo sites dyn (step_taint i s sp tn) (step_taint j t tp tt)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `MEM j.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2]` by
    asm_rewrite_tac[] >>
  imp_res_tac inl_reach_effect_mask >>
  fs[inl_reach_byte_demand] >> rpt strip_tac >>
  metis_tac[inl_reach_effect_write_cong]
QED

Theorem inl_reach_effect_top_ghost[local]:
  inl_reach_frame_ghost sites dyn f tG tt.t_var /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f fs i j /\ j.inst_opcode = i.inst_opcode /\
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  i.inst_outputs = [v] /\ inst_wf i /\
  step_inst_base i f.if_state = OK sp /\ step_inst_base j t = OK tp ==>
  inl_reach_frame_ghost sites dyn
    (f with <|if_state := sp with vs_inst_idx := k;
              if_occ := occurrence_step f.if_owner HP f.if_occ i sp;
              if_prov := step_prov PG f.if_prov i sp;
              if_tvar := (step_taint i f.if_state sp tn).t_var|>)
    (step_prov tPG tG j tp) (step_taint j t tp tt).t_var
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `j.inst_outputs = [f.if_var v] /\ INJ f.if_var UNIV UNIV` by
    fs[inl_effect_outputs_def] >>
  `MEM j.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2]` by
    asm_rewrite_tac[] >>
  `i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode` by
    fs[MEM, is_terminator_def] >>
  drule_all step_inst_base_fdom >> disch_then assume_tac >>
  imp_res_tac inl_reach_effect_mask >>
  `out_prov PG f.if_prov i sp = NONE /\ out_prov tPG tG j tp = NONE /\
   occurrence_out f.if_owner HP f.if_occ i sp = NONE` by
    fs[MEM, out_prov_def, occurrence_out_def] >>
  fs[inl_reach_frame_ghost_def, occurrence_step_def, step_prov_def,
     set_prov_def, FLOOKUP_DRESTRICT, FLOOKUP_UPDATE] >>
  gen_tac >> strip_tac >>
  Cases_on `v' = v` >>
  gvs[inl_reach_prov_def, op_taint_def, FLOOKUP_UPDATE, INJ_DEF] >>
  `f.if_var v' <> f.if_var v` by
    (qpat_assum `!x y. f.if_var x = f.if_var y ==> _`
       (qspecl_then [`v'`,`v`] mp_tac) >> simp[]) >>
  qpat_x_assum `!x. x IN FDOM f.if_state.vs_vars ==> _`
    (qspec_then `v'` mp_tac) >> simp[]
QED

Theorem inl_reach_effect_coframe_ghost[local]:
  EVERY (\g. inl_reach_frame_ghost sites dyn g tG tt.t_var) fs /\
  inl_effect_outputs f fs i j /\ j.inst_opcode = i.inst_opcode /\
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  i.inst_outputs = [v] /\ step_inst_base j t = OK tp ==>
  EVERY (\g. inl_reach_frame_ghost sites dyn g (step_prov tPG tG j tp)
                (step_taint j t tp tt).t_var) fs
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `j.inst_outputs = [f.if_var v]` by fs[inl_effect_outputs_def] >>
  `MEM j.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2]` by
    asm_rewrite_tac[] >>
  `(step_taint j t tp tt).t_var = tt.t_var |+ (f.if_var v,{})` by
    (qpat_x_assum `MEM i.inst_opcode _` kall_tac >>
     drule_all inl_reach_effect_mask >> simp[]) >>
  `out_prov tPG tG j tp = NONE` by fs[MEM, out_prov_def] >>
  fs[EVERY_MEM, inl_reach_frame_ghost_def, inl_effect_outputs_def,
     step_prov_def, set_prov_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  `g.if_var v' <> f.if_var v` by metis_tac[] >>
  qpat_x_assum `!g. MEM g fs ==> _` (qspec_then `g` mp_tac) >>
  simp[FLOOKUP_DRESTRICT, FLOOKUP_UPDATE, op_taint_def] >>
  metis_tac[]
QED

Theorem inl_reach_effect_opcodes[local]:
  inl_reach_effect_inputs lo sites dyn i s j t r ==>
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2]
Proof
  simp[inl_reach_effect_inputs_def] >> metis_tac[]
QED

Theorem inl_reach_effect_fields[local]:
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  step_inst_base i s = OK sp /\ inst_wf i ==>
  sp.vs_labels = s.vs_labels /\ sp.vs_params = s.vs_params /\
  sp.vs_current_bb = s.vs_current_bb /\ sp.vs_inst_idx = s.vs_inst_idx /\
  sp.vs_fmp = s.vs_fmp /\ FDOM sp.vs_vars = FDOM s.vs_vars UNION set i.inst_outputs
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `~is_terminator i.inst_opcode /\ ~is_alloca_op i.inst_opcode /\
    i.inst_opcode <> SETFMP /\ i.inst_opcode <> DALLOCA /\
    i.inst_opcode <> PHI` by fs[MEM, is_terminator_def, is_alloca_op_def] >>
  drule_all step_inst_base_preserves_all >> strip_tac >>
  drule_all step_inst_base_fdom >> strip_tac >>
  drule_all step_inst_base_preserves_inst_idx >> simp[]
QED

Theorem inl_reach_effect_fetch[local]:
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  step_inst 0 C i s = OK sp /\ wf_function fn /\ active_inst fn i s ==>
  ?ni. active_inst fn ni (sp with vs_inst_idx := SUC s.vs_inst_idx) /\ ni.inst_opcode <> PHI
Proof
  strip_tac >>
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> PHI` by
    fs[MEM, is_terminator_def] >>
  drule_all active_inst_next_nonterminator >> strip_tac >>
  qexists_tac `inst'` >> simp[] >> strip_tac >>
  `sp.vs_current_bb = s.vs_current_bb` by
    (qpat_x_assum `step_inst 0 C i s = _` mp_tac >> simp[step_inst_non_invoke] >>
     strip_tac >> drule_all step_inst_base_preserves_all >> simp[]) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  imp_res_tac active_inst_block_lookup >>
  gvs[get_instruction_def, AllCaseEqs()] >>
  `bb_well_formed bb` by (fs[wf_function_def, EVERY_MEM] >> metis_tac[lookup_block_MEM]) >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by decide_tac >>
  `((EL s.vs_inst_idx bb.bb_instructions).inst_opcode <> PHI)` by simp[] >>
  drule_all phi_before_non_phi >> simp[]
QED

Theorem inl_reach_effect_boundary[local]:
  inl_site_boundary vs C C' lo D site
    (JointConfig stk PG G tn fn i s [] FEMPTY [] []) n owner U B HP H f fs a susp sites dyn /\
  occ_frame_reachable vs C stk PG G' tn' fn i' s' n owner U B HP H' /\
  f' = f with <|if_state := s'; if_prov := G'; if_occ := H'; if_tvar := tn'.t_var|> /\
  inl_at_activation vs C' a' /\ inl_site_frame_position site f' fs a' /\
  inl_R lo D tn' sites dyn (inl_site_clone_ids site) (f'::fs) a'.ia_state /\
  a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
  a'.ia_state.vs_params = a.ia_state.vs_params /\ s'.vs_params = s.vs_params /\
  a'.ia_state.vs_fmp = a.ia_state.vs_fmp /\ s'.vs_fmp = s.vs_fmp /\
  a'.ia_state.vs_labels = a.ia_state.vs_labels /\ s'.vs_labels = s.vs_labels /\
  FDOM s'.vs_vars = FDOM s.vs_vars UNION set i.inst_outputs /\
  FDOM a'.ia_state.vs_vars = FDOM a.ia_state.vs_vars UNION set a.ia_inst.inst_outputs /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs ==>
  inl_site_boundary vs C C' lo D site
    (JointConfig stk PG G' tn' fn i' s' [] FEMPTY [] []) n owner U B HP H' f' fs a' susp sites dyn
Proof
  simp[inl_site_boundary_def] >> strip_tac >>
  `inl_available f.if_var s' a'.ia_state /\
   EVERY (\g. inl_available g.if_var g.if_state a'.ia_state) fs` by
    (`!m:(string, bytes32) fmap. !k. IS_SOME (FLOOKUP m k) <=> k IN FDOM m` by
      (rpt gen_tac >> simp[FLOOKUP_DEF] >> IF_CASES_TAC >> simp[]) >>
     fs[inl_available_def, lookup_var_def, EVERY_MEM] >>
     rpt strip_tac >> gvs[] >> metis_tac[MEM_MAP]) >>
  `inl_dynamic_geometry (dyn_floor C vs) dyn s' a'.ia_state` by
    (qpat_x_assum `inl_dynamic_geometry _ _ _ _` mp_tac >>
     asm_rewrite_tac[inl_dynamic_geometry_def]) >>
  simp[] >> Cases_on `fs` >> fs[]
  >- (irule inl_saved_activations_advance >> simp[] >> metis_tac[SUBMAP_REFL]) >>
  Cases_on `t` >> fs[] >>
  irule inl_saved_activations_advance >> simp[] >> metis_tac[SUBMAP_REFL]
QED

(* The active request observation needs no successor-fetch hypothesis. *)
Theorem inl_reach_effect_request:
  inl_reach_aligned vs C C' lo D site s t w /\ inliner_guarded_taint D C vs /\
  inl_effect_outputs w.rw_frame w.rw_coframes s.rc_inst t.rc_inst /\
  t.rc_inst.inst_opcode = s.rc_inst.inst_opcode /\ s.rc_inst.inst_outputs = [v] /\
  inl_reach_effect_inputs lo w.rw_sites w.rw_dyn
    s.rc_inst s.rc_state t.rc_inst t.rc_state (step_inst_base s.rc_inst s.rc_state) /\
  step_inst fuel C' t.rc_inst t.rc_state = OK tp ==>
  ?sp. step_inst 0 C s.rc_inst s.rc_state = OK sp /\
    step_inst_base s.rc_inst s.rc_state = OK sp /\ step_inst_base t.rc_inst t.rc_state = OK tp /\
    s.rc_inst.inst_opcode <> INVOKE /\
    (LENGTH t.rc_state.vs_requests < LENGTH tp.vs_requests <=>
     LENGTH s.rc_state.vs_requests < LENGTH sp.vs_requests) /\
    inl_effect_result lo D s.rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site)
      w.rw_frame w.rw_coframes w.rw_occ_params s.rc_params s.rc_inst (OK sp) (OK tp)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule inl_reach_effect_opcodes >> strip_tac >>
  `s.rc_inst.inst_opcode <> INVOKE /\ t.rc_inst.inst_opcode <> INVOKE` by fs[MEM] >>
  `step_inst_base t.rc_inst t.rc_state = OK tp` by fs[step_inst_non_invoke] >>
  fs[inl_reach_aligned_def, inl_reach_active_def, inl_reach_guarded_def] >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (REPEAT_TCL CONJUNCTS_THEN assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  `inl_effect_request_scope D s.rc_taint s.rc_state (step_inst_base s.rc_inst s.rc_state)` by
    (simp[inl_effect_request_scope_def] >> rpt strip_tac >>
     `step_inst 0 C s.rc_inst s.rc_state = OK s'` by simp[step_inst_non_invoke] >>
     fs[inliner_guarded_taint_def] >> metis_tac[]) >>
  `inl_R lo D s.rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site)
      (w.rw_frame::w.rw_coframes) t.rc_state` by metis_tac[] >>
  `inl_reach_effect_inputs lo w.rw_sites w.rw_dyn s.rc_inst w.rw_frame.if_state
     t.rc_inst t.rc_state (step_inst_base s.rc_inst w.rw_frame.if_state) /\
   inl_effect_request_scope D s.rc_taint w.rw_frame.if_state
     (step_inst_base s.rc_inst w.rw_frame.if_state)` by simp[] >>
  drule_all inl_reach_effect_ok >>
  disch_then (qspecl_then [`s.rc_params`,`w.rw_occ_params`] strip_assume_tac) >>
  qexists_tac `sp` >>
  qpat_x_assum `step_inst_base s.rc_inst w.rw_frame.if_state = OK sp` mp_tac >>
  qpat_x_assum `LENGTH t.rc_state.vs_requests < LENGTH tp.vs_requests <=> _` mp_tac >>
  simp[step_inst_non_invoke]
QED

Theorem inl_reach_effect_post_ghosts[local]:
  inl_R lo D tn sites dyn ids (f::fs) t /\
  f.if_tvar = tn.t_var /\ inl_effect_outputs f fs i j /\
  j.inst_opcode = i.inst_opcode /\ i.inst_outputs = [v] /\ inst_wf i /\
  inl_reach_effect_inputs lo sites dyn i f.if_state j t (OK sp) /\
  step_inst_base i f.if_state = OK sp /\ step_inst_base j t = OK tp /\
  inl_effect_result lo D tn sites dyn ids f fs HP PG i (OK sp) (OK tp) /\
  EVERY (\g. inl_reach_frame_ghost sites dyn g tG tt.t_var) (f::fs) /\
  inl_reach_shared_taint tn tt /\ inl_reach_mem_taint lo sites dyn tn tt ==>
  let tn' = step_taint i f.if_state sp tn;
      tt' = step_taint j t tp tt;
      f' = f with <|if_state := sp with vs_inst_idx := k;
                    if_occ := occurrence_step f.if_owner HP f.if_occ i sp;
                    if_prov := step_prov PG f.if_prov i sp; if_tvar := tn'.t_var|>
  in inl_reach_shared_taint tn' tt' /\ inl_reach_mem_taint lo sites dyn tn' tt' /\
     EVERY (\g. inl_reach_frame_ghost sites dyn g (step_prov tPG tG j tp) tt'.t_var) (f'::fs)
Proof
  pure_rewrite_tac[LET_THM, EVERY_DEF] >> BETA_TAC >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule inl_reach_effect_opcodes >> strip_tac >>
  `j.inst_outputs = [f.if_var v]` by fs[inl_effect_outputs_def] >>
  `f.if_state.vs_call_ctx = t.vs_call_ctx /\ f.if_state.vs_outcomes = t.vs_outcomes` by
    fs[inl_R_def, LET_THM, ld_shared_agree_def] >>
  `sp.vs_outcomes = tp.vs_outcomes /\ sp.vs_returndata = tp.vs_returndata /\
   LIST_REL (request_agree_except D) sp.vs_requests tp.vs_requests` by
    fs[inl_effect_result_def, LET_THM, inl_R_def, ld_shared_agree_def] >>
  conj_tac >- (drule_all inl_reach_effect_shared >> simp[]) >>
  conj_tac >- (drule_all inl_reach_effect_mem >> simp[]) >>
  conj_tac >- (irule inl_reach_effect_top_ghost >> metis_tac[]) >>
  irule inl_reach_effect_coframe_ghost >> metis_tac[]
QED

Theorem inl_reach_effect_replay[local]:
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  inl_site_frame_position site f fs a /\ inl_at_activation vs C' a /\
  wf_function f.if_fn /\ ALL_DISTINCT (fn_labels a.ia_fn) /\
  active_inst f.if_fn i f.if_state /\
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  a.ia_inst.inst_opcode = i.inst_opcode /\
  step_inst 0 C i f.if_state = OK sp /\ step_inst fuel C' a.ia_inst a.ia_state = OK tp /\
  active_inst a.ia_fn nj (tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx) ==>
  ?ni. active_inst f.if_fn ni (sp with vs_inst_idx := SUC f.if_state.vs_inst_idx) /\
    ?a'. inl_at_activation vs C' a' /\ a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
      a'.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\ a'.ia_inst = nj /\
      inl_site_frame_position site (f with if_state := sp with vs_inst_idx := SUC f.if_state.vs_inst_idx) fs a'
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule_all inl_reach_effect_fetch >> strip_tac >> qexists_tac `ni` >> simp[] >>
  `~is_terminator i.inst_opcode /\ ~is_terminator a.ia_inst.inst_opcode /\
   i.inst_opcode <> INVOKE` by fs[MEM, is_terminator_def] >>
  drule_all inl_site_replay_next_activation >> strip_tac >>
  qexists_tac `b` >> simp[] >>
  `active_inst b.ia_fn b.ia_inst b.ia_state` by
    (fs[inl_at_activation_def] >> metis_tac[execution_prefix_active]) >>
  metis_tac[active_inst_block_lookup, optionTheory.SOME_11]
QED

Theorem inl_reach_next_effect:
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  inl_reach_aligned vs C C' lo D site s t w /\ inliner_guarded_taint D C vs /\
  wf_function s.rc_fn /\ ALL_DISTINCT (fn_labels t.rc_fn) /\
  inst_wf s.rc_inst /\ inst_wf t.rc_inst /\
  inl_effect_outputs w.rw_frame w.rw_coframes s.rc_inst t.rc_inst /\
  t.rc_inst.inst_opcode = s.rc_inst.inst_opcode /\ s.rc_inst.inst_outputs = [v] /\
  inl_reach_effect_inputs lo w.rw_sites w.rw_dyn
    s.rc_inst s.rc_state t.rc_inst t.rc_state (step_inst_base s.rc_inst s.rc_state) /\
  step_inst fuel C' t.rc_inst t.rc_state = OK tp /\
  active_inst t.rc_fn nj (tp with vs_inst_idx := SUC t.rc_state.vs_inst_idx) ==>
  ?sp ni w'. step_inst 0 C s.rc_inst s.rc_state = OK sp /\
    (LENGTH t.rc_state.vs_requests < LENGTH tp.vs_requests <=>
     LENGTH s.rc_state.vs_requests < LENGTH sp.vs_requests) /\
    inl_reach_aligned vs C C' lo D site
      (s with <|rc_state := sp with vs_inst_idx := SUC s.rc_state.vs_inst_idx;
           rc_inst := ni; rc_prov := step_prov s.rc_params s.rc_prov s.rc_inst sp;
           rc_taint := step_taint s.rc_inst s.rc_state sp s.rc_taint|>)
      (t with <|rc_state := tp with vs_inst_idx := SUC t.rc_state.vs_inst_idx;
           rc_inst := nj; rc_prov := step_prov t.rc_params t.rc_prov t.rc_inst tp;
           rc_taint := step_taint t.rc_inst t.rc_state tp t.rc_taint|>) w'
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule_all inl_reach_effect_request >> strip_tac >> qexists_tac `sp` >> simp[] >>
  qabbrev_tac `f = w.rw_frame` >> qabbrev_tac `fs = w.rw_coframes` >>
  qabbrev_tac `a = w.rw_activation` >> qabbrev_tac `sites = w.rw_sites` >>
  qabbrev_tac `dyn = w.rw_dyn` >>
  fs[inl_reach_aligned_def, inl_reach_active_def, inl_reach_guarded_def] >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (REPEAT_TCL CONJUNCTS_THEN assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  `a.ia_inst.inst_opcode = s.rc_inst.inst_opcode /\ wf_function f.if_fn /\
   ALL_DISTINCT (fn_labels a.ia_fn) /\ active_inst f.if_fn s.rc_inst f.if_state /\
   step_inst 0 C s.rc_inst f.if_state = OK sp /\ step_inst fuel C' a.ia_inst a.ia_state = OK tp /\
   active_inst a.ia_fn nj (tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx)` by simp[] >>
  `MEM s.rc_inst.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2]` by
    (qpat_assum `inl_reach_effect_inputs _ _ _ _ _ _ _ _`
       (irule o MATCH_MP inl_reach_effect_opcodes)) >>
  drule_all inl_reach_effect_replay >> strip_tac >> qexists_tac `ni` >>
  qabbrev_tac `sn = sp with vs_inst_idx := SUC s.rc_state.vs_inst_idx` >>
  qabbrev_tac `tnw = tp with vs_inst_idx := SUC t.rc_state.vs_inst_idx` >>
  qabbrev_tac `tn' = step_taint s.rc_inst s.rc_state sp s.rc_taint` >>
  qabbrev_tac `tt' = step_taint t.rc_inst t.rc_state tp t.rc_taint` >>
  qabbrev_tac `G' = step_prov s.rc_params s.rc_prov s.rc_inst sp` >>
  qabbrev_tac `H' = occurrence_step w.rw_owner w.rw_occ_params w.rw_occ s.rc_inst sp` >>
  qabbrev_tac `tG' = step_prov t.rc_params t.rc_prov t.rc_inst tp` >>
  qabbrev_tac `fp = f with <|if_state := sp; if_occ := H'; if_prov := G'; if_tvar := tn'.t_var|>` >>
  qabbrev_tac `fnw = fp with if_state := sn` >>
  qexists_tac `w with <|rw_frame := fnw; rw_occ := H'; rw_activation := a';
                        rw_coframes := fs; rw_sites := sites; rw_dyn := dyn|>` >>
  `~is_terminator s.rc_inst.inst_opcode /\ s.rc_inst.inst_opcode <> ALLOCA /\
   s.rc_inst.inst_opcode <> DALLOCA /\ s.rc_inst.inst_opcode <> ADD /\
   s.rc_inst.inst_opcode <> SUB` by fs[MEM, is_terminator_def] >>
  `inliner_allocation_fits vs C s.rc_inst s.rc_state` by
    simp[inliner_allocation_fits_def, dalloca_no_wrap_def] >>
  `active_inst s.rc_fn ni (sp with vs_inst_idx := SUC s.rc_state.vs_inst_idx)` by
    (qpat_x_assum `active_inst f.if_fn ni _` mp_tac >> simp[Abbr `sn`]) >>
  `guarded_frame_reachable vs C s.rc_stack s.rc_params G' tn' s.rc_fn ni sn` by
    (simp[Abbr `G'`, Abbr `tn'`, Abbr `sn`] >> drule_all guarded_frame_reachable_next >> simp[]) >>
  `occ_frame_reachable vs C s.rc_stack s.rc_params G' tn' s.rc_fn ni sn
    w.rw_next w.rw_owner w.rw_occ_stack w.rw_births w.rw_occ_params H'` by
    (simp[Abbr `G'`, Abbr `tn'`, Abbr `sn`, Abbr `H'`] >>
     drule_all occ_frame_reachable_next >> simp[occurrence_sites_step_def]) >>
  `occurrence_annotation_ok (dyn_floor C vs) w.rw_next w.rw_owner w.rw_occ_stack w.rw_births
    w.rw_occ_params H' s.rc_stack s.rc_params G' sn` by
    (simp[Abbr `G'`, Abbr `H'`, Abbr `sn`] >>
     drule occurrence_annotation_next >>
     disch_then (drule_at (Pos last)) >> simp[occurrence_sites_step_def]) >>
  `a'.ia_state = tnw` by
    (qpat_assum `a'.ia_state = _` mp_tac >> simp[Abbr `tnw`]) >>
  `inl_site_frame_position site fnw fs a'` by
    (qpat_x_assum `inl_site_frame_position site (f with if_state := _) fs a'` mp_tac >>
     Cases_on `fs` >> simp[inl_site_frame_position_def, Abbr `fnw`, Abbr `fp`, Abbr `sn`]) >>
  `MEM t.rc_inst.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2]` by
    asm_rewrite_tac[] >>
  `sp.vs_labels = s.rc_state.vs_labels /\ sp.vs_params = s.rc_state.vs_params /\
   sp.vs_fmp = s.rc_state.vs_fmp /\ sp.vs_inst_idx = s.rc_state.vs_inst_idx /\
   FDOM sp.vs_vars = FDOM s.rc_state.vs_vars UNION set s.rc_inst.inst_outputs` by
    (qpat_x_assum `MEM t.rc_inst.inst_opcode _` kall_tac >>
     drule_all inl_reach_effect_fields >> simp[]) >>
  drule_all_then strip_assume_tac inl_reach_effect_fields >>
  `inl_R lo D tn' sites dyn (inl_site_clone_ids site) (fp::fs) tp` by
    (qpat_assum `inl_effect_result _ _ _ _ _ _ _ _ _ _ _ _ _`
       (mp_tac o SIMP_RULE (srw_ss()) [inl_effect_result_def, LET_THM]) >>
     simp[Abbr `fp`, Abbr `tn'`, Abbr `G'`, Abbr `H'`]) >>
  `inl_R lo D tn' sites dyn (inl_site_clone_ids site) (fnw::fs) tnw` by
    (drule inl_R_next_inst >> simp[next_inst_def, GSYM ADD1, Abbr `fp`, Abbr `fnw`, Abbr `sn`, Abbr `tnw`]) >>
  `t.rc_inst.inst_outputs = MAP f.if_var s.rc_inst.inst_outputs` by
    fs[inl_effect_outputs_def] >>
  `inl_site_boundary vs C C' lo D site
    (JointConfig s.rc_stack s.rc_params G' tn' s.rc_fn ni sn [] FEMPTY [] [])
    w.rw_next w.rw_owner w.rw_occ_stack w.rw_births w.rw_occ_params H' fnw fs a'
    w.rw_suspended sites dyn` by
    (irule inl_reach_effect_boundary >> simp[] >>
     qexistsl_tac [`s.rc_prov`, `w.rw_occ`, `a`, `f`, `s.rc_inst`, `s.rc_state`, `s.rc_taint`] >>
     simp[Abbr `fnw`, Abbr `fp`, Abbr `sn`, Abbr `tnw`, inl_effect_outputs_def]) >>
  `inl_reach_effect_inputs lo sites dyn s.rc_inst f.if_state t.rc_inst t.rc_state (OK sp) /\
   step_inst_base s.rc_inst f.if_state = OK sp /\
   EVERY (\g. inl_reach_frame_ghost sites dyn g t.rc_prov t.rc_taint.t_var) (f::fs) /\
   inl_R lo D s.rc_taint sites dyn (inl_site_clone_ids site) (f::fs) t.rc_state` by
    (conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
     qpat_assum `a.ia_state = t.rc_state` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  `inl_reach_shared_taint tn' tt' /\ inl_reach_mem_taint lo sites dyn tn' tt' /\
   EVERY (\g. inl_reach_frame_ghost sites dyn g tG' tt'.t_var) (fnw::fs)` by
    (drule_all inl_reach_effect_post_ghosts >>
     disch_then (qspecl_then [`t.rc_params`,`SUC s.rc_state.vs_inst_idx`] mp_tac) >>
     simp[LET_THM, Abbr `fnw`, Abbr `fp`, Abbr `sn`, Abbr `G'`, Abbr `H'`,
          Abbr `tn'`, Abbr `tt'`, Abbr `tG'`]) >>
  qpat_assum `EVERY _ (fnw::fs)`
    (strip_assume_tac o SIMP_RULE bool_ss [EVERY_DEF]) >>
  simp[] >> simp[Abbr `sn`]
QED

(* Continue from the same effect witnesses used for the request observation. *)
Theorem inl_reach_next_effect_post:
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  inl_reach_aligned vs C C' lo D site s t w /\ inliner_guarded_taint D C vs /\
  wf_function s.rc_fn /\ ALL_DISTINCT (fn_labels t.rc_fn) /\
  inst_wf s.rc_inst /\ inst_wf t.rc_inst /\
  inl_effect_outputs w.rw_frame w.rw_coframes s.rc_inst t.rc_inst /\
  t.rc_inst.inst_opcode = s.rc_inst.inst_opcode /\ s.rc_inst.inst_outputs = [v] /\
  inl_reach_effect_inputs lo w.rw_sites w.rw_dyn
    s.rc_inst s.rc_state t.rc_inst t.rc_state (step_inst_base s.rc_inst s.rc_state) /\
  step_inst fuel C' t.rc_inst t.rc_state = OK tp /\
  active_inst t.rc_fn nj (tp with vs_inst_idx := SUC t.rc_state.vs_inst_idx) ==>
  ?sp ni. step_inst 0 C s.rc_inst s.rc_state = OK sp /\
    (LENGTH t.rc_state.vs_requests < LENGTH tp.vs_requests <=>
     LENGTH s.rc_state.vs_requests < LENGTH sp.vs_requests) /\
    inl_reach_ordinary_post vs C C' lo D site s t w
      (s with <|rc_state := sp with vs_inst_idx := SUC s.rc_state.vs_inst_idx;
           rc_inst := ni; rc_prov := step_prov s.rc_params s.rc_prov s.rc_inst sp;
           rc_taint := step_taint s.rc_inst s.rc_state sp s.rc_taint|>)
      (t with <|rc_state := tp with vs_inst_idx := SUC t.rc_state.vs_inst_idx;
           rc_inst := nj; rc_prov := step_prov t.rc_params t.rc_prov t.rc_inst tp;
           rc_taint := step_taint t.rc_inst t.rc_state tp t.rc_taint|>)
      (occurrence_step w.rw_owner w.rw_occ_params w.rw_occ s.rc_inst sp)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule_all inl_reach_effect_request >> strip_tac >> qexists_tac `sp` >> simp[] >>
  qabbrev_tac `f = w.rw_frame` >> qabbrev_tac `a = w.rw_activation` >>
  fs[inl_reach_aligned_def, inl_reach_active_def, inl_reach_guarded_def] >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (REPEAT_TCL CONJUNCTS_THEN assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  `MEM s.rc_inst.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2]` by
    (qpat_assum `inl_reach_effect_inputs _ _ _ _ _ _ _ _`
       (irule o MATCH_MP inl_reach_effect_opcodes)) >>
  `a.ia_inst.inst_opcode = s.rc_inst.inst_opcode /\ wf_function f.if_fn /\
   ALL_DISTINCT (fn_labels a.ia_fn) /\ active_inst f.if_fn s.rc_inst f.if_state /\
   step_inst 0 C s.rc_inst f.if_state = OK sp /\ step_inst fuel C' a.ia_inst a.ia_state = OK tp /\
   active_inst a.ia_fn nj (tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx)` by simp[] >>
  drule_all inl_reach_effect_replay >> strip_tac >> qexists_tac `ni` >>
  (* Use the actual post states and next fetch, with no change of activation. *)
  qabbrev_tac `sn = sp with vs_inst_idx := SUC s.rc_state.vs_inst_idx` >>
  qabbrev_tac `un = tp with vs_inst_idx := SUC t.rc_state.vs_inst_idx` >>
  qabbrev_tac `tn' = step_taint s.rc_inst s.rc_state sp s.rc_taint` >>
  qabbrev_tac `tt' = step_taint t.rc_inst t.rc_state tp t.rc_taint` >>
  qabbrev_tac `G' = step_prov s.rc_params s.rc_prov s.rc_inst sp` >>
  qabbrev_tac `H' = occurrence_step w.rw_owner w.rw_occ_params w.rw_occ s.rc_inst sp` >>
  qabbrev_tac `tG' = step_prov t.rc_params t.rc_prov t.rc_inst tp` >>
  qabbrev_tac `fp = f with <|if_state := sp; if_occ := H'; if_prov := G'; if_tvar := tn'.t_var|>` >>
  qabbrev_tac `fnw = fp with if_state := sn` >>
  `a' = a with <|ia_state := un; ia_inst := nj|>` by
    simp[inl_activation_component_equality, Abbr `un`] >>
  `inl_site_frame_position site fnw w.rw_coframes a'` by
    (qpat_x_assum `inl_site_frame_position site (f with if_state := _) _ a'` mp_tac >>
     Cases_on `w.rw_coframes` >> simp[inl_site_frame_position_def, Abbr `fnw`, Abbr `fp`, Abbr `sn`]) >>
  `~is_terminator s.rc_inst.inst_opcode /\ s.rc_inst.inst_opcode <> ALLOCA /\
   s.rc_inst.inst_opcode <> DALLOCA /\ s.rc_inst.inst_opcode <> ADD /\
   s.rc_inst.inst_opcode <> SUB` by fs[MEM, is_terminator_def] >>
  `inliner_allocation_fits vs C s.rc_inst s.rc_state` by
    simp[inliner_allocation_fits_def, dalloca_no_wrap_def] >>
  `active_inst s.rc_fn ni (sp with vs_inst_idx := SUC s.rc_state.vs_inst_idx)` by
    (qpat_x_assum `active_inst f.if_fn ni _` mp_tac >> simp[Abbr `sn`]) >>
  `guarded_frame_reachable vs C s.rc_stack s.rc_params G' tn' s.rc_fn ni sn` by
    (simp[Abbr `G'`, Abbr `tn'`, Abbr `sn`] >> drule_all guarded_frame_reachable_next >> simp[]) >>
  `occ_frame_reachable vs C s.rc_stack s.rc_params G' tn' s.rc_fn ni sn
    w.rw_next w.rw_owner w.rw_occ_stack w.rw_births w.rw_occ_params H'` by
    (simp[Abbr `G'`, Abbr `tn'`, Abbr `sn`, Abbr `H'`] >>
     drule_all occ_frame_reachable_next >> simp[occurrence_sites_step_def]) >>
  `occurrence_annotation_ok (dyn_floor C vs) w.rw_next w.rw_owner w.rw_occ_stack w.rw_births
    w.rw_occ_params H' s.rc_stack s.rc_params G' sn` by
    (simp[Abbr `G'`, Abbr `H'`, Abbr `sn`] >>
     drule occurrence_annotation_next >>
     disch_then (drule_at (Pos last)) >> simp[occurrence_sites_step_def]) >>
  `sp.vs_labels = s.rc_state.vs_labels /\ sp.vs_params = s.rc_state.vs_params /\
   sp.vs_fmp = s.rc_state.vs_fmp /\ sp.vs_inst_idx = s.rc_state.vs_inst_idx /\
   FDOM sp.vs_vars = FDOM s.rc_state.vs_vars UNION set s.rc_inst.inst_outputs` by
    (drule_all inl_reach_effect_fields >> simp[]) >>
  `MEM t.rc_inst.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2]` by asm_rewrite_tac[] >>
  drule_all_then strip_assume_tac inl_reach_effect_fields >>
  `inl_R lo D tn' w.rw_sites w.rw_dyn (inl_site_clone_ids site) (fp::w.rw_coframes) tp` by
    (qpat_assum `inl_effect_result _ _ _ _ _ _ _ _ _ _ _ _ _`
       (mp_tac o SIMP_RULE (srw_ss()) [inl_effect_result_def, LET_THM]) >>
     simp[Abbr `fp`, Abbr `tn'`, Abbr `G'`, Abbr `H'`]) >>
  `inl_R lo D tn' w.rw_sites w.rw_dyn (inl_site_clone_ids site) (fnw::w.rw_coframes) un` by
    (drule inl_R_next_inst >> simp[next_inst_def, GSYM ADD1, Abbr `fp`, Abbr `fnw`, Abbr `sn`, Abbr `un`]) >>
  `inl_reach_effect_inputs lo w.rw_sites w.rw_dyn s.rc_inst f.if_state t.rc_inst t.rc_state (OK sp) /\
   step_inst_base s.rc_inst f.if_state = OK sp /\
   EVERY (\g. inl_reach_frame_ghost w.rw_sites w.rw_dyn g t.rc_prov t.rc_taint.t_var) (f::w.rw_coframes) /\
   inl_R lo D s.rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site) (f::w.rw_coframes) t.rc_state` by
    (conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
     qpat_assum `a.ia_state = t.rc_state` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  `inl_reach_shared_taint tn' tt' /\ inl_reach_mem_taint lo w.rw_sites w.rw_dyn tn' tt' /\
   EVERY (\g. inl_reach_frame_ghost w.rw_sites w.rw_dyn g tG' tt'.t_var) (fnw::w.rw_coframes)` by
    (drule_all inl_reach_effect_post_ghosts >>
     disch_then (qspecl_then [`t.rc_params`,`SUC s.rc_state.vs_inst_idx`] mp_tac) >>
     simp[LET_THM, Abbr `fnw`, Abbr `fp`, Abbr `sn`, Abbr `G'`, Abbr `H'`,
          Abbr `tn'`, Abbr `tt'`, Abbr `tG'`]) >>
  `EVERY (\g. inl_available g.if_var g.if_state un) (fnw::w.rw_coframes)` by
    (`!m:(string, bytes32) fmap. !k. IS_SOME (FLOOKUP m k) <=> k IN FDOM m` by
       (rpt gen_tac >> simp[FLOOKUP_DEF] >> IF_CASES_TAC >> simp[]) >>
     `t.rc_inst.inst_outputs = [f.if_var v]` by fs[inl_effect_outputs_def] >>
     qpat_x_assum `EVERY (\g. inl_available _ _ _) (f::w.rw_coframes)` mp_tac >>
     simp[EVERY_MEM, inl_available_def, lookup_var_def,
          Abbr `fnw`, Abbr `fp`, Abbr `sn`, Abbr `un`] >>
     rpt (pop_assum kall_tac) >> metis_tac[]) >>
  (* Identify the replay records with the canonical ordinary-post witness. *)
  `fnw = f with <|if_state := sn; if_occ := H'; if_prov := G'; if_tvar := tn'.t_var|>` by
    simp[Abbr `fnw`, Abbr `fp`] >>
  `inl_available f.if_var sn un /\ EVERY (\g. inl_available g.if_var g.if_state un) w.rw_coframes` by
    (qpat_x_assum `EVERY (\g. inl_available _ _ _) (fnw::w.rw_coframes)` mp_tac >>
     simp[Abbr `fnw`, Abbr `fp`]) >>
  qpat_assum `EVERY (\g. inl_reach_frame_ghost _ _ _ _ _) (fnw::w.rw_coframes)`
    (strip_assume_tac o SIMP_RULE bool_ss [EVERY_DEF]) >>
  simp[inl_reach_ordinary_post_def, inl_reach_ordinary_witness_def, LET_THM,
       inl_reach_guarded_def, inl_reach_active_def] >>
  qpat_x_assum `inl_at_activation vs C' a'` mp_tac >>
  qpat_x_assum `inl_site_frame_position site fnw _ a'` mp_tac >>
  qpat_x_assum `inl_R _ _ _ _ _ _ (fnw::w.rw_coframes) _` mp_tac >>
  qpat_x_assum `inl_reach_frame_ghost _ _ fnw _ _` mp_tac >>
  simp[Abbr `sn`, Abbr `un`]
QED
