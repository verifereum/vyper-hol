Theory createRulesSourceCutTrialWalk
Ancestors
  createRulesSourceCutTrialStorage createRulesSourceCutTrialDispatch
  exprLoweringProps loweringStateRelDefs bodyPtrDefs ghostPcTransportPtr
  venomInst venomExecSemantics venomState venomMemDefs ptrDiscipline
  unitMemInv unitTransformDefs contextCodegenRel codegenRel
  vyperStorageFootprint memoryValueDefs valueEncodingProps
  words finite_map arithmetic list option pred_set

(* A chosen result changes the output register and advances the cursor.
   The source state is the same state on both sides of the step. *)
Theorem frozen_source_word_output_trial:
  stmt_state_rel H ctx f cenv cx ef s /\
  ghost_inv_at D 0 NONE cenv cx ef G tn s /\
  storage_well_formed_on cx ef (FST H) /\
  not_local_ptr cenv ef.scopes out /\
  cenv.ce_return_pc = NONE ==>
  !w.
  let t = update_var out w s with vs_inst_idx := SUC s.vs_inst_idx in
  let Gn = DRESTRICT G (COMPL {out}) in
  let tnn = tn with t_var := tn.t_var |+ (out,{}) in
    stmt_state_rel H ctx f cenv cx ef t /\
    ghost_inv_at D 0 NONE cenv cx ef Gn tnn t /\
    storage_well_formed_on cx ef (FST H) /\
    (!p k. p <> out ==> (ptr_covers Gn tnn p t k <=> ptr_covers G tn p s k))
Proof
  strip_tac >> qx_gen_tac `w` >> PURE_REWRITE_TAC[LET_THM] >> BETA_TAC >>
  qabbrev_tac `post = update_var out w s with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `tnn = tn with t_var := tn.t_var |+ (out,{})` >>
  `stmt_state_rel H ctx f cenv cx ef post` by
    simp[Abbr `post`,stmt_state_rel_inst_idx,stmt_state_rel_update_var] >>
  `!p. p <> out ==> lookup_var p post = lookup_var p s` by
    simp[Abbr `post`,update_var_def,lookup_var_def,FLOOKUP_UPDATE] >>
  `!p k. p <> out ==>
      (ptr_covers (DRESTRICT G (COMPL {out})) tnn p post k <=> ptr_covers G tn p s k)` by
    simp[ptr_covers_def,Abbr `tnn`,op_taint_def,FLOOKUP_DRESTRICT,FLOOKUP_UPDATE] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  reverse conj_tac >- simp[] >>
  qpat_x_assum `ghost_inv_at _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ghost_inv_at_def]) >>
  PURE_REWRITE_TAC[ghost_inv_at_def] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `p <> out` by
        (strip_tac >> gvs[] >>
         qpat_x_assum `not_local_ptr _ _ _` mp_tac >>
         simp[not_local_ptr_def] >> metis_tac[]) >>
      qpat_x_assum `!n e p k. _ ==> _`
        (qspecl_then [`name`,`entry`,`p`,`sz`] mp_tac) >>
      simp[] >>
      `post.vs_memory = s.vs_memory /\ tnn.t_mem = tn.t_mem` by
        simp[Abbr `post`,Abbr `tnn`,update_var_def] >>
      simp[]) >>
  fs[Abbr `post`,Abbr `tnn`,allocas_from_def,stor_taint_ok_at_def,update_var_def,return_buf_ptr_def]
QED

Theorem frozen_storage_load_metadata_trial:
  (inst.inst_opcode = SLOAD \/ inst.inst_opcode = TLOAD) /\
  inst.inst_operands = [key] /\ inst.inst_outputs = [out] /\
  tn.t_stor = {} /\ tn.t_trans = {} ==>
  step_prov PG G inst (update_var out w s) = DRESTRICT G (COMPL {out}) /\
  step_taint inst s (update_var out w s) tn =
    tn with t_var := tn.t_var |+ (out,{})
Proof
  strip_tac >>
  `!k. key_taint {} k = {}` by simp[key_taint_def,EXTENSION] >>
  `new_site_bytes s (update_var out w s) = {}` by
    (simp[new_site_bytes_def,update_var_def,EXTENSION] >>
     rpt strip_tac >> gvs[FLOOKUP_DEF]) >>
  `range_bytes [] = {}` by simp[range_bytes_def,EXTENSION] >>
  Cases_on `eval_operand key s` >>
  gvs[step_prov_def,out_prov_def,set_prov_def,step_taint_def,out_taint_def,
      set_var_taint_def,mem_taint_def,step_writes_def,
      source_memory_write_ranges_def,written_taint_def,
      adopt_reset_def,store_taint_def,imm_taint_def,update_var_def,
      taint_component_equality] >>
  simp[key_taint_def,EXTENSION]
QED

Definition trial_walk_step_def:
  trial_walk_step ctx choose inst s =
    if inst.inst_opcode = SLOAD \/ inst.inst_opcode = TLOAD then
      (case (eval_operands inst.inst_operands s,inst.inst_outputs) of
         (SOME [_],[out]) => SOME (update_var out (choose s.vs_inst_idx) s
                                   with vs_inst_idx := SUC s.vs_inst_idx)
       | _ => NONE)
    else
      (case step_inst 0 ctx inst s of
         OK t => SOME (t with vs_inst_idx := SUC s.vs_inst_idx)
       | _ => NONE)
End

Definition trial_walk_trace_def:
  (trial_walk_trace ctx choose [] s = []) /\
  (trial_walk_trace ctx choose (i::is) s =
     (i,s) :: case trial_walk_step ctx choose i s of
       NONE => []
     | SOME t => trial_walk_trace ctx choose is t)
End

Theorem frozen_storage_load_step_trial:
  (inst.inst_opcode = SLOAD \/ inst.inst_opcode = TLOAD) /\
  inst.inst_operands = [key] /\ inst.inst_outputs = [out] /\
  eval_operand key s = SOME slot /\
  stmt_state_rel H ctx f cenv cx ef s /\
  ghost_inv_at D 0 NONE cenv cx ef G tn s /\
  storage_well_formed_on cx ef (FST H) /\
  not_local_ptr cenv ef.scopes out /\ cenv.ce_return_pc = NONE /\
  tn.t_stor = {} /\ tn.t_trans = {} ==>
  ?t.
    trial_walk_step ctx choose inst s = SOME t /\
    stmt_state_rel H ctx f cenv cx ef t /\
    ghost_inv_at D 0 NONE cenv cx ef
      (step_prov PG G inst t) (step_taint inst s t tn) t /\
    storage_well_formed_on cx ef (FST H) /\ t.vs_memory = s.vs_memory /\
    t.vs_alloca_next = s.vs_alloca_next /\ t.vs_fmp = s.vs_fmp /\
    t.vs_initial_fmp = s.vs_initial_fmp
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all (GEN_ALL frozen_source_word_output_trial) >>
  disch_then (qspec_then `choose s.vs_inst_idx : bytes32` mp_tac) >>
  simp[] >>
  qabbrev_tac `u = update_var out (choose s.vs_inst_idx) s` >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qexists_tac `u with vs_inst_idx := SUC s.vs_inst_idx` >>
  conj_tac >- fs[trial_walk_step_def,eval_operands_def,Abbr `u`] >>
  `step_prov PG G inst (u with vs_inst_idx := SUC s.vs_inst_idx) =
       step_prov PG G inst u /\
   step_taint inst s (u with vs_inst_idx := SUC s.vs_inst_idx) tn =
       step_taint inst s u tn` by
    simp[step_prov_inst_idx,step_taint_inst_idx_right] >>
  `step_prov PG G inst u = DRESTRICT G (COMPL {out}) /\
   step_taint inst s u tn = tn with t_var := tn.t_var |+ (out,{})` by
    (simp[Abbr `u`] >> metis_tac[frozen_storage_load_metadata_trial]) >>
  gvs[Abbr `u`,update_var_def]
QED
