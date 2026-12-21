Theory o1CodeEndSsaTransport
Ancestors
  makeSsaCurrentPlacementDefs makeSsaCurrentInputOk
  o1ContractMakeSsaReplay o1ContractMakeSsaPresort o1ContractMakeSsaPresortDefs
  makeSsaPresortLockstep makeSsaOrderFrame makeSsaOrderCtx makeSsaOrder
  o1LabelFlowRetention stateFrame finite_map callLayoutDefs
  o1FrameLockstep o1ContractMakeSsa o1PassContract
  venomPassSchedule unitTransformDefs
  concretizePtrCoverageStaticMemReachability frameRawProjection
  o1CodeEndSsaProtectedCleanup o1CodeEndSsaTraceOwnership o1CodeEndSsaRead
  o1LabelFlowMiddleSsa o1MakeSsaOwnership o1MakeSsaVisitTrace
  makeSsaCurrentLockstep makeSsaCurrentWfSsa makeSsaCurrentTreeTrace makeSsaDefs
  codegenSymRel venomInst venomWf venomState list pair pred_set

Theorem code_end_ssa_runtime_owner:
  current_wf_phi_context supply f renamed supply' A H events /\
  make_ssa_input_ok f /\ fn_entry_label f = SOME entry /\
  (!x. code_end_var f x ==> ?d op. MEM d (fn_insts f) /\
    d.inst_opcode = ADD /\ d.inst_operands = [Label "code_end"; op] /\
    d.inst_outputs = [x] /\
    (!k. MEM k (fn_insts f) /\ MEM x k.inst_outputs ==> k = d) /\
    (!bb j. MEM bb f.fn_blocks /\ MEM j bb.bb_instructions /\
      MEM (Var x) j.inst_operands ==>
      j.inst_opcode = CODECOPY /\
      (?dst sz. j.inst_operands = [dst; Var x; sz] /\
        dst <> Var x /\ sz <> Var x) /\
      ?a b. bb.bb_instructions = a ++ [d;j] ++ b)) /\
  g = f with fn_blocks :=
    simplify_current_phis_if (blocks_have_leading_phi f.fn_blocks) renamed /\
  code_end_var g n /\ MEM (token,v,n) H ==>
  code_end_var f v
Proof
  strip_tac >>
  qpat_x_assum `current_wf_phi_context _ _ _ _ _ _ _` mp_tac >>
  simp[current_wf_phi_context_def, current_wf_precleanup_certificate_def] >>
  strip_tac >> gvs[] >>
  drule (cj 1 current_tree_trace_projection) >> strip_tac >>
  qabbrev_tac `ve = SND (visit_blocks [] si
    (init_current_rename_state (compute_defs (MAP THE (FILTER IS_SOME
      (MAP (\lbl. lookup_block lbl f.fn_blocks) (current_dom_postorder f))))))
    ins (current_succ_map f) (current_dom_tree f))` >>
  `visit_blocks [] si
    (init_current_rename_state (compute_defs (MAP THE (FILTER IS_SOME
      (MAP (\lbl. lookup_block lbl f.fn_blocks) (current_dom_postorder f))))))
    ins (current_succ_map f) (current_dom_tree f) = ((ctrs,supply',renamed),ve)` by
    (simp[Abbr `ve`] >> metis_tac[visit_erasure, PAIR, FST]) >>
  drule_all prepared_actual_tree >> strip_tac >>
  drule_all prepared_visit_common_owner >>
  disch_then (qx_choose_then `Hf` strip_assume_tac) >>
  `EVERY (\e. LIST_REL (\i j. LIST_REL (\v n. (n,v) IN Hf)
      i.inst_outputs j.inst_outputs) e.sve_before e.sve_after) ve` by
    (simp[EVERY_MEM] >> metis_tac[]) >>
  `(n,v) IN Hf` by
    (drule_all code_end_actual_trace_owner_alignment >> simp[]) >>
  `?x. (n,x) IN Hf /\ code_end_var f x` by
    (irule (cj 1 code_end_ssa_protected_facts) >>
     goal_assum $ drule_at Any >> simp[] >> metis_tac[]) >>
  `x = v` by metis_tac[current_name_owner_unique] >> gvs[]
QED

Theorem code_end_ssa_read_reflect[local]:
  current_wf_phi_context supply f renamed supply' A H events /\
  make_ssa_input_ok f /\ fn_entry_label f = SOME entry /\
  (!x. code_end_var f x ==> ?d op. MEM d (fn_insts f) /\
    d.inst_opcode = ADD /\ d.inst_operands = [Label "code_end"; op] /\
    d.inst_outputs = [x] /\
    (!k. MEM k (fn_insts f) /\ MEM x k.inst_outputs ==> k = d) /\
    (!bb j. MEM bb f.fn_blocks /\ MEM j bb.bb_instructions /\
      MEM (Var x) j.inst_operands ==>
      j.inst_opcode = CODECOPY /\
      (?dst sz. j.inst_operands = [dst; Var x; sz] /\
        dst <> Var x /\ sz <> Var x) /\
      ?a b. bb.bb_instructions = a ++ [d;j] ++ b)) /\
  g = f with fn_blocks :=
    simplify_current_phis_if (blocks_have_leading_phi f.fn_blocks) renamed /\
  ctx_bisim C C' /\
  current_lockstep_rel f g A renamed H events p (i,s) sg (j,t) /\
  j.inst_opcode = CODECOPY /\ j.inst_operands = [dst; Var n; sz] /\
  code_end_var g n /\ eval_operand (Var n) t = SOME w ==>
  ?a v b. i.inst_opcode = CODECOPY /\ i.inst_operands = [a; Var v; b] /\
    code_end_var f v /\ eval_operand (Var v) s = SOME w /\
    execution_frame t = execution_frame s
Proof
  strip_tac >>
  `?eb. entry_block f = SOME eb` by
    fs[fn_entry_label_def, AllCaseEqs()] >>
  drule_all code_end_ssa_paired_read >> strip_tac >>
  drule_all code_end_ssa_runtime_owner >> strip_tac >>
  `execution_frame t = execution_frame s` by
    (fs[current_lockstep_rel_def, makeSsaCurrentCutInvTheory.current_cut_inv_def,
        o1FrameLockstepTheory.state_rel_def]) >>
  metis_tac[]
QED

Theorem code_end_ssa_presort_certified[local]:
  o1_ctx_shape C /\ EVERY make_ssa_input_ok C.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\
  LIST_REL make_ssa_presort_run C.ctx_functions C'.ctx_functions /\
  EVERY (\f. !x. code_end_var f x ==> ?d op. MEM d (fn_insts f) /\
    d.inst_opcode = ADD /\ d.inst_operands = [Label "code_end"; op] /\
    d.inst_outputs = [x] /\
    (!k. MEM k (fn_insts f) /\ MEM x k.inst_outputs ==> k = d) /\
    (!bb j. MEM bb f.fn_blocks /\ MEM j bb.bb_instructions /\
      MEM (Var x) j.inst_operands ==>
      j.inst_opcode = CODECOPY /\
      (?dst sz. j.inst_operands = [dst; Var x; sz] /\
        dst <> Var x /\ sz <> Var x) /\
      ?a b. bb.bb_instructions = a ++ [d;j] ++ b)) C.ctx_functions ==>
  code_end_certified_ctx
    (\f g pos R. !p i s sg j t dst n sz w.
      R p (i,s) sg (j,t) /\ j.inst_opcode = CODECOPY /\
      j.inst_operands = [dst; Var n; sz] /\ code_end_var g n /\
      eval_operand (Var n) t = SOME w ==>
      ?a v b. i.inst_opcode = CODECOPY /\ i.inst_operands = [a; Var v; b] /\
        code_end_var f v /\ eval_operand (Var v) s = SOME w /\
        execution_frame t = execution_frame s) L C C'
Proof
  strip_tac >>
  `EVERY make_ssa_precondition C.ctx_functions` by
    fs[EVERY_MEM, make_ssa_input_ok_iff_precondition] >>
  `ctx_bisim C C'` by metis_tac[make_ssa_stage_presort_bisim] >>
  asm_simp_tac bool_ss [code_end_certified_ctx_def] >>
  rewrite_tac[LIST_REL_EL_EQN] >> conj_tac
  >- metis_tac[LIST_REL_LENGTH] >>
  gen_tac >> strip_tac >>
  qabbrev_tac `f = EL n C.ctx_functions` >>
  qabbrev_tac `g = EL n C'.ctx_functions` >>
  `MEM f C.ctx_functions` by simp[Abbr `f`, EL_MEM] >>
  `o1_fn_shape C f /\ make_ssa_input_ok f` by
    metis_tac[o1_ctx_shape_def, EVERY_MEM] >>
  `make_ssa_precondition f` by fs[make_ssa_input_ok_iff_precondition] >>
  `make_ssa_presort_run f g` by fs[Abbr `f`, Abbr `g`, LIST_REL_EL_EQN] >>
  `fn_inst_wf f /\ wf_function f /\ first_block_no_preds f /\
   first_block_no_phi f` by fs[o1_fn_shape_def] >>
  `?eb. entry_block f = SOME eb` by
    (Cases_on `f.fn_blocks` >>
     fs[wf_function_def, fn_has_entry_def, entry_block_def]) >>
  qpat_x_assum `make_ssa_presort_run f g`
    (strip_assume_tac o REWRITE_RULE [make_ssa_presort_run_def]) >>
  mp_tac (Q.INST [`fn` |-> `f`, `fn0` |-> `g`, `fn'` |-> `ordered_fn g`]
    make_ssa_presort_entry_shape) >> asm_simp_tac bool_ss [] >> strip_tac >>
  drule_all make_ssa_presort_phi_context >>
  disch_then (qx_choose_then `renamed` strip_assume_tac) >>
  BETA_TAC >> conj_tac
  >- gvs[] >>
  qexistsl [`make_ssa_pos f g`,
    `current_lockstep_rel f g A renamed H events`] >>
  asm_simp_tac bool_ss [make_ssa_pos_suc] >> conj_tac
  >- (irule make_ssa_presort_lockstep_sim >> metis_tac[]) >>
  rpt strip_tac >> irule code_end_ssa_read_reflect >>
  goal_assum $ drule_at Any >> simp[] >>
  fs[EVERY_MEM, fn_entry_label_def] >> metis_tac[MEM_EL]
QED

Theorem code_end_ssa_stage_read_origin:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_input_ok C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  EVERY (\f. !x. code_end_var f x ==> ?d op. MEM d (fn_insts f) /\
    d.inst_opcode = ADD /\ d.inst_operands = [Label "code_end"; op] /\
    d.inst_outputs = [x] /\
    (!k. MEM k (fn_insts f) /\ MEM x k.inst_outputs ==> k = d) /\
    (!bb j. MEM bb f.fn_blocks /\ MEM j bb.bb_instructions /\
      MEM (Var x) j.inst_operands ==>
      j.inst_opcode = CODECOPY /\
      (?dst sz. j.inst_operands = [dst; Var x; sz] /\
        dst <> Var x /\ sz <> Var x) /\
      ?a b. bb.bb_instructions = a ++ [d;j] ++ b)) C.ctx_functions /\
  raw_reachable vs C' g j t /\
  j.inst_opcode = CODECOPY /\ j.inst_operands = [dst; Var x; sz] /\
  code_end_var g x /\ eval_operand (Var x) t = SOME w ==>
  ?f i s a v b.
    raw_reachable vs C f i s /\
    i.inst_opcode = CODECOPY /\ i.inst_operands = [a; Var v; b] /\
    code_end_var f v /\ eval_operand (Var v) s = SOME w /\
    execution_frame t = execution_frame s
Proof
  strip_tac >>
  `EVERY make_ssa_precondition C.ctx_functions` by
    fs[EVERY_MEM, make_ssa_input_ok_iff_precondition] >>
  drule_all make_ssa_stage_presort >> strip_tac >>
  drule_all code_end_ssa_presort_certified >>
  disch_then (qspec_then `vs.vs_labels` assume_tac) >>
  drule ptr_raw_reachable_frame >> strip_tac >>
  `EVERY (\f. wf_function f /\ fn_inst_wf f /\ wf_ssa f) C0.ctx_functions` by
    metis_tac[make_ssa_presort_wf] >>
  `~is_param_opcode j.inst_opcode` by simp[is_param_opcode_iff] >>
  qpat_x_assum `C' = ordered_ctx C0` SUBST_ALL_TAC >>
  drule_all make_ssa_order_frame_observe >> strip_tac >>
  rename1 `g = ordered_fn g0` >>
  rename1 `frame_reachable F vs C0 stk0 PG G0 tn0 g0 j t0` >>
  `code_end_var g0 x` by
    (irule code_end_var_instruction_subset >>
     qexists_tac `g` >> simp[fn_insts_def]) >>
  `execution_frame t = execution_frame t0` by fs[state_rel_def] >>
  `eval_operand (Var x) t0 = SOME w` by
    (fs[state_rel_def, vars_rel_def, FLOOKUP_FUN_FMAP, eval_operand_def] >>
     qpat_assum `!y. MEM y (operand_vars j.inst_operands) ==> _`
       (qspec_then `x` mp_tac) >> simp[MEM_operand_vars_eq_Var]) >>
  drule_all code_end_frame_reachable_certified >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by
    fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  drule_all frame_reachable_raw >> strip_tac >>
  qpat_assum `(\f g pos R. _) _ g0 pos R`
    (mp_tac o BETA_RULE) >>
  disch_then (qspecl_then [`p`, `inst`, `s`, `sg`, `j`, `t0`,
    `dst`, `x`, `sz`, `w`] mp_tac) >> asm_simp_tac bool_ss [] >> strip_tac >>
  qexistsl [`fn`, `inst`, `s`, `a`, `v`, `b`] >> asm_simp_tac bool_ss [] >>
  metis_tac[]
QED

Theorem code_end_ssa_stage_bound_under_requests:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_input_ok C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  EVERY (\f. !x. code_end_var f x ==> ?d op. MEM d (fn_insts f) /\
    d.inst_opcode = ADD /\ d.inst_operands = [Label "code_end"; op] /\
    d.inst_outputs = [x] /\
    (!k. MEM k (fn_insts f) /\ MEM x k.inst_outputs ==> k = d) /\
    (!bb j. MEM bb f.fn_blocks /\ MEM j bb.bb_instructions /\
      MEM (Var x) j.inst_operands ==>
      j.inst_opcode = CODECOPY /\
      (?dst sz. j.inst_operands = [dst; Var x; sz] /\
        dst <> Var x /\ sz <> Var x) /\
      ?a b. bb.bb_instructions = a ++ [d;j] ++ b)) C.ctx_functions /\
  code_end_offset_ok (\ctx fn inst s. raw_reachable vs ctx fn inst s /\ P s.vs_requests) C ==>
  code_end_offset_ok (\ctx fn inst s. raw_reachable vs ctx fn inst s /\ P s.vs_requests) C'
Proof
  strip_tac >> simp[code_end_offset_ok_def] >> rpt strip_tac >>
  drule_all code_end_ssa_stage_read_origin >> strip_tac >>
  drule execution_frame_fields >> strip_tac >>
  fs[code_end_offset_ok_def] >> metis_tac[]
QED

Theorem code_end_ssa_stage_bound:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_input_ok C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  EVERY (\f. !x. code_end_var f x ==> ?d op. MEM d (fn_insts f) /\
    d.inst_opcode = ADD /\ d.inst_operands = [Label "code_end"; op] /\
    d.inst_outputs = [x] /\
    (!k. MEM k (fn_insts f) /\ MEM x k.inst_outputs ==> k = d) /\
    (!bb j. MEM bb f.fn_blocks /\ MEM j bb.bb_instructions /\
      MEM (Var x) j.inst_operands ==>
      j.inst_opcode = CODECOPY /\
      (?dst sz. j.inst_operands = [dst; Var x; sz] /\
        dst <> Var x /\ sz <> Var x) /\
      ?a b. bb.bb_instructions = a ++ [d;j] ++ b)) C.ctx_functions /\
  code_end_offset_ok (raw_reachable vs) C ==>
  code_end_offset_ok (raw_reachable vs) C'
Proof
  `(\ctx fn inst s. raw_reachable vs ctx fn inst s) = raw_reachable vs` by
    simp_tac bool_ss [FUN_EQ_THM] >>
  mp_tac (Q.INST [`P` |-> `\_. T`] code_end_ssa_stage_bound_under_requests) >>
  asm_simp_tac bool_ss []
QED

Theorem make_ssa_code_end_run_contract:
  o1_stage_contract rpolicy D (CFP_Simple VP_MakeSSA)
    (o1_walk_view rpolicy 4) (o1_pre 4)
    (\C vs. o1_inv D 4 C vs /\
      code_end_offset_ok (raw_reachable vs) C /\
      EVERY (\f. !x. code_end_var f x ==> ?d op. MEM d (fn_insts f) /\
        d.inst_opcode = ADD /\ d.inst_operands = [Label "code_end"; op] /\
        d.inst_outputs = [x] /\
        (!k. MEM k (fn_insts f) /\ MEM x k.inst_outputs ==> k = d) /\
        (!bb j. MEM bb f.fn_blocks /\ MEM j bb.bb_instructions /\
          MEM (Var x) j.inst_operands ==>
          j.inst_opcode = CODECOPY /\
          (?dst sz. j.inst_operands = [dst; Var x; sz] /\
            dst <> Var x /\ sz <> Var x) /\
          ?a b. bb.bb_instructions = a ++ [d;j] ++ b)) C.ctx_functions)
    (\C vs. o1_inv D 5 C vs /\ code_end_offset_ok (raw_reachable vs) C)
Proof
  mp_tac make_ssa_run_contract_2 >>
  simp[o1_run_contract_def, o1_fn_passes_def, o1_stage_contract_def] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  `ctx_sim_fuel (pass_fuel (CFP_Simple VP_MakeSSA) C') D C C' vs vs /\
   o1_inv D 5 C' vs` by metis_tac[] >>
  simp[] >> irule code_end_ssa_stage_bound >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    gvs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  simp[] >> goal_assum $ drule_at Any >> gvs[o1_inv_def] >>
  metis_tac[]
QED
