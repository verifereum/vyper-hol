Theory o1ContractMakeSsaPresort
Ancestors
  o1ContractMakeSsaPresortDefs o1ContractMakeSsaReplay makeSsaOrderCtx makeSsaPresortSim
  makeSsaCurrentLockstep makeSsaPresortLockstep makeSsaPresortNamedCertificate
  makeSsaCurrentSourceCuts makeSsaPresortOrigin o1MakeSsaParams o1MakeSsaRowFour
  o1CtxShapeProps o1RequestContract o1FrameLockstep
  o1PassLift o1PassContract venomInst venomWf venomExecSemantics
  o1ContractMakeSsaPtrOk list relation finite_map
  makeSsaCurrentPlacementDefs o2PassContract dftPacketShapeFacts[qualified]
  functionInlinerSitePtr[qualified]

Theorem make_ssa_stage_presort_at:
  ctx_pass_stage rp (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape_at shape C /\ EVERY make_ssa_precondition C.ctx_functions ==>
  ?C0. C' = ordered_ctx C0 /\ C0.ctx_entry = C.ctx_entry /\
    C0.ctx_global_reserved = C.ctx_global_reserved /\
    LIST_REL make_ssa_presort_run C.ctx_functions C0.ctx_functions
Proof
  strip_tac >> drule make_ssa_stage_functions >> strip_tac >>
  `LIST_REL ((\fn0 fn'. fn' = ordered_fn fn0) O make_ssa_presort_run)
    C.ctx_functions C'.ctx_functions` by
    (fs[LIST_REL_EL_EQN] >> simp[relationTheory.O_DEF] >> rpt strip_tac >>
     rename1 `i < LENGTH C'.ctx_functions` >>
     `i < LENGTH C.ctx_functions` by gvs[] >>
     qpat_assum `!n. _ ==> ?t t'. _`
       (qspec_then `i` (fn th => strip_assume_tac
         (MP th (ASSUME ``i < LENGTH C.ctx_functions``)))) >>
     `MEM (EL i C.ctx_functions) C.ctx_functions` by simp[EL_MEM] >>
     `o1_fn_shape_at shape C (EL i C.ctx_functions) /\
      make_ssa_precondition (EL i C.ctx_functions)` by
       metis_tac[dftPacketShapeFactsTheory.dft_packet_shape_member_fn, EVERY_MEM] >>
     Cases_on `shape` >>
     fs[make_ssa_precondition_def, o1_fn_shape_at_def, o1_fn_shape_def] >>
     drule_all make_ssa_current_fn_presort_wf_ssa >>
     simp[make_ssa_presort_run_def] >> metis_tac[]) >>
  pop_assum mp_tac >> simp[LIST_REL_O, relationTheory.O_DEF] >> strip_tac >>
  rename1 `LIST_REL make_ssa_presort_run C.ctx_functions fs` >>
  qexists_tac `C with ctx_functions := fs` >>
  gvs[LIST_REL_EL_EQN, venom_context_component_equality, LIST_EQ_REWRITE, EL_MAP]
QED

Theorem make_ssa_stage_presort:
  ctx_pass_stage rp (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions ==>
  ?C0. C' = ordered_ctx C0 /\ C0.ctx_entry = C.ctx_entry /\
    C0.ctx_global_reserved = C.ctx_global_reserved /\
    LIST_REL make_ssa_presort_run C.ctx_functions C0.ctx_functions
Proof
  MATCH_ACCEPT_TAC (REWRITE_RULE [o1_ctx_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] make_ssa_stage_presort_at))
QED

Theorem make_ssa_presort_run_name[local]:
  make_ssa_presort_run fn fn0 ==> fn0.fn_name = fn.fn_name
Proof
  simp[make_ssa_presort_run_def, PULL_EXISTS] >>
  rpt strip_tac >> fs[current_structural_certificate_def]
QED

Theorem make_ssa_presort_run_bisim[local]:
  o1_fn_shape_at shape C fn /\ make_ssa_precondition fn /\ make_ssa_presort_run fn fn0 ==>
  fn_bisim fn fn0 /\ fn_bisim_fuel I fn fn0
Proof
  simp[make_ssa_presort_run_def, PULL_EXISTS] >> rpt gen_tac >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
   first_block_no_phi fn` by (Cases_on `shape` >> fs[o1_fn_shape_at_def, o1_fn_shape_def]) >>
  mp_tac (Q.INST [`fn'` |-> `ordered_fn fn0`, `fn0` |-> `fn0`]
    make_ssa_presort_entry_shape) >> simp[] >> strip_tac >>
  drule_all make_ssa_presort_fn_bisim >> simp[]
QED

Theorem make_ssa_presort_run_origin[local]:
  o1_fn_shape_at shape C fn /\ make_ssa_precondition fn /\ make_ssa_presort_run fn fn0 /\
  MEM i (fn_insts fn0) /\ ~MEM i.inst_opcode [PHI; ASSIGN; NOP] ==>
  ?j orig. MEM j (fn_insts fn) /\ j.inst_opcode = i.inst_opcode /\
    j.inst_operands = MAP (\op. case op of Var u => Var (orig u) | _ => op)
      i.inst_operands
Proof
  simp[make_ssa_presort_run_def, PULL_EXISTS] >> rpt strip_tac >>
  Cases_on `shape` >>
  fs[make_ssa_precondition_def, o1_fn_shape_at_def, o1_fn_shape_def] >>
  drule_all (SIMP_RULE (srw_ss()) [] make_ssa_presort_inst_origin) >> simp[]
QED

Theorem make_ssa_presort_run_invoke[local]:
  o1_fn_shape_at shape C fn /\ make_ssa_precondition fn /\ make_ssa_presort_run fn fn0 /\
  MEM call (fn_insts fn0) /\ call.inst_opcode = INVOKE /\
  decode_invoke call = SOME (name,args) ==>
  ?j ops. MEM j (fn_insts fn) /\ j.inst_opcode = INVOKE /\
    decode_invoke j = SOME (name,ops) /\ LENGTH ops = LENGTH args
Proof
  strip_tac >>
  `~MEM call.inst_opcode [PHI; ASSIGN; NOP]` by simp[] >>
  drule_all make_ssa_presort_run_origin >> strip_tac >>
  mp_tac (Q.INST [`i` |-> `call`, `nm` |-> `name`,
    `f` |-> `\op. case op of Var u => Var (orig u) | _ => op`]
    functionInlinerSitePtrTheory.inline_ptr_map_decode) >>
  simp[] >> strip_tac >>
  qexistsl_tac [`j`, `MAP (\op. case op of Var u => Var (orig u) | _ => op) args`] >>
  simp[]
QED

Theorem make_ssa_presort_run_param[local]:
  o1_fn_shape_at shape C fn /\ make_ssa_precondition fn /\ make_ssa_presort_run fn fn0 /\
  MEM i (fn_insts fn0) /\ is_param_opcode i.inst_opcode ==>
  ?j. MEM j (fn_insts fn) /\ j.inst_opcode = i.inst_opcode /\
    !idx. i.inst_operands = [Lit idx] ==> j.inst_operands = [Lit idx]
Proof
  strip_tac >>
  `~MEM i.inst_opcode [PHI; ASSIGN; NOP]` by (Cases_on `i.inst_opcode` >> gvs[is_param_opcode_def]) >>
  drule_all make_ssa_presort_run_origin >> strip_tac >>
  qexists_tac `j` >> simp[]
QED

Theorem make_ssa_presort_lookup[local]:
  LIST_REL make_ssa_presort_run C.ctx_functions C0.ctx_functions /\
  lookup_function name C0.ctx_functions = SOME fn0 ==>
  ?fn. lookup_function name C.ctx_functions = SOME fn /\
    make_ssa_presort_run fn fn0
Proof
  strip_tac >>
  `!f g. make_ssa_presort_run f g ==> g.fn_name = f.fn_name` by
    metis_tac[make_ssa_presort_run_name] >>
  drule_all list_rel_lookup_function >> disch_then (qspec_then `name` mp_tac) >>
  Cases_on `lookup_function name C.ctx_functions` >> simp[]
QED

Theorem make_ssa_presort_arity_at:
  o1_ctx_shape_at shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  ctx_invoke_param_arity_ok C /\
  LIST_REL make_ssa_presort_run C.ctx_functions C0.ctx_functions ==>
  ctx_invoke_param_arity_ok C0
Proof
  strip_tac >> simp[ctx_invoke_param_arity_ok_def] >> rpt gen_tac >> strip_tac >>
  rename1 `decode_invoke call = SOME (name,args)` >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >>
  drule_all make_ssa_presort_lookup >> strip_tac >>
  rename1 `lookup_function name C.ctx_functions = SOME fn` >>
  rename1 `make_ssa_presort_run caller0 caller` >>
  `MEM fn C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `o1_fn_shape_at shape C fn /\ make_ssa_precondition fn /\
   o1_fn_shape_at shape C caller0 /\ make_ssa_precondition caller0` by
    metis_tac[dftPacketShapeFactsTheory.dft_packet_shape_member_fn, EVERY_MEM] >>
  `is_param_opcode param.inst_opcode` by simp[is_param_opcode_def] >>
  drule_all make_ssa_presort_run_param >> strip_tac >>
  rename1 `MEM p (fn_insts fn)` >>
  drule_all make_ssa_presort_run_invoke >> strip_tac >>
  rename1 `decode_invoke ci = SOME (name,ops)` >>
  qpat_x_assum `ctx_invoke_param_arity_ok C` mp_tac >>
  simp[ctx_invoke_param_arity_ok_def] >>
  disch_then (qspecl_then [`caller0`, `ci`, `name`, `ops`, `fn`, `p`, `idx`] mp_tac) >>
  simp[]
QED

Theorem make_ssa_presort_arity:
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  ctx_invoke_param_arity_ok C /\
  LIST_REL make_ssa_presort_run C.ctx_functions C0.ctx_functions ==>
  ctx_invoke_param_arity_ok C0
Proof
  MATCH_ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] make_ssa_presort_arity_at))
QED

Theorem make_ssa_presort_no_entry_params_at:
  o1_ctx_shape_at shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  C0.ctx_entry = C.ctx_entry /\ LIST_REL make_ssa_presort_run C.ctx_functions C0.ctx_functions /\
  C0.ctx_entry = SOME name /\ lookup_function name C0.ctx_functions = SOME fn0 ==>
  entry_fn_no_params fn0
Proof
  strip_tac >> drule_all make_ssa_presort_lookup >> strip_tac >>
  `MEM fn C.ctx_functions /\ fn.fn_name = name` by
    metis_tac[lookup_function_MEM, fmpAnalysisPropsTheory.lookup_function_name] >>
  `o1_fn_shape_at shape C fn /\ make_ssa_precondition fn` by metis_tac[dftPacketShapeFactsTheory.dft_packet_shape_member_fn, EVERY_MEM] >>
  `entry_fn_no_params fn` by (Cases_on `shape` >> fs[o1_fn_shape_at_def, o1_fn_shape_def]) >>
  fs[entry_fn_no_params_def, EVERY_MEM] >> rpt strip_tac >>
  drule_all make_ssa_presort_run_param >> strip_tac >> metis_tac[]
QED

Theorem make_ssa_presort_no_entry_params:
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  C0.ctx_entry = C.ctx_entry /\ LIST_REL make_ssa_presort_run C.ctx_functions C0.ctx_functions /\
  C0.ctx_entry = SOME name /\ lookup_function name C0.ctx_functions = SOME fn0 ==>
  entry_fn_no_params fn0
Proof
  MATCH_ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] make_ssa_presort_no_entry_params_at))
QED

Theorem make_ssa_presort_all_bisim[local]:
  o1_ctx_shape_at shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  LIST_REL make_ssa_presort_run C.ctx_functions C0.ctx_functions ==>
  LIST_REL (\f g. fn_bisim f g /\ fn_bisim_fuel I f g) C.ctx_functions C0.ctx_functions
Proof
  strip_tac >> fs[LIST_REL_EL_EQN] >> simp[] >> rpt strip_tac >>
  `MEM (EL n C.ctx_functions) C.ctx_functions` by simp[EL_MEM] >>
  metis_tac[dftPacketShapeFactsTheory.dft_packet_shape_member_fn, EVERY_MEM, make_ssa_presort_run_bisim]
QED

Theorem make_ssa_stage_presort_bisim_at:
  o1_ctx_shape_at shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  LIST_REL make_ssa_presort_run C.ctx_functions C0.ctx_functions ==>
  ctx_bisim C C0
Proof
  strip_tac >> drule_all make_ssa_presort_all_bisim >>
  simp[LIST_REL_CONJ, SF ETA_ss] >> strip_tac >>
  irule fn_bisim_ctx_bisim >> simp[]
QED

Theorem make_ssa_stage_presort_bisim:
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  LIST_REL make_ssa_presort_run C.ctx_functions C0.ctx_functions ==>
  ctx_bisim C C0
Proof
  MATCH_ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] make_ssa_stage_presort_bisim_at))
QED

Theorem make_ssa_presort_wf:
  LIST_REL make_ssa_presort_run fs gs ==>
  EVERY (\fn. wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn) gs
Proof
  strip_tac >> simp[EVERY_MEM] >> gen_tac >> strip_tac >>
  drule_all LIST_REL_MEM_IMP_R >> simp[make_ssa_presort_run_def] >> strip_tac >> simp[]
QED

Theorem make_ssa_stage_run_context_frame_at:
  ctx_pass_stage rp (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape_at shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  ctx_invoke_param_arity_ok C /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  terminates (run_context fuel C vs) ==>
  frame_result_rel (run_context fuel C vs) (run_context fuel C' vs)
Proof
  strip_tac >> drule_all make_ssa_stage_presort_at >> strip_tac >>
  drule_all make_ssa_presort_all_bisim >> simp[LIST_REL_CONJ, SF ETA_ss] >> strip_tac >>
  `!n v t. run_context n C vs <> IntRet v t` by metis_tac[o1_ctx_shape_no_intret_at] >>
  `frame_result_rel (run_context fuel C vs) (run_context fuel C0 vs)` by
    (mp_tac (Q.INST [`fm` |-> `I`, `C'` |-> `C0`] fn_bisim_fuel_run_context_frame) >>
     simp[lift_fuel_I]) >>
  `ctx_invoke_param_arity_ok C0` by metis_tac[make_ssa_presort_arity_at] >>
  `EVERY (\fn. wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn) C0.ctx_functions` by
    metis_tac[make_ssa_presort_wf] >>
  `!name fn0. C0.ctx_entry = SOME name /\
    lookup_function name C0.ctx_functions = SOME fn0 ==> entry_fn_no_params fn0` by
    metis_tac[make_ssa_presort_no_entry_params_at] >>
  mp_tac (Q.INST [`C` |-> `C0`] make_ssa_order_ctx_run_context) >>
  simp[] >> metis_tac[frame_result_rel_trans]
QED

Theorem make_ssa_stage_run_context_frame:
  ctx_pass_stage rp (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  ctx_invoke_param_arity_ok C /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  terminates (run_context fuel C vs) ==>
  frame_result_rel (run_context fuel C vs) (run_context fuel C' vs)
Proof
  MATCH_ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] make_ssa_stage_run_context_frame_at))
QED

Theorem make_ssa_current_fn_row_four_bisim:
  make_ssa_precondition fn /\ fn_inst_wf fn /\ wf_function fn /\
  first_block_no_preds fn /\ first_block_no_phi fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (fn',s') /\ o1_fn_shape C fn /\ o1_fn_row 4 fn ==>
  fn_bisim fn fn' /\ fn_bisim_fuel I fn fn'
Proof
  strip_tac >>
  `?fn0 A H events.
    fn' = fn0 with fn_blocks := MAP make_ssa_order_block fn0.fn_blocks /\
    wf_function fn0 /\ fn_inst_wf fn0 /\ wf_ssa fn0 /\
    current_structural_certificate s fn fn0 s' A H events` by
    (irule make_ssa_current_fn_presort_wf_ssa >>
     fs[make_ssa_precondition_def] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  drule_all make_ssa_presort_entry_shape >> strip_tac >>
  drule_all row_four_make_ssa_presort_identity >> strip_tac >>
  `fn' = fn0` by gvs[ir_function_component_equality] >>
  metis_tac[make_ssa_presort_fn_bisim]
QED

Theorem make_ssa_stage_row_four_bisims[local]:
  ctx_pass_stage rp (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  EVERY (o1_fn_row 4) C.ctx_functions ==>
  LIST_REL (\f g. fn_bisim f g /\ fn_bisim_fuel I f g) C.ctx_functions C'.ctx_functions
Proof
  strip_tac >> drule make_ssa_stage_functions >> strip_tac >>
  fs[LIST_REL_EL_EQN] >> simp[] >> gen_tac >> strip_tac >>
  `n < LENGTH C.ctx_functions` by gvs[] >>
  `MEM (EL n C.ctx_functions) C.ctx_functions` by simp[EL_MEM] >>
  qpat_assum `!i. _ ==> ?s t. _`
    (qspec_then `n` (fn th => strip_assume_tac
      (MP th (ASSUME ``n < LENGTH C.ctx_functions``)))) >>
  `o1_fn_shape C (EL n C.ctx_functions) /\ make_ssa_precondition (EL n C.ctx_functions) /\
   o1_fn_row 4 (EL n C.ctx_functions)` by metis_tac[o1_ctx_shape_def, EVERY_MEM] >>
  `wf_function (EL n C.ctx_functions) /\ fn_inst_wf (EL n C.ctx_functions) /\
   first_block_no_preds (EL n C.ctx_functions) /\ first_block_no_phi (EL n C.ctx_functions)` by
    fs[o1_fn_shape_def] >>
  drule_all make_ssa_current_fn_row_four_bisim >> simp[]
QED

Theorem make_ssa_stage_bisim:
  ctx_pass_stage rp (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  EVERY (o1_fn_row 4) C.ctx_functions ==>
  ctx_bisim C C'
Proof
  strip_tac >> drule_all make_ssa_stage_row_four_bisims >>
  simp[LIST_REL_CONJ, SF ETA_ss] >> strip_tac >>
  irule fn_bisim_ctx_bisim >> simp[]
QED

Theorem make_ssa_stage_guarded_run_frame[local]:
  ctx_pass_stage rp (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  (ctx_invoke_param_arity_ok C \/ EVERY (o1_fn_row 4) C.ctx_functions) /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\ terminates (run_context fuel C vs) ==>
  frame_result_rel (run_context fuel C vs) (run_context fuel C' vs)
Proof
  strip_tac >- metis_tac[make_ssa_stage_run_context_frame] >>
  drule_all make_ssa_stage_row_four_bisims >> simp[LIST_REL_CONJ, SF ETA_ss] >> strip_tac >>
  `C'.ctx_entry = C.ctx_entry` by metis_tac[make_ssa_stage_functions] >>
  `!fuel v t. run_context fuel C vs <> IntRet v t` by metis_tac[o1_ctx_shape_no_intret] >>
  mp_tac (Q.INST [`fm` |-> `I`] fn_bisim_fuel_run_context_frame) >> simp[lift_fuel_I]
QED

Theorem make_ssa_stage_sim_fuel:
  ctx_pass_stage rp (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  (ctx_invoke_param_arity_ok C \/ EVERY (o1_fn_row 4) C.ctx_functions) /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted ==> ctx_sim_fuel I D C C' vs vs
Proof
  strip_tac >> simp[ctx_sim_fuel_def] >> rpt strip_tac >>
  irule unit_result_rel_dead_result_rel >> irule frame_result_rel_unit >>
  metis_tac[o1_ctx_shape_no_intret, make_ssa_stage_guarded_run_frame]
QED

Theorem make_ssa_stage_revert_payload:
  ctx_pass_stage rp (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  (ctx_invoke_param_arity_ok C \/ EVERY (o1_fn_row 4) C.ctx_functions) /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  run_context fuel C vs = Abort Revert_abort s ==>
  ?t. run_context fuel C' vs = Abort Revert_abort t /\ t.vs_returndata = s.vs_returndata
Proof
  strip_tac >>
  `terminates (run_context fuel C vs)` by simp[passSimulationDefsTheory.terminates_def] >>
  `frame_result_rel (run_context fuel C vs) (run_context fuel C' vs)` by
    (irule make_ssa_stage_guarded_run_frame >> metis_tac[]) >>
  pop_assum mp_tac >> simp[frame_result_rel_revert_payload]
QED

Theorem make_ssa_stage_abort_rq:
  ctx_pass_stage rp (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  (ctx_invoke_param_arity_ok C \/ EVERY (o1_fn_row 4) C.ctx_functions) /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted ==> ctx_abort_rq D C C' vs vs
Proof
  strip_tac >> simp[ctx_abort_rq_def] >> rpt strip_tac >>
  `terminates (run_context fuel C vs)` by simp[passSimulationDefsTheory.terminates_def] >>
  `frame_result_rel (run_context fuel C vs) (run_context fuel C' vs)` by
    (irule make_ssa_stage_guarded_run_frame >> metis_tac[]) >>
  pop_assum mp_tac >> Cases_on `run_context fuel C' vs` >> gvs[frame_result_rel_def] >>
  strip_tac >> qexists_tac `fuel` >> simp[] >>
  metis_tac[execution_frame_fields, request_prefix_rel_refl]
QED

Theorem make_ssa_presort_run_lockstep[local]:
  ctx_bisim C C0 /\ o1_fn_shape_at shape C fn /\ make_ssa_precondition fn /\
  make_ssa_presort_run fn fn0 ==>
  fn_entry_label fn0 = fn_entry_label fn /\
  frame_lockstep L C C0 fn fn0 (make_ssa_pos fn fn0)
Proof
  simp[make_ssa_presort_run_def, PULL_EXISTS] >> rpt gen_tac >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
   first_block_no_phi fn` by (Cases_on `shape` >> fs[o1_fn_shape_at_def, o1_fn_shape_def]) >>
  mp_tac (Q.INST [`fn'` |-> `ordered_fn fn0`, `fn0` |-> `fn0`]
    make_ssa_presort_entry_shape) >> simp[] >> strip_tac >>
  drule_all make_ssa_presort_frame_lockstep >> simp[]
QED

Theorem make_ssa_presort_lockstep_at:
  o1_ctx_shape_at shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  C0.ctx_entry = C.ctx_entry /\ LIST_REL make_ssa_presort_run C.ctx_functions C0.ctx_functions ==>
  lockstep_ctx (\fn fn0 pos. pos = make_ssa_pos fn fn0 /\
    o1_fn_shape_at shape C fn /\ make_ssa_precondition fn /\ make_ssa_presort_run fn fn0) L C C0
Proof
  strip_tac >> `ctx_bisim C C0` by metis_tac[make_ssa_stage_presort_bisim_at] >>
  fs[lockstep_ctx_def, LIST_REL_EL_EQN] >> simp[] >> gen_tac >> strip_tac >>
  `n < LENGTH C.ctx_functions` by gvs[] >>
  `MEM (EL n C.ctx_functions) C.ctx_functions` by simp[EL_MEM] >>
  `o1_fn_shape_at shape C (EL n C.ctx_functions) /\ make_ssa_precondition (EL n C.ctx_functions)` by
    metis_tac[dftPacketShapeFactsTheory.dft_packet_shape_member_fn, EVERY_MEM] >>
  metis_tac[make_ssa_presort_run_name, make_ssa_presort_run_lockstep]
QED

Theorem make_ssa_presort_lockstep:
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  C0.ctx_entry = C.ctx_entry /\ LIST_REL make_ssa_presort_run C.ctx_functions C0.ctx_functions ==>
  lockstep_ctx (\fn fn0 pos. pos = make_ssa_pos fn fn0 /\
    o1_fn_shape C fn /\ make_ssa_precondition fn /\ make_ssa_presort_run fn fn0) L C C0
Proof
  MATCH_ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1, o1_fn_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] make_ssa_presort_lockstep_at))
QED
