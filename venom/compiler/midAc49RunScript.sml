Theory midAc49Run
Ancestors
  midAc49Block acRuntimeInvariantDefs acRuntimeSuccessorProofs acMergeCursorDefs
  acBlockTransformProofs acBlockSimulationProofs acReachability
  execEquivParamProps stateEquiv stateEquivProps stateEquivProofs stateFrame
  frameGasEvents gasEvents o1PassLift venomExecSemantics venomExecProofs venomWfProps
  venomWf venomInst venomState irSupplyFreshProps irSupply assertCombinerDefs
  list rich_list pred_set

Theorem ac_same_context_step_events:
  state_equiv X s t /\ (!v. MEM (Var v) i.inst_operands ==> v NOTIN X) ==>
  gas_events_step fuel C owner i t = gas_events_step fuel C owner i s /\
  (case step_inst fuel C i s of
     OK u => ?v. step_inst fuel C i t = OK v /\ state_equiv X u v
   | Halt u => ?v. step_inst fuel C i t = Halt v /\ execution_equiv X u v
   | IntRet a u => ?v. step_inst fuel C i t = IntRet a v /\ execution_equiv X u v
   | _ => T)
Proof
  strip_tac >> conj_tac
  >- (Cases_on `i.inst_opcode = INVOKE` >> simp[gas_events_step_def] >>
      Cases_on `decode_invoke i` >> simp[] >>
      PairCases_on `x` >>
      `eval_operands x1 s = eval_operands x1 t` by
        (irule eval_operands_state_equiv >> qexists_tac `X` >> simp[] >>
         gvs[decode_invoke_def,AllCaseEqs()]) >>
      simp[] >> Cases_on `lookup_function x0 C.ctx_functions` >> simp[] >>
      Cases_on `eval_operands x1 t` >> simp[] >>
      metis_tac[setup_callee_state_equiv]) >>
  `lift_result (state_equiv X) (execution_equiv X) (execution_equiv X)
    (step_inst fuel C i s) (step_inst fuel C i t)` by
    (irule step_inst_preserves_R >>
     simp[state_equiv_execution_equiv_valid_state_rel] >>
     gvs[state_equiv_def,execution_equiv_def] >> metis_tac[]) >>
  Cases_on `step_inst fuel C i s` >>
  Cases_on `step_inst fuel C i t` >> gvs[lift_result_def]
QED

Theorem ac_block_raw_successor:
  wf_function fn /\ ac_cursor_inv fn bb 0 s /\
  eval_phis s bb.bb_instructions = OK p /\
  exec_block fuel C bb (p with vs_inst_idx := phi_prefix_length bb.bb_instructions) = OK u /\
  ac_merge_runtime fn bb (phi_prefix_length bb.bb_instructions)
    (LENGTH (DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions)) u /\
  MEM sb fn.fn_blocks /\ sb.bb_label = u.vs_current_bb ==>
  ac_cursor_inv fn sb 0 u
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks` by gvs[ac_cursor_inv_def] >>
  `bb_well_formed bb` by metis_tac[wf_function_bb_well_formed] >>
  `u.vs_inst_idx = 0` by metis_tac[exec_block_OK_inst_idx_0] >>
  `MEM u.vs_current_bb (bb_succs bb)` by
    (irule venomExecProofsTheory.exec_block_current_bb_in_succs >> simp[] >>
     reverse conj_tac
     >- (conj_tac >- gvs[bb_well_formed_def] >>
         qexistsl [`C`,`fuel`,`p with vs_inst_idx := phi_prefix_length bb.bb_instructions`] >> simp[phi_prefix_length_le]) >>
     gvs[bb_well_formed_def] >> rpt strip_tac >>
     `i < LENGTH bb.bb_instructions` by decide_tac >>
     `i = PRE (LENGTH bb.bb_instructions)` by metis_tac[] >> decide_tac) >>
  `fn_cfg_edge fn bb.bb_label sb.bb_label` by
    (simp[fn_cfg_edge_def] >> qexists `bb` >> simp[]) >>
  `phi_prefix_length bb.bb_instructions + (LENGTH bb.bb_instructions - phi_prefix_length bb.bb_instructions) = LENGTH bb.bb_instructions` by
    (mp_tac (Q.SPEC `bb.bb_instructions` phi_prefix_length_le) >> decide_tac) >>
  `ac_cursor_inv fn bb (LENGTH bb.bb_instructions)
    (u with <|vs_current_bb := bb.bb_label; vs_inst_idx := LENGTH bb.bb_instructions|>)` by
    (fs[ac_merge_runtime_def,LENGTH_DROP]) >>
  drule_all ac_cursor_inv_successor >> gvs[venom_state_component_equality]
QED

Theorem ac_transform_run_event_prefix:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ ir_supply_covers_fn su fn /\
  fn' = FST (ac_transform_function su fn) ==>
  !fuel s t.
    state_equiv (ac_fresh_vars su fn) s t /\
    (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==> ac_cursor_inv fn bb 0 s) ==>
    ?extra. gas_events_blocks fuel C fn' t = gas_events_blocks fuel C fn s ++ extra /\
      (case run_blocks fuel C fn s of
         Halt u => extra = [] /\ ?v. run_blocks fuel C fn' t = Halt v /\ execution_frame u = execution_frame v
       | IntRet a u => extra = [] /\ ?v. run_blocks fuel C fn' t = IntRet a v /\ execution_frame u = execution_frame v
       | _ => T)
Proof
  strip_tac >>
  `fn'.fn_name = fn.fn_name` by (Cases_on `ac_transform_blocks (dfg_build_function fn) su fn.fn_blocks` >> simp[ac_transform_function_def]) >>
  Induct >- (rpt strip_tac >> qexists_tac `[]` >> ntac 2 (once_rewrite_tac[gas_events_blocks_def,run_blocks_def] >> simp[])) >>
  rpt strip_tac >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- (`gas_events_blocks (SUC fuel) C fn s = []` by simp[Once gas_events_blocks_def] >>
      qexists `gas_events_blocks (SUC fuel) C fn' t` >> simp[Once run_blocks_def]) >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  Cases_on `eval_phis s bb.bb_instructions`
  >- suspend "phi"
  >>
  qspec_then `s` (qspec_then `bb.bb_instructions` strip_assume_tac) eval_phis_ok_or_error_defs >>
  gvs[] >>
  `gas_events_blocks (SUC fuel) C fn s = []` by simp[Once gas_events_blocks_def] >>
  qexists `gas_events_blocks (SUC fuel) C (FST (ac_transform_function su fn)) t` >> simp[Once run_blocks_def]
QED

Resume ac_transform_run_event_prefix[phi]:
  rename1 `eval_phis s bb.bb_instructions = OK p` >>
  `ac_cursor_inv fn bb 0 s` by metis_tac[] >>
  `s.vs_current_bb = t.vs_current_bb` by fs[state_equiv_def] >>
  qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb`
    (mp_then (Pos last) mp_tac ac_transform_function_lookup) >>
  disch_then (qspec_then `su` strip_assume_tac) >>
  rename1 `ac_transform_block _ su0 bb = (bt,st)` >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt` by metis_tac[] >>
  `?q extra.
    eval_phis t bt.bb_instructions = OK q /\
    gas_events_block fuel C fn.fn_name bt (q with vs_inst_idx := phi_prefix_length bt.bb_instructions) =
      gas_events_block fuel C fn.fn_name bb (p with vs_inst_idx := phi_prefix_length bb.bb_instructions) ++ extra /\
    (case exec_block fuel C bb (p with vs_inst_idx := phi_prefix_length bb.bb_instructions) of
       OK u => extra = [] /\ ?v. exec_block fuel C bt (q with vs_inst_idx := phi_prefix_length bt.bb_instructions) = OK v /\
         ac_merge_runtime fn bb (phi_prefix_length bb.bb_instructions)
           (LENGTH (DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions)) u /\ state_equiv (ac_fresh_vars su fn) u v
     | Halt u => extra = [] /\ ?v. exec_block fuel C bt (q with vs_inst_idx := phi_prefix_length bt.bb_instructions) = Halt v /\ execution_equiv (ac_fresh_vars su fn) u v
     | IntRet a u => extra = [] /\ ?v. exec_block fuel C bt (q with vs_inst_idx := phi_prefix_length bt.bb_instructions) = IntRet a v /\ execution_equiv (ac_fresh_vars su fn) u v
     | _ => T)` by
    (mp_tac (Q.INST [`D` |-> `C`, `owner` |-> `fn.fn_name`] ac_block_event_prefix) >>
     impl_tac >- (simp[] >> rpt strip_tac >>
       mp_tac (Q.INST [`X` |-> `ac_fresh_vars su fn`,`s` |-> `u`,`t` |-> `v`,`owner` |-> `fn.fn_name`] ac_same_context_step_events) >>
       impl_tac >- metis_tac[ac_fresh_vars_original_operand] >>
       Cases_on `step_inst fuel C i u` >> simp[]) >>
     simp[]) >>
  qabbrev_tac `r = exec_block fuel C bb (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >>
  qabbrev_tac `r' = exec_block fuel C bt (q with vs_inst_idx := phi_prefix_length bt.bb_instructions)` >>
  `gas_events_blocks (SUC fuel) C fn s =
    gas_events_block fuel C fn.fn_name bb (p with vs_inst_idx := phi_prefix_length bb.bb_instructions) ++
    (case r of OK u => if u.vs_halted then [] else gas_events_blocks fuel C fn u | _ => [])` by
    simp[gas_events_blocks_at,Abbr `r`] >>
  `gas_events_blocks (SUC fuel) C fn' t =
    gas_events_block fuel C fn.fn_name bt (q with vs_inst_idx := phi_prefix_length bt.bb_instructions) ++
    (case r' of OK u => if u.vs_halted then [] else gas_events_blocks fuel C fn' u | _ => [])` by
    (mp_tac (Q.INST [`fn` |-> `fn'`,`s` |-> `t`,`bb` |-> `bt`,`phi` |-> `q`,`n` |-> `fuel`] gas_events_blocks_at) >>
     impl_tac >- metis_tac[] >> simp[Abbr `r'`]) >>
  `run_blocks (SUC fuel) C fn s =
    (case r of OK u => if u.vs_halted then Halt u else run_blocks fuel C fn u
     | other => other)` by (simp[run_blocks_at,Abbr `r`] >> Cases_on `r` >> simp[]) >>
  `run_blocks (SUC fuel) C fn' t =
    (case r' of OK u => if u.vs_halted then Halt u else run_blocks fuel C fn' u
     | other => other)` by (mp_tac (Q.INST [`fn` |-> `fn'`,`s` |-> `t`,`bb` |-> `bt`,`phi` |-> `q`,`n` |-> `fuel`] run_blocks_at) >>
        impl_tac >- metis_tac[] >> simp[Abbr `r'`] >> Cases_on `r'` >> simp[]) >>
  Cases_on `r`
  >- suspend "ok"
  >- suspend "halt"
  >- suspend "abort"
  >- suspend "intret"
  >> suspend "error"
QED

Resume ac_transform_run_event_prefix[ok]:
  gvs[] >>
  rename1 `ac_merge_runtime fn bb _ _ post` >>
  rename1 `state_equiv (ac_fresh_vars su fn) post target` >>
  `!sb. lookup_block post.vs_current_bb fn.fn_blocks = SOME sb ==> ac_cursor_inv fn sb 0 post` by
    (rpt strip_tac >> mp_tac (Q.INST [`u` |-> `post`] ac_block_raw_successor) >>
     simp[] >> metis_tac[lookup_block_MEM,lookup_block_label]) >>
  `~post.vs_halted /\ ~target.vs_halted` by metis_tac[exec_block_OK_not_halted] >>
  qpat_x_assum `!s t. state_equiv _ s t /\ _ ==> _` (qspecl_then [`post`,`target`] mp_tac) >>
  simp[] >> strip_tac >> qexists_tac `extra` >> gvs[APPEND_ASSOC]
QED

Resume ac_transform_run_event_prefix[halt]:
  gvs[execution_equiv_def]
QED

Resume ac_transform_run_event_prefix[abort]:
  qexists_tac `extra ++ (case r' of OK u => if u.vs_halted then [] else gas_events_blocks fuel C fn' u | _ => [])` >>
  gvs[APPEND_ASSOC]
QED

Resume ac_transform_run_event_prefix[intret]:
  gvs[execution_equiv_def]
QED

Resume ac_transform_run_event_prefix[error]:
  qexists_tac `extra ++ (case r' of OK u => if u.vs_halted then [] else gas_events_blocks fuel C fn' u | _ => [])` >>
  gvs[APPEND_ASSOC]
QED
Finalise ac_transform_run_event_prefix
