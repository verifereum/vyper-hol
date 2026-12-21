Theory midAc49Context
Ancestors
  midAc49Run acSupplyProofs acRuntimeInvariantDefs assertCombinerDefs
  stateEquiv stateEquivProps venomWf venomWfProps
  gasEventsContext gasEvents frameGasEvents o1PassLift venomExecSemantics
  venomExecProofs venomInstProps venomInst venomState stateFrame
  list rich_list arithmetic option pair passSimulationDefs

Theorem gas_events_step_context_normal:
  (!nm. OPTREL (\f g. fn_entry_label g = fn_entry_label f)
    (lookup_function nm C.ctx_functions) (lookup_function nm D.ctx_functions)) /\
  (!nm f g cs.
    lookup_function nm C.ctx_functions = SOME f /\
    lookup_function nm D.ctx_functions = SOME g /\ fn_entry_state f cs ==>
    ?extra. gas_events_blocks n D g cs = gas_events_blocks n C f cs ++ extra /\
      (case run_blocks n C f cs of
         Halt u => extra = [] /\ ?v. run_blocks n D g cs = Halt v /\ execution_frame u = execution_frame v
       | IntRet a u => extra = [] /\ ?v. run_blocks n D g cs = IntRet a v /\ execution_frame u = execution_frame v
       | _ => T)) ==>
  ?extra.
    gas_events_step n D owner i s = gas_events_step n C owner i s ++ extra /\
    (case step_inst n C i s of
       OK u => extra = [] /\ step_inst n D i s = OK u
     | Halt u => extra = [] /\ ?v. step_inst n D i s = Halt v /\ execution_frame u = execution_frame v
     | IntRet a u => extra = [] /\ ?v. step_inst n D i s = IntRet a v /\ execution_frame u = execution_frame v
     | _ => T)
Proof
  strip_tac >> reverse (Cases_on `i.inst_opcode = INVOKE`)
  >- (qexists_tac `[]` >> simp[gas_events_step_def,step_inst_non_invoke] >>
      Cases_on `step_inst_base i s` >> simp[]) >>
  Cases_on `decode_invoke i`
  >- (qexists_tac `[]` >> simp[gas_events_step_def,step_inst_def]) >>
  PairCases_on `x` >>
  qpat_x_assum `!nm. OPTREL _ _ _` (qspec_then `x0` mp_tac) >>
  Cases_on `lookup_function x0 C.ctx_functions` >>
  Cases_on `lookup_function x0 D.ctx_functions` >> simp[OPTREL_def]
  >- (qexists_tac `[]` >> simp[gas_events_step_def,step_inst_def]) >>
  strip_tac >> rename1 `fn_entry_label g = fn_entry_label f` >>
  `setup_callee g = setup_callee f` by (simp[FUN_EQ_THM] >> metis_tac[setup_callee_entry_label]) >>
  Cases_on `eval_operands x1 s`
  >- (qexists_tac `[]` >> simp[gas_events_step_def,step_inst_def]) >>
  Cases_on `setup_callee f x s`
  >- (qexists_tac `[]` >> simp[gas_events_step_def,step_inst_def]) >>
  drule setup_callee_fn_entry_state >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  qexists_tac `extra` >> simp[gas_events_step_def,step_inst_def,GSYM invoke_result_def] >>
  Cases_on `run_blocks n C f x'` >> gvs[invoke_result_def] >>
  `merge_callee_state s v = merge_callee_state s v'` by simp[merge_callee_state_def] >>
  Cases_on `bind_outputs i.inst_outputs i'.iret_values
    (adopt_return_fmp i' (merge_callee_state s v))` >> gvs[]
QED

Theorem gas_events_block_context_normal:
  (!nm. OPTREL (\f g. fn_entry_label g = fn_entry_label f)
    (lookup_function nm C.ctx_functions) (lookup_function nm D.ctx_functions)) /\
  (!nm f g cs.
    lookup_function nm C.ctx_functions = SOME f /\
    lookup_function nm D.ctx_functions = SOME g /\ fn_entry_state f cs ==>
    ?extra. gas_events_blocks n D g cs = gas_events_blocks n C f cs ++ extra /\
      (case run_blocks n C f cs of
         Halt u => extra = [] /\ ?v. run_blocks n D g cs = Halt v /\ execution_frame u = execution_frame v
       | IntRet a u => extra = [] /\ ?v. run_blocks n D g cs = IntRet a v /\ execution_frame u = execution_frame v
       | _ => T)) ==>
  !bb s.
    ?extra. gas_events_block n D owner bb s = gas_events_block n C owner bb s ++ extra /\
      (case exec_block n C bb s of
         OK u => extra = [] /\ exec_block n D bb s = OK u
       | Halt u => extra = [] /\ ?v. exec_block n D bb s = Halt v /\ execution_frame u = execution_frame v
       | IntRet a u => extra = [] /\ ?v. exec_block n D bb s = IntRet a v /\ execution_frame u = execution_frame v
       | _ => T)
Proof
  strip_tac >> rpt gen_tac >>
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt strip_tac >> Cases_on `get_instruction bb s.vs_inst_idx`
  >- (qexists_tac `[]` >> ntac 2 (once_rewrite_tac[gas_events_block_def,exec_block_def] >> simp[])) >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  drule_all gas_events_step_context_normal >>
  disch_then (qspecl_then [`s`,`owner`,`i`] strip_assume_tac) >>
  Cases_on `step_inst n C i s`
  >- suspend "ok"
  >- suspend "halt"
  >- suspend "abort"
  >- suspend "intret"
  >> suspend "error"
QED

Resume gas_events_block_context_normal[ok]:
  gvs[] >>
  rename1 `step_inst n C i s = OK u` >>
  Cases_on `is_terminator i.inst_opcode`
  >- (qexists_tac `[]` >> ntac 2 (once_rewrite_tac[gas_events_block_def,exec_block_def] >> simp[]) >>
      Cases_on `u.vs_halted` >> simp[]) >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by gvs[get_instruction_def,AllCaseEqs()] >>
  qpat_x_assum `!y. _ ==> !s''. _` (qspec_then `SUC s.vs_inst_idx` mp_tac) >>
  impl_tac >- decide_tac >>
  disch_then (qspec_then `u with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >> simp[] >> strip_tac >>
  rename1 `gas_events_block n D owner bb (u with vs_inst_idx := SUC s.vs_inst_idx) =
    gas_events_block n C owner bb (u with vs_inst_idx := SUC s.vs_inst_idx) ++ tail` >>
  qexists_tac `tail` >>
  pure_once_rewrite_tac[gas_events_block_def,exec_block_def] >> simp[APPEND_ASSOC]
QED

Resume gas_events_block_context_normal[halt]:
  gvs[] >>
  qexists_tac `[]` >>
  ntac 2 (once_rewrite_tac[gas_events_block_def,exec_block_def] >> simp[])
QED

Resume gas_events_block_context_normal[intret]:
  gvs[] >>
  qexists_tac `[]` >>
  ntac 2 (once_rewrite_tac[gas_events_block_def,exec_block_def] >> simp[])
QED

Resume gas_events_block_context_normal[abort]:
  pure_once_rewrite_tac[gas_events_block_def,exec_block_def] >> simp[] >>
  qexists_tac `extra ++ (case step_inst n D i s of
    OK u => if is_terminator i.inst_opcode then [] else gas_events_block n D owner bb (u with vs_inst_idx := SUC s.vs_inst_idx)
    | _ => [])` >>
  simp[APPEND_ASSOC]
QED

Resume gas_events_block_context_normal[error]:
  pure_once_rewrite_tac[gas_events_block_def,exec_block_def] >> simp[] >>
  qexists_tac `extra ++ (case step_inst n D i s of
    OK u => if is_terminator i.inst_opcode then [] else gas_events_block n D owner bb (u with vs_inst_idx := SUC s.vs_inst_idx)
    | _ => [])` >>
  simp[APPEND_ASSOC]
QED
Finalise gas_events_block_context_normal

Theorem gas_events_blocks_context_normal:
  !N C D h s.
  (!nm. OPTREL (\f g. fn_entry_label g = fn_entry_label f)
    (lookup_function nm C.ctx_functions) (lookup_function nm D.ctx_functions)) /\
  (!j nm f g cs. j < N /\
    lookup_function nm C.ctx_functions = SOME f /\
    lookup_function nm D.ctx_functions = SOME g /\ fn_entry_state f cs ==>
    ?extra. gas_events_blocks j D g cs = gas_events_blocks j C f cs ++ extra /\
      (case run_blocks j C f cs of
         Halt u => extra = [] /\ ?v. run_blocks j D g cs = Halt v /\ execution_frame u = execution_frame v
       | IntRet a u => extra = [] /\ ?v. run_blocks j D g cs = IntRet a v /\ execution_frame u = execution_frame v
       | _ => T)) ==>
  ?extra. gas_events_blocks N D h s = gas_events_blocks N C h s ++ extra /\
    (case run_blocks N C h s of
       Halt u => extra = [] /\ ?v. run_blocks N D h s = Halt v /\ execution_frame u = execution_frame v
     | IntRet a u => extra = [] /\ ?v. run_blocks N D h s = IntRet a v /\ execution_frame u = execution_frame v
     | _ => T)
Proof
  Induct_on `N`
  >- (rpt strip_tac >> qexists_tac `[]` >> pure_once_rewrite_tac[gas_events_blocks_def,run_blocks_def] >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  Cases_on `lookup_block s.vs_current_bb h.fn_blocks`
  >- (qexists_tac `[]` >> pure_once_rewrite_tac[gas_events_blocks_def,run_blocks_def] >> simp[]) >>
  rename1 `lookup_block s.vs_current_bb h.fn_blocks = SOME bb` >>
  Cases_on `eval_phis s bb.bb_instructions`
  >- suspend "phi" >>
  mp_tac (Q.SPECL [`s`, `bb.bb_instructions`] eval_phis_ok_or_error_defs) >> simp[] >>
  qexists_tac `[]` >> pure_once_rewrite_tac[gas_events_blocks_def,run_blocks_def] >> simp[]
QED

Resume gas_events_blocks_context_normal[phi]:
  rename1 `eval_phis s bb.bb_instructions = OK p` >>
  `?extra. gas_events_block N D h.fn_name bb
       (p with vs_inst_idx := phi_prefix_length bb.bb_instructions) =
     gas_events_block N C h.fn_name bb
       (p with vs_inst_idx := phi_prefix_length bb.bb_instructions) ++ extra /\
    (case exec_block N C bb (p with vs_inst_idx := phi_prefix_length bb.bb_instructions) of
       OK u => extra = [] /\ exec_block N D bb (p with vs_inst_idx := phi_prefix_length bb.bb_instructions) = OK u
     | Halt u => extra = [] /\ ?v. exec_block N D bb (p with vs_inst_idx := phi_prefix_length bb.bb_instructions) = Halt v /\ execution_frame u = execution_frame v
     | IntRet a u => extra = [] /\ ?v. exec_block N D bb (p with vs_inst_idx := phi_prefix_length bb.bb_instructions) = IntRet a v /\ execution_frame u = execution_frame v
     | _ => T)` by
    (irule gas_events_block_context_normal >> simp[] >>
     rpt strip_tac >> qpat_x_assum `!j nm f g cs. _` (qspecl_then [`N`,`nm`,`f`,`g`,`cs`] mp_tac) >> simp[]) >>
  Cases_on `exec_block N C bb (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)`
  >- suspend "ok"
  >- suspend "halt"
  >- suspend "abort"
  >- suspend "intret"
  >> suspend "error"
QED

Resume gas_events_blocks_context_normal[ok]:
  gvs[] >> rename1 `exec_block N C bb _ = OK u` >>
  `?tail. gas_events_blocks N D h u = gas_events_blocks N C h u ++ tail /\
    (case run_blocks N C h u of
       Halt z => tail = [] /\ ?v. run_blocks N D h u = Halt v /\ execution_frame z = execution_frame v
     | IntRet a z => tail = [] /\ ?v. run_blocks N D h u = IntRet a v /\ execution_frame z = execution_frame v
     | _ => T)` by
    (qpat_x_assum `!C D h s. _ ==> _` (qspecl_then [`C`,`D`,`h`,`u`] mp_tac) >> simp[] >> impl_tac >- (
     rpt strip_tac >> qpat_x_assum `!j nm f g cs. _` (qspecl_then [`j`,`nm`,`f`,`g`,`cs`] mp_tac) >> simp[]) >> simp[]) >>
  `~u.vs_halted` by metis_tac[exec_block_OK_not_halted] >>
  qexists_tac `tail` >> pure_once_rewrite_tac[gas_events_blocks_def,run_blocks_def] >> simp[APPEND_ASSOC] >>
  gvs[]
QED

Resume gas_events_blocks_context_normal[halt]:
  gvs[] >> qexists_tac `[]` >> pure_once_rewrite_tac[gas_events_blocks_def,run_blocks_def] >> simp[]
QED

Resume gas_events_blocks_context_normal[intret]:
  gvs[] >> qexists_tac `[]` >> pure_once_rewrite_tac[gas_events_blocks_def,run_blocks_def] >> simp[]
QED

Resume gas_events_blocks_context_normal[abort]:
  pure_once_rewrite_tac[gas_events_blocks_def,run_blocks_def] >> simp[] >>
  qexists_tac `extra ++ (case exec_block N D bb (p with vs_inst_idx := phi_prefix_length bb.bb_instructions) of
       OK u => if u.vs_halted then [] else gas_events_blocks N D h u | _ => [])` >> simp[APPEND_ASSOC]
QED

Resume gas_events_blocks_context_normal[error]:
  pure_once_rewrite_tac[gas_events_blocks_def,run_blocks_def] >> simp[] >>
  qexists_tac `extra ++ (case exec_block N D bb (p with vs_inst_idx := phi_prefix_length bb.bb_instructions) of
       OK u => if u.vs_halted then [] else gas_events_blocks N D h u | _ => [])` >> simp[APPEND_ASSOC]
QED
Finalise gas_events_blocks_context_normal

Theorem ac_transform_entry_label:
  fn_entry_label (FST (ac_transform_function su fn)) = fn_entry_label fn
Proof
  simp[ac_transform_function_def] >>
  Cases_on `ac_transform_blocks (dfg_build_function fn) su fn.fn_blocks` >> simp[] >>
  drule ac_transform_blocks_rel >> strip_tac >> drule ac_list_rel_labels >>
  Cases_on `fn.fn_blocks` >> Cases_on `q` >> simp[fn_entry_label_def,entry_block_def]
QED

Theorem ac_context_run_event_prefix:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ ir_supply_covers_fn su fn /\
  fn' = FST (ac_transform_function su fn) /\
  (!nm. OPTREL (\f g. (f = fn /\ g = fn') \/ g = f)
    (lookup_function nm C.ctx_functions) (lookup_function nm D.ctx_functions)) ==>
  !n f g s. ((f = fn /\ g = fn') \/ g = f) /\ fn_entry_state f s ==>
    ?extra. gas_events_blocks n D g s = gas_events_blocks n C f s ++ extra /\
      (case run_blocks n C f s of
         Halt u => extra = [] /\ ?v. run_blocks n D g s = Halt v /\ execution_frame u = execution_frame v
       | IntRet a u => extra = [] /\ ?v. run_blocks n D g s = IntRet a v /\ execution_frame u = execution_frame v
       | _ => T)
Proof
  strip_tac >>
  `fn_entry_label fn' = fn_entry_label fn` by simp[ac_transform_entry_label] >>
  `!nm. OPTREL (\f g. fn_entry_label g = fn_entry_label f)
    (lookup_function nm C.ctx_functions) (lookup_function nm D.ctx_functions)` by
    (gen_tac >> first_x_assum (qspec_then `nm` mp_tac) >>
     Cases_on `lookup_function nm C.ctx_functions` >> Cases_on `lookup_function nm D.ctx_functions` >>
     simp[OPTREL_def] >> metis_tac[]) >>
  completeInduct_on `n` >> rpt gen_tac >> disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  `?extra. gas_events_blocks n D f s = gas_events_blocks n C f s ++ extra /\
    (case run_blocks n C f s of
       Halt u => extra = [] /\ ?v. run_blocks n D f s = Halt v /\ execution_frame u = execution_frame v
     | IntRet a u => extra = [] /\ ?v. run_blocks n D f s = IntRet a v /\ execution_frame u = execution_frame v
     | _ => T)` by
    (mp_tac (Q.SPECL [`n`,`C`,`D`,`f`,`s`] gas_events_blocks_context_normal) >>
     impl_tac >- (simp[] >> rpt strip_tac >> first_x_assum drule >>
       disch_then (qspecl_then [`f'`,`g'`,`cs`] mp_tac) >>
       qpat_x_assum `!nm. OPTREL (\f g. _ \/ _) _ _` (qspec_then `nm` mp_tac) >> simp[OPTREL_def]) >> simp[]) >>
  Cases_on `g = f` >- metis_tac[] >>
  `f = fn /\ g = fn'` by metis_tac[] >>
  `!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==> ac_cursor_inv fn bb 0 s` by
    (rpt strip_tac >> irule ac_cursor_inv_entry >> fs[fn_entry_state_def] >>
     metis_tac[lookup_block_MEM,lookup_block_label]) >>
  mp_tac (Q.INST [`C` |-> `D`] ac_transform_run_event_prefix) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`n`,`s`,`s`] mp_tac) >> simp[state_equiv_refl] >> strip_tac >>
  suspend "compose"
QED

Resume ac_context_run_event_prefix[compose]:
  gvs[] >>
  rename1 `wf_function source` >>
  Cases_on `run_blocks n C source s` >> gvs[]
QED
Finalise ac_context_run_event_prefix
