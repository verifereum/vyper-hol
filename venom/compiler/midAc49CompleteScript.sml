Theory midAc49Complete
Ancestors
  midAc49Context midAc49EventPrefix o2MiddleStretch o2MiddleStretchDefs o2PassContract
  fmpStepBridge venomFnScheduleRunnerProps venomFnScheduleRunner venomPassDispatcher
  o1PassContract o1PassLift ctxLookupAgreeHelpers
  fmpPruneSim loadElimPaddedCalls loadElimMemoryRel loadElimPaddedNoncall
  frameFinitePrefix gasEvents gasOracleReplay gasEventPadding stateFrame
  venomExecSemantics venomState venomInst venomWf list rich_list option

Theorem mid_ac49_pass_output:
  fn_pass_step rpolicy (CFP_Simple VP_AssertCombiner) observed sp f out ==>
  out.fpo_function = FST (ac_transform_function sp f) /\ ir_supply_covers_fn sp f
Proof
  strip_tac >> fs[fn_pass_step_def] >>
  conj_tac
  >- (gvs[execute_configured_fn_pass_def,AllCaseEqs(),fn_pass_output_def]) >>
  metis_tac[ir_supply_covers_unit_member,lookup_unique_function_member]
QED

Theorem mid_ac49_entry_control:
  fn_entry_state f s /\ fn_entry_state f t /\
  s.vs_params = t.vs_params /\ s.vs_return_pc_token = t.vs_return_pc_token /\
  mid_frame_eq (s with vs_gas_readings := t.vs_gas_readings) t ==>
  le_padded_control {} (s with vs_gas_readings := t.vs_gas_readings) t
Proof
  strip_tac >> fs[mid_frame_eq_def,fn_entry_state_def,le_padded_control_def,padded_exec_equiv_def] >>
  simp[lookup_var_def] >> conj_tac
  >- (irule read_memory_read_byte_ext >> simp[]) >>
  gvs[execution_frame_def,fmp_prune_normalize_def,venom_state_component_equality]
QED

Theorem mid_ac49_event_prefix:
    MEM g (ctx_fn_names C) /\
    lookup_function g (stretch_ctx C form 48 g).ctx_functions = SOME (form 48 g) /\
    lookup_function g (stretch_ctx C form 49 g).ctx_functions = SOME (form 49 g) /\
    fn_pass_step rpolicy (CFP_Simple VP_AssertCombiner) observed sp (form 48 g) out /\
    out.fpo_function = form 49 g /\
    o1_fn_shape_at ShapeO2 (stretch_ctx C form 48 g) (form 48 g) /\ wf_ssa (form 48 g) /\
    EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
      (stretch_ctx C form 48 g).ctx_functions /\
    fn_entry_state (form 48 g) s /\ fn_entry_state (form 49 g) t /\
    s.vs_params = t.vs_params /\
    s.vs_return_pc_token = t.vs_return_pc_token /\
    mid_frame_eq (s with vs_gas_readings := t.vs_gas_readings) t /\
    (!fuel. gas_event_pad (\e. F) (gas_events_blocks fuel (stretch_ctx C form 48 g) (form 48 g) s)
              s.vs_gas_readings t.vs_gas_readings) ==>
    !fuel. ?fuel' extra.
      gas_events_blocks fuel' (stretch_ctx C form 49 g) (form 49 g) t =
        FILTER (\e. ~(\e. F) e) (gas_events_blocks fuel (stretch_ctx C form 48 g) (form 48 g) s) ++ extra
Proof
  strip_tac >> gen_tac >> simp[] >>
  qabbrev_tac `X = stretch_ctx C form 48 g` >>
  qabbrev_tac `Y = stretch_ctx C form 49 g` >>
  qabbrev_tac `f = form 48 g` >> qabbrev_tac `h = form 49 g` >>
  drule mid_ac49_pass_output >> strip_tac >>
  `h = FST (ac_transform_function sp f)` by metis_tac[] >>
  `fn_entry_state f t` by fs[fn_entry_state_def,ac_transform_entry_label] >>
  `le_padded_control {} (s with vs_gas_readings := t.vs_gas_readings) t` by
    metis_tac[mid_frame_same_function_control] >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)` by
    (`MEM f X.ctx_functions` by metis_tac[lookup_function_MEM] >>
     qpat_assum `EVERY _ X.ctx_functions` (mp_tac o REWRITE_RULE[EVERY_MEM]) >>
     disch_then (qspec_then `f` mp_tac) >> simp[EVERY_MEM]) >>
  qabbrev_tac `es = gas_events_blocks fuel X f s` >>
  Cases_on `es = []` >- (qexistsl_tac [`0`,`[]`] >> simp[gas_events_blocks_def]) >>
  `finite_run_prefix X f s es` by
    (mp_tac (Q.INST [`n` |-> `LENGTH (es:(string # num) list)`,`C` |-> `X`,`fn` |-> `f`,`fuel` |-> `fuel`,`s` |-> `s`] gas_events_blocks_prefix) >>
     `0 < LENGTH (es:(string # num) list)` by simp[LENGTH_NON_NIL] >>
     simp[Abbr `es`]) >>
  `gas_prefix (LENGTH es) s.vs_gas_readings = gas_prefix (LENGTH es) t.vs_gas_readings` by
    (qpat_x_assum `!fuel. gas_event_pad _ _ _ _` (qspec_then `fuel` mp_tac) >>
     simp[gas_event_pad_no_deletions,Abbr `es`]) >>
  `finite_run_prefix X f (s with vs_gas_readings := t.vs_gas_readings) es` by
    metis_tac[cj 2 finite_prefix_gas_replay] >>
  `finite_run_prefix X f t es` by metis_tac[cj 2 finite_prefix_padded_memory] >>
  drule finite_run_prefix_realizable >> strip_tac >>
  first_x_assum (qspec_then `k` strip_assume_tac) >>
  suspend "context"
QED

Resume mid_ac49_event_prefix[context]:
  `f.fn_name = g /\ h.fn_name = g` by metis_tac[lookup_function_selected_name] >>
  `mid_contexts_agree_off X Y g` by
    (unabbrev_all_tac >> irule stretch_contexts_agree_off >> simp[]) >>
  `!nm. OPTREL (\a b. (a = f /\ b = h) \/ b = a)
    (lookup_function nm X.ctx_functions) (lookup_function nm Y.ctx_functions)` by
    (gen_tac >> Cases_on `nm = g` >> simp[OPTREL_def] >>
     fs[mid_contexts_agree_off_def] >>
     `lookup_function nm X.ctx_functions = lookup_function nm Y.ctx_functions` by metis_tac[] >>
     Cases_on `lookup_function nm Y.ctx_functions` >> simp[OPTREL_def]) >>
  fs[o1_fn_shape_at_def] >>
  mp_tac (Q.INST [`C` |-> `X`,`D` |-> `Y`,`fn` |-> `f`,`fn'` |-> `h`,`su` |-> `sp`] ac_context_run_event_prefix) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`k`,`f`,`h`,`t`] mp_tac) >> simp[] >> strip_tac >>
  metis_tac[APPEND_ASSOC]
QED
Finalise mid_ac49_event_prefix
