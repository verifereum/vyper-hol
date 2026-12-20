Theory midRu45Close
Ancestors
  midRu45Runs midRu45Steps midRu45Scope midAc49EventPrefix
  o2MiddleStretchDefs o1PassLift o2PassContract o1PassContract o2RunAssignElim o2Keep2Step
  o2RemoveUnusedKeepOrder o2RemoveUnusedKeepShape o1FnScheduleDecomp fnScheduleReplaceProps
  gasEvents gasEventsFuel gasCount frameFinitePrefix
  loadElimPaddedCalls loadElimPaddedNoncall loadElimMemoryRel loadElimPaddedSimHelpers
  fmpPruneSim ctxLookupAgree ctxLookupAgreeHelpers o1LowerDloadStackFunctions
  contextCodegenRel venomExecSemantics venomExecProofs venomWf venomInst venomState
  venomFnInstsProofs stateFrame stateEquiv o1FnScheduleDecompHelpers passSimulationDefs analysisSimProofsBase
  removeUnusedDefs removeUnusedCorrectnessProofs finite_map pred_set list rich_list arithmetic

Triviality ru45_entry_reach:
  first_block_no_phi fn /\ fn_entry_state fn s ==>
  (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
       ?sp. eval_phis s bb.bb_instructions = OK sp) /\
  (!i u. enters_block fn s u /\ active_inst fn i u ==> frame_reach C fn s i u)
Proof
  strip_tac >> conj_tac >-
    (fs[fn_entry_state_def] >> Cases_on `fn.fn_blocks` >>
     fs[fn_entry_label_def,entry_block_def,first_block_no_phi_def,lookup_block_def,FIND_thm] >>
     metis_tac[eval_phis_no_phis]) >>
  metis_tac[cj 1 frame_reach_rules]
QED

Triviality ru45_entry_pair:
  fn_entry_state fn s /\ fn_entry_state fn' t /\ fn_entry_label fn = fn_entry_label fn' /\
  s.vs_params = t.vs_params /\ s.vs_return_pc_token = t.vs_return_pc_token /\
  mid_frame_eq (s with vs_gas_readings := t.vs_gas_readings) t ==>
  keep2_state_agrees fn fn' s (t with vs_memory := s.vs_memory) /\
  le_padded_control {} (t with vs_memory := s.vs_memory) t
Proof
  strip_tac >>
  fs[mid_frame_eq_def,fn_entry_state_def,keep2_state_lookup,le_padded_control_def,padded_exec_equiv_def] >>
  simp[lookup_var_def] >>
  conj_tac >- gvs[execution_frame_def,fmp_prune_normalize_def,venom_state_component_equality] >>
  irule read_memory_read_byte_ext >> simp[]
QED

Theorem ru45_padded_run:
  le_padded_control {} s t /\
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn) /\
  EVERY (\f. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions ==>
  lift_result (le_padded_control {}) (padded_exec_equiv {}) (padded_exec_equiv {})
    (run_blocks fuel C fn s) (run_blocks fuel C fn t) /\
  ((!e. run_blocks fuel C fn s <> Error e) ==>
      gas_events_blocks fuel C fn t = gas_events_blocks fuel C fn s) /\
  (?k extra. gas_events_blocks k C fn t = gas_events_blocks fuel C fn s ++ extra)
Proof
  strip_tac >> rpt conj_tac
  >- (`le_padded_control {} t s` by fs[le_padded_control_def,padded_exec_equiv_sym] >>
      mp_tac (Q.INST [`s` |-> `s`,`t` |-> `t`] le_padded_run_blocks) >>
      mp_tac (Q.INST [`s` |-> `t`,`t` |-> `s`] le_padded_run_blocks) >>
      simp[] >> Cases_on `run_blocks fuel C fn s` >> Cases_on `run_blocks fuel C fn t` >>
      simp[lift_result_def])
  >- metis_tac[cj 3 padded_gas_events_successful] >>
  qabbrev_tac `es = gas_events_blocks fuel C fn s` >>
  Cases_on `es = []` >- (qexistsl_tac [`0`,`[]`] >> simp[gas_events_blocks_def]) >>
  `finite_run_prefix C fn s es` by
    (mp_tac (Q.INST [`n` |-> `LENGTH (es:(string # num) list)`] gas_events_blocks_prefix) >>
     `0 < LENGTH es` by simp[LENGTH_NON_NIL] >> simp[Abbr `es`]) >>
  `finite_run_prefix C fn t es` by metis_tac[cj 2 finite_prefix_padded_memory] >>
  drule finite_run_prefix_realizable >> strip_tac >>
  qexists_tac `k` >> metis_tac[LESS_EQ_REFL]
QED

Triviality ru45_mid_frame:
  execution_frame (u with vs_gas_readings := []) = execution_frame (v with vs_gas_readings := []) /\
  padded_exec_equiv {} v w /\ u.vs_gas_readings = v.vs_gas_readings ==>
  mid_frame_eq u w
Proof
  strip_tac >>
  simp[mid_frame_eq_def] >> conj_tac
  >- (fs[execution_frame_def,venom_state_component_equality] >> metis_tac[padded_exec_equiv_read_byte]) >>
  fs[padded_exec_equiv_def,execution_frame_def,fmp_prune_normalize_def,venom_state_component_equality]
QED

Triviality ru45_result:
  keep2_result_rel fn fn' r r0 /\
  lift_result (le_padded_control {}) (padded_exec_equiv {}) (padded_exec_equiv {}) r0 r' /\
  (!u. r <> OK u) /\ gas_count_suffix n s r /\ gas_count_suffix m t r0 /\
  (((?ir u. r = IntRet ir u) \/ (?u. r = Halt u)) ==> DROP n s.vs_gas_readings = DROP m t.vs_gas_readings) ==>
  (terminates r <=> terminates r') /\ (terminates r ==> mid_res r r')
Proof
  Cases_on `r` >> Cases_on `r0` >> Cases_on `r'` >>
  simp[keep2_result_rel_def,lift_result_def,terminates_def,mid_res_def,gas_count_suffix_def] >>
  rpt strip_tac >> imp_res_tac ru45_mid_frame >>
  fs[padded_exec_equiv_def,execution_frame_def,venom_state_component_equality]
QED

Triviality ru45_target_nomemtop:
  lookup_function g (stretch_ctx C form q g).ctx_functions = SOME (form q g) /\
  lookup_function g (stretch_ctx C form p g).ctx_functions = SOME (form p g) /\
  form p g = remove_unused_function_with remove_unused_keep_alloca_op (form q g) /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn)) (stretch_ctx C form q g).ctx_functions ==>
  EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn)) (stretch_ctx C form p g).ctx_functions
Proof
  strip_tac >>
  `(form q g).fn_name = g /\ (form p g).fn_name = g` by metis_tac[lookup_function_selected_name] >>
  `MEM (form q g) (stretch_ctx C form q g).ctx_functions` by metis_tac[lookup_function_MEM] >>
  fs[EVERY_MEM] >>
  rpt strip_tac >>
  `MEM fn (all_at C form 56).ctx_functions /\ fn.fn_name <> g \/ fn = form p g` by
    (fs[stretch_ctx_def,ctx_with_fn_def,replace_fn_def] >> metis_tac[fnScheduleReplacePropsTheory.MEM_MAP_replace_fn]) >>
  pop_assum strip_assume_tac
  >- (`MEM fn (stretch_ctx C form q g).ctx_functions` by
        (simp[stretch_ctx_def,ctx_with_fn_def,replace_fn_def,MEM_MAP] >> qexists_tac `fn` >> simp[]) >>
      metis_tac[]) >>
  metis_tac[ru_function_inst_members]
QED

Theorem mid_ru45_fixed_filling:
  MEM g (ctx_fn_names C0) /\
  lookup_function g (stretch_ctx C0 form q g).ctx_functions = SOME (form q g) /\
  lookup_function g (stretch_ctx C0 form p g).ctx_functions = SOME (form p g) /\
  fn_pass_step rpolicy (CFP_Simple VP_RemoveUnusedVariables)
    observed sp (form q g) out /\
  out.fpo_function = form p g /\
  o1_fn_shape_at ShapeO2 (stretch_ctx C0 form q g) (form q g) /\
  wf_ssa (form q g) /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts (form q g)) /\
  fn_calls_within (\h. list_precedes h g names) (form q g) /\
  callee_first names (MAP (form 56) (ctx_fn_names C0)) /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
    (stretch_ctx C0 form q g).ctx_functions /\
  (!s. Guard (stretch_ctx C0 form q g) (form q g) s ==>
       ctx_labels_bound (stretch_ctx C0 form q g) s.vs_labels) ==>
  mid_fn_rel Guard
    (\e. FST e = g /\ ~?i. MEM i (fn_insts (form p g)) /\ i.inst_id = SND e)
    (stretch_ctx C0 form q g) (stretch_ctx C0 form p g) (form q g) (form p g)
Proof
  strip_tac >>
  qabbrev_tac `X = stretch_ctx C0 form q g` >>
  qabbrev_tac `Y = stretch_ctx C0 form p g` >>
  qabbrev_tac `f = form q g` >>
  qabbrev_tac `h = form p g` >>
  qabbrev_tac `R = \k. list_precedes k g names` >>
  qabbrev_tac `del = \e. FST e = g /\ ~?i. MEM i (fn_insts h) /\ i.inst_id = SND e` >>
  `f.fn_name = g /\ h.fn_name = g` by metis_tac[lookup_function_selected_name] >>
  `MEM f X.ctx_functions /\ MEM h Y.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `h = remove_unused_function_with remove_unused_keep_alloca_op f` by metis_tac[ru45_actual_pass] >>
  `ctx_agree R X Y` by (simp[Abbr `R`,Abbr `X`,Abbr `Y`] >> metis_tac[stretch_scope_agree]) >>
  `~R f.fn_name` by simp[Abbr `R`,ld_list_precedes_irrefl] >>
  `fn_calls_within R f` by fs[Abbr `R`] >>
  `wf_function f /\ fn_inst_wf f /\ first_block_no_phi f` by fs[o1_fn_shape_at_def] >>
  `fn_entry_label f = fn_entry_label h` by metis_tac[ru_function_entry_label] >>
  `EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn)) Y.ctx_functions` by
    (mp_tac (Q.INST [`C` |-> `C0`] ru45_target_nomemtop) >>
     simp[Abbr `X`,Abbr `Y`,Abbr `f`,Abbr `h`] >>
     metis_tac[markerTheory.Abbrev_def]) >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts h)` by (fs[EVERY_MEM] >> metis_tac[]) >>
  qpat_x_assum `h = remove_unused_function_with _ _`
    (ASSUME_TAC o ONCE_REWRITE_RULE [GSYM markerTheory.Abbrev_def]) >>
  simp_tac std_ss [mid_fn_rel_def,LET_THM,BETA_THM] >>
  rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  qabbrev_tac `t0 = t with vs_memory := s.vs_memory` >>
  `keep2_state_agrees f h s t0 /\ le_padded_control {} t0 t` by
    (simp[Abbr `t0`] >> metis_tac[ru45_entry_pair]) >>
  `t0.vs_gas_readings = t.vs_gas_readings` by simp[Abbr `t0`] >>
  `ctx_labels_bound X s.vs_labels` by metis_tac[] >>
  `(!bb. lookup_block s.vs_current_bb f.fn_blocks = SOME bb ==>
       ?sp. eval_phis s bb.bb_instructions = OK sp) /\
   (!i u. enters_block f s u /\ active_inst f i u ==> frame_reach X f s i u)` by
    metis_tac[ru45_entry_reach] >>
  `!fuel. gas_events_blocks fuel Y h t0 = FILTER (\e. ~del e) (gas_events_blocks fuel X f s) /\
      keep2_result_rel f h (run_blocks fuel X f s) (run_blocks fuel Y h t0)` by
    (gen_tac >>
     mp_tac (Q.INST [`C` |-> `X`,`D` |-> `Y`,`fn` |-> `f`,`fn'` |-> `h`,`root` |-> `s`] ru45_run) >>
     disch_then (qspecl_then [`fuel`,`s`,`t0`] mp_tac) >>
     impl_tac >- (simp[Abbr `h`,Abbr `del`] >> metis_tac[markerTheory.Abbrev_def]) >>
     simp_tac std_ss []) >>
  `!fuel. lift_result (le_padded_control {}) (padded_exec_equiv {}) (padded_exec_equiv {})
      (run_blocks fuel Y h t0) (run_blocks fuel Y h t) /\
    ((!e. run_blocks fuel Y h t0 <> Error e) ==>
      gas_events_blocks fuel Y h t = gas_events_blocks fuel Y h t0) /\
    (?k extra. gas_events_blocks k Y h t = gas_events_blocks fuel Y h t0 ++ extra)` by
    metis_tac[ru45_padded_run] >>
  `!fuel. (terminates (run_blocks fuel X f s) <=> terminates (run_blocks fuel Y h t)) /\
     (terminates (run_blocks fuel X f s) ==> mid_res (run_blocks fuel X f s) (run_blocks fuel Y h t))` by
    (gen_tac >> irule ru45_result >> simp[run_blocks_not_OK] >>
     qexistsl_tac [`f`,`h`,`gas_count_blocks fuel Y h t0`,`gas_count_blocks fuel X f s`,`run_blocks fuel Y h t0`,`s`,`t0`] >>
     simp[run_blocks_not_OK,cj 3 gas_count_suffix] >>
     `gas_count_blocks fuel Y h t0 = LENGTH (FILTER (\e. ~del e) (gas_events_blocks fuel X f s))` by
       (qpat_assum `!fuel. gas_events_blocks _ _ _ _ = _ /\ _` (qspec_then `fuel` (mp_tac o CONJUNCT1)) >>
        disch_then (mp_tac o AP_TERM (Term `LENGTH:(string # num) list -> num`)) >> simp[gas_events_length]) >>
     qpat_assum `!fuel. _ ==> DROP _ _ = DROP _ _` (qspec_then `fuel` mp_tac) >>
     simp[Abbr `del`]) >>
  rpt conj_tac
  >- (simp[runs_rel_def] >> metis_tac[])
  >- suspend "normal" >>
  gen_tac >>
  qpat_assum `!fuel. lift_result _ _ _ _ _ /\ _`
    (qspec_then `fuel` (mp_tac o CONJUNCT2 o CONJUNCT2)) >>
  qpat_assum `!fuel. gas_events_blocks _ _ _ _ = _ /\ _`
    (qspec_then `fuel` (fn th => PURE_REWRITE_TAC [CONJUNCT1 th])) >>
  simp_tac (srw_ss()) [Abbr `del`]
QED

Resume mid_ru45_fixed_filling[normal]:
  rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `!e. run_blocks fuel X f s <> Error e` by
    (qpat_assum `(?ir u. run_blocks fuel X f s = IntRet ir u) \/ _` mp_tac >>
     Cases_on `run_blocks fuel X f s` >> fs[]) >>
  `!e. run_blocks fuel' Y h t <> Error e` by
    (qpat_assum `(?ir u. run_blocks fuel' Y h t = IntRet ir u) \/ _` mp_tac >>
     Cases_on `run_blocks fuel' Y h t` >> fs[]) >>
  qabbrev_tac `k = MAX fuel fuel'` >>
  `fuel <= k /\ fuel' <= k` by simp[Abbr `k`] >>
  `run_blocks k X f s = run_blocks fuel X f s /\
    gas_events_blocks k X f s = gas_events_blocks fuel X f s` by
    (mp_tac (Q.SPECL [`fuel`,`X`,`f`,`s`,`k`] (cj 3 gas_events_fuel_extension)) >> simp[]) >>
  `run_blocks k Y h t = run_blocks fuel' Y h t /\
    gas_events_blocks k Y h t = gas_events_blocks fuel' Y h t` by
    (mp_tac (Q.SPECL [`fuel'`,`Y`,`h`,`t`,`k`] (cj 3 gas_events_fuel_extension)) >> simp[]) >>
  `!e. run_blocks k Y h t <> Error e` by metis_tac[] >>
  `!e. run_blocks k Y h t0 <> Error e` by
    (qpat_assum `!fuel. lift_result _ _ _ _ _ /\ _` (qspec_then `k` (mp_tac o CONJUNCT1)) >>
     Cases_on `run_blocks k Y h t0` >> Cases_on `run_blocks k Y h t` >> fs[lift_result_def] >> metis_tac[]) >>
  qpat_assum `!fuel. lift_result _ _ _ _ _ /\ _` (qspec_then `k` (mp_tac o CONJUNCT1 o CONJUNCT2)) >>
  qpat_assum `!fuel. gas_events_blocks _ _ _ _ = _ /\ _` (qspec_then `k` (mp_tac o CONJUNCT1)) >>
  simp[Abbr `del`]
QED
Finalise mid_ru45_fixed_filling
