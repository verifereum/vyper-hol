(* Resource initialization at the common post-check endpoint. *)
Theory defaultEntryResourceInit
Ancestors
  defaultConcreteRegistrationDefs defaultEntryPrefix defaultDispatchFacts
  entryValidatedResources entryReachBodyInitialResources entryReachBodyFmp
  entryRegistrationCursorHistory entryValueRevertPtr acceptedContextPhi
  ctorDeployMemoryFrontier allocaFrontierRoom allocaFrontierBound vyperLoweringCorrect
  vyperCompiler venomWf fcgDefs moduleLoweringProps compileEnv finite_map
  venomMemProps abiAllocationHistory exprLoweringProps
  venomInstProofs1 contextCodegenRel list ptrDiscipline venomInst arithmetic
  externalEntryChecks moduleLowering emitHelperProps entryDispatchProps
  sourceValueRejection vyperContext vyperInterpreter loweringStateRelDefs
  rich_list fragExec venomInstIdsProps entryRejectCode entryPrefixPtr entryPtrSeamPrefix
  runtimeBodyStartDefs entryDispatchPtr fragGasPathMem fragGasOriginPtrLoop fragGasOriginPtr
  entryDispatchCounters groupedEntryCounters

Theorem default_prefix_entry_frame:
  vars_pc_only initial s ==> default_registration_entry_frame initial s
Proof
  rw[vars_pc_only_def, default_registration_entry_frame_def] >>
  pop_assum (SUBST1_TAC o SYM) >> simp[]
QED

Theorem default_post_checks_resources:
  lower_vyper_runtime_unit tops rpolicy = SOME unit /\
  supported_program tops /\ initial_venom_state_rel tops am tx initial /\
  (ctx_has_dalloca unit.cu_context ==>
    unit_alloca_budget unit.cu_context <= w2n initial.vs_initial_fmp /\
    w2n initial.vs_initial_fmp < 2 ** 254) /\
  venomInst$lookup_function "__entry" unit.cu_context.ctx_functions = SOME fn /\
  vars_pc_only initial s /\
  compile_entry_checks mc pay sc = ((),st) /\ sc.cs_current_insts = [] /\
  fn_has_code sc st fn /\ fresh_vars_wrt st s /\ ~s.vs_halted /\
  s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\
  tn.t_mem = {} /\ tn.t_stor = {} /\ tn.t_trans = {} /\ tn.t_imm = {} ==>
  default_registration_resources unit.cu_context fn site 0 st s tn /\
  default_registration_entry_frame initial s
Proof
  strip_tac >>
  drule_all entry_checks_start_allocation_resources >> strip_tac >>
  drule lower_vyper_runtime_unit_context_entry >> strip_tac >> gvs[] >>
  `alloca_room unit.cu_context fn s` by
    (irule validated_entry_alloca_room >> simp[] >> metis_tac[]) >>
  `alloca_history fn s` by
    (irule entry_checks_cursor_alloca_history >> simp[] >>
     qexistsl [`mc`, `pay`, `sc`, `st`] >> simp[]) >>
  `ctx_wf unit.cu_context` by
    (drule lowering_context_ok_integrity >> strip_tac >>
     drule lowering_context_ok_bridge >> strip_tac >>
     simp[ctx_wf_def, ctx_has_entry_def, ctx_fn_names_def, MEM_MAP] >>
     metis_tac[lookup_function_MEM, lookup_function_result_name]) >>
  `alloca_frontier_inv unit.cu_context fn site s` by
    (irule entry_root_zero_frontier >> goal_assum $ drule_at Any >> simp[] >>
     metis_tac[lowering_context_ok_integrity, lowering_context_ok_bridge,
       reachable_call_graph_acyclic_def]) >>
  `s.vs_fmp = s.vs_initial_fmp /\ s.vs_initial_fmp = initial.vs_initial_fmp` by
    fs[vars_pc_only_def, venomStateTheory.venom_state_component_equality, initial_venom_state_rel_def] >>
  `fmp_room unit.cu_context fn s` by
    (irule entry_frontier_fmp_room >>
     rpt conj_tac >> TRY (qexists_tac `site` >> first_assum ACCEPT_TAC) >> fs[]) >>
  simp[default_registration_resources_def, default_prefix_entry_frame,
       allocas_from_def, alloca_frontier_inv_from_def, GSYM alloca_frontier_inv_def] >>
  drule lowering_context_ok_alloca_budget >>
  gvs[alloca_frontier_inv_def] >> decide_tac
QED

Theorem default_external_bodies_next_var:
  !packages sa sb. compile_external_fn_bodies packages sa = ((),sb) ==>
  sa.cs_next_var <= sb.cs_next_var
Proof
  Induct >- simp[compile_external_fn_bodies_def, comp_return_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp_tac std_ss [compile_external_fn_bodies_def, compile_external_fn_body_def,
                   comp_ignore_bind_def, comp_bind_def] >>
  Cases_on `new_block h0 sa` >>
  rename1 `new_block h0 sa = (old,s1)` >> simp[] >>
  Cases_on `compile_entry_checks h3 h4 s1` >>
  rename1 `compile_entry_checks h3 h4 s1 = (u,s2)` >>
  Cases_on `u` >> simp[] >>
  Cases_on `compile_external_function_body h1 h2 h5 h6 h7 h8 h9 h10 s2` >>
  rename1 `compile_external_function_body _ _ _ _ _ _ _ _ _ = (u,s3)` >>
  Cases_on `u` >> simp[] >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  drule new_block_props >> strip_tac >>
  drule compile_entry_checks_next_var >> strip_tac >>
  drule compile_external_function_body_next_var >> strip_tac >> decide_tac
QED

(* Compiler placement is an explicit interface input. Both selected and fallback
   placements exported by default_dispatch_cases have this form; packages is
   respectively the selected prefix or all external packages. *)
Theorem default_entry_prefix_resources:
  lower_vyper_runtime_unit tops rpolicy = SOME unit /\ supported_program tops /\
  source_typing_ok tops am tx /\ initial_venom_state_rel tops am tx vs /\
  (ctx_has_dalloca unit.cu_context ==>
    unit_alloca_budget unit.cu_context <= w2n vs.vs_initial_fmp /\
    w2n vs.vs_initial_fmp < 2 ** 254) /\
  venomInst$lookup_function "__entry" unit.cu_context.ctx_functions = SOME fn /\
  send_call_value mut
    (initial_evaluation_context am.sources am.layouts tx NONE)
    (initial_state am [env] with
      <|outcomes := SOME vs.vs_outcomes; requests := []|>) = (INL (),es0) /\
  sels = MAP (\(sel,lbl,z). (sel,lbl))
    (build_selectors (type_env tops) (FST (classify_functions tops))) /\
  compile_selector_dispatch_linear sels fallback ds = ((),de) /\
  fn_has_code ds de fn /\ ds.cs_current_bb = elbl /\ ds.cs_current_insts = [] /\
  cs_extends de opened /\
  compile_external_fn_bodies packages de = ((),before) /\
  new_block (linear_dispatch_target vs.vs_call_ctx.cc_calldata sels fallback)
    before = (before.cs_current_bb,opened) /\
  compile_entry_checks mc pay opened = ((),st) /\ fn_has_code opened st fn /\
  cs_extends opened st /\ pay = (mut = Payable) /\
  (mc <= 4 \/ mc <= LENGTH vs.vs_call_ctx.cc_calldata) ==>
  ?s G tn.
    gas_path_mem unit.cu_context fn
      (vs with <|vs_prev_bb := NONE; vs_current_bb := elbl; vs_inst_idx := 0|>)
      0 (OK s) /\
    (!D explicit. gas_origin_ptr_path F (D,0,explicit,unit.cu_context,fn,[])
      (vs with <|vs_prev_bb := NONE; vs_current_bb := elbl; vs_inst_idx := 0|>,
       FEMPTY,entry_taint) [] (OK s,G,tn)) /\
    vars_pc_only
      (vs with <|vs_prev_bb := NONE; vs_current_bb := elbl; vs_inst_idx := 0|>) s /\
    default_registration_resources unit.cu_context fn site 0 st s tn /\
    default_registration_entry_frame vs s /\
    (!D. (!fuel. ptr_safe_run F D 0 fuel unit.cu_context fn [] G tn s) ==>
      !fuel. ptr_safe_blocks F D 0 fuel unit.cu_context fn [] FEMPTY entry_taint
        (vs with <|vs_prev_bb := NONE; vs_current_bb := elbl; vs_inst_idx := 0|>))
Proof
  strip_tac >>
  drule lower_vyper_runtime_unit_context_entry >> strip_tac >> gvs[] >>
  `MEM fn unit.cu_context.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `fn_inst_ids_distinct fn` by
    (`ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn))` by
       metis_tac[ctx_inst_ids_distinct_fn, lowering_context_ok_static_integrity] >>
     gvs[fn_inst_ids_distinct_def, fn_insts_def, fn_insts_blocks_map_id]) >>
  drule new_block_props >> strip_tac >>
  `de.cs_next_var <= opened.cs_next_var` by
    (drule default_external_bodies_next_var >> simp[]) >>
  `?bb. lookup_block opened.cs_current_bb fn.fn_blocks = SOME bb` by
    metis_tac[fn_has_code_start] >>
  `!bb. lookup_block opened.cs_current_bb fn.fn_blocks = SOME bb ==>
        phi_prefix_length bb.bb_instructions = 0` by
    metis_tac[lowering_context_ok_block_phi] >>
  qspecl_then [`type_env tops`, `FST (classify_functions tops)`]
    assume_tac linear_selectors_lt >>
  drule_all initial_entry_dispatch_scalars >>
  disch_then (qspecl_then [`0`, `ds.cs_current_bb`, `ds`] strip_assume_tac) >>
  `mut = Payable \/ vs.vs_call_ctx.cc_callvalue = 0w` by
    (drule send_call_value_success_condition >>
     simp[initial_evaluation_context_def] >> strip_tac >>
     fs[initial_venom_state_rel_def, venom_env_rel_def, call_ctx_rel_def]) >>
  `allocas_below_fmp
     (vs with <|vs_prev_bb := NONE; vs_current_bb := ds.cs_current_bb; vs_inst_idx := 0|>)` by
    (irule initial_entry_allocas_below_fmp >>
     goal_assum (drule_at Any) >> simp[vars_pc_only_def]) >>
  drule default_entry_prefix_joint >>
  disch_then (qspecl_then [`st`,
    `vs with <|vs_prev_bb := NONE; vs_current_bb := ds.cs_current_bb; vs_inst_idx := 0|>`,
    `mut = Payable`, `opened`, `mc`, `fn`, `unit.cu_context`] mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  rename1 `vars_pc_only _ s` >>
  `vars_pc_only vs s` by
    (irule vars_pc_only_trans >>
     qexists_tac `vs with <|vs_prev_bb := NONE; vs_current_bb := ds.cs_current_bb; vs_inst_idx := 0|>` >>
     simp[] >> simp[vars_pc_only_def]) >>
  drule_at (Pat `vars_pc_only vs s`) default_post_checks_resources >>
  disch_then (drule_at (Pat `compile_entry_checks mc _ opened = _`)) >>
  disch_then (drule_at (Pat `fn_has_code opened st fn`)) >>
  disch_then (drule_at (Pat `lower_vyper_runtime_unit tops rpolicy = SOME unit`)) >>
  disch_then (drule_at (Pat `initial_venom_state_rel tops am tx vs`)) >>
  disch_then (mp_tac o Q.INST [`tn` |-> `tn2`, `site` |-> `site`] o SPEC_ALL) >>
  (impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE (simp[] >> NO_TAC)))) >>
  strip_tac >>
  qexistsl [`s`, `G2`, `tn2`] >> simp[]
QED

Theorem default_runtime_entry_prefix_resources:
  lower_vyper_runtime_unit tops rpolicy = SOME unit /\ supported_program tops /\
  source_typing_ok tops am tx /\ initial_venom_state_rel tops am tx vs /\
  ~EXISTS external_has_defaults (FST (classify_functions tops)) /\
  (ctx_has_dalloca unit.cu_context ==>
    unit_alloca_budget unit.cu_context <= w2n vs.vs_initial_fmp /\
    w2n vs.vs_initial_fmp < 2 ** 254) /\
  venomInst$lookup_function "__entry" unit.cu_context.ctx_functions = SOME fn /\
  send_call_value mut
    (initial_evaluation_context am.sources am.layouts tx NONE)
    (initial_state am [env] with
      <|outcomes := SOME vs.vs_outcomes; requests := []|>) = (INL (),es0) /\
  sels = MAP (\(sel,lbl,z). (sel,lbl))
    (build_selectors (type_env tops) (FST (classify_functions tops))) /\
  packages = MAP (set_external_package_target rpolicy.rpol_target o
    package_external_fn tops T (K global_nonreentrant_slot))
    (FST (classify_functions tops)) /\
  linear_runtime_dispatch_prefix fallback ds mid de /\ fn_has_code ds de fn /\
  ds.cs_current_bb = elbl /\ ds.cs_current_insts = [] /\
  ((linear_runtime_selected_open sels packages mid de pkg opened /\
    (!fl. linear_dispatch_target vs.vs_call_ctx.cc_calldata sels fl = FST pkg)) \/
   (linear_runtime_fallback_open sels packages fallback mid de opened /\
    linear_dispatch_target vs.vs_call_ctx.cc_calldata sels fallback = fallback)) /\
  compile_entry_checks mc pay opened = ((),st) /\ fn_has_code opened st fn /\
  pay = (mut = Payable) /\
  (mc <= 4 \/ mc <= LENGTH vs.vs_call_ctx.cc_calldata) ==>
  ?s G tn.
    gas_path_mem unit.cu_context fn
      (vs with <|vs_prev_bb := NONE; vs_current_bb := elbl; vs_inst_idx := 0|>)
      0 (OK s) /\
    (!D explicit. gas_origin_ptr_path F (D,0,explicit,unit.cu_context,fn,[])
      (vs with <|vs_prev_bb := NONE; vs_current_bb := elbl; vs_inst_idx := 0|>,
       FEMPTY,entry_taint) [] (OK s,G,tn)) /\
    vars_pc_only
      (vs with <|vs_prev_bb := NONE; vs_current_bb := elbl; vs_inst_idx := 0|>) s /\
    default_registration_resources unit.cu_context fn site 0 st s tn /\
    default_registration_entry_frame vs s /\
    (!D. (!fuel. ptr_safe_run F D 0 fuel unit.cu_context fn [] G tn s) ==>
      !fuel. ptr_safe_blocks F D 0 fuel unit.cu_context fn [] FEMPTY entry_taint
        (vs with <|vs_prev_bb := NONE; vs_current_bb := elbl; vs_inst_idx := 0|>))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `sels = MAP _ _` SUBST_ALL_TAC >>
  qpat_x_assum `packages = MAP _ _` SUBST_ALL_TAC >>
  qabbrev_tac `ss = vs with <|vs_prev_bb := NONE; vs_current_bb := elbl; vs_inst_idx := 0|>` >>
  `vars_pc_only vs ss` by simp[Abbr `ss`,vars_pc_only_def] >>
  drule_all initial_entry_dispatch_scalars >>
  disch_then (qspecl_then [`0`,`elbl`,`ds`] mp_tac) >>
  qpat_assum `Abbrev (ss = _)`
    (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  simp[] >>
  strip_tac >>
  `allocas_below_fmp ss` by
    (irule initial_entry_allocas_below_fmp >> qexistsl_tac [`am`,`tops`,`tx`,`vs`] >> simp[]) >>
  `!lbl bb. lookup_block lbl fn.fn_blocks = SOME bb ==>
     phi_prefix_length bb.bb_instructions = 0` by
    (rpt strip_tac >> drule_all lower_vyper_runtime_unit_block_phi >> simp[]) >>
  `?t G1 tn1.
      gas_path_mem unit.cu_context fn ss 0 (OK t) /\
      (!D explicit. gas_origin_ptr_path F (D,0,explicit,unit.cu_context,fn,[])
        (ss,FEMPTY,entry_taint) [] (OK t,G1,tn1)) /\
      vars_pc_only ss t /\ fresh_vars_wrt opened t /\ ~t.vs_halted /\
      t.vs_current_bb = opened.cs_current_bb /\ t.vs_inst_idx = 0 /\
      opened.cs_current_insts = [] /\
      tn1.t_mem = entry_taint.t_mem /\ tn1.t_stor = entry_taint.t_stor /\
      tn1.t_trans = entry_taint.t_trans /\ tn1.t_imm = entry_taint.t_imm /\
      !D. (!fuel. ptr_safe_blocks F D 0 fuel unit.cu_context fn [] G1 tn1 t) ==>
        !fuel. ptr_safe_run F D 0 fuel unit.cu_context fn [] FEMPTY entry_taint ss` by
    (qpat_x_assum `(linear_runtime_selected_open _ _ _ _ _ _ /\ _) \/ _`
       (DISJ_CASES_THEN (map_every assume_tac o CONJUNCTS))
     >- (`opened.cs_current_bb = FST pkg /\ opened.cs_current_insts = []` by
          (qpat_assum `linear_runtime_selected_open _ _ _ _ _ _` mp_tac >>
           rewrite_tac[linear_runtime_selected_open_def] >> strip_tac >>
           imp_res_tac new_block_props >> simp[]) >>
         drule_all source_linear_selected_ptr_endpoint >>
         disch_then (qx_choosel_then [`t`,`G1`,`tn1`] strip_assume_tac) >>
         qexistsl_tac [`t`,`G1`,`tn1`] >> fs[Abbr `ss`]) >>
     drule_all source_runtime_linear_dispatch_code >>
     disch_then (qx_choose_then `sc` strip_assume_tac) >>
     `sc = opened` by gvs[linear_runtime_fallback_open_def] >>
     qpat_x_assum `sc = opened` SUBST_ALL_TAC >>
     qpat_assum `linear_runtime_dispatch_prefix _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [linear_runtime_dispatch_prefix_def]) >>
     qabbrev_tac `sels = MAP (\(sel,lbl,z). (sel,lbl))
       (build_selectors (type_env tops) (FST (classify_functions tops)))` >>
     qabbrev_tac `packages = MAP (set_external_package_target rpolicy.rpol_target o
       package_external_fn tops T (K global_nonreentrant_slot))
       (FST (classify_functions tops))` >>
     `EVERY (\(sel,lbl). sel < 2 ** 32) sels` by simp[Abbr `sels`,linear_selectors_lt] >>
     `EVERY (\p. IS_SOME (ALOOKUP packages (SND p))) sels` by
       simp[Abbr `sels`,Abbr `packages`,source_linear_selectors_have_packages] >>
     mp_tac (Q.INST [`fallback` |-> `fallback`, `st` |-> `ds`, `ds` |-> `de`,
       `selectors` |-> `sels`, `packages` |-> `packages`, `fb_st` |-> `opened`,
       `ss` |-> `ss`, `fn` |-> `fn`, `ctx` |-> `unit.cu_context`,
       `lo` |-> `0`, `PG` |-> `[]`, `G` |-> `FEMPTY`, `tn` |-> `entry_taint`]
       linear_runtime_dispatch_ptr_endpoint) >>
     impl_tac >- (simp[Abbr `ss`] >> metis_tac[]) >>
     disch_then (qx_choosel_then [`t`,`G1`,`tn1`,`fin`] strip_assume_tac) >>
     qpat_assum `linear_runtime_fallback_open _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [linear_runtime_fallback_open_def]) >>
     `opened.cs_current_bb = fallback /\ opened.cs_current_insts = [] /\
       fin.cs_next_var <= opened.cs_next_var` by
       (`fin = last` by gvs[] >> gvs[] >> drule new_block_props >>
        drule emit_inst_extends >> simp[]) >>
     qexistsl_tac [`t`,`G1`,`tn1`] >>
     `ss.vs_call_ctx = vs.vs_call_ctx` by simp[Abbr `ss`] >>
     fs[] >> irule fresh_vars_wrt_mono >> qexists_tac `fin` >> simp[]) >>
  suspend "checks"
QED

Resume default_runtime_entry_prefix_resources[checks]:
  (Q_TAC (fn tm => SUBGOAL_THEN tm ASSUME_TAC)
    `mut = Payable \/ vs.vs_call_ctx.cc_callvalue = 0w`
   >- (drule send_call_value_success_condition >>
       simp[initial_evaluation_context_def] >> strip_tac >>
       fs[initial_venom_state_rel_def,venom_env_rel_def,call_ctx_rel_def])) >>
  `vars_pc_only vs t` by metis_tac[vars_pc_only_trans] >>
  `t.vs_call_ctx = vs.vs_call_ctx` by metis_tac[vars_pc_only_fields] >>
  `allocas_from 0 t` by simp[allocas_from_def] >>
  `allocas_below_fmp t` by
    (irule initial_entry_allocas_below_fmp >> qexistsl_tac [`am`,`tops`,`tx`,`vs`] >> simp[]) >>
  mp_tac (Q.INST [`m` |-> `mc`, `st` |-> `opened`, `st'` |-> `st`]
    (SPEC_ALL default_entry_checks_ptr_endpoint_frame) |>
    Q.INST [`tn` |-> `tn1`, `s` |-> `t`, `lo` |-> `0`, `fn` |-> `fn`,
       `ctx` |-> `unit.cu_context`, `PG` |-> `[]`, `G` |-> `G1`]) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`u`,`G2`,`tn2`] (map_every assume_tac o CONJUNCTS)) >>
  `vars_pc_only ss u /\ vars_pc_only vs u` by metis_tac[vars_pc_only_trans] >>
  `default_registration_resources unit.cu_context fn site 0 st u tn2 /\
    default_registration_entry_frame vs u` by
    (mp_tac (Q.INST [`mc` |-> `mc`, `sc` |-> `opened`, `initial` |-> `vs`,
       `s` |-> `u`, `tn` |-> `tn2`, `pay` |-> `mut = Payable`]
       default_post_checks_resources) >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs[entry_taint_def]) >>
     disch_then ACCEPT_TAC) >>
  qexistsl_tac [`u`,`G2`,`tn2`] >>
  qpat_assum `Abbrev (ss = _)`
    (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  simp[] >> rpt conj_tac
  >- metis_tac[gas_path_mem_then, ADD_0]
  >- metis_tac[gas_origin_ptr_path_trans] >>
  rpt strip_tac >>
  `!fuel. ptr_safe_run F D 0 fuel unit.cu_context fn [] G1 tn1 t` by metis_tac[] >>
  `!fuel. ptr_safe_blocks F D 0 fuel unit.cu_context fn [] G1 tn1 t` by
    (irule ptr_safe_blocks_from_phi_free_run >> simp[] >>
     `cs_extends opened st` by metis_tac[compile_entry_checks_ci_mono,ci_mono_def,pairTheory.SND] >>
     drule_all fn_has_code_start >> disch_then (qx_choose_then `bb` strip_assume_tac) >>
     qexists_tac `bb` >> simp[] >>
     qpat_assum `!lbl bb. _ ==> phi_prefix_length _ = 0`
       (qspecl_then [`opened.cs_current_bb`,`bb`] mp_tac) >> simp[]) >>
  qpat_assum `linear_runtime_dispatch_prefix _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [linear_runtime_dispatch_prefix_def]) >>
  drule_all compile_linear_dispatch_prefix_layout >> strip_tac >>
  irule ptr_safe_blocks_nonphi_run >>
  simp[Abbr `ss`] >>
  qexistsl_tac [`b0`,`mk_inst ds.cs_next_id CALLDATASIZE []
    [STRING #"%" (toString ds.cs_next_var)]`] >>
  gvs[mk_inst_def,linear_runtime_dispatch_prefix_def]
QED

Finalise default_runtime_entry_prefix_resources
