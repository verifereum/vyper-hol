(* The selected dispatch/check prefix depends only on raw hit and head-size facts.
   No canonical calldata encoding or successful argument decoder is required. *)
Theory dispatchedSelectedPrefix
Ancestors
  acceptedContextPhi
  defaultDispatchRouting registrationRejectMetadata
  selectedEntryPrefixCode entryStateRel entryChecksPassPtr entryPrefixPtr
  sourceValueRejection loweringShapeSource loweringShapeProps o1PipelineCorrect
  supportedNames supportedProgramProps
  loweringShapeDefs unitShapeDefs venomExecProofs entryValueRevertPtr
  entryDispatchPtr entryRejectCode actualRegistrationCode entryLocals
  actualEntryAllocationFrame runtimeBodyStartDefs entryDispatchProps externalEntryChecks
  moduleLoweringProps stmtLoweringProps exprLoweringProps vyperInterpreter
  vyperContext venomExecSemantics venomState compileEnv loweringStateRelDefs
  e2eDefs supportedProgram compileVyper fragExec venomInst contextCodegenRel
  ptrDiscipline ptrSafeRun vyperLoweringCorrect bodyPtrDefs moduleLowering
  venomWf fragGasOriginPtr fragGasPathMem arithmetic list

Theorem dispatched_selected_registration_prefix_nr:
  !tops rpolicy unit am tx ret vs mut nr args fbody env es0 efn elbl tvs.
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    supported_program tops /\
    ~EXISTS external_has_defaults (FST (classify_functions tops)) /\
    source_typing_ok tops am tx /\
    source_deployment_rel tops am tx /\
    MEM (subst_consts_fn (module_consts_env tops [])
      (mut,nr,lookup_raw_return_or_F (NONE:num option) tx.function_name External tops,
       tx.function_name,args,([]:expr list),ret,fbody)) (FST (classify_functions tops)) /\
    4 <= LENGTH vs.vs_call_ctx.cc_calldata /\
    FIND (\(n,ts). abi_method_id (type_env tops) n ts =
      cd_selector vs.vs_call_ctx.cc_calldata)
      (abi_external_signatures tops) = SOME (tx.function_name,MAP SND args) /\
    OPT_MMAP (evaluate_type (type_env tops)) (MAP SND args) = SOME tvs /\
    4 + SUM (MAP tv_abi_size tvs) <= LENGTH vs.vs_call_ctx.cc_calldata /\
    initial_venom_state_rel tops am tx vs /\
    lookup_function NONE tx.function_name External tops =
      SOME (mut, nr, args, [], ret, fbody) /\
    bind_arguments (type_env tops) args tx.args = SOME env /\
    send_call_value mut
      (initial_evaluation_context am.sources am.layouts tx NONE)
      (initial_state am [env] with
         <| outcomes := SOME vs.vs_outcomes; requests := [] |>) =
      (INL (), es0) /\
    lookup_function "__entry" unit.cu_context.ctx_functions = SOME efn /\
    fn_entry_label efn = SOME elbl ==>
    ?pbody lbl cenv0 pos_args min_cds is_payable nkey ut' iv rt st cenv sa st' s1
     G1 tn1.
      pbody = subst_consts_stmts (module_consts_env tops []) fbody /\
      set_external_package_target rpolicy.rpol_target
        (package_external_fn tops T (K global_nonreentrant_slot)
           (subst_consts_fn (module_consts_env tops [])
             (mut, nr, lookup_raw_return_or_F (NONE : num option)
                tx.function_name External tops,
              tx.function_name, args, [], ret, fbody))) =
        (lbl, cenv0, pos_args, min_cds, is_payable, nr, nkey, ut', iv, pbody, rt) /\
      runtime_selected_body_start tops rpolicy
        (lbl, cenv0, pos_args, min_cds, is_payable, nr, nkey, ut', iv, pbody, rt) st /\
      compile_register_positional_args cenv0 pos_args 4 st = (cenv, sa) /\
      compile_guarded_body cenv nr nkey ut' iv pbody rt sa = ((), st') /\
      fn_has_code st sa efn /\ fn_has_code sa st' efn /\
      fn_inst_ids_distinct efn /\
      local_ptrs_reserved cenv sa /\ ~block_is_terminated sa /\
      cenv.ce_return_buf = NONE /\
      gas_path_mem unit.cu_context efn
        (vs with <| vs_prev_bb := NONE; vs_current_bb := elbl;
                    vs_inst_idx := 0 |>) 0 (OK s1) /\
      (!D explicit.
         gas_origin_ptr_path (D, 0, explicit, unit.cu_context, efn, [])
           (vs with <| vs_prev_bb := NONE; vs_current_bb := elbl;
                       vs_inst_idx := 0 |>, FEMPTY, entry_taint)
           [] (OK s1, G1, tn1)) /\
      vars_pc_only
        (vs with <| vs_prev_bb := NONE; vs_current_bb := elbl;
                    vs_inst_idx := 0 |>) s1 /\
      s1.vs_gas_readings = vs.vs_gas_readings /\
      fresh_vars_wrt st s1 /\ ~s1.vs_halted /\
      s1.vs_current_bb = st.cs_current_bb /\
      s1.vs_inst_idx = LENGTH st.cs_current_insts /\
      tn1.t_mem = {} /\ tn1.t_stor = {} /\ tn1.t_trans = {} /\ tn1.t_imm = {} /\
      !D. (!fuel. ptr_safe_run D 0 fuel unit.cu_context efn [] G1 tn1 s1) ==>
          !fuel. ptr_safe_blocks D 0 fuel unit.cu_context efn [] FEMPTY entry_taint
            (vs with <| vs_prev_bb := NONE; vs_current_bb := elbl; vs_inst_idx := 0 |>)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `source_deployment_rel _ _ _` kall_tac >>
  qabbrev_tac `pkg = set_external_package_target rpolicy.rpol_target
    (package_external_fn tops T (K global_nonreentrant_slot)
      (mut, nr, lookup_raw_return_or_F (NONE : num option)
        tx.function_name External tops, tx.function_name, args, [], ret, fbody))` >>
  PairCases_on `pkg` >>
  `pkg0 = "fn_" ++ tx.function_name /\ pkg4 = (mut = Payable) /\
   pkg5 = nr /\ pkg9 = fbody` by
    (qpat_x_assum `Abbrev _` mp_tac >>
     simp[markerTheory.Abbrev_def, set_external_package_target_def,
          package_external_fn_def] >> strip_tac >> gvs[]) >>
  fs[] >>
  `set_external_package_target rpolicy.rpol_target
    (package_external_fn tops T (K global_nonreentrant_slot)
      (mut,nr,lookup_raw_return_or_F (NONE:num option) tx.function_name External tops,
       tx.function_name,args,([] : expr list),ret,fbody)) =
    ("fn_" ++ tx.function_name,pkg1,pkg2,pkg3,mut = Payable,nr,pkg6,pkg7,pkg8,fbody,pkg10)` by
    (qpat_x_assum `set_external_package_target _ _ = _` mp_tac >>
     simp[package_external_fn_def]) >>
  `ALL_DISTINCT (FLAT (MAP (external_name_keys_toplevel (NONE:num option)) tops))` by
    metis_tac[source_typing_ok_external_names_distinct] >>
  `set_external_package_target rpolicy.rpol_target
    (package_external_fn tops T (K global_nonreentrant_slot)
      (subst_consts_fn (module_consts_env tops [])
        (mut,nr,lookup_raw_return_or_F (NONE:num option) tx.function_name External tops,
         tx.function_name,args,([] : expr list),ret,fbody))) =
    ("fn_" ++ tx.function_name,pkg1,pkg2,pkg3,mut = Payable,nr,pkg6,pkg7,pkg8,
     subst_consts_stmts (module_consts_env tops []) fbody,pkg10)` by
    (rewrite_tac[GSYM entryDispatchPropsTheory.external_package_subst_consts] >> simp[]) >>
  fs[] >>
  `~EXISTS external_has_defaults (FST (classify_functions tops))` by fs[] >>
  drule_all classified_entry_prefix_structure >> strip_tac >>
  suspend "dispatch"
QED

Resume dispatched_selected_registration_prefix_nr[dispatch]:
  drule_all initial_entry_dispatch_scalars >>
  disch_then (qspecl_then [`0`, `elbl`, `ds`] strip_assume_tac) >>
  qabbrev_tac `ss = vs with <|vs_prev_bb := NONE; vs_current_bb := elbl; vs_inst_idx := 0|>` >>
  `allocas_below_fmp ss` by
    (irule initial_entry_allocas_below_fmp >>
     goal_assum (drule_at Any) >> simp[Abbr `ss`, vars_pc_only_def]) >>
  qspecl_then [`type_env tops`, `FST (classify_functions tops)`]
    assume_tac entryDispatchPropsTheory.linear_selectors_lt >>
  `!lbl bb. lookup_block lbl efn.fn_blocks = SOME bb ==>
     phi_prefix_length bb.bb_instructions = 0` by
    (rpt strip_tac >> drule_all lower_vyper_runtime_unit_block_phi >> simp[]) >>
  drule_all source_runtime_linear_dispatch_code >> simp[] >> strip_tac >>
  qpat_assum `linear_runtime_dispatch_prefix _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [linear_runtime_dispatch_prefix_def]) >>
  qabbrev_tac `sels = MAP (\(sel,lbl,z). (sel,lbl))
    (build_selectors (type_env tops) (FST (classify_functions tops)))` >>
  qabbrev_tac `packs = MAP (set_external_package_target rpolicy.rpol_target o
    package_external_fn tops T (K global_nonreentrant_slot))
    (FST (classify_functions tops))` >>
  mp_tac (Q.INST [`fallback` |-> `fb`, `st` |-> `ds`, `ds` |-> `de`,
    `selectors` |-> `sels`, `packages` |-> `packs`, `fb_st` |-> `sc`,
    `ss` |-> `ss`, `fn` |-> `efn`, `ctx` |-> `unit.cu_context`,
    `lo` |-> `0`, `PG` |-> `[]`, `G` |-> `FEMPTY`, `tn` |-> `entry_taint`]
    linear_runtime_dispatch_ptr_endpoint) >>
  impl_tac >-
    (simp[Abbr `ss`, Abbr `sels`, Abbr `packs`, source_linear_selectors_have_packages] >>
     metis_tac[]) >>
  disch_then (qx_choosel_then [`tt`,`G1`,`tn1`,`fin`] strip_assume_tac) >>
  `ALL_DISTINCT (MAP FST (build_selectors (type_env tops)
      (FST (classify_functions tops))))` by
    fs[supported_program_def, supported_declaration_names_def,
       supported_selectors_distinct_def] >>
  `4 <= LENGTH vs.vs_call_ctx.cc_calldata` by decide_tac >>
  qpat_assum `MEM (subst_consts_fn _ _) _`
    (assume_tac o SIMP_RULE std_ss
      [constSubstTheory.subst_consts_fn_def, constSubstTheory.subst_consts_expr_def]) >>
  drule_all default_raw_selected_target >> strip_tac >>
  `ALL_DISTINCT (MAP SND sels)` by
    (`MAP SND sels = MAP (FST o SND)
        (build_selectors (type_env tops) (FST (classify_functions tops)))` by
       (simp[Abbr `sels`, MAP_MAP_o] >> AP_THM_TAC >> AP_TERM_TAC >>
        simp[FUN_EQ_THM, pairTheory.FORALL_PROD]) >>
     `MAP (FST o SND)
           (build_selectors (type_env tops) (FST (classify_functions tops))) =
        MAP FST packs` by
       simp[Abbr `packs`, runtime_external_selector_labels] >>
     PURE_ASM_REWRITE_TAC [] >> simp[Abbr `packs`, runtime_external_selector_labels] >>
     drule classified_external_labels_distinct >>
     simp[stringTheory.STRCAT_EQNS]) >>
  `selector_hit (calldata_method_id vs.vs_call_ctx.cc_calldata) sels =
       SOME ("fn_" ++ tx.function_name)` by
    (`linear_dispatch_target vs.vs_call_ctx.cc_calldata sels "" =
       "fn_" ++ tx.function_name` by
       simp[Abbr `sels`, stringTheory.STRCAT_EQNS] >>
     `EVERY (\(sel,lbl). sel < 2 ** 32) sels` by
       simp[Abbr `sels`, entryDispatchPropsTheory.linear_selectors_lt] >>
     qspecl_then [`sels`,`vs.vs_call_ctx.cc_calldata`,`""`] mp_tac
       linear_dispatch_target_selector_hit >>
     simp[] >>
     Cases_on `selector_hit (calldata_method_id vs.vs_call_ctx.cc_calldata) sels` >>
     fs[stringTheory.STRCAT_EQNS]) >>
  `fresh_vars_wrt opened tt` by
    (qpat_assum `!pkg opened. _ ==> fresh_vars_wrt opened tt` irule >>
     fs[Abbr `ss`] >>
     qexists_tac `("fn_" ++ tx.function_name,pkg1,pkg2,pkg3,mut = Payable,nr,
       pkg6,pkg7,pkg8,subst_consts_stmts (module_consts_env tops []) fbody,pkg10)` >>
     fs[Abbr `sels`, Abbr `packs`, stringTheory.STRCAT_EQNS]) >>
  `tt.vs_current_bb = opened.cs_current_bb /\
   tt.vs_call_ctx = vs.vs_call_ctx` by
    (imp_res_tac vars_pc_only_fields >>
     fs[Abbr `ss`, Abbr `sels`, stringTheory.STRCAT_EQNS]) >>
  suspend "checks"
QED

Resume dispatched_selected_registration_prefix_nr[checks]:
  qpat_assum `set_external_package_target _
    (package_external_fn _ _ _ (subst_consts_fn _ _)) = _`
    (assume_tac o SIMP_RULE std_ss
      [constSubstTheory.subst_consts_fn_def, constSubstTheory.subst_consts_expr_def]) >>
  `pkg3 <= LENGTH vs.vs_call_ctx.cc_calldata` by
    (drule_all registration_reject_classified_package_inputs >> strip_tac >>
     gvs[]) >>
  `mut = Payable \/ tt.vs_call_ctx.cc_callvalue = 0w` by
    (drule send_call_value_success_condition >>
     simp[initial_evaluation_context_def] >> strip_tac >> simp[] >>
     fs[initial_venom_state_rel_def, venom_env_rel_def, call_ctx_rel_def]) >>
  `allocas_from 0 tt` by
    (drule vars_pc_only_allocas >> fs[allocas_from_def] >> metis_tac[]) >>
  `vars_pc_only vs tt` by
    (irule vars_pc_only_trans >> qexists_tac `ss` >>
     conj_tac >- simp[Abbr `ss`, vars_pc_only_def] >> simp[]) >>
  `allocas_below_fmp tt` by
    (drule initial_entry_allocas_below_fmp >> disch_then irule >> simp[]) >>
  drule compile_entry_checks_ptr_endpoint >>
  disch_then (qspecl_then [`tn1`, `tt`, `0`, `efn`, `unit.cu_context`, `[]`, `G1`] mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  rename1 `vars_pc_only tt u` >> rename1 `tn2.t_mem = tn1.t_mem` >>
  rename1 `ptr_safe_run _ _ _ _ _ _ G2 tn2 u` >>
  `gas_path_mem unit.cu_context efn ss 0 (OK u)` by
    metis_tac[gas_path_mem_then, ADD_0] >>
  `!D explicit. gas_origin_ptr_path (D,0,explicit,unit.cu_context,efn,[])
    (ss,FEMPTY,entry_taint) [] (OK u,G2,tn2)` by
    metis_tac[gas_origin_ptr_path_append, APPEND] >>
  `vars_pc_only ss u` by metis_tac[vars_pc_only_trans] >>
  `u.vs_gas_readings = vs.vs_gas_readings` by
    (qpat_assum `vars_pc_only ss u`
       (mp_tac o MATCH_MP entryPrefixPtrTheory.vars_pc_only_gas_readings) >> simp[Abbr `ss`]) >>
  qpat_x_assum `Abbrev (ss = _)` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qexistsl_tac [`st`, `cenv`, `sa`, `st'`, `u`, `G2`, `tn2`] >>
  fs[entry_taint_def, stringTheory.STRCAT_EQNS] >>
  drule_all fn_has_code_start >> strip_tac >>
  `phi_prefix_length bb.bb_instructions = 0` by metis_tac[] >>
  gen_tac >> disch_tac >>
  drule_all compile_linear_dispatch_prefix_layout >> strip_tac >>
  rename1 `get_instruction entrybb (LENGTH ds.cs_current_insts) =
    SOME (mk_inst ds.cs_next_id CALLDATASIZE [] _)` >>
  irule ptr_safe_blocks_nonphi_run >>
  (reverse conj_tac >-
    (simp[] >>
     qexistsl_tac [`entrybb`, `mk_inst ds.cs_next_id CALLDATASIZE []
       [STRING #"%" (toString ds.cs_next_var)]`] >> gvs[mk_inst_def])) >>
  rewrite_tac[GSYM entry_taint_def] >>
  `!fuel. ptr_safe_blocks D 0 fuel unit.cu_context efn [] G1 tn1 tt` suffices_by
    (qpat_x_assum `!D. (!fuel. ptr_safe_blocks _ 0 fuel _ _ [] G1 tn1 tt) ==> _`
       (qspec_then `D` mp_tac) >> simp[entry_taint_def]) >>
  irule ptr_safe_blocks_from_phi_free_run >> simp[] >>
  qexists_tac `bb` >> gvs[]
QED
Finalise dispatched_selected_registration_prefix_nr
