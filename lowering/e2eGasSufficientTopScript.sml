(* The sufficient-gas companions over the accepted finalizers: each joins
 * its identity case from e2eGasSufficient with its assembly-optimizer case,
 * as vyper_call_correct_guarded and e2e_deploy_correctness do.
 *
 * TOP-LEVEL:
 *   vyper_call_gas_sufficient -- the companion of vyper_call_correct_guarded
 *   e2e_deploy_gas_sufficient -- the companion of e2e_deploy_correctness
 *)
Theory e2eGasSufficientTop
Ancestors
  stackPlanGen[qualified,ignore_grammar] ctorCallFreeExpr
  ownSymSrcUnit codegenLabelDisciplined fnPlanPlaceRevertPostamble
  codegenSymOwnRel gasFocusOptLabelFlow[qualified,ignore_grammar]
  e2eGasSufficient e2eComposition asmOptimizer
  e2eCorrectness e2eDefs e2eEntry e2eOptEntry e2eProducers
  callRawVariant callDynamicMemory[qualified,ignore_grammar] sourceUnitExitSafe exprSimHypsDefs
  vyperLoweringCorrect loweringRuntimeCorrect loweringMemCorrect
  loweringShapeSource runtimeLabelReadiness fragFuelUnit
  e2eDeployRawFmp e2eDeployAtMarks e2eDeployDefs e2eDeployEntry
  ctorDeployDefs ctorDeployDefsReach ctorDeployRawEntryFacts whitelistCheckerGate
  ctorDeployFrame ctorDeployShape ctorDeployDead ctorDeployRunBounded
  ctorDeployInitcodeAsm ctorDeployMemoryFrontier ctorDeployLoweringSource
  deployUnitProducers deployUnitExecution deployUnitExitSafe
  deployFrameReplay linkedDeployGasTail compileVyper compilePhasesProps
  codegen codegenGasAsmOpt codegenAsmProgOk codegenAsmOpt
  codegenEntrySim codegenEntryRel asmFrameRel codegenRel frameRel
  asmOptNonemptyFinalizer immutableCodeLayout
  frameGas frameStep unitTransformDefs lowerDloadDefs ptrDiscipline
  o1PassContract o1PipelineCorrect o1StaticPipelineCorrect
  o1OpcodeAbsence o1LabelFlowCompose o1SafeUpto unitMemInv
  contextRawReachable dftGasInvOracleFrame staticAbortDefs venomExecProofs codegenSymRel
  deployDynamicMemory vyperInterpreter vfmExecution vfmContext list

val _ = Parse.hide "tops";

(* ===== The assembly optimizer's cases ===== *)

Theorem vyper_call_gas_sufficient_asm_opt:
  !policy tops deploy_bc runtime_bc am tx es.
    compile_vyper asm_opt_finalizer policy tops = SOME (deploy_bc, runtime_bc) /\
    supported_program tops /\
    source_typing_ok tops am tx /\
    call_state_rel tops runtime_bc am tx es
    ==>
    ?g. !g'.
      g <= g' /\
      (!f vals.
         calldata_dispatch tops tx.calldata = SOME (f, vals) ==>
           (!gs. call_storage_ok am
              (tx with <| function_name := f; args := vals |>)
              (MAP SND (call_trace (add_frame_gas g' es))) gs) /\
           (!obs. ~gas_source_exempt tops
              (tx with <| function_name := f; args := vals |>)
              (call_external (SOME (MAP SND (call_trace (add_frame_gas g' es))))
                 obs am (tx with <| function_name := f; args := vals |>))) /\
           LENGTH (call_trace (add_frame_gas g' es)) < 2 ** 64)
      ==>
      ?r es'.
        run_call (add_frame_gas g' es) = SOME (r, es') /\
        ~frame_raises (add_frame_gas g' es) OutOfGas
Proof
  rpt strip_tac >>
  drule compile_vyper_runtime_phases_asm_opt >> strip_tac >>
  qpat_x_assum `runtime_bc = assemble _` SUBST_ALL_TAC >>
  rename1 `generate_context_plan out.po_unit.cu_context = SOME cplan` >>
  qspecl_then [`asm_opt_finalizer`, `tops`, `rpolicy`, `unit`, `out`, `prog`, `prog'`,
               `cplan`, `am`, `tx`, `es`] mp_tac call_gas_sufficient_from_phases >>
  impl_tac >- simp[accepted_finalizers_def] >>
  disch_then ACCEPT_TAC
QED

Theorem e2e_deploy_gas_sufficient_asm_opt:
  !policy tops deploy_bc runtime_bc am tx es.
    compile_vyper asm_opt_finalizer policy tops = SOME (deploy_bc, runtime_bc) /\
    supported_program tops /\ supported_program_deploy tops /\
    deploy_typing_ok tops am tx /\
    deploy_state_rel tops deploy_bc am tx es /\
    ~(?t. runtime_bc = 0xEFw :: t)
    ==>
    ?g. !g'.
      g <= g' /\
      LENGTH (call_trace (add_frame_gas g' es)) < 2 ** 64 /\
      (!gs. deploy_storage_ok tops am tx
              (MAP SND (call_trace (add_frame_gas g' es))) gs) /\
      (!obs. ~deploy_gas_source_exempt tops
         (load_contract (SOME (MAP SND (call_trace (add_frame_gas g' es))))
            obs am tx [(NONE, tops)] []))
      ==>
      ?r es'.
        run_call (add_frame_gas g' es) = SOME (r, es') /\
        (frame_raises (add_frame_gas g' es) OutOfGas ==>
         max_code_size < LENGTH runtime_bc + imm_len tops)
Proof
  rpt strip_tac >>
  drule compile_vyper_deploy_phases_asm_opt >> strip_tac >>
  qpat_x_assum `deploy_bc = assemble prog'` SUBST_ALL_TAC >>
  `asm_opt_finalizer IN accepted_finalizers` by simp[accepted_finalizers_def] >>
  `deploy_source_ok tops am tx` by simp[deploy_source_ok_def] >>
  drule_all deploy_unit_o1_shape_ok >> strip_tac >>
  drule_all deploy_unit_defs_reach_uses >> strip_tac >>
  `o1PipelineCorrect$o1_pipeline rpolicy dunit = SOME dout /\
   codegen_assembly rpolicy dout.po_unit = SOME prog /\
   generate_context_plan dout.po_unit.cu_context = SOME cplan /\
   lower_vyper_deploy_unit tops rpolicy runtime_bc = SOME dunit` by
    fs[deploy_phases_def] >>
  drule_all run_venom_pipeline_output_shape >> strip_tac >>
  `assemble prog <> []` by metis_tac[codegen_assembly_nonempty] >>
  `assemble prog' <> []` by
    (irule codegen_assembly_finalizer_nonempty >> metis_tac[]) >>
  drule_all lower_vyper_deploy_unit_sym_src_ok_own >> strip_tac >>
  drule_all gasFocusOptLabelFlowTheory.focus_opt_label_flow_own >> strip_tac >>
  drule_all o1_pipeline_sym_unit_static_ok >> strip_tac >>
  `lowering_context_ok dunit.cu_context` by metis_tac[deploy_unit_context_ok] >>
  qspecl_then [`tops`, `rpolicy`, `runtime_bc`, `dunit`, `am`, `tx`]
    mp_tac deploy_unit_fns_fuel_stable >>
  impl_tac >- simp[] >> strip_tac >>
  drule_all run_context_uniform_fuel >>
  disch_then (qx_choose_then `fuel` assume_tac) >>
  qspecl_then [`imm_len tops`, `rpolicy`, `dunit`, `dout`, `cplan`, `fuel`]
    mp_tac run_venom_pipeline_run_bounded_static_abort >>
  impl_tac >- simp[] >> disch_then (qx_choosel_then [`fuel'`, `M`] assume_tac) >>
  qspecl_then [`rpolicy`, `dout.po_unit`, `cplan`, `prog`, `prog'`, `fuel'`, `M`,
               `code_deposit_cost * max_code_size`] mp_tac
    codegen_gas_surplus_asm_opt_own >>
  impl_tac >- simp[] >> disch_then (qx_choose_then `g` assume_tac) >>
  `wf_state es` by fs[deploy_state_rel_def] >>
  qspecl_then [`fuel`, `es`, `cplan`, `dout`, `dunit`, `prog'`,
    `prog`, `rpolicy`, `asm_opt_finalizer`] mp_tac deploy_excuse_gas_bounded_output >>
  impl_tac >- (rpt conj_tac >> FIRST [FIRST_ASSUM ACCEPT_TAC, simp[]]) >> disch_then (qx_choose_then `gexc` assume_tac) >>
  qexists_tac `MAX g gexc` >> rpt strip_tac >>
  `g <= g' /\ gexc <= g'` by fs[arithmeticTheory.MAX_LE] >>
  `wf_state es` by fs[deploy_state_rel_def] >>
  qabbrev_tac `eg = add_frame_gas g' es` >>
  `deploy_state_rel tops (assemble prog') am tx eg` by
    (simp[Abbr`eg`] >> irule deploy_state_rel_add_frame_gas >> simp[]) >>
  qpat_x_assum `deploy_state_rel _ _ _ _ es` kall_tac >>
  `?ctxt rb rest. eg.contexts = (ctxt,rb)::rest /\
             ctxt.msgParams.outputTo = Code tx.target /\ wf_state eg` by
    fs[deploy_state_rel_def] >>
  `shadow_head eg = add_frame_gas g' (shadow_head es)` by
    simp[Abbr`eg`, shadow_head_add_frame_gas] >>
  `wf_state (shadow_head eg)` by simp[shadow_head_wf_state] >>
  `g' <= frame_gas_left (shadow_head eg)` by
    (qpat_x_assum `shadow_head eg = _` SUBST1_TAC >>
     irule wf_state_frame_gas_left >> simp[shadow_head_wf_state]) >>
  qabbrev_tac `vs = opt_deploy_entry_state_own prog prog' cplan tops eg` >>
  qabbrev_tac `txp = tx with code := vs.vs_code` >>
  `txp = tx` by
    (simp[Abbr `txp`, Abbr `vs`] >> metis_tac[deploy_own_txp_identity]) >>
  `deploy_source_ok tops am txp` by simp[] >>
  `code_layout_valid vs` by
    (mp_tac (Q.INST [`fin` |-> `asm_opt_finalizer`, `es` |-> `eg`]
               deploy_raw_entry_code_layout) >>
     impl_tac >- simp[] >>
     simp[code_layout_valid_def, Abbr `vs`]) >>
  qspecl_then [`tops`, `prog`, `prog'`, `am`, `tx`, `eg`, `cplan`]
    mp_tac opt_deploy_asm_rels_own >>
  impl_tac >- simp[] >> strip_tac >>
  `vs.vs_code = assemble prog' ++ vs.vs_data_section /\
   codegen_asm_entry_rel_reloc (lo_reloc prog prog') cplan prog vs
     (entry_asm_state vs (shadow_head eg)) /\
   asm_frame_rel prog' vs.vs_data_section (shadow_head eg)
     (entry_asm_state vs (shadow_head eg)) (shadow_head eg)` by fs[Abbr `vs`] >>
  `vs.vs_initial_fmp = n2w cplan.cp_initial_fmp /\
   vs.vs_alloca_next = imm_len tops /\ vs.vs_fmp = vs.vs_initial_fmp /\
   vs.vs_outcomes = MAP SND (call_trace eg)` by
    simp[Abbr `vs`, opt_deploy_entry_state_own_def, opt_entry_state_own_def,
         entry_venom_state_def] >>
  `o1_run_state_ok vs` by
    (simp[Abbr`vs`, o1_run_state_ok_def, o1_initial_state_ok_def,
          opt_deploy_entry_state_own_def, opt_entry_state_own_def, entry_venom_state_def,
          venomStateTheory.init_venom_state_def] >>
     gvs[deploy_state_rel_def]) >>
  `txp.function_name = "__init__" /\ txp.target = tx.target` by
    fs[Abbr`txp`, deploy_state_rel_def] >>
  `!gs. deploy_storage_ok tops am txp vs.vs_outcomes gs` by
    simp[] >>
  `!obs. load_contract (SOME vs.vs_outcomes) obs am txp [(NONE,tops)] [] =
         load_contract (SOME vs.vs_outcomes) obs am tx [(NONE,tops)] []` by
    simp[] >>
  `!obs. ~deploy_gas_source_exempt tops
          (load_contract (SOME vs.vs_outcomes) obs am txp [(NONE,tops)] [])` by fs[] >>
  `mem_inv (\ctx fn inst s. inst_create_size_ok inst s)
      dout.po_unit.cu_context vs` by
    (Cases_on `deploy_dalloca_form_occurs expr_create_root tops`
     >- (qspecl_then [`asm_opt_finalizer`, `policy`, `tops`, `runtime_bc`, `rpolicy`,
                      `dunit`, `dout`, `prog`, `prog'`, `cplan`, `am`, `tx`,
                      `eg`, `vs`]
           mp_tac deploy_entry_reachable_create_size_ok >> simp[Abbr `vs`, Abbr `txp`]) >>
     drule_all deploy_entry_create_size_ok >> simp[]) >>
  qspecl_then [`policy`, `tops`, `runtime_bc`, `rpolicy`, `dunit`, `dout`,
               `prog`, `prog'`, `cplan`, `eg`] mp_tac deploy_raw_fmp_exists >>
  impl_tac >- simp[] >> disch_then (qx_choose_then `fmp` strip_assume_tac) >>
  `fmp_variant_room (SOME fmp) dout.po_unit.cu_context vs` by simp[Abbr `vs`] >>
  `w2n vs.vs_initial_fmp <= w2n fmp` by fs[fmp_variant_room_def] >>
  qabbrev_tac `Du = <| d_stor := K (K UNIV); d_trans := K (K UNIV);
                       d_imm := K UNIV; d_ret := K UNIV |>` >>
  `dead_wf Du` by simp[Abbr `Du`, dead_wf_def] >>
  `!vi. raw_variant fmp vi vs ==>
      ?(H : (bool # bytes32 # type_value) list # num list) obs efuel.
        raw_unit_memory_ok dunit.cu_context vi /\
        ptr_discipline (imm_len tops) dunit.cu_context vi /\
        taint_within (deploy_dead H tops runtime_bc am txp) dunit.cu_context vi /\
        mem_inv dload_offset_ok dunit.cu_context vi /\
        mem_inv dload_headroom_ok dunit.cu_context vi /\
        mem_inv (\c f inst s. inst_dload_in_section inst s /\
                             s.vs_code = vi.vs_code /\
                             s.vs_data_section = vi.vs_data_section)
          dunit.cu_context vi /\
        deploy_venom_result_rel H tops runtime_bc txp
          (load_contract (SOME vs.vs_outcomes) obs am txp [(NONE,tops)] [])
          (run_context efuel dunit.cu_context vi)` by
    (gen_tac >> strip_tac >>
     qspecl_then [`asm_opt_finalizer`, `policy`, `tops`, `runtime_bc`, `rpolicy`,
                  `dunit`, `dout`, `prog`, `prog'`, `cplan`, `am`, `tx`,
                  `eg`, `vs`, `vi`, `fmp`] mp_tac deploy_gas_raw_variant_facts >>
     impl_tac >- fs[Abbr `vs`, deploy_gas_source_exempt_def] >> fs[]) >>
  `LENGTH vs.vs_data_section < dimword (:256) DIV 2` by
    (irule data_section_length_bound >> conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
     qexists_tac `assemble prog'` >> simp[]) >>
  `ALOOKUP am.sources txp.target = NONE` by fs[deploy_state_rel_def] >>
  `!obs. ~deploy_source_exempt tops
     (load_contract (SOME vs.vs_outcomes) obs am txp [(NONE,tops)] [])` by
    fs[deploy_gas_source_exempt_def] >>
  `~vs.vs_call_ctx.cc_static` by fs[o1_run_state_ok_def] >>
  `code_end_offset_ok (raw_reachable vs) dout.po_unit.cu_context` by
    (qspecl_then [`Du`, `imm_len tops`, `rpolicy`, `dunit`, `dout`, `vs`, `fmp`]
       mp_tac o1_pipeline_code_end_offset_ok_static_abort >>
     impl_tac >- (fs[o1_run_state_ok_def] >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
     disch_then (qx_choose_then `vcode` strip_assume_tac) >>
     qpat_assum `!vi. raw_variant _ vi vs ==> _` (qspec_then `vcode` mp_tac) >>
     impl_tac >- FIRST_ASSUM ACCEPT_TAC >> strip_tac >>
     qpat_x_assum `_ ==> code_end_offset_ok _ _ /\ _` mp_tac >>
     impl_tac >- simp[Abbr `Du`, taint_within_def] >>
     disch_then (mp_tac o CONJUNCT1) >>
     simp_tac bool_ss [code_end_offset_ok_def, in_static_abort_prefix_def] >>
     metis_tac[dftGasInvOracleFrameTheory.raw_reachable_call_ctx]) >>
  `!vi. raw_variant fmp vi vs ==> terminates (run_context fuel dunit.cu_context vi)` by
    (gen_tac >> strip_tac >>
     qpat_assum `!vi. raw_variant _ vi vs ==> _` (drule_then strip_assume_tac) >>
     qpat_x_assum `!s f. terminates _ ==> _` irule >>
     metis_tac[deploy_venom_result_rel_terminates]) >>
  qpat_x_assum `!D vs fmp. _ ==> venom_run_bounded _ _ _ _ \/ _`
    (qspecl_then [`Du`, `vs`, `fmp`] mp_tac) >>
  impl_tac >-
    (fs[o1_run_state_ok_def] >> gen_tac >> strip_tac >>
     qpat_assum `!vi. raw_variant _ vi vs ==> ?H obs efuel. _`
       (qspec_then `vs_in` mp_tac) >>
     impl_tac >- fs[] >> strip_tac >>
     simp[Abbr `Du`, taint_within_def]) >>
  disch_then (DISJ_CASES_THEN2 assume_tac
    (qx_choose_then `vexc` (map_every assume_tac o CONJUNCTS))) >|
  [qspecl_then [`txp`, `am`, `runtime_bc`, `fmp`, `tops`, `vs`, `dout`, `dunit`, `rpolicy`]
     mp_tac deploy_gas_optimized_result >>
   impl_tac >-
     (rpt (conj_tac >- FIRST_ASSUM ACCEPT_TAC) >>
      conj_tac >-
        (gen_tac >> strip_tac >>
         qpat_assum `!vi. raw_variant _ vi vs ==> ?H obs efuel. _`
           (drule_then (qx_choosel_then [`H`, `obs`, `efuel`]
             (map_every assume_tac o CONJUNCTS))) >>
         qexistsl_tac [`H`, `obs`, `efuel`] >>
         rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
      rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
   disch_then (qx_choose_then `vexc`
     (CONJUNCTS_THEN2 assume_tac (DISJ_CASES_THEN2
       (qx_choosel_then [`H`, `obs`, `vfuel`]
         (map_every assume_tac o CONJUNCTS))
       (map_every assume_tac o CONJUNCTS)))) >|
   [
      drule_all o1_pipeline_memory_obligations_raw >> strip_tac >>
      drule_all o1_pipeline_codegen_obligations >> strip_tac >>
      qabbrev_tac `sh = shadow_head eg` >>
      `!s op r s'. frame_inst_at sh s op /\ step_inst op s = (r, s') /\
                   LENGTH s'.contexts = LENGTH s.contexts ==>
                   r <> INR (SOME OutOfGas) /\
                   code_deposit_cost * max_code_size <= frame_gas_left s'` by
        (rpt gen_tac >> strip_tac >>
         qpat_x_assum `!g' Inv vs es s op r s'. _`
           (qspecl_then [`g'`, `raw_reachable vs`, `vs`, `shadow_head es`,
                         `s`, `op`, `r`, `s'`] mp_tac) >>
         qpat_assum `sh = add_frame_gas _ _`
           (fn th => PURE_REWRITE_TAC [GSYM th]) >>
         impl_tac >- fs[Abbr`sh`, Abbr`vs`] >> simp[]) >>
      qspecl_then [`vfuel`, `rpolicy`, `dout.po_unit`, `cplan`, `prog`, `prog'`,
                   `raw_reachable vs`, `vs`, `sh`] mp_tac codegen_correct_asm_opt_own >>
      impl_tac >- fs[Abbr`vs`, Abbr`sh`] >>
      disch_then (qx_choosel_then [`r`, `es'`]
         (fn th => map_every assume_tac (CONJUNCTS th))) >>
      qspecl_then [`H`, `eg`, `ctxt`, `rb`, `rest`, `txp`, `tops`, `runtime_bc`,
                   `load_contract (SOME vs.vs_outcomes) obs am txp [(NONE,tops)] []`,
                   `run_context vfuel dout.po_unit.cu_context vs`,
                   `r`, `es'`] mp_tac deploy_frame_gas_tail >>
      impl_tac
      >- (qpat_assum `Abbrev (sh = shadow_head eg)`
            (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
          simp[] >> gvs[]) >>
      simp[]
   , ALL_TAC], ALL_TAC] >>
  (`terminates (run_context fuel dunit.cu_context vexc)` by
     (qpat_assum `!vi. raw_variant _ vi vs ==> terminates _` (drule_then ACCEPT_TAC)) >>
   qpat_x_assum `?eom q0 evs qs qlast j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0.
                  max_live_eom _ = SOME eom /\ _`
     (qx_choosel_then [`eom`, `q0`, `evs`, `qs`, `qlast`, `j0`, `stk0`, `PG0`,
        `G0`, `tn0`, `fn0`, `inst0`, `s0`, `oms0`, `om0`, `hs0`, `h0`]
       (map_every assume_tac o CONJUNCTS)) >>
   `EVERY wf_function dout.po_unit.cu_context.ctx_functions` by
     (qpat_assum `o1PipelineCorrect$o1_pipeline rpolicy dunit = SOME dout`
        (mp_tac o MATCH_MP venomPipelineDriverPropsTheory.run_venom_pipeline_success_unit_wf o
         BETA_RULE o REWRITE_RULE [o1PipelineCorrectTheory.o1_pipeline_def]) >>
      simp[venomCompilerWfTheory.unit_wf_def, venomWfTheory.venom_wf_def, EVERY_MEM]) >>
   `raw_reachable vs dout.po_unit.cu_context fn0 inst0 s0` by
     (drule_all (Q.INST [`k` |-> `j0`] frameJointTraceTheory.joint_trace_reachable_at) >>
      qpat_assum `EL j0 (q0::qs) = _` (PURE_REWRITE_TAC o single) >>
      strip_tac >> drule_all frameRawProjectionTheory.joint_config_raw >>
      disch_then ACCEPT_TAC) >>
   `MEM fn0 dout.po_unit.cu_context.ctx_functions` by
     (drule_then (ACCEPT_TAC o CONJUNCT1) contextRawReachableTheory.raw_reachable_members) >>
   `create_halt_exempt
      (\fn i u. lowered_mem_fact eom dout.po_unit.cu_context fn i u /\
                inst_create_size_ok i u) fn0 s0` by
     (qspecl_then [`vs`, `eg`, `tx`, `am`, `cplan`, `dout`, `dunit`, `runtime_bc`,
                    `tops`, `policy`, `prog'`, `prog`, `rpolicy`, `asm_opt_finalizer`]
       mp_tac deploy_create_halt_exempt_size >>
      impl_tac >- simp[Abbr `vs`] >>
      disch_then (qspecl_then [`eom`, `fn0`, `s0`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
   `terminates (run_context (cfg_norm_fuel dout.po_unit.cu_context fuel)
      dout.po_unit.cu_context vs)` by
     (qpat_assum `!n. terminates (run_context n _ vexc) ==> terminates _`
       (qspec_then `fuel` (drule_then ACCEPT_TAC))) >>
   `vs.vs_requests = []` by
     simp[Abbr `vs`, deploy_entry_state_def, opt_deploy_entry_state_own_def,
           opt_entry_state_own_def, entry_venom_state_def, venomStateTheory.init_venom_state_def] >>
   `LENGTH vs.vs_outcomes = LENGTH (call_requests (shadow_head eg))` by
     (qpat_assum `vs.vs_outcomes = _` (PURE_REWRITE_TAC o single) >>
      `(eg).contexts <> []` by fs[deploy_state_rel_def] >>
      drule_then (fn th => simp[callTraceTheory.call_requests_def, callTraceTheory.call_trace_def, th]) shadow_head_frame_obs) >>
   qpat_x_assum `!g' vs D lo fmp. _ ==> ?lgs out exc0 ghost r. _`
     (qspecl_then [`g'`, `vs`, `Du`, `imm_len tops`, `fmp`] mp_tac) >>
   qpat_assum `Abbrev (eg = _)`
     (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
   impl_tac >-
     (rpt (conj_tac >- (FIRST_ASSUM ACCEPT_TAC ORELSE
        (gen_tac >> strip_tac >>
         qpat_assum `!vi. raw_variant _ vi vs ==> ?H obs efuel. _`
           (drule_then strip_assume_tac) >>
         simp[Abbr `Du`, taint_within_def]))) >>
      qexistsl_tac [`eom`, `q0`, `evs`, `qs`, `qlast`, `j0`, `stk0`, `PG0`,
         `G0`, `tn0`, `fn0`, `inst0`, `s0`, `oms0`, `om0`, `hs0`, `h0`] >>
      rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
   disch_then (qx_choosel_then [`lgs`, `out`, `exc0`, `ghost`, `r`]
     (map_every assume_tac o CONJUNCTS)) >>
   match_mp_tac (Q.INST [
     `es` |-> `eg`, `target` |-> `tx.target`, `ctxt` |-> `ctxt`,
     `rb` |-> `rb`, `rest` |-> `rest`, `r` |-> `r`, `ghost` |-> `ghost`,
     `exc` |-> `SOME exc0`, `out` |-> `out`, `lgs` |-> `lgs`]
     deploy_frame_gas_tail_bounded_output) >>
   rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, fs[Abbr `eg`, GSYM shadow_head_add_frame_gas]])
QED

(* ===== The companions ===== *)

(* TOP-LEVEL: one theorem over the accepted finalizers, with
   vyper_call_correct_guarded's finalizer premises. *)
Theorem vyper_call_gas_sufficient:
  !fin policy tops deploy_bc runtime_bc am tx es.
    fin IN accepted_finalizers /\
    compile_vyper fin policy tops = SOME (deploy_bc, runtime_bc) /\
    source_typing_ok tops am tx /\
    call_state_rel tops runtime_bc am tx es
    ==>
    ?g. !g'.
      g <= g' ==>
      ?r es'.
        run_call (add_frame_gas g' es) = SOME (r, es') /\
        ((!f vals.
            calldata_dispatch tops tx.calldata = SOME (f, vals) ==>
              (!gs. call_storage_ok am
                 (tx with <| function_name := f; args := vals |>)
                 (MAP SND (call_trace (add_frame_gas g' es))) gs) /\
              (!obs. ~gas_source_exempt tops
                 (tx with <| function_name := f; args := vals |>)
                 (call_external (SOME (MAP SND (call_trace (add_frame_gas g' es))))
                    obs am (tx with <| function_name := f; args := vals |>))) /\
              LENGTH (call_trace (add_frame_gas g' es)) < 2 ** 64) ==>
         ~frame_raises (add_frame_gas g' es) OutOfGas)
Proof
  rpt gen_tac >> strip_tac >>
  `supported_program tops` by (
    irule source_typing_ok_supported_program >>
    fs[e2eDefsTheory.call_state_rel_def] >> metis_tac[]) >>
  `?g. !g'.
     g <= g' /\
     (!f vals.
        calldata_dispatch tops tx.calldata = SOME (f, vals) ==>
          (!gs. call_storage_ok am
             (tx with <| function_name := f; args := vals |>)
             (MAP SND (call_trace (add_frame_gas g' es))) gs) /\
          (!obs. ~gas_source_exempt tops
             (tx with <| function_name := f; args := vals |>)
             (call_external (SOME (MAP SND (call_trace (add_frame_gas g' es))))
                obs am (tx with <| function_name := f; args := vals |>))) /\
          LENGTH (call_trace (add_frame_gas g' es)) < 2 ** 64)
     ==>
     ?r es'.
       run_call (add_frame_gas g' es) = SOME (r, es') /\
       ~frame_raises (add_frame_gas g' es) OutOfGas` by
    (`fin = K SOME \/ fin = asm_opt_finalizer` by fs[accepted_finalizers_def] >>
     pop_assum strip_assume_tac >> pop_assum SUBST_ALL_TAC
     >- (drule_all vyper_call_gas_sufficient_identity >> simp[])
     >>
     drule_all vyper_call_gas_sufficient_asm_opt >> simp[]) >>
  (* run_call is total, so the run exists whatever the conditions *)
  qexists_tac `g` >> rpt strip_tac >>
  qspec_then `add_frame_gas g' es` strip_assume_tac run_call_total >>
  qexistsl_tac [`r`, `es'`] >> simp[] >> rpt strip_tac >>
  qpat_x_assum `!g'. g <= g' /\ _ ==> _` (qspec_then `g'` mp_tac) >>
  impl_tac >- fs[] >>
  strip_tac >> metis_tac[]
QED

(* The per-filling gas companion, with
   e2e_deploy_correctness's finalizer premises. The code deposit can
   still fail for runtime code above the size limit. *)
Theorem e2e_deploy_gas_sufficient_guarded:
  !fin policy tops deploy_bc runtime_bc am tx es.
    fin IN accepted_finalizers /\
    compile_vyper fin policy tops = SOME (deploy_bc, runtime_bc) /\
    deploy_typing_ok tops am tx /\
    deploy_state_rel tops deploy_bc am tx es
    ==>
    ?g. !g'.
      g <= g' ==>
      ?r es'.
        run_call (add_frame_gas g' es) = SOME (r, es') /\
        ((!gs. deploy_storage_ok tops am tx
                 (MAP SND (call_trace (add_frame_gas g' es))) gs) /\
         (!obs. ~deploy_gas_source_exempt tops
            (load_contract (SOME (MAP SND (call_trace (add_frame_gas g' es))))
               obs am tx [(NONE, tops)] [])) /\
         LENGTH (call_trace (add_frame_gas g' es)) < 2 ** 64 /\
         frame_raises (add_frame_gas g' es) OutOfGas ==>
         max_code_size < LENGTH runtime_bc + imm_len tops)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all compile_vyper_runtime_not_ef >> strip_tac >>
  `supported_program tops /\ supported_program_deploy tops` by (
    irule deploy_typing_ok_supported_programs >>
    fs[deploy_state_rel_def] >> metis_tac[]) >>
  `?g. !g'.
     g <= g' /\
     LENGTH (call_trace (add_frame_gas g' es)) < 2 ** 64 /\
     (!gs. deploy_storage_ok tops am tx
             (MAP SND (call_trace (add_frame_gas g' es))) gs) /\
     (!obs. ~deploy_gas_source_exempt tops
        (load_contract (SOME (MAP SND (call_trace (add_frame_gas g' es))))
           obs am tx [(NONE, tops)] []))
     ==>
     ?r es'.
       run_call (add_frame_gas g' es) = SOME (r, es') /\
       (frame_raises (add_frame_gas g' es) OutOfGas ==>
        max_code_size < LENGTH runtime_bc + imm_len tops)` by
    (`fin = K SOME \/ fin = asm_opt_finalizer` by fs[accepted_finalizers_def] >>
     pop_assum strip_assume_tac >> pop_assum SUBST_ALL_TAC
     >- (drule_all e2e_deploy_gas_sufficient_identity >> simp[])
     >>
     drule_all e2e_deploy_gas_sufficient_asm_opt >> simp[]) >>
  (* run_call is total, so the run exists whatever the conditions *)
  qexists_tac `g` >> rpt strip_tac >>
  qspec_then `add_frame_gas g' es` strip_assume_tac run_call_total >>
  qexistsl_tac [`r`, `es'`] >> simp[] >> rpt strip_tac >>
  qpat_x_assum `!g'. g <= g' /\ _ ==> _` (qspec_then `g'` mp_tac) >>
  impl_tac >- simp[] >>
  strip_tac >> gvs[]
QED

(* TOP-LEVEL: deployment gas sufficiency over a fixed storage horizon. *)
Theorem e2e_deploy_gas_sufficient:
  !fin policy tops deploy_bc runtime_bc am tx es H.
    fin IN accepted_finalizers /\
    compile_vyper fin policy tops = SOME (deploy_bc, runtime_bc) /\
    deploy_typing_ok tops am tx /\
    deploy_entry_rel tops deploy_bc am tx es /\
    horizon_ok H
    ==>
    ?g. !g'.
      g <= g' ==>
      ?r es'.
        run_call (add_frame_gas g' es) = SOME (r, es') /\
        (deploy_within H tops am tx (add_frame_gas g' es) /\
         (!obs. ~deploy_gas_source_exempt tops
            (load_contract (SOME (MAP SND (call_trace (add_frame_gas g' es))))
               obs am tx [(NONE, tops)] [])) /\
         LENGTH (call_trace (add_frame_gas g' es)) < 2 ** 64 /\
         frame_raises (add_frame_gas g' es) OutOfGas ==>
         max_code_size < LENGTH runtime_bc + imm_len tops)
Proof
  rpt gen_tac >> strip_tac >>
  fs[deploy_entry_rel_state] >>
  drule_all e2e_deploy_gas_sufficient_guarded >>
  disch_then (qx_choose_then `g` assume_tac) >>
  qexists_tac `g` >> rpt strip_tac >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  qexistsl_tac [`r`, `es'`] >> simp[] >> strip_tac >>
  first_x_assum irule >>
  simp[] >> irule deploy_storage_ok_from_within >>
  metis_tac[]
QED

Theorem e2e_deploy_gas_sufficient_single_frame:
  !fin policy tops deploy_bc runtime_bc am tx es H.
    fin IN accepted_finalizers /\
    compile_vyper fin policy tops = SOME (deploy_bc, runtime_bc) /\
    deploy_typing_ok tops am tx /\
    deploy_entry_rel tops deploy_bc am tx es /\
    LENGTH es.contexts = 1 /\
    horizon_ok H
    ==>
    ?g. !g'.
      g <= g' ==>
      ?r es'.
        run_call (add_frame_gas g' es) = SOME (r, es') /\
        (deploy_within H tops am tx (add_frame_gas g' es) /\
         (!obs. ~deploy_gas_source_exempt tops
            (load_contract (SOME (MAP SND (call_trace (add_frame_gas g' es))))
               obs am tx [(NONE, tops)] [])) /\
         LENGTH (call_trace (add_frame_gas g' es)) < 2 ** 64 /\
         r = INR (SOME OutOfGas) ==>
         max_code_size < LENGTH runtime_bc + imm_len tops)
Proof
  rpt gen_tac >> strip_tac >>
  `wf_state es` by fs[deploy_entry_rel_def, evm_state_ok_def] >>
  drule_all e2e_deploy_gas_sufficient >>
  disch_then (qx_choose_then `g` assume_tac) >>
  qexists_tac `g` >> rpt strip_tac >>
  first_x_assum (drule_then (qx_choosel_then [`r`, `es'`] strip_assume_tac)) >>
  qexistsl_tac [`r`, `es'`] >> asm_rewrite_tac[] >>
  rpt strip_tac >> first_x_assum irule >> asm_rewrite_tac[] >>
  irule frameRunRaisesTheory.run_call_root_exception_raises >>
  simp[add_frame_gas_wf_state, frameRunRaisesTheory.add_frame_gas_length,
       vfmExecutionTheory.vfm_abort_def] >>
  metis_tac[]
QED
