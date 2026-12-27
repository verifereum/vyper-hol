(*
 * Scratch statements: the first O2 call headline over the untied sibling
 * relation, the owed strong headline over the signed relation, and the
 * driver form each one is assembled from at a static entry.  Every Theorem
 * whose proof is `cheat` is a statement only, not a result.
 *)
Theory o2StaticHeadlineStatements
Ancestors
  vfmRunFrame vfmRunCall vfmCallCollect vfmWfState vfmProgCall vfmAccountFrame
  vfmStepLength vfmSameFrame vfmHandleStep vfmTxParams relation
  o2UntiedResult o2UntiedMaskResultScratch e2eO2Result o2CompileEntry e2eModsDefs
  e2eDefs
  e2eCorrectness[qualified] e2eEntry codegenSymO2Mode codegenSymO2Rel compileUnit compileVyper
  staticWriteExit sourceUnitExecutionMods gasSummary ptrDiscipline
  o1PassContract vyperLoweringCorrect loweringStateRelDefs lowerDloadDefs
  vyperCompiler asmOptimizer codegenCorrectness stackPlanGen venomState
  venomInst venomExecSemantics vyperInterpreter vyperStorageFootprint
  callTrace frameOutcome frameGas vfmExecution
  o2PolicySpec o2StaticStageLift staticShadowDefs staticAbortDefs unitMemInv
  o2UnitShapeDefs o2PassContract createHaltDefs frameJointTrace
  codegenStaticAbort contextRawReachable unitTransformDefs

val _ = Parse.hide "tops";

(* ===== Headlines: fixed storage regions, module list ===== *)

(* The premises of vyper_call_correct_mods over the O2 compile entry. *)
val headline_premises = ``
  fin IN accepted_finalizers /\
  compile_vyper_o2_mods fin policy mods exps = SOME (deploy_bc, runtime_bc) /\
  source_typing_ok_mods mods exps am tx /\
  call_state_rel_mods mods exps runtime_bc am tx es /\
  LENGTH (call_trace es) < 2 ** 64 /\
  e2eCorrectness$storage_ok H am tx /\
  call_within_mods H mods exps am tx es``;

(* First O2 result. *)
Theorem vyper_call_correct_mods_o2:
  !fin policy mods exps deploy_bc runtime_bc am tx es H.
    ^headline_premises ==>
    ?r es'.
      run_call es = SOME (r, es') /\
      (frame_resource_starved es r es' \/
       calldata_result_rel_mods_o2_untied_mask H mods exps am tx es r es')
Proof
  cheat
QED

(* Owed after the first O2 comparison: the same premises, the signed
   relation.  The requests are compared at the gas filling the relation
   itself picks, so nothing is stated outside it. *)
Theorem vyper_call_correct_static_requests_mods_o2:
  !fin policy mods exps deploy_bc runtime_bc am tx es H.
    ^headline_premises ==>
    ?r es'.
      run_call es = SOME (r, es') /\
      (frame_resource_starved es r es' \/
       calldata_result_rel_mods_o2 H mods exps am tx es r es')
Proof
  cheat
QED

(* The one-module headline needs no sibling of its own: it is the instance
   at the one-module list. *)
Theorem vyper_call_correct_o2:
  !fin policy tops deploy_bc runtime_bc am tx es H.
    fin IN accepted_finalizers /\
    compile_vyper_with o2_unit_pipeline fin policy tops =
      SOME (deploy_bc, runtime_bc) /\
    source_typing_ok tops am tx /\
    call_state_rel tops runtime_bc am tx es /\
    LENGTH (call_trace es) < 2 ** 64 /\
    e2eCorrectness$storage_ok H am tx /\
    e2eCorrectness$call_within H tops am tx es ==>
    ?r es'.
      run_call es = SOME (r, es') /\
      (frame_resource_starved es r es' \/
       calldata_result_rel_mods_o2_untied_mask H [(NONE, tops)] [] am tx es r es')
Proof
  cheat
QED

(* ===== The driver form ===== *)

(* The premises of e2eCorrectness's call_pipeline_gas_link, module list, O2
   pipeline, at a static entry. *)
val link_premises = ``
  fin IN accepted_finalizers /\
  compile_vyper_o2_mods fin policy mods exps = SOME (deploy_bc, runtime_bc) /\
  source_typing_ok_mods mods exps am txp /\
  call_state_rel_mods mods exps (assemble prog') am tx es /\
  LENGTH (call_trace es) < 2 ** 64 /\
  resolve_o1_policy policy = SOME rpolicy /\
  lower_vyper_runtime_unit_mods mods exps rpolicy = SOME unit /\
  o2_unit_pipeline rpolicy unit = SOME out /\
  codegen_assembly rpolicy out.po_unit = SOME prog /\
  generate_context_plan out.po_unit.cu_context = SOME cplan /\
  fin rpolicy prog = SOME prog' /\
  vs0 = entry_venom_state prog' cplan es with
          vs_labels := n2w o_f lo_reloc prog prog' /\
  txp = tx with code := vs0.vs_code /\
  fmp_variant_room (SOME fmp) out.po_unit.cu_context vs0 /\
  w2n fmp < 2 ** 254 /\
  unit_alloca_budget unit.cu_context +
    32 * ctx_dload_count unit.cu_context <= w2n fmp /\
  external_return_type_mods mods exps txp.function_name = ret /\
  (?shadow_ctx. !vs.
     raw_variant fmp vs vs0 ==>
     ?marks.
       source_unit_execution_correct_with_mods shadow_ctx marks
         mods exps ret am txp unit vs) /\
  txp.is_static /\
  run_call es = SOME (r, es') /\
  ~frame_resource_starved es r es'``;

(* The static row of the driver, at every filling of the compiled run's gas
   readings.  The entry state vs is chosen inside the filling and the dead
   set after it.  The lowered run from vs either ends at a static-write
   abort (the call is freed) or is free of one; then the output's shadow
   executes a static-write instruction only if the lowered shadow does or
   halts exceptionally, and the driver's conclusions hold at the shadows of
   both entries. *)
Theorem o2_run_venom_pipeline_static_row:
  ^link_premises ==>
  gas_readings_rel (gas_readings es)
    (\gs. call_storage_ok am txp (MAP SND (call_trace es)) gs ==>
       ?vs marks tail.
         gs = gas_explicit marks vs.vs_gas_readings ++ tail /\
         raw_variant fmp vs vs0 /\
         (?shadow_ctx. source_unit_execution_correct_with_mods shadow_ctx
            marks mods exps ret am txp unit vs) /\
         !D.
           dead_wf D /\
           (?fr. terminates (run_context fr unit.cu_context vs)) /\
           raw_unit_memory_ok unit.cu_context vs /\
           ptr_discipline F 0 unit.cu_context vs /\
           taint_within F D unit.cu_context vs /\
           mem_inv dload_offset_ok unit.cu_context vs /\
           mem_inv dload_headroom_ok unit.cu_context vs /\
           mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
             s.vs_code = vs.vs_code /\
             s.vs_data_section = vs.vs_data_section) unit.cu_context vs ==>
           (?fuel inst reached.
              static_write_abort_at unit.cu_context
                (run_context fuel unit.cu_context vs) inst reached) \/
           static_write_free unit.cu_context vs /\
           static_shadow_carry unit.cu_context (static_shadow vs)
             out.po_unit.cu_context (static_shadow vs0) /\
           ctx_sim D unit.cu_context out.po_unit.cu_context
             (static_shadow vs) (static_shadow vs0) /\
           (!fuel fuel' post tpost.
              run_context fuel unit.cu_context vs = Abort Revert_abort post /\
              run_context fuel' out.po_unit.cu_context vs0 =
                Abort Revert_abort tpost ==>
              tpost.vs_returndata = post.vs_returndata) /\
           (fin = asm_opt_finalizer ==>
              code_end_offset_ok_at ShapeO2
                (\ctx fn inst s. raw_reachable vs0 ctx fn inst s /\
                   ~in_static_abort_prefix fn s) out.po_unit.cu_context) /\
           ((o1_lowered_inv out.po_unit.cu_context (static_shadow vs0) /\
             (fin = asm_opt_finalizer ==>
                code_end_offset_ok_at ShapeO2 (raw_reachable vs0)
                  out.po_unit.cu_context)) \/
            ((?eom.
                max_live_eom out.po_unit.cu_context = SOME eom /\
                mem_inv (lowered_mem_fact eom) out.po_unit.cu_context
                  (static_shadow vs0)) /\
             !fuel.
               terminates
                 (run_context fuel unit.cu_context (static_shadow vs)) ==>
               ?u. run_context fuel unit.cu_context (static_shadow vs) =
                   Abort ExHalt_abort u) \/
            (?eom q0 evs qs qlast j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0
                 h0.
               max_live_eom out.po_unit.cu_context = SOME eom /\
               joint_trace (static_shadow vs0) out.po_unit.cu_context
                 q0 evs qs qlast /\
               j0 <= LENGTH evs /\
               EL j0 (q0::qs) =
               JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
               (!i stk PG G tn fn inst s oms om hs h.
                  i < j0 /\
                  EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
                  lowered_mem_fact eom out.po_unit.cu_context fn inst s /\
                  inst_create_size_ok inst s) /\
               ~lowered_mem_fact eom out.po_unit.cu_context fn0 inst0 s0 /\
               create_halt_exempt
                 (\fn' i u.
                    lowered_mem_fact eom out.po_unit.cu_context fn' i u /\
                    ((?pre supply entry stage R gs' f j u.
                        run_pipeline_stages rpolicy
                          o2_pipeline_spec.ps_pre_walk_stages unit
                          (init_ir_supply unit) = SOME (pre,supply) /\
                        pre.cu_context.ctx_entry = SOME entry /\
                        stage 0 =
                        (prune_unit_fcg_unreachable pre
                           (fcg_analyze pre.cu_context)).cu_context /\
                        (!k. k < LENGTH o2_fn_passes ==>
                             ctx_pass_stage rpolicy (EL k o2_fn_passes)
                               (walk_view_at ShapeO2 R rpolicy (SUC k)
                                  (DROP (SUC k) o2_fn_passes))
                               (stage k) (stage (SUC k))) /\
                        (!k. k <= LENGTH o2_fn_passes ==>
                             o1_ctx_shape_at ShapeO2 (stage k)) /\
                        (!k. k <= LENGTH o2_fn_passes ==>
                             EVERY (R k) (stage k).ctx_functions) /\
                        stage (LENGTH o2_fn_passes) = out.po_unit.cu_context /\
                        raw_reachable
                          (static_shadow vs0 with vs_gas_readings := gs')
                          (stage 58) f j u /\
                        MEM j.inst_opcode [CREATE; CREATE2] /\
                        ~inst_create_size_ok j u) \/ inst_create_size_ok i u))
                 fn0 s0) /\
            !n. terminates
                  (run_context n unit.cu_context (static_shadow vs)) ==>
                ?u. run_context n unit.cu_context (static_shadow vs) =
                    Abort ExHalt_abort u))
Proof
  cheat
QED

(* A call from a related state ends in some frame outcome, whatever the
   compiled run does.  Of call_state_rel_mods this needs wf_state, the
   collecting msdomain, the empty log and the output to memory. *)
Theorem call_state_frame_outcome:
  call_state_rel_mods mods exps bc am tx es /\ run_call es = SOME (r, es') ==>
  ?fexc fout lgs. frame_outcome es r es' fexc fout lgs
Proof
  rw[call_state_rel_mods_def, evm_state_ok_def, frame_fresh_def] >>
  qspec_then `es` strip_assume_tac (GEN_ALL run_frame_terminates) >>
  rename1 `run_frame es = SOME (INR e,pre)` >>
  `~vfm_abort e` by metis_tac[run_frame_collect_no_model_abort] >>
  `handle_exception e pre = (r,es')` by metis_tac[run_frame_call, optionTheory.SOME_11] >>
  drule_all run_frame_end >> strip_tac >>
  `run_call_reaches es s` by
    (simp[run_call_reaches_def] >> irule RTC_MONOTONE >>
     goal_assum (drule_at Any) >> simp[arithmeticTheory.GREATER_EQ]) >>
  `s.contexts <> []` by fs[vfmExecutionPropTheory.wf_state_def] >>
  `same_frame_rel s raw` by
    (qpat_assum `step_inner s = _`
      (mp_then (Pat `m s = _`) mp_tac same_frame_or_grow_eq_length) >> simp[]) >>
  `outputTo_consistent raw` by
    metis_tac[same_frame_rel_preserves_outputTo_consistent, vfmExecutionPropTheory.wf_state_def,
              outputTo_consistent_stack_imp_consistent] >>
  `same_frame_rel raw pre` by
    (irule (REWRITE_RULE [psf_def] (INST_TYPE [alpha |-> ``:unit``] psf_handle_create)) >>
     fs[outputTo_consistent_def] >> metis_tac[]) >>
  `same_frame_rel s pre` by metis_tac[same_frame_rel_trans] >>
  `s.txParams = es.txParams` by
    (irule (BETA_RULE (Q.INST [`Q` |-> `\u. u.txParams = es.txParams`]
       run_call_reaches_inv)) >> simp[] >>
     metis_tac[REWRITE_RULE [preserves_txParams_def] preserves_txParams_step]) >>
  `es'.txParams = es.txParams` by
    metis_tac[same_frame_rel_def,
              REWRITE_RULE [preserves_txParams_def] preserves_txParams_handle_exception] >>
  `LENGTH pre.contexts = LENGTH es.contexts` by metis_tac[run_frame_length] >>
  Cases_on `rest`
  >- (`LENGTH pre.contexts = 1` by fs[] >>
      drule_all handle_exception_length_one >> strip_tac >>
      Cases_on `r`
      >- (`pre.contexts <> []` by (Cases_on `pre.contexts` >> fs[]) >>
          drule_all handle_exception_inl_pops >> simp[]) >>
      Cases_on `es'.contexts` >> fs[] >> PairCases_on `h` >> fs[frame_outcome_def] >>
      metis_tac[]) >>
  `2 <= LENGTH es.contexts` by simp[] >>
  drule_all run_call_collect_inl >> strip_tac >>
  Cases_on `r` >> gvs[] >>
  `LENGTH es.contexts <= LENGTH s.contexts` by simp[] >>
  drule_all run_call_reaches_outer_contexts >> simp[] >> strip_tac >>
  mp_tac (Q.INST [`es` |-> `es`, `t` |-> `s`] run_call_reaches_root_metadata) >>
  simp[] >> strip_tac >>
  Cases_on `s.contexts` >> Cases_on `pre.contexts` >> gvs[same_frame_rel_def] >>
  rename1 `pre.contexts = head::_` >> PairCases_on `head` >> gvs[] >>
  rename1 `pre.contexts = (reached,rb)::_` >>
  qexistsl_tac [`e`,
    `if e = NONE \/ e = SOME Reverted then reached.returnData else []`, `reached.logs`] >>
  simp[frame_outcome_def] >>
  metis_tac[handle_exception_pop_failure_memory_effect]
QED

(* What the assembled link gives at a filling: the entry state vs is chosen
   inside the filling, and request_clause speaks of that vs.  Without a
   static-write abort the O1 relation holds. *)
fun link_conclusion request_clause = ``
  gas_readings_rel (gas_readings es)
    (\gs. call_storage_ok am txp (MAP SND (call_trace es)) gs ==>
       ?vs marks tail.
         gs = gas_explicit marks vs.vs_gas_readings ++ tail /\
         raw_variant fmp vs vs0 /\
         (?shadow_ctx. source_unit_execution_correct_with_mods shadow_ctx
            marks mods exps ret am txp unit vs) /\
         (!fuel inst reached.
            static_write_abort_at unit.cu_context
              (run_context fuel unit.cu_context vs) inst reached ==>
            ?fexc fout lgs.
              frame_outcome es r es' fexc fout lgs /\ ^request_clause) /\
         ((!fuel inst reached.
             ~static_write_abort_at unit.cu_context
                (run_context fuel unit.cu_context vs) inst reached) ==>
          call_result_rel_at_mods gs mods exps am txp es r es'))``;

(* Only a compiled success has to match the requests, and up to the dead
   storage of the call at this same filling. *)
val request_tie = ``
  (fexc = (NONE : vfmExecution$exception option) ==>
   LENGTH reached.vs_requests <= LENGTH (call_requests es) /\
   !k. k < LENGTH reached.vs_requests ==>
     request_agree_except
       (external_call_dead
          (storage_trace_horizon
             (source_storage_trace am txp (MAP SND (call_trace es)) gs))
          txp (call_external (SOME (MAP SND (call_trace es))) gs am txp))
       (EL k reached.vs_requests) (EL k (call_requests es)))``;

Theorem o2_static_call_gas_link:
  ^link_premises ==> ^(link_conclusion T)
Proof
  cheat
QED

(* Owed with the strong headline: the same link with the tie as a conjunct. *)
Theorem o2_static_call_gas_link_requests:
  ^link_premises ==> ^(link_conclusion request_tie)
Proof
  cheat
QED

(* ===== Consumers at one filling ===== *)

(* Both source errors are in the freed arm, so any frame outcome will do. *)
Theorem o2_static_freed_arm_consumer_untied:
  tx.is_static /\
  FST (call_external (SOME (MAP SND (call_trace es))) gobs am tx) =
    INR (Error (RuntimeError
      (if inst_create_size_ok inst reached then "write in static context"
       else "create initcode too large"))) /\
  frame_outcome es r es' fexc out lgs ==>
  call_result_rel_at_mods_o2_untied gobs mods exps am tx es r es'
Proof
  Cases_on `call_external (SOME (MAP SND (call_trace es))) gobs am tx` >>
  rename1 `call_external _ _ _ _ = (res, tail)` >> Cases_on `tail` >>
  Cases_on `inst_create_size_ok inst reached` >>
  gvs[call_result_rel_at_mods_o2_untied_def] >> metis_tac[]
QED

(* The signed relation from the tie: the source requests agree with the
   lowered ones (static_write_exit_requests_ok), those with the compiled. *)
Theorem o2_static_freed_arm_consumer_requests:
  tx.is_static /\
  call_external (SOME (MAP SND (call_trace es))) gobs am tx =
    (INR (Error (RuntimeError
      (if inst_create_size_ok inst reached then "write in static context"
       else "create initcode too large"))), am', rqs) /\
  touched = storage_trace_horizon
    (source_storage_trace am tx (MAP SND (call_trace es)) gobs) /\
  LIST_REL (request_agree touched tx.target) rqs reached.vs_requests /\
  frame_outcome es r es' fexc out lgs /\
  (fexc = NONE ==>
   LENGTH reached.vs_requests <= LENGTH (call_requests es) /\
   !k. k < LENGTH reached.vs_requests ==>
     request_agree_except
       (external_call_dead touched tx
          (call_external (SOME (MAP SND (call_trace es))) gobs am tx))
       (EL k reached.vs_requests) (EL k (call_requests es))) ==>
  call_result_rel_at_mods_o2 gobs mods exps am tx es r es'
Proof
  cheat
QED

(* ===== The gas user ===== *)

(* What call gas sufficiency owes the driver at a static entry: when the
   selected source call is not exempt from the gas claim, the lowered run does
   not end at a static write.  No pass and no O2 constant is involved. *)
Theorem call_gas_static_write_free_mods:
  lower_vyper_runtime_unit_mods mods exps rpolicy = SOME unit /\
  source_typing_ok_mods mods exps am tx /\
  source_deployment_rel_mods mods exps am tx /\
  initial_venom_state_rel_mods mods am tx vs0 /\
  outcomes_accounts_typed (SOME vs0.vs_outcomes) /\
  w2n vs0.vs_initial_fmp <= w2n fmp /\ w2n fmp < 2 ** 254 /\
  unit_alloca_budget unit.cu_context +
    32 * ctx_dload_count unit.cu_context <= w2n fmp /\
  code_layout_valid vs0 /\ LENGTH tx.calldata < 2 ** 64 /\
  (!f vals.
     calldata_dispatch_mods mods exps tx.calldata = SOME (f,vals) ==>
     LENGTH vs0.vs_outcomes < 2 ** 64 /\
     (!obs. call_storage_ok am
        (tx with <| function_name := f; args := vals |>)
        vs0.vs_outcomes obs) /\
     !obs. ~gas_source_exempt_mods mods
        (tx with <| function_name := f; args := vals |>)
        (call_external (SOME vs0.vs_outcomes) obs am
           (tx with <| function_name := f; args := vals |>))) /\
  raw_variant fmp vs vs0 /\ tx.is_static ==>
  static_write_free unit.cu_context vs
Proof
  cheat
QED
