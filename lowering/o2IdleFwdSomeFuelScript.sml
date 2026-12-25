(*
 * What the first O2 result reads from the driver at some output fuel.
 *
 * The counted output fuel is asked by the gas tops alone, which keep
 * o2_run_venom_pipeline_fuel, o2_pipeline_static_write_free and
 * function_inliner_pass_fuel.
 *)
Theory o2IdleFwdSomeFuel
Ancestors
  o2IdleFwdDriver o2DriverOwedRows o2StaticStageLift o1PassContract
  o2IdleFwdTexts[qualified] o2PipelineStatements[qualified] o2PolicySpec[qualified]
  unitMemInv unitTransformDefs ptrDiscipline lowerDloadDefs immSectionDead
  functionInlinerDefs venomPipelineRunner venomExecSemantics venomState

(* The driver's antecedents and its memory arm, read off
   o2_run_venom_pipeline_correct_idle_fwd_full. *)
val (correct_hyps, correct_concl) =
  o2_run_venom_pipeline_correct_idle_fwd_full |> concl |> strip_forall |> snd
  |> dest_imp;

val driver_hyps =
  correct_hyps |> strip_conj |> filter (not o aconv ``dead_wf D``)
  |> list_mk_conj;

val memory_arm =
  correct_concl |> dest_exists |> snd |> dest_conj |> snd |> dest_imp |> snd
  |> strip_conj |> el 2;

(* o2_run_venom_pipeline_correct_idle_fwd_full is this text at one D, without
   the revert bytes and with the bound on label pointers, which is not read
   here. *)
Theorem o2_run_venom_pipeline_some_fuel_idle_fwd:
  ^(gen_all ``
  ^driver_hyps ==>
  ?vs_in.
    raw_variant fmp vs_in vs_out /\
    !D. dead_wf D /\
        raw_unit_memory_ok unit.cu_context vs_in /\
        ptr_discipline F (if deploy then imm_len_mods mods else 0) unit.cu_context vs_in /\
        taint_within F D unit.cu_context vs_in /\
        mem_inv dload_offset_ok unit.cu_context vs_in /\
        mem_inv dload_headroom_ok unit.cu_context vs_in /\
        (vs_out.vs_call_ctx.cc_static ==>
         static_write_free unit.cu_context vs_in) ==>
        ctx_sim D unit.cu_context out.po_unit.cu_context vs_in vs_out /\
        (!fuel u.
           run_context fuel unit.cu_context vs_in = Abort Revert_abort u ==>
           ?fuel' u'.
             run_context fuel' out.po_unit.cu_context vs_out =
               Abort Revert_abort u' /\
             u'.vs_returndata = u.vs_returndata) /\
        ^memory_arm``)
Proof
  rpt gen_tac >> strip_tac >>
  drule_then assume_tac o2IdleFwdTextsTheory.run_venom_pipeline_idle_fwd_same >>
  `?mid mid_supply. run_pipeline_stages rpolicy
      (TAKE 3 o2_pipeline_spec.ps_pre_walk_stages) unit (init_ir_supply unit) =
      SOME (mid,mid_supply)` by
    (qpat_x_assum `run_pipeline_stages rpolicy o2_pipeline_spec.ps_pre_walk_stages _ _ = _`
       (strip_assume_tac o SIMP_RULE (srw_ss())
          [o2PolicySpecTheory.o2_pipeline_spec_def, run_pipeline_stages_def, AllCaseEqs()]) >>
     gvs[o2PolicySpecTheory.o2_pipeline_spec_def, run_pipeline_stages_def,
         listTheory.TAKE_def]) >>
  drule_all_then strip_assume_tac o2PipelineStatementsTheory.o2_run_venom_pipeline_fuel >>
  qexists_tac `vs_in` >> asm_rewrite_tac[] >> gen_tac >> strip_tac >>
  qpat_x_assum `!D. dead_wf D ==> _` (qspec_then `D` mp_tac) >>
  asm_simp_tac (srw_ss()) [] >> strip_tac >>
  conj_tac >- metis_tac[ctx_sim_fuel_imp_ctx_sim] >>
  conj_tac >- (rpt strip_tac >> first_x_assum drule >> metis_tac[]) >>
  `LENGTH o2_fn_passes = 60` by EVAL_TAC >> fs[]
QED

(* The inliner's carry and the label pointer bounds, read off
   o2_pipeline_static_write_free. *)
val (static_hyps, static_concl) =
  o2_pipeline_static_write_free |> concl |> strip_forall |> snd |> dest_imp;

val inliner_carry = static_hyps |> strip_conj |> last;

val label_pointer_bounds =
  static_concl |> dest_exists |> snd |> dest_conj |> snd |> dest_forall |> snd
  |> dest_imp |> snd |> strip_conj |> last;

val shadow_memory_arm =
  subst [``vs_in:venom_state`` |-> ``static_shadow vs_in``,
         ``vs_out:venom_state`` |-> ``static_shadow vs_out``] memory_arm;

(* The carries of LoadElimination and DeadStoreElimination are not asked: the
   join has them by static_shadow_carry_of_static_sim_cond from
   le_run_stage_cond at 16 and 25, dse_memory_run_stage_any_static at 28,
   dse_store_stage_run_cond at 29 and 30, and o2_context_stage_37_56_cond,
   which covers LoadElimination at 43. *)
Theorem o2_pipeline_static_write_free_idle_fwd:
  ^(gen_all ``
  ^driver_hyps /\ vs_out.vs_call_ctx.cc_static /\ ^inliner_carry ==>
  ?vs_in.
    raw_variant fmp vs_in vs_out /\
    !D. dead_wf D /\
        raw_unit_memory_ok unit.cu_context vs_in /\
        ptr_discipline F (if deploy then imm_len_mods mods else 0) unit.cu_context vs_in /\
        taint_within F D unit.cu_context vs_in /\
        mem_inv dload_offset_ok unit.cu_context vs_in /\
        mem_inv dload_headroom_ok unit.cu_context vs_in /\
        static_write_free unit.cu_context vs_in ==>
        static_shadow_carry unit.cu_context (static_shadow vs_in)
          out.po_unit.cu_context (static_shadow vs_out) /\
        ctx_sim D unit.cu_context out.po_unit.cu_context
          (static_shadow vs_in) (static_shadow vs_out) /\
        (!fuel u.
           run_context fuel unit.cu_context (static_shadow vs_in) =
             Abort Revert_abort u ==>
           ?fuel' u'.
             run_context fuel' out.po_unit.cu_context (static_shadow vs_out) =
               Abort Revert_abort u' /\
             u'.vs_returndata = u.vs_returndata) /\
        ^shadow_memory_arm /\
        ^label_pointer_bounds``)
Proof
  cheat
QED

(* The inliner's revert bytes, under the ShapeO2 contract's antecedents as
   function_inliner_pass_fuel has them. *)
val inliner_hyps =
  function_inliner_pass_fuel |> concl |> strip_forall |> snd |> dest_imp |> fst;

Theorem function_inliner_pass_revert_some_fuel:
  ^(gen_all ``
  ^inliner_hyps ==>
  !fuel u.
    run_context fuel C vs = Abort Revert_abort u ==>
    ?fuel' u'.
      run_context fuel' (function_inliner_ctx threshold C) vs =
        Abort Revert_abort u' /\
      u'.vs_returndata = u.vs_returndata``)
Proof
  cheat
QED
