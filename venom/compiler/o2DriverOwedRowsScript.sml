(*
 * Scratch: the rows the O2 driver texts (o2PipelineStatements) need and
 * that had no text.  Every Theorem whose proof is `cheat` is a statement
 * still to be supplied, not a result.
 *
 *   1  dft_gas_replay_witness_static_shadow, o2_dft_stage_static_shadow
 *                                          position 59 at a static entry's shadow;
 *                                          a non-static entry has
 *                                          o2_dft_cfg_norm_exit (o2CodeEndTransport)
 *      o2_unit_codecopy_labels_bound       its CODECOPY label premise
 *   2  o2_pipeline_static_write_free       static entry, whole pipeline
 *   3  function_inliner_fuel_terminates    the use of the inliner's fuel map
 *   4  o2_stage_no_djmp                    no DJMP at any walk form (proved)
 *   5  o2_walk_rows_linear                 the row contracts of the 60 steps
 *   6  function_inliner_pass_fuel          inliner with fuel and revert bytes
 *   7  o2_context_stage_37_56              positions 38 to 56, whole context
 *   8  o2_forwarding_pair_run_stage        named here only: held, no text.
 *      Its consumer is o2_run_venom_pipeline_fuel.
 *   9  raw_variant_deploy_entry_calldata_bound_mods
 *                                          the driver's calldata bound, deploy side
 *  10  raw_variant_call_entry_calldata_bound_mods
 *                                          the driver's calldata bound, call side
 *  11  o2_call_entry_data_layout_mods, o2_deploy_entry_data_layout_mods
 *                                          the driver's data layout at the entry
 *  12  o2_call_entry_code_layout_valid_mods,
 *      o2_deploy_entry_code_layout_valid_mods
 *                                          the driver's code layout at the entry
 *      lo_reloc_code_end                   its label premise at the entry's label map
 *  14  o2_prune_sim                        the prune before the walk
 *)
Theory o2DriverOwedRows
Ancestors
  ctxLookupAgree dftAbortOrder dftContractGas dftGasInvOracleFrame dftPacketShapeFacts fcgPruning lowerDloadDefs
  o2ScheduleSupplyScratch e2eDeployModsDefs[qualified,ignore_grammar] e2eEntry[qualified,ignore_grammar]
  compileUnit[qualified,ignore_grammar] vyperTypeContract[qualified,ignore_grammar]
  e2eModsDefs[qualified,ignore_grammar] immSectionDead o2PipelineStatements o2PolicySpec o2FnRowCheck o2PassContract o1PassContract
  o2UnitShapeDefs unitShapeDefs fnScheduleRowContract functionInlinerFuel
  functionInlinerContract functionInlinerScopedGuard o2FunctionInlinerContract functionInlinerDefs
  o2ScfgDjumpSccpRow o2RunAssignElim o2DseStale o2StaticStageLift staticShadowDefs dftWaveStaticGasContract
  o2PtrRow o2LateRow loadElimSites ptrDiscipline contextRawReachable venomWf
  unitTransformDefs unitMemInv venomPipelineRunner venomPipelineDriver
  venomFnScheduleRunner mem2varDefs[qualified]
  venomPassSchedule venomCompilerWf o2DataLayout irSupply callLayoutDefs fcgDefs
  codegenRel stackPlanGen passSimulationDefs venomExecSemantics venomInst callRawVariant
  venomState list codegenSymO2Rel staticAbortDefs dftGasOracleDefs o2FinalDataLabelResolve[qualified] asmOptO2Output[qualified]
  immutableCodeLayout[qualified] ctorDeployInitcodeAsm[qualified] codegenAsmStaticWf[qualified]
  o2EntrySections[qualified]

(* The driver's own antecedents, read off its fuel text. *)
val driver_hyps =
  o2_run_venom_pipeline_fuel |> concl |> strip_forall |> snd |> dest_imp |> fst;

(* The driver's memory arm at the two shadows, read off the same text. *)
val shadow_memory_arm =
  o2_run_venom_pipeline_fuel |> concl |> strip_forall |> snd |> dest_imp |> snd
  |> dest_exists |> snd |> strip_conj |> last |> strip_forall |> snd
  |> strip_imp |> snd |> strip_conj |> last
  |> subst [``vs_in:venom_state`` |-> ``static_shadow vs_in``,
            ``vs_out:venom_state`` |-> ``static_shadow vs_out``];

(* The two label pointer bounds of o2_run_venom_pipeline_static_row, at the
   source entry vs and the target entry vs_out. *)
val code_end_concl = ``\vs.
    code_end_offset_ok_at ShapeO2
      (\ctx fn inst s. raw_reachable vs_out ctx fn inst s /\
                       ~in_static_abort_prefix fn s) out.po_unit.cu_context /\
    (code_end_offset_ok_at ShapeO2 (raw_reachable vs_out) out.po_unit.cu_context \/
     !fuel.
       terminates (run_context fuel unit.cu_context (static_shadow vs)) ==>
       ?u. run_context fuel unit.cu_context (static_shadow vs) =
           Abort ExHalt_abort u)``;

(* What they need of the entries besides the memory rows. *)
val code_end_hyps = ``\vs.
    LENGTH vs_out.vs_data_section < dimword (:256) DIV 2 /\
    mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
      s.vs_code = vs.vs_code /\
      s.vs_data_section = vs.vs_data_section) unit.cu_context vs``;

fun at_state tm vs = BETA_CONV (mk_comb (tm, vs)) |> concl |> rhs;

(* ===== 1. DFT at position 59 ===== *)

(* What a run of DFT's input at readings rds gives at the target state vs. *)
val dft_stage_concl = ``\vs.
    (!D. dead_wf D ==> ctx_sim_fuel I D C C' (vs with vs_gas_readings := rds) vs) /\
    (!fuel u.
       run_context fuel C (vs with vs_gas_readings := rds) = Abort Revert_abort u ==>
       ?u'. run_context fuel C' vs = Abort Revert_abort u' /\
            u'.vs_returndata = u.vs_returndata) /\
    (o1_lowered_inv C (vs with vs_gas_readings := rds) ==>
     o1_lowered_inv C' vs \/
     (?eom.
        max_live_eom C' = SOME eom /\
        mem_inv (\ctx fn inst s.
          create_halt_exempt
            (\fn' i u. lowered_mem_fact eom ctx fn' i u /\
               ((?f j w. raw_reachable (vs with vs_gas_readings := rds) C f j w /\
                         MEM j.inst_opcode [CREATE; CREATE2] /\
                         ~inst_create_size_ok j w) \/
                inst_create_size_ok i u)) fn s \/
          lowered_mem_fact eom ctx fn inst s) C' vs) /\
     !fuel. terminates (run_context fuel C (vs with vs_gas_readings := rds)) ==>
            ?u. run_context fuel C (vs with vs_gas_readings := rds) =
                Abort ExHalt_abort u)``;

val dft_stage_at = at_state dft_stage_concl;

(* One oracle and one reading list serve DFT at a static state and at its
   shadow. *)
Theorem dft_gas_replay_witness_static_shadow:
  ctx_pass_stage rpolicy (CFP_Simple VP_DFT) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ vs.vs_call_ctx.cc_static ==>
  ?orc rds. FINITE {e | orc e <> 0w} /\
    !s. s = vs \/ s = static_shadow vs ==>
      (!fuel. gas_res_rel (run_context fuel C' s) (ev_context orc fuel C' s)) /\
      (!fn inst t. raw_reachable s C' fn inst t ==>
         ?p d. ev_reachable orc s C' p d fn inst
                 (t with vs_gas_readings := s.vs_gas_readings) /\
               gas_ahead_agree orc p d fn t) /\
      (!fuel. gas_res_rel (run_context fuel C (s with vs_gas_readings := rds))
                (ev_context orc fuel C s)) /\
      (!p d fn inst t. ev_reachable orc s C p d fn inst t ==>
         ?ws. raw_reachable (s with vs_gas_readings := rds) C fn inst
                (t with vs_gas_readings := ws))
Proof
  cheat
QED

(* The witness's body, orc and rds free. *)
val gas_witness =
  dft_gas_replay_witness_static_shadow |> concl |> strip_forall |> snd
  |> dest_imp |> snd |> strip_exists |> snd;

fun replay_static_dft state =
  qpat_assum `!s. s = vs \/ s = static_shadow vs ==> _`
    (qspec_then state mp_tac) >> simp[] >> strip_tac >>
  mp_tac (REWRITE_RULE [RIGHT_FORALL_IMP_THM]
    (Q.GEN `D` (Q.INST [`shape` |-> `ShapeO2`, `vs'` |-> state]
      dft_ctx_replay_gas_wave_witness_at)));

(* At a static entry DFT owes one choice of readings for the shadow, where
   the stage runs, and for the static state itself, whose simulation gives
   the static-write carry (static_shadow_carry_of_static_sim).  The oracle
   and the readings are the witness's own and are given with its facts:
   o2_code_end_offset_ok_static_walk needs those facts and the stage at one
   rds, and two existentials cannot be joined afterwards.  The label
   premises are ctx_labels_bound, which leaves CODECOPY out, and the CODECOPY
   premise of dft_ctx_replay_gas_wave_witness, which
   o2_unit_codecopy_labels_bound gives.  The driver has both from the unit's
   data references, code_layout_valid and unit_data_layout at the entry. *)

(* The source reads the target's gas words in its own order, so it runs from
   other readings, fixed before D and the fuel.  Where a target state breaks
   the memory row, the source has already stopped in an oversized CREATE and
   every terminating source run halts exceptionally.
   At a static entry DFT owes one choice of readings for the shadow, where
   the stage runs, and for the static state itself, whose simulation gives
   the static-write carry (static_shadow_carry_of_static_sim).  The oracle
   and the readings are the witness's own and are given with its facts:
   o2_code_end_offset_ok_static_walk needs those facts and the stage at one
   rds, and two existentials cannot be joined afterwards.  The label
   premises are ctx_labels_bound, which leaves CODECOPY out, and the CODECOPY
   premise of dft_ctx_replay_gas_wave_witness, which
   o2_unit_codecopy_labels_bound gives.  The driver has both from the unit's
   data references, code_layout_valid and unit_data_layout at the entry. *)
Theorem o2_dft_stage_static_shadow:
  ctx_pass_stage rpolicy (CFP_Simple VP_DFT) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_no_djmp 58) C.ctx_functions /\
  ctx_labels_bound C vs.vs_labels /\
  (!fn inst l. MEM fn C.ctx_functions /\ MEM inst (fn_insts fn) /\
     inst.inst_opcode = CODECOPY /\ MEM (Label l) inst.inst_operands ==>
     l IN FDOM vs.vs_labels) /\
  o1_run_state_ok (static_shadow vs) /\ vs.vs_call_ctx.cc_static ==>
  ?orc rds.
    ^gas_witness /\
    ^(dft_stage_at ``static_shadow vs``) /\
    !D. dead_wf D ==> ctx_sim_fuel I D C C' (vs with vs_gas_readings := rds) vs
Proof
  strip_tac >> drule ctx_pass_stage_dft >> strip_tac >>
  `LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions` by
    (irule (Q.INST [`shape` |-> `ShapeO2`] dft_fn_rel_stage) >>
     fs[EVERY_MEM, o2_fn_row_no_djmp_def, o2_fn_row_def, LIST_REL_EL_EQN] >>
     rpt strip_tac >> gvs[] >~ [`dft_fallible_order_kept (EL n _) _`] >-
       (`MEM (EL n C.ctx_functions) C.ctx_functions` by metis_tac[EL_MEM] >>
        drule_all dft_packet_shape_member_fn >>
        simp[o1_fn_shape_at_def] >> strip_tac >>
        irule dft_fn_fallible_order_kept >> metis_tac[]) >>
     metis_tac[]) >>
  `o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs` by
    fs[o1_run_state_ok_def, static_shadow_def, o1_initial_state_ok_def, code_layout_valid_def] >>
  drule_all dft_gas_replay_witness_static_shadow >>
  disch_then (qx_choosel_then [`orc`, `rds`] strip_assume_tac) >>
  qexistsl_tac [`orc`, `rds`] >> simp[] >> conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (replay_static_dft `static_shadow vs` >> impl_tac >-
       (fs[o1_run_state_ok_def, static_shadow_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     simp[FORALL_AND_THM] >> strip_tac >> conj_tac
     >- (rpt strip_tac >>
         qpat_assum `!D. ctx_sim_fuel _ _ _ _ _ _`
           (qspec_then `ARB` (mp_tac o REWRITE_RULE [ctx_sim_fuel_def])) >>
         disch_then (qspec_then `fuel` mp_tac) >>
         Cases_on `run_context fuel C' (static_shadow vs)` >>
         simp[terminates_def, dead_result_rel_def] >> metis_tac[]) >>
     strip_tac >> qpat_x_assum `o1_lowered_inv _ _ ==> _` drule >>
     strip_tac >> simp[] >-
       (disj1_tac >> fs[o1_lowered_inv_def, mem_inv_raw_reachable] >>
        rpt strip_tac >> drule raw_reachable_call_ctx >> strip_tac >>
        qpat_x_assum `!fn inst s. raw_reachable _ C' fn inst s ==> _ \/ _` drule >>
        simp[in_static_abort_prefix_def, static_shadow_def]) >>
     metis_tac[]) >>
  replay_static_dft `vs` >> impl_tac >-
    (fs[o1_run_state_ok_def, static_shadow_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[FORALL_AND_THM]
QED

(* A CODECOPY reads only section labels and "code_end". *)
Theorem o2_unit_codecopy_labels_bound:
  unit_data_refs_ok unit /\ "code_end" IN FDOM L /\
  (!ds. MEM ds unit.cu_data_segment ==> ds.ds_label IN FDOM L) ==>
  !fn inst l. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) /\
    inst.inst_opcode = CODECOPY /\ MEM (Label l) inst.inst_operands ==>
    l IN FDOM L
Proof
  cheat
QED

(* The antecedents of function_inliner_pass_correct_stmt_at at ShapeO2, read
   off its definition. *)
val inliner_hyps =
  function_inliner_pass_correct_stmt_at_def |> Q.SPEC `ShapeO2`
  |> PURE_REWRITE_RULE [LET_THM, shape_level_case_def]
  |> CONV_RULE (DEPTH_CONV BETA_CONV)
  |> concl |> rhs |> strip_forall |> snd |> dest_imp |> fst;

(* ===== 2. Static-write freedom over the whole pipeline ===== *)

(* The carries of the passes whose simulation reads the static flag, each
   under the antecedents its owner states it with, and who gives them at the
   shadow chain:
     LoadElimination at 16 and 25: the function row and the source invariant
       of the walk, the stale row; the sites clause, the gas chain's le_run,
       has no typed supplier.
     LoadElimination at 43, after FmpLowering, where src_inv_of is gone:
       wf_ssa and no MEMTOP from o2_fn_row at 43; o2_late_ptr_row has no typed
       supplier over the context; the sites clause has only
       stretch_entry_le_sites, admitted and for the whole run.
     DeadStoreElimination at 28, 29 and 30: wf_ssa and no DLOAD from o2_fn_row
       there, the rest from the previous stage.
     The inliner: inliner_hyps. *)
val own_carries = ``
  (!j view D. MEM j [16; 25] ==>
     static_shadow_pass_carry rpolicy (CFP_Simple VP_LoadElimination) view
       (\C C'. T)
       (\C vs. dead_wf D /\ src_inv_of F o2_ptr_ok D C vs /\
               EVERY (o2_fn_row_djmp_inv j) C.ctx_functions /\
               o2_stale_run_ok C vs /\
               !stk PG G tn fn inst u.
                 frame_reachable_while F (\G tn fn inst u. T)
                   vs C stk PG G tn fn inst u /\
                 fn_entry_state fn u ==> le_sites_ok C fn u)) /\
  (!view. static_shadow_pass_carry rpolicy (CFP_Simple VP_LoadElimination) view
     (\C C'. T)
     (\C vs. EVERY wf_ssa C.ctx_functions /\
             EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
               C.ctx_functions /\
             o2_late_ptr_row C /\
             !fn i s. raw_reachable vs C fn i s /\ fn_entry_state fn s ==>
                      le_sites_ok C fn s)) /\
  (!sp view D. MEM sp [AddrSp_Memory; AddrSp_Storage; AddrSp_Transient] ==>
     static_shadow_pass_carry rpolicy (CFP_DeadStoreElimination sp) view
       (\C C'. T)
       (\C vs. dead_wf D /\ src_inv_of F o2_ptr_ok D C vs /\
               EVERY wf_ssa C.ctx_functions /\
               (!fn i. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) ==>
                  i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) /\
               (!fn i l. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) /\
                  MEM (Label l) (inst_value_operands i) ==>
                  IS_SOME (FLOOKUP vs.vs_labels l)) /\
               (sp = AddrSp_Memory ==> o2_stale_run_ok C vs))) /\
  (!threshold D C v vs. vs = static_shadow v /\ ^inliner_hyps ==>
     static_shadow_carry C vs (function_inliner_ctx threshold C) vs)``
  |> rhs o concl o QCONV (DEPTH_CONV BETA_CONV);

(* At a static entry the stages run from the non-static shadow, and so does
   the carry of static-write freedom: the output's shadow executes no
   static-write instruction unless the input's does or the input's run
   halts exceptionally.  Both are given at one vs_in, with the driver's
   memory arm at the shadows and the two label pointer bounds, which
   o2_code_end_offset_ok_static_walk gives on the walk that chose vs_in: a
   second, separately chosen vs_in would not serve the static row.  The carry
   is one per pass, by own_carries or by static_shadow_carry_of_static_sim at
   the shadow with the flag set, joined by static_shadow_carry_trans. *)
Theorem o2_pipeline_static_write_free:
  ^driver_hyps /\ vs_out.vs_call_ctx.cc_static /\ ^own_carries ==>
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
        ctx_sim_fuel
          (cfg_norm_fuel out.po_unit.cu_context o function_inliner_fuel 15 mid.cu_context)
          D unit.cu_context out.po_unit.cu_context
          (static_shadow vs_in) (static_shadow vs_out) /\
        (!fuel u.
           run_context fuel unit.cu_context (static_shadow vs_in) =
             Abort Revert_abort u ==>
           ?u'. run_context
                  (cfg_norm_fuel out.po_unit.cu_context
                     (function_inliner_fuel 15 mid.cu_context fuel))
                  out.po_unit.cu_context (static_shadow vs_out) =
                  Abort Revert_abort u' /\
                u'.vs_returndata = u.vs_returndata) /\
        ^shadow_memory_arm /\
        (^(at_state code_end_hyps ``vs_in:venom_state``) ==>
         ^(at_state code_end_concl ``vs_in:venom_state``))
Proof
  cheat
QED

(* ===== 3 and 6. The whole function inliner ===== *)

(* The mapped fuel is enough for the output.  With the pass's simulation at
   some fuel, and one result per terminating run, this fixes that fuel.  Per
   site it is the guard lane's inline_site_fuel_bound_at at ShapeO2, over
   inliner_scoped_site_inv_at; the landed inline_site_fuel_bound asks for no
   SETFMP, which inliner_scoped_input_guard does not give. *)
Theorem function_inliner_fuel_terminates:
  ^inliner_hyps /\ terminates (run_context fuel C vs) ==>
  terminates (run_context (function_inliner_fuel threshold C fuel)
                (function_inliner_ctx threshold C) vs)
Proof
  cheat
QED

Theorem function_inliner_pass_fuel:
  ^inliner_hyps ==>
  ctx_sim_fuel (function_inliner_fuel threshold C) D
    C (function_inliner_ctx threshold C) vs vs /\
  (!fuel u.
     run_context fuel C vs = Abort Revert_abort u ==>
     ?u'. run_context (function_inliner_fuel threshold C fuel)
            (function_inliner_ctx threshold C) vs = Abort Revert_abort u' /\
          u'.vs_returndata = u.vs_returndata) /\
  inliner_stage_inv_at ShapeO2 D (function_inliner_ctx threshold C) vs
Proof
  cheat
QED

(* The inliner's revert bytes at some output fuel. *)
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

(* ===== 4. No DJMP at the walk's forms ===== *)

(* No pass of the walk adds a DJMP, so every form up to the last has none
   once the walk input has none. *)
Theorem o2_stage_no_djmp:
  (!k. k < LENGTH o2_fn_passes ==>
     ?view. ctx_pass_stage rpolicy (EL k o2_fn_passes) view (stage k) (stage (SUC k))) /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> DJMP) (fn_insts fn)) (stage 0).ctx_functions ==>
  !k. k <= LENGTH o2_fn_passes ==>
      EVERY (\fn. EVERY (\i. i.inst_opcode <> DJMP) (fn_insts fn)) (stage k).ctx_functions
Proof
  strip_tac >> Induct >- simp[] >>
  strip_tac >>
  `k < LENGTH o2_fn_passes` by decide_tac >>
  `EVERY (\fn. EVERY (\i. i.inst_opcode <> DJMP) (fn_insts fn)) (stage k).ctx_functions` by
    (first_x_assum irule >> decide_tac) >>
  qpat_x_assum `!k. k < _ ==> ?view. _` drule >>
  simp[ctx_pass_stage_def, LIST_REL_EL_EQN] >> strip_tac >>
  once_rewrite_tac[EVERY_EL] >> qx_gen_tac `n` >> strip_tac >> BETA_TAC >>
  `n < LENGTH (stage k).ctx_functions` by metis_tac[] >>
  first_x_assum drule >> strip_tac >>
  qpat_x_assum `_ = EL n (stage (SUC k)).ctx_functions` (SUBST1_TAC o SYM) >>
  irule o2_fn_pass_preserves_opcode_absence >>
  simp[] >>
  first_x_assum (irule_at Any) >>
  simp[EL_MEM] >>
  qpat_x_assum `EVERY _ (stage k).ctx_functions`
    (irule o BETA_RULE o ONCE_REWRITE_RULE [EVERY_MEM]) >>
  simp[EL_MEM]
QED

(* ===== 5. The walk's row contracts ===== *)

(* The 60 row contracts.  Mem2Var's, from row 8 to row 9, has two hypotheses
   on the function it is given; no other step has one.  Main has the contracts
   one by one except at k = 0, 8, 23, 24 and 37. *)
Theorem o2_walk_rows_linear:
  resolve_o1_policy policy = SOME rpolicy ==>
  rows_step_contracts_from_with_shape ShapeO2 o2_fn_row_no_djmp rpolicy 0
    (TAKE 8 o2_fn_passes) /\
  (!observed s fn out.
     m2v_promotable_wf fn /\ m2v_return_size_bounded fn /\
     fn_pass_step rpolicy (EL 8 o2_fn_passes) observed s fn out /\
     o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s /\
     EVERY (\g. ?j. o2_fn_row_no_djmp j g) observed.cu_context.ctx_functions /\
     o2_fn_row_no_djmp 8 fn ==>
     o1_fn_shape_at ShapeO2 observed.cu_context out.fpo_function /\
     fresh_names_ok s fn out.fpo_function /\
     label_map_sources_ok fn out.fpo_function out.fpo_label_map /\
     ir_supply_inst_ok out.fpo_supply /\
     o2_fn_row_no_djmp 9 out.fpo_function) /\
  rows_step_contracts_from_with_shape ShapeO2 o2_fn_row_no_djmp rpolicy 9
    (DROP 9 o2_fn_passes)
Proof
  cheat
QED

(* ===== 7. Positions 38 to 56, whole context ===== *)

(* Every source state v of an entry that is not static, whose readings pad to
   w's and whose leftover readings after a normal end are w's.  o2_gas_fill
   gives one such v, the same for every D as the driver asks.  The row at 56 needs
   the live end strictly below the initial fmp, the driver's own condition.
   The names pair is walk_callee_first's (o1PipelineCompose), at the pre-walk
   output pre and fcg_postorder (fcg_analyze pre.cu_context) entry: the names
   are distinct with no premise (fcg_postorder_all_distinct), and they are the
   pruned context's from ctx_wf pre.cu_context, wf_invoke_targets of the prune
   and reachable_fcg_acyclic, which the successful run checks
   (ps_require_acyclic_calls).  o2_walk_stages_idle_fwd (o2IdleFwdDriver)
   takes both at stage 0 = the pruned context, and its ctx_fn_names (stage k)
   conclusion moves the second to stage 37.
   o2_stretch_steps is o2_stretch_steps_from_schedule (o2ScheduleSupplyScratch,
   admitted), from observed_steps, which o2_walk_stages_idle_fwd concludes of
   the stage it picks. *)
Theorem o2_context_stage_37_56:
  (!k. 37 <= k /\ k < 56 ==>
     ctx_pass_stage rpolicy (EL k o2_fn_passes)
       (walk_view_at ShapeO2 o2_fn_row_no_djmp rpolicy (SUC k)
          (DROP (SUC k) o2_fn_passes)) (stage k) (stage (SUC k))) /\
  (!k. 37 <= k /\ k <= 56 ==>
     o1_ctx_shape_at ShapeO2 (stage k) /\
     EVERY (o2_fn_row_no_djmp k) (stage k).ctx_functions /\
     ctx_labels_bound (stage k) w.vs_labels) /\
  ALL_DISTINCT names /\ (!n. MEM n names <=> MEM n (ctx_fn_names (stage 37))) /\
  o2_stretch_steps rpolicy stage /\
  callee_first names (stage 37).ctx_functions /\
  o1_run_state_ok w /\ LENGTH w.vs_call_ctx.cc_calldata < dimword (:256) /\
  ~w.vs_call_ctx.cc_static /\
  fmp_variant_room (SOME fmp) (stage 56) w ==>
  !v.
    raw_variant fmp v w /\
    (!name fn lbl.
       (stage 37).ctx_entry = SOME name /\
       lookup_function name (stage 37).ctx_functions = SOME fn /\
       fn_entry_label fn = SOME lbl ==>
       (!fuel.
          gas_event_pad
            (\e. ?p f. MEM p [45; 50; 55] /\
                       lookup_function (FST e) (stage p).ctx_functions = SOME f /\
                       ~?i. MEM i (fn_insts f) /\ i.inst_id = SND e)
            (gas_events_blocks fuel (stage 37) fn
               (v with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>))
            v.vs_gas_readings w.vs_gas_readings) /\
       (!fuel.
          ((?ir u. run_blocks fuel (stage 37) fn
                     (v with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) = IntRet ir u) \/
           (?u. run_blocks fuel (stage 37) fn
                  (v with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) = Halt u)) ==>
          DROP (gas_count_blocks fuel (stage 37) fn
                  (v with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>))
            v.vs_gas_readings =
          DROP (LENGTH (FILTER
                  (\e. ~?p f. MEM p [45; 50; 55] /\
                        lookup_function (FST e) (stage p).ctx_functions = SOME f /\
                        ~?i. MEM i (fn_insts f) /\ i.inst_id = SND e)
                  (gas_events_blocks fuel (stage 37) fn
                     (v with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>))))
            w.vs_gas_readings)) ==>
    !D. dead_wf D /\ o1_static_inv D (stage 37) v ==>
        ctx_sim_fuel I D (stage 37) (stage 56) v w /\
        (!fuel u.
           run_context fuel (stage 37) v = Abort Revert_abort u ==>
           ?u'. run_context fuel (stage 56) w = Abort Revert_abort u' /\
                u'.vs_returndata = u.vs_returndata) /\
        ((!eom. max_live_eom (stage 56) = SOME eom ==>
            w2n w.vs_initial_fmp = 0 \/ eom < w2n w.vs_initial_fmp) ==>
         o1_lowered_inv (stage 56) w) /\
        (!name fn fn' lbl lbl' fuel.
           (stage 37).ctx_entry = SOME name /\
           lookup_function name (stage 37).ctx_functions = SOME fn /\
           fn_entry_label fn = SOME lbl /\
           lookup_function name (stage 56).ctx_functions = SOME fn' /\
           fn_entry_label fn' = SOME lbl' ==>
           ?fuel' extra.
             gas_events_blocks fuel' (stage 56) fn'
               (w with <|vs_prev_bb := NONE; vs_current_bb := lbl'; vs_inst_idx := 0|>) =
             FILTER
               (\e. ~?p f. MEM p [45; 50; 55] /\
                     lookup_function (FST e) (stage p).ctx_functions = SOME f /\
                     ~?i. MEM i (fn_insts f) /\ i.inst_id = SND e)
               (gas_events_blocks fuel (stage 37) fn
                  (v with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)) ++
             extra)
Proof
  cheat
QED

(* ===== 9. The calldata bound at a deployment ===== *)

(* A deployment's call data is empty by deploy_state_rel_mods, the entry state
   copies it, and raw_variant keeps the call context.  Any label map L will
   do: lo_reloc makes it O1's entry state, lo_reloc_o2 O2's. *)
Theorem raw_variant_deploy_entry_calldata_bound_mods:
  e2eDeployModsDefs$deploy_state_rel_mods mods exps deploy_bc am tx es /\
  raw_variant fmp vs
    (e2eEntry$entry_venom_state prog' cplan es with
       <| vs_labels := L; vs_alloca_next := imm_len_mods mods |>) ==>
  LENGTH vs.vs_call_ctx.cc_calldata < dimword (:256)
Proof
  strip_tac >>
  drule raw_variant_call_ctx >> strip_tac >>
  gvs[e2eDeployModsDefsTheory.deploy_state_rel_mods_def, e2eEntryTheory.entry_venom_state_def,
      wordsTheory.dimword_def]
QED

(* ===== 10. The calldata bound at a call ===== *)

(* raw_variant_opt_entry_calldata_bound_own over a module list and any label
   map. *)
Theorem raw_variant_call_entry_calldata_bound_mods:
  e2eModsDefs$call_state_rel_mods mods exps bc am tx es /\
  raw_variant fmp vs
    (e2eEntry$entry_venom_state prog' cplan es with vs_labels := L) ==>
  LENGTH vs.vs_call_ctx.cc_calldata < 2 ** 64
Proof
  strip_tac >>
  drule raw_variant_call_ctx >> strip_tac >>
  gvs[e2eModsDefsTheory.call_state_rel_mods_def, e2eEntryTheory.entry_venom_state_def,
      e2eDefsTheory.evm_state_ok_def, vfmCalldataBoundTheory.calldata_bounded_def,
      vfmBufferTheory.LENGTH_buffer_to_list]
QED

(* ===== 11. The data layout at the entry ===== *)

(* u is the unit codegen reads.  The label map lo is any map that gives the
   section labels the final program's offsets.  The sections sit in the
   installed code by o2_entry_sections_laid_out.  No data item of u names a
   label (run_venom_pipeline_refs_empty with
   lower_vyper_runtime_unit_data_empty_mods), so by unit_data_refs_ok no DJMP
   lists one, and no code label's offset is read. *)
Theorem o2_call_entry_data_layout_mods:
  fin IN asmOptimizer$accepted_finalizers /\
  unit_labels_wf u /\ unit_data_refs_ok u /\ unit_data_label_refs u = [] /\
  codegen$codegen_assembly rpolicy u = SOME prog /\ fin rpolicy prog = SOME prog' /\
  e2eModsDefs$call_state_rel_mods mods exps (symbolResolve$assemble prog') am tx es /\
  (!ds. MEM ds u.cu_data_segment ==>
        FLOOKUP lo ds.ds_label =
        FLOOKUP (SND (symbolResolve$compute_label_offsets prog')) ds.ds_label) ==>
  unit_data_layout u
    (e2eEntry$entry_venom_state prog' cplan es with
       vs_labels := n2w o_f lo)
Proof
  strip_tac >>
  fs[e2eModsDefsTheory.call_state_rel_mods_def, e2eModsLayoutDefsTheory.installed_code_rel_mods_def] >>
  simp[unit_data_layout_def] >> conj_tac
  >- (match_mp_tac (Q.SPECL
        [`u`, `rpolicy`, `fin`, `prog`, `prog'`,
         `e2eEntry$entry_venom_state prog' cplan es with vs_labels := n2w o_f lo`,
         `section`, `lo`] o2EntrySectionsTheory.o2_entry_sections_laid_out) >>
      simp[e2eEntryTheory.entry_venom_state_frame_fields, Excl "MEM_unit_data_label_refs"] >>
      metis_tac[]) >>
  fs[djmp_targets_resolve_def, o2DataLabelRefsTheory.unit_data_refs_ok_def,
     Excl "MEM_unit_data_label_refs"] >> metis_tac[]
QED

(* The same at a deployment, whose one section holds the runtime code
   (lower_vyper_deploy_unit_runtime_data_mods). *)
Theorem o2_deploy_entry_data_layout_mods:
  fin IN asmOptimizer$accepted_finalizers /\
  unit_labels_wf u /\ unit_data_refs_ok u /\ unit_data_label_refs u = [] /\
  codegen$codegen_assembly rpolicy u = SOME prog /\ fin rpolicy prog = SOME prog' /\
  e2eDeployModsDefs$deploy_state_rel_mods mods exps (symbolResolve$assemble prog') am tx es /\
  (!ds. MEM ds u.cu_data_segment ==>
        FLOOKUP lo ds.ds_label =
        FLOOKUP (SND (symbolResolve$compute_label_offsets prog')) ds.ds_label) ==>
  unit_data_layout u
    (e2eEntry$entry_venom_state prog' cplan es with
       <| vs_labels := n2w o_f lo;
          vs_alloca_next := imm_len_mods mods |>)
Proof
  cheat
QED

(* ===== 12. The code layout at the entry ===== *)

(* opt_entry_code_layout_valid_own_mods at any label map lo that gives
   "code_end" the final program's offset, with no shape premise: the assembly
   checks and data discipline ask none. *)
Triviality finalized_code_end:
  fin IN asmOptimizer$accepted_finalizers /\ codegen$codegen_assembly rp u = SOME p /\
  fin rp p = SOME q ==>
  FLOOKUP (SND (symbolResolve$compute_label_offsets q)) "code_end" = SOME (LENGTH (symbolResolve$assemble q)) /\
  LENGTH (symbolResolve$assemble q) < 65536
Proof
  strip_tac >> drule_then strip_assume_tac o2FinalDataLabelResolveTheory.codegen_assembly_checks >>
  drule_then strip_assume_tac codegenAsmStaticWfTheory.codegen_assembly_data_discipline >>
  `asmWf$asm_encoding_wf p /\ asmWf$asm_encoding_wf q` by
    metis_tac[o2FinalDataLabelResolveTheory.asm_checks_static_wf_tbl,
      asmOptO2OutputTheory.accepted_finalizer_assembly_facts, asmSymTableTheory.asm_static_wf_tbl_def] >>
  `LENGTH (symbolResolve$assemble q) < 65536` by
    (drule_all asmOptO2OutputTheory.accepted_finalizer_size_le >>
     fs[ctorDeployInitcodeAsmTheory.deploy_encoding_total_length, codegenTheory.asm_symbols_ok_def] >> decide_tac) >>
  `?head. q = head ++ [asmIR$AsmDataHeader "code_end"]` by
    (Cases_on `fin = K SOME` >- gvs[APPEND_ASSOC] >>
     `fin = asmOptimizer$asm_opt_finalizer` by fs[asmOptimizerTheory.accepted_finalizers_def] >>
     metis_tac[asmOptO2OutputTheory.asm_opt_finalizer_end_offset_o2, APPEND_ASSOC]) >>
  drule_all immutableCodeLayoutTheory.immutable_code_end_length >> simp[]
QED

(* The label premise of o2_call_entry_code_layout_valid_mods and
   o2_deploy_entry_code_layout_valid_mods at the entry's label map.  Givers:
   asm_symbols_ok_distinct, by which "code_end", a data header of prog, is no
   code label of it, and lo_reloc_def, which gives such a label the final
   program's offset. *)
Theorem lo_reloc_code_end:
  fin IN asmOptimizer$accepted_finalizers /\
  codegen$codegen_assembly rpolicy u = SOME prog /\
  fin rpolicy prog = SOME prog' ==>
  FLOOKUP (fnPlanPlaceRevertPostamble$lo_reloc prog prog') "code_end" =
    FLOOKUP (SND (symbolResolve$compute_label_offsets prog')) "code_end"
Proof
  strip_tac >> drule_then strip_assume_tac o2FinalDataLabelResolveTheory.codegen_assembly_checks >>
  `MEM (asmIR$AsmDataHeader "code_end") prog` by simp[MEM_APPEND] >>
  `~MEM (asmIR$AsmLabel "code_end") prog` by
    metis_tac[codegenTheory.asm_symbols_ok_distinct, codegenAsmStaticWfTheory.distinct_symbols_code_data_disjoint] >>
  gvs[fnPlanPlaceRevertPostambleTheory.lo_reloc_def, finite_mapTheory.FLOOKUP_FUNION, finite_mapTheory.FLOOKUP_DRESTRICT]
QED

Theorem o2_call_entry_code_layout_valid_mods:
  fin IN asmOptimizer$accepted_finalizers /\
  codegen$codegen_assembly rpolicy u = SOME prog /\
  fin rpolicy prog = SOME prog' /\
  e2eModsDefs$call_state_rel_mods mods exps (symbolResolve$assemble prog') am tx es /\
  FLOOKUP lo "code_end" =
    FLOOKUP (SND (symbolResolve$compute_label_offsets prog')) "code_end" ==>
  code_layout_valid
    (e2eEntry$entry_venom_state prog' cplan es with
       vs_labels := n2w o_f lo)
Proof
  strip_tac >> drule_all finalized_code_end >> strip_tac >>
  fs[e2eModsDefsTheory.call_state_rel_mods_def, e2eModsLayoutDefsTheory.installed_code_rel_mods_def] >>
  simp[lowerDloadDefsTheory.code_layout_valid_def, e2eEntryTheory.entry_venom_state_frame_fields,
       finite_mapTheory.FLOOKUP_o_f, rich_listTheory.DROP_LENGTH_APPEND, wordsTheory.dimword_def,
       fcpLib.INDEX_CONV ``dimindex(:256)``] >>
  qpat_x_assum `LENGTH ctxt.msgParams.code <= 24576` mp_tac >> asm_rewrite_tac[LENGTH_APPEND] >> decide_tac
QED

(* deploy_entry_code_layout_mods at any such label map.  The bound on the
   constructor's arguments is that theorem's own hypothesis
   (constructor_args_size_bounded_mods); its bound on the code follows from
   the finalizer's checks. *)
Theorem o2_deploy_entry_code_layout_valid_mods:
  fin IN asmOptimizer$accepted_finalizers /\
  codegen$codegen_assembly rpolicy u = SOME prog /\
  fin rpolicy prog = SOME prog' /\
  e2eDeployModsDefs$deploy_state_rel_mods mods exps (symbolResolve$assemble prog') am tx es /\
  (!bs. e2eDeployModsDefs$constructor_args_encode_mods mods tx bs ==> LENGTH bs < 2 ** 128) /\
  FLOOKUP lo "code_end" =
    FLOOKUP (SND (symbolResolve$compute_label_offsets prog')) "code_end" ==>
  code_layout_valid
    (e2eEntry$entry_venom_state prog' cplan es with
       <| vs_labels := n2w o_f lo;
          vs_alloca_next := imm_len_mods mods |>)
Proof
  strip_tac >> drule_all finalized_code_end >> strip_tac >>
  fs[e2eDeployModsDefsTheory.deploy_state_rel_mods_def] >>
  `LENGTH args_bytes < 2 ** 128` by (simp[] >> metis_tac[]) >>
  simp[lowerDloadDefsTheory.code_layout_valid_def, e2eEntryTheory.entry_venom_state_frame_fields,
       finite_mapTheory.FLOOKUP_o_f, rich_listTheory.DROP_LENGTH_APPEND, wordsTheory.dimword_def,
       fcpLib.INDEX_CONV ``dimindex(:256)``] >>
  qpat_assum `LENGTH args_bytes < 2 ** 128` (mp_tac o REWRITE_RULE [EVAL ``2 ** 128 : num``]) >>
  decide_tac
QED

(* ===== 14. The prune between the pre-walk and the walk ===== *)

(* o1_prune_sim with the shape replaced by two facts of the reachable part,
   which is the pruned context.  The inliner's whole output can keep an INVOKE
   of a removed function in a dead caller
   (inliner_retains_dead_caller_with_removed_target). *)
Theorem o2_prune_sim:
  fcg = fcg_analyze unit.cu_context /\
  ctx_wf (reachable_ctx unit.cu_context) /\
  wf_invoke_targets (reachable_ctx unit.cu_context) /\
  unit.cu_context.ctx_entry = SOME entry /\
  (!fn inst s. M unit.cu_context fn inst s ==>
               M (prune_unit_fcg_unreachable unit fcg).cu_context fn inst s) ==>
  (!fuel vs. run_context fuel unit.cu_context vs =
             run_context fuel (prune_unit_fcg_unreachable unit fcg).cu_context vs) /\
  !vs. mem_inv M unit.cu_context vs ==>
       mem_inv M (prune_unit_fcg_unreachable unit fcg).cu_context vs
Proof
  strip_tac >>
  qabbrev_tac `pruned = (prune_unit_fcg_unreachable unit fcg).cu_context` >>
  `pruned = reachable_ctx unit.cu_context` by
    simp[Abbr `pruned`, prune_unit_fcg_unreachable_def, reachable_ctx_def] >>
  `pruned.ctx_entry = SOME entry` by
    simp[Abbr `pruned`, prune_unit_fcg_unreachable_fields] >>
  `!name. MEM name (ctx_fn_names pruned) ==> fcg_is_reachable fcg name` by
    (simp[Abbr `pruned`, ctx_fn_names_def, MEM_MAP,
          reachable_ctx_def, MEM_FILTER] >> metis_tac[]) >>
  `fcg_is_reachable fcg entry` by
    metis_tac[ctx_wf_def, ctx_has_entry_def, optionTheory.SOME_11] >>
  `ctx_agree (fcg_is_reachable fcg) unit.cu_context pruned` by
    (PURE_REWRITE_TAC[ctx_agree_def] >> gen_tac >> strip_tac >> conj_tac
     >- simp[Abbr `pruned`, lookup_function_prune_fcg_reachable] >>
     rpt strip_tac >>
     `lookup_function name pruned.ctx_functions = SOME fn` by
       simp[Abbr `pruned`, lookup_function_prune_fcg_reachable] >>
     `MEM fn pruned.ctx_functions` by metis_tac[lookup_function_MEM] >>
     PURE_REWRITE_TAC[fn_calls_within_def, EVERY_MEM, inst_calls_within_def] >>
     rpt strip_tac >>
     `wf_invoke_targets pruned` by metis_tac[] >>
     fs[wf_invoke_targets_def] >>
     first_x_assum drule_all >> strip_tac >>
     gvs[decode_invoke_def] >> metis_tac[]) >>
  conj_tac
  >- (rpt gen_tac >> irule run_context_ctx_agree >> simp[] >>
      qexists_tac `fcg_is_reachable fcg` >> gvs[]) >>
  rpt strip_tac >> irule mem_inv_ctx_agree >> simp[] >>
  qexistsl_tac [`fcg_is_reachable fcg`, `unit.cu_context`] >> gvs[]
QED
