(*
 * Scratch: the run stages outside the walk's fold.  The
 * first SimplifyCFG and the prune before position 1, and positions 57 and 58
 * after FmpPrune.  Positions 59 and 60 are one text, o2_dft_cfg_norm_exit
 * (o2CodeEndTransport).  o2_tail_fold joins the four passes 56 to 59.
 *
 * The output row of 57 and 58 is o1_lowered_inv, which the O2 driver
 * statement concludes at the final context.  Each stage carries it from its
 * own input; o2_lowered_inv_56 (o2LoweredRowScratch) states it at form 56,
 * under the spill-gap condition.
 *)
Theory o2TailStagesScratch
Ancestors
  o2FnRowCheck o2MiddleStretchDefs o2PassContract o1PassContract o2DataLayout o2DataLabelRefs
  functionInlinerContract unitTransformDefs unitShapeDefs ptrDiscipline
  fcgDefs cfgNormDefs gasEventPadding gasEvents venomPassSchedule o1SimplifyCfgGasEvents
  venomPipelineRunner venomExecSemantics compileUnit irSupply o1ContractCfgNorm
  venomWf venomInst venomState stackPlanGen list
  o2RuTailLeavesScratch o2CodeEndTransport o2PrefixStageFold unitMemInv staticAbortDefs dftRunRel contextRawReachable
  dftContractGas dftAbortOrder dftDefs o1ComposeSupport o1PassLift
  createHaltRun venomPassDispatcher passSimulationDefs o1ContractSue o1CtxShapeProps
  singleUseExpansionSupplySim singleUseExpansionDefs
  o1StaticPipelineCorrect[qualified,ignore_grammar]
  requestCutTraceRoute[qualified,ignore_grammar]
  ctxLookupAgree ctxLookupAgreeHelpers fcgPruning

fun entry vs lbl =
  ``^vs with <|vs_prev_bb := NONE; vs_current_bb := ^lbl; vs_inst_idx := 0|>``;

(* A revert of C from vs is a revert of C' from w at fuel f, with the same
   payload. *)
fun revert_in f C C' w = ``
  !fuel u. run_context fuel ^C vs = Abort Revert_abort u ==>
    ?u'. run_context (^f fuel) ^C' ^w = Abort Revert_abort u' /\
         u'.vs_returndata = u.vs_returndata``;

(* For every fuel, the entry events of C' from w extend those of C from vs
   with the deleted ones taken out. *)
fun prefix_in del C C' w = ``
  !name fn fn' lbl lbl' fuel.
    ^C.ctx_entry = SOME name /\
    lookup_function name ^C.ctx_functions = SOME fn /\
    fn_entry_label fn = SOME lbl /\
    lookup_function name ^C'.ctx_functions = SOME fn' /\
    fn_entry_label fn' = SOME lbl' ==>
    ?fuel' extra.
      gas_events_blocks fuel' ^C' fn' ^(entry w ``lbl':string``) =
      FILTER (\e. ~^del e)
        (gas_events_blocks fuel ^C fn ^(entry ``vs:venom_state`` ``lbl:string``)) ++
      extra``;

(* ===== Before the walk ===== *)

(* The first SimplifyCFG, on the lowered unit.  Its input is O1-shaped, not
   assumed O2-shaped: o1_source_unit_ok (the lowering's landed shape facts)
   gives o1_ctx_shape.  No PHI and definite assignment: o2_lowered_src_code.
   Reads simplify_cfg_stage_sim_fuel, simplify_cfg_stage_revert_payload,
   simplify_cfg_stage_gas_prefix and simplify_cfg_stage_pre_walk, all landed. *)
Theorem pre_walk_scfg_stage:
  run_pipeline_stage rpolicy (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
    unit s = SOME (unit', s') /\
  unit.cu_context = C /\ unit'.cu_context = C' /\
  o1_ctx_shape C /\ ALL_DISTINCT (unit_label_namespace unit) /\
  ir_supply_inst_ok s /\
  EVERY (\fn. fn_defs_reach_uses fn /\
              EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn))
    C.ctx_functions /\
  dead_wf D /\ o1_run_state_ok vs ==>
  ctx_sim_fuel I D C C' vs vs /\
  ^(revert_in ``I:num -> num`` ``C:venom_context`` ``C':venom_context`` ``vs:venom_state``) /\
  ^(prefix_in ``(\e:string # num. F)`` ``C:venom_context`` ``C':venom_context`` ``vs:venom_state``) /\
  (o1_src_inv D C vs ==> o1_walk_src_inv D C' vs)
Proof
  strip_tac >>
  `ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) any_view C C'` by
    (mp_tac (Q.INST [`rp` |-> `rpolicy`,
                     `pass` |-> `CFP_Simple VP_SimplifyCFG`,
                     `u` |-> `unit`, `u'` |-> `unit'`] mapped_pass_stage) >>
     fs[run_pipeline_stage_def,
        CONJUNCT1 o1ContractSimplifyCfgTheory.o1_contract_simplify_cfg_pre_walk]) >>
  `EVERY simplify_cfg_fn_ok C.ctx_functions` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     irule o1ContractSimplifyCfgTheory.simplify_cfg_fn_ok_no_phi >>
     fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
     rpt strip_tac >> res_tac) >>
  rpt conj_tac
  >- (mp_tac (Q.INST [`view` |-> `any_view`]
        o1ContractSimplifyCfgTheory.simplify_cfg_stage_sim_fuel) >> simp[])
  >- (rpt strip_tac >>
      mp_tac (Q.INST [`view` |-> `any_view`, `s` |-> `u`]
        o1ContractSimplifyCfgTheory.simplify_cfg_stage_revert_payload) >>
      fs[o1_run_state_ok_def])
  >- (rpt gen_tac >> strip_tac >>
      mp_tac (Q.SPECL [`rpolicy`, `any_view`, `C`, `C'`, `vs`, `name`, `fn`, `lbl`]
        simplify_cfg_stage_gas_prefix) >> simp[] >>
      disch_then (qspec_then `fuel` (qx_choose_then `target_fuel`
        (qx_choose_then `extra` strip_assume_tac))) >>
      qexistsl_tac [`target_fuel`, `extra`] >> fs[]) >>
  strip_tac >>
  mp_tac (Q.SPECL [`C`, `C'`, `vs`]
    (REWRITE_RULE [o1_stage_contract_def]
      (Q.SPEC `any_view` o1ContractSimplifyCfgTheory.simplify_cfg_stage_pre_walk))) >>
  simp[no_pre_def, o1_pre_walk_inv_def]
QED

(* The prune, on the inliner's output.  The two well-formedness facts are
   asked of the reachable part only: a function left dead by the inliner can
   call a removed one.  Supplier: o2_inliner_output_reachable_wf.  The source
   invariant's carry is o1_src_inv_prune_wf. *)
Theorem pre_walk_prune_stage:
  C' = (prune_unit_fcg_unreachable unit (fcg_analyze unit.cu_context)).cu_context /\
  unit.cu_context = C /\
  ctx_wf (reachable_ctx C) /\ wf_invoke_targets (reachable_ctx C) ==>
  (!fuel vs. run_context fuel C' vs = run_context fuel C vs) /\
  !name fn lbl fuel vs.
    C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
    fn_entry_label fn = SOME lbl ==>
    C'.ctx_entry = SOME name /\ lookup_function name C'.ctx_functions = SOME fn /\
    gas_events_blocks fuel C' fn ^(entry ``vs:venom_state`` ``lbl:string``) =
    gas_events_blocks fuel C fn ^(entry ``vs:venom_state`` ``lbl:string``)
Proof
  strip_tac >>
  `C' = reachable_ctx C` by
    fs[prune_unit_fcg_unreachable_def, reachable_ctx_def] >>
  `ctx_wf C' /\ wf_invoke_targets C'` by metis_tac[] >>
  `C'.ctx_entry = C.ctx_entry` by
    metis_tac[prune_unit_fcg_unreachable_fields] >>
  `ctx_fn_names C' = FILTER (\nm. fcg_is_reachable (fcg_analyze C) nm)
      (ctx_fn_names C)` by
    (simp[ctx_fn_names_def] >> metis_tac[prune_fcg_unreachable_names]) >>
  `!name. C.ctx_entry = SOME name ==> fcg_is_reachable (fcg_analyze C) name` by
    (rpt strip_tac >> qpat_assum `ctx_wf C'` mp_tac >>
     fs[ctx_wf_def, ctx_has_entry_def, MEM_FILTER]) >>
  `ctx_agree (fcg_is_reachable (fcg_analyze C)) C C'` by
    metis_tac[prune_unit_ctx_agree_reachable_wf] >>
  conj_tac
  >- (rpt strip_tac >> metis_tac[run_context_ctx_agree]) >>
  rpt gen_tac >> strip_tac >>
  `fcg_is_reachable (fcg_analyze C) name` by metis_tac[] >>
  `lookup_function name C'.ctx_functions = SOME fn` by
    metis_tac[lookup_function_prune_fcg_reachable] >>
  `fn.fn_name = name` by metis_tac[lookup_function_selected_name] >>
  `fn_calls_within (fcg_is_reachable (fcg_analyze C)) fn` by
    metis_tac[ctx_agree_selected_calls] >>
  asm_simp_tac bool_ss [] >>
  metis_tac[CONJUNCT2 (CONJUNCT2 gas_events_defs_ctx_agree)]
QED

(* ===== After FmpPrune ===== *)

(* A GAS event of C whose instruction C' no longer has. *)
val removed = ``\e. ~?fn i. MEM fn C'.ctx_functions /\ fn.fn_name = FST e /\
                            MEM i (fn_insts fn) /\ i.inst_id = SND e``;

(* Position 57, input row 56, with no DJMP, as o2_dft_cfg_norm_exit asks at 58
   and 59.  Giver at 56 and at 57: o2_walk_stages_idle_fwd (o2IdleFwdDriver),
   whose row conjunct is o2_fn_row_no_djmp k at every k up to the last.  RemoveUnused deletes GAS instructions, so C'
   runs from w, whose readings are vs's with the deleted ones taken out.
   Reads ru_keep_sim_padding and ru_keep_event_prefix, landed at this shape
   for the variant that keeps ALLOCA; row 56 has none.  The memory row asks
   the labels bound: an unbound label in a deleted instruction stops only
   C's run, and C' then visits what C does not. *)
Theorem ru_tail_stage:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_no_djmp 56) C.ctx_functions /\
  dead_wf D /\ o1_run_state_ok vs /\ gas_variant vs w /\
  (!name fn lbl fuel.
     C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
     fn_entry_label fn = SOME lbl ==>
     gas_event_pad ^removed
       (gas_events_blocks fuel C fn ^(entry ``vs:venom_state`` ``lbl:string``))
       vs.vs_gas_readings w.vs_gas_readings) ==>
  ctx_sim_fuel I D C C' vs w /\
  ^(revert_in ``I:num -> num`` ``C:venom_context`` ``C':venom_context`` ``w:venom_state``) /\
  (ctx_labels_bound C vs.vs_labels /\ o1_lowered_inv C vs ==> o1_lowered_inv C' w)
Proof
  strip_tac >> drule_all ru_tail_sim_revert >> strip_tac >> simp[] >>
  metis_tac[ru_tail_lowered_inv]
QED

(* Position 58, input row 57, no DJMP as at 56.  The O1 stage's facts at the O2 shape. *)
Theorem sue_tail_stage:
  ctx_pass_stage rpolicy (CFP_Simple VP_SingleUseExpansion) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_no_djmp 57) C.ctx_functions /\
  dead_wf D /\ o1_run_state_ok vs ==>
  ctx_sim_fuel I D C C' vs vs /\
  ^(revert_in ``I:num -> num`` ``C:venom_context`` ``C':venom_context`` ``vs:venom_state``) /\
  (o1_lowered_inv C vs ==> o1_lowered_inv C' vs)
Proof
  strip_tac >> drule sue_stage_functions >> strip_tac >>
  `!fn. MEM fn C.ctx_functions ==>
     wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\
     EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn)` by
    (fs[o1_ctx_shape_at_def, EVERY_MEM, o1_fn_shape_at_def,
        o2_fn_row_no_djmp_def, o2_fn_row_def] >> metis_tac[]) >>
  `LIST_REL (fn_bisim_fuel I) C.ctx_functions C'.ctx_functions` by
    (gvs[LIST_REL_EL_EQN] >> rpt strip_tac >> qpat_assum `!n. _ ==> ?t t'. _` drule >> strip_tac >>
     `MEM (EL n C.ctx_functions) C.ctx_functions` by simp[EL_MEM] >>
     irule sue_expand_function_supply_fn_bisim_fuel >> metis_tac[]) >>
  `!fuel v t. run_context fuel C vs <> IntRet v t` by metis_tac[o1_ctx_shape_no_intret_at] >>
  fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  conj_tac >- (rw[ctx_sim_fuel_def] >>
    mp_tac (Q.INST [`fm` |-> `I`] fn_bisim_fuel_run_context) >> simp[lift_fuel_I]) >>
  conj_tac >-
    (rpt strip_tac >>
     mp_tac (Q.INST [`fm` |-> `I`, `fuel` |-> `fuel`, `C` |-> `C`, `C'` |-> `C'`,
       `vs` |-> `vs`] fn_bisim_fuel_run_context_frame) >>
     simp[lift_fuel_I, terminates_def, frame_result_rel_revert_payload]) >>
  drule sue_stage_max_live_eom >> simp[o1_lowered_inv_def] >> strip_tac >> strip_tac >>
  `ctx_bisim C C'` by
    (irule fn_bisim_ctx_bisim >> gvs[LIST_REL_EL_EQN] >> rpt strip_tac >>
     qpat_assum `!n. _ ==> ?t t'. _` drule >> strip_tac >>
     `MEM (EL n C.ctx_functions) C.ctx_functions` by simp[EL_MEM] >>
     irule sue_expand_function_supply_fn_bisim >> metis_tac[]) >>
  qexists_tac `eom` >> simp[] >> irule frame_sim_rf_mem_inv >>
  simp[mem_corr_closed_rf_lowered_mem_fact] >> qexists_tac `C` >> simp[] >>
  gvs[LIST_REL_EL_EQN] >> rpt strip_tac >>
  qpat_assum `!n. _ ==> ?t t'. _` drule >> strip_tac >>
  drule sue_expand_function_supply_identity >> strip_tac >> simp[] >>
  `MEM (EL n C.ctx_functions) C.ctx_functions` by simp[EL_MEM] >>
  metis_tac[sue_expand_function_supply_frame_sim, sue_expand_function_supply_frame_sim_rf]
QED

(* The static end across position 60's step, no premise beyond it: every
   fn_eom by cfg_norm_function_supply_metadata, the reserved list by
   cfg_norm_stage_step_def, joined by collect_fn_eoms_rel. *)
Theorem cfg_norm_stage_step_max_live_eom:
  cfg_norm_stage_step unit relss ctx ==>
  max_live_eom ctx = max_live_eom unit.cu_context
Proof
  cheat
QED

(* ===== The tail in one ===== *)

(* What cfg_norm_create_exempt_join concludes, at the walk's output: the static
   arm and the trace arm, for a CREATE of too large a size reached at DFT's
   input on some readings. *)
val (static_arm, trace_arm) =
  requestCutTraceRouteTheory.cfg_norm_create_exempt_join
  |> concl |> strip_forall |> snd |> dest_imp |> snd
  |> subst [``C9:venom_context`` |-> ``stage (LENGTH o2_fn_passes) : venom_context``,
            ``X:bool`` |->
            ``?gs f j u.
                raw_reachable (vs_out with vs_gas_readings := gs)
                  (stage (LENGTH o2_fn_passes - 2)) f j u /\
                MEM j.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok j u``]
  |> dest_disj;

Triviality tail_dft_rel:
  ctx_pass_stage rp (CFP_Simple VP_DFT) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_no_djmp 58) C.ctx_functions ==>
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions
Proof
  strip_tac >> drule ctx_pass_stage_dft >> strip_tac >> conj_tac >- first_assum ACCEPT_TAC >>
  `LIST_REL dft_fallible_order_kept C.ctx_functions C'.ctx_functions` by
    (fs[LIST_REL_EL_EQN, o1_ctx_shape_at_def, EVERY_EL, o1_fn_shape_at_def,
        o2_fn_row_no_djmp_def, o2_fn_row_def] >>
     rpt strip_tac >> gvs[] >> irule dft_fn_fallible_order_kept >> metis_tac[]) >>
  irule (Q.INST [`shape` |-> `ShapeO2`] dft_fn_rel_stage) >>
  fs[EVERY_MEM, o2_fn_row_no_djmp_def, o2_fn_row_def] >> metis_tac[]
QED

val tail_back =
  qpat_assum `ctx_sim_fuel I D (stage 56) (stage 58) w v`
    (fn th => match_mp_tac (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
      o1StaticPipelineCorrectTheory.ctx_sim_fuel_exhalt_back) th)) >> simp[];

(* The passes 56 to 59, from the form 56 at w to the output at vs_out.  w is
   vs_out with other readings: DFT's rds, padded at the GAS instructions the
   RemoveUnused at 56 deletes.
   Citer: the memory arm of o2_run_venom_pipeline_some_fuel_idle_fwd
   (o2IdleFwdSomeFuel), at a non-static entry.  o2_gas_chain at this w gives
   the runs up to 56 and o2_lowered_inv_56 the row at 56.
   Reads ru_tail_stage, sue_tail_stage, o2_dft_cfg_norm_exit,
   o2_cfg_norm_create_exempt_join and, for the first two arms across
   CFGNormalization, o2_cfg_norm_function_supply_facts.
   Givers: the steps, shapes and rows are o2_walk_stages_idle_fwd's, the
   labels o2_stage_labels_bound's.  No clause speaks of the label pointer
   bound: that has its own route, o2_code_end_offset_ok_walk. *)
Theorem o2_tail_fold:
  (!k. 56 <= k /\ k < LENGTH o2_fn_passes ==>
       ctx_pass_stage rpolicy (EL k o2_fn_passes)
         (walk_view_at ShapeO2 o2_fn_row_no_djmp rpolicy (SUC k)
            (DROP (SUC k) o2_fn_passes)) (stage k) (stage (SUC k))) /\
  (!k. 56 <= k /\ k <= LENGTH o2_fn_passes ==>
       o1_ctx_shape_at ShapeO2 (stage k) /\
       EVERY (o2_fn_row_no_djmp k) (stage k).ctx_functions) /\
  ctx_labels_bound (stage 56) vs_out.vs_labels /\
  ctx_labels_bound (stage 58) vs_out.vs_labels /\
  o1_run_state_ok vs_out ==>
  max_live_eom (stage 56) = max_live_eom (stage (LENGTH o2_fn_passes)) /\
  ?w. gas_variant w vs_out /\
    !D. dead_wf D ==>
      ctx_sim_fuel (cfg_norm_fuel (stage (LENGTH o2_fn_passes))) D
        (stage 56) (stage (LENGTH o2_fn_passes)) w vs_out /\
      (!fuel u.
         run_context fuel (stage 56) w = Abort Revert_abort u ==>
         ?u'. run_context (cfg_norm_fuel (stage (LENGTH o2_fn_passes)) fuel)
                (stage (LENGTH o2_fn_passes)) vs_out = Abort Revert_abort u' /\
              u'.vs_returndata = u.vs_returndata) /\
      (o1_lowered_inv (stage 56) w ==>
       o1_lowered_inv (stage (LENGTH o2_fn_passes)) vs_out \/
       (^static_arm \/ ^trace_arm) /\
       !fuel. terminates (run_context fuel (stage 56) w) ==>
              ?u. run_context fuel (stage 56) w = Abort ExHalt_abort u)
Proof
  `LENGTH o2_fn_passes = 60` by EVAL_TAC >>
  simp[] >> strip_tac >>
  qpat_x_assum `!k. _ ==> ctx_pass_stage _ _ _ _ _`
    (fn th => map_every (fn i => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC i th)))
                        [`56`,`57`,`58`,`59`]) >>
  qpat_x_assum `!k. _ ==> _ /\ EVERY _ _`
    (fn th => map_every (fn i => map_every assume_tac
       (CONJUNCTS (SIMP_RULE (srw_ss()) [] (Q.SPEC i th)))) [`56`,`57`,`58`,`59`,`60`]) >>
  `EL 56 o2_fn_passes = CFP_Simple VP_RemoveUnusedVariables /\
   EL 57 o2_fn_passes = CFP_Simple VP_SingleUseExpansion /\
   EL 58 o2_fn_passes = CFP_Simple VP_DFT /\
   EL 59 o2_fn_passes = CFP_Simple VP_CFGNormalization` by EVAL_TAC >>
  fs[] >>
  `max_live_eom (stage 60) = max_live_eom (stage 59)` by
    (irule cfg_norm_stage_max_live_eom >> goal_assum (drule_at Any)) >>
  conj_tac >-
    (map_every (fn k => qpat_assum `ctx_pass_stage _ _ _ (stage ^k) _`
       (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] ctx_pass_stage_max_live_eom)))
       [``56``,``57``,``58``] >>
     simp[fn_pass_static_layout_effect_def, fn_pass_tag_def]) >>
  drule_all (Q.INST [`C` |-> `stage 58`] tail_dft_rel) >> strip_tac >>
  drule_all (Q.INST [`s` |-> `vs_out`, `shape` |-> `ShapeO2`] dft_ctx_gas_replay_witness_at) >>
  disch_then (qspec_then `vs_out` (qx_choose_then `orc` (qx_choose_then `rds` strip_assume_tac))) >>
  qabbrev_tac `v = vs_out with vs_gas_readings := rds` >>
  mp_tac (Q.INST [`X` |-> `stage 56`, `w` |-> `v`,
    `del` |-> `^(subst [``C':venom_context`` |-> ``stage 57:venom_context``] removed)`]
    o2_prefix_choose_readings) >>
  impl_tac >- simp[] >> disch_then (qx_choose_then `w` strip_assume_tac) >>
  `gas_variant v vs_out` by simp[gas_variant_def, Abbr `v`] >>
  `gas_variant w vs_out` by metis_tac[gas_variant_trans] >>
  `o1_run_state_ok v /\ o1_run_state_ok w` by metis_tac[gas_variant_run_state_ok] >>
  `w.vs_labels = vs_out.vs_labels` by
    (qpat_assum `gas_variant w vs_out` (mp_tac o REWRITE_RULE [gas_variant_def]) >>
     disch_then (mp_tac o AP_TERM ``\s:venom_state. s.vs_labels``) >> simp[]) >>
  qexists_tac `w` >> simp[] >> gen_tac >> disch_tac >>
  drule_all ru_tail_stage >> disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`vs` |-> `v`, `D` |-> `D`, `C` |-> `stage 57`, `C'` |-> `stage 58`,
    `view` |-> `walk_view_at ShapeO2 o2_fn_row_no_djmp rpolicy 58 (DROP 58 o2_fn_passes)`] sue_tail_stage) >>
  impl_tac >- asm_rewrite_tac[] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`orc` |-> `orc`, `rds` |-> `rds`, `C` |-> `stage 58`,
    `C'` |-> `stage 59`, `C''` |-> `stage 60`, `D` |-> `D`, `vs` |-> `vs_out`,
    `view` |-> `walk_view_at ShapeO2 o2_fn_row_no_djmp rpolicy 59 (DROP 59 o2_fn_passes)`,
    `view'` |-> `walk_view_at ShapeO2 o2_fn_row_no_djmp rpolicy 60 (DROP 60 o2_fn_passes)`]
    o2_dft_cfg_norm_exit) >>
  qpat_assum `Abbrev (v = _)`
    (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  impl_tac >- asm_rewrite_tac[] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `ctx_sim_fuel I D (stage 56) (stage 58) w v` by
    (`ctx_sim_fuel (I o I) D (stage 56) (stage 58) w v` suffices_by simp[combinTheory.I_o_ID] >>
     irule ctx_sim_fuel_trans >> metis_tac[]) >>
  conj_tac
  >- (`ctx_sim_fuel (cfg_norm_fuel (stage 60) o I) D (stage 56) (stage 60) w vs_out`
      suffices_by simp[combinTheory.I_o_ID] >> irule ctx_sim_fuel_trans >> metis_tac[]) >>
  conj_tac >-
    (rpt strip_tac >> fs[] >>
     map_every (fn k => qpat_x_assum `!fuel u. run_context fuel (stage ^k) _ = Abort Revert_abort u ==> _`
       (fn th => drule th >> strip_tac)) [``56``,``57``,``58``] >> metis_tac[]) >>
  strip_tac >>
  `o1_lowered_inv (stage 58) v` by metis_tac[] >>
  qpat_assum `o1_run_state_ok vs_out` (map_every assume_tac o CONJUNCTS o REWRITE_RULE [o1_run_state_ok_def,o1_initial_state_ok_def]) >>
  qpat_x_assum `o1_lowered_inv (stage 58) v ==> _` mp_tac >> impl_tac >- simp[] >>
  disch_then (DISJ_CASES_THEN2 mp_tac mp_tac)
  >- (disch_then (DISJ_CASES_THEN2 mp_tac strip_assume_tac)
      >- (simp[o1_lowered_inv_def] >>
          strip_tac >> disj1_tac >> qexists_tac `eom` >> simp[] >>
          irule o2_cfg_norm_stage_mem_inv >> metis_tac[mem_corr_closed_rf_lowered_mem_fact]) >>
      disj2_tac >> conj_tac
      >- (disj1_tac >> qexists_tac `eom` >> simp[] >>
          irule o2_cfg_norm_stage_mem_inv_lowered_abort >> metis_tac[]) >>
      tail_back) >>
  strip_tac >> disj2_tac >> reverse conj_tac
  >- (tail_back >> gen_tac >> disch_tac >> first_x_assum drule >> metis_tac[]) >>
  qabbrev_tac `X = ?gs f j u.
    raw_reachable (vs_out with vs_gas_readings := gs) (stage 58) f j u /\
    MEM j.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok j u` >>
  qpat_assum `ctx_pass_stage _ _ _ (stage 59) _` (fn th =>
    mp_tac (SPECL [``X:bool``,``vs_out:venom_state``,``eom:num``,
      ``stage 60:venom_context``,``stage 59:venom_context``,List.nth (snd (strip_comb (concl th)),2),
      List.hd (snd (strip_comb (concl th)))] o2_cfg_norm_create_exempt_join)) >>
  impl_tac >-
    (simp[] >>
     qpat_x_assum `mem_inv _ (stage 59) vs_out`
       (map_every assume_tac o CONJUNCTS o BETA_RULE o REWRITE_RULE [mem_inv_raw_reachable]) >>
     PURE_REWRITE_TAC [mem_inv_raw_reachable] >> BETA_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >>
     rpt gen_tac >> strip_tac >>
     qpat_assum `!fn inst s. raw_reachable _ _ _ _ _ ==> _` (qspecl_then [`fn`,`inst`,`s`] mp_tac) >> impl_tac >- simp[] >> strip_tac
     >- (DISJ1_TAC >> irule create_halt_exempt_mono >> conj_tac
         >- (`MEM fn (stage 59).ctx_functions` by metis_tac[raw_reachable_members] >>
             `fn_inst_wf fn` by
               (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
             fs[fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
         qpat_assum `create_halt_exempt _ fn s`
           (EXISTS_TAC o hd o snd o strip_comb o concl) >>
         simp[] >> rpt gen_tac >> strip_tac >> simp[] >>
         DISJ1_TAC >> simp[Abbr `X`, Abbr `v`] >>
         qexists_tac `rds` >> metis_tac[]) >>
     simp[]) >>
  simp[Abbr `X`]
QED
