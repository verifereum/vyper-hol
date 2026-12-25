(*
 * Scratch statements: how the bound on label pointers read by CODECOPY,
 * code_end_offset_ok_at ShapeO2, gets from the lowered unit to the output.
 *
 * The bound is born at LowerDload and carried along the walk's stages.
 * Positions count from 0, as in EL k o2_fn_passes.  The walk is taken from a
 * non-static entry; a static entry gets the result from its shadow.  The
 * static half's start at 0 is o2_walk_input_no_label_pointer (o2SeedRowsScratch).
 *
 * Owed by name, not typed: o2_stretch_copy_pull_back, the one step from stage
 * 37 to stage 56 that at_entries asks for.
 *)
Theory o2CodeEndTransport
Ancestors
  contextRawReachable codegenO2Vars codegenSymO2Rel codegenSymOwnRel codegenSymRel
  staticShadowReachable staticShadowDefs dftGasOracleDefs dftRunRel gasCount
  o2RunAssignElim o2FnRowCheck o2PassContract o1PassContract o2PtrRow
  o2UnitShapeDefs unitTransformDefs unitMemInv memSafeRun ptrDiscipline
  gasEventPadding gasEvents
  o2PtrRunDriver lowerDloadDefs fcgDefs venomPassSchedule venomWf passSimulationDefs
  venomExecSemantics venomInst venomState list words finite_map
  o2ScheduleSupplyScratch o2DataLabelRefs o2PtrRowBase o2DseStale loadElimSites
  mem2varDefs dftGasAheadDefs createHaltDefs staticAbortDefs stackPlanGen o1ContractCfgNorm
  o1PassLift cfgNormDefs irSupply cfgWf o2PassContract o2UnitShapeDefs
  dftWaveStaticGasContract[qualified,ignore_grammar]
  requestCutTraceRoute[qualified,ignore_grammar]

(* ===== The relation and the one walk lemma ===== *)

(* Every CODECOPY the target reaches with a pointer source comes from one the
   source reaches, with the same pointer value and the same label address. *)
Definition copy_pull_back_def:
  copy_pull_back C vs C' vs' <=>
    !fn' i' t dst' x' sz' l z'.
      raw_reachable vs' C' fn' i' t /\ i'.inst_opcode = CODECOPY /\
      i'.inst_operands = [dst'; Var x'; sz'] /\ data_ptr_var fn' l z' x' ==>
      ?fn i s dst x sz z.
        raw_reachable vs C fn i s /\ i.inst_opcode = CODECOPY /\
        i.inst_operands = [dst; Var x; sz] /\ data_ptr_var fn l z x /\
        eval_operand (Var x) s = eval_operand (Var x') t /\
        FLOOKUP s.vs_labels l = FLOOKUP t.vs_labels l
End

Theorem o2_code_end_walk:
  m <= n /\
  (!k. m <= k /\ k < n ==>
       copy_pull_back (stage k) (w k) (stage (SUC k)) (w (SUC k))) /\
  code_end_offset_ok_at ShapeO2 (raw_reachable (w m)) (stage m) ==>
  code_end_offset_ok_at ShapeO2 (raw_reachable (w n)) (stage n)
Proof
  cheat
QED

(* ===== A step from a run stage's pair relation ===== *)

(* What a pass owes of its pair relation B: at a reached source point paired
   with a CODECOPY whose source is a pointer, the source point is such a
   CODECOPY too, with the same pointer value and the same label address. *)
Definition copy_pointer_kept_def:
  copy_pointer_kept vs C B <=>
    !stk PG G tn fn i s stk' PG' G' tn' fn' i' t dst' x' sz' l z'.
      frame_reachable F vs C stk PG G tn fn i s /\
      B stk PG G tn fn i s stk' PG' G' tn' fn' i' t /\
      i'.inst_opcode = CODECOPY /\ i'.inst_operands = [dst'; Var x'; sz'] /\
      data_ptr_var fn' l z' x' ==>
      ?dst x sz z.
        i.inst_opcode = CODECOPY /\ i.inst_operands = [dst; Var x; sz] /\
        data_ptr_var fn l z x /\
        eval_operand (Var x) s = eval_operand (Var x') t /\
        FLOOKUP s.vs_labels l = FLOOKUP t.vs_labels l
End

(* pulls_back's second arm is for a target at a decode stop, which
   frame_reachable_while_not_decode_stop excludes by the opcode. *)
Theorem copy_pull_back_from_pair:
  EVERY wf_function C.ctx_functions /\
  pulls_back F vs vs' C C' B /\ copy_pointer_kept vs C B ==>
  copy_pull_back C vs C' vs'
Proof
  cheat
QED

(* ===== The static half: who may use a pointer ===== *)

(* Before LowerDload no variable holds a label pointer.  The two copy
   forwarding passes, 23 and 24, are held. *)
Theorem o2_no_label_pointer_step:
  k < 26 /\ k <> 23 /\ k <> 24 /\
  ctx_pass_stage rpolicy (EL k o2_fn_passes)
    (walk_view_at ShapeO2 o2_fn_row_no_djmp rpolicy (SUC k)
       (DROP (SUC k) o2_fn_passes)) C C' /\
  o1_ctx_shape_at ShapeO2 C /\ o1_ctx_shape_at ShapeO2 C' /\
  EVERY (o2_fn_row_no_djmp k) C.ctx_functions /\
  EVERY (o2_fn_row_no_djmp (SUC k)) C'.ctx_functions /\
  label_flow_own_ok_at ShapeO2 C /\
  (!fn l z x. MEM fn C.ctx_functions ==> ~data_ptr_var fn l z x) ==>
  label_flow_own_ok_at ShapeO2 C' /\
  (!fn l z x. MEM fn C'.ctx_functions ==> ~data_ptr_var fn l z x)
Proof
  cheat
QED

(* From LowerDload's output to the end of the walk, but for MakeSSA at 38.
   The output's label_flow_own_ok_at is also a premise of code generation at
   ShapeO2. *)
Theorem o2_label_flow_step:
  26 < k /\ k < LENGTH o2_fn_passes /\ k <> 38 /\
  ctx_pass_stage rpolicy (EL k o2_fn_passes)
    (walk_view_at ShapeO2 o2_fn_row_no_djmp rpolicy (SUC k)
       (DROP (SUC k) o2_fn_passes)) C C' /\
  o1_ctx_shape_at ShapeO2 C /\ o1_ctx_shape_at ShapeO2 C' /\
  EVERY (o2_fn_row_no_djmp k) C.ctx_functions /\
  EVERY (o2_fn_row_no_djmp (SUC k)) C'.ctx_functions /\
  label_flow_own_ok_at ShapeO2 C ==>
  label_flow_own_ok_at ShapeO2 C'
Proof
  cheat
QED

(* A variable that holds a label pointer has one defining instruction. *)
fun pointer_single_def X = ``
  !fn l z x i j.
    MEM fn (^X).ctx_functions /\ data_ptr_var fn l z x /\
    MEM i (fn_insts fn) /\ MEM j (fn_insts fn) /\
    MEM x i.inst_outputs /\ MEM x j.inst_outputs ==> i = j``;

(* MakeSSA at 38 inserts a PHI only for a variable with several definitions,
   and no PHI may read a label pointer.  Its input is not in SSA form, so the
   single definition is a premise here; o2_fmp_lowering_pointer_single_def
   supplies it. *)
Theorem o2_label_flow_make_ssa_step:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA)
    (walk_view_at ShapeO2 o2_fn_row_no_djmp rpolicy 39 (DROP 39 o2_fn_passes)) C C' /\
  o1_ctx_shape_at ShapeO2 C /\ o1_ctx_shape_at ShapeO2 C' /\
  EVERY (o2_fn_row_no_djmp 38) C.ctx_functions /\
  EVERY (o2_fn_row_no_djmp 39) C'.ctx_functions /\
  label_flow_own_ok_at ShapeO2 C /\
  ^(pointer_single_def ``C:venom_context``) ==>
  label_flow_own_ok_at ShapeO2 C'
Proof
  cheat
QED

(* FmpLowering's input is in SSA form (o2_fn_row at 37), and the only variable
   it defines more than once holds the free-memory pointer. *)
Theorem o2_fmp_lowering_pointer_single_def:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering)
    (walk_view_at ShapeO2 o2_fn_row_no_djmp rpolicy 38 (DROP 38 o2_fn_passes)) C C' /\
  o1_ctx_shape_at ShapeO2 C /\ o1_ctx_shape_at ShapeO2 C' /\
  EVERY (o2_fn_row_no_djmp 37) C.ctx_functions /\
  EVERY (o2_fn_row_no_djmp 38) C'.ctx_functions /\
  label_flow_own_ok_at ShapeO2 C ==>
  ^(pointer_single_def ``C':venom_context``)
Proof
  cheat
QED

(* ===== The birth, at LowerDload ===== *)

(* lower_dload_stage_code_end_static at ShapeO2, for a pointer to any label,
   with the static half in the conclusion. *)
Theorem o2_lower_dload_code_end:
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view C C' /\
  dead_wf D /\ o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  src_inv_of F o2_ptr_ok D C vs /\ callee_first names C.ctx_functions /\
  mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
    s.vs_code = v.vs_code /\ s.vs_data_section = v.vs_data_section) C vs /\
  LENGTH v.vs_data_section < dimword (:256) DIV 2 /\
  label_flow_own_ok_at ShapeO2 C /\
  (!fn l z x. MEM fn C.ctx_functions ==> ~data_ptr_var fn l z x) ==>
  label_flow_own_ok_at ShapeO2 C' /\
  code_end_offset_ok_at ShapeO2 (raw_reachable vs) C'
Proof
  cheat
QED

(* ===== The steps ===== *)

(* AssignElimination, at 31, 34, 51 and 53, by one text.  It asks for no
   source or static invariant: both need fn_fmp_signature = NONE, which
   FmpLowering ends at 37. *)
Theorem ae_copy_pull_back:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY wf_ssa C.ctx_functions /\
  o1_run_state_ok vs /\ label_flow_own_ok_at ShapeO2 C ==>
  copy_pull_back C vs C' vs
Proof
  cheat
QED

(* FmpLowering, at 37.  It changes the frame pointer of the entry state;
   RemoveUnused changes the entry too, where it deletes a GAS instruction and
   the reading list is padded.  The walk lemma lets the entry vary.  The
   premises are those of fmp_lowering_code_end_relocate_static, at ShapeO2 and
   at a non-static entry. *)
Theorem fmp_lowering_copy_pull_back:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering)
    (walk_view_at ShapeO2 o2_fn_row_no_djmp rpolicy 38 (DROP 38 o2_fn_passes)) C C' /\
  dead_wf D /\ o1_ctx_shape_at ShapeO2 C /\
  EVERY (o2_fn_row_no_djmp 37) C.ctx_functions /\
  callee_first names C.ctx_functions /\
  o1_run_state_ok w /\ v = w with <| vs_fmp := fmp; vs_initial_fmp := fmp |> /\
  o1_static_inv D C v /\
  (!g i bound.
     MEM g C'.ctx_functions /\ MEM i (fn_insts g) /\
     i.inst_opcode = INITIAL_FMP /\ i.inst_operands = [Lit bound] ==>
     initial_fmp_value (w2n w.vs_initial_fmp) (w2n bound) <= w2n fmp) /\
  fmp_variant_room (SOME fmp) C' w /\
  label_flow_own_ok_at ShapeO2 C ==>
  copy_pull_back C v C' w
Proof
  cheat
QED

(* ===== DFT and the last CFGNormalization, at 58 and 59 ===== *)

(* What both exit texts ask, orc and rds fixed.  Givers at the O2 index:
   - the two gas facts: dft_ctx_gas_replay_witness_at at ShapeO2, which gives
     orc and rds;
   - wf_ssa, no ALLOCA and the pseudo-instructions first at 58, wf_ssa at 59:
     the rows' own clauses.  dft_fn_fallible_order_kept and dft_fn_rel_stage
     take them; dft_stage_fn_rel_at asks o1_pre 7, whose clause on parameters
     no O2 row has at 58;
   - ctx_labels_bound at 58: o2_stage_labels_bound (o2StretchStageProducers);
   - o1_run_state_ok holds o1_initial_state_ok and code_layout_valid. *)
val dft_exit_hyps = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_DFT) view C C' /\
  ctx_pass_stage rpolicy (CFP_Simple VP_CFGNormalization) view' C' C'' /\
  o1_ctx_shape_at ShapeO2 C /\ o1_ctx_shape_at ShapeO2 C' /\
  EVERY (o2_fn_row_no_djmp 58) C.ctx_functions /\
  EVERY (o2_fn_row_no_djmp 59) C'.ctx_functions /\
  ctx_labels_bound C vs.vs_labels /\ o1_run_state_ok vs /\
  (!fuel. gas_res_rel (run_context fuel C (vs with vs_gas_readings := rds))
            (ev_context orc fuel C vs)) /\
  (!p d fn inst t. ev_reachable orc vs C p d fn inst t ==>
     ?ws. raw_reachable (vs with vs_gas_readings := rds) C fn inst
            (t with vs_gas_readings := ws))``;

(* The memory row of dft_ctx_replay_gas_wave_witness_at, word for word: the
   three arms at DFT's output C'. *)
val dft_memory_row =
  dftWaveStaticGasContractTheory.dft_ctx_replay_gas_wave_witness_at
  |> concl |> dest_imp |> snd |> strip_conj |> last
  |> subst [``vs':venom_state`` |-> ``vs:venom_state``];

(* The two stages in one: C runs on the readings rds, the output on vs's.
   The runs are compared at the output C'', the memory row is at C'.
   Suppliers: dft_ctx_replay_gas_wave_witness_at at ShapeO2, then the ShapeO2
   forms of cfg_norm_stage_bisim, cfg_norm_stage_run_fuel and
   cfg_norm_stage_revert_payload, which o2_cfg_norm_function_supply_facts
   gives. *)
Theorem o2_dft_cfg_norm_exit:
  ^dft_exit_hyps /\ dead_wf D /\
  (!fuel. gas_res_rel (run_context fuel C' vs) (ev_context orc fuel C' vs)) /\
  (!fn inst t. raw_reachable vs C' fn inst t ==>
     ?p d. ev_reachable orc vs C' p d fn inst
             (t with vs_gas_readings := vs.vs_gas_readings) /\
           gas_ahead_agree orc p d fn t) ==>
  ctx_sim_fuel (cfg_norm_fuel C'') D C C'' (vs with vs_gas_readings := rds) vs /\
  (!fuel u.
     run_context fuel C (vs with vs_gas_readings := rds) = Abort Revert_abort u ==>
     ?u'. run_context (cfg_norm_fuel C'' fuel) C'' vs = Abort Revert_abort u' /\
          u'.vs_returndata = u.vs_returndata) /\
  ^dft_memory_row
Proof
  cheat
QED

(* CFGNormalization on one function of the O2 shape: the premises of
   cfg_norm_function_supply_fn_bisim, cfg_norm_function_supply_fuel and the
   frame_sim texts beside them, with o2_label_positions_ok for
   label_positions_ok.  That predicate lets a DJMP through, so its absence is
   asked too.  Both are clauses of what holds at 59: o1_ctx_shape_at ShapeO2
   and o2_fn_row_no_djmp. *)
Theorem o2_cfg_norm_function_supply_facts:
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\ first_block_no_preds fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\
  EVERY (\inst. inst.inst_opcode <> DJMP) (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  cfg_norm_function_supply s fn = SOME (fn',rels,s') ==>
  fn_bisim fn fn' /\
  (!b. LENGTH fn'.fn_blocks <= b ==> fn_bisim_fuel (\n. 2 ** b * n) fn fn') /\
  !L C C'. ctx_bisim C C' ==>
    frame_sim L C C' fn fn' /\ frame_sim_rf L C C' fn fn' /\
    !P. frame_sim_rf_observation
          (\f st. in_static_abort_prefix f st \/ ~P st.vs_requests) L C C' fn fn'
Proof
  strip_tac >>
  `EVERY terminator_labels_ok (fn_insts fn)` by
    (fs[listTheory.EVERY_MEM] >> metis_tac[o2_label_positions_ok_terminator_labels_ok]) >>
  `fn_bisim fn fn'` by
    (irule cfg_norm_function_supply_fn_bisim_terminator_labels >> metis_tac[]) >>
  simp[] >> conj_tac
  >- (`fn'.fn_name = fn.fn_name /\ fn_entry_label fn' = fn_entry_label fn` by
        fs[o1PassLiftTheory.fn_bisim_def] >>
      simp[o1PassLiftTheory.fn_bisim_fuel_def] >> rpt strip_tac >>
      once_rewrite_tac[arithmeticTheory.MULT_COMM] >>
      irule cfg_norm_function_supply_fuel >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> rpt conj_tac
  >- (irule cfg_norm_function_supply_frame_sim_terminator_labels >> metis_tac[])
  >- (irule cfg_norm_function_supply_frame_sim_rf >> metis_tac[]) >>
  gen_tac >> irule cfg_norm_function_supply_frame_sim_rf_observation_under_requests >>
  metis_tac[]
QED

(* What cfg_norm_create_exempt_join concludes, word for word. *)
val exempt_join_arms =
  requestCutTraceRouteTheory.cfg_norm_create_exempt_join
  |> concl |> strip_forall |> snd |> dest_imp |> snd;

(* cfg_norm_create_exempt_join at the O2 shape: the third arm of the memory
   row, at CFGNormalization's input C8, becomes the static arm or the trace
   form the driver concludes, at its output C9.  X is the arm's closed
   condition on a CREATE of too large a size. *)
Theorem o2_cfg_norm_create_exempt_join:
  !(X:bool) (vs_out:venom_state) eom C9 C8 view rp.
    ctx_pass_stage rp (CFP_Simple VP_CFGNormalization) view C8 C9 /\
    o1_ctx_shape_at ShapeO2 C8 /\ o1_ctx_shape_at ShapeO2 C9 /\
    EVERY (o2_fn_row_no_djmp 59) C8.ctx_functions /\
    max_live_eom C8 = SOME eom /\
    vs_out.vs_vars = FEMPTY /\ ~vs_out.vs_halted /\
    mem_inv (\ctx fn inst s.
      create_halt_exempt (\fn' i u. lowered_mem_fact eom ctx fn' i u /\
                                     (X \/ inst_create_size_ok i u)) fn s \/
      lowered_mem_fact eom ctx fn inst s) C8 vs_out ==>
    ^exempt_join_arms
Proof
  cheat
QED

Triviality tail_cfg_functions:
  ctx_pass_stage rp (CFP_Simple VP_CFGNormalization) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_no_djmp 59) C.ctx_functions ==>
  C'.ctx_entry = C.ctx_entry /\
  LIST_REL (\fn fn'. fn'.fn_name = fn.fn_name /\ fn_entry_label fn' = fn_entry_label fn /\
    fn_bisim fn fn' /\ !L. ctx_bisim C C' ==>
      frame_sim L C C' fn fn' /\ frame_sim_rf L C C' fn fn' /\
      frame_sim_rf_observation in_static_abort_prefix L C C' fn fn')
    C.ctx_functions C'.ctx_functions
Proof
  strip_tac >> drule cfg_norm_stage_functions >> strip_tac >> simp[] >>
  gvs[LIST_REL_EL_EQN] >> gen_tac >> disch_tac >>
  first_x_assum drule >> strip_tac >>
  drule cfg_norm_function_supply_identity >> strip_tac >> simp[] >>
  `MEM (EL n C.ctx_functions) C.ctx_functions` by simp[EL_MEM] >>
  `o1_fn_shape_at ShapeO2 C (EL n C.ctx_functions) /\
   o2_fn_row_no_djmp 59 (EL n C.ctx_functions)` by
    metis_tac[o1_ctx_shape_at_def, EVERY_MEM] >>
  drule_at Any o2_cfg_norm_function_supply_facts >>
  impl_tac >-
    (fs[o1_fn_shape_at_def, fn_shape_ok_at_def, o2_fn_row_no_djmp_def,
        o2_fn_row_def, EVERY_MEM, inst_shape_ok_at_def] >> metis_tac[]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >> simp[] >> gen_tac >> disch_tac >>
  qpat_assum `!L C C'. ctx_bisim _ _ ==> _` (qspecl_then [`L`,`C`,`C'`] drule) >>
  disch_then (qspec_then `L` (fn th =>
    mp_tac (Q.SPEC `\_. T` (last (CONJUNCTS th))) >> simp[th,frame_sim_rf_observation_def]))
QED

val tail_cfg_memory = fn rule =>
  strip_tac >> drule_all tail_cfg_functions >> strip_tac >>
  `ctx_bisim C C'` by
    (irule fn_bisim_ctx_bisim >> fs[LIST_REL_EL_EQN] >> metis_tac[]) >>
  irule rule >> simp[] >> qexists_tac `C` >> simp[] >>
  fs[LIST_REL_EL_EQN] >> rpt strip_tac >> metis_tac[];

(* cfg_norm_stage_mem_inv and cfg_norm_stage_mem_inv_lowered_abort
   (o1ContractCfgNorm) at the O2 shape, the row at 59 giving wf_ssa and the
   absence of a DJMP: the first two arms of dft_memory_row across the last
   CFGNormalization.  Over frame_sim_rf_mem_inv,
   frame_sim_rf_observation_mem_inv_lowered_abort and
   o2_cfg_norm_function_supply_facts. *)
Theorem o2_cfg_norm_stage_mem_inv:
  ctx_pass_stage rpolicy (CFP_Simple VP_CFGNormalization) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_no_djmp 59) C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  mem_corr_closed_rf M /\ mem_inv M C vs ==>
  mem_inv M C' vs
Proof
  tail_cfg_memory frame_sim_rf_mem_inv
QED

Theorem o2_cfg_norm_stage_mem_inv_lowered_abort:
  ctx_pass_stage rpolicy (CFP_Simple VP_CFGNormalization) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_no_djmp 59) C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  mem_inv (\ctx fn inst s.
    in_static_abort_prefix fn s \/ lowered_mem_fact eom ctx fn inst s) C vs ==>
  mem_inv (\ctx fn inst s.
    in_static_abort_prefix fn s \/ lowered_mem_fact eom ctx fn inst s) C' vs
Proof
  tail_cfg_memory frame_sim_rf_observation_mem_inv_lowered_abort
QED

(* o1_code_end_dft_exit_fixed at ShapeO2.  From a non-static entry no reached
   state is in a static abort prefix, so the bound comes whole and without the
   second arm. *)
Theorem o2_code_end_dft_exit:
  ^dft_exit_hyps /\
  (!fn inst t. raw_reachable vs C' fn inst t ==>
     ?p d. ev_reachable orc vs C' p d fn inst
             (t with vs_gas_readings := vs.vs_gas_readings)) /\
  label_flow_own_ok_at ShapeO2 C /\
  code_end_offset_ok_at ShapeO2
    (raw_reachable (vs with vs_gas_readings := rds)) C ==>
  code_end_offset_ok_at ShapeO2 (raw_reachable vs) C''
Proof
  cheat
QED

(* ===== From the shadow to a static entry ===== *)

(* Over the landed static_shadow_raw_reachable. *)
Theorem static_shadow_code_end_offset_ok:
  vs.vs_call_ctx.cc_static /\
  code_end_offset_ok_at ShapeO2 (raw_reachable (static_shadow vs)) C ==>
  code_end_offset_ok_at ShapeO2 (raw_reachable vs) C
Proof
  cheat
QED

(* ===== The whole walk ===== *)

(* What the walk asks for the output's bound at the entry out, which is not
   static: the stages from 26, where LowerDload gives birth to the bound, and
   DFT's input at 58, whose readings rds and oracle orc are those of DFT's
   stage.  The label map is vs_out's: the shadow keeps it.
   ctx_labels_bound at 58 and the three DFT facts have the givers named at
   dft_exit_hyps.  They are proof route of the label pointer conclusion of
   o2_run_venom_pipeline_correct_idle_fwd_full (o2IdleFwdDriver) and no
   hypotheses of it. *)
fun walk_from out = ``
  (!k. 26 <= k /\ k < LENGTH o2_fn_passes ==>
       ctx_pass_stage rpolicy (EL k o2_fn_passes)
         (walk_view_at ShapeO2 o2_fn_row_no_djmp rpolicy (SUC k)
            (DROP (SUC k) o2_fn_passes)) (stage k) (stage (SUC k))) /\
  (!k. 26 <= k /\ k <= LENGTH o2_fn_passes ==>
       o1_ctx_shape_at ShapeO2 (stage k) /\
       EVERY (o2_fn_row_no_djmp k) (stage k).ctx_functions) /\
  dead_wf D /\ callee_first names (stage 26).ctx_functions /\
  label_flow_own_ok_at ShapeO2 (stage 26) /\
  (!fn l z x. MEM fn (stage 26).ctx_functions ==> ~data_ptr_var fn l z x) /\
  ctx_labels_bound (stage 58) vs_out.vs_labels /\
  o1_run_state_ok ^out /\
  (!fuel. gas_res_rel
     (run_context fuel (stage 58) (^out with vs_gas_readings := rds))
     (ev_context orc fuel (stage 58) ^out)) /\
  (!p d fn inst t. ev_reachable orc ^out (stage 58) p d fn inst t ==>
     ?ws. raw_reachable (^out with vs_gas_readings := rds)
            (stage 58) fn inst (t with vs_gas_readings := ws)) /\
  (!fn inst t. raw_reachable ^out (stage 59) fn inst t ==>
     ?p d. ev_reachable orc ^out (stage 59) p d fn inst
             (t with vs_gas_readings := ^out.vs_gas_readings))``;

(* The stages' entries w, from DFT's input back to 26, as o2_gas_chain and
   o1_code_end_pipeline_from_walk choose theirs: the readings are padded at
   the GAS instructions a RemoveUnused deletes, the frame pointer is raised
   to fmp before FmpLowering at 37, and nothing else changes. *)
fun walk_entries out = ``
  w 58 = ^out with vs_gas_readings := rds /\
  w 37 = w 38 with <|vs_fmp := fmp; vs_initial_fmp := fmp|> /\
  (!k. 26 <= k /\ k < 58 /\ ~MEM k [27; 32; 35; 37; 44; 49; 54; 56] ==>
       w k = w (SUC k)) /\
  (!k. MEM k [27; 32; 35; 44; 49; 54; 56] ==>
       w k = w (SUC k) with vs_gas_readings := (w k).vs_gas_readings /\
       !name fn lbl fuel.
         (stage k).ctx_entry = SOME name /\
         lookup_function name (stage k).ctx_functions = SOME fn /\
         fn_entry_label fn = SOME lbl ==>
         gas_event_pad
           (\e. ~?g i. lookup_function (FST e) (stage (SUC k)).ctx_functions = SOME g /\
                       MEM i (fn_insts g) /\ i.inst_id = SND e)
           (gas_events_blocks fuel (stage k) fn
              (w k with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>))
           (w k).vs_gas_readings (w (SUC k)).vs_gas_readings)``;

(* What the walk asks at those entries: LowerDload's facts at 26 and each
   later pass's pull-back, with one step over the stretch from 37 to 56, in
   whose middle the two sides are not compared.  OWED, as proof route of the
   driver's conclusion: inst_dload_in_section at 26. *)
val at_entries = ``
  o1_run_state_ok (w 26) /\ src_inv_of F o2_ptr_ok D (stage 26) (w 26) /\
  mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
    s.vs_code = (w 26).vs_code /\
    s.vs_data_section = (w 26).vs_data_section) (stage 26) (w 26) /\
  LENGTH (w 26).vs_data_section < dimword (:256) DIV 2 /\
  (!k. (26 < k /\ k < 37 \/ 56 <= k /\ k < 58) ==>
       copy_pull_back (stage k) (w k) (stage (SUC k)) (w (SUC k))) /\
  copy_pull_back (stage 37) (w 37) (stage 56) (w 56)``;

(* The bound at the output for a non-static entry vs_out (o1_run_state_ok
   vs_out) and pointers to any label.  A decomposition, not a row: it is the
   owed proof route of the label pointer conclusion of the non-static driver
   text and is on no admitted list. *)
Theorem o2_code_end_offset_ok_walk:
  ^(walk_from ``vs_out:venom_state``) ==>
  ?w. ^(walk_entries ``vs_out:venom_state``) /\
      (^at_entries ==>
       code_end_offset_ok_at ShapeO2 (raw_reachable vs_out)
         (stage (LENGTH o2_fn_passes)))
Proof
  cheat
QED

(* The same row for a static entry: the walk at the shadow, whose DFT facts
   are those of o2_dft_stage_static_shadow, then
   static_shadow_code_end_offset_ok.  Owed route too, on no admitted list. *)
Theorem o2_code_end_offset_ok_static_walk:
  vs_out.vs_call_ctx.cc_static /\
  ^(walk_from ``static_shadow vs_out``) ==>
  ?w. ^(walk_entries ``static_shadow vs_out``) /\
      (^at_entries ==>
       code_end_offset_ok_at ShapeO2 (raw_reachable vs_out)
         (stage (LENGTH o2_fn_passes)))
Proof
  cheat
QED
