(*
 * Scratch statements of the whole-context simulations of the passes that
 * have only a function-level one, and of AffineFolding.  Every Theorem
 * whose proof is `cheat` is a statement only, not a result.
 *
 * None takes o1_run_state_ok, whose ~cc_static fails at a static entry:
 * each names the state facts its proof uses, so one statement serves the
 * pass's run stage and the static chain.
 *
 * Suppliers of the premises all eight share:
 * - ctx_pass_stage: the consumer's own antecedent;
 * - entry_fn_no_return, wf_function, fn_inst_wf: o1_ctx_shape_at ShapeO2 C;
 * - no variables, not halted: o1_initial_state_ok.
 *)
Theory o2WholeContextSimScratch
Ancestors
  o2FnRowCheck o2PtrRow o2PassContract o1PassContract o1PassLift
  loadElimSites ptrDiscipline
  dftRunRel o2UnitShapeDefs fmpWfDefs irSupply
  venomPassSchedule venomPassDispatcher passSimulationDefs
  venomExecSemantics venomState venomInst venomWf list
  blockPrefixEquiv execEquivProofs execEquivParamBase execEquivParamProps
  venomExecProofs venomInstProofs venomExecProps stateEquiv stateEquivProps
  rtaDefs rtaSupplyProofs o2WalkRtaOrigin venomFnScheduleRunner pred_set rich_list
  o2RunStagesScratch o2RunGasPrefixScratch lowerDloadPtrStatic venomRetProps stateFrame
  algebraicOptCorrectness algebraicOptMainShapeProofs algebraicOptDefs algebraicOptEntryScratch
  branchOptCorrectness branchOptDefs branchOptSupplyProofs livenessDefs
  affineFoldingCorrectness affineFoldingDefs affineFoldingProofs
  passSimulationProps passTransform simplifyCfgSimTools unitTransformDefs

(* The simulation of pass from C to C' at one state and one fuel, with the
   payload of a revert kept, under the function facts fns (of fn), the
   context facts ctxs and the state facts states. *)
fun sim pass fns ctxs states =
  mk_imp (list_mk_conj (
    [``ctx_pass_stage rpolicy ^pass view C C'``,
     ``!name fn. C.ctx_entry = SOME name /\
                 lookup_function name C.ctx_functions = SOME fn ==>
                 entry_fn_no_return fn``,
     ``EVERY (\fn. ^(list_mk_conj (``wf_function fn`` :: ``fn_inst_wf fn`` :: fns)))
         C.ctx_functions``]
    @ ctxs @ [``vs.vs_vars = FEMPTY``, ``~vs.vs_halted``] @ states),
  ``ctx_sim_fuel I D C C' vs vs /\
    !fuel s. run_context fuel C vs = Abort Revert_abort s ==>
      ?t. run_context fuel C' vs = Abort Revert_abort t /\
          t.vs_returndata = s.vs_returndata``);

val ssa = ``wf_ssa fn``;

(* ===== Equal frames at every result: the landed fn_bisim_fuel lift ===== *)

Triviality context_pair_sim:
  LIST_REL (fn_bisim_fuel I) C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\
  (!name fn. C.ctx_entry = SOME name /\
             lookup_function name C.ctx_functions = SOME fn ==>
             entry_fn_no_return fn) /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted ==>
  ctx_sim_fuel I D C C' vs vs /\
  !fuel s. run_context fuel C vs = Abort Revert_abort s ==>
    ?t. run_context fuel C' vs = Abort Revert_abort t /\
        t.vs_returndata = s.vs_returndata
Proof
  strip_tac >>
  `!fuel v t. run_context fuel C vs <> IntRet v t` by
    (rpt gen_tac >> irule run_context_not_int_ret >> fs[entry_fn_no_return_def]) >>
  `!fuel. terminates (run_context fuel C vs) ==>
     frame_result_rel (run_context fuel C vs) (run_context fuel C' vs)` by
    (rpt strip_tac >> mp_tac (Q.INST [`fm` |-> `I`] fn_bisim_fuel_run_context_frame) >>
     simp[lift_fuel_I]) >>
  conj_tac
  >- (simp[ctx_sim_fuel_def] >> rpt strip_tac >>
      irule unit_result_rel_dead_result_rel >> irule frame_result_rel_unit >> simp[]) >>
  rpt strip_tac >> irule frame_result_rel_revert_payload >>
  `terminates (run_context fuel C vs)` by simp[terminates_def] >>
  qpat_assum `!fuel. terminates (run_context fuel C vs) ==> _`
    (qspec_then `fuel` (fn th =>
       qpat_assum `terminates (run_context fuel C vs)` (assume_tac o MATCH_MP th))) >>
  qpat_assum `run_context fuel C vs = Abort Revert_abort s`
    (fn eq => qpat_assum `frame_result_rel (run_context fuel C vs) _`
       (ACCEPT_TAC o REWRITE_RULE [eq]))
QED

Triviality run_blocks_frame_lift_result:
  terminates (run_blocks fuel ctx fn s) /\
  lift_result P (execution_equiv X) (execution_equiv X)
    (run_blocks fuel ctx fn s) r ==>
  frame_result_rel (run_blocks fuel ctx fn s) r
Proof
  Cases_on `run_blocks fuel ctx fn s` >> Cases_on `r` >>
  gvs[terminates_def, lift_result_def, frame_result_rel_def, execution_equiv_def,
      run_blocks_not_OK]
QED

Triviality ctx_stage_fn_bisim:
  ctx_pass_stage rpolicy pass view C C' /\ EVERY P C.ctx_functions /\
  (!observed sp fn out. P fn /\ fn_pass_step rpolicy pass observed sp fn out ==>
     fn_bisim_fuel I fn out.fpo_function) ==>
  LIST_REL (fn_bisim_fuel I) C.ctx_functions C'.ctx_functions
Proof
  rw[ctx_pass_stage_def, LIST_REL_EL_EQN, EVERY_EL] >>
  `n < LENGTH C.ctx_functions` by fs[] >>
  qpat_assum `!n. _ ==> ?observed s out. fn_pass_step rpolicy pass observed s _ out /\ _`
    (qspec_then `n` (fn th =>
      qpat_assum `n < LENGTH C.ctx_functions` (strip_assume_tac o MATCH_MP th))) >>
  `P (EL n C.ctx_functions)` by res_tac >>
  qpat_assum `!observed sp fn out. _`
    (qspecl_then [`observed`, `s`, `EL n C.ctx_functions`, `out`] mp_tac) >> simp[]
QED

Triviality af_step_bisim:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  fn_pass_step rpolicy (CFP_Simple VP_AffineFolding) observed sp fn out ==>
  fn_bisim_fuel I fn out.fpo_function
Proof
  strip_tac >>
  `out.fpo_function = af_transform_function fn` by
    gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  `out.fpo_function.fn_name = fn.fn_name` by fs[fn_pass_step_def] >>
  `fn_entry_label out.fpo_function = fn_entry_label fn` by
    (simp[af_transform_function_def, GSYM function_map_transform_def] >>
     irule fmt_preserves_entry_label >> simp[af_transform_block_label]) >>
  simp[fn_bisim_fuel_def] >> rpt strip_tac >>
  drule_all af_transform_function_correct >> simp[run_blocks_frame_result_refl]
QED

(* af_stage_sim_fuel over the two conjuncts its proof takes of
   o1_run_state_ok.
   - wf_ssa: R8 at the inputs 3, 14, 46. *)
Theorem af_whole_context_sim:
  ^(sim ``CFP_Simple VP_AffineFolding`` [ssa] [] [])
Proof
  strip_tac >> irule context_pair_sim >> simp[] >>
  conj_tac >- fs[ctx_pass_stage_def] >>
  irule ctx_stage_fn_bisim >>
  qexistsl [`\fn. wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn`,
            `CFP_Simple VP_AffineFolding`, `rpolicy`, `view`] >>
  rpt strip_tac >> metis_tac[af_step_bisim]
QED

(* RETIRED: the statement applies ao_cmp_flip_function_supply with its old arguments.
Triviality ao_cmp_pass_entry:
  fn_entry_label (ao_post_flip_cmp_function (FST (ao_cmp_flip_function_supply dfg sp fn))) =
    fn_entry_label fn
Proof
  Cases_on `ao_cmp_flip_scan dfg (fn_insts fn)` >> PairCases_on `r` >>
  simp[ao_cmp_flip_function_supply_def] >> IF_CASES_TAC >>
  BasicProvers.EVERY_CASE_TAC >>
  gvs[ao_post_flip_cmp_function_def, ao_cmp_flip_apply_fn_def,
      fn_entry_label_def, entry_block_def] >>
  Cases_on `fn.fn_blocks` >> simp[]
QED
*)

(* TEMPORARILY CHEATED - the proof predates the ordered AlgebraicOptimization definition
Proof
  simp[ao_transform_function_supply_def, AllCaseEqs()] >> strip_tac >>
  `fn_entry_label (fn with fn_blocks := bbs) = fn_entry_label fn` by
    (drule ao_transform_blocks_supply_labels >> simp[MAP_MAP_o, combinTheory.o_DEF] >>
     Cases_on `bbs` >> Cases_on `fn.fn_blocks` >>
     gvs[fn_entry_label_def, entry_block_def]) >>
  mp_tac (Q.INST [`dfg` |-> `dfg_build_function (fn with fn_blocks := bbs)`,
    `sp` |-> `s1`, `fn` |-> `fn with fn_blocks := bbs`] ao_cmp_pass_entry) >>
  simp[]
QED
*)
Theorem ao_supply_entry:
  ao_transform_function_supply sp fn = (fn',sp') ==>
  fn_entry_label fn' = fn_entry_label fn
Proof
  simp[ao_transform_function_supply_def] >>
  Cases_on `FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets (ao_offset_function fn)))
    (ao_offset_function fn,sp) (ao_places (ao_offset_function fn))` >> simp[] >> strip_tac >>
  rename1 `FOLDL _ _ _ = (mid,s1)` >> drule_at Any ao_main_function_labels >> simp[] >>
  strip_tac >> Cases_on `mid.fn_blocks` >> gvs[ao_post_flip_cmp_function_def, fn_entry_label_def, entry_block_def]
QED

(* TEMPORARILY CHEATED - the proof predates the ordered AlgebraicOptimization definition
Proof
  strip_tac >> drule fn_pass_step_input_covers_fn >> strip_tac >>
  `ao_transform_function_supply sp fn = (out.fpo_function,out.fpo_supply)` by
    (fs[fn_pass_step_def, execute_configured_fn_pass_def] >>
     Cases_on `ao_transform_function_supply sp fn` >> gvs[fn_pass_output_def]) >>
  `out.fpo_function.fn_name = fn.fn_name` by fs[fn_pass_step_def] >>
  drule ao_supply_entry >> simp[fn_bisim_fuel_def] >>
  rpt strip_tac >>
  `!i x. MEM i (fn_insts fn) /\ MEM x i.inst_outputs ==> lookup_var x s = NONE` by
    fs[fn_entry_state_def, lookup_var_def] >>
  mp_tac (Q.SPECL [`fuel`, `ctx`, `fn`, `s`, `sp`, `out.fpo_function`, `out.fpo_supply`]
    ao_transform_function_correct) >>
  impl_tac >- (fs[fn_entry_state_def] >> first_assum ACCEPT_TAC) >>
  strip_tac >- fs[terminates_def] >>
  irule run_blocks_frame_lift_result >> simp[] >>
  qexistsl [`state_equiv (set out.fpo_supply.irs_used_vars DIFF set sp.irs_used_vars)`,
            `UNIV:string set`] >> first_assum ACCEPT_TAC
QED
*)
Triviality ao_step_bisim:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ all_reachable fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\ ir_supply_inst_ok sp /\
  fn_pass_step rpolicy (CFP_Simple VP_AlgebraicOptimization) observed sp fn out ==>
  fn_bisim_fuel I fn out.fpo_function
Proof
  strip_tac >> drule fn_pass_step_input_covers_fn >> strip_tac >>
  `ao_transform_function_supply sp fn = (out.fpo_function,out.fpo_supply)` by
    (fs[fn_pass_step_def, execute_configured_fn_pass_def] >>
     Cases_on `ao_transform_function_supply sp fn` >> gvs[fn_pass_output_def]) >>
  `out.fpo_function.fn_name = fn.fn_name` by fs[fn_pass_step_def] >>
  drule ao_supply_entry >> simp[fn_bisim_fuel_def] >>
  rpt strip_tac >>
  `!i x. MEM i (fn_insts fn) /\ MEM x i.inst_outputs ==> lookup_var x s = NONE` by
    fs[fn_entry_state_def, lookup_var_def] >>
  mp_tac (Q.SPECL [`fuel`, `ctx`, `fn`, `s`, `sp`, `out.fpo_function`, `out.fpo_supply`]
    ao_transform_function_correct) >>
  impl_tac >- (fs[fn_entry_state_def] >> first_assum ACCEPT_TAC) >>
  strip_tac >- fs[terminates_def] >>
  irule run_blocks_frame_lift_result >> simp[] >>
  qexistsl [`state_equiv (set out.fpo_supply.irs_used_vars DIFF set sp.irs_used_vars)`,
            `UNIV:string set`] >> first_assum ACCEPT_TAC
QED

(* From ao_transform_function_correct.
   - wf_ssa: R8 at the inputs 4, 15, 47;
   - all_reachable: R7 there;
   - o2_label_positions_ok: the shape;
   - ir_supply_inst_ok of each step's supply: the walk's supply part. *)
(* TEMPORARILY CHEATED - restated with all_reachable; its old proof.
Proof
  strip_tac >> irule context_pair_sim >> simp[] >>
  conj_tac >- fs[ctx_pass_stage_def] >>
  fs[LIST_REL_EL_EQN, EVERY_EL] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!n. _ ==> ?observed s out. fn_pass_step _ _ observed s _ out /\ _`
    (qspec_then `n` mp_tac) >> simp[] >>
  rpt strip_tac >>
  `out.fpo_function = EL n C'.ctx_functions` by first_assum ACCEPT_TAC >>
  pop_assum (SUBST1_TAC o SYM) >> irule ao_step_bisim >>
  qpat_assum `!n. _ ==> wf_function (EL n C.ctx_functions) /\ _`
    (qspec_then `n` mp_tac) >> simp[EVERY_EL] >>
  qexistsl [`observed`, `rpolicy`, `s`] >> simp[]
QED
*)
Theorem ao_whole_context_sim:
  ^(sim ``CFP_Simple VP_AlgebraicOptimization``
     [ssa, ``all_reachable fn``, ``EVERY o2_label_positions_ok (fn_insts fn)``]
     [``LIST_REL (\fn fn'. ?observed s out.
          fn_pass_step rpolicy (CFP_Simple VP_AlgebraicOptimization) observed s fn out /\
          ir_supply_inst_ok s /\ out.fpo_function = fn')
        C.ctx_functions C'.ctx_functions``] [])
Proof
  strip_tac >> irule context_pair_sim >> simp[] >>
  conj_tac >- fs[ctx_pass_stage_def] >>
  fs[LIST_REL_EL_EQN, EVERY_EL] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!n. _ ==> ?observed s out. fn_pass_step _ _ observed s _ out /\ _`
    (qspec_then `n` mp_tac) >> simp[] >>
  rpt strip_tac >>
  `out.fpo_function = EL n C'.ctx_functions` by first_assum ACCEPT_TAC >>
  pop_assum (SUBST1_TAC o SYM) >> irule ao_step_bisim >>
  qpat_assum `!n. _ ==> wf_function (EL n C.ctx_functions) /\ _`
    (qspec_then `n` mp_tac) >> simp[EVERY_EL] >>
  qexistsl [`observed`, `rpolicy`, `s`] >> simp[]
QED

(* The gas-event clause of ao_run_stage, on its hypotheses, through
   prefix_in_of_fn_events.  The per-function premise is the pass's two
   admitted texts, ao_entry_gas_events and ao_entry_result_equiv; the entry
   label is ao_supply_entry. *)
(* TEMPORARILY CHEATED - the proof predates the ordered AlgebraicOptimization definition
Proof
  strip_tac >>
  `C'.ctx_entry = C.ctx_entry` by fs[ctx_pass_stage_def] >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `EVERY (\f. wf_function f /\ fn_inst_wf f /\ wf_ssa f /\
              EVERY o2_label_positions_ok (fn_insts f)) C.ctx_functions` by
    (fs[o1_ctx_shape_at_def, EVERY_MEM] >> rpt gen_tac >> strip_tac >>
     res_tac >>
     fs[o1_fn_shape_at_def, fn_shape_ok_at_def, inst_shape_ok_at_def,
        o2_fn_row_djmp_inv_def, o2_fn_row_def, EVERY_MEM]) >>
  mp_tac prefix_in_of_fn_events >> impl_tac >-
    (asm_rewrite_tac[] >>
     qpat_x_assum `LIST_REL _ _ _` mp_tac >> qpat_x_assum `EVERY _ _` mp_tac >>
     rpt (pop_assum kall_tac) >> simp[LIST_REL_EL_EQN, EVERY_EL] >>
     rpt strip_tac >> rpt (first_x_assum (qspec_then `n` mp_tac)) >> simp[] >>
     rpt strip_tac >>
     rename1 `fn_pass_step rpolicy _ observed sp f out` >>
     rename1 `out.fpo_function = h` >>
     drule fn_pass_step_input_covers_fn >> strip_tac >>
     `EVERY o2_label_positions_ok (fn_insts f)` by simp[EVERY_EL] >>
     `ao_transform_function_supply sp f = (h,out.fpo_supply)` by
       (fs[fn_pass_step_def, execute_configured_fn_pass_def] >>
        Cases_on `ao_transform_function_supply sp f` >> gvs[fn_pass_output_def])
     >- fs[fn_pass_step_def]
     >- metis_tac[ao_supply_entry] >>
     rename1 `gas_events_blocks fuel ctx h s` >>
     `?extra. gas_events_blocks fuel ctx h s = gas_events_blocks fuel ctx f s ++ extra /\
        ((?ir u. run_blocks fuel ctx f s = IntRet ir u) \/
         (?u. run_blocks fuel ctx f s = Halt u) ==> extra = [])` by
       metis_tac[ao_entry_gas_events] >>
     `result_equiv UNIV (run_blocks fuel ctx f s) (run_blocks fuel ctx h s)` by
       metis_tac[ao_entry_result_equiv] >>
     qexists_tac `extra` >> simp[] >>
     Cases_on `run_blocks fuel ctx f s` >> Cases_on `run_blocks fuel ctx h s` >>
     gvs[result_equiv_def, execution_equiv_def]) >>
  disch_then ACCEPT_TAC
QED
*)
Theorem ao_stage_prefix:
  ^(let val (hyps, stage) = dest_imp (concl ao_run_stage)
    in mk_imp (hyps, last (strip_conj stage)) end)
Proof
  strip_tac >>
  `C'.ctx_entry = C.ctx_entry` by fs[ctx_pass_stage_def] >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `EVERY (\f. wf_function f /\ fn_inst_wf f /\ wf_ssa f /\ all_reachable f /\
              EVERY o2_label_positions_ok (fn_insts f)) C.ctx_functions` by
    (fs[o1_ctx_shape_at_def, EVERY_MEM] >> rpt gen_tac >> strip_tac >>
     res_tac >>
     fs[o1_fn_shape_at_def, fn_shape_ok_at_def, inst_shape_ok_at_def,
        o2_fn_row_djmp_inv_def, o2_fn_row_def, EVERY_MEM]) >>
  mp_tac prefix_in_of_fn_events >> impl_tac >-
    (asm_rewrite_tac[] >>
     qpat_x_assum `LIST_REL _ _ _` mp_tac >> qpat_x_assum `EVERY _ _` mp_tac >>
     rpt (pop_assum kall_tac) >> simp[LIST_REL_EL_EQN, EVERY_EL] >>
     rpt strip_tac >> rpt (first_x_assum (qspec_then `n` mp_tac)) >> simp[] >>
     rpt strip_tac >>
     rename1 `fn_pass_step rpolicy _ observed sp f out` >>
     rename1 `out.fpo_function = h` >>
     drule fn_pass_step_input_covers_fn >> strip_tac >>
     `EVERY o2_label_positions_ok (fn_insts f)` by simp[EVERY_EL] >>
     `ao_transform_function_supply sp f = (h,out.fpo_supply)` by
       (fs[fn_pass_step_def, execute_configured_fn_pass_def] >>
        Cases_on `ao_transform_function_supply sp f` >> gvs[fn_pass_output_def])
     >- fs[fn_pass_step_def]
     >- metis_tac[ao_supply_entry] >>
     rename1 `gas_events_blocks fuel ctx h s` >>
     `?extra. gas_events_blocks fuel ctx h s = gas_events_blocks fuel ctx f s ++ extra /\
        ((?ir u. run_blocks fuel ctx f s = IntRet ir u) \/
         (?u. run_blocks fuel ctx f s = Halt u) ==> extra = [])` by
       metis_tac[ao_entry_gas_events] >>
     `result_equiv UNIV (run_blocks fuel ctx f s) (run_blocks fuel ctx h s)` by
       metis_tac[ao_entry_result_equiv] >>
     qexists_tac `extra` >> simp[] >>
     Cases_on `run_blocks fuel ctx f s` >> Cases_on `run_blocks fuel ctx h s` >>
     gvs[result_equiv_def, execution_equiv_def]) >>
  disch_then ACCEPT_TAC
QED

(* The rewritten tail may finish the target while the source still has
   its jump to an empty revert block. The common prefix itself is lockstep. *)
Triviality rta_exec_prefix:
  !n H prefix xs ys bb bb' fuel ctx s t R.
    bb.bb_instructions = prefix ++ xs /\ bb'.bb_instructions = prefix ++ ys /\
    (!i x. MEM i prefix /\ MEM (Var x) i.inst_operands ==> x NOTIN H) /\
    (!r r'. result_equiv H r r' ==> R r r') /\
    (!u v. state_equiv H u v /\ ~u.vs_halted /\ u.vs_inst_idx = LENGTH prefix ==>
       R (exec_block fuel ctx bb u) (exec_block fuel ctx bb' v)) /\
    n = LENGTH prefix - s.vs_inst_idx /\ s.vs_inst_idx <= LENGTH prefix /\
    state_equiv H s t /\ ~s.vs_halted ==>
    R (exec_block fuel ctx bb s) (exec_block fuel ctx bb' t)
Proof
  Induct >> rpt strip_tac
  >- (`s.vs_inst_idx = LENGTH prefix` by simp[] >> metis_tac[]) >>
  `s.vs_inst_idx < LENGTH prefix /\ t.vs_inst_idx = s.vs_inst_idx` by
    fs[state_equiv_def] >>
  qabbrev_tac `i = EL s.vs_inst_idx prefix` >>
  `!x. MEM (Var x) i.inst_operands ==> x NOTIN H` by
    (rpt strip_tac >>
     qpat_assum `!i x. MEM i prefix /\ _ ==> _`
       (qspecl_then [`i`, `x`] mp_tac) >> simp[Abbr `i`, EL_MEM] >> fs[Abbr `i`]) >>
  `result_equiv H (step_inst fuel ctx i s) (step_inst fuel ctx i t)` by
    simp[step_inst_result_equiv_full] >>
  `get_instruction bb s.vs_inst_idx = SOME i /\
   get_instruction bb' t.vs_inst_idx = SOME i` by
    simp[get_instruction_def, EL_APPEND1, Abbr `i`] >>
  ONCE_REWRITE_TAC [exec_block_def] >> asm_rewrite_tac[] >>
  Cases_on `step_inst fuel ctx i s` >> Cases_on `step_inst fuel ctx i t` >>
  gvs[result_equiv_def]
  >- (IF_CASES_TAC
      >- (qpat_assum `!r r'. result_equiv H r r' ==> R r r'` irule >>
          simp[stateEquivProofsTheory.result_equiv_is_lift_result, terminator_ok_related]) >>
      simp[] >>
      qpat_x_assum `!H prefix xs ys bb bb' fuel ctx s t R. _` irule >>
      conj_tac >-
        (qspecl_then [`fuel`, `ctx`, `i`, `s`, `v`] mp_tac step_preserves_halted >> simp[]) >>
      qexistsl [`H`, `prefix`, `xs`, `ys`] >>
      simp[execEquivProofsTheory.state_equiv_inst_idx] >> first_assum ACCEPT_TAC) >>
  qpat_assum `!r r'. result_equiv H r r' ==> R r r'` irule >> simp[result_equiv_def]
QED

Triviality rta_block_prefix:
  bb.bb_instructions = prefix ++ xs /\ bb'.bb_instructions = prefix ++ ys /\
  (xs = [] \/ (HD xs).inst_opcode <> PHI) /\
  (ys = [] \/ (HD ys).inst_opcode <> PHI) /\
  (!i x. MEM i prefix /\ MEM (Var x) i.inst_operands ==> x NOTIN H) /\
  (!r r'. result_equiv H r r' ==> R r r') /\
  (!u v. state_equiv H u v /\ ~u.vs_halted /\ u.vs_inst_idx = LENGTH prefix ==>
     R (exec_block fuel ctx bb u) (exec_block fuel ctx bb' v)) /\
  state_equiv H s t /\ ~s.vs_halted ==>
  R (run_block fuel ctx bb s) (run_block fuel ctx bb' t)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `EVERY (\i. i.inst_opcode = PHI ==>
      !x. MEM (Var x) i.inst_operands ==> lookup_var x s = lookup_var x t) prefix` by
    (simp[EVERY_MEM] >> metis_tac[state_equiv_lookup]) >>
  `s.vs_prev_bb = t.vs_prev_bb` by fs[state_equiv_def] >>
  assume_tac (Q.SPEC `H` state_equiv_execution_equiv_valid_state_rel) >>
  `!u. eval_phis u (prefix ++ xs) = eval_phis u prefix /\
       eval_phis u (prefix ++ ys) = eval_phis u prefix /\
       phi_prefix_length (prefix ++ xs) = phi_prefix_length prefix /\
       phi_prefix_length (prefix ++ ys) = phi_prefix_length prefix`
    by metis_tac[eval_phis_append_non_phi] >>
  simp[run_block_def] >>
  qspecl_then [`s`, `prefix`] strip_assume_tac eval_phis_ok_or_error_defs >>
  simp[]
  >- (drule_all eval_phis_agreement >> strip_tac >> simp[] >>
      `state_equiv H s' s2'` by metis_tac[eval_phis_preserves_R_ok] >>
      `~s'.vs_halted` by metis_tac[eval_phis_preserves_halted] >>
      irule rta_exec_prefix >> simp[] >>
      qexistsl [`H`, `prefix`, `xs`, `ys`] >>
      simp[execEquivProofsTheory.state_equiv_inst_idx, phi_prefix_length_le] >>
      first_assum ACCEPT_TAC) >>
  drule_all eval_phis_error_agreement >> strip_tac >> simp[] >>
  first_x_assum irule >> simp[result_equiv_def]
QED

fun rta_opcode opc =
  valOf (List.find (fn th => aconv (rhs (fst (dest_imp (snd
     (strip_forall (concl th)))))) opc) (CONJUNCTS step_inst_base_opcode_eqs));

Triviality rta_jnz_tail:
  bb.bb_instructions = prefix ++ [i] /\ s.vs_inst_idx = LENGTH prefix /\
  ~s.vs_halted /\ i.inst_opcode = JNZ /\
  i.inst_operands = [cond; Label nonzero_label; Label zero_label] ==>
  exec_block fuel ctx bb s =
    case eval_operand cond s of
      NONE => Error "undefined condition"
    | SOME w => OK (jump_to (if w = 0w then zero_label else nonzero_label) s)
Proof
  strip_tac >> ONCE_REWRITE_TAC[exec_block_def] >>
  simp[get_instruction_def, EL_APPEND2, step_inst_non_invoke,
       rta_opcode ``JNZ``, is_terminator_def, jump_to_def] >>
  Cases_on `eval_operand cond s` >> simp[] >> IF_CASES_TAC >> gvs[]
QED

Triviality rta_assert_tail:
  bb.bb_instructions = prefix ++ [mk_assert_inst aid cond; mk_jmp_inst jid nonzero_label] /\
  t.vs_inst_idx = LENGTH prefix /\ ~t.vs_halted ==>
  exec_block fuel ctx bb t =
    case eval_operand cond t of
      NONE => Error "undefined operand"
    | SOME w =>
        if w = 0w then Abort Revert_abort (revert_state (set_returndata [] t))
        else OK (jump_to nonzero_label t)
Proof
  strip_tac >> ONCE_REWRITE_TAC[exec_block_def] >>
  simp[get_instruction_def, EL_APPEND2, mk_assert_inst_def, step_inst_non_invoke,
       rta_opcode ``ASSERT``, is_terminator_def] >>
  Cases_on `eval_operand cond t` >> simp[] >> IF_CASES_TAC >> simp[] >>
  ONCE_REWRITE_TAC[exec_block_def] >>
  simp[get_instruction_def, EL_APPEND2, mk_jmp_inst_def, step_inst_non_invoke,
       rta_opcode ``JMP``, is_terminator_def, jump_to_def]
QED

Triviality rta_iszero_tail:
  bb.bb_instructions = prefix ++
    [mk_iszero_inst iz cond tmp; mk_assert_inst aid (Var tmp); mk_jmp_inst jid zero_label] /\
  t.vs_inst_idx = LENGTH prefix /\ ~t.vs_halted ==>
  exec_block fuel ctx bb t =
    case eval_operand cond t of
      NONE => Error "undefined operand"
    | SOME w =>
        if w = 0w then OK (jump_to zero_label (update_var tmp 1w t))
        else Abort Revert_abort (revert_state (set_returndata []
          (update_var tmp 0w t with vs_inst_idx := SUC t.vs_inst_idx)))
Proof
  strip_tac >> ONCE_REWRITE_TAC[exec_block_def] >>
  simp[get_instruction_def, EL_APPEND2, mk_iszero_inst_def, step_inst_non_invoke,
       rta_opcode ``ISZERO``, is_terminator_def, exec_pure1_def] >>
  Cases_on `eval_operand cond t` >> simp[] >>
  qabbrev_tac `u = update_var tmp (bool_to_word (x = 0w)) t` >>
  `~u.vs_halted` by simp[Abbr `u`, update_var_def] >>
  ONCE_REWRITE_TAC[exec_block_def] >>
  simp[get_instruction_def, EL_APPEND2, mk_assert_inst_def, step_inst_non_invoke,
       rta_opcode ``ASSERT``, is_terminator_def, eval_operand_def,
       Abbr `u`, lookup_var_set_inst_idx, lookup_var_update_var_same] >>
  Cases_on `x = 0w` >> simp[bool_to_word_def] >>
  `SUC (SUC (LENGTH prefix)) - LENGTH prefix = 2` by simp[] >>
  ONCE_REWRITE_TAC[exec_block_def] >>
  simp[get_instruction_def, EL_APPEND2, mk_jmp_inst_def, step_inst_non_invoke,
       rta_opcode ``JMP``, is_terminator_def, jump_to_def, update_var_def]
QED

Overload rta_block_pair[local] =
  ``\fn H r r'.
    result_equiv H r r' \/
    ?u t. r = OK u /\ r' = Abort Revert_abort t /\ ~u.vs_halted /\
      is_revert_label fn u.vs_current_bb /\
      execution_frame (revert_state (set_returndata [] u)) = execution_frame t``;

Triviality rta_jump_pair:
  state_equiv H s t ==> state_equiv H (jump_to lbl s) (jump_to lbl t)
Proof
  simp[state_equiv_def, execution_equiv_def, jump_to_def,
       lookup_var_def, stateFrameTheory.execution_frame_updates]
QED

Triviality rta_empty_revert_pair:
  state_equiv H s t ==>
  execution_frame (revert_state (set_returndata [] (jump_to lbl s))) =
  execution_frame (revert_state (set_returndata [] (t with vs_inst_idx := idx)))
Proof
  simp[state_equiv_def, execution_equiv_def, stateFrameTheory.execution_frame_def,
       jump_to_def, revert_state_def, set_returndata_def]
QED

Triviality rta_tail_pair:
  bb.bb_instructions = prefix ++ [i] /\ i.inst_opcode = JNZ /\
  i.inst_operands = [cond; Label yes; Label no] /\
  (!x. cond = Var x ==> x NOTIN H) /\ state_equiv H s t /\
  ~s.vs_halted /\ s.vs_inst_idx = LENGTH prefix /\
  ((is_revert_label fn yes /\
    ?iz aid tmp. tmp IN H /\ bb'.bb_instructions = prefix ++
     [mk_iszero_inst iz cond tmp; mk_assert_inst aid (Var tmp); mk_jmp_inst i.inst_id no]) \/
   (is_revert_label fn no /\
    ?aid. bb'.bb_instructions = prefix ++ [mk_assert_inst aid cond; mk_jmp_inst i.inst_id yes])) ==>
  rta_block_pair fn H (exec_block fuel ctx bb s) (exec_block fuel ctx bb' t)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `eval_operand cond s = eval_operand cond t` by
    metis_tac[stateEquivProofsTheory.eval_operand_equiv] >>
  `t.vs_inst_idx = LENGTH prefix /\ ~t.vs_halted` by
    (drule state_equiv_halted >> fs[state_equiv_def]) >>
  mp_tac (Q.INST [`s` |-> `s:venom_state`, `bb` |-> `bb:basic_block`,
    `i` |-> `i:instruction`, `prefix` |-> `prefix:instruction list`, `cond` |-> `cond:operand`,
    `nonzero_label` |-> `yes:string`, `zero_label` |-> `no:string`] rta_jnz_tail) >>
  impl_tac >- simp[] >> disch_then (fn th => rewrite_tac[th]) >>
  qpat_x_assum `_ \/ _` strip_assume_tac
  >- (drule_all (Q.INST [`bb` |-> `bb':basic_block`] rta_iszero_tail) >>
      disch_then (fn th => rewrite_tac[th]) >>
      Cases_on `eval_operand cond t` >> gvs[result_equiv_def] >>
      Cases_on `x = 0w` >> gvs[result_equiv_def]
      >- metis_tac[rta_jump_pair, state_equiv_update_right] >>
      simp[jump_to_def] >>
      mp_tac (Q.INST [`t` |-> `update_var tmp 0w t`,
        `lbl` |-> `yes`, `idx` |-> `SUC (LENGTH (prefix:instruction list))`] rta_empty_revert_pair) >>
      simp[jump_to_def] >> metis_tac[state_equiv_update_right]) >>
  drule_all (Q.INST [`bb` |-> `bb':basic_block`] rta_assert_tail) >>
  disch_then (fn th => rewrite_tac[th]) >>
  Cases_on `eval_operand cond t` >> gvs[result_equiv_def] >>
  Cases_on `x = 0w` >> gvs[result_equiv_def]
  >- (simp[jump_to_def] >>
      mp_tac (Q.INST [`lbl` |-> `no`, `idx` |-> `t.vs_inst_idx`] rta_empty_revert_pair) >>
      simp[jump_to_def]) >>
  metis_tac[rta_jump_pair]
QED

Triviality rta_block_pair_supply:
  wf_function fn /\ ir_supply_covers_fn sp fn /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb (FST (rta_transform_function_supply sp fn)).fn_blocks = SOME bb' /\
  state_equiv {x | ~MEM x (fn_ir_vars fn)} s t /\ ~s.vs_halted ==>
  rta_block_pair fn {x | ~MEM x (fn_ir_vars fn)}
    (run_block fuel ctx bb s) (run_block fuel ctx bb' t)
Proof
  strip_tac >>
  `MEM bb' (FST (rta_transform_function_supply sp fn)).fn_blocks` by
    metis_tac[lookup_block_MEM] >>
  drule (BETA_RULE rta_walk_function_block_fresh_origin) >>
  disch_then (qx_choose_then `source` (map_every assume_tac o CONJUNCTS)) >>
  `source = bb` by
    (`lookup_block s.vs_current_bb fn.fn_blocks = SOME source` suffices_by simp[] >>
     irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def] >>
     qpat_assum `lookup_block _ _ = SOME bb'` (mp_tac o MATCH_MP lookup_block_label) >> simp[]) >>
  qpat_x_assum `source = bb` SUBST_ALL_TAC >>
  `!i x. MEM i bb.bb_instructions /\ MEM (Var x) i.inst_operands ==>
         MEM x (fn_ir_vars fn)` by
    (rpt strip_tac >> simp[fn_ir_vars_member] >>
     qexistsl [`bb`, `i`] >> simp[] >> metis_tac[lookup_block_MEM, operand_var_in_inst_uses]) >>
  qpat_x_assum `_ \/ _` strip_assume_tac >>
  irule (BETA_RULE (Q.INST [`H` |-> `{x | ~MEM x (fn_ir_vars fn)}`,
    `R` |-> `rta_block_pair fn {x | ~MEM x (fn_ir_vars fn)}`] rta_block_prefix)) >> simp[]
  >- (qexistsl [`bb.bb_instructions`, `[]`, `[]`] >>
      simp[] >> conj_tac >- metis_tac[] >> rpt strip_tac >>
      `v.vs_inst_idx = LENGTH bb.bb_instructions` by fs[state_equiv_def] >>
      ONCE_REWRITE_TAC[exec_block_def] >> simp[get_instruction_def, result_equiv_def]) >>
  drule_all (GEN_ALL rta_walk_rewrite) >> disch_then (qx_choosel_then [`cond`, `yes`, `no`]
    (map_every assume_tac o CONJUNCTS)) >>
  `is_revert_label fn rev.bb_label` by
    (fs[wf_function_def, fn_labels_def] >> simp[is_revert_label_def] >>
     `lookup_block rev.bb_label fn.fn_blocks = SOME rev` by metis_tac[MEM_lookup_block] >>
     simp[]) >>
  qexistsl [`prefix`, `[i]`, `tail`] >>
  simp[mk_jmp_inst_def, mk_assert_inst_def, mk_iszero_inst_def] >>
  conj_tac >- metis_tac[MEM_APPEND] >>
  conj_tac >-
    (rpt strip_tac >> irule (SIMP_RULE (srw_ss()) [] (GEN_ALL rta_tail_pair)) >>
     simp[] >>
     fs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM, MEM_APPEND] >>
     metis_tac[fresh_ir_var_contract]) >>
  qpat_x_assum `_ \/ _` strip_assume_tac >> gvs[mk_iszero_inst_def, mk_assert_inst_def]
QED

Triviality rta_run_empty_revert:
  is_revert_label fn u.vs_current_bb /\ ~u.vs_halted ==>
  run_blocks (SUC n) ctx fn u =
    Abort Revert_abort (revert_state (set_returndata [] (u with vs_inst_idx := 0)))
Proof
  Cases_on `lookup_block u.vs_current_bb fn.fn_blocks` >>
  simp[is_revert_label_def, run_blocks_unfold] >> strip_tac >>
  rename1 `is_simple_revert_block bb` >>
  `?i. bb.bb_instructions = [i] /\ i.inst_opcode = REVERT /\
       i.inst_operands = [Lit 0w; Lit 0w]` by
    (fs[is_simple_revert_block_def] >>
     Cases_on `bb.bb_instructions` >> gvs[LENGTH_EQ_NUM_compute]) >>
  simp[run_block_no_phis_eq_exec_block] >>
  ONCE_REWRITE_TAC[exec_block_def] >>
  simp[get_instruction_def, step_inst_non_invoke, rta_opcode ``REVERT``,
       eval_operand_def, revert_state_def, set_returndata_def,
       stateFrameTheory.execution_frame_updates]
QED

Triviality rta_supply_same_fuel:
  !fuel ctx fn sp s t.
    wf_function fn /\ ir_supply_covers_fn sp fn /\ ~s.vs_halted /\
    state_equiv {x | ~MEM x (fn_ir_vars fn)} s t /\
    terminates (run_blocks fuel ctx fn s) ==>
    frame_result_rel (run_blocks fuel ctx fn s)
      (run_blocks fuel ctx (FST (rta_transform_function_supply sp fn)) t)
Proof
  Induct
  >- simp[Once run_blocks_def, terminates_def] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `s.vs_current_bb = t.vs_current_bb` by fs[state_equiv_def] >>
  qabbrev_tac `out = FST (rta_transform_function_supply sp fn)` >>
  `MAP (\b. b.bb_label) out.fn_blocks = MAP (\b. b.bb_label) fn.fn_blocks` by
    (fs[wf_function_def, fn_labels_def, Abbr `out`, rta_transform_function_supply_def] >>
     Cases_on `rta_transform_blocks_supply fn sp fn.fn_blocks` >>
     gvs[] >> drule_all_then (ACCEPT_TAC o CONJUNCT1) rta_transform_blocks_supply_fresh) >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- fs[run_blocks_unfold, terminates_def] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  `?bb'. lookup_block s.vs_current_bb out.fn_blocks = SOME bb'` by
    (drule lookup_block_labels_agree >>
     disch_then (qspec_then `s.vs_current_bb` mp_tac) >>
     Cases_on `lookup_block s.vs_current_bb out.fn_blocks` >> simp[]) >>
  `rta_block_pair fn {x | ~MEM x (fn_ir_vars fn)}
    (run_block fuel ctx bb s) (run_block fuel ctx bb' t)` by
    (irule (GEN_ALL rta_block_pair_supply) >>
     simp[] >> qexists_tac `sp` >> fs[Abbr `out`] >> metis_tac[]) >>
  pure_once_rewrite_tac[run_blocks_unfold] >>
  qpat_x_assum `terminates (run_blocks (SUC fuel) _ _ _)`
    (assume_tac o ONCE_REWRITE_RULE[run_blocks_unfold]) >>
  simp[]
  >- (Cases_on `run_block fuel ctx bb s` >> Cases_on `run_block fuel ctx bb' t` >>
      gvs[result_equiv_def]
      >- (drule state_equiv_halted >> strip_tac >>
          Cases_on `v.vs_halted` >> gvs[Abbr `out`]
          >- fs[frame_result_rel_def, state_equiv_def, execution_equiv_def] >>
          first_x_assum irule >> simp[] >> first_assum ACCEPT_TAC) >>
      fs[terminates_def, frame_result_rel_def, execution_equiv_def]) >>
  gvs[] >>
  Cases_on `fuel` >-
    (`run_blocks 0 ctx fn u = Error "out of fuel"` by simp[Once run_blocks_def] >>
     fs[terminates_def]) >>
  gvs[rta_run_empty_revert, frame_result_rel_def, stateFrameTheory.execution_frame_def,
       revert_state_def, set_returndata_def]
QED

Theorem rta_supply_function_frame_sim:
  wf_function fn /\ ir_supply_covers_fn sp fn /\
  fn_entry_state fn s /\ terminates (run_blocks fuel ctx fn s) ==>
  frame_result_rel (run_blocks fuel ctx fn s)
    (run_blocks fuel ctx (FST (rta_transform_function_supply sp fn)) s)
Proof
  simp[fn_entry_state_def] >> metis_tac[rta_supply_same_fuel, state_equiv_refl]
QED

Triviality rta_step_bisim:
  wf_function fn /\
  fn_pass_step rpolicy (CFP_Simple VP_RevertToAssert) observed sp fn out ==>
  fn_bisim_fuel I fn out.fpo_function
Proof
  strip_tac >> drule fn_pass_step_input_covers_fn >> strip_tac >>
  `out.fpo_function = FST (rta_transform_function_supply sp fn)` by
    (fs[fn_pass_step_def, execute_configured_fn_pass_def] >>
     Cases_on `rta_transform_function_supply sp fn` >> gvs[fn_pass_output_def]) >>
  `fn_entry_label out.fpo_function = fn_entry_label fn` by
    (simp[] >>
     Cases_on `rta_transform_blocks_supply fn sp fn.fn_blocks` >>
     fs[wf_function_def, fn_labels_def, rta_transform_function_supply_def] >>
     drule_all_then (assume_tac o CONJUNCT1) rta_transform_blocks_supply_fresh >>
     rename1 `rta_transform_blocks_supply fn sp fn.fn_blocks = (out_blocks, _)` >>
     Cases_on `out_blocks` >> Cases_on `fn.fn_blocks` >>
     gvs[fn_entry_label_def, entry_block_def]) >>
  `out.fpo_function.fn_name = fn.fn_name` by fs[fn_pass_step_def] >>
  simp[fn_bisim_fuel_def] >> rpt strip_tac >>
  irule rta_supply_function_frame_sim >> simp[]
QED

Theorem rta_whole_context_sim:
  ^(sim ``CFP_Simple VP_RevertToAssert`` [] [] [])
Proof
  strip_tac >>
  `LIST_REL (fn_bisim_fuel I) C.ctx_functions C'.ctx_functions` by
    (fs[ctx_pass_stage_def, LIST_REL_EL_EQN, EVERY_EL] >>
     rpt strip_tac >>
     qpat_x_assum `!n. _ ==> ?observed s out. fn_pass_step _ _ observed s _ out /\ _`
       (qspec_then `n` mp_tac) >> simp[] >>
     rpt strip_tac >> gvs[] >> metis_tac[rta_step_bisim]) >>
  `C'.ctx_entry = C.ctx_entry` by fs[ctx_pass_stage_def] >>
  `!fuel v t. run_context fuel C vs <> IntRet v t` by
    (rpt gen_tac >> irule run_context_not_int_ret >>
     fs[entry_fn_no_return_def]) >>
  conj_tac
  >- (simp[ctx_sim_fuel_def] >> rpt strip_tac >>
      mp_tac (BETA_RULE (Q.INST
        [`fm` |-> `I`, `Q` |-> `\s t. execution_frame t = execution_frame s`,
         `E` |-> `\fn s. T`, `retaint` |-> `F`] run_context_lift_general)) >>
      simp_tac bool_ss [lift_fuel_I, combinTheory.I_THM, arithmeticTheory.LESS_EQ_REFL] >>
      impl_tac >-
        (mp_tac (BETA_RULE (Q.INST [`fm` |-> `I`, `retaint` |-> `F`]
          run_context_lift_frame_hyps)) >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         disch_then (ACCEPT_TAC o SIMP_RULE bool_ss [combinTheory.I_THM])) >>
      simp[]) >>
  rpt strip_tac >> irule frame_result_rel_revert_payload >>
  qpat_assum `run_context fuel C vs = Abort Revert_abort s`
    (fn th => CONV_TAC (LAND_CONV (REWR_CONV (SYM th)))) >>
  mp_tac (Q.INST [`fm` |-> `I`] fn_bisim_fuel_run_context_frame) >>
  asm_simp_tac bool_ss [lift_fuel_I, combinTheory.I_THM,
     arithmeticTheory.LESS_EQ_REFL, terminates_def] >> simp[]
QED

Triviality bo_supply_entry:
  branch_opt_function_supply live_at sp fn = (fn',sp') ==>
  fn_entry_label fn' = fn_entry_label fn
Proof
  Cases_on `fn.fn_blocks` >>
  simp[branch_opt_function_supply_def, branch_opt_blocks_supply_def, AllCaseEqs()] >>
  strip_tac >> gvs[fn_entry_label_def, entry_block_def] >>
  drule branch_opt_block_supply_cases >> strip_tac >> gvs[]
QED

Triviality bo_step_bisim:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  fn_pass_step rpolicy (CFP_Simple VP_BranchOptimization) observed sp fn out ==>
  fn_bisim_fuel I fn out.fpo_function
Proof
  strip_tac >> drule fn_pass_step_input_covers_fn >> strip_tac >>
  qabbrev_tac `live_at = \l. LENGTH (live_vars_at (liveness_analyze fn) l 0)` >>
  `branch_opt_function_supply live_at sp fn = (out.fpo_function,out.fpo_supply)` by
    (fs[fn_pass_step_def, execute_configured_fn_pass_def, AllCaseEqs()] >>
     gvs[Abbr `live_at`, fn_pass_output_def]) >>
  `out.fpo_function.fn_name = fn.fn_name` by fs[fn_pass_step_def] >>
  drule bo_supply_entry >> simp[fn_bisim_fuel_def] >> rpt strip_tac >>
  irule run_blocks_frame_lift_result >> simp[] >>
  qexistsl [`state_equiv (set out.fpo_supply.irs_used_vars DIFF set sp.irs_used_vars)`,
            `set out.fpo_supply.irs_used_vars DIFF set sp.irs_used_vars`] >>
  irule branch_opt_function_supply_correct >> simp[] >> qexists_tac `live_at` >> simp[]
QED

(* From branch_opt_function_supply_correct.
   - wf_ssa: R8 at the input 45. *)
Theorem bo_whole_context_sim:
  ^(sim ``CFP_Simple VP_BranchOptimization`` [ssa] [] [])
Proof
  strip_tac >> irule context_pair_sim >> simp[] >>
  conj_tac >- fs[ctx_pass_stage_def] >>
  irule ctx_stage_fn_bisim >>
  qexistsl [`\fn. wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn`,
            `CFP_Simple VP_BranchOptimization`, `rpolicy`, `view`] >>
  rpt strip_tac >> metis_tac[bo_step_bisim]
QED

(* cse_function_correct asks for no ALLOCA, DALLOCA or BUMP, which is not a
   fact at the input 33 (R11 starts at 37).  The site facts at every frame
   entry stand in for it, in LoadElimination's form.
   - wf_ssa: R8 at the inputs 33, 52;
   - le_sites_ok: at 33 as LoadElimination's at 16 and 25; at 52 none is
     stated for the whole context, only at a stretch context.
   le_sites_ok reads the static flag through the steps of its trace. *)
Theorem cse_whole_context_sim:
  ^(sim ``CFP_CSE cutoff`` [ssa] []
     [``!stk PG G tn fn inst u.
          frame_reachable_while F (\G tn fn inst u. T) vs C stk PG G tn fn inst u /\
          fn_entry_state fn u ==> le_sites_ok C fn u``])
Proof
  cheat
QED

(* ===== Aborts related more weakly than by equal frames ===== *)

(* From mm_function_correct; its reverts agree on the payload only.
   - wf_ssa, all_reachable: R8 and R7 at the input 42;
   - the calldata bound: a fact of the call context, which every callee
     entry keeps. *)
Theorem mm_whole_context_sim:
  ^(sim ``CFP_MemMerge F`` [ssa, ``all_reachable fn``] []
     [``LENGTH vs.vs_call_ctx.cc_calldata < dimword (:256)``])
Proof
  cheat
QED

(* From ac_transform_function_correct; its aborts agree up to gas readings
   and allocations.
   - wf_ssa: R8 at the input 48;
   - ctx_labels_bound: at the O1 shape dft_ctx_labels_bound, from
     code_layout_valid; the O2 form is owed.  It covers the landed premise:
     an instruction without effects that is no PHI and has a label operand
     is no INVOKE, CODECOPY, terminator or pseudo. *)
Theorem ac_whole_context_sim:
  ^(sim ``CFP_Simple VP_AssertCombiner`` [ssa] []
     [``ctx_labels_bound C vs.vs_labels``])
Proof
  cheat
QED

(* ===== Relations of their own ===== *)

(* From fmp_prune_fn_sim, whose shape premise is o1_fn_shape: the shape here
   is the O2 one, so its proof has to be read at that.  Source and target
   of a call get the same arguments, and the entry function has no
   parameter, so the two entry relations hold at equal states.
   - wf_ssa, canonical_param_prefix: R8 and R12 at the input 55;
   - ctx_invoke_param_arity_ok: every hidden and user parameter index is
     below the number of arguments; at 55 its supplier is owed. *)
Theorem fmp_prune_whole_context_sim:
  ^(sim ``CFP_Simple VP_FmpPrune``
     [``o1_fn_shape_at ShapeO2 C fn``, ssa, ``canonical_param_prefix fn``]
     [``ctx_invoke_param_arity_ok C``] [])
Proof
  cheat
QED
