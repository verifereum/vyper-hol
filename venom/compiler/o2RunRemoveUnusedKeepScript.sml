Theory o2RunRemoveUnusedKeep
Ancestors
  o2RunAssignElimCarry o2RunStackEvents o2RunKeepBoundary o2RemoveUnusedDropRelation
  o2PassContract o1PassContract o2PtrRunDriver o2PtrRow
  pointerConfinedDefs pointerConfinedProps lowerDloadPtrClosure o1LowerDloadClosure fmpRestoreCheck fmpRestoreEraseProps
  ptrDiscipline codegenRel contextCodegenRel venomInst venomState venomExecSemantics
  o2RemoveUnusedKeepShape o2RemoveUnusedKeepOrder o2RemoveUnusedKeepDecode o2GasEventsCausal gasEvents gasEventsFuel gasCount removeUnusedGasProofs gasOracleReplay While combin removeUnusedProofs removeUnusedCarries
  venomWf cfgWf list rich_list finite_map pred_set stateFrame arithmetic
  o1ContractSimplifyCfgSrcFrame o2RunAssignElim o2Keep2Step frameReachableGasReplay dretDesugarDefs venomInstProps removeUnusedCorrectnessProofs ptrSafeRun
  makeSsaCurrentPhiBatchRuntime o1ContractSue passSharedDefs singleUseExpansionSupplySim lowerDloadReachability o1PassLift
  venomExecProofs o2FmpFrameInvariant dftRunRel
  o1FrameLockstep stateEquiv runInstsExecBlockProps irSupply venomFnInstsProofs venomWfProps
  unitMemInv lowerDloadDefs algebraicOptSupplyProofs lowerDloadSafetyAmbient
  unitShapeDefs lowerDloadConfiguredOrigins o2Keep2Access execEquivParamBase passSharedProps venomRetProps ctxLookupAgreeHelpers passSimulationDefs unitTransformDefs

Definition keep_pad_def:
  (keep_pad C Ck [] rs rs' <=> T) /\
  (keep_pad C Ck ((f,id)::evs) rs rs' <=>
     if (?fn i. lookup_function f C.ctx_functions = SOME fn /\
                MEM i (fn_insts fn) /\ i.inst_id = id /\ keep_deleted Ck fn i)
     then keep_pad C Ck evs (DROP 1 rs) rs'
     else case rs' of
            [] => rs = [] /\ keep_pad C Ck evs [] []
          | r'::rs0' => (?rs0. rs = r'::rs0 /\ keep_pad C Ck evs rs0 rs0'))
End

Definition keep_padding_def:
  keep_padding C Ck vs vs' <=>
    gas_variant vs vs' /\
    !name fn lbl fuel.
      C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
      fn_entry_label fn = SOME lbl ==>
      keep_pad C Ck
        (gas_events_blocks fuel C fn
           (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>))
        vs.vs_gas_readings vs'.vs_gas_readings
End

Definition keep_replay_def:
  keep_replay vs vs' n s t <=>
    t.vs_gas_readings =
      DROP (LENGTH vs'.vs_gas_readings - LENGTH t.vs_gas_readings)
        vs'.vs_gas_readings /\
    s.vs_gas_readings =
      DROP (LENGTH vs'.vs_gas_readings - LENGTH t.vs_gas_readings + n)
        vs.vs_gas_readings
End







Definition keep_rest_def:
  keep_rest C Ck stk fn s t <=>
    !fuel. keep_pad C Ck (stack_events_rest fuel C stk fn s)
             s.vs_gas_readings t.vs_gas_readings
End

Definition ru_keep_pair_def:
  ru_keep_pair vs vs' C Ck stk PG G tn fn i s stk' PG' G' tn' fn' j t <=>
    keep2_pair Ck keep_paired stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
    (?n. keep_replay vs vs' n s t) /\
    keep_rest C Ck stk fn s t
End

Theorem o2_shape_venom_wf:
  o1_ctx_shape_at ShapeO2 C ==> venom_wf C
Proof
  simp[o1_ctx_shape_at_def,o1_fn_shape_at_def,venom_wf_def,wf_invoke_targets_def,
       fn_invoke_ok_def,EVERY_MEM] >> metis_tac[]
QED

val removed_event = ``\ev.
  ?fn i. lookup_function (FST ev) C.ctx_functions = SOME fn /\
    MEM i (fn_insts fn) /\ i.inst_id = SND ev /\ keep_deleted Ck fn i``;

Theorem keep_pad_residual:
  !es rs rs' tail. keep_pad C Ck (es ++ tail) rs rs' ==>
    keep_pad C Ck tail (DROP (LENGTH es) rs)
      (DROP (LENGTH (FILTER (\ev. ~(^removed_event ev)) es)) rs')
Proof
  Induct >- simp[] >> gen_tac >> PairCases_on `h` >>
  rpt gen_tac >>
  PURE_REWRITE_TAC [APPEND,keep_pad_def,FILTER,pairTheory.FST,pairTheory.SND,BETA_THM,LENGTH] >>
  Cases_on `?fn i. lookup_function h0 C.ctx_functions = SOME fn /\
                    MEM i (fn_insts fn) /\ i.inst_id = h1 /\ keep_deleted Ck fn i` >>
  ASM_REWRITE_TAC [COND_CLAUSES,NOT_CLAUSES,LENGTH] >>
  strip_tac
  >- (PURE_REWRITE_TAC [ADD1,GSYM DROP_DROP_T] >>
      qpat_x_assum `!rs rs' tail. _` (qspecl_then [`DROP 1 rs`,`rs'`,`tail`] mp_tac) >>
      simp[]) >>
  Cases_on `rs'` >> fs[] >> gvs[] >>
  qpat_x_assum `!a b t. _` (qspecl_then [`[]`,`[]`,`tail`] mp_tac) >> simp[]
QED

Theorem keep_pad_prefix:
  isPREFIX evs1 evs2 /\ keep_pad C Ck evs2 rs rs' ==> keep_pad C Ck evs1 rs rs'
Proof
  qid_spec_tac `rs'` >> qid_spec_tac `rs` >> qid_spec_tac `evs2` >>
  Induct_on `evs1` >> simp[keep_pad_def] >>
  rpt gen_tac >> Cases_on `evs2` >> simp[] >>
  strip_tac >> gvs[] >> PairCases_on `h` >>
  fs[keep_pad_def] >> IF_CASES_TAC >> gvs[] >>
  Cases_on `rs'` >> Cases_on `rs` >> gvs[] >> metis_tac[]
QED

Theorem keep_rest_gas_head:
  o1_ctx_shape_at ShapeO2 C /\
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  active_inst fn i s /\ i.inst_opcode = GAS /\ ~keep_deleted Ck fn i /\
  keep_rest C Ck stk fn s t ==>
  (case s.vs_gas_readings of [] => 0w | r::_ => r) =
  (case t.vs_gas_readings of [] => 0w | r::_ => r)
Proof
  strip_tac >>
  `wf_function fn` by
    (fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >> metis_tac[lookup_function_MEM]) >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
       s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = i` by
    (irule ld_active_lookup >> fs[wf_function_def,fn_labels_def]) >>
  `get_instruction bb s.vs_inst_idx = SOME i` by simp[get_instruction_def] >>
  `!fuel. ?es. stack_events_rest fuel C stk fn s = (fn.fn_name,i.inst_id)::es` by
    (gen_tac >> Cases_on `stk` >> simp[stack_events_rest_def,frame_events_rest_def] >>
     ONCE_REWRITE_TAC [gas_events_block_def] >> simp[gas_events_step_def] >> metis_tac[]) >>
  `~(?f j. lookup_function fn.fn_name C.ctx_functions = SOME f /\
        MEM j (fn_insts f) /\ j.inst_id = i.inst_id /\ keep_deleted Ck f j)` by
    (strip_tac >> fs[] >>
     `MEM i (fn_insts fn)` by (fs[active_inst_def] >> metis_tac[venomFnInstsProofsTheory.MEM_fn_insts,EL_MEM]) >>
     `j = i` by metis_tac[ao_fn_inst_id_injective,wf_function_def] >> gvs[]) >>
  qpat_assum `!fuel. ?es. _` (qspec_then `0` strip_assume_tac) >>
  qpat_x_assum `keep_rest C Ck stk fn s t` (mp_tac o REWRITE_RULE [keep_rest_def]) >>
  disch_then (qspec_then `0` mp_tac) >> simp[keep_pad_def] >>
  Cases_on `t.vs_gas_readings` >> Cases_on `s.vs_gas_readings` >> simp[]
QED






Theorem kept_gas_replay:
  i.inst_opcode <> INVOKE ==>
  gas_replay_at (if i.inst_opcode = GAS then 1 else 0) (step_inst fuel C i) s
Proof
  strip_tac >>
  `step_inst fuel C i = step_inst_base i` by simp[FUN_EQ_THM,step_inst_non_invoke] >>
  simp[] >> Cases_on `i.inst_opcode = GAS` >> simp[gas_base_non_gas] >>
  `step_inst_base i = exec_gas i` by simp[FUN_EQ_THM,step_inst_base_def] >>
  simp[gas_exec_gas]
QED

Theorem kept_gas_step:
  i.inst_opcode <> INVOKE /\
  keep2_state_agrees fn fn' s t /\
  (!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')) /\
  (i.inst_opcode = GAS ==>
     (case s.vs_gas_readings of [] => 0w | r::_ => r) =
     (case t.vs_gas_readings of [] => 0w | r::_ => r)) ==>
  keep2_result_rel fn fn' (step_inst fuel C i s) (step_inst fuel Ck i t)
Proof
  strip_tac >>
  qabbrev_tac `n = if i.inst_opcode = GAS then 1 else 0` >>
  `gas_prefix n s.vs_gas_readings = gas_prefix n t.vs_gas_readings` by
    (Cases_on `i.inst_opcode = GAS` >> simp[Abbr `n`] >>
     Cases_on `s.vs_gas_readings` >> Cases_on `t.vs_gas_readings` >>
     PURE_REWRITE_TAC [arithmeticTheory.ONE,gas_prefix_suc,gas_prefix_zero] >> fs[]) >>
  `keep2_state_agrees fn fn'
      (s with vs_gas_readings := gas_prefix n s.vs_gas_readings)
      (t with vs_gas_readings := gas_prefix n t.vs_gas_readings)` by
    fs[keep2_state_agrees_def] >>
  qabbrev_tac `rs = step_inst fuel C i (s with vs_gas_readings := gas_prefix n s.vs_gas_readings)` >>
  qabbrev_tac `rt = step_inst fuel Ck i (t with vs_gas_readings := gas_prefix n t.vs_gas_readings)` >>
  `keep2_result_rel fn fn' rs rt` by
    (simp[Abbr `rs`,Abbr `rt`] >>
     irule keep2_idx_result >>
     `step_inst fuel Ck i (t with vs_gas_readings := gas_prefix n t.vs_gas_readings) =
      step_inst fuel C i (t with vs_gas_readings := gas_prefix n t.vs_gas_readings)` by
       simp[step_inst_non_invoke] >>
     simp[] >> irule keep2_step_result >> fs[keep2_state_agrees_def]) >>
  `gas_replay_at n (step_inst fuel C i) s /\
    gas_replay_at n (step_inst fuel Ck i) t` by simp[Abbr `n`,kept_gas_replay] >>
  qpat_x_assum `gas_replay_at n (step_inst fuel C i) s`
    (mp_tac o Q.SPEC `[]:(256 word) list` o REWRITE_RULE [gas_replay_at_def]) >>
  qpat_x_assum `gas_replay_at n (step_inst fuel Ck i) t`
    (mp_tac o Q.SPEC `[]:(256 word) list` o REWRITE_RULE [gas_replay_at_def]) >>
  PURE_REWRITE_TAC [APPEND_NIL] >>
  qpat_assum `Abbrev (rs = _)`
    (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_assum `Abbrev (rt = _)`
    (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  rpt strip_tac >>
  Cases_on `step_inst fuel C i s` >> Cases_on `rs` >> fs[lift_result_def] >>
  Cases_on `rt` >> fs[keep2_result_rel_def] >>
  Cases_on `step_inst fuel Ck i t` >> fs[lift_result_def,keep2_result_rel_def] >>
  gvs[keep2_state_agrees_def]
QED

Theorem ru_deleted_ok_state:
  (is_effect_free_op i.inst_opcode \/ i.inst_opcode = GAS) /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  (!v. MEM v i.inst_outputs ==> ~MEM v (fn_ir_vars fn')) /\
  keep2_state_agrees fn fn' s t /\ step_inst fuel C i s = OK u ==>
  keep2_state_agrees fn fn' u t
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  Cases_on `i.inst_opcode = GAS`
  >- (fs[step_inst_non_invoke,step_inst_base_def] >>
      namedCases_on `i.inst_outputs` ["","out outs"] >> gvs[exec_gas_def] >>
      Cases_on `outs` >> fs[] >>
      Cases_on `s.vs_gas_readings` >> gvs[exec_gas_def,keep2_state_lookup,
        execution_frame_def,lookup_var_def,update_var_def,FLOOKUP_UPDATE] >>
      metis_tac[]) >>
  `state_equiv (set i.inst_outputs) s u` by metis_tac[nop_removable_state_equiv] >>
  fs[state_equiv_def,execution_equiv_def,keep2_state_lookup,execution_frame_def] >>
  rpt strip_tac >> metis_tac[]
QED

Theorem ru_kept_inputs:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\ frame_reachable vs C stk PG G tn fn i s /\
  keep2_pair Ck keep_paired stk PG G tn fn i s stk' PG' G' tn' fn' j t ==>
  j = i /\ i.inst_opcode <> DRET /\
  PG = PG' /\ keep2_state_agrees fn fn' s t /\ keep2_ghosts fn fn' G tn G' tn' /\
  (!v. MEM v (fn_ir_vars fn') ==> MEM v (fn_ir_vars fn)) /\
  (!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')) /\
  (!v. MEM v i.inst_outputs ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')) /\
  (!op. MEM op i.inst_operands ==>
       eval_operand op t = eval_operand op s /\ op_prov G' op = op_prov G op /\
       op_taint tn' op = op_taint tn op)
Proof
  strip_tac >> drule frame_reachable_functions_member >> strip_tac >>
  `active_inst fn i s` by metis_tac[scfg_frame_reachable_active] >>
  `MEM i (fn_insts fn)` by (fs[active_inst_def] >> metis_tac[MEM_fn_insts,EL_MEM]) >>
  `wf_function fn /\ no_dret fn /\ ctx_wf C` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `i.inst_opcode <> DRET` by fs[no_dret_def,EVERY_MEM] >>
  fs[keep2_pair_def,keep_paired_def,keep2_frames_agree_def] >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (irule lookup_function_self >> fs[ctx_wf_def,ctx_distinct_fn_names_def,ctx_fn_names_def]) >>
  `fn' = remove_unused_function_with remove_unused_keep_alloca_op fn` by
    (qpat_assum `lookup_function fn.fn_name Ck.ctx_functions = SOME fn'` mp_tac >>
     qpat_assum `Ck = _` (fn th => PURE_REWRITE_TAC [th]) >>
     simp[lookup_function_ru_context]) >>
  `MEM j (fn_insts fn')` by (fs[active_inst_def] >> metis_tac[MEM_fn_insts,EL_MEM]) >>
  `MEM j (fn_insts fn)` by metis_tac[ru_function_inst_members] >>
  `j = i` by metis_tac[ao_fn_inst_id_injective,wf_function_def] >>
  qpat_x_assum `j = i` SUBST_ALL_TAC >>
  `!v. MEM v (fn_ir_vars fn') ==> MEM v (fn_ir_vars fn)` by
    (simp[fn_ir_vars_member] >> metis_tac[ru_function_inst_members,MEM_fn_insts,fn_insts_mem_block]) >>
  `(!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')) /\
    (!v. MEM v i.inst_outputs ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn'))` by
    metis_tac[ae_kept_vars] >>
  simp[] >> rpt strip_tac >>
  `s.vs_labels = t.vs_labels` by (fs[keep2_state_agrees_def] >> imp_res_tac execution_frame_fields >> fs[]) >>
  Cases_on `op` >> fs[eval_operand_def,op_prov_def,op_taint_def,var_taint_def,
    keep2_state_lookup,keep2_ghosts_def] >> metis_tac[]
QED

Theorem ru_step_state[local]:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\
  frame_reachable vs C stk PG G tn fn i s /\
  keep2_pair Ck keep_paired stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
  (i.inst_opcode = GAS ==>
   (case s.vs_gas_readings of [] => 0w | r::_ => r) =
   (case t.vs_gas_readings of [] => 0w | r::_ => r)) ==>
  j = i /\
  (j.inst_opcode <> INVOKE ==>
   !fuel.
     keep2_result_rel fn fn' (step_inst fuel C i s) (step_inst fuel Ck j t) /\
     (!s1 t1. step_inst fuel C i s = OK s1 /\ step_inst fuel Ck j t = OK t1 ==>
        keep2_ghosts fn fn' (step_prov PG G i s1) (step_taint i s s1 tn)
          (step_prov PG' G' j t1) (step_taint j t t1 tn')) /\
     (!h h'. step_inst fuel C i s = Halt h /\ step_inst fuel Ck j t = Halt h' ==>
        step_taint j t h' tn' with t_var := FEMPTY =
          step_taint i s h tn with t_var := FEMPTY /\
        ret_taint tn' j t = ret_taint tn i s)) /\
  (!nm ops. decode_invoke i = SOME (nm,ops) ==>
     eval_operands ops t = eval_operands ops s /\
     MAP (op_prov G') ops = MAP (op_prov G) ops)
Proof
  strip_tac >>
  drule_all ru_kept_inputs >> strip_tac >>
  qpat_x_assum `j = i` SUBST_ALL_TAC >>
  simp_tac std_ss [] >> conj_tac
  >- (strip_tac >> gen_tac >>
      `keep2_result_rel fn fn' (step_inst fuel C i s)
                               (step_inst fuel Ck i t)` by
        (irule kept_gas_step >> simp[]) >>
      conj_tac >- FIRST_ASSUM ACCEPT_TAC >> conj_tac
      >- (rpt strip_tac >>
          `keep2_state_agrees fn fn' s1 t1` by fs[keep2_result_rel_def] >>
          mp_tac (Q.INST [`fn` |-> `fn`,`fn'` |-> `fn'`,`i` |-> `i`,`j` |-> `i`,
            `f` |-> `I:operand -> operand`,`PG` |-> `PG`,
            `s` |-> `s with vs_gas_readings := []`,`t` |-> `t with vs_gas_readings := []`,
            `s1` |-> `s1 with vs_gas_readings := []`,`t1` |-> `t1 with vs_gas_readings := []`,
            `G` |-> `G`,`G'` |-> `G'`,`tn` |-> `tn`,`tn'` |-> `tn'`]
            keep2_step_ghosts) >>
          impl_tac >- (fs[keep2_state_lookup,lookup_var_def] >> metis_tac[]) >>
          simp[]) >>
      rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
      `execution_frame (h with vs_gas_readings := []) =
        execution_frame (h' with vs_gas_readings := [])` by fs[keep2_result_rel_def] >>
      `tn' with t_var := FEMPTY = tn with t_var := FEMPTY` by fs[keep2_ghosts_def] >>
      mp_tac (Q.INST [`i` |-> `i`,`j` |-> `i`,`f` |-> `I:operand -> operand`,
        `s` |-> `s with vs_gas_readings := []`,`t` |-> `t with vs_gas_readings := []`,
        `s1` |-> `h with vs_gas_readings := []`,`t1` |-> `h' with vs_gas_readings := []`,
        `tn` |-> `tn`,`tn'` |-> `tn'`] keep2_taint_step) >>
      impl_tac >- fs[keep2_state_lookup,execution_frame_def] >>
      simp[ret_taint_def] >>
      BasicProvers.EVERY_CASE_TAC >> fs[]) >>
  rpt gen_tac >> strip_tac >>
  `i.inst_operands = Label nm::ops` by
    (qpat_x_assum `decode_invoke i = SOME (nm,ops)` mp_tac >>
     Cases_on `i.inst_operands` >> simp[decode_invoke_def] >>
     Cases_on `h` >> simp[]) >>
  conj_tac
  >- (mp_tac (Q.INST [`f` |-> `I:operand -> operand`,`s` |-> `s`,`t` |-> `t`] ae_eval_operands_map) >>
      simp[] >> metis_tac[]) >>
  irule MAP_CONG >> fs[] >> metis_tac[]
QED

Theorem ru_keep_step:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o2_src_pre D lo C vs /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  frame_reachable vs C stk PG G tn fn i s /\
  keep2_pair Ck keep_paired stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
  (i.inst_opcode = GAS ==>
   (case s.vs_gas_readings of [] => 0w | r::_ => r) =
   (case t.vs_gas_readings of [] => 0w | r::_ => r)) ==>
  j = i /\
  (j.inst_opcode <> INVOKE ==>
   !fuel.
     keep2_result_rel fn fn' (step_inst fuel C i s) (step_inst fuel Ck j t) /\
     (!s1 t1. step_inst fuel C i s = OK s1 /\ step_inst fuel Ck j t = OK t1 ==>
        keep2_ghosts fn fn' (step_prov PG G i s1) (step_taint i s s1 tn)
          (step_prov PG' G' j t1) (step_taint j t t1 tn')) /\
     (!h h'. step_inst fuel C i s = Halt h /\ step_inst fuel Ck j t = Halt h' ==>
        step_taint j t h' tn' with t_var := FEMPTY =
          step_taint i s h tn with t_var := FEMPTY /\
        ret_taint tn' j t = ret_taint tn i s)) /\
  (!nm ops. decode_invoke i = SOME (nm,ops) ==>
     eval_operands ops t = eval_operands ops s /\
     MAP (op_prov G') ops = MAP (op_prov G) ops)
Proof
  metis_tac[ru_step_state,o2_src_pre_def]
QED


Theorem frame_defined_at_entry_label[local]:
  !ctx fn s0 inst s. frame_reach ctx fn s0 inst s ==>
    active_inst fn inst s /\
    (wf_function fn /\ fn_inst_wf fn /\ fn_entry_label fn = SOME s0.vs_current_bb ==>
     sue_frame_defined fn s)
Proof
  ho_match_mp_tac frame_reach_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (conj_tac >- simp[] >> strip_tac >>
      irule sue_frame_defined_enter >> simp[] >> qexists_tac `s0` >>
      simp[fn_reachable_def,strict_dom_vars_defined_entry]) 
  >- (conj_tac >- simp[] >> strip_tac >> irule sue_frame_defined_next >> metis_tac[]) >>
  conj_tac >- simp[] >> strip_tac >> irule sue_frame_defined_block >> metis_tac[]
QED

Theorem ru_frame_defined[local]:
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\f. wf_ssa f) C.ctx_functions /\
  frame_reachable vs C stk PG G tn fn i s ==>
  sue_frame_defined fn s
Proof
  strip_tac >>
  drule frame_reachable_functions_member >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    EVERY (\f. ALL_DISTINCT (MAP (\bb. bb.bb_label) f.fn_blocks)) C.ctx_functions` by
    (fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,wf_function_def,fn_labels_def,EVERY_MEM] >> metis_tac[]) >>
  drule_all ld_frame_reachable_prefix_distinct >> strip_tac >>
  `fn_entry_label fn = SOME s0.vs_current_bb` by
    (qpat_x_assum `ld_stack_origin vs C stk fn s0` mp_tac >>
     simp[Once ld_stack_origin_cases] >> rpt strip_tac >>
     gvs[setup_callee_def,AllCaseEqs(),fn_entry_label_def,entry_block_def]) >>
  drule frame_defined_at_entry_label >> strip_tac >>
  metis_tac[]
QED


Theorem ru_frame_var_defined:
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\f. wf_ssa f) C.ctx_functions /\
  frame_reachable vs C stk PG G tn fn i s /\ MEM (Var v) i.inst_operands ==>
  v IN FDOM s.vs_vars
Proof
  strip_tac >>
  `sue_frame_defined fn s` by metis_tac[ru_frame_defined] >>
  drule frame_reachable_functions_member >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ EVERY wf_function C.ctx_functions` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `active_inst fn i s` by metis_tac[scfg_frame_reachable_active] >>
  `i.inst_opcode <> PHI` by metis_tac[frame_reachable_no_phi] >>
  fs[active_inst_def,sue_frame_defined_def] >>
  irule sue_boundary_operand_defined >> metis_tac[]
QED

Theorem ru_deleted_total:
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\f. wf_ssa f) C.ctx_functions /\
  ctx_labels_bound C s.vs_labels /\
  frame_reachable vs C stk PG G tn fn i s /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  keep_deleted Ck fn i ==>
  ?u. !fuel. step_inst fuel C i s = OK u
Proof
  strip_tac >> drule frame_reachable_functions_member >> strip_tac >>
  `active_inst fn i s` by metis_tac[scfg_frame_reachable_active] >>
  `MEM i (fn_insts fn)` by (fs[active_inst_def] >> metis_tac[MEM_fn_insts,EL_MEM]) >>
  `wf_function fn /\ fn_inst_wf fn /\ ctx_wf C` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `inst_wf i` by (fs[fn_inst_wf_def] >> metis_tac[fn_insts_mem_block]) >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (irule lookup_function_self >> fs[ctx_wf_def,ctx_distinct_fn_names_def,ctx_fn_names_def]) >>
  `~MEM i (fn_insts (remove_unused_function_with remove_unused_keep_alloca_op fn))` by
    fs[keep_deleted_def,lookup_function_ru_context] >>
  mp_tac (Q.INST [`fn'` |-> `remove_unused_function_with remove_unused_keep_alloca_op fn`,
    `fn` |-> `fn`,`i` |-> `i`,`preserve` |-> `remove_unused_keep_alloca_op`] ru_deleted_opcode) >>
  impl_tac >- simp[remove_unused_keep_alloca_op_def,removeUnusedDefsTheory.remove_unused_must_preserve_op_def] >>
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `EVERY wf_function C.ctx_functions` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `i.inst_opcode <> PHI` by metis_tac[frame_reachable_no_phi] >>
  Cases_on `i.inst_opcode = GAS`
  >- (fs[inst_wf_def] >> simp[step_inst_non_invoke,step_inst_base_def,exec_gas_def] >>
      Cases_on `s.vs_gas_readings` >> Cases_on `i.inst_outputs` >> fs[LENGTH_EQ_NUM]) >>
  `is_effect_free_op i.inst_opcode` by metis_tac[] >>
  `~is_pseudo i.inst_opcode /\ i.inst_opcode <> CODECOPY` by
    (Cases_on `i.inst_opcode` >> fs[is_pseudo_def,is_effect_free_op_def] >>
     fs[keep_deleted_def,lookup_function_ru_context] >>
     metis_tac[ru_function_inst_members,is_removable_def,is_volatile_def]) >>
  `!op. MEM op i.inst_operands ==> eval_operand op s <> NONE` by
    (rpt strip_tac >> Cases_on `op` >> fs[eval_operand_def,lookup_var_def,FLOOKUP_DEF] >>
     metis_tac[ru_frame_var_defined,ctx_labels_bound_def]) >>
  simp[step_inst_non_invoke] >>
  irule effect_free_step_inst_base_ok >> simp[]
QED

Theorem ru_deleted_state_fields:
  (is_effect_free_op i.inst_opcode \/ i.inst_opcode = GAS) /\
  i.inst_opcode <> INVOKE /\ step_inst fuel C i s = OK u ==>
  u = s with <| vs_vars := u.vs_vars; vs_gas_readings := u.vs_gas_readings |>
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  Cases_on `i.inst_opcode = GAS`
  >- (fs[step_inst_non_invoke,step_inst_base_def,exec_gas_def] >>
      BasicProvers.every_case_tac >> gvs[update_var_def,venom_state_component_equality]) >>
  `state_equiv (set i.inst_outputs) s u` by metis_tac[nop_removable_state_equiv] >>
  fs[state_equiv_def,execution_equiv_def,execution_frame_def,venom_state_component_equality]
QED

Theorem ru_deleted_ghosts:
  (is_effect_free_op i.inst_opcode \/ i.inst_opcode = GAS) /\
  u = s with <|vs_vars := u.vs_vars; vs_gas_readings := u.vs_gas_readings|> /\
  keep2_ghosts fn fn' G tn G' tn' /\
  (!v. MEM v i.inst_outputs ==> ~MEM v (fn_ir_vars fn')) ==>
  keep2_ghosts fn fn' (step_prov PG G i u) (step_taint i s u tn) G' tn'
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `u.vs_allocas = s.vs_allocas /\ u.vs_fmp = s.vs_fmp` by
    (qpat_assum `u = _` (fn th => ONCE_REWRITE_TAC [th]) >> simp[]) >>
  `new_site_bytes s u = {}` by
    (simp[new_site_bytes_def,EXTENSION,FLOOKUP_DEF] >> metis_tac[]) >>
  `source_memory_write_ranges i s = [] /\
    ~MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2;MSTORE;MCOPY;ISTORE;SSTORE;TSTORE]` by
    (Cases_on `i.inst_opcode` >> fs[is_effect_free_op_def,source_memory_write_ranges_def]) >>
  `written_taint tn i s = {}` by
    (fs[] >> simp[written_taint_def] >> BasicProvers.EVERY_CASE_TAC >> fs[]) >>
  `(step_taint i s u tn) with t_var := FEMPTY = tn with t_var := FEMPTY` by
    (fs[] >> simp[step_taint_def,mem_taint_def,step_writes_def,
          store_taint_def,imm_taint_def,adopt_reset_def,range_bytes_def,taint_component_equality]) >>
  fs[keep2_ghosts_def,step_prov_def,step_taint_def,FLOOKUP_set_prov,FLOOKUP_set_var_taint] >>
  rpt strip_tac >> Cases_on `MEM v i.inst_outputs` >> gvs[] >> metis_tac[]
QED

Theorem ru_stutter_state:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  ctx_labels_bound C s.vs_labels /\
  frame_reachable vs C stk PG G tn fn i s /\ active_inst fn i s /\
  keep_deleted Ck fn i /\
  keep2_frames_agree Ck keep_paired stk PG G tn fn i s stk' PG' G' tn' fn' j t ==>
  ?s1. (!fuel. step_inst fuel C i s = OK s1) /\
       s1 = s with <| vs_vars := s1.vs_vars;
                      vs_gas_readings := s1.vs_gas_readings |> /\
       !i2. active_inst fn i2 (s1 with vs_inst_idx := SUC s.vs_inst_idx) ==>
            keep2_frames_agree Ck keep_paired stk PG
              (step_prov PG G i s1) (step_taint i s s1 tn) fn i2
              (s1 with vs_inst_idx := SUC s.vs_inst_idx)
              stk' PG' G' tn' fn' j t
Proof
  strip_tac >> drule_all ru_deleted_total >> strip_tac >>
  drule frame_reachable_functions_member >> strip_tac >>
  `MEM i (fn_insts fn)` by (fs[active_inst_def] >> metis_tac[MEM_fn_insts,EL_MEM]) >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ ctx_wf C` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (irule lookup_function_self >> fs[ctx_wf_def,ctx_distinct_fn_names_def,ctx_fn_names_def]) >>
  fs[keep2_frames_agree_def] >>
  `fn' = remove_unused_function_with remove_unused_keep_alloca_op fn` by
    (qpat_assum `lookup_function fn.fn_name Ck.ctx_functions = SOME fn'` mp_tac >>
     qpat_assum `Ck = _` (fn th => PURE_REWRITE_TAC [th]) >> simp[lookup_function_ru_context]) >>
  `~MEM i (fn_insts fn')` by fs[keep_deleted_def] >>
  `!v. MEM v i.inst_outputs ==> ~MEM v (fn_ir_vars fn')` by metis_tac[ru_deleted_outputs] >>
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
    (is_effect_free_op i.inst_opcode \/ i.inst_opcode = GAS)` by
    (mp_tac (Q.INST [`fn` |-> `fn`,`fn'` |-> `fn'`,`i` |-> `i`,
        `preserve` |-> `remove_unused_keep_alloca_op`] ru_deleted_opcode) >>
     simp[remove_unused_keep_alloca_op_def,removeUnusedDefsTheory.remove_unused_must_preserve_op_def]) >>
  
  `u = s with <|vs_vars := u.vs_vars; vs_gas_readings := u.vs_gas_readings|>` by
     metis_tac[ru_deleted_state_fields] >>
  `keep2_state_agrees fn fn' u t` by metis_tac[ru_deleted_ok_state] >>
  `keep2_ghosts fn fn' (step_prov PG G i u) (step_taint i s u tn) G' tn'` by
     metis_tac[ru_deleted_ghosts] >>
  `keep2_state_agrees fn fn' (u with vs_inst_idx := SUC s.vs_inst_idx) t` by
    (qpat_x_assum `keep2_state_agrees fn fn' u t` mp_tac >>
     PURE_REWRITE_TAC [keep2_state_agrees_def,execution_frame_def] >> simp[]) >>
  rpt strip_tac >> metis_tac[]
QED

Theorem ru_keep_stutter:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o2_src_pre D lo C vs /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  ctx_labels_bound C s.vs_labels /\
  frame_reachable vs C stk PG G tn fn i s /\ active_inst fn i s /\
  keep_deleted Ck fn i /\
  keep2_frames_agree Ck keep_paired stk PG G tn fn i s stk' PG' G' tn' fn' j t ==>
  ?s1. (!fuel. step_inst fuel C i s = OK s1) /\
       s1 = s with <| vs_vars := s1.vs_vars;
                      vs_gas_readings := s1.vs_gas_readings |> /\
       !i2. active_inst fn i2 (s1 with vs_inst_idx := SUC s.vs_inst_idx) ==>
            keep2_frames_agree Ck keep_paired stk PG
              (step_prov PG G i s1) (step_taint i s s1 tn) fn i2
              (s1 with vs_inst_idx := SUC s.vs_inst_idx)
              stk' PG' G' tn' fn' j t
Proof
  metis_tac[ru_stutter_state,o2_src_pre_def]
QED

Theorem ru_keep_stop_transfer:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o2_src_pre D lo C vs /\ EVERY (\fn. wf_ssa fn) C.ctx_functions ==>
  stop_transfer_prefix (\G tn fn i s. ~decode_stop G tn fn s) vs C keep_paired
    (keep_deleted Ck) (keep2_frames_agree Ck keep_paired)
Proof
  metis_tac[ru_stop_transfer_shape,o2_src_pre_def]
QED

val kept = ``\i. MEM i (fn_insts fn')``;

Theorem ru_keep2_update[local]:
  keep2_state_agrees fn fn' s t ==>
  keep2_state_agrees fn fn' (update_var v w s) (update_var v w t)
Proof
  simp[keep2_state_lookup,update_var_def,execution_frame_def,lookup_var_def,FLOOKUP_UPDATE]
QED

Theorem ru_keep2_update_dead[local]:
  keep2_state_agrees fn fn' s t /\ ~MEM v (fn_ir_vars fn') ==>
  keep2_state_agrees fn fn' (update_var v w s) t
Proof
  simp[keep2_state_lookup,update_var_def,execution_frame_def,lookup_var_def,FLOOKUP_UPDATE] >>
  metis_tac[]
QED

Theorem ru_phi_eval_agree[local]:
  keep2_state_agrees fn fn' s t /\ MEM i (fn_insts fn) /\ MEM i (fn_insts fn') ==>
  eval_one_phi s i = eval_one_phi t i
Proof
  strip_tac >>
  `(!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn'))` by
    (simp[fn_ir_vars_member] >> metis_tac[fn_insts_mem_block,operand_var_in_inst_uses]) >>
  `s.vs_prev_bb = t.vs_prev_bb /\ s.vs_labels = t.vs_labels` by
    fs[keep2_state_lookup,execution_frame_def] >>
  `!op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op t` by
    (rpt strip_tac >> Cases_on `op` >> fs[eval_operand_def,keep2_state_lookup] >> metis_tac[]) >>
  simp[eval_one_phi_def] >>
  Cases_on `i.inst_outputs` >> simp[] >> Cases_on `t'` >> simp[] >>
  Cases_on `t.vs_prev_bb` >> simp[] >>
  Cases_on `resolve_phi x i.inst_operands` >> simp[] >>
  metis_tac[resolve_phi_MEM]
QED

Theorem ru_phi_filter[local]:
  !xs s t u.
    (!i j. i < j /\ j < LENGTH xs /\ (EL j xs).inst_opcode = PHI ==>
          (EL i xs).inst_opcode = PHI) /\
    EVERY (\i. MEM i (fn_insts fn)) xs /\
    (!i v. MEM i xs /\ ~MEM i (fn_insts fn') /\ MEM v i.inst_outputs ==>
       ~MEM v (fn_ir_vars fn')) /\
    keep2_state_agrees fn fn' s t /\ eval_phis s xs = OK u ==>
    ?v. eval_phis t (FILTER ^kept xs) = OK v /\ keep2_state_agrees fn fn' u v
Proof
  Induct >- (simp[eval_phis_def] >> metis_tac[]) >>
  simp_tac std_ss [EVERY_DEF,FILTER] >> rpt gen_tac >> strip_tac >>
  Cases_on `h.inst_opcode = PHI`
  >- (fs[eval_phis_def] >>
      Cases_on `eval_one_phi s h` >> fs[] >> PairCases_on `x` >> fs[] >>
      Cases_on `eval_phis s xs` >> fs[] >>
      rename1 `eval_phis s xs = OK z` >>
      `?z'. eval_phis t (FILTER ^kept xs) = OK z' /\ keep2_state_agrees fn fn' z z'` by
        (qpat_assum `!ss tt uu. _` (qspecl_then [`s`,`t`,`z`] mp_tac) >>
         impl_tac >- (simp[] >> conj_tac >- (rpt strip_tac >>
           qpat_assum `!i j. i < j /\ _ ==> _` (qspecl_then [`SUC i`,`SUC j`] mp_tac) >>
           simp[EL_CONS]) >> metis_tac[]) >> simp[]) >>
      Cases_on `MEM h (fn_insts fn')`
      >- (`eval_one_phi t h = SOME (x0,x1)` by metis_tac[ru_phi_eval_agree] >>
          simp[eval_phis_def] >> metis_tac[ru_keep2_update]) >>
      simp[] >> `~MEM x0 (fn_ir_vars fn')` by
        metis_tac[eval_one_phi_output_mem,MEM] >>
      metis_tac[ru_keep2_update_dead]) >>
  fs[eval_phis_def] >>
  Cases_on `MEM h (fn_insts fn')` >> simp[eval_phis_def] >>
  `eval_phis t (FILTER ^kept xs) = OK t` by
    (irule eval_phis_filter_no_phi >> rpt strip_tac >>
     qpat_assum `!i j. i < j /\ _ ==> _` (qspecl_then [`0`,`SUC i`] mp_tac) >> simp[EL_CONS]) >>
  metis_tac[]
QED

Theorem ru_phi_suffix_filter[local]:
  !xs P.
    (!i j. i < j /\ j < LENGTH xs /\ (EL j xs).inst_opcode = PHI ==>
           (EL i xs).inst_opcode = PHI) ==>
    DROP (phi_prefix_length (FILTER P xs)) (FILTER P xs) =
    FILTER P (DROP (phi_prefix_length xs) xs)
Proof
  Induct >> simp[phi_prefix_length_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `h.inst_opcode = PHI`
  >- (Cases_on `P h` >> simp[phi_prefix_length_def] >>
      first_x_assum irule >> rpt strip_tac >>
      qpat_assum `!i j. _` (qspecl_then [`SUC i`,`SUC j`] mp_tac) >> simp[EL_CONS]) >>
  Cases_on `P h` >> simp[phi_prefix_length_def] >>
  `phi_prefix_length (FILTER P xs) = 0` suffices_by simp[] >>
  irule no_phis_phi_prefix_length_zero >> simp[EVERY_FILTER,EVERY_EL] >>
  rpt strip_tac >> qpat_assum `!i j. _` (qspecl_then [`0`,`SUC n`] mp_tac) >> simp[EL_CONS]
QED

Theorem ru_ordinary_pad[local]:
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  lookup_function fn.fn_name Ck.ctx_functions = SOME fn' /\ wf_function fn /\
  MEM i (fn_insts fn) /\ MEM i (fn_insts fn') /\ i.inst_opcode <> INVOKE /\
  keep_pad C Ck (gas_events_step fuel C fn.fn_name i s ++ tail) rs rt ==>
  (i.inst_opcode = GAS ==>
    (case rs of [] => 0w | r::_ => r) = (case rt of [] => 0w | r::_ => r)) /\
  keep_pad C Ck tail (DROP (if i.inst_opcode = GAS then 1 else 0) rs)
                    (DROP (if i.inst_opcode = GAS then 1 else 0) rt)
Proof
  strip_tac >>
  `~(?j. MEM j (fn_insts fn) /\ j.inst_id = i.inst_id /\ keep_deleted Ck fn j)` by
    (strip_tac >> `j = i` by metis_tac[ao_fn_inst_id_injective,wf_function_def] >>
     fs[keep_deleted_def] >> metis_tac[]) >>
  Cases_on `i.inst_opcode = GAS`
  >- (qpat_x_assum `keep_pad _ _ _ rs rt` mp_tac >>
      ASM_REWRITE_TAC [gas_events_step_def,APPEND,COND_CLAUSES] >>
      simp[keep_pad_def] >>
      Cases_on `rt` >> simp[] >> strip_tac >> simp[]) >>
  qpat_x_assum `keep_pad _ _ _ rs rt` mp_tac >> ASM_REWRITE_TAC [gas_events_step_def,COND_CLAUSES,APPEND] >> simp[]
QED

Theorem ru_deleted_pad[local]:
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  lookup_function fn.fn_name Ck.ctx_functions = SOME fn' /\ wf_function fn /\
  MEM i (fn_insts fn) /\ ~MEM i (fn_insts fn') /\ i.inst_opcode <> INVOKE /\
  keep_pad C Ck (gas_events_step fuel C fn.fn_name i s ++ tail) rs rt ==>
  keep_pad C Ck tail (DROP (if i.inst_opcode = GAS then 1 else 0) rs) rt
Proof
  strip_tac >>
  `?j. MEM j (fn_insts fn) /\ j.inst_id = i.inst_id /\ keep_deleted Ck fn j` by
    (qexists_tac `i` >> simp[keep_deleted_def]) >>
  Cases_on `i.inst_opcode = GAS`
  >- (qpat_x_assum `keep_pad _ _ _ rs rt` mp_tac >>
      ASM_REWRITE_TAC [gas_events_step_def,APPEND,COND_CLAUSES] >>
      simp[keep_pad_def] >> metis_tac[]) >>
  qpat_x_assum `keep_pad _ _ _ rs rt` mp_tac >> ASM_REWRITE_TAC [gas_events_step_def,COND_CLAUSES,APPEND] >> simp[]
QED

val tail_rel = ``\r r'.
  lift_result (\u v. keep_pad C Ck tail u.vs_gas_readings v.vs_gas_readings)
              (\u v. keep_pad C Ck tail u.vs_gas_readings v.vs_gas_readings)
              (\u v. keep_pad C Ck tail u.vs_gas_readings v.vs_gas_readings) r r'``;

Theorem ru_ordinary_sim[local]:
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  lookup_function fn.fn_name Ck.ctx_functions = SOME fn' /\ wf_function fn /\
  MEM i (fn_insts fn) /\ MEM i (fn_insts fn') /\ i.inst_opcode <> INVOKE /\
  keep2_state_agrees fn fn' s t /\
  keep_pad C Ck (gas_events_step fuel C fn.fn_name i s ++ tail)
    s.vs_gas_readings t.vs_gas_readings ==>
  keep2_result_rel fn fn' (step_inst fuel C i s) (step_inst fuel Ck i t) /\
  ^tail_rel (step_inst fuel C i s) (step_inst fuel Ck i t)
Proof
  strip_tac >> drule_all ru_ordinary_pad >> strip_tac >>
  `!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')` by
    (simp[fn_ir_vars_member] >> metis_tac[fn_insts_mem_block,operand_var_in_inst_uses]) >>
  `keep2_result_rel fn fn' (step_inst fuel C i s) (step_inst fuel Ck i t)` by
    (irule kept_gas_step >> simp[]) >> simp[] >>
  `gas_count_suffix (if i.inst_opcode = GAS then 1 else 0) s (step_inst fuel C i s) /\
   gas_count_suffix (if i.inst_opcode = GAS then 1 else 0) t (step_inst fuel Ck i t)` by
    metis_tac[kept_gas_replay,gas_replay_at_suffix] >>
  Cases_on `step_inst fuel C i s` >> Cases_on `step_inst fuel Ck i t` >>
  fs[keep2_result_rel_def,gas_count_suffix_def,lift_result_def]
QED

Theorem ru_keep2_idx[local]:
  keep2_state_agrees fn fn' s t ==>
  keep2_state_agrees fn fn' (s with vs_inst_idx := a) (t with vs_inst_idx := b)
Proof
  simp[keep2_state_lookup,execution_frame_def,lookup_var_def]
QED

Theorem ru_get_drop[local]:
  get_instruction bb k = SOME i <=>
  ?xs. DROP k bb.bb_instructions = i::xs
Proof
  simp[get_instruction_def] >> EQ_TAC >> strip_tac
  >- (qexists_tac `DROP (SUC k) bb.bb_instructions` >> simp[DROP_CONS_EL]) >>
  Cases_on `k < LENGTH bb.bb_instructions` >> fs[DROP_EQ_NIL,DROP_CONS_EL] >> metis_tac[DROP_EQ_NIL,NOT_CONS_NIL,NOT_LESS]
QED

Theorem ru_kept_setup[local]:
  keep2_state_agrees fn fn' s t /\
  fn_entry_label g = fn_entry_label g' /\ setup_callee g args s = SOME u ==>
  ?v. setup_callee g' args t = SOME v /\ keep2_state_agrees g g' u v /\
      u.vs_gas_readings = s.vs_gas_readings /\ v.vs_gas_readings = t.vs_gas_readings
Proof
  strip_tac >>
  fs[setup_callee_def,fn_entry_label_def,entry_block_def] >>
  Cases_on `g.fn_blocks` >> fs[] >> Cases_on `g'.fn_blocks` >> fs[] >> gvs[] >>
  fs[keep2_state_lookup,execution_frame_def,lookup_var_def]
QED

Theorem ru_keep2_bind[local]:
  keep2_state_agrees fn fn' s t /\ bind_outputs outs vals s = SOME u ==>
  ?v. bind_outputs outs vals t = SOME v /\ keep2_state_agrees fn fn' u v /\
      u.vs_gas_readings = s.vs_gas_readings /\ v.vs_gas_readings = t.vs_gas_readings
Proof
  `!xs s t. keep2_state_agrees fn fn' s t ==>
    keep2_state_agrees fn fn'
      (FOLDL (\s' (out,w). update_var out w s') s xs)
      (FOLDL (\s' (out,w). update_var out w s') t xs)` by
    (Induct >> simp[] >> gen_tac >> PairCases_on `h` >> simp[] >> metis_tac[ru_keep2_update]) >>
  strip_tac >> simp[bind_outputs_def] >> fs[bind_outputs_def] >>
  gvs[SIMP_RULE (srw_ss()) [] gas_fold_updates_readings] >> metis_tac[]
QED

Theorem ru_keep2_merge[local]:
  keep2_state_agrees fn fn' s t /\
  execution_frame (u with vs_gas_readings := []) =
    execution_frame (v with vs_gas_readings := []) ==>
  keep2_state_agrees fn fn'
    (adopt_return_fmp ret (merge_callee_state s u))
    (adopt_return_fmp ret (merge_callee_state t v))
Proof
  Cases_on `ret.iret_adopt_fmp` >>
  simp[keep2_state_lookup,merge_callee_state_def,adopt_return_fmp_def,
       execution_frame_def,lookup_var_def]
QED

Theorem ru_invoke_operands[local]:
  MEM i (fn_insts fn) /\ MEM i (fn_insts fn') /\
  keep2_state_agrees fn fn' s t /\ decode_invoke i = SOME (nm,ops) ==>
  eval_operands ops s = eval_operands ops t
Proof
  strip_tac >>
  `i.inst_operands = Label nm::ops` by
    (qpat_x_assum `decode_invoke i = _` mp_tac >> Cases_on `i.inst_operands` >>
     simp[decode_invoke_def] >> Cases_on `h` >> simp[]) >>
  `!v. MEM (Var v) ops ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')` by
    (simp[fn_ir_vars_member] >> metis_tac[fn_insts_mem_block,operand_var_in_inst_uses,MEM]) >>
  `s.vs_labels = t.vs_labels` by fs[keep2_state_lookup,execution_frame_def] >>
  mp_tac (Q.INST [`f` |-> `I:operand -> operand`,`s` |-> `t`,`t` |-> `s`]
    ae_eval_operands_map) >> disch_then (qspec_then `ops` mp_tac) >> simp[] >> disch_then irule >>
  rpt strip_tac >> Cases_on `op` >> fs[eval_operand_def,keep2_state_lookup] >> metis_tac[]
QED

val wf_ru_ctx = ``Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
    venom_wf C /\ EVERY (\f. wf_ssa f) C.ctx_functions``;
val ru_sim_fn = ``lookup_function owner C.ctx_functions = SOME fn /\
    lookup_function owner Ck.ctx_functions = SOME fn' /\
    fn' = remove_unused_function_with remove_unused_keep_alloca_op fn``;
val ru_sim_result = ``\r r'. keep2_result_rel fn fn' r r' /\ ^tail_rel r r'``;

Theorem ru_keep_sim_mutual[local]:
  (!fuel C owner i s. !Ck fn fn' t tail.
    ^wf_ru_ctx /\ ^ru_sim_fn /\ MEM i (fn_insts fn) /\ MEM i (fn_insts fn') /\
    keep2_state_agrees fn fn' s t /\
    keep_pad C Ck (gas_events_step fuel C owner i s ++ tail)
      s.vs_gas_readings t.vs_gas_readings /\
    ~(?e. step_inst fuel C i s = Error e) ==>
    ^ru_sim_result (step_inst fuel C i s) (step_inst fuel Ck i t)) /\
  (!fuel C owner bb s. !Ck fn fn' bb' t tail.
    ^wf_ru_ctx /\ ^ru_sim_fn /\ MEM bb fn.fn_blocks /\
    DROP t.vs_inst_idx bb'.bb_instructions =
      FILTER ^kept (DROP s.vs_inst_idx bb.bb_instructions) /\
    keep2_state_agrees fn fn' s t /\
    keep_pad C Ck (gas_events_block fuel C owner bb s ++ tail)
      s.vs_gas_readings t.vs_gas_readings /\
    ~(?e. exec_block fuel C bb s = Error e) ==>
    ^ru_sim_result (exec_block fuel C bb s) (exec_block fuel Ck bb' t)) /\
  (!fuel C fn s. !Ck fn' t tail.
    ^wf_ru_ctx /\
    lookup_function fn.fn_name C.ctx_functions = SOME fn /\
    fn' = remove_unused_function_with remove_unused_keep_alloca_op fn /\
    keep2_state_agrees fn fn' s t /\
    keep_pad C Ck (gas_events_blocks fuel C fn s ++ tail)
      s.vs_gas_readings t.vs_gas_readings /\
    ~(?e. run_blocks fuel C fn s = Error e) ==>
    ^ru_sim_result (run_blocks fuel C fn s) (run_blocks fuel Ck fn' t))
Proof
  ho_match_mp_tac gas_events_defs_ind >> rpt conj_tac
  >- suspend "step"
  >- suspend "block"
  >> suspend "blocks"
QED

Resume ru_keep_sim_mutual[step]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  simp_tac std_ss [BETA_THM] >>
  `owner = fn.fn_name` by metis_tac[lookup_function_selected_name] >>
  `wf_function fn` by (fs[venom_wf_def,EVERY_MEM] >> metis_tac[lookup_function_MEM]) >>
  Cases_on `i.inst_opcode = INVOKE`
  >- suspend "invoke" >>
  irule (SIMP_RULE std_ss [BETA_THM] ru_ordinary_sim) >> metis_tac[]
QED

Resume ru_keep_sim_mutual[invoke]:
  qpat_x_assum `~(?e. step_inst _ _ _ _ = Error e)` mp_tac >>
  ONCE_REWRITE_TAC [step_inst_def] >> simp[] >>
  Cases_on `decode_invoke i` >> simp[] >> PairCases_on `x` >> simp[] >>
  Cases_on `lookup_function x0 C.ctx_functions` >> simp[] >>
  rename1 `lookup_function x0 C.ctx_functions = SOME g` >>
  Cases_on `eval_operands x1 s` >> simp[] >>
  rename1 `eval_operands x1 s = SOME args` >>
  Cases_on `setup_callee g args s` >> simp[] >>
  rename1 `setup_callee g args s = SOME u` >> strip_tac >>
  `g.fn_name = x0` by metis_tac[lookup_function_selected_name] >>
  qabbrev_tac `g' = remove_unused_function_with remove_unused_keep_alloca_op g` >>
  `lookup_function x0 Ck.ctx_functions = SOME g'` by
    simp[lookup_function_ru_context,Abbr `g'`] >>
  `eval_operands x1 t = SOME args` by metis_tac[ru_invoke_operands] >>
  `fn_entry_label g = fn_entry_label g'` by simp[Abbr `g'`,ru_function_entry_label] >>
  drule_all ru_kept_setup >> strip_tac >>
  rename1 `setup_callee g' args t = SOME v` >>
  `keep_pad C Ck (gas_events_blocks fuel C g u ++ tail) u.vs_gas_readings v.vs_gas_readings` by
    (qpat_x_assum `keep_pad _ _ _ _ _` mp_tac >>
     simp[gas_events_step_def]) >>
  `~(?e. run_blocks fuel C g u = Error e)` by
    (strip_tac >> fs[]) >>
  `keep2_result_rel g g' (run_blocks fuel C g u) (run_blocks fuel Ck g' v) /\
   ^tail_rel (run_blocks fuel C g u) (run_blocks fuel Ck g' v)` by
    (first_x_assum (qspecl_then [`(x0,x1)`,`x0`,`x1`,`g`,`args`,`u`] mp_tac) >>
     impl_tac >- simp[] >>
     disch_then (qspecl_then [`Ck`,`g'`,`v`,`tail`] mp_tac) >>
     impl_tac >- (simp_tac std_ss [Abbr `g'`] >> metis_tac[]) >>
     simp_tac std_ss [BETA_THM]) >>
  qpat_x_assum `Ck = remove_unused_context_with _ _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  qpat_x_assum `fn' = remove_unused_function_with _ _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  ONCE_REWRITE_TAC [step_inst_def] >> simp[] >>
  Cases_on `run_blocks fuel C g u` >> Cases_on `run_blocks fuel Ck g' v` >>
  fs[keep2_result_rel_def,lift_result_def] >>
  suspend "return"
QED

Resume ru_keep_sim_mutual[return]:
  rename1 `run_blocks fuel C g u = IntRet ret us` >>
  rename1 `run_blocks fuel Ck g' v = IntRet ret' vt` >>
  qpat_x_assum `ret = ret'` (SUBST_ALL_TAC o SYM) >>
  qabbrev_tac `a = adopt_return_fmp ret (merge_callee_state s us)` >>
  qabbrev_tac `b = adopt_return_fmp ret (merge_callee_state t vt)` >>
  `keep2_state_agrees fn fn' a b` by
    (simp[Abbr `a`,Abbr `b`] >> irule ru_keep2_merge >> fs[execution_frame_def]) >>
  Cases_on `bind_outputs i.inst_outputs ret.iret_values a` >> fs[] >>
  rename1 `bind_outputs _ _ a = SOME post` >>
  drule_all ru_keep2_bind >> strip_tac >>
  `a.vs_gas_readings = us.vs_gas_readings /\ b.vs_gas_readings = vt.vs_gas_readings` by
    simp[Abbr `a`,Abbr `b`] >>
  simp[keep2_result_rel_def,lift_result_def] >> metis_tac[]
QED

Resume ru_keep_sim_mutual[block]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  simp_tac std_ss [BETA_THM] >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn` by
    (fs[venom_wf_def,EVERY_MEM] >> metis_tac[lookup_function_MEM]) >>
  `owner = fn.fn_name` by metis_tac[lookup_function_selected_name] >>
  Cases_on `get_instruction bb s.vs_inst_idx`
  >- (qpat_x_assum `~(?e. exec_block _ _ _ _ = Error e)` mp_tac >>
      ONCE_REWRITE_TAC [exec_block_def] >> simp[]) >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  `DROP s.vs_inst_idx bb.bb_instructions = i::DROP (SUC s.vs_inst_idx) bb.bb_instructions` by
    fs[get_instruction_def,DROP_CONS_EL] >>
  `MEM i (fn_insts fn)` by
    (fs[get_instruction_def] >> metis_tac[MEM_fn_insts,EL_MEM]) >>
  qabbrev_tac `next = DROP (SUC s.vs_inst_idx) bb.bb_instructions` >>
  `gas_events_block fuel C owner bb s =
    gas_events_step fuel C owner i s ++
    (case step_inst fuel C i s of OK z =>
      if is_terminator i.inst_opcode then []
      else gas_events_block fuel C owner bb (z with vs_inst_idx := SUC s.vs_inst_idx)
     | _ => [])` by metis_tac[gas_events_block_at] >>
  `exec_block fuel C bb s =
    case step_inst fuel C i s of OK z =>
      if is_terminator i.inst_opcode then if z.vs_halted then Halt z else OK z
      else exec_block fuel C bb (z with vs_inst_idx := SUC s.vs_inst_idx)
    | Halt z => Halt z | Abort a z => Abort a z | IntRet ret z => IntRet ret z
    | Error e => Error e` by
    (CONV_TAC (LHS_CONV (REWR_CONV exec_block_def)) >> simp[]) >>
  `~(?e. step_inst fuel C i s = Error e)` by (strip_tac >> fs[]) >>
  Cases_on `MEM i (fn_insts fn')`
  >- suspend "block_kept"
  >> suspend "block_deleted"
QED

Resume ru_keep_sim_mutual[block_kept]:
  `DROP t.vs_inst_idx bb'.bb_instructions = i::FILTER ^kept next` by
    (qpat_x_assum `DROP t.vs_inst_idx _ = _` mp_tac >>
     qpat_assum `DROP s.vs_inst_idx _ = _` (fn th => PURE_REWRITE_TAC [th]) >>
     simp[Abbr `next`]) >>
  `get_instruction bb' t.vs_inst_idx = SOME i` by metis_tac[ru_get_drop] >>
  `DROP (SUC t.vs_inst_idx) bb'.bb_instructions = FILTER ^kept next` by
    (fs[get_instruction_def] >> metis_tac[DROP_CONS_EL,CONS_11]) >>
  qabbrev_tac `rest = (case step_inst fuel C i s of OK z =>
      if is_terminator i.inst_opcode then []
      else gas_events_block fuel C owner bb (z with vs_inst_idx := SUC s.vs_inst_idx)
     | _ => []) ++ tail` >>
  `keep_pad C Ck (gas_events_step fuel C owner i s ++ rest)
    s.vs_gas_readings t.vs_gas_readings` by
    (qpat_x_assum `keep_pad _ _ (gas_events_block _ _ _ _ _ ++ _) _ _` mp_tac >>
     qpat_assum `gas_events_block fuel C owner bb s = _` (fn th => PURE_REWRITE_TAC [th]) >>
     simp[Abbr `rest`,APPEND_ASSOC]) >>
  `keep2_result_rel fn fn' (step_inst fuel C i s) (step_inst fuel Ck i t) /\
    lift_result (\u v. keep_pad C Ck rest u.vs_gas_readings v.vs_gas_readings)
                (\u v. keep_pad C Ck rest u.vs_gas_readings v.vs_gas_readings)
                (\u v. keep_pad C Ck rest u.vs_gas_readings v.vs_gas_readings)
      (step_inst fuel C i s) (step_inst fuel Ck i t)` by
    (first_x_assum (qspec_then `i` mp_tac) >>
     impl_tac >- simp[] >>
     disch_then (qspecl_then [`Ck`,`fn`,`fn'`,`t`,`rest`] mp_tac) >>
     impl_tac >- (simp_tac std_ss [] >> metis_tac[]) >>
     simp_tac std_ss [BETA_THM]) >>
  `exec_block fuel Ck bb' t =
    case step_inst fuel Ck i t of OK z =>
      if is_terminator i.inst_opcode then if z.vs_halted then Halt z else OK z
      else exec_block fuel Ck bb' (z with vs_inst_idx := SUC t.vs_inst_idx)
    | Halt z => Halt z | Abort a z => Abort a z | IntRet ret z => IntRet ret z
    | Error e => Error e` by
    (CONV_TAC (LHS_CONV (REWR_CONV exec_block_def)) >> simp[]) >>
  qpat_x_assum `Ck = remove_unused_context_with _ _`
    (fn th => PURE_REWRITE_TAC [GSYM th] >>
      ASSUME_TAC (CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def)) th)) >>
  qpat_x_assum `fn' = remove_unused_function_with _ _`
    (fn th => PURE_REWRITE_TAC [GSYM th] >>
      ASSUME_TAC (CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def)) th)) >>
  qpat_assum `exec_block fuel C bb s = _` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `exec_block fuel Ck bb' t = _` (fn th => PURE_REWRITE_TAC [th]) >>
  Cases_on `step_inst fuel C i s` >> Cases_on `step_inst fuel Ck i t` >>
  fs[keep2_result_rel_def,lift_result_def,Abbr `rest`] >>
  fs[keep2_result_rel_def,lift_result_def] >>
  rename1 `step_inst fuel _ i s = OK u` >>
  rename1 `step_inst fuel _ i t = OK v` >>
  `u.vs_halted = v.vs_halted` by fs[keep2_state_lookup,execution_frame_def] >>
  Cases_on `is_terminator i.inst_opcode` >> fs[]
  >- (Cases_on `v.vs_halted` >> fs[keep2_result_rel_def,lift_result_def,keep2_state_lookup]) >>
  qabbrev_tac `u1 = u with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `v1 = v with vs_inst_idx := SUC t.vs_inst_idx` >>
  `keep2_state_agrees fn fn' u1 v1` by metis_tac[ru_keep2_idx,markerTheory.Abbrev_def] >>
  `DROP v1.vs_inst_idx bb'.bb_instructions =
    FILTER ^kept (DROP u1.vs_inst_idx bb.bb_instructions)` by
    simp[Abbr `u1`,Abbr `v1`,Abbr `next`] >>
  `keep_pad C Ck (gas_events_block fuel C owner bb u1 ++ tail)
    u1.vs_gas_readings v1.vs_gas_readings` by (simp[Abbr `u1`,Abbr `v1`] >> metis_tac[]) >>
  qpat_assum `!bb'' t' tail'. _` (qspecl_then [`bb'`,`v1`,`tail`] mp_tac) >>
  impl_tac >-
    (fs[Abbr `u1`,Abbr `v1`,Abbr `Ck`,Abbr `fn'`,Abbr `next`] >> metis_tac[]) >>
  simp[Abbr `u1`,Abbr `v1`,Abbr `Ck`,Abbr `fn'`]

QED

Resume ru_keep_sim_mutual[block_deleted]:
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE` by
    (mp_tac (Q.INST [`preserve` |-> `remove_unused_keep_alloca_op`,
          `fn` |-> `fn`,`fn'` |-> `fn'`,`i` |-> `i`] ru_deleted_opcode) >>
     simp[remove_unused_keep_alloca_op_def,removeUnusedDefsTheory.remove_unused_must_preserve_op_def]) >>
  `?u. step_inst fuel C i s = OK u` by
    (Cases_on `i.inst_opcode = GAS`
     >- (qpat_x_assum `~(?e. step_inst fuel C i s = Error e)` mp_tac >>
         simp[step_inst_non_invoke,step_inst_base_def,exec_gas_def] >>
         Cases_on `i.inst_outputs` >> simp[] >> Cases_on `t'` >> simp[] >>
         Cases_on `s.vs_gas_readings` >> simp[]) >>
     `is_effect_free_op i.inst_opcode` by
       (mp_tac (Q.INST [`preserve` |-> `remove_unused_keep_alloca_op`,
          `fn` |-> `fn`,`fn'` |-> `fn'`,`i` |-> `i`] ru_deleted_opcode) >>
        simp[remove_unused_keep_alloca_op_def,removeUnusedDefsTheory.remove_unused_must_preserve_op_def]) >>
     metis_tac[effect_free_step_ok_or_error]) >>
  `!v. MEM v i.inst_outputs ==> ~MEM v (fn_ir_vars fn')` by metis_tac[ru_deleted_outputs] >>
  `keep2_state_agrees fn fn' u t` by
    (irule ru_deleted_ok_state >> qexistsl_tac [`C`,`fuel`,`i`,`s`] >> simp[] >>
     mp_tac (Q.INST [`preserve` |-> `remove_unused_keep_alloca_op`,
          `fn` |-> `fn`,`fn'` |-> `fn'`,`i` |-> `i`] ru_deleted_opcode) >>
     simp[remove_unused_keep_alloca_op_def,removeUnusedDefsTheory.remove_unused_must_preserve_op_def]) >>
  `gas_count_suffix (if i.inst_opcode = GAS then 1 else 0) s (step_inst fuel C i s)` by
    metis_tac[kept_gas_replay,gas_replay_at_suffix] >>
  `u.vs_gas_readings = DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings` by
    (qpat_x_assum `gas_count_suffix _ _ _` mp_tac >> simp[gas_count_suffix_def]) >>
  qabbrev_tac `u1 = u with vs_inst_idx := SUC s.vs_inst_idx` >>
  `keep2_state_agrees fn fn' u1 t` by
    (qpat_x_assum `keep2_state_agrees fn fn' u t` mp_tac >>
     simp[Abbr `u1`,keep2_state_lookup,execution_frame_def,lookup_var_def]) >>
  `DROP t.vs_inst_idx bb'.bb_instructions =
    FILTER ^kept (DROP u1.vs_inst_idx bb.bb_instructions)` by
    (qpat_x_assum `DROP t.vs_inst_idx _ = _` mp_tac >>
     qpat_assum `DROP s.vs_inst_idx _ = _` (fn th => PURE_REWRITE_TAC [th]) >>
     simp[Abbr `u1`,Abbr `next`]) >>
  `keep_pad C Ck (gas_events_step fuel C owner i s ++
     (gas_events_block fuel C owner bb u1 ++ tail)) s.vs_gas_readings t.vs_gas_readings` by
    (qpat_x_assum `keep_pad _ _ (gas_events_block _ _ _ _ _ ++ _) _ _` mp_tac >>
     qpat_assum `gas_events_block fuel C owner bb s = _` (fn th => PURE_REWRITE_TAC [th]) >>
     simp[Abbr `u1`,APPEND_ASSOC]) >>
  `keep_pad C Ck (gas_events_block fuel C owner bb u1 ++ tail)
    u1.vs_gas_readings t.vs_gas_readings` by
    (qpat_assum `u.vs_gas_readings = _` (fn th => simp_tac (srw_ss()) [Abbr `u1`,th]) >>
     irule ru_deleted_pad >> metis_tac[]) >>
  `exec_block fuel C bb s = exec_block fuel C bb u1` by
    simp[Abbr `u1`] >>
  `~(?e. exec_block fuel C bb u1 = Error e)` by metis_tac[] >>
  first_x_assum (qspecl_then [`i`,`u`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`Ck`,`fn`,`fn'`,`bb'`,`t`,`tail`] mp_tac) >>
  impl_tac >- (simp_tac std_ss [Abbr `u1`] >> metis_tac[]) >>
  simp[Abbr `u1`]
QED

Resume ru_keep_sim_mutual[blocks]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  simp_tac std_ss [BETA_THM] >>
  Cases_on `fuel`
  >- (qpat_x_assum `~(?e. run_blocks 0 _ _ _ = Error e)` mp_tac >>
      ONCE_REWRITE_TAC [run_blocks_def] >> simp[]) >>
  rename1 `run_blocks (SUC f) C fn s` >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn` by
    (fs[venom_wf_def,EVERY_MEM] >> metis_tac[lookup_function_MEM]) >>
  `lookup_function fn.fn_name Ck.ctx_functions = SOME fn'` by
    simp[lookup_function_ru_context] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- (qpat_x_assum `~(?e. run_blocks _ _ _ _ = Error e)` mp_tac >>
      ONCE_REWRITE_TAC [run_blocks_def] >> simp[]) >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `s.vs_current_bb = t.vs_current_bb` by fs[keep2_state_lookup] >>
  drule_all ru_lookup_block_filter >> strip_tac >>
  rename1 `lookup_block s.vs_current_bb fn'.fn_blocks = SOME bb'` >>
  `?sp. eval_phis s bb.bb_instructions = OK sp` by
    (mp_tac (Q.SPECL [`s`,`bb.bb_instructions`] eval_phis_ok_or_error_defs) >>
     strip_tac >- metis_tac[] >>
     `run_blocks (SUC f) C fn s = Error e` by
       (CONV_TAC (LHS_CONV (REWR_CONV run_blocks_def)) >>
        qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb`
          (fn th => PURE_REWRITE_TAC [th]) >> simp[]) >>
     metis_tac[]) >>
  `!i j. i < j /\ j < LENGTH bb.bb_instructions /\
      (EL j bb.bb_instructions).inst_opcode = PHI ==> (EL i bb.bb_instructions).inst_opcode = PHI` by
    metis_tac[remove_unused_wf_phi_prefix] >>
  `?tp. eval_phis t bb'.bb_instructions = OK tp /\ keep2_state_agrees fn fn' sp tp` by
    (qpat_assum `bb'.bb_instructions = _` (fn th => PURE_REWRITE_TAC [th]) >>
     irule ru_phi_filter >>
     `EVERY (\i. MEM i (fn_insts fn)) bb.bb_instructions` by
       (simp[EVERY_MEM] >> metis_tac[MEM_fn_insts]) >>
     `!i v. MEM i bb.bb_instructions /\ ~MEM i (fn_insts fn') /\ MEM v i.inst_outputs ==>
        ~MEM v (fn_ir_vars fn')` by metis_tac[MEM_fn_insts,ru_deleted_outputs] >>
     metis_tac[]) >>
  qabbrev_tac `u = sp with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  qabbrev_tac `v = tp with vs_inst_idx := phi_prefix_length bb'.bb_instructions` >>
  `DROP v.vs_inst_idx bb'.bb_instructions =
      FILTER ^kept (DROP u.vs_inst_idx bb.bb_instructions)` by
    (simp_tac (srw_ss()) [Abbr `u`,Abbr `v`] >>
     qpat_assum `bb'.bb_instructions = _` (fn th => PURE_REWRITE_TAC [th]) >>
     irule ru_phi_suffix_filter >> metis_tac[]) >>
  `keep2_state_agrees fn fn' u v` by
    (simp_tac std_ss [Abbr `u`,Abbr `v`] >> metis_tac[ru_keep2_idx]) >>
  `u.vs_gas_readings = s.vs_gas_readings /\ v.vs_gas_readings = t.vs_gas_readings` by
    (simp_tac (srw_ss()) [Abbr `u`,Abbr `v`] >> metis_tac[gas_count_phis_ok]) >>
  `run_blocks (SUC f) C fn s =
    case exec_block f C bb u of OK z =>
       if z.vs_halted then Halt z else run_blocks f C fn z
    | other => other` by
    (CONV_TAC (LHS_CONV (REWR_CONV run_blocks_def)) >> simp[Abbr `u`]) >>
  `run_blocks (SUC f) Ck fn' t =
    case exec_block f Ck bb' v of OK z =>
       if z.vs_halted then Halt z else run_blocks f Ck fn' z
    | other => other` by
    (CONV_TAC (LHS_CONV (REWR_CONV run_blocks_def)) >>
     `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb'` by metis_tac[] >>
     qpat_assum `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb'`
       (fn th => PURE_REWRITE_TAC [th]) >>
     simp_tac (srw_ss()) [] >>
     qpat_assum `eval_phis t bb'.bb_instructions = OK tp`
       (fn th => PURE_REWRITE_TAC [th]) >>
     simp_tac (srw_ss()) [Abbr `v`]) >>
  `~(?e. exec_block f C bb u = Error e)` by
    (strip_tac >> qpat_x_assum `~(?e. run_blocks (SUC f) _ _ _ = Error e)` mp_tac >> simp[]) >>
  qabbrev_tac `rest = (case exec_block f C bb u of OK z =>
    if z.vs_halted then [] else gas_events_blocks f C fn z
    | _ => []) ++ tail` >>
  `keep_pad C Ck (gas_events_block f C fn.fn_name bb u ++ rest)
    u.vs_gas_readings v.vs_gas_readings` by
    (qpat_x_assum `keep_pad _ _ (gas_events_blocks _ _ _ _ ++ _) _ _` mp_tac >>
     ONCE_REWRITE_TAC [gas_events_blocks_def] >> simp[Abbr `u`,Abbr `rest`,APPEND_ASSOC]) >>
  `keep2_result_rel fn fn' (exec_block f C bb u) (exec_block f Ck bb' v) /\
    lift_result (\u v. keep_pad C Ck rest u.vs_gas_readings v.vs_gas_readings)
                (\u v. keep_pad C Ck rest u.vs_gas_readings v.vs_gas_readings)
                (\u v. keep_pad C Ck rest u.vs_gas_readings v.vs_gas_readings)
      (exec_block f C bb u) (exec_block f Ck bb' v)` by
    (first_x_assum (qspecl_then [`f`,`bb`,`sp`] mp_tac) >>
     impl_tac >- simp[] >>
     disch_then (qspecl_then [`Ck`,`fn`,`fn'`,`bb'`,`v`,`rest`] mp_tac) >>
     impl_tac >- (simp_tac std_ss [Abbr `u`] >> metis_tac[]) >>
     simp_tac std_ss [BETA_THM,Abbr `u`]) >>
  qpat_x_assum `Ck = remove_unused_context_with _ _`
    (fn th => PURE_REWRITE_TAC [GSYM th] >>
      ASSUME_TAC (CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def)) th)) >>
  qpat_x_assum `fn' = remove_unused_function_with _ _`
    (fn th => PURE_REWRITE_TAC [GSYM th] >>
      ASSUME_TAC (CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def)) th)) >>
  qpat_assum `run_blocks (SUC f) C fn s = _` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `run_blocks (SUC f) Ck fn' t = _` (fn th => PURE_REWRITE_TAC [th]) >>
  Cases_on `exec_block f C bb u` >> Cases_on `exec_block f Ck bb' v` >>
  fs[keep2_result_rel_def,lift_result_def,Abbr `rest`] >>
  fs[keep2_result_rel_def,lift_result_def] >>
  rename1 `exec_block f C bb u = OK us` >> rename1 `exec_block f Ck bb' v = OK vt` >>
  `us.vs_halted = vt.vs_halted` by fs[keep2_state_lookup,execution_frame_def] >>
  Cases_on `vt.vs_halted` >> fs[keep2_result_rel_def,lift_result_def,keep2_state_lookup] >>
  `keep2_state_agrees fn fn' us vt` by fs[keep2_state_lookup,execution_frame_def] >>
  `~(?e. run_blocks f C fn us = Error e)` by metis_tac[] >>
  qpat_assum `!t' tail'. _` (qspecl_then [`vt`,`tail`] mp_tac) >>
  simp[]
QED

Finalise ru_keep_sim_mutual

Theorem ru_keep_context_success[local]:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\ venom_wf C /\
  EVERY (\f. wf_ssa f) C.ctx_functions /\ keep_padding C Ck vs vs' /\
  terminates (run_context fuel C vs) ==>
  ?fn fn'. keep2_result_rel fn fn' (run_context fuel C vs) (run_context fuel Ck vs')
Proof
  strip_tac >>
  `Ck.ctx_entry = C.ctx_entry` by simp[remove_unused_context_with_def] >>
  Cases_on `C.ctx_entry` >- fs[run_context_def,terminates_def] >>
  rename1 `C.ctx_entry = SOME name` >>
  Cases_on `lookup_function name C.ctx_functions` >- fs[run_context_def,terminates_def] >>
  rename1 `lookup_function name C.ctx_functions = SOME fn` >>
  Cases_on `fn_entry_label fn` >- fs[run_context_def,run_function_def,terminates_def] >>
  rename1 `fn_entry_label fn = SOME lbl` >>
  qabbrev_tac `fn' = remove_unused_function_with remove_unused_keep_alloca_op fn` >>
  `lookup_function name Ck.ctx_functions = SOME fn'` by simp[lookup_function_ru_context,Abbr `fn'`] >>
  `fn_entry_label fn' = SOME lbl` by simp[Abbr `fn'`,ru_function_entry_label] >>
  qabbrev_tac `s = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  qabbrev_tac `t = vs' with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  `run_context fuel C vs = run_blocks fuel C fn s` by simp[run_context_def,run_function_def,Abbr `s`] >>
  `run_context fuel Ck vs' = run_blocks fuel Ck fn' t` by
    (qpat_assum `Ck.ctx_entry = _` (fn th => PURE_REWRITE_TAC [run_context_def,th]) >>
     qpat_assum `C.ctx_entry = SOME name` (fn th => PURE_REWRITE_TAC [th]) >>
     simp_tac (srw_ss()) [] >>
     qpat_assum `lookup_function name Ck.ctx_functions = SOME fn'` (fn th => PURE_REWRITE_TAC [th]) >>
     simp_tac (srw_ss()) [run_function_def] >>
     qpat_assum `fn_entry_label fn' = SOME lbl` (fn th => PURE_REWRITE_TAC [th]) >>
     simp_tac (srw_ss()) [Abbr `t`]) >>
  `keep2_state_agrees fn fn' s t` by
    (qpat_assum `keep_padding _ _ _ _` (mp_tac o REWRITE_RULE [keep_padding_def]) >>
     simp_tac std_ss [gas_variant_def] >> strip_tac >>
     simp_tac std_ss [Abbr `s`,Abbr `t`] >>
     qpat_x_assum `vs' = _` SUBST1_TAC >>
     simp[keep2_state_lookup,execution_frame_def,lookup_var_def]) >>
  `keep_pad C Ck (gas_events_blocks fuel C fn s ++ []) s.vs_gas_readings t.vs_gas_readings` by
    (qpat_assum `keep_padding _ _ _ _` (mp_tac o REWRITE_RULE [keep_padding_def]) >>
     strip_tac >> first_x_assum (qspecl_then [`name`,`fn`,`lbl`,`fuel`] mp_tac) >>
     simp[Abbr `s`,Abbr `t`]) >>
  `~(?e. run_blocks fuel C fn s = Error e)` by
    (qpat_x_assum `terminates _` mp_tac >> simp[] >> Cases_on `run_blocks fuel C fn s` >> simp[terminates_def]) >>
  qexistsl_tac [`fn`,`fn'`] >>
  qpat_assum `run_context fuel C vs = _` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `run_context fuel Ck vs' = _` (fn th => PURE_REWRITE_TAC [th]) >>
  mp_tac (Q.SPECL [`fuel`,`C`,`fn`,`s`,`Ck`,`fn'`,`t`,`[]:(string # num) list`] (cj 3 ru_keep_sim_mutual)) >>
  impl_tac >- (simp_tac std_ss [Abbr `fn'`] >> metis_tac[lookup_function_selected_name]) >>
  simp_tac std_ss [BETA_THM]
QED

Theorem ru_keep_sim_padding:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  o1_ctx_shape_at ShapeO2 C /\ dead_wf D /\
  keep_padding C Ck vs vs' ==>
  ctx_sim_fuel I D C Ck vs vs' /\
  (!fuel s. run_context fuel C vs = Abort Revert_abort s ==>
     ?t. run_context fuel Ck vs' = Abort Revert_abort t /\
         t.vs_returndata = s.vs_returndata)
Proof
  strip_tac >>
  `venom_wf C` by metis_tac[o2_shape_venom_wf] >>
  `!fuel ret s. run_context fuel C vs <> IntRet ret s` by
    (rpt gen_tac >> irule run_context_not_int_ret >> rpt strip_tac >>
     `MEM fn C.ctx_functions /\ fn.fn_name = name` by metis_tac[lookup_function_MEM,lookup_function_selected_name] >>
     fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM,entry_fn_no_return_def] >>
     metis_tac[]) >>
  `!fuel. terminates (run_context fuel C vs) ==>
    unit_result_rel (run_context fuel C vs) (run_context fuel Ck vs') /\
    (!s. run_context fuel C vs = Abort Revert_abort s ==>
      ?t. run_context fuel Ck vs' = Abort Revert_abort t /\ t.vs_returndata = s.vs_returndata)` by
    (rpt gen_tac >> strip_tac >>
     drule_all ru_keep_context_success >> strip_tac >>
     Cases_on `run_context fuel C vs` >> Cases_on `run_context fuel Ck vs'` >>
     fs[keep2_result_rel_def,terminates_def,unit_result_rel_def,
        observable_equiv_def,execution_frame_def,run_context_not_ok] >> metis_tac[]) >>
  simp_tac std_ss [ctx_sim_fuel_def,combinTheory.I_THM] >> conj_tac
  >- metis_tac[unit_result_rel_dead_result_rel] >>
  rpt gen_tac >> strip_tac >>
  `terminates (run_context fuel C vs)` by simp[terminates_def] >>
  metis_tac[]

QED

Theorem keep_pad_empty[local]:
  !es. keep_pad C Ck es [] []
Proof
  Induct >> simp[keep_pad_def] >> gen_tac >> PairCases_on `h` >> simp[keep_pad_def]
QED

Theorem keep_pad_deleted_prefix[local]:
  !es rs rs' rest. EVERY ^removed_event es ==>
    (keep_pad C Ck (es ++ rest) rs rs' <=>
     keep_pad C Ck rest (DROP (LENGTH es) rs) rs')
Proof
  Induct >> simp[] >> gen_tac >> PairCases_on `h` >>
  simp[keep_pad_def] >> rpt strip_tac >> simp[DROP_DROP_T,ADD1]
QED

Theorem keep_pad_extend[local]:
  EVERY ^removed_event (TAKE n es) /\ LENGTH pad = n /\
  (n < LENGTH es ==> ~(^removed_event (EL n es)) /\
     keep_pad C Ck (DROP (SUC n) es) tail rs) ==>
  keep_pad C Ck es (pad ++ r::tail) (r::rs)
Proof
  strip_tac >>
  `es = TAKE n es ++ DROP n es` by simp[] >>
  pop_assum (fn th => CONV_TAC (RATOR_CONV (RATOR_CONV (RAND_CONV (REWR_CONV th))))) >>
  simp[keep_pad_deleted_prefix] >>
  Cases_on `n < LENGTH es`
  >- (`LENGTH (TAKE n es) = n` by simp[LENGTH_TAKE_EQ] >>
      simp[] >> drule DROP_CONS_EL >> strip_tac >>
      `DROP n (pad ++ r::tail) = r::tail` by
        (qpat_x_assum `LENGTH pad = n` (SUBST1_TAC o SYM) >> MATCH_ACCEPT_TAC DROP_LENGTH_APPEND) >>
      Cases_on `EL n es` >> fs[keep_pad_def] >> metis_tac[]) >>
  `DROP n es = []` by simp[DROP_EQ_NIL] >> simp[keep_pad_def]
QED

Theorem take_event_agree[local]:
  TAKE (SUC m) xs = TAKE (SUC m) ys /\ j <= m /\ j < LENGTH xs ==>
  j < LENGTH ys /\ EL j xs = EL j ys
Proof
  strip_tac >>
  `j < LENGTH (TAKE (SUC m) xs)` by
    (PURE_REWRITE_TAC [LENGTH_TAKE_EQ] >> IF_CASES_TAC >> decide_tac) >>
  `j < LENGTH (TAKE (SUC m) ys)` by metis_tac[] >>
  conj_tac >- (qpat_assum `j < LENGTH (TAKE (SUC m) ys)` (mp_tac o REWRITE_RULE [LENGTH_TAKE_EQ]) >>
    IF_CASES_TAC >> decide_tac) >>
  qpat_assum `TAKE (SUC m) xs = TAKE (SUC m) ys`
     (mp_tac o AP_TERM ``EL j:'a list -> 'a``) >>
  simp[EL_TAKE]
QED

Theorem gas_events_fuel_at_event[local]:
  j < LENGTH (gas_events_blocks f C fn s) /\
  j < LENGTH (gas_events_blocks g C fn s) ==>
  EL j (gas_events_blocks f C fn s) = EL j (gas_events_blocks g C fn s)
Proof
  strip_tac >> Cases_on `f <= g`
  >- (drule (cj 3 gas_events_fuel_extension) >>
      disch_then (qspecl_then [`C`,`fn`,`s`] strip_assume_tac) >>
      simp[EL_APPEND_EQN]) >>
  `g <= f` by decide_tac >>
  drule (cj 3 gas_events_fuel_extension) >>
  disch_then (qspecl_then [`C`,`fn`,`s`] strip_assume_tac) >>
  simp[EL_APPEND_EQN]
QED

Theorem keep_padding_tail[local]:
  !rs pre. ?tail. !fuel.
    keep_pad C Ck
      (DROP (LENGTH pre)
        (gas_events_blocks fuel C fn (s with vs_gas_readings := pre ++ tail)))
      tail rs
Proof
  Induct_on `rs`
  >- (gen_tac >> qexists_tac `[]` >> simp[keep_pad_empty]) >>
  rpt gen_tac >>
  qabbrev_tac `E = \fuel. gas_events_blocks fuel C fn (s with vs_gas_readings := pre)` >>
  Cases_on `?m fuel. LENGTH pre <= m /\ m < LENGTH (E fuel) /\
                       ~(^removed_event (EL m (E fuel)))`
  >- (`?m fuel. LENGTH pre <= m /\ m < LENGTH (E fuel) /\
                ~(^removed_event (EL m (E fuel))) /\
                (!j f. LENGTH pre <= j /\ j < m /\ j < LENGTH (E f) ==>
                   ^removed_event (EL j (E f)))` by
        (qabbrev_tac `P = \m. ?f. LENGTH pre <= m /\ m < LENGTH (E f) /\
                                ~(^removed_event (EL m (E f)))` >>
         qspec_then `P` mp_tac LEAST_EXISTS_IMP >>
         impl_tac >- (simp[Abbr `P`] >> metis_tac[]) >>
         strip_tac >>
         qexists_tac `$LEAST P` >>
         fs[Abbr `P`] >> metis_tac[]) >>
      rename1 `m < LENGTH (E f0)` >>
      qabbrev_tac `pad = DROP (LENGTH pre) (gas_prefix m pre)` >>
      `LENGTH pad = m - LENGTH pre` by
        simp[Abbr `pad`,remove_unused_gas_prefix_length] >>
      `TAKE (LENGTH pre) (gas_prefix m pre) = pre` by
        simp[gas_prefix_def,TAKE_TAKE_T,TAKE_APPEND1] >>
      `pre ++ pad = gas_prefix m pre` by
        (simp[Abbr `pad`] >> metis_tac[TAKE_DROP]) >>
      qpat_assum `!pre. ?tail. _`
        (qspec_then `pre ++ pad ++ [h]` (qx_choose_then `tail` assume_tac)) >>
      qexists_tac `pad ++ h::tail` >> gen_tac >>
      qabbrev_tac `es = gas_events_blocks fuel C fn
                           (s with vs_gas_readings := pre ++ (pad ++ h::tail))` >>
      `gas_prefix m (pre ++ (pad ++ h::tail)) = gas_prefix m pre` by
        (`pre ++ (pad ++ h::tail) = gas_prefix m pre ++ (h::tail)` by
           metis_tac[APPEND_ASSOC] >>
         pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
         MATCH_ACCEPT_TAC (cj 1 (SPEC_ALL remove_unused_gas_prefix_append))) >>
      `TAKE (SUC m) es = TAKE (SUC m) (E fuel)` by
        (mp_tac (Q.SPECL [`fuel`,`C`,`fn`,`s with vs_gas_readings := pre`,
                         `m`,`pre ++ (pad ++ h::tail)`]
                      (cj 3 gas_events_prefix_causal)) >> simp[Abbr `es`,Abbr `E`] >> metis_tac[APPEND_ASSOC,remove_unused_gas_prefix_append]) >>
      `LENGTH (pre ++ pad ++ [h]) = SUC m` by (simp[] >> decide_tac) >>
      `keep_pad C Ck (DROP (SUC m) es) tail rs` by
        (qpat_assum `!fuel. keep_pad _ _ _ tail rs` (qspec_then `fuel` mp_tac) >>
         qpat_assum `LENGTH (pre ++ pad ++ [h]) = SUC m`
           (fn th => PURE_REWRITE_TAC [th]) >>
         qpat_assum `Abbrev (es = _)`
           (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
         PURE_REWRITE_TAC [GSYM APPEND_ASSOC,APPEND] >> simp[]) >>
      qpat_assum `Abbrev (es = _)`
        (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
      irule keep_pad_extend >>
      qexists_tac `m - LENGTH pre` >>
      simp[] >> conj_tac
      >- (strip_tac >>
          `m < LENGTH es` by decide_tac >>
          `m - LENGTH pre + LENGTH pre = m` by decide_tac >>
          `SUC (m - LENGTH pre) + LENGTH pre = SUC m` by decide_tac >>
          `EL (m - LENGTH pre) (DROP (LENGTH pre) es) = EL m es` by
            simp[EL_DROP] >>
          `m < LENGTH (E fuel) /\ EL m es = EL m (E fuel)` by
            metis_tac[take_event_agree,LESS_EQ_REFL] >>
          `EL m (E fuel) = EL m (E f0)` by
            (fs[Abbr `E`] >> metis_tac[gas_events_fuel_at_event]) >>
          `DROP (SUC (m - LENGTH pre)) (DROP (LENGTH pre) es) =
             DROP (SUC m) es` by simp[DROP_DROP_T] >>
          simp[] >> metis_tac[]) >>
      simp[EVERY_EL] >> rpt strip_tac >>
      rename1 `j < LENGTH (TAKE (m - LENGTH pre) (DROP (LENGTH pre) es))` >>
      `j < m - LENGTH pre /\ j < LENGTH es - LENGTH pre` by
        (qpat_assum `j < LENGTH (TAKE _ _)` (mp_tac o REWRITE_RULE [LENGTH_TAKE_EQ,LENGTH_DROP]) >>
         IF_CASES_TAC >> decide_tac) >>
      `j + LENGTH pre < m /\ j + LENGTH pre < LENGTH es /\ LENGTH pre <= j + LENGTH pre` by decide_tac >>
      `j + LENGTH pre < LENGTH (E fuel) /\
        EL (j + LENGTH pre) es = EL (j + LENGTH pre) (E fuel)` by
        (`j + LENGTH pre <= m` by decide_tac >> metis_tac[take_event_agree]) >>
      `EL j (TAKE (m - LENGTH pre) (DROP (LENGTH pre) es)) =
        EL (j + LENGTH pre) (E fuel)` by simp[EL_TAKE,EL_DROP] >>
      metis_tac[])

 >>
  qexists_tac `[]` >> gen_tac >>
  `EVERY ^removed_event (DROP (LENGTH pre) (E fuel))` by
    (simp[EVERY_EL,EL_DROP] >> rpt strip_tac >>
     `LENGTH pre <= n + LENGTH pre /\ n + LENGTH pre < LENGTH (E fuel)` by decide_tac >>
     metis_tac[]) >>
  `keep_pad C Ck (DROP (LENGTH pre) (E fuel)) [] (h::rs)` by
    (qspecl_then [`DROP (LENGTH pre) (E fuel)`,`[]:(256 word) list`,
                     `h::rs`,`[]:(string # num) list`] mp_tac keep_pad_deleted_prefix >>
     simp[keep_pad_def]) >>
  fs[Abbr `E`]
QED

Theorem keep_padding_exists:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\ o1_ctx_shape_at ShapeO2 C ==>
  !vs'. ?vs. keep_padding C Ck vs vs'
Proof
  strip_tac >> gen_tac >>
  Cases_on `C.ctx_entry`
  >- (qexists_tac `vs'` >> simp[keep_padding_def,gas_variant_refl]) >>
  rename1 `C.ctx_entry = SOME name` >>
  Cases_on `lookup_function name C.ctx_functions`
  >- (qexists_tac `vs'` >> simp[keep_padding_def,gas_variant_refl]) >>
  rename1 `lookup_function name C.ctx_functions = SOME fn` >>
  Cases_on `fn_entry_label fn`
  >- (qexists_tac `vs'` >> simp[keep_padding_def,gas_variant_refl]) >>
  rename1 `fn_entry_label fn = SOME lbl` >>
  mp_tac (Q.SPECL [`vs'.vs_gas_readings`,`[]:(256 word) list`]
    (Q.INST [`fn` |-> `fn`,`s` |-> `vs' with <|vs_prev_bb := NONE;
                              vs_current_bb := lbl; vs_inst_idx := 0|>`]
      keep_padding_tail)) >>
  simp[] >> disch_then (qx_choose_then `rs` assume_tac) >>
  qexists_tac `vs' with vs_gas_readings := rs` >>
  simp[keep_padding_def,gas_variant_def] >>
  `(vs' with <|vs_gas_readings := rs; vs_prev_bb := NONE;
                   vs_current_bb := lbl; vs_inst_idx := 0|>) =
   (vs' with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0;
                   vs_gas_readings := rs|>)` by simp[venom_state_component_equality] >>
  metis_tac[]
QED


Theorem ru_replay_drop[local]:
  keep_replay vs vs' n s t /\ b <= a /\
  u.vs_gas_readings = DROP a s.vs_gas_readings /\
  v.vs_gas_readings = DROP b t.vs_gas_readings ==>
  ?m. keep_replay vs vs' m u v
Proof
  simp[keep_replay_def] >> strip_tac >>
  qexists_tac `n + a - MIN b (LENGTH t.vs_gas_readings)` >>
  `LENGTH t.vs_gas_readings <= LENGTH vs'.vs_gas_readings` by
    metis_tac[LENGTH_DROP,arithmeticTheory.SUB_LESS_EQ] >>
  `LENGTH vs'.vs_gas_readings - LENGTH (DROP b t.vs_gas_readings) =
    LENGTH vs'.vs_gas_readings - LENGTH t.vs_gas_readings + MIN b (LENGTH t.vs_gas_readings)` by
    (simp[LENGTH_DROP,MIN_DEF,AllCaseEqs()] >> decide_tac) >>
  `MIN b (LENGTH t.vs_gas_readings) <= a` by (simp[MIN_DEF] >> decide_tac) >>
  qpat_assum `u.vs_gas_readings = _` SUBST1_TAC >>
  qpat_assum `v.vs_gas_readings = _` SUBST1_TAC >>
  qpat_assum `LENGTH vs'.vs_gas_readings - LENGTH (DROP b t.vs_gas_readings) = _`
    (fn th => PURE_REWRITE_TAC [th]) >>
  conj_tac
  >- (Cases_on `b < LENGTH t.vs_gas_readings`
      >- (`MIN b (LENGTH t.vs_gas_readings) = b` by simp[MIN_DEF] >>
          qpat_assum `MIN b (LENGTH t.vs_gas_readings) = b` SUBST1_TAC >>
          qpat_assum `t.vs_gas_readings = _` (fn th => CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [th]))) >>
          PURE_REWRITE_TAC [DROP_DROP_T] >> AP_THM_TAC >> AP_TERM_TAC >> decide_tac) >>
      `LENGTH t.vs_gas_readings <= b` by decide_tac >>
      `LENGTH vs'.vs_gas_readings - LENGTH t.vs_gas_readings + MIN b (LENGTH t.vs_gas_readings) =
        LENGTH vs'.vs_gas_readings` by (simp[MIN_DEF] >> decide_tac) >>
      `LENGTH t.vs_gas_readings - b = 0` by decide_tac >>
      simp[DROP_EQ_NIL]) >>
  qpat_assum `s.vs_gas_readings = _` (fn th => CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [th]))) >>
  PURE_REWRITE_TAC [DROP_DROP_T] >>
  AP_THM_TAC >> AP_TERM_TAC >> Cases_on `b < LENGTH t.vs_gas_readings` >> simp[MIN_DEF] >> decide_tac
QED

Theorem ru_step_readings[local]:
  i.inst_opcode <> INVOKE /\ step_inst fuel C i s = OK u ==>
  u.vs_gas_readings = DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings
Proof
  strip_tac >>
  `gas_count_suffix (if i.inst_opcode = GAS then 1 else 0) s (step_inst fuel C i s)` by
    metis_tac[kept_gas_replay,gas_replay_at_suffix] >>
  qpat_x_assum `gas_count_suffix _ _ _` mp_tac >> asm_rewrite_tac[gas_count_suffix_def] >> simp[]
QED

Theorem ru_rest_deleted[local]:
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  lookup_function fn.fn_name Ck.ctx_functions = SOME fn' /\ wf_function fn /\
  active_inst fn i s /\ keep_deleted Ck fn i /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  step_inst fuel0 C i s = OK u /\ keep_rest C Ck stk fn s t ==>
  keep_rest C Ck stk fn (u with vs_inst_idx := SUC s.vs_inst_idx) t
Proof
  strip_tac >>
  `MEM i (fn_insts fn)` by (fs[active_inst_def] >> metis_tac[MEM_fn_insts,EL_MEM]) >>
  `~MEM i (fn_insts fn')` by fs[keep_deleted_def] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all (cj 2 stack_events_rest_unfold) >> strip_tac >>
  `u.vs_gas_readings = DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings` by
    metis_tac[ru_step_readings] >>
  PURE_REWRITE_TAC [keep_rest_def] >> gen_tac >>
  qpat_assum `keep_rest C Ck stk fn s t` (mp_tac o Q.SPEC `fuel` o REWRITE_RULE [keep_rest_def]) >>
  qpat_assum `!stk fuel. stack_events_rest fuel C stk fn s = _` (qspecl_then [`stk`,`fuel`] (fn th => PURE_REWRITE_TAC [th])) >>
  strip_tac >>
  simp[] >> metis_tac[ru_deleted_pad]
QED

Theorem ru_matched_fn[local]:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\ ctx_wf C /\
  MEM fn C.ctx_functions /\ lookup_function fn.fn_name Ck.ctx_functions = SOME fn' ==>
  fn' = remove_unused_function_with remove_unused_keep_alloca_op fn
Proof
  strip_tac >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (irule lookup_function_self >> fs[ctx_wf_def,ctx_distinct_fn_names_def,ctx_fn_names_def]) >>
  qpat_assum `lookup_function fn.fn_name Ck.ctx_functions = SOME fn'` mp_tac >>
  qpat_assum `Ck = _` (fn th => PURE_REWRITE_TAC [th]) >>
  simp[lookup_function_ru_context]
QED


Theorem ru_pullback_advance[local]:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  ctx_labels_bound C vs.vs_labels ==>
  !n stk PG G tn fn i s stk' PG' G' tn' fn' j t bb k.
    n = k - s.vs_inst_idx /\
    frame_reachable_while (\G tn fn i s. ~decode_stop G tn fn s) vs C stk PG G tn fn i s /\
    active_inst fn i s /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    s.vs_inst_idx <= k /\ k < LENGTH bb.bb_instructions /\
    keep_paired (EL k bb.bb_instructions) j /\
    (!p. s.vs_inst_idx <= p /\ p < k ==> keep_deleted Ck fn (EL p bb.bb_instructions)) /\
    keep2_frames_agree Ck keep_paired stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
    (?m. keep_replay vs vs' m s t) /\ keep_rest C Ck stk fn s t ==>
    pullback_or_stopped (\G tn fn i s. ~decode_stop G tn fn s) vs C
      (ru_keep_pair vs vs' C Ck) stk' PG' G' tn' fn' j t
Proof
  strip_tac >> completeInduct_on `n` >> rpt gen_tac >>
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `active_inst fn' j t /\ keep2_state_agrees fn fn' s t /\
    lookup_function fn.fn_name Ck.ctx_functions = SOME fn'` by fs[keep2_frames_agree_def] >>
  `frame_reachable vs C stk PG G tn fn i s` by metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  drule frame_reachable_functions_member >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ ctx_wf C` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM,lookup_block_label] >>
  `EL s.vs_inst_idx bb.bb_instructions = i` by
    (fs[active_inst_def] >> `bb' = bb` by metis_tac[venomExecProofsTheory.same_label_same_block] >> gvs[]) >>
  Cases_on `decode_stop G tn fn s`
  >- (simp[pullback_or_stopped_def] >> DISJ2_TAC >>
      conj_tac
      >- (mp_tac (Q.INST [`vs` |-> `vs`,`C` |-> `C`,`Ck` |-> `Ck`] ru_stop_transfer_shape) >>
          impl_tac >- asm_rewrite_tac[] >> PURE_REWRITE_TAC [stop_transfer_prefix_def] >>
          disch_then (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,
            `stk'`,`PG'`,`G'`,`tn'`,`fn'`,`j`,`t`,`bb`,`k`] mp_tac) >>
          simp[]) >>
      qexistsl_tac [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] >>
      metis_tac[keep2_alloc_bound_ok]) >>
  Cases_on `s.vs_inst_idx = k`
  >- (simp[pullback_or_stopped_def,pullback_at_def] >> DISJ1_TAC >>
      qexistsl_tac [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] >>
      fs[ru_keep_pair_def,keep2_pair_def] >> metis_tac[]) >>
  `s.vs_inst_idx < k` by decide_tac >>
  `keep_deleted Ck fn i` by metis_tac[LESS_EQ_REFL] >>
  `fn' = remove_unused_function_with remove_unused_keep_alloca_op fn` by metis_tac[ru_matched_fn] >>
  `MEM i (fn_insts fn) /\ ~MEM i (fn_insts fn')` by
    (conj_tac >- metis_tac[MEM_fn_insts,EL_MEM,LESS_TRANS] >> fs[keep_deleted_def]) >>
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE` by
    (mp_tac (Q.INST [`preserve` |-> `remove_unused_keep_alloca_op`] ru_deleted_opcode) >>
     simp[remove_unused_keep_alloca_op_def,removeUnusedDefsTheory.remove_unused_must_preserve_op_def] >> metis_tac[]) >>
  `ctx_labels_bound C s.vs_labels` by metis_tac[frame_reachable_labels] >>
  drule_all ru_stutter_state >> strip_tac >>
  `s1.vs_current_bb = s.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
  qabbrev_tac `u = s1 with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `i2 = EL (SUC s.vs_inst_idx) bb.bb_instructions` >>
  `active_inst fn i2 u` by
    (simp[active_inst_def,Abbr`u`,Abbr`i2`] >> qexists_tac `bb` >> simp[]) >>
  `frame_reachable_while (\G tn fn i s. ~decode_stop G tn fn s) vs C stk PG
    (step_prov PG G i s1) (step_taint i s s1 tn) fn i2 u` by
    (simp[Abbr`u`] >> irule frame_reachable_while_next >> metis_tac[]) >>
  `keep2_frames_agree Ck keep_paired stk PG (step_prov PG G i s1)
    (step_taint i s s1 tn) fn i2 u stk' PG' G' tn' fn' j t` by
    metis_tac[Abbr`u`] >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (irule lookup_function_self >> fs[ctx_wf_def,ctx_distinct_fn_names_def,ctx_fn_names_def]) >>
  `keep_rest C Ck stk fn u t` by
    (simp[Abbr`u`] >> irule ru_rest_deleted >> metis_tac[]) >>
  qpat_x_assum `?m. keep_replay vs vs' m s t` (qx_choose_then `m` ASSUME_TAC) >>
  `?m. keep_replay vs vs' m u t` by
    (irule ru_replay_drop >> qexistsl_tac [`if i.inst_opcode = GAS then 1 else 0`,`0`,`m`,`s`,`t`] >>
     simp[Abbr`u`] >> irule ru_step_readings >> metis_tac[]) >>
  qpat_x_assum `!m. m < n ==> _` (qspec_then `k - u.vs_inst_idx` mp_tac) >>
  impl_tac >- (simp[Abbr`u`] >> decide_tac) >>
  disch_then (qspecl_then [`stk`,`PG`,`step_prov PG G i s1`,`step_taint i s s1 tn`,
    `fn`,`i2`,`u`,`stk'`,`PG'`,`G'`,`tn'`,`fn'`,`j`,`t`,`bb`,`k`] mp_tac) >>
  impl_tac >- (simp[Abbr`u`] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS,arithmeticTheory.LESS_EQ_SUC_REFL]) >>
  simp[]
QED


Theorem ru_pullback_suffix[local]:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  ctx_labels_bound C vs.vs_labels /\
  frame_reachable_while (\G tn fn i s. ~decode_stop G tn fn s) vs C stk PG G tn fn i s /\
  active_inst fn i s /\ keep2_frames_agree Ck keep_paired stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
  (?m. keep_replay vs vs' m s t) /\ keep_rest C Ck stk fn s t /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  (?rest. FILTER ^kept (DROP s.vs_inst_idx bb.bb_instructions) = j::rest) ==>
  pullback_or_stopped (\G tn fn i s. ~decode_stop G tn fn s) vs C
    (ru_keep_pair vs vs' C Ck) stk' PG' G' tn' fn' j t
Proof
  strip_tac >> drule (BETA_RULE (Q.INST [`P` |-> `^kept`] filter_head_position)) >> strip_tac >>
  `keep_paired (EL k bb.bb_instructions) j` by simp[keep_paired_def] >>
  `!p. s.vs_inst_idx <= p /\ p < k ==> keep_deleted Ck fn (EL p bb.bb_instructions)` by
    (fs[keep_deleted_def,keep2_frames_agree_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`C` |-> `C`,`Ck` |-> `Ck`,`vs` |-> `vs`,`vs'` |-> `vs'`] ru_pullback_advance) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspecl_then [`k-s.vs_inst_idx`,`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,
    `stk'`,`PG'`,`G'`,`tn'`,`fn'`,`j`,`t`,`bb`,`k`] mp_tac) >>
  asm_rewrite_tac[] >> metis_tac[]
QED

Theorem ru_active_positions[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  fn' = remove_unused_function_with remove_unused_keep_alloca_op fn /\
  active_inst fn i s /\ active_inst fn' j t /\
  s.vs_current_bb = t.vs_current_bb /\ keep_paired i j ==>
  ?bb bb'. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    s.vs_inst_idx < LENGTH bb.bb_instructions /\
    t.vs_inst_idx < LENGTH bb'.bb_instructions /\
    EL s.vs_inst_idx bb.bb_instructions = i /\ EL t.vs_inst_idx bb'.bb_instructions = j /\
    i = j /\ MEM i (fn_insts fn') /\
    DROP t.vs_inst_idx bb'.bb_instructions = FILTER ^kept (DROP s.vs_inst_idx bb.bb_instructions)
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels fn) /\ ALL_DISTINCT (fn_labels fn')` by
    metis_tac[wf_function_def,ru_function_labels] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = i` by
    (irule ld_active_lookup >> fs[fn_labels_def]) >>
  `?bb'. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    t.vs_inst_idx < LENGTH bb'.bb_instructions /\ EL t.vs_inst_idx bb'.bb_instructions = j` by
    (irule ld_active_lookup >> fs[fn_labels_def]) >>
  `MEM j (fn_insts fn')` by metis_tac[lookup_block_MEM,MEM_fn_insts,EL_MEM] >>
  qexistsl_tac [`bb`,`bb'`] >>
  mp_tac (Q.INST [`j` |-> `t.vs_inst_idx`,`k` |-> `s.vs_inst_idx`,`l` |-> `s.vs_current_bb`] ru_kept_position) >>
  impl_tac >- (fs[keep_paired_def] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem ru_after_kept[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  fn' = remove_unused_function_with remove_unused_keep_alloca_op fn /\
  active_inst fn i s /\ active_inst fn' j t /\
  s.vs_current_bb = t.vs_current_bb /\ keep_paired i j /\
  s1.vs_current_bb = s.vs_current_bb /\ t1.vs_current_bb = t.vs_current_bb /\
  active_inst fn' j2 (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  ?i2 bb rest.
    active_inst fn i2 (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
    lookup_block s1.vs_current_bb fn.fn_blocks = SOME bb /\
    FILTER ^kept (DROP (SUC s.vs_inst_idx) bb.bb_instructions) = j2::rest
Proof
  strip_tac >> drule_all ru_active_positions >> strip_tac >>
  `MEM j (fn_insts fn')` by metis_tac[] >>
  qpat_x_assum `fn' = _` (ASSUME_TAC o SYM) >>
  `ALL_DISTINCT (fn_labels fn')` by metis_tac[wf_function_def,ru_function_labels] >>
  `?b. lookup_block t1.vs_current_bb fn'.fn_blocks = SOME b /\
    SUC t.vs_inst_idx < LENGTH b.bb_instructions /\ EL (SUC t.vs_inst_idx) b.bb_instructions = j2` by
    (mp_tac (Q.INST [`s` |-> `t1 with vs_inst_idx := SUC t.vs_inst_idx`,
       `fn` |-> `fn'`,`inst` |-> `j2`] ld_active_lookup) >> fs[fn_labels_def]) >>
  `b = bb'` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `b = bb'` SUBST_ALL_TAC >>
  `DROP (SUC t.vs_inst_idx) bb'.bb_instructions =
     FILTER ^kept (DROP (SUC s.vs_inst_idx) bb.bb_instructions)` by
    (qpat_x_assum `DROP t.vs_inst_idx _ = _` mp_tac >>
     `DROP t.vs_inst_idx bb'.bb_instructions = j::DROP (SUC t.vs_inst_idx) bb'.bb_instructions` by
       metis_tac[DROP_CONS_EL] >>
     `DROP s.vs_inst_idx bb.bb_instructions = i::DROP (SUC s.vs_inst_idx) bb.bb_instructions` by
       metis_tac[DROP_CONS_EL] >>
     asm_rewrite_tac[] >> simp[]) >>
  `?rest. FILTER ^kept (DROP (SUC s.vs_inst_idx) bb.bb_instructions) = j2::rest` by metis_tac[DROP_CONS_EL] >>
  `SUC s.vs_inst_idx < LENGTH bb.bb_instructions` by
    (CCONTR_TAC >> `DROP (SUC s.vs_inst_idx) bb.bb_instructions = []` by simp[DROP_LENGTH_NIL] >> gvs[]) >>
  qexistsl_tac [`EL (SUC s.vs_inst_idx) bb.bb_instructions`,`bb`,`rest`] >>
  rpt conj_tac >- (simp[active_inst_def] >> qexists_tac `bb` >> simp[] >> metis_tac[lookup_block_MEM,lookup_block_label]) >>
  metis_tac[]
QED


Theorem ru_rest_kept[local]:
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  lookup_function fn.fn_name Ck.ctx_functions = SOME fn' /\ wf_function fn /\
  active_inst fn i s /\ MEM i (fn_insts fn') /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  step_inst fuel0 C i s = OK u /\ step_inst fuel1 Ck i t = OK v /\
  keep_rest C Ck stk fn s t ==>
  keep_rest C Ck stk fn (u with vs_inst_idx := SUC s.vs_inst_idx)
    (v with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >>
  `MEM i (fn_insts fn)` by (fs[active_inst_def] >> metis_tac[MEM_fn_insts,EL_MEM]) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all (cj 2 stack_events_rest_unfold) >> strip_tac >>
  `u.vs_gas_readings = DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings /\
    v.vs_gas_readings = DROP (if i.inst_opcode = GAS then 1 else 0) t.vs_gas_readings` by
    metis_tac[ru_step_readings] >>
  PURE_REWRITE_TAC [keep_rest_def] >> gen_tac >>
  qpat_assum `keep_rest C Ck stk fn s t` (mp_tac o Q.SPEC `fuel` o REWRITE_RULE [keep_rest_def]) >>
  qpat_assum `!stk fuel. stack_events_rest fuel C stk fn s = _`
    (qspecl_then [`stk`,`fuel`] (fn th => PURE_REWRITE_TAC [th])) >>
  strip_tac >> simp[] >> metis_tac[ru_ordinary_pad]
QED

Theorem ru_pullback_next[local]:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  ctx_labels_bound C vs.vs_labels /\
  pullback_or_stopped (\G tn fn i s. ~decode_stop G tn fn s) vs C
    (ru_keep_pair vs vs' C Ck) stk' PG' G' tn' fn' j t /\
  active_inst fn' j t /\ ~decode_stop G' tn' fn' t /\
  ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel Ck j t = OK t1 /\
  active_inst fn' j2 (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  pullback_or_stopped (\G tn fn i s. ~decode_stop G tn fn s) vs C
    (ru_keep_pair vs vs' C Ck) stk' PG' (step_prov PG' G' j t1)
    (step_taint j t t1 tn') fn' j2 (t1 with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  qpat_x_assum `pullback_or_stopped _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [pullback_or_stopped_def,pullback_at_def]) >> fs[] >>
  `frame_reachable vs C stk PG G tn func i s` by metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  drule frame_reachable_functions_member >> strip_tac >>
  `ctx_wf C /\ wf_function func /\ fn_inst_wf func /\ wf_ssa func` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `active_inst func i s` by metis_tac[scfg_frame_reachable_active] >>
  `keep2_pair Ck keep_paired stk PG G tn func i s stk' PG' G' tn' fn' j t /\
    (?m. keep_replay vs vs' m s t) /\ keep_rest C Ck stk func s t` by (fs[ru_keep_pair_def] >> metis_tac[]) >>
  `lookup_function func.fn_name Ck.ctx_functions = SOME fn' /\
    keep2_frames_agree Ck keep_paired stk PG G tn func i s stk' PG' G' tn' fn' j t /\ keep_paired i j` by
    fs[keep2_pair_def,keep2_frames_agree_def] >>
  `lookup_function func.fn_name C.ctx_functions = SOME func` by
    (irule lookup_function_self >> fs[ctx_wf_def,ctx_distinct_fn_names_def,ctx_fn_names_def]) >>
  `fn' = remove_unused_function_with remove_unused_keep_alloca_op func` by metis_tac[ru_matched_fn] >>
  `s.vs_current_bb = t.vs_current_bb` by fs[keep2_frames_agree_def,keep2_state_lookup] >>
  drule_all ru_active_positions >> strip_tac >>
  `~keep_deleted Ck func i` by metis_tac[keep_deleted_def] >>
  `i.inst_opcode = GAS ==> (case s.vs_gas_readings of [] => 0w | r::_ => r) =
   (case t.vs_gas_readings of [] => 0w | r::_ => r)` by metis_tac[keep_rest_gas_head] >>
  drule_all ru_step_state >> strip_tac >>
  qpat_x_assum `j.inst_opcode <> INVOKE ==> !fuel. _` mp_tac >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `fuel` strip_assume_tac) >>
  `?s1. step_inst fuel C i s = OK s1` by
    (qpat_x_assum `keep2_result_rel func fn' _ _` mp_tac >>
     qpat_assum `step_inst fuel Ck j t = OK t1` (fn th => PURE_REWRITE_TAC [th]) >>
     Cases_on `step_inst fuel C i s` >> simp[keep2_result_rel_def]) >>
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE` by metis_tac[] >>
  `keep2_state_agrees func fn' s1 t1 /\
   keep2_ghosts func fn' (step_prov PG G i s1) (step_taint i s s1 tn)
     (step_prov PG' G' j t1) (step_taint j t t1 tn')` by metis_tac[keep2_result_rel_def] >>
  `s1.vs_current_bb = s.vs_current_bb /\ t1.vs_current_bb = t.vs_current_bb` by
    metis_tac[step_preserves_control_flow] >>
  drule_all ru_after_kept >> strip_tac >>
  qabbrev_tac `s2 = s1 with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `t2 = t1 with vs_inst_idx := SUC t.vs_inst_idx` >>
  `keep2_state_agrees func fn' s2 t2` by metis_tac[Abbr`s2`,Abbr`t2`,ru_keep2_idx] >>
  `keep2_frames_agree Ck keep_paired stk PG (step_prov PG G i s1)
    (step_taint i s s1 tn) func i2 s2 stk' PG' (step_prov PG' G' j t1)
    (step_taint j t t1 tn') fn' j2 t2` by fs[keep2_frames_agree_def] >>
  `frame_reachable_while (\G tn fn i s. ~decode_stop G tn fn s) vs C stk PG
    (step_prov PG G i s1) (step_taint i s s1 tn) func i2 s2` by
    (simp_tac bool_ss [Abbr`s2`] >> irule frame_reachable_while_next >> metis_tac[Abbr`s2`]) >>
  `keep_rest C Ck stk func s2 t2` by
    (simp_tac bool_ss [Abbr`s2`,Abbr`t2`] >> irule ru_rest_kept >> metis_tac[]) >>
  `?m. keep_replay vs vs' m s2 t2` by
    (irule ru_replay_drop >>
     qexistsl_tac [`if i.inst_opcode = GAS then 1 else 0`,`if i.inst_opcode = GAS then 1 else 0`,`m`,`s`,`t`] >>
     simp_tac (srw_ss()) [Abbr`s2`,Abbr`t2`] >> metis_tac[ru_step_readings]) >>
  irule ru_pullback_suffix >>
  rpt conj_tac >- REFL_TAC >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`step_prov PG G i s1`,`PG`,`bb''`,`func`,`i2`,`s2`,`stk`,`step_taint i s s1 tn`] >>
  `s2.vs_inst_idx = SUC s.vs_inst_idx /\ s2.vs_current_bb = s1.vs_current_bb` by
    simp_tac (srw_ss()) [Abbr`s2`] >>
  rpt conj_tac >> metis_tac[]
QED


Theorem ru_phi_ghosts[local]:
  !xs. keep2_ghosts fn fn' G tn G' tn' /\
  (!v. MEM v (fn_ir_vars fn') ==> MEM v (fn_ir_vars fn)) /\
  (!i j. i < j /\ j < LENGTH xs /\ (EL j xs).inst_opcode = PHI ==>
      (EL i xs).inst_opcode = PHI) /\
  (!i. MEM i xs /\ MEM i (fn_insts fn') /\ i.inst_opcode = PHI ==>
    (!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn')) /\
    (!v. MEM v i.inst_outputs ==> MEM v (fn_ir_vars fn'))) /\
  (!i v. MEM i xs /\ ~MEM i (fn_insts fn') /\ MEM v i.inst_outputs ==>
      ~MEM v (fn_ir_vars fn')) ==>
  keep2_ghosts fn fn' (phis_prov prev G xs) (tn with t_var := phis_taint prev tn xs)
    (phis_prov prev G' (FILTER ^kept xs)) (tn' with t_var := phis_taint prev tn' (FILTER ^kept xs))
Proof
  Induct >- simp[phis_prov_def,phis_taint_def] >>
  gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  Cases_on `h.inst_opcode = PHI`
  >- (`keep2_ghosts fn fn' (phis_prov prev G xs) (tn with t_var := phis_taint prev tn xs)
       (phis_prov prev G' (FILTER ^kept xs)) (tn' with t_var := phis_taint prev tn' (FILTER ^kept xs))` by
        (first_x_assum irule >> rpt conj_tac
         >- (rpt strip_tac >> fs[MEM] >> metis_tac[])
         >- (rpt strip_tac >> fs[MEM] >> metis_tac[])
         >- first_assum ACCEPT_TAC
         >- (rpt strip_tac >> qpat_assum `!i j. _` (qspecl_then [`SUC i`,`SUC j`] mp_tac) >> simp[EL_CONS])
         >> first_assum ACCEPT_TAC) >>
      Cases_on `MEM h (fn_insts fn')`
      >- (`phi_prov prev G' h = phi_prov prev G h /\ phi_taint prev tn' h = phi_taint prev tn h` by
            (irule ae_phi_operand_ghost >> metis_tac[MEM]) >>
          `!v. MEM v h.inst_outputs ==> MEM v (fn_ir_vars fn')` by metis_tac[MEM] >>
          simp_tac (srw_ss()) [FILTER,phis_prov_def,phis_taint_def] >>
          asm_rewrite_tac[] >>
          qpat_assum `keep2_ghosts fn fn' (phis_prov prev G xs) _ _ _`
            (fn th => qpat_assum `!v. MEM v (fn_ir_vars fn') ==> MEM v (fn_ir_vars fn)`
              (fn sub => qpat_assum `!v. MEM v h.inst_outputs ==> MEM v (fn_ir_vars fn')`
                (mp_tac o Q.INST [`p` |-> `phi_prov prev G h`,`m` |-> `phi_taint prev tn h`] o
                 MATCH_MP ae_same_phi_update o CONJ th o CONJ sub))) >>
          simp[phis_prov_def,phis_taint_def]) >>
      `!v. MEM v h.inst_outputs ==> ~MEM v (fn_ir_vars fn')` by metis_tac[MEM] >>
      simp[phis_prov_def,phis_taint_def] >>
      fs[keep2_ghosts_def,FLOOKUP_set_prov,FLOOKUP_set_var_taint] >>
      rpt strip_tac >> Cases_on `MEM v h.inst_outputs` >> gvs[] >> metis_tac[]) >>
  `EVERY (\i. i.inst_opcode <> PHI) (FILTER ^kept xs)` by
    (simp[EVERY_FILTER,EVERY_EL] >> rpt strip_tac >>
     qpat_assum `!i j. _` (qspecl_then [`0`,`SUC n`] mp_tac) >> simp[EL_CONS]) >>
  Cases_on `MEM h (fn_insts fn')` >>
  simp[phis_prov_def,phis_taint_def,scfg_phis_prov_no_phi,scfg_phis_taint_no_phi]
QED

Theorem ru_enter_blocks[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  fn' = remove_unused_function_with remove_unused_keep_alloca_op fn /\
  keep2_state_agrees fn fn' s t /\ keep2_ghosts fn fn' G tn G' tn' /\
  enters_block fn' t t1 /\ active_inst fn' j t1 /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  eval_phis s bb.bb_instructions = OK sp ==>
  ?s1 i rest. enters_block fn s s1 /\ active_inst fn i s1 /\
    keep2_state_agrees fn fn' s1 t1 /\ s1.vs_gas_readings = s.vs_gas_readings /\
    t1.vs_gas_readings = t.vs_gas_readings /\
    keep2_ghosts fn fn' (entry_prov fn s G) (entry_taint_vars fn s tn)
      (entry_prov fn' t G') (entry_taint_vars fn' t tn') /\
    lookup_block s1.vs_current_bb fn.fn_blocks = SOME bb /\
    FILTER ^kept (DROP s1.vs_inst_idx bb.bb_instructions) = j::rest
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb` by fs[keep2_state_lookup] >>
  drule_all ru_lookup_block_filter >> strip_tac >>
  qpat_x_assum `fn' = _` (ASSUME_TAC o SYM) >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb'` by metis_tac[] >>
  `MEM bb fn.fn_blocks /\ bb_well_formed bb /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM,lookup_block_label,wf_function_def] >>
  `!i j. i < j /\ j < LENGTH bb.bb_instructions /\ (EL j bb.bb_instructions).inst_opcode = PHI ==>
      (EL i bb.bb_instructions).inst_opcode = PHI` by fs[bb_well_formed_def] >>
  `EVERY (\i. MEM i (fn_insts fn)) bb.bb_instructions` by (simp[EVERY_MEM] >> metis_tac[MEM_fn_insts]) >>
  `!i v. MEM i bb.bb_instructions /\ ~MEM i (fn_insts fn') /\ MEM v i.inst_outputs ==>
      ~MEM v (fn_ir_vars fn')` by metis_tac[ru_deleted_outputs,MEM_fn_insts] >>
  `?tp. eval_phis t bb'.bb_instructions = OK tp /\ keep2_state_agrees fn fn' sp tp` by
    (qpat_assum `bb'.bb_instructions = _` SUBST1_TAC >> irule ru_phi_filter >> metis_tac[]) >>
  `t1 = tp with vs_inst_idx := phi_prefix_length bb'.bb_instructions` by
    (fs[enters_block_def] >> metis_tac[optionTheory.SOME_11]) >>
  qabbrev_tac `s1 = sp with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  qabbrev_tac `i = EL s1.vs_inst_idx bb.bb_instructions` >>
  `sp = s with vs_vars := sp.vs_vars /\ tp = t with vs_vars := tp.vs_vars` by
    metis_tac[lowerDloadSafetyPhiEffectsTheory.ld_phis_only_vars] >>
  `active_inst fn i s1 /\ enters_block fn s s1` by
    (conj_tac
     >- (simp[active_inst_def,Abbr`s1`,Abbr`i`] >> qexists_tac `bb` >>
         simp[venomExecProofsTheory.phi_prefix_length_lt_wf] >> metis_tac[venomExecProofsTheory.eval_phis_preserves_current_bb]) >>
     simp[enters_block_def,Abbr`s1`] >> qexistsl_tac [`bb`,`sp`] >> simp[]) >>
  `ALL_DISTINCT (fn_labels fn')` by metis_tac[ru_function_labels,wf_function_def] >>
  `?b. lookup_block t1.vs_current_bb fn'.fn_blocks = SOME b /\
    t1.vs_inst_idx < LENGTH b.bb_instructions /\ EL t1.vs_inst_idx b.bb_instructions = j` by
    (irule ld_active_lookup >> conj_tac >- fs[fn_labels_def] >> metis_tac[]) >>
  `t1.vs_current_bb = t.vs_current_bb /\ t1.vs_inst_idx = phi_prefix_length bb'.bb_instructions` by
    fs[venom_state_component_equality] >>
  `b = bb'` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `b = bb'` SUBST_ALL_TAC >>
  `DROP t1.vs_inst_idx bb'.bb_instructions = j::DROP (SUC t1.vs_inst_idx) bb'.bb_instructions` by
    metis_tac[DROP_CONS_EL] >>
  `DROP (phi_prefix_length bb'.bb_instructions) bb'.bb_instructions =
    FILTER ^kept (DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions)` by
    (qpat_assum `bb'.bb_instructions = _` SUBST1_TAC >> irule ru_phi_suffix_filter >> first_assum ACCEPT_TAC) >>
  `keep2_ghosts fn fn' (entry_prov fn s G) (entry_taint_vars fn s tn)
      (entry_prov fn' t G') (entry_taint_vars fn' t tn')` by
    (PURE_REWRITE_TAC [entry_prov_def,entry_taint_vars_def] >>
     qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_assum `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb'` (fn th => PURE_REWRITE_TAC [th]) >>
     simp_tac (srw_ss()) [] >>
     qpat_assum `bb'.bb_instructions = _` (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_assum `s.vs_prev_bb = t.vs_prev_bb` (fn th => PURE_REWRITE_TAC [th]) >>
     irule ru_phi_ghosts >> rpt conj_tac >> simp_tac (srw_ss()) [] >>
     metis_tac[fn_ir_vars_member,ru_function_inst_members,MEM_fn_insts,fn_insts_mem_block,operand_var_in_inst_uses]) >>
  qexistsl_tac [`s1`,`i`,`DROP (SUC t1.vs_inst_idx) bb'.bb_instructions`] >>
  `s1.vs_current_bb = s.vs_current_bb /\ s1.vs_inst_idx = phi_prefix_length bb.bb_instructions /\
      s1.vs_gas_readings = s.vs_gas_readings /\ t1.vs_gas_readings = t.vs_gas_readings` by
    fs[Abbr`s1`,venom_state_component_equality] >>
  `keep2_state_agrees fn fn' s1 t1` by metis_tac[Abbr`s1`,ru_keep2_idx] >>
  metis_tac[]
QED


Theorem ru_entry_no_phis[local]:
  wf_function fn /\ first_block_no_phi fn /\ fn_entry_label fn = SOME lbl ==>
  ?bb. lookup_block lbl fn.fn_blocks = SOME bb /\ EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions
Proof
  Cases_on `fn.fn_blocks` >> simp[fn_entry_label_def,entry_block_def,first_block_no_phi_def,lookup_block_def,FIND_thm] >> metis_tac[]
QED

Theorem ru_entry_pair[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  fn' = remove_unused_function_with remove_unused_keep_alloca_op fn /\
  fn_entry_label fn = SOME lbl /\ s.vs_current_bb = lbl /\ t.vs_current_bb = lbl /\
  keep2_state_agrees fn fn' s t /\ keep2_ghosts fn fn' (G:string |-> num # num) tn G' tn' /\
  enters_block fn' t t1 /\ active_inst fn' j t1 ==>
  ?s1 i bb rest. enters_block fn s s1 /\ active_inst fn i s1 /\
    keep2_state_agrees fn fn' s1 t1 /\ s1.vs_gas_readings = s.vs_gas_readings /\
    t1.vs_gas_readings = t.vs_gas_readings /\ keep2_ghosts fn fn' G tn G' tn' /\
    lookup_block s1.vs_current_bb fn.fn_blocks = SOME bb /\
    FILTER ^kept (DROP s1.vs_inst_idx bb.bb_instructions) = j::rest
Proof
  strip_tac >> drule_all ru_entry_no_phis >> strip_tac >>
  `eval_phis s bb.bb_instructions = OK s` by metis_tac[venomExecProofsTheory.eval_phis_no_phis] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by metis_tac[] >>
  drule_all ru_enter_blocks >> strip_tac >>
  metis_tac[]
QED

Theorem ru_lookup_back[local]:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  lookup_function name Ck.ctx_functions = SOME fn' ==>
  ?fn. lookup_function name C.ctx_functions = SOME fn /\
       fn' = remove_unused_function_with remove_unused_keep_alloca_op fn
Proof
  strip_tac >> qpat_x_assum `lookup_function name Ck.ctx_functions = SOME fn'` mp_tac >>
  qpat_assum `Ck = _` (fn th => PURE_REWRITE_TAC [th,lookup_function_ru_context]) >>
  Cases_on `lookup_function name C.ctx_functions` >> simp[]
QED

Theorem ru_pullback_entry[local]:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  ctx_labels_bound C vs.vs_labels /\ keep_padding C Ck vs vs' /\
  Ck.ctx_entry = SOME name /\ lookup_function name Ck.ctx_functions = SOME fn' /\
  fn_entry_label fn' = SOME lbl /\
  enters_block fn' (vs' with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) t /\
  active_inst fn' j t ==>
  pullback_or_stopped (\G tn fn i s. ~decode_stop G tn fn s) vs C
    (ru_keep_pair vs vs' C Ck) [] [] FEMPTY entry_taint fn' j t
Proof
  strip_tac >>
  mp_tac (Q.INST [`C` |-> `C`,`Ck` |-> `Ck`,`name` |-> `name`,`fn'` |-> `fn'`] ru_lookup_back) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `MEM fn C.ctx_functions /\ fn.fn_name = name` by
    metis_tac[lookup_function_MEM,lookup_function_selected_name] >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `fn_entry_label fn = SOME lbl` by metis_tac[ru_function_entry_label] >>
  `C.ctx_entry = SOME name` by
    (qpat_assum `Ck = _` (mp_tac o Q.AP_TERM `\c. c.ctx_entry`) >>
     simp[remove_unused_context_with_def]) >>
  qabbrev_tac `z = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  qabbrev_tac `z' = vs' with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  `gas_variant vs vs'` by fs[keep_padding_def] >>
  `keep2_state_agrees fn fn' z z'` by
    (simp_tac (srw_ss()) [keep2_state_agrees_def,execution_frame_def,Abbr`z`,Abbr`z'`] >>
     qpat_assum `gas_variant vs vs'` (fn th => PURE_ONCE_REWRITE_TAC [REWRITE_RULE [gas_variant_def] th]) >> simp_tac (srw_ss()) []) >>
  `keep2_ghosts fn fn' FEMPTY entry_taint FEMPTY entry_taint` by
    simp[keep2_ghosts_def,entry_taint_def,op_taint_def] >>
  mp_tac (Q.INST [`s` |-> `z`,`t` |-> `z'`,`t1` |-> `t`,`j` |-> `j`,
    `G` |-> `FEMPTY`,`G'` |-> `FEMPTY`,`tn` |-> `entry_taint`,`tn'` |-> `entry_taint`] ru_entry_pair) >>
  impl_tac >- (rpt conj_tac >> simp[Abbr`z`,Abbr`z'`,keep2_ghosts_def,entry_taint_def,op_taint_def] >> metis_tac[Abbr`z`,Abbr`z'`]) >> strip_tac >>
  `frame_reachable_while (\G tn fn i s. ~decode_stop G tn fn s) vs C
    [] [] FEMPTY entry_taint fn i s1` by
    (irule frame_reachable_while_entry >> metis_tac[Abbr`z`]) >>
  `fn' = fn with fn_blocks := fn'.fn_blocks` by metis_tac[ru_function_blocks] >>
  `s1.vs_gas_readings = vs.vs_gas_readings /\ t.vs_gas_readings = vs'.vs_gas_readings` by
    fs[Abbr`z`,Abbr`z'`] >>
  `keep_replay vs vs' 0 s1 t` by simp[keep_replay_def] >>
  `keep_rest C Ck [] fn s1 t` by
    (PURE_REWRITE_TAC [keep_rest_def] >> gen_tac >>
     mp_tac (Q.INST [`C` |-> `C`,`fn` |-> `fn`,`vs` |-> `vs`,`lbl` |-> `lbl`,
       `name` |-> `name`,`s1` |-> `s1`] (cj 1 stack_events_rest_unfold)) >>
     impl_tac >- metis_tac[Abbr`z`] >>
     disch_then (qspec_then `fuel` SUBST1_TAC) >>
     fs[keep_padding_def] >> metis_tac[]) >>
  irule ru_pullback_suffix >>
  rpt (conj_tac THENL [first_assum ACCEPT_TAC,ALL_TAC]) >>
  qexistsl_tac [`FEMPTY`,`[]`,`bb`,`fn`,`i`,`s1`,`[]`,`entry_taint`] >>
  rpt conj_tac
  >~ [`?m. keep_replay _ _ m _ _`] >- (qexists_tac `0` >> first_assum MATCH_ACCEPT_TAC)
  >~ [`?r. FILTER _ _ = _::r`] >- (qexists_tac `rest` >> first_assum MATCH_ACCEPT_TAC)
  >~ [`keep2_frames_agree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`]
  >- fs[keep2_frames_agree_def,lookup_function_ru_context,keep2_ghosts_def,entry_taint_def,op_taint_def]
  >> first_assum MATCH_ACCEPT_TAC
QED

Theorem ru_phi_available_at_exit[local]:
  wf_function fn /\ fn_inst_wf fn /\ MEM bb fn.fn_blocks /\
  bb.bb_label = s.vs_current_bb /\ s.vs_inst_idx < LENGTH bb.bb_instructions /\
  is_terminator (EL s.vs_inst_idx bb.bb_instructions).inst_opcode /\
  sue_boundary_defined fn bb s.vs_inst_idx s /\ def_available_at fn bb NONE v ==>
  v IN FDOM s.vs_vars
Proof
  strip_tac >> fs[def_available_at_def] >>
  Cases_on `def_bb = bb`
  >- (gvs[] >>
      `bb_well_formed bb /\ EVERY inst_wf bb.bb_instructions` by
        metis_tac[wf_function_bb_well_formed,fn_inst_wf_every_bb] >>
      `?k. k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = def_inst` by metis_tac[MEM_EL] >>
      `inst_wf def_inst` by metis_tac[EVERY_MEM] >>
      `~is_terminator def_inst.inst_opcode` by metis_tac[terminator_no_outputs,MEM] >>
      `s.vs_inst_idx = PRE (LENGTH bb.bb_instructions)` by metis_tac[bb_well_formed_def] >>
      `k < s.vs_inst_idx` by (Cases_on `k = s.vs_inst_idx` >> gvs[] >> decide_tac) >>
      fs[sue_boundary_defined_def] >> metis_tac[]) >>
  `def_bb.bb_label <> bb.bb_label` by metis_tac[same_label_same_block] >>
  fs[sue_boundary_defined_def,strict_dom_vars_defined_def] >> metis_tac[]
QED

Theorem ru_phi_source_success[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ sue_frame_defined fn s /\
  active_inst fn i s /\ is_terminator i.inst_opcode /\
  step_inst fuel C i s = OK u /\ ~u.vs_halted /\
  lookup_block u.vs_current_bb fn.fn_blocks = SOME bb ==>
  ?sp. eval_phis u bb.bb_instructions = OK sp
Proof
  strip_tac >> fs[active_inst_def] >>
  rename1 `MEM pb fn.fn_blocks` >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = u.vs_current_bb` by metis_tac[lookup_block_MEM,lookup_block_label] >>
  `bb_well_formed pb /\ EVERY inst_wf pb.bb_instructions` by metis_tac[wf_function_bb_well_formed,fn_inst_wf_every_bb] >>
  `fn_cfg_edge fn s.vs_current_bb u.vs_current_bb` by metis_tac[sue_terminator_cfg_edge] >>
  `FDOM s.vs_vars SUBSET FDOM u.vs_vars` by metis_tac[sue_terminator_domain_mono] >>
  `u.vs_prev_bb = SOME s.vs_current_bb` by metis_tac[is_terminator_not_invoke,step_inst_non_invoke,venomExecProofsTheory.step_inst_base_term_prev_bb] >>
  `sue_boundary_defined fn pb s.vs_inst_idx s` by fs[sue_frame_defined_def] >>
  irule makeSsaCurrentPhiBatchRuntimeTheory.current_phi_batch_success_all >>
  rpt strip_tac >>
  `phi_edge_uses_wf fn bb inst` by (fs[wf_ssa_def,def_dominates_uses_def] >> metis_tac[]) >>
  `?v. MEM (s.vs_current_bb,v) (phi_pairs inst.inst_operands)` by
    (fs[phi_edge_uses_wf_def] >>
     qpat_x_assum `!pred. fn_cfg_edge _ pred _ <=> _` (qspec_then `s.vs_current_bb` mp_tac) >>
     simp[] >> strip_tac >> PairCases_on `p` >> gvs[] >> metis_tac[]) >>
  `?op. resolve_phi s.vs_current_bb inst.inst_operands = SOME op` by metis_tac[phi_pairs_resolve_phi_some] >>
  `?v. op = Var v` by metis_tac[phi_edge_uses_wf_def,resolve_phi_well_formed] >>
  gvs[] >>
  `def_available_at fn pb NONE v'` by
    (drule_all resolved_phi_input_available >> strip_tac >>
     `pb' = pb` by metis_tac[same_label_same_block] >> gvs[]) >>
  `v' IN FDOM s.vs_vars` by (irule ru_phi_available_at_exit >> metis_tac[]) >>
  `v' IN FDOM u.vs_vars` by fs[SUBSET_DEF] >>
  `inst_wf inst` by metis_tac[fn_inst_wf_every_bb,EVERY_MEM] >>
  `?out. inst.inst_outputs = [out]` by
    (fs[inst_wf_def] >> Cases_on `inst.inst_outputs` >> gvs[] >> Cases_on `t` >> gvs[]) >>
  simp[eval_one_phi_def,eval_operand_def,lookup_var_def,FLOOKUP_DEF]
QED

Theorem ru_pullback_block[local]:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  ctx_labels_bound C vs.vs_labels /\
  pullback_or_stopped (\G tn fn i s. ~decode_stop G tn fn s) vs C
    (ru_keep_pair vs vs' C Ck) stk' PG' G' tn' fn' j t /\
  active_inst fn' j t /\ ~decode_stop G' tn' fn' t /\
  is_terminator j.inst_opcode /\ step_inst fuel Ck j t = OK t0 /\
  ~t0.vs_halted /\ enters_block fn' t0 t1 /\ active_inst fn' j2 t1 ==>
  pullback_or_stopped (\G tn fn i s. ~decode_stop G tn fn s) vs C
    (ru_keep_pair vs vs' C Ck) stk' PG' (entry_prov fn' t0 G')
    (entry_taint_vars fn' t0 tn') fn' j2 t1
Proof
  strip_tac >>
  qpat_x_assum `pullback_or_stopped _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [pullback_or_stopped_def,pullback_at_def]) >> fs[] >>
  `frame_reachable vs C stk PG G tn func i s` by metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  drule frame_reachable_functions_member >> strip_tac >>
  `wf_function func /\ fn_inst_wf func /\ wf_ssa func` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `active_inst func i s` by metis_tac[scfg_frame_reachable_active] >>
  `keep2_pair Ck keep_paired stk PG G tn func i s stk' PG' G' tn' fn' j t /\
    (?m. keep_replay vs vs' m s t) /\ keep_rest C Ck stk func s t` by (fs[ru_keep_pair_def] >> metis_tac[]) >>
  `lookup_function func.fn_name Ck.ctx_functions = SOME fn' /\ keep2_ghosts func fn' G tn G' tn' /\
    keep2_frames_agree Ck keep_paired stk PG G tn func i s stk' PG' G' tn' fn' j t /\ keep_paired i j` by
    fs[keep2_pair_def,keep2_frames_agree_def] >>
  `fn' = remove_unused_function_with remove_unused_keep_alloca_op func /\ s.vs_current_bb = t.vs_current_bb` by
    (conj_tac >- metis_tac[ru_matched_fn,o1_ctx_shape_at_def] >> fs[keep2_frames_agree_def,keep2_state_agrees_def]) >>
  drule_all ru_active_positions >> strip_tac >>
  `is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> GAS` by
    (`is_terminator i.inst_opcode` by metis_tac[] >>
     rpt conj_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     qpat_x_assum `is_terminator i.inst_opcode` mp_tac >>
     qpat_assum `i.inst_opcode = _` (fn th => PURE_REWRITE_TAC [th]) >> simp_tac (srw_ss()) [is_terminator_def]) >>
  `i.inst_opcode = GAS ==> (case s.vs_gas_readings of [] => 0w | r::_ => r) =
   (case t.vs_gas_readings of [] => 0w | r::_ => r)` by simp[] >>
  drule_all ru_step_state >> strip_tac >>
  qpat_x_assum `j.inst_opcode <> INVOKE ==> !fuel. _` mp_tac >>
  impl_tac >- metis_tac[] >> disch_then (qspec_then `fuel` strip_assume_tac) >>
  `?u. step_inst fuel C i s = OK u` by
    (qpat_x_assum `keep2_result_rel func fn' _ _` mp_tac >>
     qpat_assum `step_inst fuel Ck j t = OK t0` (fn th => PURE_REWRITE_TAC [th]) >>
     Cases_on `step_inst fuel C i s` >> simp[keep2_result_rel_def]) >>
  `keep2_state_agrees func fn' u t0` by metis_tac[keep2_result_rel_def] >>
  `~u.vs_halted /\ u.vs_current_bb = t0.vs_current_bb` by fs[keep2_state_agrees_def,execution_frame_def] >>
  `MEM t0.vs_current_bb (fn_labels fn')` by
    (fs[enters_block_def,fn_labels_def,MEM_MAP] >> metis_tac[lookup_block_MEM,lookup_block_label]) >>
  `MEM u.vs_current_bb (fn_labels func)` by metis_tac[ru_function_labels] >>
  `?bb2. lookup_block u.vs_current_bb func.fn_blocks = SOME bb2` by
    (fs[fn_labels_def,MEM_MAP] >>
     metis_tac[venomExecPropsTheory.MEM_lookup_block,wf_function_def,fn_labels_def]) >>
  `sue_frame_defined func s` by metis_tac[ru_frame_defined] >>
  `?sp. eval_phis u bb2.bb_instructions = OK sp` by (irule ru_phi_source_success >> metis_tac[]) >>
  mp_tac (Q.INST [`fn` |-> `func`,`fn'` |-> `fn'`,`s` |-> `u`,`t` |-> `t0`,
    `t1` |-> `t1`,`j` |-> `j2`,`bb` |-> `bb2`,`sp` |-> `sp`,
    `G` |-> `G`,`G'` |-> `G'`,`tn` |-> `tn`,`tn'` |-> `tn'`] ru_enter_blocks) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  `frame_reachable_while (\G tn fn i s. ~decode_stop G tn fn s) vs C stk PG
    (entry_prov func u G) (entry_taint_vars func u tn) func i' s1` by
    (irule frame_reachable_while_block >> metis_tac[]) >>
  `keep2_frames_agree Ck keep_paired stk PG (entry_prov func u G) (entry_taint_vars func u tn)
    func i' s1 stk' PG' (entry_prov fn' t0 G') (entry_taint_vars fn' t0 tn') fn' j2 t1` by
    (fs[keep2_frames_agree_def] >> metis_tac[]) >>
  `s1.vs_gas_readings = s.vs_gas_readings /\ t1.vs_gas_readings = t.vs_gas_readings` by
    metis_tac[ru_step_readings,DROP_0] >>
  `?m. keep_replay vs vs' m s1 t1` by (fs[keep_replay_def] >> metis_tac[]) >>
  `keep_rest C Ck stk func s1 t1` by
    (simp_tac bool_ss [keep_rest_def] >> gen_tac >>
     `ALL_DISTINCT (fn_labels func)` by fs[wf_function_def] >>
     `isPREFIX (stack_events_rest fuel' C stk func s1) (stack_events_rest (SUC fuel') C stk func s)` by
       metis_tac[cj 3 stack_events_rest_unfold] >>
     irule keep_pad_prefix >> qexists_tac `stack_events_rest (SUC fuel') C stk func s` >>
     qpat_assum `keep_rest C Ck stk func s t` (mp_tac o Q.SPEC `SUC fuel'` o REWRITE_RULE [keep_rest_def]) >>
     metis_tac[]) >>
  irule ru_pullback_suffix >>
  rpt conj_tac >- REFL_TAC >- first_assum MATCH_ACCEPT_TAC
  >- first_assum MATCH_ACCEPT_TAC >- first_assum MATCH_ACCEPT_TAC >>
  qexistsl_tac [`entry_prov func u G`,`PG`,`bb2`,`func`,`i'`,`s1`,`stk`,`entry_taint_vars func u tn`] >>
  rpt conj_tac >> metis_tac[]
QED

Theorem ru_pullback_call[local]:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  ctx_labels_bound C vs.vs_labels /\
  pullback_or_stopped (\G tn fn i s. ~decode_stop G tn fn s) vs C
    (ru_keep_pair vs vs' C Ck) stk' PG' G' tn' fn' j t /\
  active_inst fn' j t /\ ~decode_stop G' tn' fn' t /\ j.inst_opcode = INVOKE /\
  decode_invoke j = SOME (nm,ops) /\ lookup_function nm Ck.ctx_functions = SOME child' /\
  eval_operands ops t = SOME args /\ setup_callee child' args t = SOME cs /\
  enters_block child' cs t1 /\ active_inst child' j2 t1 ==>
  pullback_or_stopped (\G tn fn i s. ~decode_stop G tn fn s) vs C
    (ru_keep_pair vs vs' C Ck)
    (<| cf_fn := fn'; cf_inst := j; cf_state := t; cf_params := PG'; cf_prov := G'; cf_tvar := tn'.t_var |> :: stk')
    (MAP (op_prov G') ops) FEMPTY (tn' with t_var := FEMPTY) child' j2 t1
Proof
  strip_tac >>
  `?child. lookup_function nm C.ctx_functions = SOME child /\
    child' = remove_unused_function_with remove_unused_keep_alloca_op child` by metis_tac[ru_lookup_back] >>
  qpat_x_assum `pullback_or_stopped _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [pullback_or_stopped_def,pullback_at_def]) >> fs[] >>
  `frame_reachable vs C stk PG G tn func i s` by metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  drule frame_reachable_functions_member >> strip_tac >>
  `MEM child C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `wf_function func /\ fn_inst_wf func /\ wf_ssa func /\
    wf_function child /\ fn_inst_wf child /\ wf_ssa child /\ first_block_no_phi child` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `active_inst func i s` by metis_tac[scfg_frame_reachable_active] >>
  `keep2_pair Ck keep_paired stk PG G tn func i s stk' PG' G' tn' fn' j t /\
    (?m. keep_replay vs vs' m s t) /\ keep_rest C Ck stk func s t` by (fs[ru_keep_pair_def] >> metis_tac[]) >>
  `lookup_function func.fn_name Ck.ctx_functions = SOME fn' /\
    keep2_frames_agree Ck keep_paired stk PG G tn func i s stk' PG' G' tn' fn' j t /\
    keep2_state_agrees func fn' s t /\ keep2_ghosts func fn' G tn G' tn' /\ keep_paired i j` by
    fs[keep2_pair_def,keep2_frames_agree_def] >>
  `fn' = remove_unused_function_with remove_unused_keep_alloca_op func /\ s.vs_current_bb = t.vs_current_bb` by
    (conj_tac >- metis_tac[ru_matched_fn,o1_ctx_shape_at_def] >> fs[keep2_state_agrees_def]) >>
  drule_all ru_active_positions >> strip_tac >>
  `i.inst_opcode = INVOKE /\ i.inst_opcode <> GAS` by (`i.inst_opcode = INVOKE` by metis_tac[] >> simp[]) >>
  `i.inst_opcode = GAS ==> (case s.vs_gas_readings of [] => 0w | r::_ => r) =
   (case t.vs_gas_readings of [] => 0w | r::_ => r)` by simp[] >>
  drule_all ru_step_state >> strip_tac >>
  `decode_invoke i = SOME (nm,ops) /\ eval_operands ops s = SOME args /\
    MAP (op_prov G') ops = MAP (op_prov G) ops` by metis_tac[] >>
  `?z. setup_callee child args s = SOME z /\ keep2_state_agrees child child' z cs /\
    z.vs_gas_readings = s.vs_gas_readings /\ cs.vs_gas_readings = t.vs_gas_readings` by
    (`keep2_state_agrees fn' func t s` by (fs[keep2_state_agrees_def,INTER_COMM] >> metis_tac[]) >>
     mp_tac (Q.INST [`fn` |-> `fn'`,`fn'` |-> `func`,`s` |-> `t`,`t` |-> `s`,
       `g` |-> `child'`,`g'` |-> `child`,`args` |-> `args`,`u` |-> `cs`] ru_kept_setup) >>
     impl_tac >- metis_tac[ru_function_entry_label] >> strip_tac >>
     qexists_tac `v` >> fs[keep2_state_agrees_def,INTER_COMM] >> metis_tac[]) >>
  `?lbl. fn_entry_label child = SOME lbl /\ z.vs_current_bb = lbl /\ cs.vs_current_bb = lbl` by
    metis_tac[setup_callee_fn_entry_state,fn_entry_state_def,keep2_state_agrees_def] >>
  `tn' with t_var := FEMPTY = tn with t_var := FEMPTY` by fs[keep2_ghosts_def] >>
  `keep2_ghosts child child' (FEMPTY:string |-> num # num) (tn with t_var := FEMPTY)
    FEMPTY (tn' with t_var := FEMPTY)` by simp[keep2_ghosts_def,op_taint_def] >>
  mp_tac (Q.INST [`fn` |-> `child`,`fn'` |-> `child'`,`s` |-> `z`,`t` |-> `cs`,
    `t1` |-> `t1`,`j` |-> `j2`,`G` |-> `FEMPTY`,`G'` |-> `FEMPTY`,
    `tn` |-> `tn with t_var := FEMPTY`,`tn'` |-> `tn' with t_var := FEMPTY`,`lbl` |-> `lbl`] ru_entry_pair) >>
  impl_tac >- (rpt conj_tac >> metis_tac[]) >> strip_tac >>
  qabbrev_tac `frame = <| cf_fn := func; cf_inst := i; cf_state := s; cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |>` >>
  qabbrev_tac `frame' = <| cf_fn := fn'; cf_inst := j; cf_state := t; cf_params := PG'; cf_prov := G'; cf_tvar := tn'.t_var |>` >>
  `frame_reachable_while (\G tn fn i s. ~decode_stop G tn fn s) vs C
     (frame::stk) (MAP (op_prov G) ops) FEMPTY (tn with t_var := FEMPTY) child i' s1` by
    (simp_tac bool_ss [Abbr`frame`] >> irule frame_reachable_while_call >> metis_tac[]) >>
  `child.fn_name = nm` by metis_tac[lookup_function_selected_name] >>
  `child' = child with fn_blocks := child'.fn_blocks` by metis_tac[ru_function_blocks] >>
  `keep2_frames_agree Ck keep_paired (frame::stk) (MAP (op_prov G) ops) (FEMPTY:string |-> num # num) (tn with t_var := FEMPTY)
    child i' s1 (frame'::stk') (MAP (op_prov G') ops) FEMPTY (tn' with t_var := FEMPTY) child' j2 t1` by
    (fs[keep2_frames_agree_def,Abbr`frame`,Abbr`frame'`,keep2_ghosts_def,op_taint_def,entry_taint_def] >> metis_tac[]) >>
  `s1.vs_gas_readings = s.vs_gas_readings /\ t1.vs_gas_readings = t.vs_gas_readings` by metis_tac[] >>
  `?m. keep_replay vs vs' m s1 t1` by (fs[keep_replay_def] >> metis_tac[]) >>
  `keep_rest C Ck (frame::stk) child s1 t1` by
    (simp_tac bool_ss [keep_rest_def] >> gen_tac >>
     `ALL_DISTINCT (fn_labels func)` by fs[wf_function_def] >>
     `isPREFIX (stack_events_rest fuel C (frame::stk) child s1) (stack_events_rest (SUC fuel) C stk func s)` by
       (simp_tac bool_ss [Abbr`frame`] >> metis_tac[cj 4 stack_events_rest_unfold]) >>
     irule keep_pad_prefix >> qexists_tac `stack_events_rest (SUC fuel) C stk func s` >>
     qpat_assum `keep_rest C Ck stk func s t` (mp_tac o Q.SPEC `SUC fuel` o REWRITE_RULE [keep_rest_def]) >>
     metis_tac[]) >>
  qpat_assum `Abbrev (frame' = _)` (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  irule ru_pullback_suffix >>
  rpt conj_tac >- REFL_TAC >- first_assum MATCH_ACCEPT_TAC
  >- first_assum MATCH_ACCEPT_TAC >- first_assum MATCH_ACCEPT_TAC >>
  qexistsl_tac [`FEMPTY`,`MAP (op_prov G) ops`,`bb''`,`child`,`i'`,`s1`,`frame::stk`,`tn with t_var := FEMPTY`] >>
  rpt conj_tac
  >~ [`?m. keep_replay _ _ m _ _`] >- (qexists_tac `m'` >> first_assum MATCH_ACCEPT_TAC)
  >~ [`?r. FILTER _ _ = _::r`] >- (qexists_tac `rest` >> metis_tac[])
  >> qpat_assum `Ck = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  qpat_assum `child' = remove_unused_function_with _ _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  qpat_assum `MAP (op_prov G') ops = MAP (op_prov G) ops` (fn th => RULE_ASSUM_TAC (PURE_REWRITE_RULE [th]) >> PURE_REWRITE_TAC [th]) >>
  first_assum MATCH_ACCEPT_TAC
QED

Theorem ru_pullback_return[local]:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  ctx_labels_bound C vs.vs_labels /\
  pullback_or_stopped (\G tn fn i s. ~decode_stop G tn fn s) vs C
    (ru_keep_pair vs vs' C Ck) (f'::stk') PG' G' tn' fn' j t /\
  active_inst fn' j t /\ ~decode_stop G' tn' fn' t /\
  step_inst fuel Ck j t = IntRet ret e' /\
  bind_outputs f'.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state f'.cf_state e')) = SOME t1 /\
  active_inst f'.cf_fn j2 (t1 with vs_inst_idx := SUC f'.cf_state.vs_inst_idx) ==>
  pullback_or_stopped (\G tn fn i s. ~decode_stop G tn fn s) vs C
    (ru_keep_pair vs vs' C Ck) stk' f'.cf_params (DRESTRICT f'.cf_prov (COMPL (set f'.cf_inst.inst_outputs)))
    (tn' with t_var := DRESTRICT f'.cf_tvar (COMPL (set f'.cf_inst.inst_outputs)))
    f'.cf_fn j2 (t1 with vs_inst_idx := SUC f'.cf_state.vs_inst_idx)
Proof
  strip_tac >>
  qpat_x_assum `pullback_or_stopped _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [pullback_or_stopped_def,pullback_at_def]) >> fs[] >>
  `frame_reachable vs C stk PG G tn func i s` by metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  drule frame_reachable_functions_member >> strip_tac >>
  `ctx_wf C /\ wf_function func /\ fn_inst_wf func /\ wf_ssa func /\ EVERY wf_function C.ctx_functions` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `EVERY (\f. ALL_DISTINCT (MAP (\bb. bb.bb_label) f.fn_blocks)) C.ctx_functions` by
    fs[EVERY_MEM,wf_function_def,fn_labels_def] >>
  drule_all lowerDloadReachabilityTheory.ld_frame_reachable_prefix_distinct >> strip_tac >>
  `active_inst func i s` by metis_tac[o1PassLiftTheory.frame_reach_active] >>
  `keep2_pair Ck keep_paired stk PG G tn func i s (f'::stk') PG' G' tn' fn' j t /\
    (?m. keep_replay vs vs' m s t) /\ keep_rest C Ck stk func s t` by (fs[ru_keep_pair_def] >> metis_tac[]) >>
  `lookup_function func.fn_name Ck.ctx_functions = SOME fn' /\
    keep2_frames_agree Ck keep_paired stk PG G tn func i s (f'::stk') PG' G' tn' fn' j t /\
    keep2_state_agrees func fn' s t /\ keep2_ghosts func fn' G tn G' tn' /\ keep_paired i j` by
    (qpat_assum `keep2_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [keep2_pair_def]) >>
     qpat_assum `keep2_frames_agree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [keep2_frames_agree_def]) >> metis_tac[]) >>
  `fn' = remove_unused_function_with remove_unused_keep_alloca_op func /\ s.vs_current_bb = t.vs_current_bb` by
    (conj_tac >- metis_tac[ru_matched_fn] >> fs[keep2_state_agrees_def]) >>
  drule_all ru_active_positions >> strip_tac >>
  `j.inst_opcode <> INVOKE` by metis_tac[step_inst_intret_not_invoke] >>
  `MEM j.inst_opcode [RET; RETFMP; DRET]` by metis_tac[step_inst_intret_opcodes] >>
  `j.inst_opcode <> GAS` by
    (strip_tac >> qpat_x_assum `MEM j.inst_opcode _` mp_tac >>
     qpat_assum `j.inst_opcode = GAS` (fn th => PURE_REWRITE_TAC [th]) >> EVAL_TAC) >>
  qpat_x_assum `MEM j.inst_opcode _` kall_tac >>
  `i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE` by metis_tac[] >>
  `i.inst_opcode = GAS ==> (case s.vs_gas_readings of [] => 0w | r::_ => r) =
    (case t.vs_gas_readings of [] => 0w | r::_ => r)` by simp[] >>
  drule_all ru_step_state >> strip_tac >>
  qpat_x_assum `j.inst_opcode <> INVOKE ==> !fuel. _` mp_tac >>
  impl_tac >- first_assum ACCEPT_TAC >> disch_then (qspec_then `fuel` strip_assume_tac) >>
  `?e. step_inst fuel C i s = IntRet ret e /\
       execution_frame (e with vs_gas_readings := []) = execution_frame (e' with vs_gas_readings := [])` by
    (qpat_x_assum `keep2_result_rel func fn' _ _` mp_tac >>
     qpat_assum `step_inst fuel Ck j t = IntRet ret e'` (fn th => PURE_REWRITE_TAC [th]) >>
     Cases_on `step_inst fuel C i s` >> simp[keep2_result_rel_def] >> metis_tac[]) >>
  `e.vs_gas_readings = s.vs_gas_readings /\ e'.vs_gas_readings = t.vs_gas_readings` by
    (`gas_count_suffix 0 s (step_inst fuel C i s) /\ gas_count_suffix 0 t (step_inst fuel Ck j t)` by
       (rpt conj_tac >> metis_tac[kept_gas_replay,gas_replay_at_suffix] ) >>
     qpat_x_assum `gas_count_suffix 0 s _` mp_tac >>
     qpat_x_assum `gas_count_suffix 0 t _` mp_tac >>
     qpat_assum `step_inst fuel C i s = IntRet ret e` (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_assum `step_inst fuel Ck j t = IntRet ret e'` (fn th => PURE_REWRITE_TAC [th]) >>
     simp_tac (srw_ss()) [gas_count_suffix_def]) >>
  `tn' with t_var := FEMPTY = tn with t_var := FEMPTY` by fs[keep2_ghosts_def] >>
  namedCases_on `stk` ["","f ds"] >> fs[keep2_frames_agree_def] >>
  `active_inst f.cf_fn f.cf_inst f.cf_state` by
    (fs[lowerDloadReachabilityTheory.ld_stack_origin_cons] >> metis_tac[o1PassLiftTheory.frame_reach_active]) >>
  `wf_function f.cf_fn /\ fn_inst_wf f.cf_fn /\ wf_ssa f.cf_fn /\ MEM f.cf_fn C.ctx_functions` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `f'.cf_fn = remove_unused_function_with remove_unused_keep_alloca_op f.cf_fn` by metis_tac[ru_matched_fn] >>
  `f.cf_state.vs_current_bb = f'.cf_state.vs_current_bb` by fs[keep2_state_agrees_def] >>
  mp_tac (Q.INST [`fn` |-> `f.cf_fn`,`fn'` |-> `f'.cf_fn`,`i` |-> `f.cf_inst`,`j` |-> `f'.cf_inst`,
    `s` |-> `f.cf_state`,`t` |-> `f'.cf_state`] ru_active_positions) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  `f.cf_inst.inst_outputs = f'.cf_inst.inst_outputs` by metis_tac[] >>
  qabbrev_tac `b = adopt_return_fmp ret (merge_callee_state f.cf_state e)` >>
  qabbrev_tac `b' = adopt_return_fmp ret (merge_callee_state f'.cf_state e')` >>
  `keep2_state_agrees f.cf_fn f'.cf_fn b b'` by
    (simp_tac bool_ss [Abbr`b`,Abbr`b'`] >> irule ru_keep2_merge >> fs[execution_frame_def] >> metis_tac[]) >>
  `?r. bind_outputs f.cf_inst.inst_outputs ret.iret_values b = SOME r /\
    keep2_state_agrees f.cf_fn f'.cf_fn r t1 /\
    r.vs_gas_readings = b.vs_gas_readings /\ t1.vs_gas_readings = b'.vs_gas_readings` by
    (`keep2_state_agrees f'.cf_fn f.cf_fn b' b` by (fs[keep2_state_agrees_def,INTER_COMM] >> metis_tac[]) >>
     mp_tac (Q.INST [`fn` |-> `f'.cf_fn`,`fn'` |-> `f.cf_fn`,`s` |-> `b'`,`t` |-> `b`,
       `outs` |-> `f'.cf_inst.inst_outputs`,`vals` |-> `ret.iret_values`,`u` |-> `t1`] ru_keep2_bind) >>
     impl_tac >- metis_tac[Abbr`b'`] >> strip_tac >> qexists_tac `v` >>
     fs[keep2_state_agrees_def,INTER_COMM] >> metis_tac[]) >>
  `bind_outputs f.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state f.cf_state e)) = SOME r` by metis_tac[Abbr`b`] >>
  `r.vs_current_bb = f.cf_state.vs_current_bb /\ t1.vs_current_bb = f'.cf_state.vs_current_bb` by
    metis_tac[frameHistoryCfgTheory.return_binding_current_bb] >>
  mp_tac (Q.INST [`fn` |-> `f.cf_fn`,`fn'` |-> `f'.cf_fn`,`i` |-> `f.cf_inst`,`j` |-> `f'.cf_inst`,
    `s` |-> `f.cf_state`,`t` |-> `f'.cf_state`,`s1` |-> `r`,`t1` |-> `t1`,`j2` |-> `j2`] ru_after_kept) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  rename1 `lookup_block r.vs_current_bb f.cf_fn.fn_blocks = SOME rb` >>
  qabbrev_tac `rs = r with vs_inst_idx := SUC f.cf_state.vs_inst_idx` >>
  qabbrev_tac `rt = t1 with vs_inst_idx := SUC f'.cf_state.vs_inst_idx` >>
  qabbrev_tac `H = DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs))` >>
  qabbrev_tac `H' = DRESTRICT f'.cf_prov (COMPL (set f'.cf_inst.inst_outputs))` >>
  qabbrev_tac `un = tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs))` >>
  qabbrev_tac `un' = tn' with t_var := DRESTRICT f'.cf_tvar (COMPL (set f'.cf_inst.inst_outputs))` >>
  `frame_reachable_while (\G tn fn i s. ~decode_stop G tn fn s) vs C ds f.cf_params H un f.cf_fn i2 rs` by
    (qpat_assum `Abbrev (H = _)` (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     qpat_assum `Abbrev (un = _)` (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     qpat_assum `Abbrev (rs = _)` (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     irule frame_reachable_while_ret >> metis_tac[]) >>
  `keep2_ghosts f.cf_fn f'.cf_fn H un H' un'` by
    (qpat_assum `Abbrev (H = _)` (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     qpat_assum `Abbrev (H' = _)` (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     qpat_assum `Abbrev (un = _)` (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     qpat_assum `Abbrev (un' = _)` (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     qpat_assum `f.cf_inst.inst_outputs = f'.cf_inst.inst_outputs` (fn th => PURE_REWRITE_TAC [th]) >>
     irule keep2_return_ghosts >> simp[fn_ir_vars_member] >> metis_tac[ru_function_inst_members,MEM_fn_insts,fn_insts_mem_block]) >>
  `keep2_state_agrees f.cf_fn f'.cf_fn rs rt` by
    fs[keep2_state_lookup,execution_frame_def,lookup_var_def,Abbr`rs`,Abbr`rt`] >>
  `keep2_frames_agree Ck keep_paired ds f.cf_params H un f.cf_fn i2 rs
    stk' f'.cf_params H' un' f'.cf_fn j2 rt` by fs[keep2_frames_agree_def] >>
  `rs.vs_gas_readings = s.vs_gas_readings /\ rt.vs_gas_readings = t.vs_gas_readings` by
    (simp_tac (srw_ss()) [Abbr`rs`,Abbr`rt`] >>
     fs[Abbr`b`,Abbr`b'`,gas_merge_callee_readings,gas_adopt_return_readings]) >>
  `?m. keep_replay vs vs' m rs rt` by (fs[keep_replay_def] >> metis_tac[]) >>
  `keep_rest C Ck ds f.cf_fn rs rt` by
    (simp_tac bool_ss [keep_rest_def] >> gen_tac >>
     `ALL_DISTINCT (fn_labels func)` by fs[wf_function_def] >>
     `stack_events_rest fuel' C ds f.cf_fn rs = stack_events_rest fuel' C (f::ds) func s` by
       (simp_tac bool_ss [Abbr`rs`] >> metis_tac[cj 5 stack_events_rest_unfold]) >>
     qpat_assum `keep_rest C Ck (f::ds) func s t` (mp_tac o Q.SPEC `fuel'` o REWRITE_RULE [keep_rest_def]) >>
     metis_tac[]) >>
  mp_tac (Q.INST [`fn` |-> `f.cf_fn`,`fn'` |-> `f'.cf_fn`,`i` |-> `i2`,`j` |-> `j2`,
    `s` |-> `rs`,`t` |-> `rt`,`stk` |-> `ds`,`stk'` |-> `stk'`,
    `PG` |-> `f.cf_params`,`PG'` |-> `f'.cf_params`,`G` |-> `H`,`G'` |-> `H'`,
    `tn` |-> `un`,`tn'` |-> `un'`,`bb` |-> `rb`,`C` |-> `C`,`Ck` |-> `Ck`,`vs` |-> `vs`,`vs'` |-> `vs'`] ru_pullback_suffix) >>
  impl_tac >- (fs[Abbr`rs`,Abbr`rt`] >> metis_tac[]) >>
  simp[Abbr`H'`,Abbr`un'`,Abbr`rt`]
QED

Theorem ru_keep_pullback_cases:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\ o1_ctx_shape_at ShapeO2 C /\
  keep_padding C Ck vs vs' /\ ctx_labels_bound C vs.vs_labels ==>
  pullback_cases (\G tn fn i s. ~decode_stop G tn fn s) vs' Ck
    (pullback_or_stopped (\G tn fn i s. ~decode_stop G tn fn s) vs C
       (ru_keep_pair vs vs' C Ck))
Proof
  strip_tac >> simp[pullback_cases_def,pullback_return_case_def] >>
  rpt conj_tac >> rpt gen_tac >> strip_tac
  >- metis_tac[ru_pullback_entry]
  >- metis_tac[ru_pullback_next]
  >- metis_tac[ru_pullback_block]
  >- metis_tac[ru_pullback_call]
  >> metis_tac[ru_pullback_return]
QED

val held_operand = ``\op. !v. op = Var v ==> MEM v (fn_ir_vars fn')``;

Theorem ru_revert_operand[local]:
  MEM i (fn_insts fn') /\ MEM op i.inst_operands ==> (^held_operand) op
Proof
  simp[fn_ir_vars_member] >>
  metis_tac[fn_insts_mem_block,operand_var_in_inst_uses]
QED

Theorem ru_revert_step[local]:
  MEM i (fn_insts fn') /\ (^held_operand) op /\ step_back_assign i op = SOME a ==>
  (^held_operand) a
Proof
  Cases_on `op` >> simp[step_back_assign_def,AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  Cases_on `i.inst_operands` >> fs[] >> metis_tac[ru_revert_operand,MEM]
QED

Theorem ru_revert_filter_same[local]:
  !xs a b.
    fn' = remove_unused_function_with remove_unused_keep_alloca_op fn /\
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    EVERY (\i. MEM i (fn_insts fn)) xs /\ (^held_operand) a /\ (^held_operand) b /\
    same_after_assigns xs a b ==> same_after_assigns (FILTER ^kept xs) a b
Proof
  Induct >- simp[same_after_assigns_def] >>
  rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  Cases_on `a = b` >- metis_tac[contextCodegenRelPropsTheory.same_after_assigns_refl] >>
  qpat_x_assum `same_after_assigns (_::_) a b` mp_tac >>
  simp_tac (srw_ss()) [same_after_assigns_def] >>
  qpat_assum `a <> b` (fn th => PURE_REWRITE_TAC [th]) >> simp_tac (srw_ss()) [] >>
  Cases_on `MEM h (fn_insts fn')`
  >- (qpat_assum `MEM h (fn_insts fn')` (fn th => PURE_REWRITE_TAC [th]) >>
      simp_tac (srw_ss()) [same_after_assigns_def] >>
      qpat_assum `a <> b` (fn th => PURE_REWRITE_TAC [th]) >> simp_tac (srw_ss()) [] >>
      Cases_on `step_back_assign h a` >> Cases_on `step_back_assign h b` >>
      simp_tac (srw_ss()) [] >> strip_tac >>
      first_x_assum irule >> fs[] >> metis_tac[ru_revert_step]) >>
  `MEM h (fn_insts fn) /\ EVERY (\i. MEM i (fn_insts fn)) xs` by fs[] >>
  `step_back_assign h a = SOME a /\ step_back_assign h b = SOME b` by
    (Cases_on `a` >> Cases_on `b` >> fs[step_back_assign_def] >> metis_tac[ru_deleted_outputs]) >>
  qpat_assum `~MEM h (fn_insts fn')` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `step_back_assign h a = _` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `step_back_assign h b = _` (fn th => PURE_REWRITE_TAC [th]) >>
  simp_tac (srw_ss()) [] >> metis_tac[]
QED

Theorem ru_revert_filter_resolve[local]:
  !xs op.
    fn' = remove_unused_function_with remove_unused_keep_alloca_op fn /\
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    EVERY (\i. MEM i (fn_insts fn)) xs /\ (^held_operand) op ==>
    resolve_block_assigns (FILTER ^kept xs) op = resolve_block_assigns xs op /\
    (^held_operand) (resolve_block_assigns xs op)
Proof
  Induct >- simp[resolve_block_assigns_def] >>
  rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `MEM h (fn_insts fn) /\ EVERY (\i. MEM i (fn_insts fn)) xs` by fs[] >>
  `!op. (^held_operand) op ==>
    resolve_block_assigns (FILTER ^kept xs) op = resolve_block_assigns xs op /\
    (^held_operand) (resolve_block_assigns xs op)` by metis_tac[] >>
  `!v. ~MEM h (fn_insts fn') /\ MEM v (fn_ir_vars fn') ==> ~MEM v h.inst_outputs` by
    metis_tac[ru_deleted_outputs] >>
  `LENGTH h.inst_operands = 1 ==> MEM (HD h.inst_operands) h.inst_operands` by
    (Cases_on `h.inst_operands` >> simp[]) >>
  qpat_x_assum `fn' = _` kall_tac >>
  Cases_on `op` >> simp[resolve_block_assigns_def] >>
  rename1 `Var v` >>
  `MEM v (fn_ir_vars fn')` by fs[] >>
  Cases_on `MEM h (fn_insts fn')` >> simp[resolve_block_assigns_def] >>
  Cases_on `MEM v h.inst_outputs` >> simp[] >>
  Cases_on `h.inst_opcode = ASSIGN /\ h.inst_outputs = [v] /\ LENGTH h.inst_operands = 1` >> simp[] >>
  fs[]
  >~ [`resolve_block_assigns (FILTER _ _) (HD h.inst_operands) = _ /\ _`] >-
    (qpat_assum `!op. (!v. op = Var v ==> _) ==> _` (qspec_then `HD h.inst_operands` mp_tac) >>
     impl_tac >- (mp_tac (Q.INST [`i` |-> `h`,`op` |-> `HD h.inst_operands`] ru_revert_operand) >> simp[]) >>
     DISCH_THEN ACCEPT_TAC)
  >> qpat_assum `!op. (!v. op = Var v ==> _) ==> _` (qspec_then `Var v` mp_tac) >> simp[]
QED

Theorem ru_revert_pair_filter[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  fn' = remove_unused_function_with remove_unused_keep_alloca_op fn /\
  MEM bb fn.fn_blocks /\ bb'.bb_instructions = FILTER ^kept bb.bb_instructions /\
  revert_forward_pair bb i j ==>
  revert_forward_pair bb' (LENGTH (FILTER ^kept (TAKE i bb.bb_instructions)))
    (LENGTH (FILTER ^kept (TAKE j bb.bb_instructions)))
Proof
  strip_tac >> drule revert_forward_pair_split >> strip_tac >>
  `MEM a (fn_insts fn) /\ MEM b (fn_insts fn) /\
    EVERY (\i. MEM i (fn_insts fn)) (REVERSE pre) /\
    EVERY (\i. MEM i (fn_insts fn)) (REVERSE mid)` by
    (simp[EVERY_MEM,MEM_REVERSE] >> metis_tac[MEM_fn_insts,MEM_APPEND,MEM]) >>
  `MEM a (fn_insts fn') /\ MEM b (fn_insts fn')` by
    (rpt conj_tac >> mp_tac (Q.INST [`preserve` |-> `remove_unused_keep_alloca_op`] ru_function_inst_members) >>
     simp[remove_unused_keep_alloca_op_def,removeUnusedDefsTheory.remove_unused_must_preserve_op_def,is_removable_def,is_volatile_def,is_terminator_def] >> metis_tac[]) >>
  `(^held_operand) p /\ (^held_operand) src /\ (^held_operand) rds /\
    (^held_operand) p' /\ (^held_operand) rds'` by
    (rpt conj_tac >> irule ru_revert_operand >> metis_tac[MEM]) >>
  `resolve_block_assigns (REVERSE (FILTER ^kept mid)) p' = resolve_block_assigns (REVERSE mid) p' /\
    resolve_block_assigns (REVERSE (FILTER ^kept mid)) rds' = resolve_block_assigns (REVERSE mid) rds' /\
    (^held_operand) (resolve_block_assigns (REVERSE mid) p') /\
    (^held_operand) (resolve_block_assigns (REVERSE mid) rds')` by
    (simp_tac (srw_ss()) [GSYM FILTER_REVERSE] >> metis_tac[ru_revert_filter_resolve]) >>
  `same_after_assigns (REVERSE (FILTER ^kept pre)) src (Lit 0w) /\
    same_after_assigns (REVERSE (FILTER ^kept pre)) p (resolve_block_assigns (REVERSE (FILTER ^kept mid)) p') /\
    same_after_assigns (REVERSE (FILTER ^kept pre)) rds (resolve_block_assigns (REVERSE (FILTER ^kept mid)) rds')` by
    (simp_tac (srw_ss()) [GSYM FILTER_REVERSE] >>
     `(^held_operand) (Lit 0w)` by simp[] >> metis_tac[ru_revert_filter_same,FILTER_REVERSE]) >>
  qpat_x_assum `fn' = _` kall_tac >>
  `TAKE i bb.bb_instructions = pre /\ TAKE j bb.bb_instructions = pre ++ a::mid` by
    (simp[TAKE_APPEND,TAKE_LENGTH_TOO_LONG] >> decide_tac) >>
  `bb'.bb_instructions = FILTER ^kept pre ++ a::FILTER ^kept mid ++ b::FILTER ^kept post` by
    simp[FILTER_APPEND] >>
  simp[FILTER_APPEND] >>
  irule revert_forward_pair_segment >>
  conj_tac >- fs[EVERY_MEM,MEM_FILTER] >>
  qexistsl_tac [`a`,`b`,`p`,`p'`,`FILTER ^kept post`,`rds`,`rds'`,`src`] >>
  simp[EVERY_FILTER] >> metis_tac[]
QED

Theorem ru_kept_revert[local]:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  frame_reachable vs C stk PG G tn fn i s /\
  keep2_pair Ck keep_paired stk PG G tn fn i s stk' PG' G' tn' fn' j t ==>
  in_revert_forward fn s ==> in_revert_forward fn' t
Proof
  strip_tac >>
  drule frame_reachable_functions_member >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `active_inst fn i s` by metis_tac[scfg_frame_reachable_active] >>
  drule_all ru_kept_inputs >> strip_tac >>
  `lookup_function fn.fn_name Ck.ctx_functions = SOME fn' /\ active_inst fn' j t /\
    keep_paired i j /\ s.vs_current_bb = t.vs_current_bb` by
    fs[keep2_pair_def,keep2_frames_agree_def,keep2_state_agrees_def] >>
  `fn' = remove_unused_function_with remove_unused_keep_alloca_op fn` by metis_tac[ru_matched_fn,o1_ctx_shape_at_def] >>
  drule_all ru_active_positions >> strip_tac >>
  `bb'.bb_instructions = FILTER ^kept bb.bb_instructions /\
    t.vs_inst_idx = LENGTH (FILTER ^kept (TAKE s.vs_inst_idx bb.bb_instructions))` by
    (mp_tac (Q.INST [`j` |-> `t.vs_inst_idx`,`k` |-> `s.vs_inst_idx`,`l` |-> `s.vs_current_bb`] ru_kept_position) >>
     impl_tac >- metis_tac[] >> strip_tac >> conj_tac >> first_assum MATCH_ACCEPT_TAC) >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  PURE_REWRITE_TAC [in_revert_forward_def,revert_forward_at_def] >>
  strip_tac >>
  (qexists_tac `bb'` >> conj_tac >- first_assum ACCEPT_TAC >>
   `bb'' = bb` by metis_tac[optionTheory.SOME_11] >>
   qexists_tac `LENGTH (FILTER ^kept (TAKE j' bb.bb_instructions))` >>
   metis_tac[ru_revert_pair_filter])
QED

Theorem ru_keep_boundary_run_ok:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o2_src_pre D lo C vs /\ EVERY (\fn. wf_ssa fn) C.ctx_functions ==>
  boundary_run_ok lo vs C (ru_keep_pair vs vs' C Ck)
Proof
  strip_tac >> simp[boundary_run_ok_def] >> rpt gen_tac >>
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `frame_reachable vs C stk PG G tn fn i s` by metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  `keep2_pair Ck keep_paired stk PG G tn fn i s stk' PG' G' tn' fn' j t` by fs[ru_keep_pair_def] >>
  `o1_ctx_shape_at ShapeO2 C` by fs[o2_src_pre_def] >>
  drule_all ru_kept_inputs >> strip_tac >>
  drule frame_reachable_functions_member >> strip_tac >>
  `fn_inst_wf fn` by fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `inst_wf i` by
    (`active_inst fn i s` by metis_tac[scfg_frame_reachable_active] >>
     fs[fn_inst_wf_def,active_inst_def] >> metis_tac[EL_MEM]) >>
  conj_tac >- (disj1_tac >> simp_tac bool_ss [ptr_state_ok_def] >>
    `source_memory_read_ranges j t = source_memory_read_ranges i s /\
     source_memory_write_ranges j t = source_memory_write_ranges i s` by
      (mp_tac (BETA_RULE (Q.INST [`f` |-> `\op:operand. op`] keep2_ranges_map)) >>
       simp[MAP_ID]) >>
    `in_revert_forward fn s ==> in_revert_forward fn' t` by metis_tac[ru_kept_revert] >>
    `access_ok lo G fn i s /\ taint_ok fn tn i s` by fs[ptr_state_ok_def] >>
    conj_tac
    >- (mp_tac (BETA_RULE (Q.INST [`f` |-> `\op:operand. op`] keep2_access_map)) >>
        simp[MAP_ID] >> metis_tac[]) >>
    `tn'.t_mem = tn.t_mem` by
      (qpat_assum `keep2_ghosts _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [keep2_ghosts_def]) >>
       qpat_assum `tn' with t_var := FEMPTY = tn with t_var := FEMPTY`
         (ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o Q.AP_TERM `\tn. tn.t_mem`)) >>
    mp_tac (BETA_RULE (Q.INST [`f` |-> `\op:operand. op`] keep2_taint_map)) >>
    simp[MAP_ID] >> metis_tac[]) >>
  metis_tac[keep2_pair_def,keep2_alloc_bound_ok]
QED

Theorem ru_keep_mem_carry:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o2_src_pre D lo C vs /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  frame_reachable vs C stk PG G tn fn i s /\
  keep2_pair Ck keep_paired stk PG G tn fn i s stk' PG' G' tn' fn' j t ==>
  ctx_dload_count Ck <= ctx_dload_count C /\
  (ctx_has_dalloca Ck ==> ctx_has_dalloca C) /\
  (raw_mem_ok C fn i s ==> raw_mem_ok Ck fn' j t) /\
  (dload_offset_ok C fn i s ==> dload_offset_ok Ck fn' j t) /\
  (dload_headroom_ok C fn i s ==> dload_headroom_ok Ck fn' j t)
Proof
  strip_tac >>
  `o1_ctx_shape_at ShapeO2 C` by fs[o2_src_pre_def] >>
  drule_all ru_kept_inputs >> strip_tac >>
  drule frame_reachable_functions_member >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `active_inst fn i s` by metis_tac[scfg_frame_reachable_active] >>
  `inst_wf i` by (fs[fn_inst_wf_def,active_inst_def] >> metis_tac[EL_MEM]) >>
  `active_inst fn' j t /\ keep_paired i j /\ s.vs_current_bb = t.vs_current_bb` by
    fs[keep2_pair_def,keep2_frames_agree_def,keep2_state_agrees_def] >>
  `fn' = remove_unused_function_with remove_unused_keep_alloca_op fn` by
    metis_tac[ru_matched_fn,o1_ctx_shape_at_def,keep2_pair_def,keep2_frames_agree_def] >>
  `in_revert_forward fn s ==> in_revert_forward fn' t` by metis_tac[ru_kept_revert] >>
  `decode_read_at fn i s ==> decode_read_at fn' j t` by
    (drule_all ru_active_positions >> strip_tac >> metis_tac[ru_kept_decode_read]) >>
  `execution_frame (s with vs_gas_readings := []) = execution_frame (t with vs_gas_readings := [])` by
    fs[keep2_state_agrees_def] >>
  `ctx_dload_count Ck <= ctx_dload_count C /\ (ctx_has_dalloca Ck ==> ctx_has_dalloca C)` by
    metis_tac[ru_dload_count,ru_no_new_dalloca] >>
  `(raw_mem_ok C fn i s ==> raw_mem_ok Ck fn' j t) /\
    (dload_offset_ok C fn i s ==> dload_offset_ok Ck fn' j t)` by
    (mp_tac (BETA_RULE (Q.INST [`C'` |-> `Ck`,`f` |-> `\op:operand. op`] keep2_mem_map)) >>
     simp_tac bool_ss [MAP_ID] >> simp_tac (srw_ss()) [MAP_ID] >> fs[execution_frame_def,venom_state_component_equality]) >>
  asm_rewrite_tac[] >> strip_tac >> irule dload_headroom_transport >>
  qexistsl_tac [`C`,`fn`,`i`,`s`] >>
  fs[execution_frame_def,venom_state_component_equality,ru_dload_count,ru_no_new_dalloca]
QED


Theorem ru_pair_step[local]:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\
  frame_reachable vs C stk PG G tn fn i s /\
  ru_keep_pair vs vs' C Ck stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
  j.inst_opcode <> INVOKE ==>
  keep2_result_rel fn fn' (step_inst fuel C i s) (step_inst fuel Ck j t) /\
  (!h h'. step_inst fuel C i s = Halt h /\ step_inst fuel Ck j t = Halt h' ==>
     step_taint j t h' tn' with t_var := FEMPTY = step_taint i s h tn with t_var := FEMPTY /\
     ret_taint tn' j t = ret_taint tn i s)
Proof
  strip_tac >>
  `keep2_pair Ck keep_paired stk PG G tn fn i s stk' PG' G' tn' fn' j t` by fs[ru_keep_pair_def] >>
  drule_all ru_kept_inputs >> strip_tac >>
  drule frame_reachable_functions_member >> strip_tac >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (irule lookup_function_self >> fs[o1_ctx_shape_at_def,ctx_wf_def,ctx_distinct_fn_names_def,ctx_fn_names_def]) >>
  `active_inst fn i s` by metis_tac[scfg_frame_reachable_active] >>
  `~keep_deleted Ck fn i` by
    (fs[keep2_pair_def,keep2_frames_agree_def,keep_deleted_def,active_inst_def] >>
     metis_tac[MEM_fn_insts,EL_MEM]) >>
  `i.inst_opcode = GAS ==>
   (case s.vs_gas_readings of [] => 0w | r::_ => r) =
   (case t.vs_gas_readings of [] => 0w | r::_ => r)` by metis_tac[keep_rest_gas_head,ru_keep_pair_def] >>
  drule_all ru_step_state >> strip_tac >>
  metis_tac[]
QED

Theorem ru_unstopped_partner[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o2_src_pre D lo C vs /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  keep_padding C Ck vs vs' /\ ctx_labels_bound C vs.vs_labels /\ frame_reachable vs' Ck stk' PG' G' tn' fn' j t /\
  ~MEM j.inst_opcode [MLOAD; ILOAD; SHA3] /\ ~pure_decode_opcode j.inst_opcode /\
  j.inst_opcode <> ASSERT /\ j.inst_opcode <> NOP ==>
  ?stk PG G tn fn i s. frame_reachable vs C stk PG G tn fn i s /\
    ru_keep_pair vs vs' C Ck stk PG G tn fn i s stk' PG' G' tn' fn' j t
Proof
  strip_tac >> drule_all decodeStopReachTheory.frame_reachable_while_not_decode_stop >> strip_tac >>
  `o1_ctx_shape_at ShapeO2 C` by fs[o2_src_pre_def] >>
  `pulls_back vs vs' C Ck (ru_keep_pair vs vs' C Ck)` by
    metis_tac[pulls_back_from_cases,ru_keep_pullback_cases] >>
  qpat_x_assum `pulls_back _ _ _ _ _` (mp_tac o REWRITE_RULE [pulls_back_def]) >>
  disch_then (qspecl_then [`stk'`,`PG'`,`G'`,`tn'`,`fn'`,`j`,`t`] mp_tac) >>
  simp[pullback_or_stopped_def,pullback_at_def] >>
  metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted]
QED

Theorem ru_keep_taint_within[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o2_src_pre D lo C vs /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  keep_padding C Ck vs vs' /\ ctx_labels_bound C vs.vs_labels ==> taint_within D Ck vs'
Proof
  strip_tac >>
  `o1_ctx_shape_at ShapeO2 C` by fs[o2_src_pre_def] >>
  mp_tac (Q.INST [`C'` |-> `Ck`] o1ContractLowerDloadTaintTheory.taint_within_observation_transport) >> impl_tac >- (
  `dead_wf D /\ taint_within D C vs` by fs[o2_src_pre_def,src_inv_of_def] >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >> conj_tac
  >- (rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
      `~MEM j.inst_opcode [MLOAD; ILOAD; SHA3] /\ ~pure_decode_opcode j.inst_opcode /\
       j.inst_opcode <> ASSERT /\ j.inst_opcode <> NOP` by
        (spose_not_then assume_tac >>
         mp_tac (Q.INST [`inst` |-> `j`,`ctx` |-> `Ck`,`s` |-> `t`] decodeStopReachTheory.decode_window_no_taint_observations) >>
         impl_tac >- metis_tac[] >> metis_tac[prim_recTheory.LESS_REFL]) >>
      drule_all ru_unstopped_partner >>
      disch_then (qx_choose_then `stk0` (qx_choose_then `PG0` (qx_choose_then `G0`
        (qx_choose_then `tn` (qx_choose_then `fn0` (qx_choose_then `i` (qx_choose_then `s` strip_assume_tac))))))) >>
      `keep2_pair Ck keep_paired stk0 PG0 G0 tn fn0 i s stk PG G tt fn j t` by fs[ru_keep_pair_def] >>
      drule_all ru_kept_inputs >> strip_tac >>
      `j.inst_opcode = i.inst_opcode` by metis_tac[] >>
      `keep2_result_rel fn0 fn (step_inst fuel C i s) (step_inst fuel Ck j t)` by metis_tac[ru_pair_step] >>
      `?s'. step_inst fuel C i s = OK s' /\ keep2_state_agrees fn0 fn s' t'` by
        (Cases_on `step_inst fuel C i s` >> gvs[keep2_result_rel_def]) >>
      qexistsl_tac [`stk0`,`PG0`,`G0`,`tn`,`fn0`,`i`,`s`,`s'`,`fuel`] >>
      `s.vs_requests = t.vs_requests /\ s'.vs_requests = t'.vs_requests /\
       s.vs_accounts = t.vs_accounts /\ s.vs_transient = t.vs_transient /\ s.vs_call_ctx = t.vs_call_ctx` by
        fs[keep2_state_agrees_def,execution_frame_def,venom_state_component_equality] >>
      `tt.t_stor = tn.t_stor /\ tt.t_trans = tn.t_trans` by
        (qpat_assum `keep2_ghosts _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [keep2_ghosts_def]) >>
         qpat_assum `tt with t_var := FEMPTY = tn with t_var := FEMPTY`
           (ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o Q.AP_TERM `\tn. (tn.t_stor,tn.t_trans)`)) >>
      simp[storage_agree_except_def,word_agree_except_def] >> metis_tac[scfg_frame_reachable_active]) >>
  map_every qx_gen_tac [`h'`,`tt`,`Rt`] >> strip_tac >>
  qpat_x_assum `final_taint _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [final_taint_def]) >>
  `~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\ ~pure_decode_opcode inst.inst_opcode /\
   inst.inst_opcode <> ASSERT /\ inst.inst_opcode <> NOP` by
    (spose_not_then assume_tac >>
     mp_tac (Q.INST [`inst` |-> `inst`,`ctx` |-> `Ck`,`s` |-> `s`] decodeStopReachTheory.decode_window_no_taint_observations) >>
     impl_tac >- metis_tac[] >> metis_tac[]) >>
  drule_all ru_unstopped_partner >>
  disch_then (qx_choose_then `stk0` (qx_choose_then `PG0` (qx_choose_then `G0`
    (qx_choose_then `tn` (qx_choose_then `fn0` (qx_choose_then `i` (qx_choose_then `s_src` strip_assume_tac))))))) >>
  `keep2_pair Ck keep_paired stk0 PG0 G0 tn fn0 i s_src stk PG G T0 fn inst s` by fs[ru_keep_pair_def] >>
  drule_all ru_kept_inputs >> strip_tac >>
  `inst.inst_opcode = i.inst_opcode` by metis_tac[] >>
  `keep2_result_rel fn0 fn (step_inst fuel C i s_src) (step_inst fuel Ck inst s)` by metis_tac[ru_pair_step] >>
  `?h. step_inst fuel C i s_src = Halt h /\
     execution_frame (h with vs_gas_readings := []) = execution_frame (h' with vs_gas_readings := [])` by
    (Cases_on `step_inst fuel C i s_src` >> gvs[keep2_result_rel_def]) >>
  `step_taint inst s h' T0 with t_var := FEMPTY = step_taint i s_src h tn with t_var := FEMPTY /\
   ret_taint T0 inst s = ret_taint tn i s_src` by metis_tac[ru_pair_step] >>
  `tt.t_stor = (step_taint i s_src h tn).t_stor /\
   tt.t_trans = (step_taint i s_src h tn).t_trans /\
   tt.t_imm = (step_taint i s_src h tn).t_imm` by
    (qpat_assum `step_taint _ _ _ _ with t_var := FEMPTY = _`
      (mp_tac o Q.AP_TERM `\tn. (tn.t_stor,tn.t_trans,tn.t_imm)`) >> simp[]) >>
  `h.vs_accounts = h'.vs_accounts /\ h.vs_transient = h'.vs_transient /\
   h.vs_call_ctx = h'.vs_call_ctx /\ h.vs_immutables = h'.vs_immutables /\ h.vs_returndata = h'.vs_returndata` by
    (qpat_assum `execution_frame (h with vs_gas_readings := []) = _`
      (ACCEPT_TAC o SIMP_RULE (srw_ss()) [execution_frame_def] o Q.AP_TERM
       `\s. (s.vs_accounts,s.vs_transient,s.vs_call_ctx,s.vs_immutables,s.vs_returndata)`)) >>
  qexistsl_tac [`h`,`step_taint i s_src h tn`,`ret_taint tn i s_src`] >>
  conj_tac >- (simp[final_taint_def] >> qexistsl_tac [`stk0`,`PG0`,`G0`,`tn`,`fn0`,`i`,`s_src`,`fuel`] >> simp[] >> metis_tac[scfg_frame_reachable_active]) >>
  simp[storage_agree_except_def,word_agree_except_def,imms_agree_except_def]) >> simp[]
QED

Theorem ru_keep_mem_inv[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o2_src_pre D lo C vs /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  keep_padding C Ck vs vs' /\ ctx_labels_bound C vs.vs_labels ==>
  mem_inv raw_mem_ok Ck vs' /\ mem_inv dload_offset_ok Ck vs' /\
  mem_inv dload_headroom_ok Ck vs'
Proof
  strip_tac >>
  `o1_ctx_shape_at ShapeO2 C` by fs[o2_src_pre_def] >>
  `mem_inv raw_mem_ok C vs /\ mem_inv dload_offset_ok C vs /\ mem_inv dload_headroom_ok C vs /\
   EVERY wf_function C.ctx_functions` by
    fs[o2_src_pre_def,src_inv_of_def,o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `?name fn lbl. Ck.ctx_entry = SOME name /\
    lookup_function name Ck.ctx_functions = SOME fn /\ fn_entry_label fn = SOME lbl` by
    (qpat_assum `mem_inv raw_mem_ok C vs` (strip_assume_tac o REWRITE_RULE [mem_inv_raw_reachable]) >>
     qexistsl_tac [`name`,`remove_unused_function_with remove_unused_keep_alloca_op fn`,`lbl`] >>
     conj_tac >- fs[remove_unused_context_with_def] >>
     simp[lookup_function_ru_context,ru_function_entry_label]) >>
  `pulls_back vs vs' C Ck (ru_keep_pair vs vs' C Ck)` by metis_tac[pulls_back_from_cases,ru_keep_pullback_cases] >>
  `!fn' j t. raw_reachable vs' Ck fn' j t ==>
     ?fn i s. raw_reachable vs C fn i s /\ pullback_mem_pair vs C (ru_keep_pair vs vs' C Ck) fn i s fn' j t` by
    (rpt gen_tac >> strip_tac >>
     mp_tac (Q.INST [`C'` |-> `Ck`,`B` |-> `ru_keep_pair vs vs' C Ck`] pullback_mem_coverage) >>
     impl_tac >- (asm_rewrite_tac[] >> rpt strip_tac >> fs[ru_keep_pair_def,keep2_pair_def,keep2_frames_agree_def] >>
       metis_tac[keep2_alloc_bound_ok]) >> disch_then ACCEPT_TAC) >>
  `ctx_dload_count Ck <= ctx_dload_count C /\ (ctx_has_dalloca Ck ==> ctx_has_dalloca C)` by
    metis_tac[ru_dload_count,ru_no_new_dalloca] >>
  `!fn i s fn' j t. pullback_mem_pair vs C (ru_keep_pair vs vs' C Ck) fn i s fn' j t ==>
    (raw_mem_ok C fn i s ==> raw_mem_ok Ck fn' j t) /\
    (dload_offset_ok C fn i s ==> dload_offset_ok Ck fn' j t) /\
    (dload_headroom_ok C fn i s ==> dload_headroom_ok Ck fn' j t)` by
    (rpt gen_tac >> simp[pullback_mem_pair_def] >> strip_tac
     >- metis_tac[ru_keep_mem_carry,ru_keep_pair_def] >>
     metis_tac[decode_prefix_mem_carry]) >>
  rpt conj_tac
  >- (irule (Q.INST [`M` |-> `raw_mem_ok`,`R` |-> `pullback_mem_pair vs C (ru_keep_pair vs vs' C Ck)`,
        `ctx` |-> `C`,`vs` |-> `vs`] mem_inv_transport) >> simp[] >> metis_tac[])
  >- (irule (Q.INST [`M` |-> `dload_offset_ok`,`R` |-> `pullback_mem_pair vs C (ru_keep_pair vs vs' C Ck)`,
        `ctx` |-> `C`,`vs` |-> `vs`] mem_inv_transport) >> simp[] >> metis_tac[]) >>
  irule (Q.INST [`M` |-> `dload_headroom_ok`,`R` |-> `pullback_mem_pair vs C (ru_keep_pair vs vs' C Ck)`,
        `ctx` |-> `C`,`vs` |-> `vs`] mem_inv_transport) >> simp[] >> metis_tac[]

QED

Theorem ru_keep_run_rows:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o2_src_pre D lo C vs /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  keep_padding C Ck vs vs' /\ ctx_labels_bound C vs.vs_labels ==>
  ptr_run_ok lo Ck vs' /\ taint_within D Ck vs' /\
  mem_inv raw_mem_ok Ck vs' /\ mem_inv dload_offset_ok Ck vs' /\
  mem_inv dload_headroom_ok Ck vs'
Proof
  strip_tac >>
  `o1_ctx_shape_at ShapeO2 C /\ ptr_discipline_of o2_ptr_ok lo C vs` by fs[o2_src_pre_def] >>
  `ptr_run_ok lo C vs` by metis_tac[ptr_discipline_of_run_ok] >>
  `lo <= vs'.vs_alloca_next` by
    (fs[ptr_run_ok_def,keep_padding_def,gas_variant_def] >>
     qpat_assum `vs' = _` (mp_tac o Q.AP_TERM `\s. s.vs_alloca_next`) >> simp[]) >>
  `ctx_has_dalloca Ck ==> ctx_has_dalloca C` by metis_tac[ru_no_new_dalloca] >>
  `pulls_back vs vs' C Ck (ru_keep_pair vs vs' C Ck)` by
    metis_tac[pulls_back_from_cases,ru_keep_pullback_cases] >>
  `boundary_run_ok lo vs C (ru_keep_pair vs vs' C Ck)` by metis_tac[ru_keep_boundary_run_ok] >>
  conj_tac >- metis_tac[driver_ptr_run_carry] >>
  conj_tac >- metis_tac[ru_keep_taint_within] >>
  metis_tac[ru_keep_mem_inv]
QED

Theorem ru_sublist_equal_length[local]:
  !ys xs. sublist xs ys /\ LENGTH xs = LENGTH ys ==> xs = ys
Proof
  Induct >> Cases_on `xs` >> simp[sublist_def] >> rpt strip_tac >>
  Cases_on `h = h'` >> fs[sublist_def] >>
  imp_res_tac sublist_length >> fs[]
QED

Theorem ru_block_list_length[local]:
  !xs ys. LIST_REL (\a b. b = a with bb_instructions := b.bb_instructions /\
       sublist b.bb_instructions a.bb_instructions) xs ys ==>
    LENGTH (fn_insts_blocks ys) <= LENGTH (fn_insts_blocks xs) /\
    (LENGTH (fn_insts_blocks ys) = LENGTH (fn_insts_blocks xs) ==> ys = xs)
Proof
  Induct >> Cases_on `ys` >> simp[fn_insts_blocks_def] >>
  rpt gen_tac >> strip_tac >> first_x_assum drule >> strip_tac >>
  imp_res_tac sublist_length >>
  conj_tac >- decide_tac >> strip_tac >>
  `LENGTH h.bb_instructions = LENGTH h'.bb_instructions /\
   LENGTH (fn_insts_blocks t) = LENGTH (fn_insts_blocks xs)` by decide_tac >>
  `h.bb_instructions = h'.bb_instructions` by metis_tac[ru_sublist_equal_length] >>
  fs[] >> metis_tac[]
QED

Theorem ru_pass_decrease[local]:
  remove_unused_single_pass_with preserve fn <> fn ==>
  LENGTH (fn_insts (remove_unused_single_pass_with preserve fn)) < LENGTH (fn_insts fn)
Proof
  strip_tac >>
  mp_tac (Q.INST [`fn` |-> `fn`] ru_single_pass_blocks) >> strip_tac >>
  `LIST_REL (\a b. b = a with bb_instructions := b.bb_instructions /\
       sublist b.bb_instructions a.bb_instructions) fn.fn_blocks
       (remove_unused_single_pass_with preserve fn).fn_blocks` by
     (irule LIST_REL_mono >> qexists_tac `\bb bb'. bb' = bb with bb_instructions := bb'.bb_instructions /\
       sublist bb'.bb_instructions bb.bb_instructions /\
       (!i. MEM i bb.bb_instructions /\ i.inst_opcode <> NOP /\
        (preserve i.inst_opcode \/ ~is_removable i) ==> MEM i bb'.bb_instructions)` >> simp[]) >>
  drule ru_block_list_length >> simp[GSYM fn_insts_def] >> strip_tac >>
  CCONTR_TAC >> `LENGTH (fn_insts (remove_unused_single_pass_with preserve fn)) = LENGTH (fn_insts fn)` by decide_tac >>
  res_tac >> fs[]
QED

Theorem ru_final_fixed[local]:
  remove_unused_single_pass_with preserve (remove_unused_function_with preserve fn) =
    remove_unused_function_with preserve fn
Proof
  `?g. remove_unused_iterate_with preserve fn = SOME g` by
    (Cases_on `remove_unused_iterate_with preserve fn` >> simp[] >>
     fs[remove_unused_iterate_with_def,OWHILE_EQ_NONE] >>
     `!n. LENGTH (fn_insts (FUNPOW (remove_unused_single_pass_with preserve) n fn)) + n <=
          LENGTH (fn_insts fn)` by
       (Induct >> simp[FUNPOW_SUC] >>
        `remove_unused_single_pass_with preserve (FUNPOW (remove_unused_single_pass_with preserve) n fn) <>
          FUNPOW (remove_unused_single_pass_with preserve) n fn` by metis_tac[] >>
        drule ru_pass_decrease >> decide_tac) >>
     first_x_assum (qspec_then `SUC (LENGTH (fn_insts fn))` mp_tac) >> simp[]) >>
  simp[remove_unused_function_with_def] >>
  fs[remove_unused_iterate_with_def] >> drule OWHILE_ENDCOND >> simp[]
QED

Theorem ru_phi_var_operand[local]:
  !ops v. MEM v (phi_value_vars ops) ==> MEM (Var v) ops
Proof
  ho_match_mp_tac phi_value_vars_ind >> simp[phi_value_vars_def] >> metis_tac[]
QED

Theorem ru_live_has_use[local]:
  wf_function fn /\ MEM bb fn.fn_blocks /\ k < LENGTH bb.bb_instructions /\
  MEM v (live_after_at (protect_liveness fn (remove_unused_phi_vars fn) (liveness_analyze fn))
      bb.bb_label k (LENGTH bb.bb_instructions)) ==>
  ?i. MEM i (fn_insts fn) /\ MEM (Var v) i.inst_operands
Proof
  strip_tac >>
  `MEM v (remove_unused_phi_vars fn) \/
   MEM v (live_after_at (liveness_analyze fn) bb.bb_label k (LENGTH bb.bb_instructions))` by
    (mp_tac (Q.SPECL [`fn`,`remove_unused_phi_vars fn`,`liveness_analyze fn`,`bb`,`k`] live_after_protect_liveness) >>
     impl_tac >- simp[] >> disch_then (fn th => metis_tac[th,MEM_APPEND]))
  >- (qpat_x_assum `MEM v (remove_unused_phi_vars fn)` mp_tac >>
      simp[removeUnusedDefsTheory.remove_unused_phi_vars_def,MEM_FLAT,MEM_MAP,PULL_EXISTS] >> rpt strip_tac >>
      BasicProvers.every_case_tac >> fs[] >> metis_tac[ru_phi_var_operand,MEM_fn_insts]) >>
  qpat_x_assum `MEM v (live_after_at (protect_liveness _ _ _) _ _ _)` kall_tac >>
  fs[removeUnusedDefsTheory.live_after_at_def] >> BasicProvers.every_case_tac >> fs[] >>
  drule_all (SIMP_RULE (srw_ss()) [LET_THM] livenessProofsTheory.liveness_sound_proof) >>
  strip_tac >>
  fs[livenessDefsTheory.used_before_defined_def,livenessDefsTheory.var_used_at_def,
     inst_uses_def,MEM_operand_vars_eq_Var] >>
  metis_tac[lookup_block_MEM,EL_MEM,MEM_fn_insts]
QED

Theorem ru_pass_supported[local]:
  wf_function fn /\ MEM i (fn_insts (remove_unused_single_pass_with preserve fn)) ==>
  i.inst_opcode <> NOP /\ (preserve i.inst_opcode \/ ~is_removable i \/
    ?v j. MEM v i.inst_outputs /\ MEM j (fn_insts fn) /\ MEM (Var v) j.inst_operands)
Proof
  simp[remove_unused_single_pass_with_def,LET_THM,clear_nops_function_def,passTransformTheory.function_map_transform_def,
    MAP_MAP_o,combinTheory.o_DEF,fn_insts_def,MEM_fn_insts_blocks_iff,MEM_MAP,
    clear_nops_block_def,remove_unused_block_with_def,MEM_FILTER,indexedListsTheory.MEM_MAPi] >>
  strip_tac >> qpat_x_assum `bb = _ with bb_instructions := _` SUBST_ALL_TAC >>
  fs[MEM_FILTER,indexedListsTheory.MEM_MAPi,remove_unused_inst_with_def,AllCaseEqs(),mk_nop_inst_def,EVERY_MEM] >>
  fs[]
  >- (qpat_x_assum `_ with <|inst_opcode := NOP; inst_operands := []; inst_outputs := []|> = i`
        (SUBST_ALL_TAC o SYM) >> fs[]) >>
  drule_all ru_live_has_use >> simp[fn_insts_def,MEM_fn_insts_blocks_iff] >> metis_tac[]
QED

Theorem ru_pass_preserves_used[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  MEM i (fn_insts fn) /\ i.inst_opcode <> NOP /\
  (preserve i.inst_opcode \/ ~is_removable i \/
   ?v j. MEM v i.inst_outputs /\ MEM j (fn_insts fn) /\ MEM (Var v) j.inst_operands) ==>
  MEM i (fn_insts (remove_unused_single_pass_with preserve fn))
Proof
  strip_tac >>
  fs[fn_insts_def,MEM_fn_insts_blocks_iff] >>
  `?k. k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = i` by metis_tac[MEM_EL] >>
  qabbrev_tac `lr = protect_liveness fn (remove_unused_phi_vars fn) (liveness_analyze fn)` >>
  `MEM (clear_nops_block (remove_unused_block_with preserve lr bb))
      (remove_unused_single_pass_with preserve fn).fn_blocks` by
    (simp[remove_unused_single_pass_with_def,LET_THM,clear_nops_function_def,passTransformTheory.function_map_transform_def,
      MAP_MAP_o,combinTheory.o_DEF,MEM_MAP,Abbr`lr`] >>
     metis_tac[]) >>
  qexists_tac `clear_nops_block (remove_unused_block_with preserve lr bb)` >> simp[] >>
  simp[clear_nops_block_def,remove_unused_block_with_def,MEM_FILTER,indexedListsTheory.MEM_MAPi] >>
  qexists_tac `k` >>
  simp_tac bool_ss [] >>
  `remove_unused_inst_with preserve (live_after_at lr bb.bb_label k (LENGTH bb.bb_instructions)) i = i` suffices_by metis_tac[] >>
  PURE_REWRITE_TAC [remove_unused_inst_with_def] >>
  Cases_on `preserve i.inst_opcode` >> asm_rewrite_tac[] >>
  Cases_on `is_removable i` >> asm_rewrite_tac[] >>
  Cases_on `EVERY (\v. ~MEM v (live_after_at lr bb.bb_label k (LENGTH bb.bb_instructions))) i.inst_outputs` >>
  asm_rewrite_tac[] >>
  `v IN single_pass_nop_outputs preserve fn` by
    (simp[single_pass_nop_outputs_def,LET_THM,pred_setTheory.IN_BIGUNION,MEM_MAP,PULL_EXISTS,
      block_nop_outputs_def,MEM_FLAT,indexedListsTheory.MEM_MAPi] >>
     qexistsl_tac [`bb`,`k`] >> simp_tac bool_ss [] >>
     qpat_assum `Abbrev (lr = _)` (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  metis_tac[removeUnusedSsaProofsTheory.nop_output_not_used_as_operand,MEM_fn_insts,fn_insts_def,MEM_fn_insts_blocks_iff]
QED


val supported_set = ``\P preserve. !i. P i ==>
  i.inst_opcode <> NOP /\ (preserve i.inst_opcode \/ ~is_removable i \/
    ?v j. MEM v i.inst_outputs /\ P j /\ MEM (Var v) j.inst_operands)``;

Theorem ru_iterate_preserves_supported[local]:
  !fn r. OWHILE (\g. remove_unused_single_pass_with preserve g <> g)
     (remove_unused_single_pass_with preserve) fn = SOME r ==>
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  (!i. P i ==> MEM i (fn_insts fn)) /\ ^supported_set P preserve ==>
  !i. P i ==> MEM i (fn_insts r)
Proof
  ho_match_mp_tac OWHILE_IND >> simp_tac bool_ss [BETA_THM] >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  `wf_function (remove_unused_single_pass_with preserve fn) /\
    fn_inst_wf (remove_unused_single_pass_with preserve fn) /\
    wf_ssa (remove_unused_single_pass_with preserve fn)` by
    metis_tac[removeUnusedStructProofsTheory.rusp_preserves_all,wf_ssa_def,fn_inst_wf_nop_outputs_empty] >>
  `!i. P i ==> MEM i (fn_insts (remove_unused_single_pass_with preserve fn))` by
    metis_tac[ru_pass_preserves_used] >>
  metis_tac[]
QED

Theorem ru_final_preserves_supported[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  (!i. P i ==> MEM i (fn_insts fn)) /\ ^supported_set P preserve ==>
  !i. P i ==> MEM i (fn_insts (remove_unused_function_with preserve fn))
Proof
  strip_tac >> simp[remove_unused_function_with_def] >>
  Cases_on `remove_unused_iterate_with preserve fn` >> fs[remove_unused_iterate_with_def] >>
  drule (BETA_RULE ru_iterate_preserves_supported) >>
  disch_then (mp_tac o Q.SPEC `P`) >> simp[]
QED

Theorem ru_final_supported[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ fn' = remove_unused_function_with preserve fn ==>
  ^supported_set (\i. MEM i (fn_insts fn')) preserve
Proof
  BETA_TAC >> strip_tac >>
  `wf_function fn'` by metis_tac[ru_function_wf] >>
  `remove_unused_single_pass_with preserve fn' = fn'` by metis_tac[ru_final_fixed] >>
  rpt strip_tac >>
  `MEM i (fn_insts (remove_unused_single_pass_with preserve fn'))` by metis_tac[] >>
  metis_tac[ru_pass_supported]
QED

Theorem ru_split_members[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  kept_fn = remove_unused_function_with remove_unused_keep_alloca_op fn /\
  full = remove_unused_function_with remove_unused_must_preserve_op fn ==>
  (!i. MEM i (fn_insts full) ==> MEM i (fn_insts kept_fn)) /\
  (!i. MEM i (fn_insts kept_fn) /\ i.inst_opcode <> ALLOCA ==> MEM i (fn_insts full)) /\
  (!i. MEM i (fn_insts kept_fn) /\ ~MEM i (fn_insts full) ==>
     !v j. MEM v i.inst_outputs /\ MEM j (fn_insts kept_fn) ==> ~MEM (Var v) j.inst_operands)
Proof
  strip_tac >>
  `wf_function kept_fn /\ fn_inst_wf kept_fn /\ wf_ssa kept_fn` by metis_tac[ru_function_wf] >>
  `^supported_set (\i. MEM i (fn_insts full)) remove_unused_must_preserve_op` by metis_tac[BETA_RULE ru_final_supported] >>
  `^supported_set (\i. MEM i (fn_insts kept_fn)) remove_unused_keep_alloca_op` by metis_tac[BETA_RULE ru_final_supported] >>
  RULE_ASSUM_TAC BETA_RULE >>
  `!i. MEM i (fn_insts full) ==> MEM i (fn_insts kept_fn)` by
    (mp_tac (BETA_RULE (Q.INST [`P` |-> `\i. MEM i (fn_insts full)`,
       `preserve` |-> `remove_unused_keep_alloca_op`] ru_final_preserves_supported)) >>
     impl_tac >- (rpt conj_tac >> rpt strip_tac >> fs[remove_unused_keep_alloca_op_def] >>
       metis_tac[ru_function_inst_members]) >> metis_tac[]) >>
  `!i. MEM i (fn_insts kept_fn) /\ i.inst_opcode = ALLOCA ==> !v. ~MEM (Var v) i.inst_operands` by
    (fs[fn_inst_wf_def,fn_insts_def,MEM_fn_insts_blocks_iff] >>
     rpt strip_tac >> `inst_wf i` by metis_tac[] >>
     qpat_x_assum `inst_wf i` mp_tac >> PURE_REWRITE_TAC [inst_wf_def] >>
     qpat_assum `i.inst_opcode = ALLOCA` (fn th => simp_tac (srw_ss()) [th]) >> rpt strip_tac >> gvs[]) >>
  `!i. MEM i (fn_insts kept_fn) /\ i.inst_opcode <> ALLOCA ==> MEM i (fn_insts full)` by
    (mp_tac (BETA_RULE (Q.INST [`P` |-> `\i. MEM i (fn_insts kept_fn) /\ i.inst_opcode <> ALLOCA`,
        `preserve` |-> `remove_unused_must_preserve_op`] ru_final_preserves_supported)) >>
     impl_tac >- (rpt conj_tac >> rpt strip_tac >> fs[remove_unused_keep_alloca_op_def] >>
       metis_tac[ru_function_inst_members]) >> metis_tac[]) >>
  rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >>
  rpt strip_tac >>
  `j.inst_opcode <> ALLOCA` by metis_tac[] >>
  `MEM j (fn_insts full)` by metis_tac[] >>
  `MEM i (fn_insts fn) /\ full = remove_unused_function_with remove_unused_must_preserve_op fn` by
    metis_tac[ru_function_inst_members] >>
  metis_tac[ru_function_operand_defs]
QED


Theorem ru_function_filter_eq[local]:
  fn' = remove_unused_function_with preserve fn /\ wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn ==>
  fn' = fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
            FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions) fn.fn_blocks
Proof
  strip_tac >> drule ru_function_blocks >> strip_tac >>
  `wf_function fn'` by metis_tac[ru_function_wf] >>
  `fn'.fn_blocks = MAP (\bb. bb with bb_instructions :=
      FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions) fn.fn_blocks` suffices_by
    (strip_tac >> qpat_assum `fn' = fn with fn_blocks := _` (fn th => CONV_TAC (LHS_CONV (REWR_CONV th))) >>
     qpat_assum `fn'.fn_blocks = MAP _ _` (fn th => PURE_REWRITE_TAC [th]) >> REFL_TAC) >>
  qpat_x_assum `LIST_REL _ _ _` (strip_assume_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
  irule LIST_EQ >> simp_tac (srw_ss()) [LENGTH_MAP,EL_MAP] >>
  conj_tac
  >- (rpt strip_tac >>
  `x < LENGTH fn.fn_blocks` by decide_tac >>
  qpat_assum `x < LENGTH fn.fn_blocks` (fn th => simp_tac (srw_ss()) [EL_MAP,th]) >>
  `MEM (EL x fn.fn_blocks) fn.fn_blocks /\ MEM (EL x fn'.fn_blocks) fn'.fn_blocks` by
    metis_tac[EL_MEM] >>
  `?bb'. MEM bb' fn'.fn_blocks /\ bb' = EL x fn.fn_blocks with bb_instructions :=
    FILTER (\i. MEM i (fn_insts fn')) (EL x fn.fn_blocks).bb_instructions` by
    metis_tac[ru_function_block_filter] >>
  first_x_assum (qspec_then `x` mp_tac) >> impl_tac >- decide_tac >>
  disch_then (strip_assume_tac o BETA_RULE) >>
  `bb'.bb_label = (EL x fn'.fn_blocks).bb_label` by
    (qsuff_tac `bb'.bb_label = (EL x fn.fn_blocks).bb_label /\
       (EL x fn'.fn_blocks).bb_label = (EL x fn.fn_blocks).bb_label` >- metis_tac[] >>
     conj_tac
     >- (qpat_assum `bb' = _` (mp_tac o Q.AP_TERM `\b. b.bb_label`) >> simp[]) >>
     qpat_assum `EL x fn'.fn_blocks = _` (mp_tac o Q.AP_TERM `\b. b.bb_label`) >> simp[]) >>
  `bb' = EL x fn'.fn_blocks` by metis_tac[makeSsaCurrentCfgTheory.distinct_labels_same_block,wf_function_def] >>
  metis_tac[]) >> metis_tac[]
QED

Theorem ru_stage_functions[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' ==>
  C'.ctx_functions = MAP remove_unused_function C.ctx_functions
Proof
  simp[ctx_pass_stage_def] >> strip_tac >>
  qpat_x_assum `LIST_REL _ _ _` mp_tac >>
  rpt (pop_assum kall_tac) >>
  qspec_tac (`C'.ctx_functions`, `ys`) >>
  qspec_tac (`C.ctx_functions`, `xs`) >>
  Induct >> Cases >> simp[] >>
  rpt strip_tac >> gvs[fn_pass_step_def,
    venomPassDispatcherTheory.execute_configured_fn_pass_def, venomPassDispatcherTheory.fn_pass_output_def]
QED

Theorem ru_keep_half_drops:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\ o1_ctx_shape_at ShapeO2 C /\
  MEM fn C.ctx_functions /\ lookup_function fn.fn_name C'.ctx_functions = SOME fn' ==>
  unused_alloca_drop (remove_unused_function_with remove_unused_keep_alloca_op fn) fn'
Proof
  strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ ctx_wf C` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (irule lookup_function_self >> fs[ctx_wf_def,ctx_distinct_fn_names_def,ctx_fn_names_def]) >>
  drule ru_stage_functions >> strip_tac >>
  `fn' = remove_unused_function_with remove_unused_must_preserve_op fn` by
    (qpat_x_assum `lookup_function fn.fn_name C'.ctx_functions = SOME fn'` mp_tac >>
     simp[remove_unused_function_instance,lookup_function_map,ru_function_fn_name]) >>
  qabbrev_tac `kept_fn = remove_unused_function_with remove_unused_keep_alloca_op fn` >>
  `(!i. MEM i (fn_insts fn') ==> MEM i (fn_insts kept_fn)) /\
    (!i. MEM i (fn_insts kept_fn) /\ i.inst_opcode <> ALLOCA ==> MEM i (fn_insts fn')) /\
    (!i. MEM i (fn_insts kept_fn) /\ ~MEM i (fn_insts fn') ==>
       !v j. MEM v i.inst_outputs /\ MEM j (fn_insts kept_fn) ==> ~MEM (Var v) j.inst_operands)` by
    (mp_tac (Q.INST [`full` |-> `fn'`] ru_split_members) >> simp[Abbr`kept_fn`] >> metis_tac[]) >>
  `kept_fn = fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
            FILTER (\i. MEM i (fn_insts kept_fn)) bb.bb_instructions) fn.fn_blocks` by
    metis_tac[ru_function_filter_eq,markerTheory.Abbrev_def] >>
  `fn' = fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
            FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions) fn.fn_blocks` by
    metis_tac[ru_function_filter_eq] >>
  qpat_x_assum `Abbrev (kept_fn = _)` (fn th =>
    PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  simp_tac bool_ss [unused_alloca_drop_def] >>
  qexists_tac `\i. ~MEM i (fn_insts fn')` >> BETA_TAC >>
  conj_tac
  >- (qpat_assum `kept_fn = fn with fn_blocks := _` (fn th => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th]))) >>
      qpat_assum `fn' = fn with fn_blocks := _` (fn th => CONV_TAC (LHS_CONV (REWR_CONV th))) >>
      simp_tac (srw_ss()) [MAP_MAP_o,combinTheory.o_DEF,FILTER_FILTER,ir_function_component_equality] >>
      irule MAP_CONG >> simp_tac (srw_ss()) [FILTER_EQ,basic_block_component_equality] >> metis_tac[]) >>
  metis_tac[MEM_fn_insts]
QED

Theorem ru_copy_phi_writer_closed[local]:
  !origin g x. copy_phi_var origin g x ==> !h.
    (!i. MEM i (fn_insts g) /\ MEM x i.inst_outputs ==> MEM i (fn_insts h)) /\
    (!i j v. MEM i (fn_insts h) /\ MEM (Var v) i.inst_operands /\
      MEM j (fn_insts g) /\ MEM v j.inst_outputs ==> MEM j (fn_insts h)) ==>
    copy_phi_var origin h x
Proof
  ho_match_mp_tac unitShapeDefsTheory.copy_phi_var_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  rpt strip_tac >> metis_tac[unitShapeDefsTheory.copy_phi_var_rules,MEM]
QED

Theorem ru_reachable_view[local]:
  fn' = remove_unused_function_with preserve fn /\ wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn ==>
  (!bb i. MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\ MEM i bb.bb_instructions /\
    MEM i (fn_insts fn') ==> MEM (reachable_inst fn bb.bb_label i) (fn_insts (reachable_fn fn'))) /\
  (!j. MEM j (fn_insts (reachable_fn fn')) ==>
    ?bb i. MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\ MEM i bb.bb_instructions /\
       MEM i (fn_insts fn') /\ j = reachable_inst fn bb.bb_label i)
Proof
  strip_tac >>
  `fn_reachable fn' = fn_reachable fn /\ fn_labels fn' = fn_labels fn /\ fn_cfg_edge fn' = fn_cfg_edge fn` by
    metis_tac[ru_function_reachable,ru_function_labels,ru_function_cfg] >>
  `!l. reachable_inst fn' l = reachable_inst fn l` by
    simp[FUN_EQ_THM,reachable_inst_def,reachable_preds_def,GSYM fn_labels_def] >>
  conj_tac
  >- (rpt strip_tac >> drule_all ru_function_block_filter >> strip_tac >>
      PURE_REWRITE_TAC [MEM_reachable_fn_insts] >> qexistsl_tac [`bb'`,`i`] >>
      rpt conj_tac >- first_assum ACCEPT_TAC >>
      qpat_assum `bb' = _` SUBST1_TAC >>
      simp_tac (srw_ss()) [MEM_FILTER] >> metis_tac[]) >>
  rpt strip_tac >> fs[MEM_reachable_fn_insts] >>
  drule ru_function_blocks >> strip_tac >>
  drule_all LIST_REL_MEM_IMP_R >> disch_then (strip_assume_tac o BETA_RULE) >>
  `bb.bb_label = x.bb_label` by
    (qpat_assum `bb = x with bb_instructions := _` (mp_tac o Q.AP_TERM `\b. b.bb_label`) >> simp[]) >>
  `MEM i (fn_insts fn')` by metis_tac[MEM_fn_insts] >>
  qexistsl_tac [`x`,`i`] >> metis_tac[sublist_mem]
QED

Theorem ru_view_writer_closed[local]:
  fn' = remove_unused_function_with preserve fn /\ wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn ==>
  (!i. MEM i (fn_insts (reachable_fn fn')) ==> MEM i (fn_insts (reachable_fn fn))) /\
  (!i j v. MEM i (fn_insts (reachable_fn fn')) /\ MEM (Var v) i.inst_operands /\
    MEM j (fn_insts (reachable_fn fn)) /\ MEM v j.inst_outputs ==> MEM j (fn_insts (reachable_fn fn')))
Proof
  strip_tac >> drule_all ru_reachable_view >> strip_tac >>
  conj_tac >- (rpt strip_tac >> metis_tac[MEM_reachable_fn_insts]) >>
  rpt strip_tac >>
  qpat_assum `MEM i (fn_insts (reachable_fn fn'))` (fn th =>
    first_x_assum (mp_tac o Q.SPEC `i`) >> simp_tac bool_ss [th]) >>
  disch_then (qx_choose_then `bb` (qx_choose_then `a` strip_assume_tac)) >>
  qpat_x_assum `MEM j (fn_insts (reachable_fn fn))`
    (strip_assume_tac o REWRITE_RULE [MEM_reachable_fn_insts]) >>
  `MEM (Var v) a.inst_operands` by metis_tac[reachable_inst_fields] >>
  rename1 `j = reachable_inst fn b.bb_label d` >>
  `MEM d (fn_insts fn) /\ MEM v d.inst_outputs` by metis_tac[reachable_inst_fields,MEM_fn_insts] >>
  `MEM d (fn_insts fn')` by metis_tac[ru_function_operand_defs] >>
  metis_tac[]
QED


Theorem ru_retpc_shape[local]:
  fn' = remove_unused_function_with preserve fn /\ wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  retpc_shape_ok fn ==> retpc_shape_ok fn'
Proof
  strip_tac >> drule_all ru_view_writer_closed >> strip_tac >>
  `!x. retpc_var (reachable_fn fn) x /\
    (?i. MEM i (fn_insts (reachable_fn fn')) /\ MEM (Var x) i.inst_operands) ==>
    retpc_var (reachable_fn fn') x` by
    (simp[retpc_var_def,PULL_EXISTS] >> rpt strip_tac >> irule ru_copy_phi_writer_closed >>
     qexists_tac `reachable_fn fn` >> metis_tac[]) >>
  `!x. retpc_var fn x /\
    (?i. MEM i (fn_insts fn') /\ MEM (Var x) i.inst_operands) ==> retpc_var fn' x` by
    (simp[retpc_var_def,PULL_EXISTS] >> rpt strip_tac >> irule ru_copy_phi_writer_closed >>
     qexists_tac `fn` >> metis_tac[ru_function_operand_defs]) >>
  `!x. retpc_var (reachable_fn fn') x ==> retpc_var (reachable_fn fn) x` by
    (simp[retpc_var_def] >> metis_tac[copy_phi_var_mono]) >>
  qpat_x_assum `retpc_shape_ok fn` (strip_assume_tac o REWRITE_RULE [retpc_shape_ok_def]) >>
  PURE_REWRITE_TAC [retpc_shape_ok_def] >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (qpat_assum `!inst. _ ==> ?front x. _` (qspec_then `inst` mp_tac) >>
      impl_tac >- metis_tac[] >> strip_tac >>
      qexistsl_tac [`front`,`x`] >> metis_tac[MEM_APPEND,MEM]) 
  >- metis_tac[]
  >- (qpat_assum `!inst x. _ ==> inst.inst_opcode = RETPC_PARAM \/ _`
       (qspecl_then [`inst`,`x`] mp_tac) >>
      impl_tac >- metis_tac[ru_function_inst_members,ru_retpc_var_back] >>
      strip_tac >> asm_rewrite_tac[] >> metis_tac[MEM]) >>
  metis_tac[ru_function_inst_members,ru_retpc_var_back]
QED


Theorem ru_first_block[local]:
  fn' = remove_unused_function_with preserve fn /\ wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  first_block_no_preds fn /\ first_block_no_phi fn ==>
  first_block_no_preds fn' /\ first_block_no_phi fn'
Proof
  strip_tac >> drule_all ru_function_wf >> strip_tac >>
  `fn_cfg_edge fn' = fn_cfg_edge fn /\ fn_entry_label fn' = fn_entry_label fn` by
    metis_tac[ru_function_cfg,ru_function_entry_label] >>
  `fn.fn_blocks <> [] /\ fn'.fn_blocks <> []` by fs[wf_function_def,fn_has_entry_def] >>
  `(HD fn'.fn_blocks).bb_label = (HD fn.fn_blocks).bb_label` by
    (qpat_assum `fn_entry_label fn' = fn_entry_label fn` mp_tac >>
     simp_tac (srw_ss()) [fn_entry_label_def,entry_block_def,NULL_EQ] >>
     qpat_assum `fn.fn_blocks <> []` (fn th => REWRITE_TAC [th]) >>
     qpat_assum `fn'.fn_blocks <> []` (fn th => REWRITE_TAC [th]) >> simp[]) >>
  conj_tac
  >- (fs[first_block_no_preds_def,EVERY_MEM] >> rpt strip_tac >>
      `fn_cfg_edge fn' bb.bb_label (HD fn'.fn_blocks).bb_label` by metis_tac[fn_cfg_edge_def] >>
      metis_tac[fn_cfg_edge_def]) >>
  drule ru_function_blocks >> strip_tac >>
  Cases_on `fn.fn_blocks` >> Cases_on `fn'.fn_blocks` >>
  fs[first_block_no_phi_def,EVERY_MEM] >> metis_tac[sublist_mem]
QED

Theorem ru_context_names[local]:
  ctx_fn_names (remove_unused_context_with preserve C) = ctx_fn_names C
Proof
  simp[ctx_fn_names_def,remove_unused_context_with_def,MAP_MAP_o,combinTheory.o_DEF] >>
  irule MAP_CONG >> simp[] >> rpt strip_tac >>
  mp_tac (Q.INST [`fn'` |-> `remove_unused_function_with preserve x`,`fn` |-> `x`] (cj 1 ru_function_blocks)) >>
  simp_tac (srw_ss()) [] >>
  disch_then (mp_tac o Q.AP_TERM `\f. f.fn_name`) >> simp[]
QED

Theorem ru_context_ids[local]:
  ctx_inst_ids_distinct C ==> ctx_inst_ids_distinct (remove_unused_context_with preserve C)
Proof
  simp[ctx_inst_ids_distinct_def,GSYM fn_insts_blocks_map_id,GSYM fn_insts_def,
       remove_unused_context_with_def,MAP_MAP_o,combinTheory.o_DEF] >>
  `sublist (FLAT (MAP (\fn. MAP (\i. i.inst_id) (fn_insts (remove_unused_function_with preserve fn))) C.ctx_functions))
     (FLAT (MAP (\fn. MAP (\i. i.inst_id) (fn_insts fn)) C.ctx_functions))` suffices_by metis_tac[sublist_ALL_DISTINCT] >>
  qspec_tac (`C.ctx_functions`,`fs`) >>
  Induct >> simp[sublist_refl] >> rpt strip_tac >>
  irule sublist_append_pair >> simp[] >> metis_tac[MAP_SUBLIST,ru_function_insts_sublist]
QED

Theorem ru_fn_shape[local]:
  Ck = remove_unused_context_with preserve C /\
  fn' = remove_unused_function_with preserve fn /\
  o1_fn_shape_at ShapeO2 C fn /\ wf_ssa fn ==>
  o1_fn_shape_at ShapeO2 Ck fn' /\ wf_ssa fn'
Proof
  strip_tac >>
  `wf_function fn /\ fn_inst_wf fn` by fs[o1_fn_shape_at_def] >>
  drule_all ru_function_wf >> strip_tac >>
  `!i. MEM i (fn_insts fn') ==> MEM i (fn_insts fn)` by metis_tac[ru_function_inst_members] >>
  `!bb'. MEM bb' fn'.fn_blocks ==> ?bb. MEM bb fn.fn_blocks /\ bb'.bb_label = bb.bb_label` by
    (drule ru_function_blocks >> strip_tac >> rpt strip_tac >>
     drule_all LIST_REL_MEM_IMP_R >> disch_then (strip_assume_tac o BETA_RULE) >>
     qexists_tac `x` >> simp[] >>
     qpat_assum `bb' = x with bb_instructions := _` (mp_tac o Q.AP_TERM `\b. b.bb_label`) >> simp[]) >>
  `fn'.fn_name = fn.fn_name` by
    (drule (cj 1 ru_function_blocks) >> disch_then (mp_tac o Q.AP_TERM `\f. f.fn_name`) >> simp[]) >>
  `Ck.ctx_entry = C.ctx_entry /\ ctx_fn_names Ck = ctx_fn_names C /\
    fn_labels fn' = fn_labels fn /\ fn_entry_label fn' = fn_entry_label fn` by
    (conj_tac >- fs[remove_unused_context_with_def] >>
     metis_tac[ru_context_names,ru_function_labels,ru_function_entry_label]) >>
  `first_block_no_preds fn' /\ first_block_no_phi fn'` by
    metis_tac[ru_first_block,o1_fn_shape_at_def] >>
  `!x. gas_var fn' x ==> gas_var fn x` by
    (simp[gas_var_def] >> metis_tac[copy_phi_var_mono]) >>
  `!x. retpc_var fn' x ==> retpc_var fn x` by metis_tac[ru_retpc_var_back] >>
  `retpc_shape_ok fn'` by metis_tac[ru_retpc_shape,o1_fn_shape_at_def,o2UnitShapeDefsTheory.fn_shape_ok_at_def] >>
  fs[o1_fn_shape_at_def,o2UnitShapeDefsTheory.fn_shape_ok_at_def,EVERY_MEM,opaque_use_ok_def,fn_invoke_ok_def,
    fn_label_refs_ok_at_def,no_dret_def,entry_fn_no_return_def,entry_fn_no_params_def] >>
  metis_tac[]
QED

Theorem ru_keep_half_shape:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\ o1_ctx_shape_at ShapeO2 C /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C ==>
  o1_ctx_shape_at ShapeO2 Ck /\ EVERY (\fn. wf_ssa fn) Ck.ctx_functions
Proof
  strip_tac >>
  `ctx_wf C /\ ctx_inst_ids_distinct C /\ EVERY (o1_fn_shape_at ShapeO2 C) C.ctx_functions` by
    fs[o1_ctx_shape_at_def] >>
  `ctx_fn_names Ck = ctx_fn_names C` by metis_tac[ru_context_names] >>
  `Ck.ctx_entry = C.ctx_entry` by fs[remove_unused_context_with_def] >>
  `ctx_wf Ck` by
    (qpat_assum `ctx_wf C` mp_tac >> PURE_REWRITE_TAC [ctx_wf_def,ctx_has_entry_def,ctx_distinct_fn_names_def] >>
     asm_rewrite_tac[]) >>
  `ctx_inst_ids_distinct Ck` by metis_tac[ru_context_ids] >>
  `!fn'. MEM fn' Ck.ctx_functions ==> o1_fn_shape_at ShapeO2 Ck fn' /\ wf_ssa fn'` by
    (rpt strip_tac >>
     `?fn. MEM fn C.ctx_functions /\ fn' = remove_unused_function_with remove_unused_keep_alloca_op fn` by
       (qpat_x_assum `MEM fn' Ck.ctx_functions` mp_tac >> simp[remove_unused_context_with_def,MEM_MAP] >> metis_tac[]) >>
     metis_tac[ru_fn_shape,EVERY_MEM]) >>
  PURE_REWRITE_TAC [o1_ctx_shape_at_def,EVERY_MEM] >> metis_tac[]
QED

Theorem ru_keep_operand_defs_kept:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ all_reachable fn /\
  MEM i (fn_insts (remove_unused_function_with remove_unused_keep_alloca_op fn)) /\
  MEM (Var v) i.inst_operands /\ MEM d (fn_insts fn) /\ MEM v d.inst_outputs ==>
  MEM d (fn_insts (remove_unused_function_with remove_unused_keep_alloca_op fn))
Proof
  metis_tac[ru_function_operand_defs]
QED

Theorem ru_pointer_subset[local]:
  FINITE roots /\ (!i. MEM i (fn_insts g) ==> MEM i (fn_insts f)) ==>
  pointer_derived_vars g roots SUBSET pointer_derived_vars f roots
Proof
  strip_tac >> irule pointer_derived_vars_least >> simp[] >>
  conj_tac
  >- (rpt strip_tac >> irule pointer_derived_vars_edge >> metis_tac[]) >>
  simp[SUBSET_DEF] >> metis_tac[roots_in_pointer_derived_vars]
QED

Theorem ru_pointer_used[local]:
  FINITE roots /\
  (!i j v. MEM i (fn_insts g) /\ MEM (Var v) i.inst_operands /\
    MEM j (fn_insts f) /\ MEM v j.inst_outputs ==> MEM j (fn_insts g)) ==>
  !v. v IN pointer_derived_vars f roots /\
    (?i. MEM i (fn_insts g) /\ MEM (Var v) i.inst_operands) ==>
    v IN pointer_derived_vars g roots
Proof
  strip_tac >>
  mp_tac (Q.INST [`fn` |-> `f`, `X` |->
    `\v. (?i. MEM i (fn_insts g) /\ MEM (Var v) i.inst_operands) ==>
       v IN pointer_derived_vars g roots`] pointer_derived_vars_induction) >>
  simp_tac bool_ss [BETA_THM] >>
  impl_tac >- (rpt conj_tac >- first_assum ACCEPT_TAC >>
    rpt strip_tac >- metis_tac[roots_in_pointer_derived_vars] >>
    metis_tac[pointer_derived_vars_edge]) >>
  metis_tac[]
QED

Theorem ru_obs_subset[local]:
  (!i. MEM i (fn_insts g) ==> MEM i (fn_insts f)) ==>
  fn_obs g SUBSET fn_obs f
Proof
  `!g v. fn_obs g v ==> !f.
    (!i. MEM i (fn_insts g) ==> MEM i (fn_insts f)) ==> fn_obs f v` suffices_by
    (simp[SUBSET_DEF,IN_DEF] >> metis_tac[]) >>
  ho_match_mp_tac fn_obs_ind >> rpt conj_tac >> rpt strip_tac >>
  metis_tac[fn_obs_rules]
QED

Theorem ru_pre_fmp_filter[local]:
  pre_fmp_syntax_ok f /\ sublist (fn_insts g) (fn_insts f) /\
  (!i j v. MEM i (fn_insts g) /\ MEM (Var v) i.inst_operands /\
    MEM j (fn_insts f) /\ MEM v j.inst_outputs ==> MEM j (fn_insts g)) ==>
  pre_fmp_syntax_ok g
Proof
  strip_tac >> irule pre_fmp_syntax_ok_intro >> rpt strip_tac >>
  `MEM i (fn_insts f)` by metis_tac[sublist_mem] >>
  `i.inst_opcode = SETFMP` by metis_tac[pre_fmp_syntax_ok_opcode] >>
  drule_all pre_fmp_syntax_ok_restore >> strip_tac >> simp[] >>
  qexists_tac `alloc` >> simp[] >>
  `MEM alloc (fn_insts f) /\ MEM v alloc.inst_outputs` by
    (qpat_x_assum `FILTER _ (fn_insts f) = [alloc]`
      (mp_tac o Q.AP_TERM `MEM alloc`) >> simp[MEM_FILTER]) >>
  `MEM alloc (fn_insts g)` by metis_tac[MEM] >>
  `LENGTH (FILTER (\d. MEM v d.inst_outputs) (fn_insts g)) <=
   LENGTH (FILTER (\d. MEM v d.inst_outputs) (fn_insts f))` by
    (irule ru_filter_count >> simp[]) >>
  `LENGTH (FILTER (\d. MEM v d.inst_outputs) (fn_insts g)) <= 1` by
    (qpat_assum `LENGTH _ <= LENGTH _` mp_tac >>
     qpat_assum `FILTER _ (fn_insts f) = [alloc]` (fn th => PURE_REWRITE_TAC [th]) >> simp[]) >>
  `MEM alloc (FILTER (\d. MEM v d.inst_outputs) (fn_insts g))` by simp[MEM_FILTER] >>
  Cases_on `FILTER (\d. MEM v d.inst_outputs) (fn_insts g)` >> gvs[] >>
  Cases_on `t` >> gvs[]
QED

Theorem ru_ptr_use_filter[local]:
  ptr_use_o2_ok P A i /\ B SUBSET A /\
  (!v. MEM (Var v) i.inst_operands /\ v IN A ==> v IN B) ==>
  ptr_use_o2_ok P B i
Proof
  strip_tac >> fs[ptr_use_o2_ok_def,SUBSET_DEF] >> conj_tac
  >- metis_tac[] >>
  rpt strip_tac >- metis_tac[] >>
  `v IN A` by metis_tac[] >>
  `!u w. i.inst_operands = [Var u; Var w] ==> u NOTIN A \/ w NOTIN A` by
    (rpt gen_tac >> strip_tac >> CCONTR_TAC >> gvs[] >> metis_tac[MEM]) >>
  metis_tac[]
QED

Theorem ru_ptr_filter[local]:
  o2_ptr_ok P f /\ sublist (fn_insts g) (fn_insts f) /\
  ptr_roots P g = ptr_roots P f /\ alloca_roots g = alloca_roots f /\
  g.fn_forced_alloc_positions = f.fn_forced_alloc_positions /\
  (!i j v. MEM i (fn_insts g) /\ MEM (Var v) i.inst_operands /\
    MEM j (fn_insts f) /\ MEM v j.inst_outputs ==> MEM j (fn_insts g)) ==>
  o2_ptr_ok P g
Proof
  strip_tac >>
  `!i. MEM i (fn_insts g) ==> MEM i (fn_insts f)` by metis_tac[sublist_mem] >>
  `!roots. FINITE roots ==> pointer_derived_vars g roots SUBSET pointer_derived_vars f roots` by
    metis_tac[ru_pointer_subset] >>
  `fn_pv P g SUBSET fn_pv P f` by
    (simp[fn_pv_def] >> metis_tac[FINITE_ptr_roots]) >>
  `!i v. MEM i (fn_insts g) /\ MEM (Var v) i.inst_operands /\ v IN fn_pv P f ==>
    v IN fn_pv P g` by
    (simp[fn_pv_def] >>
     mp_tac (Q.INST [`roots` |-> `ptr_roots P f`,`f` |-> `f`,`g` |-> `g`] ru_pointer_used) >>
     simp[FINITE_ptr_roots] >> metis_tac[]) >>
  `fn_obs g SUBSET fn_obs f` by metis_tac[ru_obs_subset] >>
  `!bb i. MEM bb g.fn_blocks /\ MEM i bb.bb_instructions ==>
     MEM i (fn_insts g) /\ ?b. MEM b f.fn_blocks /\ MEM i b.bb_instructions` by
    metis_tac[MEM_fn_insts,fn_insts_def,MEM_fn_insts_blocks_iff] >>
  qpat_x_assum `o2_ptr_ok P f` (strip_assume_tac o REWRITE_RULE [o2_ptr_ok_def]) >>
  simp_tac bool_ss [o2_ptr_ok_def] >> rpt conj_tac
  >- metis_tac[]
  >- (gen_tac >> strip_tac >>
      qpat_assum `!inst. MEM inst (fn_insts f) ==> _` (qspec_then `inst` mp_tac) >>
      impl_tac >- metis_tac[] >>
      disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >> simp[]
      >- metis_tac[ru_pre_fmp_filter] >>
      conj_tac >- (fs[SUBSET_DEF] >> metis_tac[]) >>
      irule ru_ptr_use_filter >> qexists_tac `fn_pv P f` >> simp[] >> metis_tac[])
  >- (qpat_x_assum `affine_pointer_ops f _` mp_tac >>
      simp[affine_pointer_ops_def,GSYM fn_pv_def] >>
      fs[SUBSET_DEF] >> metis_tac[])
  >- (qpat_x_assum `phi_ptr_ok P f` mp_tac >>
      simp[phi_ptr_ok_def] >> fs[SUBSET_DEF] >> metis_tac[]) >>
  rpt strip_tac >>
  `FINITE (alloca_roots f) /\ FINITE (ptr_roots P f DIFF alloca_roots f)` by
    simp[FINITE_alloca_roots,FINITE_ptr_roots] >>
  fs[SUBSET_DEF] >> metis_tac[]
QED

Theorem ru_view_sublist[local]:
  fn' = remove_unused_function_with preserve fn /\ wf_function fn /\
  fn_inst_wf fn /\ wf_ssa fn ==>
  sublist (fn_insts (reachable_fn fn')) (fn_insts (reachable_fn fn))
Proof
  strip_tac >>
  `fn_reachable fn' = fn_reachable fn /\ fn_labels fn' = fn_labels fn /\ fn_cfg_edge fn' = fn_cfg_edge fn` by
    metis_tac[ru_function_reachable,ru_function_labels,ru_function_cfg] >>
  `!l. reachable_inst fn' l = reachable_inst fn l` by
    simp[FUN_EQ_THM,reachable_inst_def,reachable_preds_def,GSYM fn_labels_def] >>
  `fn'.fn_blocks = MAP (\bb. bb with bb_instructions :=
      FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions) fn.fn_blocks` by
    (drule_all ru_function_filter_eq >> disch_then (mp_tac o Q.AP_TERM `\f. f.fn_blocks`) >> simp_tac (srw_ss()) []) >>
  simp_tac (srw_ss()) [reachable_fn_def,fn_insts_def] >>
  qpat_assum `fn'.fn_blocks = MAP _ _` (fn th => ONCE_REWRITE_TAC [th]) >>
  qpat_assum `fn_reachable fn' = fn_reachable fn` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `!l. reachable_inst fn' l = reachable_inst fn l` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `fn' = remove_unused_function_with preserve fn` (fn th => PURE_REWRITE_TAC [th]) >>
  qspec_tac (`fn.fn_blocks`,`bbs`) >> Induct >> simp[sublist_refl,fn_insts_blocks_def] >>
  rpt strip_tac >> Cases_on `fn_reachable fn h.bb_label` >>
  pop_assum (fn th => simp_tac (srw_ss()) [th,fn_insts_blocks_def])
  >- (irule sublist_append_pair >> conj_tac >>
      FIRST [first_assum ACCEPT_TAC, irule MAP_SUBLIST >> simp[FILTER_sublist]]) >>
  first_assum ACCEPT_TAC
QED

Theorem ru_root_members[local]:
  fn' = remove_unused_function_with remove_unused_keep_alloca_op fn /\
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn ==>
  (!i. i.inst_opcode = ALLOCA \/ i.inst_opcode = DALLOCA \/ i.inst_opcode = PARAM ==>
     (MEM i (fn_insts fn') <=> MEM i (fn_insts fn))) /\
  (!i. i.inst_opcode = ALLOCA \/ i.inst_opcode = DALLOCA \/ i.inst_opcode = PARAM ==>
     (MEM i (fn_insts (reachable_fn fn')) <=> MEM i (fn_insts (reachable_fn fn))))
Proof
  strip_tac >>
  `!i. MEM i (fn_insts fn) /\
    (i.inst_opcode = ALLOCA \/ i.inst_opcode = DALLOCA \/ i.inst_opcode = PARAM) ==>
    MEM i (fn_insts fn')` by
    (rpt strip_tac >> qpat_assum `fn' = _` (fn th => mp_tac (MATCH_MP ru_function_inst_members th)) >>
     simp[remove_unused_keep_alloca_op_def,removeUnusedDefsTheory.remove_unused_must_preserve_op_def,
       is_removable_def,is_volatile_def] >> metis_tac[]) >>
  conj_tac >- metis_tac[ru_function_inst_members] >>
  drule_all ru_reachable_view >> strip_tac >>
  gen_tac >> disch_then ASSUME_TAC >> eq_tac >> strip_tac
  >- metis_tac[ru_view_writer_closed] >>
  qpat_x_assum `MEM i (fn_insts (reachable_fn fn))`
    (strip_assume_tac o REWRITE_RULE [MEM_reachable_fn_insts]) >>
  rename1 `i = reachable_inst fn bb.bb_label j` >>
  `j.inst_opcode = i.inst_opcode` by metis_tac[reachable_inst_fields] >>
  `j.inst_opcode <> PHI` by gvs[] >>
  `j = i` by metis_tac[reachable_inst_fields] >>
  `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
  metis_tac[]
QED

Theorem ru_root_equal[local]:
  g.fn_name = f.fn_name /\
  (!i. i.inst_opcode = ALLOCA \/ i.inst_opcode = DALLOCA \/ i.inst_opcode = PARAM ==>
     (MEM i (fn_insts g) <=> MEM i (fn_insts f))) ==>
  alloca_roots g = alloca_roots f /\ ptr_roots P g = ptr_roots P f
Proof
  strip_tac >>
  `alloca_roots g = alloca_roots f` by (simp[alloca_roots_def,EXTENSION] >> metis_tac[]) >>
  simp[ptr_roots_def,EXTENSION] >> metis_tac[]
QED

Theorem ru_fn_code_row[local]:
  fn' = remove_unused_function_with remove_unused_keep_alloca_op fn /\
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn) /\ pre_fmp_syntax_ok fn ==>
  o2_ptr_ok P fn' /\ o2_ptr_ok P (reachable_fn fn') /\ pre_fmp_syntax_ok fn' /\
  fn'.fn_eom = fn.fn_eom /\ fn'.fn_fmp_signature = fn.fn_fmp_signature
Proof
  strip_tac >>
  `fn'.fn_name = fn.fn_name /\ fn'.fn_forced_alloc_positions = fn.fn_forced_alloc_positions /\
   fn'.fn_eom = fn.fn_eom /\ fn'.fn_fmp_signature = fn.fn_fmp_signature` by
    (drule ru_function_blocks >> strip_tac >>
     qpat_assum `fn' = fn with fn_blocks := _` (fn th => ONCE_REWRITE_TAC [th]) >> simp[]) >>
  drule_all ru_root_members >> strip_tac >>
  `alloca_roots fn' = alloca_roots fn /\ ptr_roots P fn' = ptr_roots P fn` by
    metis_tac[ru_root_equal] >>
  `(reachable_fn fn').fn_name = (reachable_fn fn).fn_name /\
   (reachable_fn fn').fn_forced_alloc_positions = (reachable_fn fn).fn_forced_alloc_positions` by
    (simp_tac (srw_ss()) [reachable_fn_def] >> metis_tac[]) >>
  `alloca_roots (reachable_fn fn') = alloca_roots (reachable_fn fn) /\
   ptr_roots P (reachable_fn fn') = ptr_roots P (reachable_fn fn)` by
    metis_tac[ru_root_equal] >>
  `sublist (fn_insts fn') (fn_insts fn)` by metis_tac[ru_function_insts_sublist] >>
  `sublist (fn_insts (reachable_fn fn')) (fn_insts (reachable_fn fn))` by
    metis_tac[ru_view_sublist] >>
  `!i j v. MEM i (fn_insts fn') /\ MEM (Var v) i.inst_operands /\
    MEM j (fn_insts fn) /\ MEM v j.inst_outputs ==> MEM j (fn_insts fn')` by
    metis_tac[ru_function_operand_defs] >>
  drule_all ru_view_writer_closed >> strip_tac >>
  qpat_x_assum `fn' = remove_unused_function_with _ fn` kall_tac >>
  simp[] >> rpt conj_tac
  >- (irule ru_ptr_filter >> qexists_tac `fn` >> simp[] >> first_assum ACCEPT_TAC)
  >- (irule ru_ptr_filter >> qexists_tac `reachable_fn fn` >> simp[] >> first_assum ACCEPT_TAC) >>
  irule ru_pre_fmp_filter >> qexists_tac `fn` >> simp[] >> first_assum ACCEPT_TAC
QED

Theorem ru_keep_half_code_row:
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\ o1_ctx_shape_at ShapeO2 C /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  (?P. EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn))
             C.ctx_functions) /\
  reserved_intervals_wf C.ctx_global_reserved /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  fmp_free_ctx C /\ fixed_region_reserved lo C ==>
  (?P. EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn))
             Ck.ctx_functions) /\
  reserved_intervals_wf Ck.ctx_global_reserved /\
  EVERY (\fn. fn.fn_eom = NONE) Ck.ctx_functions /\
  fmp_free_ctx Ck /\ fixed_region_reserved lo Ck
Proof
  strip_tac >>
  `!fn. MEM fn C.ctx_functions ==> wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn` by
    (fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >> metis_tac[]) >>
  `!fn. MEM fn C.ctx_functions ==>
    o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn) /\ pre_fmp_syntax_ok fn` by
    fs[fmp_free_ctx_def,EVERY_MEM] >>
  `!fn. MEM fn C.ctx_functions ==>
    o2_ptr_ok P (remove_unused_function_with remove_unused_keep_alloca_op fn) /\
    o2_ptr_ok P (reachable_fn (remove_unused_function_with remove_unused_keep_alloca_op fn)) /\
    pre_fmp_syntax_ok (remove_unused_function_with remove_unused_keep_alloca_op fn) /\
    (remove_unused_function_with remove_unused_keep_alloca_op fn).fn_eom = fn.fn_eom /\
    (remove_unused_function_with remove_unused_keep_alloca_op fn).fn_fmp_signature = fn.fn_fmp_signature` by
    metis_tac[ru_fn_code_row] >>
  simp[remove_unused_context_with_def,fmp_free_ctx_def,fixed_region_reserved_def,EVERY_MAP] >>
  conj_tac >- (qexists_tac `P` >> fs[EVERY_MEM]) >>
  fs[fmp_free_ctx_def,fixed_region_reserved_def,EVERY_MEM] >> metis_tac[]
QED
