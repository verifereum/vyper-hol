Theory o2RunRemoveUnusedKeepGas
Ancestors
  decodeAbortDefs decodeAbortProps decodeStopReach lowerDloadSafetyAmbient dftGasToListReachBoundary o2RunStackEvents o2FmpHandoffProof gasEventsFuel venomInstProofs ptrSafeRun opcodeClass
  midRu45Steps midRu45Padding o2GasEventsCausal gasEventPadding gasEvents gasCount gasOracleReplay
  o2RunRemoveUnusedKeep o2RunKeepBoundary o2RunAssignElim o2RunAssignElimCarry
  o2Keep2Step o2RemoveUnusedKeepShape o2RemoveUnusedKeepOrder o2PassContract o1PassContract
  venomWf venomInst venomState venomExecSemantics venomFnInstsProofs venomRetProps
  irSupply venomExecProofs o1PassLift removeUnusedCorrectnessProofs removeUnusedProofs
  removeUnusedDefs removeUnusedGasProofs passSimulationDefs algebraicOptSupplyProofs
  ctxLookupAgree ctxLookupAgreeHelpers
  unitTransformDefs stateEquiv stateFrame list rich_list combin finite_map arithmetic While
  o2RemoveUnusedDropRelation o2PtrRunDriver o2PtrRow pointerConfinedDefs pointerConfinedProps lowerDloadPtrClosure
  o1LowerDloadClosure fmpRestoreCheck fmpRestoreEraseProps ptrDiscipline codegenRel contextCodegenRel
  o2RemoveUnusedKeepDecode removeUnusedCarries cfgWf pred_set o1ContractSimplifyCfgSrcFrame frameReachableGasReplay
  dretDesugarDefs venomInstProps makeSsaCurrentPhiBatchRuntime o1ContractSue passSharedDefs singleUseExpansionSupplySim
  lowerDloadReachability o2FmpFrameInvariant dftRunRel frameRawProjection[qualified,ignore_grammar] frameExecutionPrefix[qualified,ignore_grammar] o1FrameLockstep
  runInstsExecBlockProps venomWfProps unitMemInv lowerDloadDefs unitShapeDefs lowerDloadConfiguredOrigins
  o2Keep2Access execEquivParamBase passSharedProps

val kept = ``\i. MEM i (fn_insts fn')``;

val entry_pad = ``\del C vs vs'.
  gas_variant vs vs' /\
  !name fn lbl fuel.
    C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
    fn_entry_label fn = SOME lbl ==>
    gas_event_pad del
      (gas_events_blocks fuel C fn
        (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>))
      vs.vs_gas_readings vs'.vs_gas_readings``;

val removed_event = ``\ev.
  ?fn i. lookup_function (FST ev) C.ctx_functions = SOME fn /\
    MEM i (fn_insts fn) /\ i.inst_id = SND ev /\ keep_deleted Ck fn i``;

val tail_rel = ``\r r'.
  lift_result (\u v. gas_event_pad (^removed_event) tail u.vs_gas_readings v.vs_gas_readings)
              (\u v. gas_event_pad (^removed_event) tail u.vs_gas_readings v.vs_gas_readings)
              (\u v. gas_event_pad (^removed_event) tail u.vs_gas_readings v.vs_gas_readings) r r'``;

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
    (Induct >> simp[] >> gen_tac >> PairCases_on `h` >> simp[] >>
     rpt strip_tac >> first_x_assum irule >>
     fs[keep2_state_lookup,update_var_def,execution_frame_def,lookup_var_def,FLOOKUP_UPDATE]) >>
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

Triviality ru_keep_event_retained:
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  lookup_function fn.fn_name Ck.ctx_functions = SOME fn' /\ wf_function fn /\
  MEM i (fn_insts fn) /\ MEM i (fn_insts fn') /\ i.inst_opcode <> INVOKE ==>
  EVERY (\e. ~(^removed_event e)) (gas_events_step fuel C fn.fn_name i s)
Proof
  strip_tac >> Cases_on `i.inst_opcode = GAS` >> simp[gas_events_step_def] >>
  metis_tac[ao_fn_inst_id_injective,wf_function_def,keep_deleted_def]
QED

Triviality ru_keep_event_deleted:
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  lookup_function fn.fn_name Ck.ctx_functions = SOME fn' /\
  MEM i (fn_insts fn) /\ ~MEM i (fn_insts fn') /\ i.inst_opcode <> INVOKE ==>
  FILTER (\e. ~(^removed_event e)) (gas_events_step fuel C fn.fn_name i s) = []
Proof
  strip_tac >>
  `^removed_event (fn.fn_name,i.inst_id)` by
    (simp[] >> qexists_tac `i` >> fs[keep_deleted_def]) >>
  Cases_on `i.inst_opcode = GAS` >>
  asm_simp_tac bool_ss [gas_events_step_def,FILTER_EQ_NIL,EVERY_DEF] >>
  first_assum (ACCEPT_TAC o BETA_RULE)
QED

Triviality ru_deleted_pad:
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  lookup_function fn.fn_name Ck.ctx_functions = SOME fn' /\ wf_function fn /\
  MEM i (fn_insts fn) /\ ~MEM i (fn_insts fn') /\ i.inst_opcode <> INVOKE /\
  gas_event_pad (^removed_event) (gas_events_step fuel C fn.fn_name i s ++ tail) rs rt ==>
  gas_event_pad (^removed_event) tail (DROP (if i.inst_opcode = GAS then 1 else 0) rs) rt
Proof
  strip_tac >> drule_all ru_keep_event_deleted >> strip_tac >>
  qpat_x_assum `gas_event_pad _ (_ ++ _) _ _` mp_tac >>
  asm_rewrite_tac[gas_event_pad_append,LENGTH,DROP] >>
  Cases_on `i.inst_opcode = GAS` >>
  asm_simp_tac (srw_ss()) [gas_events_step_def]
QED

Triviality ru_ordinary_sim:
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  lookup_function fn.fn_name Ck.ctx_functions = SOME fn' /\ wf_function fn /\
  MEM i (fn_insts fn) /\ MEM i (fn_insts fn') /\ i.inst_opcode <> INVOKE /\
  keep2_state_agrees fn fn' s t /\
  gas_event_pad (^removed_event) (gas_events_step fuel C fn.fn_name i s ++ tail)
    s.vs_gas_readings t.vs_gas_readings ==>
  gas_events_step fuel Ck fn.fn_name i t =
    FILTER (\e. ~(^removed_event e)) (gas_events_step fuel C fn.fn_name i s) /\
  keep2_result_rel fn fn' (step_inst fuel C i s) (step_inst fuel Ck i t) /\
  ^tail_rel (step_inst fuel C i s) (step_inst fuel Ck i t)
Proof
  strip_tac >>
  `EVERY (\e. ~(^removed_event e)) (gas_events_step fuel C fn.fn_name i s)` by
    (irule ru_keep_event_retained >> asm_rewrite_tac[] >> qexists_tac `fn'` >> simp[]) >>
  RULE_ASSUM_TAC BETA_RULE >>
  `ctx_agree (K F) C Ck /\ inst_calls_within (K F) i` by
    simp[ctx_agree_def,inst_calls_within_def] >>
  mp_tac (Q.INST [`R` |-> `K F:string -> bool`, `D` |-> `Ck`,
                   `del` |-> `^removed_event`, `rest` |-> `tail`] ru45_kept_step) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >> impl_tac >- asm_rewrite_tac[] >>
  simp_tac bool_ss [FILTER_EQ_ID] >> strip_tac >>
  qpat_x_assum `EVERY _ (gas_events_step fuel C fn.fn_name i s)` mp_tac >>
  simp_tac std_ss [EVERY_MEM] >> metis_tac[]
QED

val wf_ru_ctx = ``Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
    venom_wf C /\ EVERY (\f. wf_ssa f) C.ctx_functions``;
val ru_sim_fn = ``lookup_function owner C.ctx_functions = SOME fn /\
    lookup_function owner Ck.ctx_functions = SOME fn' /\
    fn' = remove_unused_function_with remove_unused_keep_alloca_op fn``;
val ru_sim_result = ``\es es' r r'.
  isPREFIX (FILTER (\e. ~(^removed_event e)) es) es' /\
  ((!err. r <> Error err) ==>
    es' = FILTER (\e. ~(^removed_event e)) es /\
    keep2_result_rel fn fn' r r' /\ ^tail_rel r r')``;

Theorem ru_keep_sim_mutual[local]:
  (!fuel C owner i s. !Ck fn fn' t tail.
    ^wf_ru_ctx /\ ^ru_sim_fn /\ MEM i (fn_insts fn) /\ MEM i (fn_insts fn') /\
    keep2_state_agrees fn fn' s t /\
    gas_event_pad (^removed_event) (gas_events_step fuel C owner i s ++ tail)
      s.vs_gas_readings t.vs_gas_readings ==>
    ^ru_sim_result (gas_events_step fuel C owner i s)
      (gas_events_step fuel Ck owner i t)
      (step_inst fuel C i s) (step_inst fuel Ck i t)) /\
  (!fuel C owner bb s. !Ck fn fn' bb' t tail.
    ^wf_ru_ctx /\ ^ru_sim_fn /\ MEM bb fn.fn_blocks /\
    DROP t.vs_inst_idx bb'.bb_instructions =
      FILTER ^kept (DROP s.vs_inst_idx bb.bb_instructions) /\
    keep2_state_agrees fn fn' s t /\
    gas_event_pad (^removed_event) (gas_events_block fuel C owner bb s ++ tail)
      s.vs_gas_readings t.vs_gas_readings ==>
    ^ru_sim_result (gas_events_block fuel C owner bb s)
      (gas_events_block fuel Ck owner bb' t)
      (exec_block fuel C bb s) (exec_block fuel Ck bb' t)) /\
  (!fuel C fn s. !Ck fn' t tail.
    ^wf_ru_ctx /\
    lookup_function fn.fn_name C.ctx_functions = SOME fn /\
    fn' = remove_unused_function_with remove_unused_keep_alloca_op fn /\
    keep2_state_agrees fn fn' s t /\
    gas_event_pad (^removed_event) (gas_events_blocks fuel C fn s ++ tail)
      s.vs_gas_readings t.vs_gas_readings ==>
    ^ru_sim_result (gas_events_blocks fuel C fn s)
      (gas_events_blocks fuel Ck fn' t)
      (run_blocks fuel C fn s) (run_blocks fuel Ck fn' t))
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
  qpat_x_assum `owner = fn.fn_name` SUBST_ALL_TAC >>
  mp_tac (BETA_RULE ru_ordinary_sim) >>
  impl_tac >- asm_rewrite_tac[] >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >> simp[]
QED

Resume ru_keep_sim_mutual[invoke]:
  Cases_on `decode_invoke i`
  >- simp[gas_events_step_def,Once step_inst_def] >>
  PairCases_on `x` >>
  Cases_on `lookup_function x0 C.ctx_functions`
  >- simp[gas_events_step_def,Once step_inst_def] >>
  rename1 `lookup_function x0 C.ctx_functions = SOME g` >>
  Cases_on `eval_operands x1 s`
  >- simp[gas_events_step_def,Once step_inst_def] >>
  rename1 `eval_operands x1 s = SOME args` >>
  Cases_on `setup_callee g args s`
  >- simp[gas_events_step_def,Once step_inst_def] >>
  rename1 `setup_callee g args s = SOME u` >>
  `g.fn_name = x0` by metis_tac[lookup_function_selected_name] >>
  qabbrev_tac `g' = remove_unused_function_with remove_unused_keep_alloca_op g` >>
  `lookup_function x0 Ck.ctx_functions = SOME g'` by
    simp[lookup_function_ru_context,Abbr `g'`] >>
  `eval_operands x1 t = SOME args` by metis_tac[ru_invoke_operands] >>
  `fn_entry_label g = fn_entry_label g'` by simp[Abbr `g'`,ru_function_entry_label] >>
  drule_all ru_kept_setup >> strip_tac >>
  rename1 `setup_callee g' args t = SOME v` >>
  `gas_event_pad (^removed_event) (gas_events_blocks fuel C g u ++ tail) u.vs_gas_readings v.vs_gas_readings` by
    (qpat_x_assum `gas_event_pad _ _ _ _` mp_tac >>
     simp[gas_events_step_def]) >>
  `isPREFIX (FILTER (\e. ~(^removed_event e)) (gas_events_blocks fuel C g u))
      (gas_events_blocks fuel Ck g' v) /\
    ((!err. run_blocks fuel C g u <> Error err) ==>
       gas_events_blocks fuel Ck g' v =
         FILTER (\e. ~(^removed_event e)) (gas_events_blocks fuel C g u) /\
       keep2_result_rel g g' (run_blocks fuel C g u) (run_blocks fuel Ck g' v) /\
       ^tail_rel (run_blocks fuel C g u) (run_blocks fuel Ck g' v))` by
    (first_x_assum (qspecl_then [`(x0,x1)`,`x0`,`x1`,`g`,`args`,`u`] mp_tac) >>
     impl_tac >- simp[] >>
     disch_then (qspecl_then [`Ck`,`g'`,`v`,`tail`] mp_tac) >>
     impl_tac >- (simp_tac std_ss [Abbr `g'`] >> metis_tac[]) >>
     simp_tac std_ss [BETA_THM]) >>
  qpat_x_assum `Ck = remove_unused_context_with _ _`
    (fn th => PURE_REWRITE_TAC [GSYM th] >>
      ASSUME_TAC (CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def)) th)) >>
  ONCE_REWRITE_TAC [gas_events_step_def] >> ONCE_REWRITE_TAC [step_inst_def] >> simp[] >>
  Cases_on `run_blocks fuel C g u` >> Cases_on `run_blocks fuel Ck g' v` >>
  fs[keep2_result_rel_def,lift_result_def,run_blocks_not_OK] >>
  suspend "return"
QED

Resume ru_keep_sim_mutual[return]:
  rename1 `run_blocks fuel C g u = IntRet ret us` >>
  rename1 `run_blocks fuel Ck g' v = IntRet ret' vt` >>
  qpat_x_assum `ret = ret'` (SUBST_ALL_TAC o SYM) >>
  qabbrev_tac `a = adopt_return_fmp ret (merge_callee_state s us)` >>
  qabbrev_tac `b = adopt_return_fmp ret (merge_callee_state t vt)` >>
  `keep2_state_agrees fn fn' a b` by
    (simp[Abbr `a`,Abbr `b`] >> irule ru_keep2_merge >> fs[execution_frame_def] >> metis_tac[]) >>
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
  >- simp[Once gas_events_block_def,Once exec_block_def] >>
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
  `gas_event_pad (^removed_event) (gas_events_step fuel C owner i s ++ rest)
    s.vs_gas_readings t.vs_gas_readings` by
    (qpat_x_assum `gas_event_pad _ (gas_events_block _ _ _ _ _ ++ _) _ _` mp_tac >>
     qpat_assum `gas_events_block fuel C owner bb s = _` (fn th => PURE_REWRITE_TAC [th]) >>
     simp[Abbr `rest`,APPEND_ASSOC]) >>
  `^(subst [``tail:(string # num) list`` |-> ``rest:(string # num) list``] ru_sim_result)
     (gas_events_step fuel C owner i s) (gas_events_step fuel Ck owner i t)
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
  qpat_assum `exec_block fuel C bb s = _` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `exec_block fuel Ck bb' t = _` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `gas_events_block fuel C owner bb s = _` (fn th => PURE_REWRITE_TAC [th]) >>
  `gas_events_block fuel Ck owner bb' t =
    gas_events_step fuel Ck owner i t ++
    (case step_inst fuel Ck i t of OK z =>
      if is_terminator i.inst_opcode then []
      else gas_events_block fuel Ck owner bb' (z with vs_inst_idx := SUC t.vs_inst_idx)
     | _ => [])` by metis_tac[gas_events_block_at] >>
  qpat_assum `gas_events_block fuel Ck owner bb' t = _`
    (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_x_assum `Ck = remove_unused_context_with _ _`
    (fn th => ASSUME_TAC (CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def)) th)) >>
  Cases_on `step_inst fuel C i s` >> Cases_on `step_inst fuel Ck i t` >>
  fs[keep2_result_rel_def,lift_result_def,Abbr `rest`,FILTER_APPEND] >>
  fs[IS_PREFIX_APPEND3]
  >- (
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
    `gas_event_pad (^removed_event) (gas_events_block fuel C owner bb u1 ++ tail)
      u1.vs_gas_readings v1.vs_gas_readings` by (simp[Abbr `u1`,Abbr `v1`] >> metis_tac[]) >>
    qpat_assum `!bb'' t' tail'. _` (qspecl_then [`bb'`,`v1`,`tail`] mp_tac) >>
    impl_tac >-
      (fs[Abbr `u1`,Abbr `v1`,Abbr `next`] >> metis_tac[]) >>
    simp[Abbr `u1`,Abbr `v1`]) >>
  irule IS_PREFIX_TRANS >>
  qexists_tac `gas_events_step fuel Ck fn.fn_name i t` >> simp[] >> metis_tac[]

QED

Resume ru_keep_sim_mutual[block_deleted]:
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE` by
    (mp_tac (Q.INST [`preserve` |-> `remove_unused_keep_alloca_op`,
          `fn` |-> `fn`,`fn'` |-> `fn'`,`i` |-> `i`] ru_deleted_opcode) >>
     simp[remove_unused_keep_alloca_op_def,removeUnusedDefsTheory.remove_unused_must_preserve_op_def]) >>
  `FILTER (\e. ~(^removed_event e)) (gas_events_step fuel C owner i s) = []` by
    metis_tac[ru_keep_event_deleted] >>
  Cases_on `?e. step_inst fuel C i s = Error e`
  >- (fs[FILTER_APPEND] >> metis_tac[IS_PREFIX]) >>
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
  `gas_event_pad (^removed_event) (gas_events_step fuel C owner i s ++
     (gas_events_block fuel C owner bb u1 ++ tail)) s.vs_gas_readings t.vs_gas_readings` by
    (qpat_x_assum `gas_event_pad _ (gas_events_block _ _ _ _ _ ++ _) _ _` mp_tac >>
     qpat_assum `gas_events_block fuel C owner bb s = _` (fn th => PURE_REWRITE_TAC [th]) >>
     simp[Abbr `u1`,APPEND_ASSOC]) >>
  `gas_event_pad (^removed_event) (gas_events_block fuel C owner bb u1 ++ tail)
    u1.vs_gas_readings t.vs_gas_readings` by
    (qpat_assum `u.vs_gas_readings = _` (fn th => simp_tac (srw_ss()) [Abbr `u1`,th]) >>
     irule ru_deleted_pad >> metis_tac[]) >>
  `exec_block fuel C bb s = exec_block fuel C bb u1` by
    simp[Abbr `u1`] >>
  first_x_assum (qspecl_then [`i`,`u`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`Ck`,`fn`,`fn'`,`bb'`,`t`,`tail`] mp_tac) >>
  impl_tac >- (simp_tac std_ss [Abbr `u1`] >> metis_tac[]) >>
  qpat_assum `Ck = remove_unused_context_with _ _` (fn context =>
    qpat_assum `owner = fn.fn_name` (fn name =>
      qpat_assum `FILTER _ (gas_events_step fuel C owner i s) = []`
        (ASSUME_TAC o SIMP_RULE (srw_ss()) [context,name]))) >>
  simp[Abbr `u1`,FILTER_APPEND]
QED

Resume ru_keep_sim_mutual[blocks]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  simp_tac std_ss [BETA_THM] >>
  Cases_on `fuel` >- simp[Once gas_events_blocks_def,Once run_blocks_def] >>
  rename1 `run_blocks (SUC f) C fn s` >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn` by
    (fs[venom_wf_def,EVERY_MEM] >> metis_tac[lookup_function_MEM]) >>
  `lookup_function fn.fn_name Ck.ctx_functions = SOME fn'` by
    simp[lookup_function_ru_context] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- simp[Once gas_events_blocks_def,Once run_blocks_def] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `s.vs_current_bb = t.vs_current_bb` by fs[keep2_state_lookup] >>
  drule_all ru_lookup_block_filter >> strip_tac >>
  rename1 `lookup_block s.vs_current_bb fn'.fn_blocks = SOME bb'` >>
  mp_tac (Q.SPECL [`s`,`bb.bb_instructions`] eval_phis_ok_or_error_defs) >>
  strip_tac
  >- (rename1 `eval_phis s bb.bb_instructions = OK sp` >> suspend "blocks_ok") >>
  ONCE_REWRITE_TAC [gas_events_blocks_def,run_blocks_def] >> simp[]
QED

Resume ru_keep_sim_mutual[blocks_ok]:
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
  qabbrev_tac `rest = (case exec_block f C bb u of OK z =>
    if z.vs_halted then [] else gas_events_blocks f C fn z
    | _ => []) ++ tail` >>
  `gas_event_pad (^removed_event) (gas_events_block f C fn.fn_name bb u ++ rest)
    u.vs_gas_readings v.vs_gas_readings` by
    (qpat_x_assum `gas_event_pad _ (gas_events_blocks _ _ _ _ ++ _) _ _` mp_tac >>
     ONCE_REWRITE_TAC [gas_events_blocks_def] >> simp[Abbr `u`,Abbr `rest`,APPEND_ASSOC]) >>
  `^(subst [``tail:(string # num) list`` |-> ``rest:(string # num) list``] ru_sim_result)
     (gas_events_block f C fn.fn_name bb u) (gas_events_block f Ck fn.fn_name bb' v)
     (exec_block f C bb u) (exec_block f Ck bb' v)` by
    (first_x_assum (qspecl_then [`f`,`bb`,`sp`] mp_tac) >>
     impl_tac >- simp[] >>
     disch_then (qspecl_then [`Ck`,`fn`,`fn'`,`bb'`,`v`,`rest`] mp_tac) >>
     impl_tac >- (simp_tac std_ss [Abbr `u`] >> metis_tac[]) >>
     simp_tac std_ss [BETA_THM,Abbr `u`]) >>
  `gas_events_blocks (SUC f) C fn s =
    gas_events_block f C fn.fn_name bb u ++
    (case exec_block f C bb u of OK z =>
      if z.vs_halted then [] else gas_events_blocks f C fn z | _ => [])` by
    (CONV_TAC (LHS_CONV (REWR_CONV gas_events_blocks_def)) >> simp[Abbr `u`]) >>
  `gas_events_blocks (SUC f) Ck fn' t =
    gas_events_block f Ck fn.fn_name bb' v ++
    (case exec_block f Ck bb' v of OK z =>
      if z.vs_halted then [] else gas_events_blocks f Ck fn' z | _ => [])` by
    (CONV_TAC (LHS_CONV (REWR_CONV gas_events_blocks_def)) >>
     `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb'` by metis_tac[] >>
     `fn'.fn_name = fn.fn_name` by metis_tac[ru_function_fn_name] >>
     simp[Abbr `v`]) >>
  qpat_x_assum `Ck = remove_unused_context_with _ _`
    (fn th => PURE_REWRITE_TAC [GSYM th] >>
      ASSUME_TAC (CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def)) th)) >>
  qpat_x_assum `fn' = remove_unused_function_with _ _`
    (fn th => PURE_REWRITE_TAC [GSYM th] >>
      ASSUME_TAC (CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def)) th)) >>
  qpat_assum `run_blocks (SUC f) C fn s = _` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `run_blocks (SUC f) Ck fn' t = _` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `gas_events_blocks (SUC f) C fn s = _` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `gas_events_blocks (SUC f) Ck fn' t = _` (fn th => PURE_REWRITE_TAC [th]) >>
  Cases_on `exec_block f C bb u` >> Cases_on `exec_block f Ck bb' v` >>
  fs[keep2_result_rel_def,lift_result_def,Abbr `rest`,FILTER_APPEND] >> fs[]
  >- (
    rename1 `exec_block f C bb u = OK us` >> rename1 `exec_block f Ck bb' v = OK vt` >>
    `us.vs_halted = vt.vs_halted` by fs[keep2_state_lookup,execution_frame_def] >>
    Cases_on `vt.vs_halted` >> fs[keep2_result_rel_def,lift_result_def,keep2_state_lookup] >>
    `keep2_state_agrees fn fn' us vt` by fs[keep2_state_lookup,execution_frame_def] >>
    qpat_assum `!t' tail'. _` (qspecl_then [`vt`,`tail`] mp_tac) >>
    simp[]) >>
  irule IS_PREFIX_TRANS >>
  qexists_tac `gas_events_block f Ck fn.fn_name bb' v` >> simp[] >> metis_tac[]
QED

Finalise ru_keep_sim_mutual

Theorem o2_shape_venom_wf:
  o1_ctx_shape_at ShapeO2 C ==> venom_wf C
Proof
  simp[o1_ctx_shape_at_def,o1_fn_shape_at_def,venom_wf_def,wf_invoke_targets_def,
       fn_invoke_ok_def,EVERY_MEM] >> metis_tac[]
QED

fun entry s lbl =
  ``^s with <|vs_prev_bb := NONE; vs_current_bb := ^lbl; vs_inst_idx := 0|>``;

Theorem ru_keep_entry_pad[local]:
  !name fn lbl fuel fn'.
    C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
    fn_entry_label fn = SOME lbl /\ (^entry_pad) (^removed_event) C vs vs' ==>
    keep2_state_agrees fn fn' ^(entry ``vs:venom_state`` ``lbl:string``)
      ^(entry ``vs':venom_state`` ``lbl:string``) /\
    gas_event_pad (^removed_event)
      (gas_events_blocks fuel C fn ^(entry ``vs:venom_state`` ``lbl:string``) ++ [])
      vs.vs_gas_readings vs'.vs_gas_readings
Proof
  simp_tac std_ss [BETA_THM] >> rpt gen_tac >> strip_tac >>
  conj_tac
  >- (qpat_assum `gas_variant vs vs'` (mp_tac o REWRITE_RULE [gas_variant_def]) >>
      strip_tac >> qpat_x_assum `vs' = _` SUBST1_TAC >>
      simp[keep2_state_lookup,execution_frame_def,lookup_var_def]) >>
  first_x_assum (qspecl_then [`name`,`fn`,`lbl`,`fuel`] mp_tac) >> simp[]
QED

Theorem ru_keep_context_success[local]:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\ venom_wf C /\
  EVERY (\f. wf_ssa f) C.ctx_functions /\ (^entry_pad) (^removed_event) C vs vs' /\
  terminates (run_context fuel C vs) ==>
  ?fn fn'. keep2_result_rel fn fn' (run_context fuel C vs) (run_context fuel Ck vs')
Proof
  simp_tac std_ss [BETA_THM] >> strip_tac >>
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
  `keep2_state_agrees fn fn' s t /\
    gas_event_pad (^removed_event) (gas_events_blocks fuel C fn s ++ [])
      s.vs_gas_readings t.vs_gas_readings` by
    (mp_tac (Q.SPECL [`name`,`fn`,`lbl`,`fuel`,`fn'`] ru_keep_entry_pad) >>
     simp[Abbr `s`,Abbr `t`] >> metis_tac[]) >>
  `~(?e. run_blocks fuel C fn s = Error e)` by
    (qpat_x_assum `terminates _` mp_tac >> simp[] >> Cases_on `run_blocks fuel C fn s` >> simp[terminates_def]) >>
  qexistsl_tac [`fn`,`fn'`] >>
  qpat_assum `run_context fuel C vs = _` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `run_context fuel Ck vs' = _` (fn th => PURE_REWRITE_TAC [th]) >>
  mp_tac (Q.SPECL [`fuel`,`C`,`fn`,`s`,`Ck`,`fn'`,`t`,`[]:(string # num) list`] (cj 3 ru_keep_sim_mutual)) >>
  impl_tac >- (simp_tac std_ss [Abbr `fn'`] >> metis_tac[lookup_function_selected_name]) >>
  simp_tac std_ss [BETA_THM] >> metis_tac[]
QED

Theorem ru_keep_sim_padding:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  o1_ctx_shape_at ShapeO2 C /\ dead_wf D /\
  (^entry_pad) (^removed_event) C vs vs' ==>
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

Theorem ru_keep_event_prefix:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY wf_ssa C.ctx_functions /\
  (^entry_pad) (^removed_event) C vs vs' ==>
  !name fn fn' lbl lbl' fuel.
    C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
    fn_entry_label fn = SOME lbl /\
    lookup_function name Ck.ctx_functions = SOME fn' /\ fn_entry_label fn' = SOME lbl' ==>
    ?fuel' extra.
      gas_events_blocks fuel' Ck fn' ^(entry ``vs':venom_state`` ``lbl':string``) =
      FILTER (\e. ~(^removed_event e))
        (gas_events_blocks fuel C fn ^(entry ``vs:venom_state`` ``lbl:string``)) ++ extra
Proof
  simp_tac std_ss [BETA_THM] >> rpt strip_tac >>
  `venom_wf C` by metis_tac[o2_shape_venom_wf] >>
  `fn' = remove_unused_function_with remove_unused_keep_alloca_op fn` by
    (fs[lookup_function_ru_context] >> gvs[]) >>
  `lbl' = lbl` by metis_tac[ru_function_entry_label,optionTheory.SOME_11] >>
  qpat_x_assum `lbl' = lbl` SUBST_ALL_TAC >>
  `fn.fn_name = name` by metis_tac[lookup_function_selected_name] >>
  qabbrev_tac `s = ^(entry ``vs:venom_state`` ``lbl:string``)` >>
  qabbrev_tac `t = ^(entry ``vs':venom_state`` ``lbl:string``)` >>
  `keep2_state_agrees fn fn' s t /\
    gas_event_pad (^removed_event) (gas_events_blocks fuel C fn s ++ [])
      s.vs_gas_readings t.vs_gas_readings` by
    (mp_tac (Q.SPECL [`name`,`fn`,`lbl`,`fuel`,`fn'`] ru_keep_entry_pad) >>
     simp[Abbr `s`,Abbr `t`] >> metis_tac[]) >>
  qexists_tac `fuel` >>
  mp_tac (Q.SPECL [`fuel`,`C`,`fn`,`s`,`Ck`,`fn'`,`t`,`[]:(string # num) list`]
    (cj 3 ru_keep_sim_mutual)) >>
  impl_tac >- (simp_tac std_ss [ETA_THM] >> metis_tac[]) >>
  simp_tac std_ss [BETA_THM,IS_PREFIX_APPEND] >>
  simp[Abbr `s`,Abbr `t`]
QED

Definition stack_events_rest_def:
  (stack_events_rest fuel C [] fn s = frame_events_rest fuel C fn s) /\
  (stack_events_rest fuel C (f::stk) fn s =
     frame_events_rest fuel C fn s ++
     (case frame_return fuel C fn s of
        NONE => []
      | SOME (ret, e) =>
          case bind_outputs f.cf_inst.inst_outputs ret.iret_values
                 (adopt_return_fmp ret (merge_callee_state f.cf_state e)) of
            NONE => []
          | SOME s' =>
              stack_events_rest fuel C stk f.cf_fn
                (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx)))
End

Theorem frame_return_fuel_stable[local]:
  frame_return fuel C fn s = SOME x ==>
  frame_return (SUC fuel) C fn s = SOME x /\
  frame_events_rest fuel C fn s = frame_events_rest (SUC fuel) C fn s
Proof
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >>
  simp[frame_return_def, frame_events_rest_def] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  qspecl_then [`fuel`,`C`,`fn.fn_name`,`bb`,`s`,`SUC fuel`]
    mp_tac (cj 2 gas_events_fuel_extension) >> simp[] >> strip_tac >>
  Cases_on `exec_block fuel C bb s` >> gvs[] >>
  rename1 `exec_block fuel C bb s = OK u` >>
  Cases_on `u.vs_halted` >> gvs[] >>
  qspecl_then [`fuel`,`C`,`fn`,`u`,`SUC fuel`]
    mp_tac (cj 3 gas_events_fuel_extension) >> simp[] >> strip_tac >>
  Cases_on `run_blocks fuel C fn u` >> gvs[]
QED

Theorem stack_events_rest_fuel_mono:
  (frame_return fuel C fn s = SOME x ==> frame_return (SUC fuel) C fn s = SOME x) /\
  isPREFIX (stack_events_rest fuel C stk fn s)
           (stack_events_rest (SUC fuel) C stk fn s)
Proof
  conj_tac >- metis_tac[frame_return_fuel_stable] >>
  `!fn s. isPREFIX (frame_events_rest fuel C fn s)
    (frame_events_rest (SUC fuel) C fn s)` by
    (simp[frame_events_rest_def, IS_PREFIX_APPEND] >>
     metis_tac[gas_events_current_fuel_prefix, LESS_EQ_SUC_REFL]) >>
  qid_spec_tac `s` >> qid_spec_tac `fn` >>
  Induct_on `stk` >> simp[stack_events_rest_def] >>
  rpt gen_tac >>
  Cases_on `frame_return fuel C fn s` >> gvs[]
  >- (irule IS_PREFIX_TRANS >> qexists_tac `frame_events_rest (SUC fuel) C fn s` >> simp[]) >>
  rename1 `frame_return fuel C fn s = SOME x` >>
  drule frame_return_fuel_stable >> strip_tac >> gvs[] >>
  PairCases_on `x` >> gvs[] >>
  Cases_on `bind_outputs h.cf_inst.inst_outputs x0.iret_values
       (adopt_return_fmp x0 (merge_callee_state h.cf_state x1))` >>
  simp[]
QED

Theorem stack_events_nonterm[local]:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  step_inst fuel C i s = OK u /\ ~is_terminator i.inst_opcode ==>
  stack_events_rest fuel C stk fn s =
    gas_events_step fuel C fn.fn_name i s ++
    stack_events_rest fuel C stk fn (u with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >>
  drule_all frame_events_rest_step >> strip_tac >>
  drule_all venomInstProofsTheory.step_preserves_control_flow >> strip_tac >>
  `exec_block fuel C bb s =
    exec_block fuel C bb (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (CONV_TAC (LHS_CONV (REWR_CONV exec_block_def)) >> simp[]) >>
  `frame_return fuel C fn s =
    frame_return fuel C fn (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    simp[frame_return_def] >>
  Cases_on `stk` >> simp[stack_events_rest_def, APPEND_ASSOC]
QED

Theorem stack_events_head_prefix[local]:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i ==>
  isPREFIX (gas_events_step fuel C fn.fn_name i s)
    (stack_events_rest fuel C stk fn s)
Proof
  strip_tac >>
  `?rest. gas_events_block fuel C fn.fn_name bb s =
    gas_events_step fuel C fn.fn_name i s ++ rest` by
    (CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV gas_events_block_def)) >> simp[]) >>
  Cases_on `stk` >> simp[stack_events_rest_def, frame_events_rest_def] >>
  REWRITE_TAC[GSYM APPEND_ASSOC] >> simp[]
QED

Theorem stack_events_rest_unfold:
  (C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
   fn_entry_label fn = SOME lbl /\
   enters_block fn
     (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>) s1 ==>
   !fuel. stack_events_rest fuel C [] fn s1 =
          gas_events_blocks (SUC fuel) C fn
            (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                        vs_inst_idx := 0 |>)) /\
  (ALL_DISTINCT (fn_labels fn) /\
   active_inst fn i s /\ ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
   step_inst fuel0 C i s = OK s' ==>
   !fuel. stack_events_rest fuel C stk fn s =
          gas_events_step fuel C fn.fn_name i s ++
          stack_events_rest fuel C stk fn (s' with vs_inst_idx := SUC s.vs_inst_idx)) /\
  (ALL_DISTINCT (fn_labels fn) /\
   active_inst fn i s /\ is_terminator i.inst_opcode /\
   step_inst fuel0 C i s = OK s' /\ ~s'.vs_halted /\ enters_block fn s' s1 ==>
   !fuel. isPREFIX (stack_events_rest fuel C stk fn s1)
            (stack_events_rest (SUC fuel) C stk fn s)) /\
  (ALL_DISTINCT (fn_labels caller) /\
   active_inst caller invoke_inst s /\ invoke_inst.inst_opcode = INVOKE /\
   decode_invoke invoke_inst = SOME (nm, ops) /\
   lookup_function nm C.ctx_functions = SOME callee /\
   eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
   enters_block callee cs s1 ==>
   !fuel. isPREFIX
     (stack_events_rest fuel C
        (<| cf_fn := caller; cf_inst := invoke_inst; cf_state := s; cf_params := PG;
            cf_prov := G; cf_tvar := tn.t_var |> :: stk) callee s1)
     (stack_events_rest (SUC fuel) C stk caller s)) /\
  (ALL_DISTINCT (fn_labels fn) /\
   active_inst fn rinst s /\ step_inst fuel0 C rinst s = IntRet ret s_end /\
   bind_outputs f.cf_inst.inst_outputs ret.iret_values
     (adopt_return_fmp ret (merge_callee_state f.cf_state s_end)) = SOME s' ==>
   !fuel. stack_events_rest fuel C stk f.cf_fn
            (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) =
          stack_events_rest fuel C (f::stk) fn s)
Proof
  rpt conj_tac
  >- (strip_tac >> gen_tac >> simp[stack_events_rest_def] >>
      metis_tac[frame_entered_events_return])
  >- (strip_tac >> gen_tac >> drule_all active_inst_lookup_distinct >>
      strip_tac >> irule stack_events_nonterm >> simp[] >>
      metis_tac[step_inst_non_invoke])
  >- suspend "block"
  >- suspend "call"
  >> suspend "ret"
QED

Resume stack_events_rest_unfold[block]:
  strip_tac >> gen_tac >>
  drule_all active_inst_lookup_distinct >> strip_tac >>
  drule is_terminator_not_invoke >> strip_tac >>
  `step_inst (SUC fuel) C i s = OK s'` by metis_tac[step_inst_non_invoke] >>
  `exec_block (SUC fuel) C bb s = OK s'` by
    (CONV_TAC (LHS_CONV (REWR_CONV exec_block_def)) >> simp[]) >>
  `gas_events_block (SUC fuel) C fn.fn_name bb s = []` by
    (CONV_TAC (LHS_CONV (REWR_CONV gas_events_block_def)) >>
     simp[gas_events_step_def] >>
     Cases_on `i.inst_opcode = GAS` >> gvs[is_terminator_def]) >>
  drule frame_entered_events_return >> disch_then (qspecl_then [`fuel`,`C`] strip_assume_tac) >>
  `frame_events_rest (SUC fuel) C fn s = frame_events_rest fuel C fn s1` by
    simp[frame_events_rest_def] >>
  `frame_return (SUC fuel) C fn s = frame_return fuel C fn s1` by
    simp[frame_return_def] >>
  qpat_x_assum `frame_return fuel C fn s1 = _` kall_tac >>
  Cases_on `stk` >> simp[stack_events_rest_def] >>
  Cases_on `frame_return fuel C fn s1` >> simp[] >>
  rename1 `frame_return fuel C fn s1 = SOME result` >> PairCases_on `result` >> simp[] >>
  Cases_on `bind_outputs h.cf_inst.inst_outputs result0.iret_values
      (adopt_return_fmp result0 (merge_callee_state h.cf_state result1))` >>
  simp[stack_events_rest_fuel_mono]
QED

Resume stack_events_rest_unfold[call]:
  strip_tac >> gen_tac >>
  drule_all active_inst_lookup_distinct >> strip_tac >>
  drule frame_entered_events_return >>
  disch_then (qspecl_then [`fuel`,`C`] strip_assume_tac) >>
  `gas_events_step (SUC fuel) C caller.fn_name invoke_inst s =
    frame_events_rest fuel C callee s1` by simp[gas_events_step_def] >>
  `isPREFIX (gas_events_step (SUC fuel) C caller.fn_name invoke_inst s)
    (stack_events_rest (SUC fuel) C stk caller s)` by
    metis_tac[stack_events_head_prefix] >>
  Cases_on `run_blocks (SUC fuel) C callee cs` >>
  gvs[stack_events_rest_def] >>
  rename1 `run_blocks (SUC fuel) C callee cs = IntRet ret e` >>
  Cases_on `bind_outputs invoke_inst.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state s e))` >> gvs[] >>
  rename1 `bind_outputs _ _ _ = SOME u` >>
  `step_inst (SUC fuel) C invoke_inst s = OK u` by simp[Once step_inst_def] >>
  `~is_terminator invoke_inst.inst_opcode` by simp[is_terminator_def] >>
  `stack_events_rest (SUC fuel) C stk caller s =
    gas_events_step (SUC fuel) C caller.fn_name invoke_inst s ++
    stack_events_rest (SUC fuel) C stk caller
       (u with vs_inst_idx := SUC s.vs_inst_idx)` by metis_tac[stack_events_nonterm] >>
  simp[stack_events_rest_fuel_mono]
QED

Resume stack_events_rest_unfold[ret]:
  strip_tac >> gen_tac >>
  drule_all active_inst_lookup_distinct >> strip_tac >>
  drule step_inst_intret_not_invoke >> strip_tac >>
  `step_inst fuel C rinst s = IntRet ret s_end` by metis_tac[step_inst_non_invoke] >>
  `rinst.inst_opcode <> GAS` by
    (fs[step_inst_non_invoke] >> drule step_inst_base_intret_opcodes >>
     Cases_on `rinst.inst_opcode = GAS` >> gvs[]) >>
  `exec_block fuel C bb s = IntRet ret s_end` by
    (CONV_TAC (LHS_CONV (REWR_CONV exec_block_def)) >> simp[]) >>
  `gas_events_block fuel C fn.fn_name bb s = []` by
    (CONV_TAC (LHS_CONV (REWR_CONV gas_events_block_def)) >>
     simp[gas_events_step_def]) >>
  simp[stack_events_rest_def, frame_return_def, frame_events_rest_def]
QED

Finalise stack_events_rest_unfold

Theorem gas_event_pad_deleted_prefix[local]:
  !es rs rs' rest. EVERY del es ==>
    (gas_event_pad del (es ++ rest) rs rs' <=>
     gas_event_pad del rest (DROP (LENGTH es) rs) rs')
Proof
  Induct >> simp[] >> gen_tac >>
  simp[gas_event_pad_def] >> rpt strip_tac >> simp[DROP_DROP_T,ADD1]
QED

Theorem gas_event_pad_extend_kept[local]:
  EVERY del (TAKE n es) /\ LENGTH pad = n /\
  (n < LENGTH es ==> ~(del (EL n es)) /\
     gas_event_pad del (DROP (SUC n) es) tail rs) ==>
  gas_event_pad del es (pad ++ r::tail) (r::rs)
Proof
  strip_tac >>
  `es = TAKE n es ++ DROP n es` by simp[] >>
  pop_assum (fn th => CONV_TAC (RATOR_CONV (RATOR_CONV (RAND_CONV (REWR_CONV th))))) >>
  simp[gas_event_pad_deleted_prefix] >>
  Cases_on `n < LENGTH es`
  >- (`LENGTH (TAKE n es) = n` by simp[LENGTH_TAKE_EQ] >>
      simp[] >> drule DROP_CONS_EL >> strip_tac >>
      `DROP n (pad ++ r::tail) = r::tail` by
        (qpat_x_assum `LENGTH pad = n` (SUBST1_TAC o SYM) >> MATCH_ACCEPT_TAC DROP_LENGTH_APPEND) >>
      asm_rewrite_tac[gas_event_pad_def] >> fs[gas_prefix_def]) >>
  `DROP n es = []` by simp[DROP_EQ_NIL] >> simp[gas_event_pad_def]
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

Theorem keep_padding_tail:
  !rs pre. ?tail. !fuel.
    gas_event_pad del
      (DROP (LENGTH pre)
        (gas_events_blocks fuel C fn (s with vs_gas_readings := pre ++ tail)))
      tail rs
Proof
  Induct_on `rs`
  >- (gen_tac >> qexists_tac `[]` >> simp[gas_event_pad_empty_readings]) >>
  rpt gen_tac >>
  qabbrev_tac `E = \fuel. gas_events_blocks fuel C fn (s with vs_gas_readings := pre)` >>
  Cases_on `?m fuel. LENGTH pre <= m /\ m < LENGTH (E fuel) /\
                       ~(del (EL m (E fuel)))`
  >- (`?m fuel. LENGTH pre <= m /\ m < LENGTH (E fuel) /\
                ~(del (EL m (E fuel))) /\
                (!j f. LENGTH pre <= j /\ j < m /\ j < LENGTH (E f) ==>
                   del (EL j (E f)))` by
        (qabbrev_tac `P = \m. ?f. LENGTH pre <= m /\ m < LENGTH (E f) /\
                                ~(del (EL m (E f)))` >>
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
      `gas_event_pad del (DROP (SUC m) es) tail rs` by
        (qpat_assum `!fuel. gas_event_pad del _ tail rs` (qspec_then `fuel` mp_tac) >>
         qpat_assum `LENGTH (pre ++ pad ++ [h]) = SUC m`
           (fn th => PURE_REWRITE_TAC [th]) >>
         qpat_assum `Abbrev (es = _)`
           (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
         PURE_REWRITE_TAC [GSYM APPEND_ASSOC,APPEND] >> simp[]) >>
      qpat_assum `Abbrev (es = _)`
        (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
      irule gas_event_pad_extend_kept >>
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
  `EVERY del (DROP (LENGTH pre) (E fuel))` by
    (simp[EVERY_EL,EL_DROP] >> rpt strip_tac >>
     `LENGTH pre <= n + LENGTH pre /\ n + LENGTH pre < LENGTH (E fuel)` by decide_tac >>
     metis_tac[]) >>
  `gas_event_pad del (DROP (LENGTH pre) (E fuel)) [] (h::rs)` by
    (qspecl_then [`DROP (LENGTH pre) (E fuel)`,`[]:(256 word) list`,
                     `h::rs`,`[]:(string # num) list`] mp_tac gas_event_pad_deleted_prefix >>
     simp[gas_event_pad_def]) >>
  fs[Abbr `E`]
QED

Theorem keep_padding_exists:
  !vs'. ?vs. (^entry_pad) del C vs vs'
Proof
  simp_tac std_ss [BETA_THM] >> gen_tac >>
  Cases_on `C.ctx_entry`
  >- (qexists_tac `vs'` >> simp[gas_variant_refl]) >>
  rename1 `C.ctx_entry = SOME name` >>
  Cases_on `lookup_function name C.ctx_functions`
  >- (qexists_tac `vs'` >> simp[gas_variant_refl]) >>
  rename1 `lookup_function name C.ctx_functions = SOME fn` >>
  Cases_on `fn_entry_label fn`
  >- (qexists_tac `vs'` >> simp[gas_variant_refl]) >>
  rename1 `fn_entry_label fn = SOME lbl` >>
  mp_tac (Q.SPECL [`vs'.vs_gas_readings`,`[]:(256 word) list`]
    (Q.INST [`fn` |-> `fn`,`s` |-> `vs' with <|vs_prev_bb := NONE;
                              vs_current_bb := lbl; vs_inst_idx := 0|>`]
      keep_padding_tail)) >>
  simp[] >> disch_then (qx_choose_then `rs` assume_tac) >>
  qexists_tac `vs' with vs_gas_readings := rs` >>
  simp[gas_variant_def] >>
  `(vs' with <|vs_gas_readings := rs; vs_prev_bb := NONE;
                   vs_current_bb := lbl; vs_inst_idx := 0|>) =
   (vs' with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0;
                   vs_gas_readings := rs|>)` by simp[venom_state_component_equality] >>
  metis_tac[]
QED

Definition keep_replay_def:
  keep_replay vs vs' n s t <=>
    t.vs_gas_readings =
      DROP (LENGTH vs'.vs_gas_readings - LENGTH t.vs_gas_readings)
        vs'.vs_gas_readings /\
    s.vs_gas_readings =
      DROP (LENGTH vs'.vs_gas_readings - LENGTH t.vs_gas_readings + n)
        vs.vs_gas_readings
End
val stack_pad = ``\del C stk fn s t.
  !fuel. gas_event_pad del (stack_events_rest fuel C stk fn s)
    s.vs_gas_readings t.vs_gas_readings``;
Definition ru_keep_pair_def:
  ru_keep_pair del vs vs' C Ck stk PG G tn fn i s stk' PG' G' tn' fn' j t <=>
    keep2_pair Ck keep_paired stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
    (?n. keep_replay vs vs' n s t) /\
    (^stack_pad) del C stk fn s t
End
Theorem ru_ordinary_pad[local]:
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  lookup_function fn.fn_name Ck.ctx_functions = SOME fn' /\ wf_function fn /\
  MEM i (fn_insts fn) /\ MEM i (fn_insts fn') /\ i.inst_opcode <> INVOKE /\
  gas_event_pad (^removed_event) (gas_events_step fuel C fn.fn_name i s ++ tail) rs rt ==>
  (i.inst_opcode = GAS ==>
    (case rs of [] => 0w | r::_ => r) = (case rt of [] => 0w | r::_ => r)) /\
  gas_event_pad (^removed_event) tail (DROP (if i.inst_opcode = GAS then 1 else 0) rs)
                    (DROP (if i.inst_opcode = GAS then 1 else 0) rt)
Proof
  strip_tac >>
  Cases_on `i.inst_opcode = GAS`
  >- (`~(^removed_event (fn.fn_name,i.inst_id))` by
        (mp_tac (Q.INST [`fuel` |-> `fuel`, `s` |-> `s`] ru_keep_event_retained) >>
         impl_tac >- metis_tac[] >>
         PURE_REWRITE_TAC [gas_events_step_def] >>
         asm_rewrite_tac[EVERY_DEF] >> simp_tac std_ss []) >>
      qpat_x_assum `gas_event_pad _ (_ ++ _) _ _` mp_tac >>
      asm_rewrite_tac[gas_events_step_def,APPEND,gas_event_pad_def] >>
      Cases_on `rs` >> Cases_on `rt` >> PURE_REWRITE_TAC [ONE,gas_prefix_suc,gas_prefix_zero] >> simp[]) >>
  qpat_x_assum `gas_event_pad _ (_ ++ _) _ _` mp_tac >>
  asm_rewrite_tac[gas_events_step_def,APPEND,DROP]
QED

Theorem keep_rest_gas_head:
  o1_ctx_shape_at ShapeO2 C /\
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  active_inst fn i s /\ i.inst_opcode = GAS /\ ~keep_deleted Ck fn i /\
  (^stack_pad) (^removed_event) C stk fn s t ==>
  (case s.vs_gas_readings of [] => 0w | r::_ => r) =
  (case t.vs_gas_readings of [] => 0w | r::_ => r)
Proof
  simp_tac std_ss [BETA_THM] >>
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
  `~(^removed_event (fn.fn_name,i.inst_id))` by
    (simp_tac bool_ss [BETA_THM,pairTheory.FST,pairTheory.SND] >> strip_tac >>
     `MEM i (fn_insts fn)` by (fs[active_inst_def] >> metis_tac[MEM_fn_insts,EL_MEM]) >>
     fs[] >> metis_tac[ao_fn_inst_id_injective,wf_function_def]) >>
  qpat_assum `!fuel. ?es. _` (qspec_then `0` strip_assume_tac) >>
  qpat_assum `!k. gas_event_pad _ (stack_events_rest k C stk fn s) _ _`
    (qspec_then `0` mp_tac) >>
  pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
  asm_rewrite_tac[gas_event_pad_def] >>
  Cases_on `s.vs_gas_readings` >> Cases_on `t.vs_gas_readings` >>
  PURE_REWRITE_TAC [ONE,gas_prefix_suc,gas_prefix_zero] >> simp[]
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
  step_inst fuel0 C i s = OK u /\ (^stack_pad) (^removed_event) C stk fn s t ==>
  (^stack_pad) (^removed_event) C stk fn (u with vs_inst_idx := SUC s.vs_inst_idx) t
Proof
  simp_tac std_ss [BETA_THM] >>
  strip_tac >>
  `MEM i (fn_insts fn)` by (fs[active_inst_def] >> metis_tac[MEM_fn_insts,EL_MEM]) >>
  `~MEM i (fn_insts fn')` by fs[keep_deleted_def] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all (cj 2 stack_events_rest_unfold) >> strip_tac >>
  `u.vs_gas_readings = DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings` by
    metis_tac[ru_step_readings] >>
  simp_tac std_ss [BETA_THM] >> gen_tac >>
  qpat_assum `!k. gas_event_pad _ (stack_events_rest k C stk fn s) _ _` (qspec_then `fuel` mp_tac) >>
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

(* The source event prefix of a pair, rooted at the entry: s has read the first
   m entry events of C, t one reading for each kept one, and the events ahead
   of s come right after those m.  Without the last conjunct this is
   event_replay (o2CutFilterScratch). *)
val entry_prefix = ``\del C vs vs' stk fn s t.
  ?name fn0 lbl fuel m.
    C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn0 /\
    fn_entry_label fn0 = SOME lbl /\
    m <= LENGTH (gas_events_blocks fuel C fn0
      (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)) /\
    s.vs_gas_readings = DROP m vs.vs_gas_readings /\
    t.vs_gas_readings =
      DROP (LENGTH (FILTER (\e:string # num. ~del e)
        (TAKE m (gas_events_blocks fuel C fn0
          (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)))))
        vs'.vs_gas_readings /\
    !fuel1. ?fuel2.
      isPREFIX
        (TAKE m (gas_events_blocks fuel C fn0
           (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)) ++
         stack_events_rest fuel1 C stk fn s)
        (gas_events_blocks fuel2 C fn0
          (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>))``;

val keep_back = ``\stk' PG' G' tn' fn' j t.
  pullback_at F (\G tn fn i s. ~decode_stop G tn fn s) vs C
    (\stk PG G tn fn i s stk' PG' G' tn' fn' j t.
       (ru_keep_pair (^removed_event) vs vs' C Ck stk PG G tn fn i s
          stk' PG' G' tn' fn' j t /\
        (^entry_prefix) (^removed_event) C vs vs' stk fn s t) /\
       ~decode_stop G tn fn s)
    stk' PG' G' tn' fn' j t \/
  decode_stop G' tn' fn' t /\
  ?stk PG G tn fn i s.
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C
      stk PG G tn fn i s /\
    alloc_bound_ok s t /\ (^entry_prefix) (^removed_event) C vs vs' stk fn s t``;

val dest_keep_back =
  qpat_x_assum `(^keep_back) _ _ _ _ _ _ _`
    (DISJ_CASES_THEN2
      (qx_choosel_then [`stk`,`PG`,`G`,`tn`,`func`,`i`,`s`]
        (map_every ASSUME_TAC o CONJUNCTS) o
       CONV_RULE (REDEPTH_CONV BETA_CONV) o REWRITE_RULE [pullback_at_def])
      (fn th => ASSUME_TAC (CONJUNCT1 th) >> fs[]) o
     CONV_RULE (REDEPTH_CONV BETA_CONV));

Theorem ru_entry_prefix_extend[local]:
  (^entry_prefix) del C vs vs' stk fn s t /\
  u.vs_gas_readings = DROP (LENGTH es) s.vs_gas_readings /\
  v.vs_gas_readings = DROP (LENGTH (FILTER (\e. ~del e) es)) t.vs_gas_readings /\
  (!fuel. ?fuel'. isPREFIX (es ++ stack_events_rest fuel C stk' fn' u)
                            (stack_events_rest fuel' C stk fn s)) ==>
  (^entry_prefix) del C vs vs' stk' fn' u v
Proof
  simp_tac std_ss [BETA_THM] >> strip_tac >>
  qabbrev_tac `root = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  qabbrev_tac `pre = TAKE m (gas_events_blocks fuel C fn0 root)` >>
  `LENGTH pre = m` by simp[Abbr`pre`,LENGTH_TAKE] >>
  `!f. ?k. isPREFIX (pre ++ es ++ stack_events_rest f C stk' fn' u)
                     (gas_events_blocks k C fn0 root)` by
    (gen_tac >> qpat_assum `!f. ?k. isPREFIX (es ++ _) _` (qspec_then `f` strip_assume_tac) >>
     rename1 `isPREFIX (es ++ _) (stack_events_rest f' C stk fn s)` >>
     qpat_assum `!f. ?k. isPREFIX (pre ++ _) _` (qspec_then `f'` strip_assume_tac) >>
     fs[IS_PREFIX_APPEND] >> metis_tac[APPEND_ASSOC]) >>
  `?k extra. gas_events_blocks k C fn0 root = (pre ++ es) ++ extra` by
    (qpat_assum `!f. ?k. isPREFIX (pre ++ es ++ _) _` (qspec_then `0` strip_assume_tac) >>
     fs[IS_PREFIX_APPEND] >> metis_tac[APPEND_ASSOC]) >>
  qexistsl_tac [`name`,`fn0`,`lbl`,`k`,`LENGTH (pre ++ es)`] >>
  qpat_assum `gas_events_blocks k C fn0 root = _`
    (fn th => PURE_REWRITE_TAC [GSYM APPEND_ASSOC,th,TAKE_LENGTH_APPEND]) >>
  fs[LENGTH_APPEND,FILTER_APPEND,DROP_DROP_T] >>
  `TAKE (m + LENGTH es) (pre ++ es ++ extra) = pre ++ es` by
    metis_tac[TAKE_LENGTH_APPEND,LENGTH_APPEND,APPEND_ASSOC] >>
  simp[FILTER_APPEND,arithmeticTheory.ADD_COMM] >> metis_tac[]
QED

Theorem ru_entry_prefix_silent[local]:
  (^entry_prefix) del C vs vs' stk fn s t /\
  u.vs_gas_readings = s.vs_gas_readings /\ v.vs_gas_readings = t.vs_gas_readings /\
  (!fuel. ?fuel'. isPREFIX (stack_events_rest fuel C stk' fn' u)
                            (stack_events_rest fuel' C stk fn s)) ==>
  (^entry_prefix) del C vs vs' stk' fn' u v
Proof
  strip_tac >>
  match_mp_tac (Q.INST [`es` |-> `[]:(string # num) list`,`stk` |-> `stk`,`fn` |-> `fn`,
    `s` |-> `s`,`t` |-> `t`] ru_entry_prefix_extend) >> simp[]
QED

Theorem ru_pullback_advance[local]:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  ctx_labels_bound C vs.vs_labels ==>
  !n stk PG G tn fn i s stk' PG' G' tn' fn' j t bb k.
    n = k - s.vs_inst_idx /\
    (^entry_prefix) (^removed_event) C vs vs' stk fn s t /\
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C stk PG G tn fn i s /\
    active_inst fn i s /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    s.vs_inst_idx <= k /\ k < LENGTH bb.bb_instructions /\
    keep_paired (EL k bb.bb_instructions) j /\
    (!p. s.vs_inst_idx <= p /\ p < k ==> keep_deleted Ck fn (EL p bb.bb_instructions)) /\
    keep2_frames_agree Ck keep_paired stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
    (?m. keep_replay vs vs' m s t) /\ (^stack_pad) (^removed_event) C stk fn s t ==>
    (^keep_back) stk' PG' G' tn' fn' j t
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  strip_tac >> completeInduct_on `n` >> rpt gen_tac >>
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `active_inst fn' j t /\ keep2_state_agrees fn fn' s t /\
    lookup_function fn.fn_name Ck.ctx_functions = SOME fn'` by fs[keep2_frames_agree_def] >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  drule frame_reachable_functions_member >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ ctx_wf C` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM,lookup_block_label] >>
  `EL s.vs_inst_idx bb.bb_instructions = i` by
    (fs[active_inst_def] >> `bb' = bb` by metis_tac[venomExecProofsTheory.same_label_same_block] >> gvs[]) >>
  Cases_on `decode_stop G tn fn s`
  >- (PURE_REWRITE_TAC [BETA_THM,pullback_at_def] >> DISJ2_TAC >>
      conj_tac
      >- (mp_tac (Q.INST [`vs` |-> `vs`,`C` |-> `C`,`Ck` |-> `Ck`] ru_stop_transfer_shape) >>
          impl_tac >- asm_rewrite_tac[] >> PURE_REWRITE_TAC [stop_transfer_prefix_def] >>
          disch_then (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,
            `stk'`,`PG'`,`G'`,`tn'`,`fn'`,`j`,`t`,`bb`,`k`] mp_tac) >>
          simp[]) >>
      qexistsl_tac [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] >>
      RULE_ASSUM_TAC BETA_RULE >> rpt conj_tac
      >- first_assum ACCEPT_TAC >- metis_tac[keep2_alloc_bound_ok]
      >> fs[] >> metis_tac[]) >>
  Cases_on `s.vs_inst_idx = k`
  >- (PURE_REWRITE_TAC [BETA_THM,pullback_at_def] >> DISJ1_TAC >>
      qexistsl_tac [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] >>
      RULE_ASSUM_TAC BETA_RULE >> fs[ru_keep_pair_def,keep2_pair_def] >> metis_tac[]) >>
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
  `frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C stk PG
    (step_prov PG G i s1) (step_taint i s s1 tn) fn i2 u` by
    (simp[Abbr`u`] >>
     irule (SRULE [mode_step_taint_false] (Q.SPEC `F` frame_reachable_while_next)) >>
     metis_tac[]) >>
  `keep2_frames_agree Ck keep_paired stk PG (step_prov PG G i s1)
    (step_taint i s s1 tn) fn i2 u stk' PG' G' tn' fn' j t` by
    metis_tac[Abbr`u`] >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (irule lookup_function_self >> fs[ctx_wf_def,ctx_distinct_fn_names_def,ctx_fn_names_def]) >>
  `(^stack_pad) (^removed_event) C stk fn u t` by
    (simp[Abbr`u`] >> irule (SIMP_RULE (srw_ss()) [] ru_rest_deleted) >> metis_tac[]) >>
  qpat_x_assum `?m. keep_replay vs vs' m s t` (qx_choose_then `m` ASSUME_TAC) >>
  `?m. keep_replay vs vs' m u t` by
    (irule ru_replay_drop >> qexistsl_tac [`if i.inst_opcode = GAS then 1 else 0`,`0`,`m`,`s`,`t`] >>
     simp[Abbr`u`] >> irule ru_step_readings >> metis_tac[]) >>
  `(^entry_prefix) (^removed_event) C vs vs' stk fn u t` by
    (match_mp_tac (Q.INST [`es` |-> `gas_events_step 0 C fn.fn_name i s`,`stk` |-> `stk`,
         `fn` |-> `fn`,`s` |-> `s`,`t` |-> `t`] ru_entry_prefix_extend) >>
     CONV_TAC (REDEPTH_CONV BETA_CONV) >> RULE_ASSUM_TAC BETA_RULE >>
     conj_tac >- first_assum ACCEPT_TAC >>
     `FILTER (\e. ~(^removed_event e)) (gas_events_step 0 C fn.fn_name i s) = []` by
       metis_tac[BETA_RULE ru_keep_event_deleted] >>
     qpat_assum `FILTER _ _ = []` (SUBST1_TAC o BETA_RULE) >>
     qpat_assum `!fuel. step_inst fuel C i s = OK s1` (qspec_then `0` ASSUME_TAC) >>
     drule_all_then ASSUME_TAC ru_step_readings >>
     `LENGTH (gas_events_step 0 C fn.fn_name i s) = if i.inst_opcode = GAS then 1 else 0` by
       (Cases_on `i.inst_opcode = GAS` >> simp[gas_events_step_def]) >>
     simp[Abbr`u`] >> gen_tac >> rename1 `stack_events_rest rest_fuel C stk fn _` >>
     qexists_tac `rest_fuel` >>
     `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
     `stack_events_rest rest_fuel C stk fn s =
       gas_events_step rest_fuel C fn.fn_name i s ++
       stack_events_rest rest_fuel C stk fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)` by
       metis_tac[cj 2 stack_events_rest_unfold] >>
     Cases_on `i.inst_opcode = GAS` >> simp[gas_events_step_def]) >>
  qpat_x_assum `!m. m < n ==> _` (qspec_then `k - u.vs_inst_idx` mp_tac) >>
  impl_tac >- (simp[Abbr`u`] >> decide_tac) >>
  disch_then (qspecl_then [`stk`,`PG`,`step_prov PG G i s1`,`step_taint i s s1 tn`,
    `fn`,`i2`,`u`,`stk'`,`PG'`,`G'`,`tn'`,`fn'`,`j`,`t`,`bb`,`k`] mp_tac) >>
  impl_tac >-
    (CONV_TAC (REDEPTH_CONV BETA_CONV) >> RULE_ASSUM_TAC BETA_RULE >> rpt conj_tac
      >- REFL_TAC >- first_assum (ACCEPT_TAC o CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
     fs[Abbr`u`] >> metis_tac[LESS_EQ_TRANS,LESS_EQ_SUC_REFL]) >>
  simp[]
QED

Theorem ru_pullback_suffix[local]:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  ctx_labels_bound C vs.vs_labels /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C stk PG G tn fn i s /\
  active_inst fn i s /\ keep2_frames_agree Ck keep_paired stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
  (?m. keep_replay vs vs' m s t) /\ (^stack_pad) (^removed_event) C stk fn s t /\
  (^entry_prefix) (^removed_event) C vs vs' stk fn s t /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  (?rest. FILTER ^kept (DROP s.vs_inst_idx bb.bb_instructions) = j::rest) ==>
  (^keep_back) stk' PG' G' tn' fn' j t
Proof
  CONV_TAC (REDEPTH_CONV BETA_CONV) >>
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  qpat_x_assum `?rest. FILTER _ _ = _` strip_assume_tac >>
  drule (BETA_RULE (Q.INST [`P` |-> `^kept`] filter_head_position)) >> strip_tac >>
  `keep_paired (EL k bb.bb_instructions) j` by simp[keep_paired_def] >>
  `!p. s.vs_inst_idx <= p /\ p < k ==> keep_deleted Ck fn (EL p bb.bb_instructions)` by
    (fs[keep_deleted_def,keep2_frames_agree_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`C` |-> `C`,`Ck` |-> `Ck`,`vs` |-> `vs`,`vs'` |-> `vs'`] ru_pullback_advance) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspecl_then [`k-s.vs_inst_idx`,`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,
    `stk'`,`PG'`,`G'`,`tn'`,`fn'`,`j`,`t`,`bb`,`k`] mp_tac) >>
  CONV_TAC (REDEPTH_CONV BETA_CONV) >>
  impl_tac >- (rpt conj_tac >- REFL_TAC >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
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
  (^stack_pad) (^removed_event) C stk fn s t ==>
  (^stack_pad) (^removed_event) C stk fn (u with vs_inst_idx := SUC s.vs_inst_idx)
    (v with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  simp_tac std_ss [BETA_THM] >>
  strip_tac >>
  `MEM i (fn_insts fn)` by (fs[active_inst_def] >> metis_tac[MEM_fn_insts,EL_MEM]) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all (cj 2 stack_events_rest_unfold) >> strip_tac >>
  `u.vs_gas_readings = DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings /\
    v.vs_gas_readings = DROP (if i.inst_opcode = GAS then 1 else 0) t.vs_gas_readings` by
    metis_tac[ru_step_readings] >>
  simp_tac std_ss [BETA_THM] >> gen_tac >>
  qpat_assum `!k. gas_event_pad _ (stack_events_rest k C stk fn s) _ _` (qspec_then `fuel` mp_tac) >>
  qpat_assum `!stk fuel. stack_events_rest fuel C stk fn s = _`
    (qspecl_then [`stk`,`fuel`] (fn th => PURE_REWRITE_TAC [th])) >>
  strip_tac >> simp[] >> metis_tac[BETA_RULE ru_ordinary_pad]
QED

Theorem ru_pullback_next[local]:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  ctx_labels_bound C vs.vs_labels /\
  (^keep_back) stk' PG' G' tn' fn' j t /\
  active_inst fn' j t /\ ~decode_stop G' tn' fn' t /\
  ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel Ck j t = OK t1 /\
  active_inst fn' j2 (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^keep_back) stk' PG' (step_prov PG' G' j t1)
    (step_taint j t t1 tn') fn' j2 (t1 with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  dest_keep_back >>
  `frame_reachable F vs C stk PG G tn func i s` by metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  drule frame_reachable_functions_member >> strip_tac >>
  `ctx_wf C /\ wf_function func /\ fn_inst_wf func /\ wf_ssa func` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `active_inst func i s` by metis_tac[scfg_frame_reachable_active] >>
  `keep2_pair Ck keep_paired stk PG G tn func i s stk' PG' G' tn' fn' j t /\
    (?m. keep_replay vs vs' m s t) /\ (^stack_pad) (^removed_event) C stk func s t` by (fs[ru_keep_pair_def] >> metis_tac[]) >>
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
  qpat_x_assum `j.inst_opcode <> INVOKE ==> !fuel. _`
    (fn th => qpat_assum `j.inst_opcode <> INVOKE`
      (qspec_then `fuel` strip_assume_tac o MATCH_MP th)) >>
  `?s1. step_inst fuel C i s = OK s1` by
    (qpat_x_assum `keep2_result_rel func fn' _ _` mp_tac >>
     qpat_assum `step_inst fuel Ck j t = OK t1` (fn th => PURE_REWRITE_TAC [th]) >>
     Cases_on `step_inst fuel C i s` >> simp[keep2_result_rel_def]) >>
  qpat_x_assum `j = i` kall_tac >>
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
  `frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C stk PG
    (step_prov PG G i s1) (step_taint i s s1 tn) func i2 s2` by
    (simp_tac bool_ss [Abbr`s2`] >>
     irule (SRULE [mode_step_taint_false] (Q.SPEC `F` frame_reachable_while_next)) >>
     metis_tac[Abbr`s2`]) >>
  `(^stack_pad) (^removed_event) C stk func s2 t2` by
    (simp_tac bool_ss [Abbr`s2`,Abbr`t2`] >> irule (BETA_RULE ru_rest_kept) >> metis_tac[]) >>
  `?m. keep_replay vs vs' m s2 t2` by
    (irule ru_replay_drop >>
     qexistsl_tac [`if i.inst_opcode = GAS then 1 else 0`,`if i.inst_opcode = GAS then 1 else 0`,`m`,`s`,`t`] >>
     simp_tac (srw_ss()) [Abbr`s2`,Abbr`t2`] >> metis_tac[ru_step_readings]) >>
  `(^entry_prefix) (^removed_event) C vs vs' stk func s2 t2` by
    (match_mp_tac (Q.INST [`es` |-> `gas_events_step fuel C func.fn_name i s`,
         `stk` |-> `stk`,`fn` |-> `func`,`s` |-> `s`,`t` |-> `t`] ru_entry_prefix_extend) >>
     CONV_TAC (REDEPTH_CONV BETA_CONV) >> conj_tac >- first_assum ACCEPT_TAC >>
     `FILTER (\e. ~(^removed_event e)) (gas_events_step fuel C func.fn_name i s) =
       gas_events_step fuel C func.fn_name i s` by
       (CONV_TAC (REDEPTH_CONV BETA_CONV) >>
        REWRITE_TAC [FILTER_EQ_ID] >>
        metis_tac[BETA_RULE ru_keep_event_retained,contextActiveInstPropsTheory.active_inst_mem_fn_insts]) >>
     qpat_assum `FILTER _ (gas_events_step fuel C func.fn_name i s) = _`
       (SUBST1_TAC o CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
     `s1.vs_gas_readings = DROP (if i.inst_opcode = GAS then 1 else 0) s.vs_gas_readings /\
      t1.vs_gas_readings = DROP (if i.inst_opcode = GAS then 1 else 0) t.vs_gas_readings` by
       metis_tac[ru_step_readings] >>
     `LENGTH (gas_events_step fuel C func.fn_name i s) = if i.inst_opcode = GAS then 1 else 0` by
       (Cases_on `i.inst_opcode = GAS`
        >- simp_tac (srw_ss()) [gas_events_step_def,ASSUME ``i.inst_opcode <> INVOKE``,
          ASSUME ``i.inst_opcode = GAS``] >>
        simp_tac (srw_ss()) [gas_events_step_def,ASSUME ``i.inst_opcode <> INVOKE``,
          ASSUME ``i.inst_opcode <> GAS``]) >>
     asm_simp_tac (srw_ss()) [Abbr`s2`,Abbr`t2`] >> gen_tac >>
     rename1 `stack_events_rest rest_fuel C stk func _` >> qexists_tac `rest_fuel` >>
     `ALL_DISTINCT (fn_labels func)` by fs[wf_function_def] >>
     `stack_events_rest rest_fuel C stk func s =
       gas_events_step rest_fuel C func.fn_name i s ++
       stack_events_rest rest_fuel C stk func (s1 with vs_inst_idx := SUC s.vs_inst_idx)` by
       metis_tac[cj 2 stack_events_rest_unfold] >>
     `gas_events_step fuel C func.fn_name i s = gas_events_step rest_fuel C func.fn_name i s` by
       (simp_tac bool_ss [gas_events_step_def, ASSUME ``i.inst_opcode <> INVOKE``]) >>
     metis_tac[IS_PREFIX_REFL]) >>
  mp_tac (Q.INST [`fn` |-> `func`,`i` |-> `i2`,`s` |-> `s2`,`t` |-> `t2`,
    `bb` |-> `bb''`,`j` |-> `j2`,`G` |-> `step_prov PG G i s1`,
    `tn` |-> `step_taint i s s1 tn`,`G'` |-> `step_prov PG' G' j t1`,
    `tn'` |-> `step_taint j t t1 tn'`] ru_pullback_suffix) >>
  CONV_TAC (REDEPTH_CONV BETA_CONV) >>
  impl_tac >- (RULE_ASSUM_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
    rpt conj_tac >> fs[Abbr`s2`] >> metis_tac[]) >>
  simp[Abbr`t2`]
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
  ctx_labels_bound C vs.vs_labels /\ (^entry_pad) (^removed_event) C vs vs' /\
  Ck.ctx_entry = SOME name /\ lookup_function name Ck.ctx_functions = SOME fn' /\
  fn_entry_label fn' = SOME lbl /\
  enters_block fn' (vs' with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) t /\
  active_inst fn' j t ==>
  (^keep_back) [] [] FEMPTY entry_taint fn' j t
Proof
  simp_tac std_ss [BETA_THM] >>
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
  `gas_variant vs vs'` by fs[] >>
  `keep2_state_agrees fn fn' z z'` by
    (simp_tac (srw_ss()) [keep2_state_agrees_def,execution_frame_def,Abbr`z`,Abbr`z'`] >>
     qpat_assum `gas_variant vs vs'` (fn th => PURE_ONCE_REWRITE_TAC [REWRITE_RULE [gas_variant_def] th]) >> simp_tac (srw_ss()) []) >>
  `keep2_ghosts fn fn' FEMPTY entry_taint FEMPTY entry_taint` by
    simp[keep2_ghosts_def,entry_taint_def,op_taint_def] >>
  mp_tac (Q.INST [`s` |-> `z`,`t` |-> `z'`,`t1` |-> `t`,`j` |-> `j`,
    `G` |-> `FEMPTY`,`G'` |-> `FEMPTY`,`tn` |-> `entry_taint`,`tn'` |-> `entry_taint`] ru_entry_pair) >>
  impl_tac >- (rpt conj_tac >> simp[Abbr`z`,Abbr`z'`,keep2_ghosts_def,entry_taint_def,op_taint_def] >> metis_tac[Abbr`z`,Abbr`z'`]) >> strip_tac >>
  `frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C
    [] [] FEMPTY entry_taint fn i s1` by
    (irule frame_reachable_while_entry >> metis_tac[Abbr`z`]) >>
  `fn' = fn with fn_blocks := fn'.fn_blocks` by metis_tac[ru_function_blocks] >>
  `s1.vs_gas_readings = vs.vs_gas_readings /\ t.vs_gas_readings = vs'.vs_gas_readings` by
    fs[Abbr`z`,Abbr`z'`] >>
  `!fuel. stack_events_rest fuel C [] fn s1 = gas_events_blocks (SUC fuel) C fn z` by
    (mp_tac (Q.INST [`C` |-> `C`,`fn` |-> `fn`,`vs` |-> `vs`,`lbl` |-> `lbl`,
       `name` |-> `name`,`s1` |-> `s1`] (cj 1 stack_events_rest_unfold)) >>
     metis_tac[Abbr`z`]) >>
  `(^entry_prefix) (^removed_event) C vs vs' [] fn s1 t` by
    (simp_tac std_ss [BETA_THM] >>
     qexistsl_tac [`name`,`fn`,`lbl`,`0`,`0`] >> simp[] >> metis_tac[Abbr`z`,IS_PREFIX_REFL]) >>
  `keep_replay vs vs' 0 s1 t` by simp[keep_replay_def] >>
  `(^stack_pad) (^removed_event) C [] fn s1 t` by
    (simp_tac std_ss [BETA_THM] >> fs[Abbr`z`] >> metis_tac[]) >>
  mp_tac (BETA_RULE (Q.INST [`stk` |-> `[]`, `PG` |-> `[]`,
    `G` |-> `FEMPTY`, `tn` |-> `entry_taint`, `fn` |-> `fn`, `i` |-> `i`,
    `s` |-> `s1`, `bb` |-> `bb`, `stk'` |-> `[]`, `PG'` |-> `[]`,
    `G'` |-> `FEMPTY`, `tn'` |-> `entry_taint`] ru_pullback_suffix)) >>
  impl_tac >-
    (RULE_ASSUM_TAC BETA_RULE >> rpt conj_tac >>
     fs[keep2_frames_agree_def,lookup_function_ru_context,keep2_ghosts_def,entry_taint_def,op_taint_def] >>
     metis_tac[]) >>
  simp[]
QED

Theorem ru_pullback_block[local]:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  ctx_labels_bound C vs.vs_labels /\
  (^keep_back) stk' PG' G' tn' fn' j t /\
  active_inst fn' j t /\ ~decode_stop G' tn' fn' t /\
  is_terminator j.inst_opcode /\ step_inst fuel Ck j t = OK t0 /\
  ~t0.vs_halted /\ enters_block fn' t0 t1 /\ active_inst fn' j2 t1 ==>
  (^keep_back) stk' PG' (entry_prov fn' t0 G')
    (entry_taint_vars fn' t0 tn') fn' j2 t1
Proof
  strip_tac >>
  dest_keep_back >>
  `frame_reachable F vs C stk PG G tn func i s` by metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  drule frame_reachable_functions_member >> strip_tac >>
  `wf_function func /\ fn_inst_wf func /\ wf_ssa func` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `active_inst func i s` by metis_tac[scfg_frame_reachable_active] >>
  `keep2_pair Ck keep_paired stk PG G tn func i s stk' PG' G' tn' fn' j t /\
    (?m. keep_replay vs vs' m s t) /\ (^stack_pad) (^removed_event) C stk func s t` by (fs[ru_keep_pair_def] >> metis_tac[]) >>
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
  `j.inst_opcode <> INVOKE` by metis_tac[] >>
  qpat_x_assum `j.inst_opcode <> INVOKE ==> !fuel. _`
    (fn th => qpat_assum `j.inst_opcode <> INVOKE`
      (qspec_then `fuel` strip_assume_tac o MATCH_MP th)) >>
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
  `frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C stk PG
    (entry_prov func u G) (entry_taint_vars func u tn) func i' s1` by
    (irule frame_reachable_while_block >> metis_tac[]) >>
  `keep2_frames_agree Ck keep_paired stk PG (entry_prov func u G) (entry_taint_vars func u tn)
    func i' s1 stk' PG' (entry_prov fn' t0 G') (entry_taint_vars fn' t0 tn') fn' j2 t1` by
    (fs[keep2_frames_agree_def] >> metis_tac[]) >>
  `s1.vs_gas_readings = s.vs_gas_readings /\ t1.vs_gas_readings = t.vs_gas_readings` by
    (fs[enters_block_def] >> metis_tac[ru_step_readings,DROP_0]) >>
  `?m. keep_replay vs vs' m s1 t1` by metis_tac[keep_replay_def] >>
  `ALL_DISTINCT (fn_labels func)` by fs[wf_function_def] >>
  `!fuel'. isPREFIX (stack_events_rest fuel' C stk func s1) (stack_events_rest (SUC fuel') C stk func s)` by
    (gen_tac >> metis_tac[cj 3 stack_events_rest_unfold]) >>
  `(^entry_prefix) (^removed_event) C vs vs' stk func s1 t1` by
    (match_mp_tac (Q.INST [`stk` |-> `stk`,`fn` |-> `func`,`s` |-> `s`,`t` |-> `t`]
       ru_entry_prefix_silent) >>
     CONV_TAC (REDEPTH_CONV BETA_CONV) >> conj_tac >- first_assum ACCEPT_TAC >>
     simp[] >> gen_tac >> rename1 `stack_events_rest rest_fuel _ _ _ _` >>
     qexists_tac `SUC rest_fuel` >> simp[]) >>
  `(^stack_pad) (^removed_event) C stk func s1 t1` by
    (simp_tac std_ss [BETA_THM] >> gen_tac >>
     irule gas_event_pad_prefix >> qexists_tac `stack_events_rest (SUC fuel') C stk func s` >>
     RULE_ASSUM_TAC BETA_RULE >>
     qpat_assum `!k. gas_event_pad _ (stack_events_rest k C stk func s) _ _` (qspec_then `SUC fuel'` mp_tac) >>
     metis_tac[]) >>
  mp_tac (BETA_RULE (Q.INST [`i` |-> `i'`, `fn` |-> `func`, `bb` |-> `bb2`,
    `s` |-> `s1`, `j` |-> `j2`, `t` |-> `t1`,
    `G` |-> `entry_prov func u G`, `tn` |-> `entry_taint_vars func u tn`,
    `G'` |-> `entry_prov fn' t0 G'`, `tn'` |-> `entry_taint_vars fn' t0 tn'`] ru_pullback_suffix)) >>
  impl_tac >- (RULE_ASSUM_TAC BETA_RULE >> rpt conj_tac >> fs[] >> metis_tac[]) >>
  simp[]
QED

Theorem ru_pullback_call[local]:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  ctx_labels_bound C vs.vs_labels /\
  (^keep_back) stk' PG' G' tn' fn' j t /\
  active_inst fn' j t /\ ~decode_stop G' tn' fn' t /\ j.inst_opcode = INVOKE /\
  decode_invoke j = SOME (nm,ops) /\ lookup_function nm Ck.ctx_functions = SOME child' /\
  eval_operands ops t = SOME args /\ setup_callee child' args t = SOME cs /\
  enters_block child' cs t1 /\ active_inst child' j2 t1 ==>
  (^keep_back) (<| cf_fn := fn'; cf_inst := j; cf_state := t; cf_params := PG'; cf_prov := G'; cf_tvar := tn'.t_var |> :: stk')
    (MAP (op_prov G') ops) FEMPTY (tn' with t_var := FEMPTY) child' j2 t1
Proof
  strip_tac >>
  `?child. lookup_function nm C.ctx_functions = SOME child /\
    child' = remove_unused_function_with remove_unused_keep_alloca_op child` by metis_tac[ru_lookup_back] >>
  dest_keep_back >>
  `frame_reachable F vs C stk PG G tn func i s` by metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  drule frame_reachable_functions_member >> strip_tac >>
  `MEM child C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `wf_function func /\ fn_inst_wf func /\ wf_ssa func /\
    wf_function child /\ fn_inst_wf child /\ wf_ssa child /\ first_block_no_phi child` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `active_inst func i s` by metis_tac[scfg_frame_reachable_active] >>
  `keep2_pair Ck keep_paired stk PG G tn func i s stk' PG' G' tn' fn' j t /\
    (?m. keep_replay vs vs' m s t) /\ (^stack_pad) (^removed_event) C stk func s t` by (fs[ru_keep_pair_def] >> metis_tac[]) >>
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
  `frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C
     (frame::stk) (MAP (op_prov G) ops) FEMPTY (tn with t_var := FEMPTY) child i' s1` by
    (simp_tac bool_ss [Abbr`frame`] >>
     irule (SRULE [callee_entry_taint_false] (Q.SPEC `F` frame_reachable_while_call)) >>
     metis_tac[]) >>
  `child.fn_name = nm` by metis_tac[lookup_function_selected_name] >>
  `child' = child with fn_blocks := child'.fn_blocks` by metis_tac[ru_function_blocks] >>
  `keep2_frames_agree Ck keep_paired (frame::stk) (MAP (op_prov G) ops) (FEMPTY:string |-> num # num) (tn with t_var := FEMPTY)
    child i' s1 (frame'::stk') (MAP (op_prov G') ops) FEMPTY (tn' with t_var := FEMPTY) child' j2 t1` by
    (fs[keep2_frames_agree_def,Abbr`frame`,Abbr`frame'`,keep2_ghosts_def,op_taint_def,entry_taint_def] >> metis_tac[]) >>
  `s1.vs_gas_readings = s.vs_gas_readings /\ t1.vs_gas_readings = t.vs_gas_readings` by metis_tac[] >>
  `?m. keep_replay vs vs' m s1 t1` by metis_tac[keep_replay_def] >>
  `ALL_DISTINCT (fn_labels func)` by fs[wf_function_def] >>
  `!fuel. isPREFIX (stack_events_rest fuel C (frame::stk) child s1) (stack_events_rest (SUC fuel) C stk func s)` by
    (gen_tac >> simp_tac bool_ss [Abbr`frame`] >> metis_tac[cj 4 stack_events_rest_unfold]) >>
  `(^entry_prefix) (^removed_event) C vs vs' (frame::stk) child s1 t1` by
    (match_mp_tac (Q.INST [`stk` |-> `stk`,`fn` |-> `func`,`s` |-> `s`,`t` |-> `t`]
       ru_entry_prefix_silent) >>
     CONV_TAC (REDEPTH_CONV BETA_CONV) >> conj_tac >- first_assum ACCEPT_TAC >>
     simp[] >> gen_tac >> rename1 `stack_events_rest rest_fuel _ _ _ _` >>
     qexists_tac `SUC rest_fuel` >> simp[]) >>
  `(^stack_pad) (^removed_event) C (frame::stk) child s1 t1` by
    (simp_tac std_ss [BETA_THM] >> gen_tac >>
     irule gas_event_pad_prefix >> qexists_tac `stack_events_rest (SUC fuel) C stk func s` >>
     RULE_ASSUM_TAC BETA_RULE >>
     qpat_assum `!k. gas_event_pad _ (stack_events_rest k C stk func s) _ _` (qspec_then `SUC fuel` mp_tac) >>
     metis_tac[]) >>
  mp_tac (Q.INST [`stk` |-> `frame::stk`,`PG` |-> `MAP (op_prov G) ops`,`G` |-> `FEMPTY`,
    `tn` |-> `tn with t_var := FEMPTY`,`fn` |-> `child`,`i` |-> `i'`,`s` |-> `s1`,
    `stk'` |-> `frame'::stk'`,`PG'` |-> `MAP (op_prov G') ops`,`G'` |-> `FEMPTY`,
    `tn'` |-> `tn' with t_var := FEMPTY`,`fn'` |-> `child'`,`j` |-> `j2`,`t` |-> `t1`,
    `bb` |-> `bb''`] ru_pullback_suffix) >>
  CONV_TAC (REDEPTH_CONV BETA_CONV) >>
  impl_tac >- (RULE_ASSUM_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
    rpt conj_tac >> metis_tac[]) >>
  simp[Abbr`frame'`]
QED

Theorem ru_pullback_return[local]:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  ctx_labels_bound C vs.vs_labels /\
  (^keep_back) (f'::stk') PG' G' tn' fn' j t /\
  active_inst fn' j t /\ ~decode_stop G' tn' fn' t /\
  step_inst fuel Ck j t = IntRet ret e' /\
  bind_outputs f'.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state f'.cf_state e')) = SOME t1 /\
  active_inst f'.cf_fn j2 (t1 with vs_inst_idx := SUC f'.cf_state.vs_inst_idx) ==>
  (^keep_back) stk' f'.cf_params (DRESTRICT f'.cf_prov (COMPL (set f'.cf_inst.inst_outputs)))
    (tn' with t_var := DRESTRICT f'.cf_tvar (COMPL (set f'.cf_inst.inst_outputs)))
    f'.cf_fn j2 (t1 with vs_inst_idx := SUC f'.cf_state.vs_inst_idx)
Proof
  strip_tac >>
  dest_keep_back >>
  `frame_reachable F vs C stk PG G tn func i s` by metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  drule frame_reachable_functions_member >> strip_tac >>
  `ctx_wf C /\ wf_function func /\ fn_inst_wf func /\ wf_ssa func /\ EVERY wf_function C.ctx_functions` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `EVERY (\f. ALL_DISTINCT (MAP (\bb. bb.bb_label) f.fn_blocks)) C.ctx_functions` by
    fs[EVERY_MEM,wf_function_def,fn_labels_def] >>
  drule_all lowerDloadReachabilityTheory.ld_frame_reachable_prefix_distinct >> strip_tac >>
  `active_inst func i s` by metis_tac[o1PassLiftTheory.frame_reach_active] >>
  `keep2_pair Ck keep_paired stk PG G tn func i s (f'::stk') PG' G' tn' fn' j t /\
    (?m. keep_replay vs vs' m s t) /\ (^stack_pad) (^removed_event) C stk func s t` by (fs[ru_keep_pair_def] >> metis_tac[]) >>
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
  qpat_x_assum `j.inst_opcode <> INVOKE ==> !fuel. _`
    (fn th => qpat_assum `j.inst_opcode <> INVOKE` (mp_tac o MATCH_MP th)) >> disch_then (qspec_then `fuel` strip_assume_tac) >>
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
  `frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C ds f.cf_params H un f.cf_fn i2 rs` by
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
  `?m. keep_replay vs vs' m rs rt` by metis_tac[keep_replay_def] >>
  `ALL_DISTINCT (fn_labels func)` by fs[wf_function_def] >>
  `!fuel'. stack_events_rest fuel' C ds f.cf_fn rs = stack_events_rest fuel' C (f::ds) func s` by
    (gen_tac >> simp_tac bool_ss [Abbr`rs`] >> metis_tac[cj 5 stack_events_rest_unfold]) >>
  `(^entry_prefix) (^removed_event) C vs vs' ds f.cf_fn rs rt` by
    (match_mp_tac (Q.INST [`stk` |-> `(f::ds)`,`fn` |-> `func`,`s` |-> `s`,`t` |-> `t`]
       ru_entry_prefix_silent) >>
     CONV_TAC (REDEPTH_CONV BETA_CONV) >> conj_tac >- (fs[] >> metis_tac[]) >>
     simp[] >> gen_tac >> rename1 `stack_events_rest rest_fuel _ _ _ _` >>
     qexists_tac `rest_fuel` >> simp[]) >>
  `(^stack_pad) (^removed_event) C ds f.cf_fn rs rt` by
    (simp_tac std_ss [BETA_THM] >> gen_tac >>
     RULE_ASSUM_TAC BETA_RULE >>
     qpat_assum `!k. gas_event_pad _ (stack_events_rest k C (f::ds) func s) _ _` (qspec_then `fuel'` mp_tac) >>
     metis_tac[]) >>
  mp_tac (Q.INST [`fn` |-> `f.cf_fn`,`fn'` |-> `f'.cf_fn`,`i` |-> `i2`,`j` |-> `j2`,
    `s` |-> `rs`,`t` |-> `rt`,`stk` |-> `ds`,`stk'` |-> `stk'`,
    `PG` |-> `f.cf_params`,`PG'` |-> `f'.cf_params`,`G` |-> `H`,`G'` |-> `H'`,
    `tn` |-> `un`,`tn'` |-> `un'`,`bb` |-> `rb`,`C` |-> `C`,`Ck` |-> `Ck`,`vs` |-> `vs`,`vs'` |-> `vs'`] ru_pullback_suffix) >>
  CONV_TAC (REDEPTH_CONV BETA_CONV) >>
  impl_tac >- (fs[Abbr`rs`,Abbr`rt`] >> metis_tac[]) >>
  strip_tac >> gvs[pullback_at_def,Abbr`H'`,Abbr`un'`,Abbr`rt`] >> metis_tac[]
QED

(* Carry the entry event prefix on both running and stopped visits. *)
Theorem ru_keep_pullback_cases:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\ o1_ctx_shape_at ShapeO2 C /\
  (^entry_pad) (^removed_event) C vs vs' /\ ctx_labels_bound C vs.vs_labels ==>
  pullback_cases F (\G tn fn i s. ~decode_stop G tn fn s) vs' Ck
    (\stk' PG' G' tn' fn' j t.
       pullback_at F (\G tn fn i s. ~decode_stop G tn fn s) vs C
         (\stk PG G tn fn i s stk' PG' G' tn' fn' j t.
            (ru_keep_pair (^removed_event) vs vs' C Ck stk PG G tn fn i s
               stk' PG' G' tn' fn' j t /\
             (^entry_prefix) (^removed_event) C vs vs' stk fn s t) /\
            ~decode_stop G tn fn s)
         stk' PG' G' tn' fn' j t \/
       decode_stop G' tn' fn' t /\
       ?stk PG G tn fn i s.
         frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C
           stk PG G tn fn i s /\
         alloc_bound_ok s t /\
         (^entry_prefix) (^removed_event) C vs vs' stk fn s t)
Proof
  CONV_TAC (REDEPTH_CONV BETA_CONV) >>
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  PURE_REWRITE_TAC [pullback_cases_def,pullback_return_case_def,
                    mode_step_taint_false,callee_entry_taint_false] >>
  CONV_TAC (REDEPTH_CONV BETA_CONV) >>
  rpt conj_tac >> rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS)
  >- (match_mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV) ru_pullback_entry) >> metis_tac[])
  >- (match_mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV) ru_pullback_next) >> metis_tac[])
  >- (match_mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV)
        (Q.INST [`j` |-> `inst`,`t` |-> `s`] ru_pullback_block)) >> metis_tac[])
  >- (irule (CONV_RULE (REDEPTH_CONV BETA_CONV) ru_pullback_call) >> metis_tac[])
  >> irule (CONV_RULE (REDEPTH_CONV BETA_CONV) ru_pullback_return) >> metis_tac[]
QED

Theorem ru_keep_pulls_back:
  ^(fst (dest_imp (concl ru_keep_pullback_cases))) ==>
  pulls_back F vs vs' C Ck (ru_keep_pair (^removed_event) vs vs' C Ck)
Proof
  strip_tac >> drule_all_then (mp_tac o MATCH_MP frame_pullback_rel) ru_keep_pullback_cases >>
  simp[pulls_back_def,pullback_or_stopped_def,pullback_at_def] >>
  metis_tac[]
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
  frame_reachable F vs C stk PG G tn fn i s /\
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

Theorem ru_keep_boundary_run_ok_of_shape:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\fn. wf_ssa fn) C.ctx_functions ==>
  boundary_run_ok F lo vs C (ru_keep_pair del vs vs' C Ck)
Proof
  strip_tac >> simp[boundary_run_ok_def] >> rpt gen_tac >>
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  `keep2_pair Ck keep_paired stk PG G tn fn i s stk' PG' G' tn' fn' j t` by fs[ru_keep_pair_def] >>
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

Theorem ru_keep_boundary_run_ok:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o2_src_pre D lo C vs /\ EVERY (\fn. wf_ssa fn) C.ctx_functions ==>
  boundary_run_ok F lo vs C (ru_keep_pair del vs vs' C Ck)
Proof
  strip_tac >> irule ru_keep_boundary_run_ok_of_shape >> fs[o2_src_pre_def]
QED

Theorem ru_keep_mem_carry:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o2_src_pre D lo C vs /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  frame_reachable F vs C stk PG G tn fn i s /\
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
  frame_reachable F vs C stk PG G tn fn i s /\
  ru_keep_pair (^removed_event) vs vs' C Ck stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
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
  (^entry_pad) (^removed_event) C vs vs' /\ ctx_labels_bound C vs.vs_labels /\ frame_reachable F vs' Ck stk' PG' G' tn' fn' j t /\
  ~MEM j.inst_opcode [MLOAD; ILOAD; SHA3] /\ ~pure_decode_opcode j.inst_opcode /\
  j.inst_opcode <> ASSERT /\ j.inst_opcode <> NOP ==>
  ?stk PG G tn fn i s. frame_reachable F vs C stk PG G tn fn i s /\
    ru_keep_pair (^removed_event) vs vs' C Ck stk PG G tn fn i s stk' PG' G' tn' fn' j t
Proof
  simp_tac std_ss [BETA_THM] >>
  strip_tac >> drule_all decodeStopReachTheory.frame_reachable_while_not_decode_stop >> strip_tac >>
  `o1_ctx_shape_at ShapeO2 C` by fs[o2_src_pre_def] >>
  `pulls_back F vs vs' C Ck (ru_keep_pair (^removed_event) vs vs' C Ck)` by
    metis_tac[ru_keep_pulls_back] >>
  qpat_x_assum `pulls_back F _ _ _ _ _` (mp_tac o REWRITE_RULE [pulls_back_def]) >>
  disch_then (qspecl_then [`stk'`,`PG'`,`G'`,`tn'`,`fn'`,`j`,`t`] mp_tac) >>
  simp[pullback_or_stopped_def,pullback_at_def] >>
  metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted]
QED

Theorem ru_keep_taint_within[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o2_src_pre D lo C vs /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  (^entry_pad) (^removed_event) C vs vs' /\ ctx_labels_bound C vs.vs_labels ==> taint_within F D Ck vs'
Proof
  simp_tac std_ss [BETA_THM] >>
  strip_tac >>
  `o1_ctx_shape_at ShapeO2 C` by fs[o2_src_pre_def] >>
  `dead_wf D /\ taint_within F D C vs` by fs[o2_src_pre_def,src_inv_of_def] >>
  rewrite_tac[taint_within_def] >> conj_tac
  >- (map_every qx_gen_tac [`stk`,`PG`,`G`,`tt`,`fn`,`j`,`t`,`fuel`,`t'`] >>
      disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
      `~MEM j.inst_opcode [MLOAD; ILOAD; SHA3] /\ ~pure_decode_opcode j.inst_opcode /\
       j.inst_opcode <> ASSERT /\ j.inst_opcode <> NOP` by
        (spose_not_then assume_tac >>
         mp_tac (Q.INST [`inst` |-> `j`,`ctx` |-> `Ck`,`s` |-> `t`] decodeStopReachTheory.decode_window_no_taint_observations) >>
         impl_tac >- metis_tac[] >> metis_tac[prim_recTheory.LESS_REFL]) >>
      mp_tac (BETA_RULE (Q.INST [`stk'` |-> `stk`, `PG'` |-> `PG`, `G'` |-> `G`,
        `tn'` |-> `tt`, `fn'` |-> `fn`, `j` |-> `j`, `t` |-> `t`] ru_unstopped_partner)) >>
      impl_tac >- fs[] >>
      disch_then (qx_choose_then `stk0` (qx_choose_then `PG0` (qx_choose_then `G0`
        (qx_choose_then `tn` (qx_choose_then `fn0` (qx_choose_then `i` (qx_choose_then `s` strip_assume_tac))))))) >>
      `keep2_pair Ck keep_paired stk0 PG0 G0 tn fn0 i s stk PG G tt fn j t` by fs[ru_keep_pair_def] >>
      drule_all ru_kept_inputs >> strip_tac >>
      `j.inst_opcode = i.inst_opcode` by metis_tac[] >>
      `keep2_result_rel fn0 fn (step_inst fuel C i s) (step_inst fuel Ck j t)` by metis_tac[ru_pair_step] >>
      `?s'. step_inst fuel C i s = OK s' /\ keep2_state_agrees fn0 fn s' t'` by
        (Cases_on `step_inst fuel C i s` >> gvs[keep2_result_rel_def]) >>
      `s.vs_requests = t.vs_requests /\ s'.vs_requests = t'.vs_requests /\
       s.vs_accounts = t.vs_accounts /\ s.vs_transient = t.vs_transient /\ s.vs_call_ctx = t.vs_call_ctx` by
        fs[keep2_state_agrees_def,execution_frame_def,venom_state_component_equality] >>
      `tt.t_stor = tn.t_stor /\ tt.t_trans = tn.t_trans` by
        (qpat_assum `keep2_ghosts _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [keep2_ghosts_def]) >>
         qpat_assum `tt with t_var := FEMPTY = tn with t_var := FEMPTY`
           (ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o Q.AP_TERM `\tn. (tn.t_stor,tn.t_trans)`)) >>
      mp_tac (Q.INST [`stk` |-> `stk0`, `PG` |-> `PG0`, `G` |-> `G0`, `fn` |-> `fn0`,
        `inst` |-> `i`] o1ContractLowerDloadTaintTheory.request_taint_transport) >>
      impl_tac >- (simp[storage_agree_except_def,word_agree_except_def] >>
        metis_tac[scfg_frame_reachable_active]) >>
      simp[]) >>
  map_every qx_gen_tac [`h'`,`tt`,`Rt`] >> strip_tac >>
  qpat_x_assum `final_taint F _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [final_taint_def]) >>
  `~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\ ~pure_decode_opcode inst.inst_opcode /\
   inst.inst_opcode <> ASSERT /\ inst.inst_opcode <> NOP` by
    (spose_not_then assume_tac >>
     mp_tac (Q.INST [`inst` |-> `inst`,`ctx` |-> `Ck`,`s` |-> `s`] decodeStopReachTheory.decode_window_no_taint_observations) >>
     impl_tac >- metis_tac[] >> metis_tac[]) >>
  mp_tac (BETA_RULE (Q.INST [`stk'` |-> `stk`, `PG'` |-> `PG`, `G'` |-> `G`,
    `tn'` |-> `T0`, `fn'` |-> `fn`, `j` |-> `inst`, `t` |-> `s`] ru_unstopped_partner)) >>
  impl_tac >- fs[] >>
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
  `final_taint F vs C h (step_taint i s_src h tn) (ret_taint tn i s_src)` by
    (simp[final_taint_def] >> qexistsl_tac [`stk0`,`PG0`,`G0`,`tn`,`fn0`,`i`,`s_src`,`fuel`] >>
     simp[] >> metis_tac[scfg_frame_reachable_active]) >>
  mp_tac (Q.INST [`s` |-> `h`, `t` |-> `h'`, `tn` |-> `step_taint i s_src h tn`,
    `R` |-> `ret_taint tn i s_src`] o1ContractLowerDloadTaintTheory.final_taint_transport) >>
  simp[storage_agree_except_def,word_agree_except_def,imms_agree_except_def]
QED

Theorem ru_keep_mem_inv[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o2_src_pre D lo C vs /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  (^entry_pad) (^removed_event) C vs vs' /\ ctx_labels_bound C vs.vs_labels ==>
  mem_inv raw_mem_ok Ck vs' /\ mem_inv dload_offset_ok Ck vs' /\
  mem_inv dload_headroom_ok Ck vs'
Proof
  simp_tac std_ss [BETA_THM] >>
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
  `pulls_back F vs vs' C Ck (ru_keep_pair (^removed_event) vs vs' C Ck)` by metis_tac[ru_keep_pulls_back] >>
  `!fn' j t. raw_reachable vs' Ck fn' j t ==>
     ?fn i s. raw_reachable vs C fn i s /\ pullback_mem_pair vs C (ru_keep_pair (^removed_event) vs vs' C Ck) fn i s fn' j t` by
    (rpt gen_tac >> strip_tac >>
     mp_tac (Q.INST [`C'` |-> `Ck`,`B` |-> `ru_keep_pair (^removed_event) vs vs' C Ck`] pullback_mem_coverage) >>
     impl_tac >- (asm_rewrite_tac[] >> rpt strip_tac >> fs[ru_keep_pair_def,keep2_pair_def,keep2_frames_agree_def] >>
       metis_tac[keep2_alloc_bound_ok]) >> disch_then ACCEPT_TAC) >>
  `ctx_dload_count Ck <= ctx_dload_count C /\ (ctx_has_dalloca Ck ==> ctx_has_dalloca C)` by
    metis_tac[ru_dload_count,ru_no_new_dalloca] >>
  `!fn i s fn' j t. pullback_mem_pair vs C (ru_keep_pair (^removed_event) vs vs' C Ck) fn i s fn' j t ==>
    (raw_mem_ok C fn i s ==> raw_mem_ok Ck fn' j t) /\
    (dload_offset_ok C fn i s ==> dload_offset_ok Ck fn' j t) /\
    (dload_headroom_ok C fn i s ==> dload_headroom_ok Ck fn' j t)` by
    (rpt gen_tac >> simp[pullback_mem_pair_def] >> strip_tac
     >- metis_tac[ru_keep_mem_carry,ru_keep_pair_def] >>
     metis_tac[decode_prefix_mem_carry]) >>
  fs[mem_inv_raw_reachable] >> metis_tac[]
QED

Theorem ru_keep_run_rows:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o2_src_pre D lo C vs /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  (^entry_pad) (^removed_event) C vs vs' /\ ctx_labels_bound C vs.vs_labels ==>
  ptr_run_ok F lo Ck vs' /\ taint_within F D Ck vs' /\
  mem_inv raw_mem_ok Ck vs' /\ mem_inv dload_offset_ok Ck vs' /\
  mem_inv dload_headroom_ok Ck vs'
Proof
  simp_tac std_ss [BETA_THM] >>
  strip_tac >>
  `o1_ctx_shape_at ShapeO2 C /\ ptr_discipline_of F o2_ptr_ok lo C vs` by fs[o2_src_pre_def] >>
  `ptr_run_ok F lo C vs` by metis_tac[ptr_discipline_of_run_ok] >>
  `lo <= vs'.vs_alloca_next` by
    (fs[ptr_run_ok_def,gas_variant_def] >>
     qpat_assum `vs' = _` (mp_tac o Q.AP_TERM `\s. s.vs_alloca_next`) >> simp[]) >>
  `ctx_has_dalloca Ck ==> ctx_has_dalloca C` by metis_tac[ru_no_new_dalloca] >>
  `pulls_back F vs vs' C Ck (ru_keep_pair (^removed_event) vs vs' C Ck)` by
    metis_tac[ru_keep_pulls_back] >>
  `boundary_run_ok F lo vs C (ru_keep_pair (^removed_event) vs vs' C Ck)` by metis_tac[ru_keep_boundary_run_ok] >>
  conj_tac >- metis_tac[driver_ptr_run_carry] >>
  conj_tac >- metis_tac[ru_keep_taint_within] >>
  metis_tac[ru_keep_mem_inv]
QED
