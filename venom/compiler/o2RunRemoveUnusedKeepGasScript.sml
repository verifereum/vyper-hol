Theory o2RunRemoveUnusedKeepGas
Ancestors
  midRu45Steps midRu45Padding gasEventPadding gasEvents gasCount gasOracleReplay
  o2RunRemoveUnusedKeep o2RunKeepBoundary o2RunAssignElim o2RunAssignElimCarry
  o2Keep2Step o2RemoveUnusedKeepShape o2RemoveUnusedKeepOrder o2PassContract o1PassContract
  venomWf venomInst venomState venomExecSemantics venomFnInstsProofs venomRetProps
  irSupply venomExecProofs o1PassLift removeUnusedCorrectnessProofs removeUnusedProofs
  removeUnusedDefs removeUnusedGasProofs passSimulationDefs algebraicOptSupplyProofs
  ctxLookupAgree ctxLookupAgreeHelpers
  unitTransformDefs stateEquiv stateFrame list rich_list combin finite_map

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
