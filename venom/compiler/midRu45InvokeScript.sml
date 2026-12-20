Theory midRu45Invoke
Ancestors
  midRu45Scope midRu45Padding o2Keep2Step o2MiddleStretchDefs
  dftGasToListReachBoundary o2RunAssignElimCarry o1PassLift o1FrameLockstep
  o2RunStackEvents gasEventsFuel gasCount gasEvents gasEventPadding
  venomFnInstsProofs contextCodegenRel irSupply venomInst venomState venomExecSemantics
  venomExecProofs stateEquiv stateFrame runInstsExecBlockProps list rich_list arithmetic
  passSimulationDefs fmpPruneSim ctxLookupAgree gasOracleReplay o2RunKeepBoundary instIdxIndep
  o1LowerDloadStackFunctions venomWf ctxLookupAgreeHelpers

Triviality active_mem:
  active_inst fn i s ==> MEM i (fn_insts fn)
Proof
  simp[active_inst_def] >> metis_tac[MEM_fn_insts,MEM_EL]
QED

Triviality shared_operands:
  MEM i (fn_insts fn) /\ MEM i (fn_insts fn') ==>
  !v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')
Proof
  simp[fn_ir_vars_member] >> metis_tac[fn_insts_mem_block,operand_var_in_inst_uses]
QED

Theorem keep2_invoke_events:
  i.inst_opcode = INVOKE /\
  keep2_state_agrees fn fn' s t /\ s.vs_gas_readings = t.vs_gas_readings /\
  (!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')) ==>
  gas_events_step fuel C owner i s = gas_events_step fuel C owner i t
Proof
  strip_tac >> simp[gas_events_step_def] >>
  Cases_on `decode_invoke i` >> simp[] >> PairCases_on `x` >> simp[] >>
  Cases_on `lookup_function x0 C.ctx_functions` >> simp[] >>
  rename1 `lookup_function x0 C.ctx_functions = SOME callee` >>
  `i.inst_operands = Label x0::x1` by
    (qpat_x_assum `decode_invoke i = _` mp_tac >> Cases_on `i.inst_operands` >>
     simp[decode_invoke_def] >> Cases_on `h` >> simp[]) >>
  `execution_frame s = execution_frame t` by metis_tac[keep2_state_full_frame] >>
  `eval_operands x1 s = eval_operands x1 t` by
    (mp_tac (Q.INST [`f` |-> `I:operand -> operand`,`s` |-> `t`,`t` |-> `s`]
       ae_eval_operands_map) >> disch_then (qspec_then `x1` mp_tac) >> simp[] >> disch_then irule >>
     rpt strip_tac >> Cases_on `op` >>
     fs[eval_operand_def,keep2_state_lookup,execution_frame_def] >> metis_tac[]) >>
  simp[] >> Cases_on `eval_operands x1 t` >> simp[] >>
  `setup_callee callee x s = setup_callee callee x t` by metis_tac[setup_callee_execution_frame] >>
  simp[]
QED

Theorem frame_head_prefix:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s ==>
  isPREFIX (gas_events_step fuel C fn.fn_name i s) (frame_events_rest fuel C fn s)
Proof
  strip_tac >> drule_all active_inst_lookup_distinct >> strip_tac >>
  simp[frame_events_rest_def] >>
  simp[Once gas_events_block_def,IS_PREFIX_APPEND,APPEND_ASSOC]
QED

Theorem frame_residual_pad:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s /\ ~is_terminator i.inst_opcode /\
  step_inst k C i s = OK u /\
  EVERY (\e. ~del e) (gas_events_step k C fn.fn_name i s) /\
  (!fuel. gas_event_pad del (frame_events_rest fuel C fn s) s.vs_gas_readings gs) ==>
  !fuel. gas_event_pad del
    (frame_events_rest fuel C fn (u with vs_inst_idx := SUC s.vs_inst_idx))
    (DROP (LENGTH (gas_events_step k C fn.fn_name i s)) s.vs_gas_readings)
    (DROP (LENGTH (gas_events_step k C fn.fn_name i s)) gs)
Proof
  strip_tac >> gen_tac >>
  drule_all active_inst_lookup_distinct >> strip_tac >>
  mp_tac (Q.SPECL [`k`,`C`,`fn.fn_name`,`i`,`s`,`MAX fuel k`] (cj 1 gas_events_fuel_extension)) >>
  simp[] >> strip_tac >>
  `frame_events_rest (MAX fuel k) C fn s =
   gas_events_step k C fn.fn_name i s ++
   frame_events_rest (MAX fuel k) C fn (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (mp_tac (Q.INST [`n` |-> `MAX fuel k`,`ctx` |-> `C`,`func` |-> `fn`,`inst` |-> `i`,`bb` |-> `bb`,`s` |-> `s`,`u` |-> `u`] gas_events_current_nonterminator) >> simp[frame_events_rest_def]) >>
  qpat_x_assum `!fuel. gas_event_pad del _ _ _` (qspec_then `MAX fuel k` mp_tac) >>
  asm_rewrite_tac[gas_event_pad_append] >>
  `FILTER (\e. ~del e) (gas_events_step k C fn.fn_name i s) =
    gas_events_step k C fn.fn_name i s` by fs[FILTER_EQ_ID] >>
  simp[] >> strip_tac >>
  irule gas_event_pad_prefix >> qexists_tac `frame_events_rest (MAX fuel k) C fn (u with vs_inst_idx := SUC s.vs_inst_idx)` >>
  `fuel <= MAX fuel k` by simp[] >>
  mp_tac (Q.INST [`n` |-> `fuel`,`m` |-> `MAX fuel k`,`ctx` |-> `C`,`func` |-> `fn`,`s` |-> `u with vs_inst_idx := SUC s.vs_inst_idx`] gas_events_current_fuel_prefix) >> simp[frame_events_rest_def,IS_PREFIX_APPEND]
QED

Triviality keep2_frame_mid:
  execution_frame s = execution_frame t ==> mid_frame_eq s t
Proof
  strip_tac >> imp_res_tac execution_frame_fields >>
  simp[mid_frame_eq_def,fmp_prune_normalize_def,execution_frame_def] >>
  fs[execution_frame_def]
QED

Triviality keep2_replay:
  i.inst_opcode = INVOKE /\
  keep2_state_agrees fn fn' s t /\
  (!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')) /\
  gas_prefix (LENGTH (gas_events_step k C owner i s)) s.vs_gas_readings =
    gas_prefix (LENGTH (gas_events_step k C owner i s)) t.vs_gas_readings ==>
  gas_events_step k C owner i s = gas_events_step k C owner i t /\
  (case (step_inst k C i s,step_inst k C i t) of
    (Error _,Error _) => T
  | (Abort a u,Abort b v) => a = b /\ u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests
  | (OK u,OK v) => keep2_state_agrees fn fn' u v /\
      u.vs_gas_readings = DROP (LENGTH (gas_events_step k C owner i s)) s.vs_gas_readings /\ v.vs_gas_readings = DROP (LENGTH (gas_events_step k C owner i s)) t.vs_gas_readings
  | (Halt u,Halt v) => mid_frame_eq (u with vs_gas_readings := v.vs_gas_readings) v /\
      u.vs_gas_readings = DROP (LENGTH (gas_events_step k C owner i s)) s.vs_gas_readings /\ v.vs_gas_readings = DROP (LENGTH (gas_events_step k C owner i s)) t.vs_gas_readings
  | _ => F)
Proof
  simp[] >> strip_tac >>
  qabbrev_tac `sa = s with vs_gas_readings := t.vs_gas_readings` >>
  `keep2_state_agrees fn fn' sa t /\ sa.vs_gas_readings = t.vs_gas_readings` by
    fs[Abbr`sa`,keep2_state_agrees_def] >>
  `gas_events_step k C owner i sa = gas_events_step k C owner i s /\
   lift_result
     (\u v. v = u with vs_gas_readings := DROP (LENGTH (gas_events_step k C owner i s)) t.vs_gas_readings)
     (\u v. v = u with vs_gas_readings := DROP (LENGTH (gas_events_step k C owner i s)) t.vs_gas_readings)
     (\u v. v = u with vs_gas_readings := DROP (LENGTH (gas_events_step k C owner i s)) t.vs_gas_readings)
     (step_inst k C i s) (step_inst k C i sa)` by
    (simp[Abbr`sa`] >> irule gas_step_prefix_result >> simp[]) >>
  `gas_events_step k C owner i sa = gas_events_step k C owner i t` by
    (irule keep2_invoke_events >> metis_tac[]) >>
  conj_tac >- metis_tac[] >>
  `result_equiv (COMPL (set (fn_ir_vars fn) INTER set (fn_ir_vars fn')))
     (result_idx_zero (step_inst k C i sa)) (result_idx_zero (step_inst k C i t))` by
    (irule keep2_step_result >> simp[] >> metis_tac[]) >>
  `gas_count_suffix (LENGTH (gas_events_step k C owner i s)) s (step_inst k C i s)` by
    metis_tac[cj 1 gas_count_suffix,cj 1 gas_events_length] >>
  `gas_count_suffix (LENGTH (gas_events_step k C owner i s)) t (step_inst k C i t)` by
    metis_tac[cj 1 gas_count_suffix,cj 1 gas_events_length] >>
  Cases_on `step_inst k C i s` >> Cases_on `step_inst k C i sa` >> Cases_on `step_inst k C i t` >>
  gvs[lift_result_def,result_idx_zero_def,result_equiv_def,exec_result_map_def,
      gas_count_suffix_def,state_equiv_def,execution_equiv_def]
  >- (fs[keep2_state_lookup,lookup_var_def,execution_frame_def] >> metis_tac[])
  >- (irule keep2_frame_mid >> fs[]) >>
  metis_tac[step_inst_invoke_not_intret]
QED

Triviality runs_rel_pointwise:
  (!k. (terminates (r k) <=> terminates (r' k)) /\
       (terminates (r k) ==> R (r k) (r' k))) ==> runs_rel R r r'
Proof
  simp[runs_rel_def] >> metis_tac[]
QED

Theorem mid_ru45_padded_invoke_step:
  MEM g (ctx_fn_names C0) /\
  lookup_function g (stretch_ctx C0 form q g).ctx_functions = SOME (form q g) /\
  lookup_function g (stretch_ctx C0 form p g).ctx_functions = SOME (form p g) /\
  ALL_DISTINCT (fn_labels (form q g)) /\ ALL_DISTINCT (fn_labels (form p g)) /\
  fn_calls_within (\h. list_precedes h g names) (form q g) /\
  callee_first names (MAP (form 56) (ctx_fn_names C0)) /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
    (stretch_ctx C0 form q g).ctx_functions /\
  active_inst (form q g) i s /\ active_inst (form p g) i t /\
  i.inst_opcode = INVOKE /\
  keep2_state_agrees (form q g) (form p g) s t /\
  (!fuel. gas_event_pad
     (\e. FST e = g /\ ~?i. MEM i (fn_insts (form p g)) /\ i.inst_id = SND e)
     (frame_events_rest fuel (stretch_ctx C0 form q g) (form q g) s)
     s.vs_gas_readings t.vs_gas_readings) ==>
  runs_rel
    (\r r'. ?n.
       case (r, r') of
         (OK u, OK v) =>
           keep2_state_agrees (form q g) (form p g) u v /\
           u.vs_gas_readings = DROP n s.vs_gas_readings /\
           v.vs_gas_readings = DROP n t.vs_gas_readings /\
           !fuel. gas_event_pad
             (\e. FST e = g /\ ~?i. MEM i (fn_insts (form p g)) /\ i.inst_id = SND e)
             (frame_events_rest fuel (stretch_ctx C0 form q g) (form q g)
                (u with vs_inst_idx := SUC s.vs_inst_idx))
             u.vs_gas_readings v.vs_gas_readings
       | (Halt u, Halt v) =>
           mid_frame_eq (u with vs_gas_readings := v.vs_gas_readings) v /\
           u.vs_gas_readings = DROP n s.vs_gas_readings /\
           v.vs_gas_readings = DROP n t.vs_gas_readings
       | (Abort a u, Abort b v) =>
           a = b /\ u.vs_returndata = v.vs_returndata /\
           u.vs_requests = v.vs_requests
       | _ => F)
    (\k. step_inst k (stretch_ctx C0 form q g) i s)
    (\k. step_inst k (stretch_ctx C0 form p g) i t)
Proof
  simp[] >> strip_tac >>
  qabbrev_tac `X = stretch_ctx C0 form q g` >>
  qabbrev_tac `Y = stretch_ctx C0 form p g` >>
  qabbrev_tac `del = \e. FST e = g /\ ~?i. MEM i (fn_insts (form p g)) /\ i.inst_id = SND e` >>
  qabbrev_tac `R = \h. list_precedes h g names` >>
  `ctx_agree R X Y` by (unabbrev_all_tac >> irule stretch_scope_agree >> simp[]) >>
  `(form q g).fn_name = g` by metis_tac[lookup_function_selected_name] >>
  `MEM i (fn_insts (form q g)) /\ MEM i (fn_insts (form p g))` by metis_tac[active_mem] >>
  `inst_calls_within R i` by fs[Abbr`R`,fn_calls_within_def,EVERY_MEM] >>
  `ctx_agree R X X` by metis_tac[ctx_agree_def] >>
  `!k. EVERY (\e. ~del e) (gas_events_step k X (form q g).fn_name i s)` by
    (gen_tac >>
     `EVERY (\e. R (FST e)) (gas_events_step k X (form q g).fn_name i s)` by
       (irule (cj 1 gas_events_closed_scope) >> simp[] >> metis_tac[]) >>
     fs[EVERY_MEM,Abbr`R`,Abbr`del`] >> metis_tac[ld_list_precedes_irrefl]) >>
  `!k. gas_prefix (LENGTH (gas_events_step k X (form q g).fn_name i s)) s.vs_gas_readings =
        gas_prefix (LENGTH (gas_events_step k X (form q g).fn_name i s)) t.vs_gas_readings` by
    (gen_tac >>
     `gas_event_pad del (gas_events_step k X (form q g).fn_name i s) s.vs_gas_readings t.vs_gas_readings` by
       (irule gas_event_pad_prefix >> qexists_tac `frame_events_rest k X (form q g) s` >>
        conj_tac
        >- (irule frame_head_prefix >> simp[]) >>
        fs[Abbr`del`]) >>
     metis_tac[gas_event_pad_kept_prefix]) >>
  `!k. step_inst k X i t = step_inst k Y i t` by metis_tac[cj 1 run_defs_ctx_agree] >>
  `!k. (case (step_inst k X i s, step_inst k Y i t) of
       (Error _,Error _) => T
     | (Abort a u,Abort b v) => a = b /\ u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests
     | (OK u,OK v) => keep2_state_agrees (form q g) (form p g) u v /\
         u.vs_gas_readings = DROP (LENGTH (gas_events_step k X (form q g).fn_name i s)) s.vs_gas_readings /\
         v.vs_gas_readings = DROP (LENGTH (gas_events_step k X (form q g).fn_name i s)) t.vs_gas_readings
     | (Halt u,Halt v) => mid_frame_eq (u with vs_gas_readings := v.vs_gas_readings) v /\
         u.vs_gas_readings = DROP (LENGTH (gas_events_step k X (form q g).fn_name i s)) s.vs_gas_readings /\
         v.vs_gas_readings = DROP (LENGTH (gas_events_step k X (form q g).fn_name i s)) t.vs_gas_readings
     | _ => F)` by
    (gen_tac >>
     mp_tac (Q.INST [`fn` |-> `(form:num->string->ir_function) q g`,`fn'` |-> `(form:num->string->ir_function) p g`,`C` |-> `X`,`owner` |-> `((form:num->string->ir_function) q g).fn_name`,`k` |-> `k`] keep2_replay) >>
     simp[] >> impl_tac >- metis_tac[shared_operands] >>
     metis_tac[]) >>
  `!k u. step_inst k X i s = OK u ==>
     !fuel. gas_event_pad del
       (frame_events_rest fuel X (form q g) (u with vs_inst_idx := SUC s.vs_inst_idx))
       (DROP (LENGTH (gas_events_step k X (form q g).fn_name i s)) s.vs_gas_readings)
       (DROP (LENGTH (gas_events_step k X (form q g).fn_name i s)) t.vs_gas_readings)` by
    (rpt strip_tac >> qpat_assum `!k. EVERY _ (gas_events_step k X _ i s)` (qspec_then `k` assume_tac) >>
     irule frame_residual_pad >> fs[is_terminator_def,Abbr`del`] >>
     qpat_assum `EVERY _ (gas_events_step k X _ i s)` (mp_tac o REWRITE_RULE [ASSUME ``((form:num->string->ir_function) q g).fn_name = g``]) >> simp[]) >>
  irule runs_rel_pointwise >> CONV_TAC (DEPTH_CONV BETA_CONV) >> gen_tac >>
  rename1 `terminates (step_inst k X i s)` >>
  qpat_assum `!k. (case (step_inst k X i s, step_inst k Y i t) of
       (Error _,Error _) => T
     | (Abort a u,Abort b v) => a = b /\ u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests
     | (OK u,OK v) => keep2_state_agrees (form q g) (form p g) u v /\
         u.vs_gas_readings = DROP (LENGTH (gas_events_step k X (form q g).fn_name i s)) s.vs_gas_readings /\
         v.vs_gas_readings = DROP (LENGTH (gas_events_step k X (form q g).fn_name i s)) t.vs_gas_readings
     | (Halt u,Halt v) => mid_frame_eq (u with vs_gas_readings := v.vs_gas_readings) v /\
         u.vs_gas_readings = DROP (LENGTH (gas_events_step k X (form q g).fn_name i s)) s.vs_gas_readings /\
         v.vs_gas_readings = DROP (LENGTH (gas_events_step k X (form q g).fn_name i s)) t.vs_gas_readings
     | _ => F)` (qspec_then `k` assume_tac) >>
  Cases_on `step_inst k X i s` >> Cases_on `step_inst k Y i t` >>
  gvs[terminates_def]
  >- (qexists_tac `LENGTH (gas_events_step k X g i s)` >> simp[] >> metis_tac[]) >>
  metis_tac[]
QED
