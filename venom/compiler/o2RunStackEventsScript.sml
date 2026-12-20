Theory o2RunStackEvents
Ancestors
  gasEvents gasEventsFuel venomExecSemantics venomState venomInst
  ptrDiscipline contextCodegenRel list rich_list arithmetic
  venomExecProofs venomInstProofs lowerDloadPtrRawReachable
  ptrSafeRun opcodeClass

Definition frame_events_rest_def:
  frame_events_rest fuel C fn s =
    case lookup_block s.vs_current_bb fn.fn_blocks of
      NONE => []
    | SOME bb =>
        gas_events_block fuel C fn.fn_name bb s ++
        (case exec_block fuel C bb s of
           OK s' => if s'.vs_halted then [] else gas_events_blocks fuel C fn s'
         | _ => [])
End

Definition frame_return_def:
  frame_return fuel C fn s =
    case lookup_block s.vs_current_bb fn.fn_blocks of
      NONE => NONE
    | SOME bb =>
        case exec_block fuel C bb s of
          IntRet ret e => SOME (ret, e)
        | OK s' =>
            if s'.vs_halted then NONE
            else (case run_blocks fuel C fn s' of
                    IntRet ret e => SOME (ret, e)
                  | _ => NONE)
        | _ => NONE
End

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

Theorem frame_entered_events_return[local]:
  enters_block fn s t ==>
  frame_events_rest fuel C fn t = gas_events_blocks (SUC fuel) C fn s /\
  frame_return fuel C fn t =
    (case run_blocks (SUC fuel) C fn s of
       IntRet ret e => SOME (ret,e) | _ => NONE)
Proof
  strip_tac >> fs[enters_block_def] >>
  drule eval_phis_preserves_current_bb >> strip_tac >> gvs[] >>
  conj_tac
  >- (CONV_TAC (RAND_CONV (REWR_CONV gas_events_blocks_def)) >>
      simp[frame_events_rest_def]) >>
  CONV_TAC (RAND_CONV (ONCE_DEPTH_CONV (REWR_CONV run_blocks_def))) >>
  simp[frame_return_def] >>
  Cases_on `exec_block fuel C bb (s_phi with vs_inst_idx :=
                    phi_prefix_length bb.bb_instructions)` >> gvs[] >>
  rename1 `exec_block _ _ _ _ = OK u` >>
  Cases_on `u.vs_halted` >> simp[]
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
  drule_all gas_events_current_nonterminator >> strip_tac >>
  fs[GSYM frame_events_rest_def] >>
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
  >- (strip_tac >> gen_tac >> drule_all active_inst_block_lookup >>
      strip_tac >> irule stack_events_nonterm >> simp[] >>
      metis_tac[step_inst_non_invoke])
  >- suspend "block"
  >- suspend "call"
  >> suspend "ret"
QED

Resume stack_events_rest_unfold[block]:
  strip_tac >> gen_tac >>
  drule_all active_inst_block_lookup >> strip_tac >>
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
  drule_all active_inst_block_lookup >> strip_tac >>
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
  drule_all active_inst_block_lookup >> strip_tac >>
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
