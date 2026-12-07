Theory lowerDloadStopTrial
Ancestors
  ptrDiscipline decodeAbortDefs contextCodegenRel venomEffects
  venomExecSemantics venomExecProofs venomInstProofs oracleExecProps
  venomWf venomInst venomState finite_map rich_list list arithmetic
  lowerDloadOwnership lowerDloadReachability o1PassContract

Triviality decode_prefix_noncall:
  decode_prefix_opcode op ==>
  ~is_terminator op /\ op <> INVOKE /\ op <> CALL /\ op <> STATICCALL /\
  op <> DELEGATECALL /\ op <> CREATE /\ op <> CREATE2
Proof
  simp[decode_prefix_opcode_def] >> strip_tac >>
  rpt conj_tac >> CCONTR_TAC >> gvs[write_effects_def, all_effects_def]
QED

Triviality update_var_same_value:
  ?prior. update_var out prior (update_var out value st) = update_var out value st
Proof
  qexists_tac `value` >> simp[update_var_def, FUPDATE_EQ]
QED

Triviality decode_prefix_result_id:
  inst_wf inst /\ decode_prefix_opcode inst.inst_opcode /\
  ~operand_only_opcode inst.inst_opcode /\ inst.inst_outputs = [out] /\
  step_inst_base inst st = OK next ==>
  ?value. update_var out value next = next
Proof
  Cases_on `inst.inst_opcode` >>
  simp[operand_only_opcode_def] >>
  simp[decode_prefix_opcode_def, is_terminator_def, is_alloca_op_def,
       is_raw_fmp_opcode_def, is_pseudo_def, write_effects_def, all_effects_def,
       empty_effects_def] >>
  simp[inst_wf_def, step_inst_base_opcode_eqs] >>
  simp[exec_read0_def, exec_read1_def, exec_gas_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  metis_tac[update_var_same_value]
QED

Triviality decode_abort_cons:
  inst_wf i /\ decode_abort_run (i :: rest) st ==>
  i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
  ((?post. step_inst_base i st = Abort Revert_abort post) \/
   (?next. step_inst_base i st = OK next /\ next.vs_requests = st.vs_requests /\
           decode_abort_run rest (next with vs_inst_idx := SUC st.vs_inst_idx)))
Proof
  simp[decode_abort_run_def] >> strip_tac
  >- gvs[decode_fault_at_def, step_inst_base_opcode_eqs, is_terminator_def] >>
  drule decode_prefix_noncall >> strip_tac >> simp[] >>
  drule_all step_inst_base_oracle >> strip_tac >> simp[] >>
  Cases_on `i.inst_outputs = [] \/ operand_only_opcode i.inst_opcode` >> gvs[] >>
  drule_all decode_prefix_result_id >> strip_tac >> metis_tac[]
QED

Theorem decode_prefix_active_step:
  wf_function fn /\ fn_inst_wf fn /\ active_inst fn i s /\
  in_decode_abort_prefix fn s ==>
  i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
  ((?post. step_inst fuel C i s = Abort Revert_abort post) \/
   (?next. step_inst fuel C i s = OK next /\ next.vs_requests = s.vs_requests /\
           in_decode_abort_prefix fn (next with vs_inst_idx := SUC s.vs_inst_idx)))
Proof
  simp[active_inst_def, in_decode_abort_prefix_def] >> strip_tac >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    metis_tac[wf_lookup_block] >>
  gvs[] >>
  drule DROP_EL_CONS >> strip_tac >>
  qpat_assum `DROP _ _ = _ :: _` (fn drop =>
    qpat_x_assum `decode_abort_run (DROP _ _) _`
      (assume_tac o PURE_REWRITE_RULE [drop])) >>
  `inst_wf (EL s.vs_inst_idx bb.bb_instructions)` by
    metis_tac[fn_inst_wf_def, EL_MEM] >>
  drule_all decode_abort_cons >> strip_tac >>
  simp[step_inst_non_invoke] >>
  `step_inst fuel C (EL s.vs_inst_idx bb.bb_instructions) s = OK next` by
    simp[step_inst_non_invoke] >>
  drule_all step_preserves_control_flow >> strip_tac >>
  qexists_tac `bb` >> fs[ADD1]
QED

Triviality decode_prefix_no_exit:
  wf_function fn /\ fn_inst_wf fn /\ active_inst fn i s /\
  (is_terminator i.inst_opcode \/ i.inst_opcode = INVOKE \/
   step_inst fuel C i s = IntRet ret end_state) ==>
  ~in_decode_abort_prefix fn s
Proof
  rpt strip_tac >> drule_all_then (qspecl_then [`fuel`, `C`] mp_tac)
    decode_prefix_active_step >> simp[]
QED

(* Reachability after the first cut is confined to the failing suffix. *)
Theorem frame_reachable_decode_cut:
  !vs C stk PG G tn fn i s.
    frame_reachable vs C stk PG G tn fn i s ==>
    MEM fn C.ctx_functions /\ EVERY (\f. MEM f.cf_fn C.ctx_functions) stk /\
    (EVERY (\g. wf_function g /\ fn_inst_wf g) C.ctx_functions ==>
     frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
       vs C stk PG G tn fn i s \/ in_decode_abort_prefix fn s)
Proof
  ho_match_mp_tac frame_reachable_ind >> simp[] >> rpt conj_tac >> rpt strip_tac >-
    metis_tac[lookup_function_MEM] >-
    (disj1_tac >> irule frame_reachable_while_entry >> metis_tac[]) >-
    (Cases_on `in_decode_abort_prefix fn s` >-
       (disj2_tac >>
        `wf_function fn /\ fn_inst_wf fn` by fs[EVERY_MEM] >>
        drule_all_then (qspecl_then [`fuel`, `C`] mp_tac)
          decode_prefix_active_step >> simp[]) >>
     `~decode_stop G tn fn s` by simp[decode_stop_def] >>
     disj1_tac >> irule frame_reachable_while_next >> metis_tac[]) >-
    (`~in_decode_abort_prefix fn s` by
       (irule decode_prefix_no_exit >> fs[EVERY_MEM] >> metis_tac[]) >>
     `~decode_stop G tn fn s` by simp[decode_stop_def] >>
     disj1_tac >> irule frame_reachable_while_block >> metis_tac[]) >-
    metis_tac[lookup_function_MEM] >-
    (`~in_decode_abort_prefix fn s` by
       (irule decode_prefix_no_exit >> fs[EVERY_MEM] >> metis_tac[]) >>
     `~decode_stop G tn fn s` by simp[decode_stop_def] >>
     disj1_tac >> irule frame_reachable_while_call >> metis_tac[]) >>
  `~in_decode_abort_prefix fn s` by
    (irule decode_prefix_no_exit >> fs[EVERY_MEM] >> metis_tac[]) >>
  `~decode_stop G tn fn s` by simp[decode_stop_def] >>
  disj1_tac >> irule frame_reachable_while_ret >> metis_tac[]
QED

Theorem ld_annotated_prefix_at_origin_while:
  o1_ctx_shape C /\
  ld_annotated_reachable vs0 C astk k L AP AG tn fn i s /\
  ld_stack_origin vs0 C (MAP ld_erase_frame astk) fn s0 ==>
  frame_reach C fn s0 i s /\
  ((?stk PG G.
    frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
      vs0 C stk PG G tn fn i s /\
    LIST_REL (\af f. f.cf_fn = af.lf_fn /\ f.cf_inst = af.lf_inst /\
                      f.cf_state = af.lf_state /\ f.cf_tvar = af.lf_tvar)
      astk stk) \/ in_decode_abort_prefix fn s)
Proof
  strip_tac >> drule ld_annotated_erasure >> strip_tac >> conj_tac >-
    (drule_all_then (qx_choose_then `other_origin` strip_assume_tac)
       ld_frame_reachable_prefix >>
     drule_all ld_stack_origin_erased >> strip_tac >>
     `other_origin = s0` suffices_by (strip_tac >> gvs[]) >>
     qpat_x_assum `ld_stack_origin _ _ (MAP _ _) _ s0` mp_tac >>
     qpat_x_assum `ld_stack_origin _ _ (MAP _ _) _ other_origin` mp_tac >>
     Cases_on `astk` >-
       (simp[Once ld_stack_origin_cases] >> rpt strip_tac >>
        qpat_x_assum `ld_stack_origin _ _ [] _ _` mp_tac >>
        simp[Once ld_stack_origin_cases] >> strip_tac >> gvs[]) >>
     simp[ld_stack_origin_cons] >> rpt strip_tac >> gvs[]) >>
  drule frame_reachable_decode_cut >> strip_tac >>
  `EVERY (\g. wf_function g /\ fn_inst_wf g) C.ctx_functions` by
    fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  metis_tac[]
QED

Theorem frame_reachable_decode_observation:
  EVERY (\g. wf_function g /\ fn_inst_wf g) C.ctx_functions /\
  frame_reachable vs C stk PG G tn fn i s /\ active_inst fn i s /\
  ((?fuel end_state. step_inst fuel C i s = Halt end_state) \/
   (?fuel next. step_inst fuel C i s = OK next /\
                LENGTH s.vs_requests < LENGTH next.vs_requests)) ==>
  frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn i s
Proof
  strip_tac >> drule frame_reachable_decode_cut >> strip_tac >> gvs[] >>
  `wf_function fn /\ fn_inst_wf fn` by fs[EVERY_MEM] >>
  drule_all_then (qspecl_then [`fuel`, `C`] mp_tac)
    decode_prefix_active_step >> simp[] >> strip_tac >> gvs[]
QED
