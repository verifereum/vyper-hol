Theory o2FrameFmpFloor
Ancestors
  o2PtrRow dftPacketShapeFacts frameRawProjection unitMemInv
  venomInstProofs1 venomExecSemantics venomState words list
  functionInlinerSiteReachFrameFmp functionInlinerSiteGuard rawReachableFmp
  fmpRestoreEraseProps contextRawReachable frameExecutionPrefix
  contextActiveInstProps contextCodegenRel venomExecProofs venomInstProofs
  venomExecProps venomInst venomWf unitTransformDefs unitShapeDefs finite_map

Theorem ret_merge_callee_fmp_floor:
  rinst.inst_opcode = RET /\
  step_inst fuel C rinst s = IntRet ret s_end /\
  s.vs_call_entry_fmp = f.cf_state.vs_fmp /\
  w2n s.vs_call_entry_fmp <= w2n s.vs_fmp /\
  bind_outputs f.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state f.cf_state s_end)) = SOME s' ==>
  s_end.vs_fmp = s.vs_fmp /\
  s_end.vs_call_entry_fmp = s.vs_call_entry_fmp /\
  s'.vs_fmp = f.cf_state.vs_fmp /\
  s'.vs_call_entry_fmp = f.cf_state.vs_call_entry_fmp /\
  w2n s'.vs_fmp <= w2n s_end.vs_fmp
Proof
  strip_tac >>
  gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs()] >>
  drule (SIMP_RULE (srw_ss()) [update_var_def]
    (Q.ISPEC `\s:venom_state. (s.vs_fmp,s.vs_call_entry_fmp)` bind_outputs_preserves)) >>
  simp[]
QED

Theorem restore_floor_enter_fields[local]:
  enters_block fn s t /\ inl_restore_floor fn lo s ==>
  t.vs_call_entry_fmp = s.vs_call_entry_fmp /\ inl_restore_floor fn lo t
Proof
  rw[enters_block_def, inl_restore_floor_def]
  >- (drule eval_phis_only_updates_vs_vars >>
      disch_then (mp_tac o Q.AP_TERM `\s. s.vs_call_entry_fmp`) >> simp[])
  >- (drule eval_phis_only_updates_vs_vars >>
      disch_then (mp_tac o Q.AP_TERM `\s. s.vs_fmp`) >> simp[]) >>
  fs[lookup_var_def] >>
  `MEM bb fn.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `FLOOKUP s_phi.vs_vars v = FLOOKUP s.vs_vars v` by
    (irule eval_phis_flookup_not_phi_output >>
     goal_assum (drule_at Any) >> rpt strip_tac >>
     `MEM inst (fn_insts fn)` by metis_tac[fn_insts_def, MEM_fn_insts_blocks_iff] >>
     `inst = alloc` by
       (qpat_x_assum `FILTER _ _ = [alloc]` (mp_tac o Q.AP_TERM `MEM inst`) >>
        simp[MEM_FILTER]) >> gvs[]) >>
  metis_tac[]
QED

Theorem o2_invoke_fmp_fields[local]:
  EVERY (o2_ptr_ok P) C.ctx_functions /\ i.inst_opcode = INVOKE /\
  step_inst fuel C i s = OK t ==>
  t.vs_fmp = s.vs_fmp /\ t.vs_call_entry_fmp = s.vs_call_entry_fmp
Proof
  strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  once_rewrite_tac[step_inst_def] >> simp[AllCaseEqs()] >> strip_tac >>
  `MEM callee_fn C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `o2_ptr_ok P callee_fn` by fs[EVERY_MEM] >>
  `EVERY (\j. j.inst_opcode <> RETFMP /\ j.inst_opcode <> DRET)
     (fn_insts callee_fn)` by
    (simp[EVERY_MEM] >> gen_tac >> strip_tac >> fs[o2_ptr_ok_def] >>
     qpat_x_assum `!inst. MEM inst (fn_insts callee_fn) ==> _` drule >>
     disch_then strip_assume_tac >> gvs[]) >>
  `ret.iret_adopt_fmp = NONE` by metis_tac[run_defs_no_adopt_fmp] >>
  drule (SIMP_RULE (srw_ss()) [update_var_def]
    (Q.ISPEC `\s:venom_state. (s.vs_fmp,s.vs_call_entry_fmp)` bind_outputs_preserves)) >>
  simp[adopt_return_fmp_def]
QED

Theorem noninvoke_entry_fmp[local]:
  i.inst_opcode <> INVOKE /\ step_inst fuel C i s = OK t ==>
  t.vs_call_entry_fmp = s.vs_call_entry_fmp
Proof
  strip_tac >> gvs[step_inst_non_invoke] >>
  Cases_on `is_terminator i.inst_opcode`
  >- (Cases_on `i.inst_opcode` >> gvs[is_terminator_def] >>
      gvs[step_inst_base_opcode_eqs, AllCaseEqs(), jump_to_def] >>
      pairarg_tac >> gvs[]) >>
  drule_all step_inst_base_preserves_all >> simp[]
QED

Theorem restore_floor_step_raw[local]:
  raw_reachable vs0 C fn i s /\ mem_inv raw_mem_ok C vs0 /\
  EVERY (o2_ptr_ok P) C.ctx_functions /\ inl_restore_floor fn lo s /\
  step_inst fuel C i s = OK t ==>
  t.vs_call_entry_fmp = s.vs_call_entry_fmp /\ inl_restore_floor fn lo t
Proof
  strip_tac >> drule raw_reachable_members >> strip_tac >>
  `o2_ptr_ok P fn` by fs[EVERY_MEM] >>
  `dalloca_no_wrap i s` by metis_tac[mem_inv_raw_reachable, raw_mem_ok_def] >>
  conj_tac
  >- (Cases_on `i.inst_opcode = INVOKE` >>
      metis_tac[o2_invoke_fmp_fields, noninvoke_entry_fmp]) >>
  fs[inl_restore_floor_def] >> conj_tac
  >- (Cases_on `i.inst_opcode = INVOKE`
      >- metis_tac[o2_invoke_fmp_fields] >>
      Cases_on `i.inst_opcode = SETFMP`
      >- (`pre_fmp_syntax_ok fn` by
            (fs[o2_ptr_ok_def] >>
             qpat_x_assum `!inst. MEM inst (fn_insts fn) ==> _` drule >> simp[]) >>
          drule_all pre_fmp_syntax_ok_restore >> strip_tac >>
          gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs(),
              eval_operand_def] >> metis_tac[]) >>
      Cases_on `i.inst_opcode = DALLOCA`
      >- (`pre_fmp_opcode i.inst_opcode` by simp[fmpRestoreCheckTheory.pre_fmp_opcode_def] >>
          drule_all inl_noninvoke_fmp_step >> decide_tac) >>
      `i.inst_opcode <> DRET` by
        (fs[o2_ptr_ok_def] >>
         qpat_x_assum `!inst. MEM inst (fn_insts fn) ==> _` drule >>
         disch_then strip_assume_tac >> gvs[]) >>
      `t.vs_fmp = s.vs_fmp` by
        metis_tac[taintAgreeTheory.step_inst_base_OK_fmp_frame, step_inst_non_invoke] >>
      simp[]) >>
  rpt strip_tac >> Cases_on `MEM v i.inst_outputs`
  >- (`i = alloc` by
        (qpat_x_assum `FILTER _ _ = [alloc]` (mp_tac o Q.AP_TERM `MEM i`) >>
         simp[MEM_FILTER]) >>
      gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs(),
          lookup_var_def, update_var_def, FLOOKUP_UPDATE]) >>
  `lookup_var v t = lookup_var v s` by
    (Cases_on `is_terminator i.inst_opcode` >>
     metis_tac[step_terminator_preserves_vars, step_preserves_non_output_vars]) >>
  metis_tac[]
QED

Theorem execution_prefix_restore_floor[local]:
  !C fn entry i s. execution_prefix C fn entry i s ==>
  !vs0 P.
    mem_inv raw_mem_ok C vs0 /\ EVERY (o2_ptr_ok P) C.ctx_functions /\
    (!j t. enters_block fn entry t /\ active_inst fn j t ==>
           raw_reachable vs0 C fn j t) /\
    inl_restore_floor fn (w2n entry.vs_call_entry_fmp) entry ==>
    raw_reachable vs0 C fn i s /\
    s.vs_call_entry_fmp = entry.vs_call_entry_fmp /\
    inl_restore_floor fn (w2n entry.vs_call_entry_fmp) s
Proof
  ho_match_mp_tac execution_prefix_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      metis_tac[restore_floor_enter_fields])
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> res_tac >>
      drule_all restore_floor_step_raw >> strip_tac >>
      conj_tac >- metis_tac[raw_reachable_next] >>
      conj_tac >- fs[] >>
      qpat_x_assum `inl_restore_floor fn _ post` mp_tac >>
      simp[inl_restore_floor_def, lookup_var_def] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> res_tac >>
  drule_all restore_floor_step_raw >> strip_tac >>
  conj_tac >- metis_tac[raw_reachable_block] >>
  drule_all restore_floor_enter_fields >> strip_tac >> fs[]
QED

Theorem frame_callee_fmp_floor:
  o1_ctx_shape_at ShapeO2 C /\
  mem_inv raw_mem_ok C vs0 /\
  EVERY (o2_ptr_ok P) C.ctx_functions /\
  frame_reachable F vs0 C (f::stk) PG G tn fn inst s ==>
  s.vs_call_entry_fmp = f.cf_state.vs_fmp /\
  w2n s.vs_call_entry_fmp <= w2n s.vs_fmp /\
  (!v d w. FILTER (\a. MEM v a.inst_outputs) (fn_insts fn) = [d] /\
           d.inst_opcode = DALLOCA /\ d.inst_outputs = [v] /\
           lookup_var v s = SOME w ==>
           w2n s.vs_call_entry_fmp <= w2n w)
Proof
  strip_tac >>
  `EVERY wf_function C.ctx_functions` by
    (simp[EVERY_MEM] >> metis_tac[dft_packet_shape_member_wf]) >>
  drule_all frame_reachable_prefix_stack >> strip_tac >>
  fs[matched_prefix_stack_def] >>
  `entry.vs_call_entry_fmp = f.cf_state.vs_fmp /\
   entry.vs_fmp = f.cf_state.vs_fmp /\ entry.vs_vars = FEMPTY` by
    gvs[setup_callee_def, AllCaseEqs()] >>
  `inl_restore_floor fn (w2n entry.vs_call_entry_fmp) entry` by
    simp[inl_restore_floor_def, lookup_var_def] >>
  `!j t. enters_block fn entry t /\ active_inst fn j t ==>
         raw_reachable vs0 C fn j t` by metis_tac[raw_reachable_callee] >>
  drule_all execution_prefix_restore_floor >> simp[inl_restore_floor_def] >>
  metis_tac[]
QED
