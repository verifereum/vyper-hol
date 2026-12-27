Theory fmpStageTermSimBasic
Ancestors
  fmpStageOpBase fmpStageRel fmpStageFocus fmpStageOpSimMemSupport
  ptrDiscipline ptrStaticDiscipline o1PassContract
  dftGasRequestObservation concretizePtrObservationInterface
  contextActiveInstProps finite_map words passSharedFrame
  o1LowerDloadShared contextCodegenRel venomExecSemantics venomState venomInst
  pred_set list pointerConfinedDefs memLocDefs unitShapeDefs passSimulationDefs

Theorem fmp_frame_stop_sink:
  taint_within F D C vs /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ld_shared_agree D s.vs_call_ctx.cc_address tn s t /\
  s.vs_returndata = t.vs_returndata /\
  (inst.inst_opcode = STOP \/ inst.inst_opcode = SINK) /\
  step_inst fuel C inst s = Halt s1 ==>
  ?t1. step_inst fuel C' inst t = Halt t1 /\
       dead_result_rel D (Halt s1) (Halt t1)
Proof
  strip_tac >>
  `inst.inst_opcode <> INVOKE` by gvs[] >>
  `final_taint F vs C s1 (step_taint inst s s1 tn) (ret_taint tn inst s)` by
    (simp[final_taint_def] >> metis_tac[]) >>
  `(step_taint inst s s1 tn).t_stor SUBSET
      D.d_stor s1.vs_call_ctx.cc_address
        (s1.vs_accounts s1.vs_call_ctx.cc_address).storage /\
   (step_taint inst s s1 tn).t_trans SUBSET
      D.d_trans s1.vs_call_ctx.cc_address
        (s1.vs_transient s1.vs_call_ctx.cc_address) /\
   (step_taint inst s s1 tn).t_imm SUBSET D.d_imm s1.vs_immutables` by
    (fs[taint_within_def] >> metis_tac[]) >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  simp[step_inst_non_invoke] >>
  asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >> strip_tac >> gvs[] >>
  (simp[step_inst_non_invoke] >>
   asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
   irule (Q.INST [`A` |-> `s.vs_call_ctx.cc_address`,
                  `tn` |-> `tn`, `R` |-> `{}`] ld_shared_halt_result) >>
   gvs[halt_state_def, set_returndata_def, step_taint_def, store_taint_def,
       adopt_reset_def, imm_taint_def, ret_taint_def, ld_shared_agree_def] >>
   qexists_tac `tn` >> simp[])
QED

Theorem fmp_abort_requests:
  ld_shared_agree D s.vs_call_ctx.cc_address tn s t /\
  inst.inst_opcode <> INVOKE /\
  step_inst k C inst s = Abort a se /\ step_inst k' C' inst t = Abort a' te ==>
  LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
Proof
  strip_tac >>
  `se.vs_requests = s.vs_requests /\ te.vs_requests = t.vs_requests` by
    metis_tac[step_inst_abort_requests] >>
  fs[ld_shared_agree_def]
QED

Theorem ptr_static_o2_terminal_length_prov[local]:
  ptr_use_static_o2_ok P pv inst /\ FDOM G SUBSET pv /\
  (inst.inst_opcode = RETURN \/ inst.inst_opcode = REVERT) /\
  inst.inst_operands = [addr;lenop] ==>
  op_prov G lenop = NONE
Proof
  strip_tac >> Cases_on `lenop` >> simp[op_prov_def] >>
  rename1 `FLOOKUP G v = NONE` >>
  Cases_on `FLOOKUP G v` >> simp[] >>
  `v IN FDOM G` by fs[FLOOKUP_DEF] >>
  `v IN pv` by fs[pred_setTheory.SUBSET_DEF] >>
  qpat_x_assum `ptr_use_static_o2_ok _ _ _` mp_tac >>
  simp[ptr_use_static_o2_ok_def, ptr_addr_only_def, is_pointer_preserving_op_def,
       mem_read_ops_def, mem_write_ops_def] >>
  qexists_tac `v` >> Cases_on `addr = Var v` >> gvs[]
QED

Theorem fmp_focus_revert_abort:
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\ active_inst fn inst s /\
  fmp_focus_rel_at infos ctx runner seed D sm fmp0 raw0 eom eb elo lo
    restored fn fn' PG G tn s t floor /\
  lo < dimword (:256) /\ access_ok (fmp_memory_ceiling eom floor) G fn inst s /\
  taint_ok fn tn inst s /\ ptr_use_static_o2_ok P (fn_pv P fn) inst /\
  FDOM G SUBSET fn_pv P fn /\ ~in_revert_forward fn s /\
  inst.inst_opcode = REVERT /\ step_inst fuel C inst s = Abort Revert_abort se ==>
  ?te. step_inst fuel C' inst t = Abort Revert_abort te /\
       te.vs_returndata = se.vs_returndata /\
       LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
Proof
  strip_tac >> fs[fmp_focus_rel_at_def] >>
  qpat_x_assum `step_inst fuel C inst s = _` mp_tac >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  rename1 `inst.inst_operands = [addr; sizeop]` >>
  rename1 `eval_operand addr s = SOME x` >>
  rename1 `eval_operand sizeop s = SOME len` >>
  `op_prov G sizeop = NONE` by metis_tac[ptr_static_o2_terminal_length_prov] >>
  `op_taint tn sizeop = {} /\ op_taint tn addr = {}` by
    (fs[taint_ok_def] >> metis_tac[]) >>
  `MEM sizeop inst.inst_operands /\ (!v. ~retpc_use_ok inst v)` by
    simp[retpc_use_ok_def] >>
  `!v. sizeop = Var v ==> ~retpc_var fn v` by
    metis_tac[opaque_use_ok_retpc_use, active_inst_mem_fn_insts] >>
  `eval_operand sizeop t = SOME len` by
    (`inst.inst_opcode <> PHI /\ inst.inst_opcode <> SETFMP /\ MEM sizeop inst.inst_operands` by simp[] >>
     drule_all fmp_frame_operand_at >> simp[] >>
     metis_tac[fmpStagePointRangesTheory.fmp_mem_value_clean]) >>
  `?ops. mem_read_ops inst = SOME ops /\ ops.iao_ofst = addr` by simp[mem_read_ops_def] >>
  `MEM addr inst.inst_operands /\ ~MEM inst.inst_opcode [MLOAD; ILOAD; MCOPY; RETURN] /\
    MEM (w2n x,w2n len) (source_memory_read_ranges inst s)` by
    simp[source_memory_read_ranges_def, memory_range_of_operands_def] >>
  drule_all fmp_frame_clean_read >> strip_tac >>
  gvs[GSYM read_memory_def, revert_state_def, set_returndata_def, ld_shared_agree_def]
QED

Theorem basic_revert_operand[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
  inst.inst_opcode = REVERT /\ MEM op inst.inst_operands /\
  eval_operand op s = SOME x ==>
  ?y. eval_operand op t = SOME y
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `!v. op = Var v ==> ~retpc_var fn v` by
    (rpt strip_tac >>
     `opaque_use_ok fn` by fs[o1_fn_shape_def, fn_shape_ok_def] >>
     gvs[] >> drule_all opaque_use_ok_retpc_use >> simp[retpc_use_ok_def]) >>
  `inst.inst_opcode <> SETFMP /\ inst.inst_opcode <> PHI` by simp[] >>
  metis_tac[fmp_stage_operand]
QED

Theorem fmp_stage_basic_result:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ MEM inst.inst_opcode [STOP; SINK; REVERT; INVALID] /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
  step_inst k C inst s = r /\ terminates r ==>
  ?k' r'. step_inst k' C' inst t = r' /\
    case r of
      OK s1 => s1.vs_halted /\
               ?t1. r' = OK t1 /\ t1.vs_halted /\
                    dead_result_rel D (Halt s1) (Halt t1)
    | Halt se => dead_result_rel D r r'
    | Abort ab se => dead_result_rel D r r'
    | _ => F
Proof
  strip_tac >>
  `~t.vs_halted` by fs[fmp_stage_rel_def] >>
  Cases_on `inst.inst_opcode = STOP \/ inst.inst_opcode = SINK`
  >- (`?s1. r = Halt s1` by
        (fs[] >> qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
         simp[step_inst_non_invoke] >>
         asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
         metis_tac[]) >>
      gvs[fmp_stage_ctx_def, o1_inv_def, o1_static_inv_def, fmp_stage_rel_def] >>
      metis_tac[fmp_frame_stop_sink]) >>
  `inst.inst_opcode = REVERT ==>
   !op x. MEM op inst.inst_operands /\ eval_operand op s = SOME x ==>
     ?y. eval_operand op t = SOME y` by
    (rpt strip_tac >> irule basic_revert_operand >> metis_tac[]) >>
  fs[MEM] >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs()] >>
  strip_tac >> gvs[terminates_def] >>
  simp[dead_result_rel_def, AllCaseEqs()] >>
  `?a. eval_operand off_op t = SOME a` by metis_tac[] >>
  `?b. eval_operand sz_op t = SOME b` by metis_tac[] >>
  simp[]
QED
