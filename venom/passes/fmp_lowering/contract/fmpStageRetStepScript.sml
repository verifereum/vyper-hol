(*
 * A related RET in FmpLowering's stage simulation returns the source's
 * values: RET is kept, its front operands are untainted and carry no
 * provenance, so they evaluate equally on both sides, and neither side
 * adopts an FMP.
 *
 * TOP-LEVEL:
 *   fmp_stage_ret_step  - a related RET returns the same values
 *)
Theory fmpStageRetStep
Ancestors
  decodeStopReach decodeAbortDefs contextActiveInstProps
  o1LowerDloadOpaque ptrStaticDiscipline pointerConfinedDefs memLocDefs pred_set
  fmpStageOpBaseActual fmpStepStructural fmpStepLayout fmpLowerDefs
  fmpStageFocus fmpStageOpBase fmpStageControl fmpStageRel passSharedProps runInstsProps
  venomWf o1PassContract ptrDiscipline contextCodegenRel analysisSimDefs
  venomExecSemantics venomState venomInst finite_map list rich_list
  fmpLowerProps fmpLowerIndexedProps dftGasToListReachBoundary

Theorem fmp_run_ret_clean:
  ptr_use_static_o2_ok P pv inst /\ inst.inst_opcode = RET /\
  FDOM G SUBSET pv /\ MEM op inst.inst_operands ==>
  op_prov G op = NONE
Proof
  strip_tac >> Cases_on `op` >> simp[op_prov_def] >>
  rename1 `MEM (Var v) inst.inst_operands` >>
  `v NOTIN pv` by
    (strip_tac >> gvs[ptr_use_static_o2_ok_def, ptr_addr_only_def, is_pointer_preserving_op_def,
       mem_read_ops_def, mem_write_ops_def] >> metis_tac[]) >>
  fs[SUBSET_DEF, FLOOKUP_DEF] >> metis_tac[]
QED

Theorem fmp_run_operand_defined:
  fmp_env_rel sm fn live G tv s t /\ s.vs_labels = t.vs_labels /\
  IS_SOME (eval_operand op s) ==> IS_SOME (eval_operand op t)
Proof
  strip_tac >> Cases_on `op` >>
  gvs[eval_operand_def, lookup_var_def, fmp_env_rel_def] >>
  metis_tac[optionTheory.IS_SOME_EXISTS]
QED

Theorem fmp_stage_ret_facts:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  inst.inst_opcode = RET ==>
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\
  taint_ok fn tn inst s /\
  ?P. ptr_use_static_o2_ok P (fn_pv P fn) inst /\ FDOM G SUBSET fn_pv P fn
Proof
  strip_tac >>
  `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn inst s /\
    ~decode_stop G tn fn s` by
    (irule decodeStopReachTheory.frame_reachable_while_not_decode_stop >>
     gvs[MEM, decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def] >>
     metis_tac[]) >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  fs[o1_fn_shape_def, unitShapeDefsTheory.fn_shape_ok_def, make_ssa_input_ok_def] >>
  `ptr_use_static_o2_ok P (fn_pv P fn) inst` by
    (irule fmp_static_use_retained >> fs[EVERY_MEM, MEM]) >>
  drule fmp_stage_prov_support >> disch_then (qspec_then `P` mp_tac) >>
  simp[] >> metis_tac[]
QED

Triviality fmp_frame_ret_front_operand_at:
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\
  taint_ok fn tn inst s /\ active_inst fn inst s /\
  ptr_use_static_o2_ok P (fn_pv P fn) inst /\ FDOM G SUBSET fn_pv P fn /\
  inst.inst_opcode = RET /\ inst.inst_operands <> [] /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  MEM op (FRONT inst.inst_operands) /\ eval_operand op s = SOME x ==>
  eval_operand op t = SOME x
Proof
  strip_tac >>
  `MEM inst (fn_insts fn)` by metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  `MEM op inst.inst_operands` by metis_tac[rich_listTheory.MEM_FRONT_NOT_NIL] >>
  `!v. op = Var v ==> ~retpc_var fn v` by
    metis_tac[o1LowerDloadOpaqueTheory.ret_front_non_retpc] >>
  `op_prov G op = NONE` by metis_tac[fmp_run_ret_clean] >>
  `op_taint tn op = {}` by metis_tac[o1LowerDloadGhostTheory.ret_operand_untainted] >>
  `inst.inst_opcode <> SETFMP /\ inst.inst_opcode <> PHI` by simp[] >>
  drule_all fmp_frame_operand_at >> simp[] >> strip_tac >>
  gvs[fmp_value_rel_def, o1LowerDloadRelocationKernelTheory.ld_value_agree_def,
      word_agree_except_bits] >>
  simp[fcpTheory.CART_EQ]
QED

(* Why: fmp_stage_result's RET case.  RET returns its front operands,
   which carry no provenance (no pointer reaches RET: ptr_use_static_o2_ok)
   and no taint (taint_ok) and aren't the return pc (opaque_use_ok), so
   the relation makes them equal; RET changes no state. *)
Theorem fmp_frame_ret_step_at:
  wf_function fn /\ all_reachable fn /\ opaque_use_ok fn /\
  taint_ok fn tn inst s /\ active_inst fn inst s /\
  ptr_use_static_o2_ok P (fn_pv P fn) inst /\ FDOM G SUBSET fn_pv P fn /\
  inst.inst_opcode = RET /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  step_inst k C inst s = IntRet ir s1 ==>
  s1 = s /\ ir.iret_adopt_fmp = NONE /\
  ?jr. (!k'. step_inst k' C' inst t = IntRet jr t) /\
       jr.iret_values = ir.iret_values /\ jr.iret_adopt_fmp = NONE
Proof
  strip_tac >>
  `step_inst_base inst s = IntRet ir s1` by
    (qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >> gvs[step_inst_non_invoke]) >>
  `?vals. eval_operands inst.inst_operands s = SOME vals /\ vals <> []` by
    (qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
     simp[step_inst_base_def] >>
     Cases_on `eval_operands inst.inst_operands s` >> simp[] >>
     rename1 `SOME vals` >> Cases_on `vals` >> simp[]) >>
  `inst.inst_operands <> []` by (strip_tac >> gvs[eval_operands_def]) >>
  `!op. MEM op inst.inst_operands ==> IS_SOME (eval_operand op s)` by
    (`IS_SOME (eval_operands inst.inst_operands s)` by simp[] >>
     fs[eval_operands_IS_SOME_EVERY, EVERY_MEM]) >>
  `?live. fmp_env_rel sm fn live G tn.t_var s t /\ s.vs_labels = t.vs_labels` by
    (qpat_x_assum `fmp_frame_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[fmp_frame_rel_at_def] >> metis_tac[]) >>
  `!op. MEM op inst.inst_operands ==>
     (IS_SOME (eval_operand op s) <=> IS_SOME (eval_operand op t))` by
    metis_tac[fmp_run_operand_defined] >>
  `!op. MEM op (FRONT inst.inst_operands) ==>
     eval_operand op s = eval_operand op t` by
    (rpt strip_tac >>
     `IS_SOME (eval_operand op s)` by metis_tac[rich_listTheory.MEM_FRONT_NOT_NIL] >>
     Cases_on `eval_operand op s` >> gvs[] >>
     metis_tac[fmp_frame_ret_front_operand_at]) >>
  drule_all o1LowerDloadOpaqueTheory.ret_front_transfer >> strip_tac >>
  gvs[] >> qexists `jr` >> gvs[step_inst_non_invoke]
QED

Theorem fmp_stage_ret_step:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  inst.inst_opcode = RET /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  step_inst k C inst s = IntRet ir s1 ==>
  s1 = s /\ ir.iret_adopt_fmp = NONE /\
  ?jr. (!k'. step_inst k' C' inst t = IntRet jr t) /\
       jr.iret_values = ir.iret_values /\ jr.iret_adopt_fmp = NONE
Proof
  strip_tac >>
  drule_all fmp_stage_ret_facts >> strip_tac >>
  fs[fmp_stage_rel_focus_iff, fmp_focus_rel_at_def] >>
  drule_all fmp_frame_ret_step_at >> simp[]
QED
