(* Pointwise RET constructor for the bounded FMP simulation.  No whole-run
   stage context is assumed; the bounded caller supplies the current facts. *)
Theory gasFocusFmpRetPoint
Ancestors fmpStageOpBase[qualified] fmpStageRetStep[qualified]
  fmpStageRel fmpStageControl fmpStageOpCode fmpLowerDefs fmpLowerProps
  o1LowerDloadOpaque o1LowerDloadGhost ptrStaticDiscipline
  pointerConfinedDefs memLocDefs pred_set finite_map list rich_list
  livenessProofs cfgHelpers fmpWfDefs contextCodegenRel
  venomExecSemantics venomState venomInst venomWf passSharedProps
  runInstsProps analysisSimDefs o1PassContract ptrDiscipline

Theorem fmp_focus_ret_point:
  wf_function fn /\ make_ssa_input_ok fn /\ opaque_use_ok fn /\
  active_inst fn inst s /\ inst.inst_opcode = RET /\
  ptr_use_static_ok P (fn_pv P fn) inst /\
  FDOM G SUBSET fn_pv P fn /\ taint_ok fn tn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  step_inst k C inst s = IntRet ir s1 ==>
  s1 = s /\ ir.iret_adopt_fmp = NONE /\
  ?q jr.
    (q = t.vs_inst_idx \/ q = SUC t.vs_inst_idx \/ SUC q = t.vs_inst_idx) /\
    active_inst fn' inst (t with vs_inst_idx := q) /\
    (!k'. step_inst k' C' inst (t with vs_inst_idx := q) =
          IntRet jr (t with vs_inst_idx := q)) /\
    jr.iret_values = ir.iret_values /\ jr.iret_adopt_fmp = NONE
Proof
  strip_tac >>
  `active_inst fn' inst t` by
    (irule fmp_stage_target_inst_from_layout >> simp[MEM, fmpRestoreCheckTheory.pre_fmp_opcode_def] >>
     qexistsl_tac [`C'`, `D`, `G`, `PG`, `eom`, `fmp0`, `fn`, `lo`,
                   `raw0`, `T`, `s`, `sm`, `stk`, `tn`, `ts`] >>
     fs[MEM, fmpRestoreCheckTheory.pre_fmp_opcode_def]) >>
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
    (qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[NoAsms, fmp_stage_rel_def, fmp_frame_rel_def, LET_THM] >> metis_tac[]) >>
  `!op. MEM op inst.inst_operands ==>
     (IS_SOME (eval_operand op s) <=> IS_SOME (eval_operand op t))` by
    metis_tac[fmpStageRetStepTheory.fmp_run_operand_defined] >>
  `MEM inst (fn_insts fn)` by
    (qpat_assum `active_inst fn inst s` mp_tac >>
     simp[NoAsms, active_inst_def, fn_insts_def, fn_insts_blocks_MEM] >>
     metis_tac[MEM_EL]) >>
  `!op. MEM op (FRONT inst.inst_operands) ==>
     eval_operand op s = eval_operand op t` by
    (rpt strip_tac >>
     `MEM op inst.inst_operands` by metis_tac[MEM_FRONT_NOT_NIL] >>
     `?x. eval_operand op s = SOME x` by metis_tac[optionTheory.IS_SOME_EXISTS] >>
     `!v. op = Var v ==> ~retpc_var fn v` by metis_tac[ret_front_non_retpc] >>
     `inst.inst_opcode <> PHI /\ inst.inst_opcode <> SETFMP` by simp[] >>
     drule_all fmpStageOpBaseTheory.fmp_stage_operand_point >> strip_tac >>
     `op_prov G op = NONE` by metis_tac[fmpStageRetStepTheory.fmp_run_ret_clean, ptr_use_static_ok_o2] >>
     `op_taint tn op = {}` by metis_tac[ret_operand_untainted] >>
     gvs[fmp_value_rel_def, o1LowerDloadRelocationKernelTheory.ld_value_agree_def,
         word_agree_except_bits] >>
     simp[fcpTheory.CART_EQ]) >>
  drule_all ret_front_transfer >> strip_tac >>
  gvs[] >> qexistsl_tac [`t.vs_inst_idx`, `jr`] >>
  simp[step_inst_non_invoke, venom_state_accfupds]
QED
