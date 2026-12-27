(* At the restored FMP cursor, a kept jump selects the same label on
   both sides. The states produced by jump_to remain separate. *)
Theory gasFocusFmpJumpPoint
Ancestors
  contextActiveInstProps[qualified] fmpStageOpBase fmpStageTermSimJump
  fmpStageRel fmpStageControl o1PassContract frameViewFacts
  ptrStaticDiscipline ptrDiscipline pointerConfinedDefs memLocDefs
  o1LowerDloadRelocationKernel frameRelocationGuardedValues
  contextCodegenRel venomWf venomWfProps venomExecProofs venomExecSemantics
  venomState venomInst passSimulationDefs cfgWf livenessProofs
  finite_map pred_set list

Theorem focus_fmp_jump_point:
  wf_function fn /\ make_ssa_input_ok fn /\ opaque_use_ok fn /\
  active_inst fn inst s /\ ~s.vs_halted /\ MEM inst.inst_opcode [JMP;JNZ;DJMP] /\
  ptr_use_static_ok P (fn_pv P fn) inst /\ FDOM G SUBSET fn_pv P fn /\
  taint_ok fn tn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  step_inst k C inst s = r /\ terminates r ==>
  ?lbl. r = OK (jump_to lbl s) /\
        !k'. step_inst k' C' inst t = OK (jump_to lbl t)
Proof
  strip_tac >> drule ptr_use_static_ok_o2 >> strip_tac >>
  `~t.vs_halted /\ s.vs_labels = t.vs_labels` by
    gvs[fmp_stage_rel_def, fmp_frame_rel_def] >>
  `MEM inst (fn_insts fn)` by
    metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  `inst.inst_opcode <> SETFMP /\ inst.inst_opcode <> PHI` by gvs[MEM] >>
  `!op x. MEM op inst.inst_operands /\ eval_operand op s = SOME x ==>
          eval_operand op t = SOME x` by
    (rpt strip_tac >>
     `op_prov G op = NONE /\ op_taint tn op = {}` by
       (drule_all jump_operand_static_clean >> simp[]) >>
     `!v. op = Var v ==> ~retpc_var fn v` by
       (gen_tac >> disch_then SUBST_ALL_TAC >> irule ordinary_operand_not_retpc >>
        simp[] >> qexists_tac `inst` >> gvs[MEM]) >>
     drule_all fmp_stage_operand_point >> simp[fmp_value_rel_def] >>
     metis_tac[ld_value_agree_clean]) >>
  irule jump_success_transport >> simp[] >> metis_tac[]
QED
