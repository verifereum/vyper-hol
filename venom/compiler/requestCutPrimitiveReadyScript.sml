Theory requestCutPrimitiveReady
Ancestors
  stackPlanGen stackPlanTypes asmIR unitShapeDefs
  venomExecProofs venomExecSemantics venomState venomInst venomWf
  logEmitSim list rich_list words option
Libs
  stepInstBaseLib

(* Ordinary instruction evaluation is total on its actual stack operands.
   Parameters use the separate entry-frame transition. *)
Theorem request_cut_primitive_no_error:
  inst_wf inst /\ inst_shape_ok inst /\ codegen_ready_inst inst /\
  ~is_param_opcode inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
  inst.inst_opcode <> PHI /\
  (inst.inst_opcode = RET ==> inst.inst_operands <> []) /\
  EVERY (\op. IS_SOME (eval_operand op s)) (compute_operands inst) ==>
  step_inst fuel C inst s <> Error err
Proof
  strip_tac >> simp[step_inst_non_invoke] >>
  Cases_on `inst.inst_opcode = JMP`
  >- (gvs[inst_wf_def] >> stepInstBaseLib.with_opcode_clause simp) >>
  Cases_on `inst.inst_opcode = JNZ`
  >- (gvs[inst_wf_def, inst_shape_ok_def, label_positions_ok_def] >>
      `case c of Label _ => F | _ => T` by
        (Cases_on `c` >> gvs[is_label_operand_def]) >>
      fs[compute_operands_def, get_non_label_operands_def] >>
      Cases_on `eval_operand c s` >> gvs[] >>
      stepInstBaseLib.with_opcode_clause simp >> IF_CASES_TAC >> simp[]) >>
  Cases_on `inst.inst_opcode = LOG`
  >- (gvs[inst_wf_def, compute_operands_def] >>
      `EVERY (\op. IS_SOME (eval_operand op s)) (REVERSE rest)` by simp[EVERY_REVERSE] >>
      `LENGTH (REVERSE rest) = w2n tc + 2` by simp[] >>
      Cases_on `REVERSE rest` >> gvs[] >>
      rename1 `REVERSE rest = off_op :: tail` >> Cases_on `tail` >> gvs[] >>
      rename1 `REVERSE rest = off_op :: size_op :: topics` >>
      `IS_SOME (eval_operands topics s)` by simp[eval_operands_IS_SOME_EVERY] >>
      Cases_on `eval_operand off_op s` >> gvs[] >>
      Cases_on `eval_operand size_op s` >> gvs[] >>
      Cases_on `eval_operands topics s` >> gvs[] >>
      stepInstBaseLib.with_opcode_clause simp >> IF_CASES_TAC >> simp[]) >>
  Cases_on `inst.inst_opcode = INITIAL_FMP`
  >- (gvs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
      stepInstBaseLib.with_opcode_clause simp) >>
  `~is_pre_codegen_opcode inst.inst_opcode /\
   inst.inst_opcode <> DJMP /\ inst.inst_opcode <> OFFSET` by
    fs[codegen_ready_inst_def, inst_shape_ok_def] >>
  (* Stack order may differ, but readiness only depends on membership. *)
  `EVERY (\op. IS_SOME (eval_operand op s)) inst.inst_operands` by
    fs[compute_operands_def, EVERY_MEM, MEM_python_stack_operands] >>
  Cases_on `inst.inst_opcode = RET`
  >- (gvs[] >>
      `IS_SOME (eval_operands inst.inst_operands s)` by simp[eval_operands_IS_SOME_EVERY] >>
      Cases_on `eval_operands inst.inst_operands s` >> gvs[] >>
      rename1 `eval_operands inst.inst_operands s = SOME vals` >>
      `vals <> []` by (strip_tac >> drule eval_operands_length >> gvs[]) >>
      Cases_on `vals` >> gvs[] >> stepInstBaseLib.with_opcode_clause simp) >>
  map_every (fn pat => qpat_x_assum pat kall_tac)
    [`EVERY _ (compute_operands inst)`, `inst_shape_ok inst`, `codegen_ready_inst inst`] >>
  Cases_on `inst.inst_opcode` >>
  gvs[is_pre_codegen_opcode_def, is_unlowered_fmp_opcode_def,
      is_unlowered_internal_call_opcode_def, is_raw_fmp_opcode_def, is_param_opcode_def] >>
  qpat_x_assum `inst_wf inst` mp_tac >> simp[inst_wf_def] >> strip_tac >>
  gvs[LENGTH_EQ_NUM_compute] >>
  rpt (qpat_x_assum `IS_SOME (eval_operand _ _)`
       (strip_assume_tac o REWRITE_RULE [IS_SOME_EXISTS])) >>
  stepInstBaseLib.with_opcode_clause (fn cs => asm_simp_tac bool_ss cs) >>
  simp[exec_pure1_def, exec_pure2_def, exec_pure3_def,
       exec_read0_def, exec_read1_def, exec_write2_def, exec_gas_def,
       exec_ext_call_def, exec_delegatecall_def, exec_create_def,
       eval_operands_def, pairTheory.ELIM_UNCURRY] >>
  gvs[AllCaseEqs()]
QED

(*
Resume request_cut_primitive_no_error[branch]:
  gvs[inst_wf_def, inst_shape_ok_def, label_positions_ok_def] >>
  `case c of Label _ => F | _ => T` by
    (Cases_on `c` >> gvs[is_label_operand_def]) >>
  fs[compute_operands_def, get_non_label_operands_def] >>
  Cases_on `eval_operand c s` >> gvs[] >>
  stepInstBaseLib.with_opcode_clause (fn cs => simp cs) >>
  IF_CASES_TAC >> simp[]
QED
*)

(*
Resume request_cut_primitive_no_error[log]:
  gvs[inst_wf_def, compute_operands_def] >>
  `EVERY (\op. IS_SOME (eval_operand op s)) (REVERSE rest)` by simp[EVERY_REVERSE] >>
  `LENGTH (REVERSE rest) = w2n tc + 2` by simp[] >>
  Cases_on `REVERSE rest` >> gvs[] >>
  Cases_on `t` >> gvs[] >>
  `IS_SOME (eval_operands t' s)` by simp[eval_operands_IS_SOME_EVERY] >>
  Cases_on `eval_operand h s` >> gvs[] >>
  Cases_on `eval_operand h' s` >> gvs[] >>
  Cases_on `eval_operands t' s` >> gvs[] >>
  stepInstBaseLib.with_opcode_clause (fn cs => simp (cs @ [eval_operand_def])) >>
  IF_CASES_TAC >> simp[]
QED
*)

(*
Resume request_cut_primitive_no_error[ret]:
  `IS_SOME (eval_operands inst.inst_operands s)` by simp[] >>
  Cases_on `eval_operands inst.inst_operands s` >> gvs[] >>
  `x <> []` by (strip_tac >> drule eval_operands_length >> gvs[]) >>
  Cases_on `x` >> gvs[] >>
  stepInstBaseLib.with_opcode_clause (fn cs => simp cs)
QED
*)

Finalise request_cut_primitive_no_error

Triviality cover_eval_operands_nil:
  eval_operands ops s = SOME [] <=> ops = []
Proof
  Cases_on `ops` >> simp[eval_operands_def] >>
  rpt CASE_TAC >> gvs[]
QED

fun cover_expand_opcode eq =
  let
    val lemma = stepInstBaseLib.opcode_clause (rhs (concl eq))
    val wellformed =
      REWRITE_CONV [inst_wf_def, eq, opcode_case_def] ``inst_wf inst``
  in
    PURE_ONCE_REWRITE_TAC [MATCH_MP lemma eq] >>
    qpat_x_assum `inst_wf inst` (strip_assume_tac o REWRITE_RULE [wellformed])
  end;

val cover_noerror_finish =
  gvs[LENGTH_EQ_NUM_compute, DISJ_IMP_THM, FORALL_AND_THM,
    exec_pure1_def, exec_pure2_def, exec_pure3_def, exec_read0_def, exec_read1_def,
    exec_write2_def, exec_gas_def, exec_alloca_def, exec_ext_call_def,
    exec_delegatecall_def, exec_create_def, LET_THM,
    eval_operands_def, stackPlanTypesTheory.is_label_operand_def] >>
  rpt (CASE_TAC >> gvs[cover_eval_operands_nil, eval_operands_def, eval_operand_def]);

Theorem cover_noninvoke_noerror:
  inst_wf inst /\ label_positions_ok inst /\
  ~MEM inst.inst_opcode [INVOKE; PHI; DRET; DJMP] /\
  (inst.inst_opcode = RET ==> inst.inst_operands <> []) /\
  (!idx. MEM inst.inst_opcode [PARAM; FMP_PARAM] /\ inst.inst_operands = [Lit idx] ==>
     w2n idx < LENGTH s.vs_params) /\
  (!op. MEM op inst.inst_operands /\
     (~MEM inst.inst_opcode [JMP; JNZ] \/ ~is_label_operand op) ==>
     IS_SOME (eval_operand op s)) ==>
  step_inst fuel C inst s <> Error err
Proof
  strip_tac >>
  `~MEM inst.inst_opcode [JMP; JNZ] ==> IS_SOME (eval_operands inst.inst_operands s)` by
    (strip_tac >> simp[eval_operands_IS_SOME_EVERY, EVERY_MEM]) >>
  `!c l1 l2. inst.inst_opcode = JNZ /\ inst.inst_operands = [c; Label l1; Label l2] ==>
      IS_SOME (eval_operand c s)` by
    (rpt strip_tac >>
     qpat_assum `label_positions_ok inst` mp_tac >>
     qpat_assum `inst.inst_opcode = JNZ` (fn op_eq =>
       qpat_assum `inst.inst_operands = [c; Label l1; Label l2]` (fn args =>
         simp_tac (srw_ss()) [label_positions_ok_def,op_eq,args])) >>
     strip_tac >>
     qpat_assum `!op. MEM op inst.inst_operands /\ _ ==> _`
       (qspec_then `c` mp_tac) >> simp[]) >>
  `inst.inst_opcode <> INVOKE` by fs[] >>
  simp_tac (srw_ss()) [step_inst_non_invoke, ASSUME ``inst.inst_opcode <> INVOKE``] >>
  (* Keep the evaluator cases separate for the kernel's tactic budget. *)
  Cases_on `inst.inst_opcode`
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >>
      `!op. MEM op rest ==> IS_SOME (eval_operand op s)` by simp[] >>
      `0 < LENGTH (REVERSE (rest:operand list)) /\ 1 < LENGTH (REVERSE rest)` by
        (qpat_assum `LENGTH rest = w2n tc + 2` mp_tac >>
         simp_tac (srw_ss()) [] >> decide_tac) >>
      `IS_SOME (eval_operand (EL 0 (REVERSE rest)) s) /\
       IS_SOME (eval_operand (EL 1 (REVERSE rest)) s)` by
        (qpat_assum `!op. MEM op rest ==> _` mp_tac >>
         qpat_assum `0 < LENGTH (REVERSE (rest:operand list))` mp_tac >>
         qpat_assum `1 < LENGTH (REVERSE (rest:operand list))` mp_tac >>
         POP_ASSUM_LIST (K all_tac) >> metis_tac[EL_MEM, MEM_REVERSE]) >>
      `IS_SOME (eval_operands (DROP 2 (REVERSE rest)) s)` by
        (qpat_assum `!op. MEM op rest ==> _` mp_tac >>
         POP_ASSUM_LIST (K all_tac) >>
         simp[eval_operands_IS_SOME_EVERY, EVERY_MEM, MEM_DROP] >>
         rpt strip_tac >>
         `MEM (EL (m + 2) (REVERSE rest)) (REVERSE (rest:operand list))` by
           (MATCH_MP_TAC EL_MEM >> simp[]) >>
         qpat_assum `!op. MEM op rest ==> _`
           (qspec_then `EL (m + 2) (REVERSE (rest:operand list))` mp_tac) >>
         fs[]) >>
      gvs[LET_THM] >>
      rpt (CASE_TAC >> gvs[]))
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
  >- (qpat_assum `inst.inst_opcode = _` cover_expand_opcode >> cover_noerror_finish)
QED
