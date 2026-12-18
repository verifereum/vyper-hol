Theory o1MakeSsaArity
Ancestors
  o1PassContract venomExecSemantics venomWf venomInst fmpAnalysisProps
  fmpCanonicalUserParam fmpStepBridge concretizeStageLookup fmpLowerDefs
  fmpRestoreErase fmpRestoreEraseShape fmpRestoreEraseProps fmpStageCallArity
  o1ScheduleDecompHelpers fmpRestoreCheck words list callLayoutDefs

Theorem fmp_stage_unsealed_param_bound:
  ctx_pass_stage rp (CFP_Simple VP_FmpLowering) view C C' /\
  fmp_free_ctx C /\ lookup_function name C.ctx_functions = SOME callee /\
  MEM param (fn_insts callee) /\
  (param.inst_opcode = PARAM \/ param.inst_opcode = FMP_PARAM) /\
  param.inst_operands = [Lit idx] ==>
  w2n idx < LENGTH (fn_user_param_insts callee)
Proof
  strip_tac >>
  `MEM callee C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `callee.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok callee` by
    (qpat_x_assum `fmp_free_ctx C` mp_tac >>
     simp[fmp_free_ctx_def, EVERY_MEM] >>
     disch_then (qspec_then `callee` mp_tac) >> simp[]) >>
  `param.inst_opcode = PARAM` by
    (fs[pre_fmp_syntax_ok_def, EVERY_MEM] >>
     qpat_x_assum `!i. MEM i (fn_insts callee) ==> _`
       (qspec_then `param` mp_tac) >>
     gvs[pre_fmp_opcode_def]) >>
  drule_all ctx_pass_stage_lookup >> strip_tac >>
  drule fmp_fn_pass_step_result >> strip_tac >>
  `(strip_dalloca_restores callee).fn_fmp_signature = NONE` by
    simp[strip_dalloca_restores_def] >>
  `canonical_param_prefix (strip_dalloca_restores callee)` by
    (qpat_x_assum `fmp_lower_function _ _ _ = _` mp_tac >>
     simp[fmp_lower_function_def, AllCaseEqs()] >> strip_tac >>
     gvs[fmp_lower_function_with_info_def, fmp_lower_input_def, AllCaseEqs()]) >>
  `MEM param (fn_insts (strip_dalloca_restores callee))` by
    simp[strip_dalloca_restores_insts, MEM_FILTER] >>
  drule_all canonical_user_param_index >> simp[fmp_strip_user_params] >>
  strip_tac >> gvs[] >>
  mp_tac (Q.SPEC `j` (INST_TYPE [alpha |-> ``:256``] word_n2w_le2)) >>
  strip_tac >> fs[] >> decide_tac
QED

Theorem fmp_stage_input_invoke_param_arity:
  ctx_pass_stage rp (CFP_Simple VP_FmpLowering) (o1_walk_view rp 3) C C' /\
  fmp_free_ctx C /\ o1_ctx_shape C ==>
  ctx_invoke_param_arity_ok C
Proof
  simp[ctx_invoke_param_arity_ok_def] >> rpt strip_tac >>
  `ALL_DISTINCT (MAP (\f. f.fn_name) C.ctx_functions)` by
    fs[o1_ctx_shape_def, ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def] >>
  `lookup_function caller.fn_name C.ctx_functions = SOME caller` by
    simp[lookup_function_member_iff] >>
  `caller.fn_fmp_signature = NONE` by
    (fs[fmp_free_ctx_def, EVERY_MEM] >> metis_tac[]) >>
  drule_all fmp_stage_invoke_arity_static >> strip_tac >>
  `w2n idx < LENGTH (fn_user_param_insts callee)` by
    (irule fmp_stage_unsealed_param_bound >> metis_tac[]) >>
  simp[]
QED

Theorem ctx_pass_stage_invoke_param_arity_back:
  ctx_pass_stage rp pass view C C' /\ ctx_distinct_fn_names C /\
  ctx_invoke_param_arity_ok C' /\
  (!obs sp f out i name args.
    fn_pass_step rp pass obs sp f out /\ MEM f C.ctx_functions /\
    MEM i (fn_insts f) /\
    i.inst_opcode = INVOKE /\ decode_invoke i = SOME (name,args) ==>
    ?i' args'. MEM i' (fn_insts out.fpo_function) /\
      i'.inst_opcode = INVOKE /\ decode_invoke i' = SOME (name,args') /\
      LENGTH args' = LENGTH args) /\
  (!obs sp f out i idx.
    fn_pass_step rp pass obs sp f out /\ MEM f C.ctx_functions /\
    MEM i (fn_insts f) /\
    (i.inst_opcode = PARAM \/ i.inst_opcode = FMP_PARAM) /\
    i.inst_operands = [Lit idx] ==>
    ?i'. MEM i' (fn_insts out.fpo_function) /\
      (i'.inst_opcode = PARAM \/ i'.inst_opcode = FMP_PARAM) /\
      i'.inst_operands = [Lit idx]) ==>
  ctx_invoke_param_arity_ok C
Proof
  strip_tac >> simp[ctx_invoke_param_arity_ok_def] >>
  rpt gen_tac >> strip_tac >>
  `lookup_function caller.fn_name C.ctx_functions = SOME caller` by
    fs[ctx_distinct_fn_names_def, ctx_fn_names_def, lookup_function_member_iff] >>
  `?g obs sp out. lookup_function caller.fn_name C'.ctx_functions = SOME g /\
     fn_pass_step rp pass obs sp caller out /\ g = out.fpo_function` by
    metis_tac[ctx_pass_stage_lookup] >>
  `?h obs sp out. lookup_function name C'.ctx_functions = SOME h /\
     fn_pass_step rp pass obs sp callee out /\ h = out.fpo_function` by
    metis_tac[ctx_pass_stage_lookup] >>
  `MEM g C'.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `MEM callee C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  gvs[ctx_invoke_param_arity_ok_def] >>
  rename1 `decode_invoke inv0 = SOME (name,args)` >>
  qpat_assum `!obs sp f out i name args. _`
    (qspecl_then [`obs`, `sp`, `caller`, `out`, `inv0`, `name`, `args`] mp_tac) >>
  simp[] >> strip_tac >>
  qpat_assum `!obs sp f out i idx. _`
    (qspecl_then [`obs'`, `sp'`, `callee`, `out'`, `param`, `idx`] mp_tac) >>
  simp[] >> strip_tac >>
  rename1 `decode_invoke inv1 = SOME (name,ops)` >>
  rename1 `MEM param1 (fn_insts out'.fpo_function)` >>
  qpat_assum `!caller inv name args callee param idx. _`
    (qspecl_then [`out.fpo_function`, `inv1`, `name`, `ops`,
                  `out'.fpo_function`, `param1`, `idx`] mp_tac) >>
  simp[]
QED
