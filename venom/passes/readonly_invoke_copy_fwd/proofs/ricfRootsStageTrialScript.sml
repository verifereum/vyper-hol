Theory ricfRootsStageTrial
Ancestors
  ricfRootsJointTrial ricfRootsMem2VarTrial ricfRootsLoadElimTrial
  o2DallocaRootIsolationDefs o2FnRowCheck o2PassContract o1PassContract
  venomFnScheduleRunnerProps venomFnScheduleRunner fmpStepBridge venomPassDispatcher
  sccpDefs mem2varDefs loadElimDefs venomInst venomWf pred_set list

val ctx_named = ``\C (fn:ir_function).
  C.ctx_entry = SOME fn.fn_name \/
  ?g i nm ops. MEM g C.ctx_functions /\ MEM i (fn_insts g) /\
    i.inst_opcode = INVOKE /\ decode_invoke i = SOME (nm,ops) /\ nm = fn.fn_name``
val roots_J = ``\P C fn. ^ctx_named C fn ==>
  dalloca_roots_isolated P fn /\ untracked_copy_dst_isolated P fn``

fun nb tm = rhs (concl (QCONV (REDEPTH_CONV BETA_CONV) tm));
fun roots_J_carry pass js hyps = nb ``
  MEM j ^js /\
  ctx_pass_stage rpolicy ^pass view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv j) C.ctx_functions /\
  ^hyps /\
  EVERY (o2_ptr_ok P) C.ctx_functions /\
  EVERY (^roots_J P C) C.ctx_functions ==>
  EVERY (^roots_J P C') C'.ctx_functions``;

Triviality roots_J_stage_lift:
  ctx_pass_stage rpolicy pass view C C' /\ o1_ctx_shape_at ShapeO2 C /\
  EVERY (o2_fn_row_djmp_inv j) C.ctx_functions /\
  EVERY (o2_ptr_ok P) C.ctx_functions /\ EVERY (^roots_J P C) C.ctx_functions /\
  (!observed s fn out. fn_pass_step rpolicy pass observed s fn out /\
      wf_function fn /\ fn_inst_wf fn /\ o2_fn_row_djmp_inv j fn /\
      o2_ptr_ok P fn /\ dalloca_roots_isolated P fn /\ untracked_copy_dst_isolated P fn ==>
      dalloca_roots_isolated P out.fpo_function /\ untracked_copy_dst_isolated P out.fpo_function) ==>
  EVERY (^roots_J P C') C'.ctx_functions
Proof
  strip_tac >>
  mp_tac (Q.INST [`H` |-> `\c f. o1_fn_shape_at ShapeO2 c f /\
    o2_fn_row_djmp_inv j f /\ o2_ptr_ok P f`] roots_isolated_ctx_lift) >>
  simp[] >> impl_tac
  >- (fs[o1_ctx_shape_at_def,EVERY_MEM] >> rpt strip_tac >>
      fs[o1_fn_shape_at_def] >> metis_tac[]) >>
  simp[]
QED

Theorem sccp_roots_J:
  ^(roots_J_carry ``CFP_Simple VP_SCCP`` ``[5; 11; 19]`` ``T``)
Proof
  strip_tac >>
  mp_tac (Q.INST [`C` |-> `C`, `C'` |-> `C'`, `P` |-> `P`,
    `j` |-> `j`, `pass` |-> `CFP_Simple VP_SCCP`,
    `rpolicy` |-> `rpolicy`, `view` |-> `view`] (BETA_RULE roots_J_stage_lift)) >>
  impl_tac >-
   (asm_rewrite_tac[] >> rpt strip_tac >>
    `wf_ssa fn` by fs[o2_fn_row_djmp_inv_def,o2_fn_row_def] >>
    `sccp_function fn = SOME out.fpo_function` by
      (qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
       simp[fn_pass_step_def,execute_configured_fn_pass_def,fn_pass_output_def,AllCaseEqs()] >> strip_tac >> gvs[]) >>
    metis_tac[sccp_roots_J_fn]) >> simp[]
QED

Theorem m2v_roots_J:
  ^(roots_J_carry ``CFP_Simple VP_Mem2Var`` ``[8]`` ``T``)
Proof
  strip_tac >>
  mp_tac (Q.INST [`C` |-> `C`, `C'` |-> `C'`, `P` |-> `P`,
    `j` |-> `j`, `pass` |-> `CFP_Simple VP_Mem2Var`,
    `rpolicy` |-> `rpolicy`, `view` |-> `view`] (BETA_RULE roots_J_stage_lift)) >>
  impl_tac >-
   (asm_rewrite_tac[] >> rpt strip_tac >>
    `EVERY (\v. ~isPREFIX "alloca_" v) (fn_ir_vars fn)` by fs[o2_fn_row_djmp_inv_def,o2_fn_row_def] >>
    `?s'. m2v_transform_function_supply s fn = SOME (out.fpo_function,s')` by
      (qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
       simp[fn_pass_step_def,execute_configured_fn_pass_def,fn_pass_output_def,AllCaseEqs()] >>
       strip_tac >> gvs[] >> rename1 `m2v_transform_function_supply s fn = SOME result` >>
       Cases_on `result` >> gvs[]) >>
    metis_tac[m2v_roots_J_fn]) >> simp[]
QED

Theorem le_roots_J:
  ^(roots_J_carry ``CFP_Simple VP_LoadElimination`` ``[16]`` ``T``)
Proof
  strip_tac >>
  mp_tac (Q.INST [`C` |-> `C`, `C'` |-> `C'`, `P` |-> `P`,
    `j` |-> `j`, `pass` |-> `CFP_Simple VP_LoadElimination`,
    `rpolicy` |-> `rpolicy`, `view` |-> `view`] (BETA_RULE roots_J_stage_lift)) >>
  impl_tac >-
   (asm_rewrite_tac[] >> rpt strip_tac >>
    `ssa_form fn` by fs[o2_fn_row_djmp_inv_def,o2_fn_row_def,wf_ssa_def] >>
    `ir_supply_covers_fn s fn` by
      metis_tac[fn_pass_step_def,ir_supply_covers_unit_member,lookup_unique_function_member] >>
    `set (fn_ir_vars fn) SUBSET set s.irs_used_vars` by fs[ir_supply_covers_fn_def,list_subset_def,EVERY_MEM,SUBSET_DEF] >>
    `out.fpo_function = FST (load_elim_function_supplied s fn)` by
      (Cases_on `load_elim_function_supplied s fn` >>
       gvs[fn_pass_step_def,execute_configured_fn_pass_def,fn_pass_output_def]) >>
    metis_tac[le_roots_J_fn]) >> simp[]
QED
