Theory o2FmpProtectedLifetime
Ancestors
  o2FmpLoweringContext o2FmpLoweringHandoffDefs o2PassContract
  o2UnitShapeProps[qualified,ignore_grammar]
  o1CodeEndFmpTransport o1PassContract fmpWfDefs fmpStageRel fmpStageFmpStepsCallAbi
  contextCodegenRel ptrDiscipline venomInst venomInstProps venomWf list

Theorem fmp_stretch_protected_lifetime:
  fmp_stage_o2_ctx rpolicy name observed sp out D X X' vs vs' fmp eom /\
  lookup_function name X.ctx_functions = SOME f /\
  (!x. code_end_var f x ==>
    ?d op. MEM d (fn_insts f) /\ d.inst_opcode = ADD /\
      d.inst_operands = [Label "code_end"; op] /\ d.inst_outputs = [x] /\
      (!k. MEM k (fn_insts f) /\ MEM x k.inst_outputs ==> k = d) /\
      (!bb j. MEM bb f.fn_blocks /\ MEM j bb.bb_instructions /\
        MEM (Var x) j.inst_operands ==>
        j.inst_opcode = CODECOPY /\
        (?dst sz. j.inst_operands = [dst; Var x; sz] /\
          dst <> Var x /\ sz <> Var x) /\
        ?pre post. bb.bb_instructions = pre ++ d::j::post)) ==>
  !x. code_end_var out.fpo_function x ==>
    ?d op. MEM d (fn_insts out.fpo_function) /\ d.inst_opcode = ADD /\
      d.inst_operands = [Label "code_end"; op] /\ d.inst_outputs = [x] /\
      (!k. MEM k (fn_insts out.fpo_function) /\ MEM x k.inst_outputs ==> k = d) /\
      (!bb j. MEM bb out.fpo_function.fn_blocks /\ MEM j bb.bb_instructions /\
        MEM (Var x) j.inst_operands ==>
        j.inst_opcode = CODECOPY /\
        (?dst sz. j.inst_operands = [dst; Var x; sz] /\
          dst <> Var x /\ sz <> Var x) /\
        ?pre post. bb.bb_instructions = pre ++ d::j::post)
Proof
  strip_tac >> drule_all fmp_stage_o2_actual_witness >> strip_tac >>
  `MEM f X.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `o1_fn_shape_at ShapeO2 X f /\ fmp_stage_input D X vs` by
    fs[fmp_stage_o2_ctx_def, fmp_stage_context_def, o1_ctx_shape_at_def, EVERY_MEM] >>
  `ssa_form f` by fs[fmp_stage_input_def, o1_static_inv_def, EVERY_MEM] >>
  `wf_function f /\ first_block_no_phi f /\
   (fn_is_context_entry observed.cu_context f ==> entry_fn_no_params f)` by
    fs[o1_fn_shape_at_def, fn_is_context_entry_def] >>
  `fn_inst_ids_distinct out.fpo_function` by (
    drule_all fmp_stage_lowered_wf >> simp[wf_function_def]) >>
  `fn_shape_ok_at ShapeO2 f` by fs[o1_fn_shape_at_def] >>
  drule o2UnitShapePropsTheory.fn_shape_ok_at_dalloca_label_free >> strip_tac >>
  mp_tac (Q.INST [`g` |-> `out.fpo_function`, `ctx` |-> `observed.cu_context`,
    `runner` |-> `FST (fresh_ir_var sp)`] fmp_lowered_protected_lifetime) >>
  simp[]
QED
