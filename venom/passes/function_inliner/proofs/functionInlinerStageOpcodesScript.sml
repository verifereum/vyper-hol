Theory functionInlinerStageOpcodes
Ancestors
  functionInlinerDefs venomPipelineRunner venomInst list

val run_inline_stage_selected_opcodes = ``
  !rp threshold unit supply unit' supply' P.
    P ASSIGN /\ P JMP /\
    EVERY (\fn. EVERY (\inst. P inst.inst_opcode) (fn_insts fn))
      unit.cu_context.ctx_functions /\
    run_pipeline_stage rp (PS_InlineFunctions threshold) unit supply =
      SOME (unit',supply') ==>
    EVERY (\fn. EVERY (\inst. P inst.inst_opcode) (fn_insts fn))
      unit'.cu_context.ctx_functions``

val _ = if null (free_vars run_inline_stage_selected_opcodes) then ()
        else raise Fail "Free variables in run_inline_stage_selected_opcodes"
