Theory o2WalkInputInvariant
Ancestors
  o2PassContract o2DataLayout venomCompilerWf venomFnScheduleRunner
  functionInlinerContract venomWf irSupply string

Definition walk_input_invariant_def:
  walk_input_invariant (unit : compilation_unit) supply <=>
    ctx_wf unit.cu_context /\
    o1_ctx_shape_at ShapeO2 (reachable_ctx unit.cu_context) /\
    unit_labels_wf unit /\ unit_data_refs_ok unit /\ ir_supply_inst_ok supply /\
    (!fn inst. MEM fn unit.cu_context.ctx_functions /\
      MEM inst (fn_insts fn) /\ inst.inst_opcode = DJMP ==>
      unit.cu_context.ctx_entry = SOME fn.fn_name) /\
    (!entry. unit.cu_context.ctx_entry = SOME entry ==>
      ~MEM entry (unit_invoke_targets unit)) /\
    (!l. MEM l (unit_data_label_refs unit) ==>
      ?fn. MEM fn unit.cu_context.ctx_functions /\
           unit.cu_context.ctx_entry = SOME fn.fn_name /\ MEM l (fn_labels fn)) /\
    EVERY (\ds. ~isPREFIX "inl" ds.ds_label) unit.cu_data_segment
End
