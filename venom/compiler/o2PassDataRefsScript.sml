Theory o2PassDataRefs
Ancestors
  o2DataLabelRefs o2PassContract o1PassContract unitShapeDefs unitLabelMap irSupply
  venomInst venomPassDispatcher list

Definition pass_data_refs_ok_def:
  pass_data_refs_ok rpolicy pass <=>
    !observed s fn out resolved.
      fn_pass_step rpolicy pass observed s fn out /\
      o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s /\
      resolve_label_map out.fpo_label_map = SOME resolved ==>
      (!l. MEM l (fn_labels out.fpo_function) /\ ~MEM l (fn_labels fn) ==>
           ~MEM l s.irs_used_labels /\ ~reserved_label l) /\
      (!inst l. MEM inst (fn_insts out.fpo_function) /\
                MEM (Label l) (inst_value_operands inst) ==>
         l = "code_end" \/
         ?inst0. MEM inst0 (fn_insts fn) /\
                 MEM (Label l) (inst_value_operands inst0)) /\
      (!inst sel ops l.
         MEM inst (fn_insts out.fpo_function) /\ inst.inst_opcode = DJMP /\
         inst.inst_operands = sel :: ops /\ MEM (Label l) ops ==>
         ?inst0 sel0 ops0 l0.
           MEM inst0 (fn_insts fn) /\ inst0.inst_opcode = DJMP /\
           inst0.inst_operands = sel0 :: ops0 /\ MEM (Label l0) ops0 /\
           l = relabel_label (resolved ++ out.fpo_data_relabels) l0) /\
      EVERY (\e. MEM (FST e) (fn_labels fn) /\ FST e <> fn.fn_name)
        (resolved ++ out.fpo_data_relabels)
End
