Theory dftGasInvSourceShape
Ancestors
  o2PassContract o2UnitShapeDefs o1PassContract unitShapeDefs venomInst list

Theorem inv_source_inst_shape_at:
  o1_ctx_shape_at shape C /\ MEM fn C.ctx_functions ==>
  EVERY (inst_shape_ok_at shape) (fn_insts fn)
Proof
  strip_tac >>
  `o1_fn_shape_at shape C fn` by
    (Cases_on `shape` >> gvs[o1_ctx_shape_at_def, o1_ctx_shape_def, EVERY_MEM]) >>
  Cases_on `shape` >>
  fs[o1_fn_shape_at_def, o1_fn_shape_def, fn_shape_ok_at_def, fn_shape_ok_def]
QED
