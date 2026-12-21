Theory o2WalkCertIntro
Ancestors
  o2WalkCert o2PassContract o1PassContract o2UnitShapeProps o2UnitShapeDefs
  unitShapeDefs venomFnScheduleRunner venomFnScheduleRunnerProps venomInst
  venomWf irSupply list unitLabelMapIdentity rtaSupplyProofs dretDesugarDefs

Theorem walk_step_input_shape:
  fn_pass_step rp pass observed s fn out /\ o1_ctx_shape_at sh observed.cu_context ==>
  o1_fn_shape_at sh observed.cu_context fn
Proof
  strip_tac >> Cases_on `sh` >>
  fs[fn_pass_step_def, o1_ctx_shape_at_def, o1_ctx_shape_def, EVERY_MEM] >>
  metis_tac[lookup_unique_function_member]
QED

Theorem walk_cert_insts_from_shape:
  o1_fn_shape_at sh ctx dst /\ fn_labels dst = fn_labels fn /\ dst.fn_name = fn.fn_name /\
  (!i. MEM i (fn_insts dst) ==>
       MEM i.inst_id (fn_ir_inst_ids fn) \/ ~MEM i.inst_id s.irs_used_inst_ids) ==>
  EVERY (walk_cert_inst sh ctx fn s) (fn_insts dst)
Proof
  Cases_on `sh` >>
  simp[o1_fn_shape_at_def, o1_fn_shape_def, fn_shape_ok_def, fn_shape_ok_at_def, inst_shape_ok_at_def,
       fn_label_refs_ok_at_def, fn_label_refs_ok_def, fn_invoke_ok_def,
       entry_fn_no_return_def, entry_fn_no_params_def, no_dret_def, fn_inst_wf_def,
       EVERY_MEM, walk_cert_inst_def, inst_label_refs_ok_at_def] >>
  metis_tac[fn_insts_MEM]
QED

Theorem walk_cert_insts_self:
  o1_fn_shape_at sh ctx fn ==> EVERY (walk_cert_inst sh ctx fn s) (fn_insts fn)
Proof
  strip_tac >> irule walk_cert_insts_from_shape >>
  simp[fn_ir_inst_ids_def, GSYM fn_insts_blocks_inst_ids, GSYM fn_insts_def, MEM_MAP] >>
  metis_tac[]
QED
