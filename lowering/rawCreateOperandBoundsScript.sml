Theory rawCreateOperandBounds
Ancestors
  bodyCopyReadPhysicalTypeMods exprBodyPreProps
  exprSimAbiEncodeArgsPhysicalCapacity exprLowering compileEnv
  vyperAST vyperTyping vyperTypeSystem list

Theorem raw_create_bytecode_bound_mods:
  expr_body_pre_mods mods ce cx env bytecode es /\
  expr_type bytecode = BaseT (BytesT (Dynamic bound)) ==>
  bytelike_type_bound (lowered_value_type ce bytecode) <= bound
Proof
  strip_tac >>
  `arg_type_fits (lowered_value_type ce bytecode) (expr_type bytecode)` by
    metis_tac[copy_lowered_fits_mods,expr_body_pre_mods_inv,expr_body_pre_mods_well_typed] >>
  Cases_on `lowered_value_type ce bytecode` >> gvs[arg_type_fits_def] >>
  rename1 `BaseT bt` >> Cases_on `bt` >> gvs[arg_type_fits_def] >>
  rename1 `BytesT bd` >> Cases_on `bd` >>
  gvs[arg_type_fits_def,bytelike_type_bound_def,bound_length_def]
QED

Theorem create_ctor_args_abi_bound_mods:
  EVERY (\e. expr_body_pre_mods mods ce cx env e es) args ==>
  abi_size_bound ce.ce_struct_fields (TupleT (MAP (lowered_value_type ce) args)) <=
  abi_size_bound ce.ce_struct_fields (TupleT (MAP expr_type args))
Proof
  strip_tac >> irule (cj 2 abi_args_fits_size_bound) >>
  pop_assum mp_tac >> Induct_on `args` >> simp[arg_type_fits_def] >>
  metis_tac[copy_lowered_fits_mods,expr_body_pre_mods_inv,expr_body_pre_mods_well_typed]
QED
