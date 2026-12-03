Theory bodyPtrTypeBuiltinsScalarRawOutcome
Ancestors
  bodyPtrTypeBuiltinsScalarSemantic bodyPtrTypeBuiltinsIntegerSemantic
  exprLowering exprLoweringProps compileEnv venomExecSemantics exprSimDefs
  valueEncoding loweringPosts exprSimConvert convertScalarBytes convertScalarOutputs
  convertScalarDecimalRun convertScalarTyping convertScalarProps fragGasFresh varsExt
  appendStorageStageTransportPtr freshWrites

Theorem scalar_dispatch_straight_fresh:
  valid_conversion src dst /\ ~is_bytestring_type src ==>
  straight_fresh (compile_type_convert x (case dst of FlagT name =>
    ConvToFlag (cenv.ce_flag_n_members (nsid_to_string name))
    | _ => mk_convert_op src dst))
Proof
  strip_tac >> drule_all scalar_source_dispatch_partition >>
  disch_then (qspec_then `cenv` mp_tac) >>
  qmatch_goalsub_abbrev_tac `straight_fresh (compile_type_convert x conv)` >>
  Cases_on `conv` >> simp[straight_fresh_convert, straight_fresh_convert_scalar] >>
  simp[compile_type_convert_def, straight_fresh_return]
QED
