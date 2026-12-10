Theory placeRelayoutOpen
Ancestors
  annassignRelayoutContinue stmtSimDeclMem exprOpenCopies stmtSimAssignStorageSparse
  stmtLowering context compileEnv exprLowering exprOpenPrimitives

Theorem compile_assign_place_endpoint_open:
  compile_assign_value cenv dst loc src F sloc dty sty bytes st = ((),sf) /\
  (loc = LocMemory \/ loc = LocStorage \/ loc = LocTransient) /\
  (sloc = NONE \/ sloc = SOME LocMemory) /\
  acyclic_struct_metadata cenv.ce_struct_fields /\ ~block_is_terminated st ==>
  ~block_is_terminated sf
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `loc = LocMemory`
  >- (gvs[] >> metis_tac[compile_assign_memory_relayout_open]) >>
  `?tr. loc = if tr then LocTransient else LocStorage` by metis_tac[] >>
  gvs[] >> metis_tac[compile_assign_storage_endpoint_open]
QED

Theorem compile_get_target_ptr_endpoint_open:
  !cfn cenv bt sa tr sb.
    compile_get_target_ptr cfn cenv bt sa = (tr,sb) /\
    ~block_is_terminated sa ==> ~block_is_terminated sb
Proof
  rpt gen_tac >> Cases_on `bt`
  >- (simp[compile_get_target_ptr_def, compile_target_reference_def] >>
      Cases_on `FLOOKUP cenv.ce_vars s` >> simp[comp_bind_def, comp_return_def]
      >- (strip_tac >> gvs[]) >>
      rename1 `FLOOKUP _ _ = SOME loc` >> Cases_on `loc` >>
      simp[comp_bind_def, comp_return_def] >> strip_tac >> gvs[])
  >- (simp[compile_get_target_ptr_def, compile_target_reference_def, LET_THM] >>
      Cases_on `FLOOKUP cenv.ce_module_vars p` >> simp[comp_bind_def, comp_return_def]
      >- (strip_tac >> gvs[]) >>
      rename1 `FLOOKUP _ _ = SOME loc` >> Cases_on `loc` >>
      simp[comp_bind_def, comp_return_def] >> strip_tac >> gvs[])
  >- (Cases_on `compile_target_reference cfn cenv b sa` >>
      rename1 `compile_target_reference cfn cenv b sa = (base_pair,sm)` >>
      Cases_on `base_pair` >>
      rename1 `compile_target_reference _ _ _ _ = ((rb,anc),sm)` >>
      simp[compile_get_target_ptr_def, Once compile_target_reference_def,
           comp_bind_def, comp_return_def, LET_THM] >>
      Cases_on `SND (SND rb)` >> simp[comp_bind_def, comp_return_def, LET_THM]
      >- (strip_tac >> rpt (pairarg_tac >> gvs[]) >>
          metis_tac[compile_array_subscript_open]) >>
      rename1 `SND (SND rb) = SOME pt` >> Cases_on `pt` >>
      simp[comp_bind_def, comp_return_def, LET_THM]
      >- (strip_tac >> rpt (pairarg_tac >> gvs[]) >>
          metis_tac[compile_mapping_subscript_open]) >>
      rename1 `SND (SND rb) = SOME (ValPT ty)` >> Cases_on `ty` >>
      simp[comp_bind_def, comp_return_def, LET_THM] >>
      strip_tac >> rpt (pairarg_tac >> gvs[]) >>
      metis_tac[compile_array_subscript_open, compile_tuple_subscript_open]) >>
  simp[compile_get_target_ptr_def, Once compile_target_reference_def,
       comp_bind_def, comp_return_def, LET_THM] >>
  strip_tac >> rpt (pairarg_tac >> gvs[comp_bind_def, comp_return_def, LET_THM]) >>
  drule emit_op_nonterminator_open >> simp[venomInstTheory.is_terminator_def]
QED
