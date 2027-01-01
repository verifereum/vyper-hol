(* TOP-LEVEL: compatible element types supply both footprint invariants,
   and the generic loop preserves the prefix names holding its saved length
   and data pointers. These facts do not restrict the element constructors. *)
Theory typedDynLoopValues
Ancestors
  vyperEventArgCompat vyperTypeValues vyperTypeArgFits typedArrayCopyMemory memoryValueFrame valueEncodingDefs
  typedDynLoopInvariant typedDynLoopNames vyperEventCompatibility memoryValueTyping
  memoryValueDefs valueEncoding compileEnv vyperTypeSystem vyperValue vyperTyping
  venomState venomInst list words arithmetic

Triviality compatible_sparse_wf:
  (!v. value_has_type tv v /\ val_wf tv v ==> val_wf tu v) ==>
  !sp. sparse_has_type tv n sp /\ kvs_val_wf sp tv n ==> kvs_val_wf sp tu n
Proof
  strip_tac >> Induct >> simp[val_wf_def] >> Cases >>
  simp[value_has_type_def, val_wf_def] >> metis_tac[]
QED

Triviality compatible_value_wf:
  (!t u tv tu v.
     arg_type_fits t u /\ evaluate_type tenv t = SOME tv /\
     evaluate_type tenv u = SOME tu /\ value_has_type tv v /\ val_wf tv v ==>
     val_wf tu v) /\
  (!ts us tvs tus vs.
     arg_types_fit ts us /\
     LIST_REL (\t tv. evaluate_type tenv t = SOME tv) ts tvs /\
     LIST_REL (\t tv. evaluate_type tenv t = SOME tv) us tus /\
     values_have_types tvs vs /\ tuple_val_wf vs tvs ==>
     tuple_val_wf vs tus)
Proof
  ho_match_mp_tac arg_type_fits_ind >> rw[arg_type_fits_def] >>
  imp_res_tac evaluate_type_ArrayT_cases >>
  imp_res_tac evaluate_type_TupleT_cases >>
  gvs[evaluate_type_def]
  >~ [`values_have_types (_::_) _`]
  >- (Cases_on `vs` >> fs[value_has_type_def, val_wf_def] >> metis_tac[]) >>
  Cases_on `v` >> fs[value_has_type_def, val_wf_def, type_memory_size_def] >>
  TRY (irule memory_length_fits_capacity >> decide_tac) >>
  rename1 `ArrayV av` >> Cases_on `av` >>
  gvs[value_has_type_def, val_wf_def, elems_val_wf_every, all_have_type_EVERY, EVERY_MEM] >>
  metis_tac[compatible_sparse_wf]
QED

Theorem array_copy_compatible_values_wf:
  !tenv fty aty ftv atv at_index copy_count.
    event_arg_compatible fty aty /\ evaluate_type tenv fty = SOME ftv /\
    evaluate_type tenv aty = SOME atv /\
    (!j. j < copy_count ==> value_has_type atv (at_index j)) /\
    (!j. j < copy_count ==> ?off mem. memory_value_rel atv (at_index j) off mem) ==>
    (!j. j < copy_count ==> val_wf atv (at_index j)) /\
    (!j. j < copy_count ==> val_wf ftv (at_index j))
Proof
  rpt gen_tac >> strip_tac >>
  `!j. j < copy_count ==> val_wf atv (at_index j)` by
    (rpt strip_tac >> res_tac >> metis_tac[CONJUNCT1 typed_memory_value_rel_wf]) >>
  simp[] >> fs[event_arg_compatible_alias_def] >>
  metis_tac[CONJUNCT1 compatible_value_wf]
QED

Theorem array_copy_loop_inv_saved_prefix:
  !var_base num_names cond_label ftv atv at_index copy_count src_data dst_data initial i current.
    array_copy_loop_inv (compiler_var_name var_base 5) cond_label
      (compiler_var_names (var_base + 5) num_names) ftv atv at_index copy_count src_data dst_data initial i current ==>
    !j. j < 5 ==> eval_operand (Var (compiler_var_name var_base j)) current =
      eval_operand (Var (compiler_var_name var_base j)) initial
Proof
  rpt gen_tac >> simp_tac bool_ss [array_copy_loop_inv_def] >> strip_tac >>
  qx_gen_tac `j` >> DISCH_TAC >>
  mp_tac (Q.SPECL [`var_base`, `5`, `num_names`, `initial`, `current`, `j`]
    compiler_operands_frame_before) >> simp[]
QED
