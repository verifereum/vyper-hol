(* TOP-LEVEL: compatible element types supply both footprint invariants,
   and the generic loop preserves the prefix names holding its saved length
   and data pointers. These facts do not restrict the element constructors. *)
Theory typedDynLoopValues
Ancestors
  vyperEventArgCompat typedArrayCopyMemory
  typedDynLoopInvariant typedDynLoopNames vyperEventCompatibility memoryValueTyping
  memoryValueDefs valueEncoding compileEnv vyperTypeSystem vyperValue vyperTyping
  venomState venomInst list words arithmetic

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
  metis_tac[CONJUNCT1 arg_type_fits_val_wf]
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
