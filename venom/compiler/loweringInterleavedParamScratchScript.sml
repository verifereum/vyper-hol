Theory loweringInterleavedParamScratch
Ancestors
  compilerInstructionSuffix intCallPrologueShape moduleLowering compileEnv
  emitHelperProps exprLoweringProps loweringShapeDefs callLayoutDefs
  venomInst finite_map list rich_list pair fragExec externalEntryShape
  intCallCallee intCallPrologueStages entryInternalPrologueAppend context emitHelper
Libs
  monadsyntax

Triviality materialize_one_param_slice:
  materialize_internal_params ce [(name,stack,arg)] st = (reg,mid) ==>
  ci_mono st mid /\
  FILTER (\i. i.inst_opcode = PARAM) (added_insts st mid) = [] /\
  (!other. other <> name ==> FLOOKUP reg.ce_vars other = FLOOKUP ce.ce_vars other) /\
  (stack /\ (?off sz. FLOOKUP ce.ce_vars name = SOME (MemLoc off sz)) ==>
    ?spill dst. MEM spill (added_insts st mid) /\
      spill.inst_opcode = MSTORE /\ spill.inst_operands = [dst;arg])
Proof
  strip_tac >>
  drule intCallPrologueShapeTheory.materialize_internal_params_shape >>
  disch_then (funpow 4 (CONJUNCTS_THEN2 ASSUME_TAC) MP_TAC) >>
  disch_then (CONJUNCTS_THEN2 (qx_choose_then `suffix` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2 kall_tac ASSUME_TAC)) >>
  `added_insts st mid = suffix` by
    (simp[added_insts_def, state_insts_def, all_blocks_def, FLAT_APPEND] >>
     PURE_REWRITE_TAC [GSYM LENGTH_APPEND, APPEND_ASSOC, DROP_LENGTH_APPEND] >> REFL_TAC) >>
  conj_tac
  >- (simp[ci_mono_def] >> irule cs_extends_same_block >> simp[]) >>
  conj_tac >- (fs[FILTER_EQ_NIL, EVERY_MEM] >> rpt strip_tac >> first_x_assum drule >> simp[]) >>
  conj_tac >- simp[] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (qx_choosel_then [`off`,`sz`] ASSUME_TAC)) >>
  qpat_x_assum `materialize_internal_params _ _ _ = _` mp_tac >>
  simp[materialize_internal_params_def] >>
  rename1 `FLOOKUP ce.ce_vars name = SOME (MemLoc off sz)` >>
  Cases_on `emit_op ALLOCA [Lit (n2w sz)] st` >>
  rename1 `emit_op ALLOCA [Lit (n2w sz)] st = (dst,alloc)` >>
  Cases_on `emit_void MSTORE [dst;arg] alloc` >>
  simp[comp_bind_def, comp_ignore_bind_def, comp_return_def, pairTheory.UNCURRY] >>
  strip_tac >> gvs[] >>
  drule added_insts_emit_op >> strip_tac >>
  drule added_insts_emit_void >> strip_tac >>
  `added_insts st mid = added_insts st alloc ++ added_insts alloc mid` by
    (irule added_insts_append >> fs[ci_mono_def]) >>
  qexistsl_tac [`mk_inst alloc.cs_next_id MSTORE [dst;arg] []`,`dst`] >>
  simp[mk_inst_def]
QED

Theorem interleaved_prologue_user_params:
  !params ce idx st pr after.
    compile_internal_prologue_args ce params idx st = (pr,after) ==>
    ci_mono st after /\
    LENGTH (FILTER (\i. i.inst_opcode = PARAM) (added_insts st after)) = LENGTH params /\
    param_insts_from idx (FILTER (\i. i.inst_opcode = PARAM) (added_insts st after)) /\
    (ALL_DISTINCT (MAP FST params) /\
     EVERY (\p. ?off sz. FLOOKUP ce.ce_vars (FST p) = SOME (MemLoc off sz)) params ==>
     !j. j < LENGTH params /\ SND (EL j params) ==>
       ?p v spill dst.
         p = EL j (FILTER (\i. i.inst_opcode = PARAM) (added_insts st after)) /\
         p.inst_outputs = [v] /\
         MEM spill (added_insts st after) /\ spill.inst_opcode = MSTORE /\
         spill.inst_operands = [dst;Var v])
Proof
  Induct
  >- simp[compile_internal_prologue_args_def, comp_return_def, ci_mono_refl,
          added_insts_def, param_insts_from_def] >>
  qx_gen_tac `formal` >> PairCases_on `formal` >> rpt gen_tac >>
  PURE_ONCE_REWRITE_TAC [compile_internal_prologue_args_def] >>
  Cases_on `emit_op PARAM [Lit (n2w idx)] st` >>
  rename1 `emit_op PARAM [Lit (n2w idx)] st = (arg,after_param)` >>
  Cases_on `materialize_internal_params ce [(formal0,formal1,arg)] after_param` >>
  rename1 `materialize_internal_params ce [(formal0,formal1,arg)] after_param = (reg,mid)` >>
  ASM_SIMP_TAC bool_ss [comp_bind_def, LET_THM, pairTheory.UNCURRY,
    pairTheory.FST, pairTheory.SND] >> disch_tac >>
  first_x_assum drule >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  drule added_insts_emit_op >>
  disch_then (qx_choose_then `v` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  drule materialize_one_param_slice >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `ci_mono st after` by metis_tac[ci_mono_trans] >>
  `added_insts st after =
     added_insts st after_param ++ added_insts after_param mid ++ added_insts mid after` by
    (imp_res_tac (cj 1 (iffLR ci_mono_def)) >>
     metis_tac[added_insts_append, cs_extends_trans, APPEND_ASSOC]) >>
  simp[FILTER_APPEND, mk_inst_def, param_insts_from_def, param_inst_at_def,
    is_param_opcode_def, arithmeticTheory.ADD1] >>
  rw[] >>
  Cases_on `j`
  >- (fs[] >> qexistsl_tac [`spill`,`dst`] >> simp[]) >>
  qpat_assum `ALL_DISTINCT (MAP FST params) /\ EVERY _ params ==> _` mp_tac >>
  impl_tac
  >- (fs[EVERY_MEM, MEM_MAP] >> rpt strip_tac >>
      `FST p <> formal0` by metis_tac[] >>
      simp[] >> metis_tac[]) >>
  disch_then (qspec_then `n` mp_tac) >>
  fs[] >> strip_tac >>
  qexistsl_tac [`v'`,`spill`,`dst`] >> simp[MEM_APPEND]
QED

Triviality param_insts_from_at:
  !insts k j. param_insts_from k insts /\ j < LENGTH insts ==>
    param_inst_at (k + j) (EL j insts)
Proof
  Induct >> simp[param_insts_from_def] >> rpt gen_tac >>
  Cases_on `j` >> simp[arithmeticTheory.ADD_CLAUSES] >> strip_tac >>
  first_x_assum (qspecl_then [`SUC k`,`n`] mp_tac) >> simp[arithmeticTheory.ADD_CLAUSES]
QED

Triviality internal_function_entry_cut:
  compile_internal_function ce params has_rb nr key trans view ctor ilen
    stmts rt st = ((),last) ==>
  ?ce2 pc imm after.
    compile_internal_function_entry ce params has_rb ctor ilen rt st =
      ((ce2,pc,imm),after) /\ cs_extends after last
Proof
  ONCE_REWRITE_TAC [compile_internal_function_entry_factorization] >>
  SIMP_TAC bool_ss [comp_ignore_bind_def, comp_bind_assoc] >>
  qabbrev_tac `entry = compile_internal_function_entry ce params has_rb ctor ilen rt st` >>
  PairCases_on `entry` >>
  ASM_SIMP_TAC bool_ss [Once comp_bind_def, pairTheory.UNCURRY, LET_THM] >>
  PURE_REWRITE_TAC [pairTheory.FST, pairTheory.SND] >>
  Cases_on `(if nr then compile_nonreentrant_lock key trans view else comp_return ()) entry3` >>
  ASM_SIMP_TAC bool_ss [Once comp_bind_def, pairTheory.UNCURRY, LET_THM] >>
  rename1 `(if nr then _ else _) entry3 = (u,locked)` >>
  Cases_on `compile_stmts (entry0 with <|ce_imm_alloca := entry2; ce_alloca_locals := T|>)
    NoLoop (case rt of NONE => BaseT BoolT | SOME ty => ty) stmts locked` >>
  ASM_SIMP_TAC bool_ss [Once comp_bind_def, pairTheory.UNCURRY, LET_THM] >>
  rename1 `compile_stmts _ _ _ _ locked = (u2,after_body)` >>
  PURE_REWRITE_TAC [Once comp_bind_def, comp_get_def, pairTheory.UNCURRY, LET_THM] >> BETA_TAC >>
  Cases_on `(if block_is_terminated after_body then comp_return () else
      do (if nr then compile_nonreentrant_unlock key trans view else comp_return ());
         (case rt of NONE => emit_inst RET [entry1] [] | SOME _ => emit_inst INVALID [] [])
      od) after_body` >>
  ASM_SIMP_TAC bool_ss [comp_ignore_bind_def, Once comp_bind_def,
    pairTheory.UNCURRY, LET_THM, comp_return_def, pairTheory.FST, pairTheory.SND] >>
  disch_tac >> qexistsl_tac [`entry0`,`entry1`,`entry2`,`entry3`] >>
  conj_tac >- REFL_TAC >>
  `cs_extends entry3 locked` by
    (Cases_on `nr` >> fs[comp_return_def] >>
     metis_tac[compile_nonreentrant_lock_labels, pairTheory.SND, cs_extends_refl]) >>
  `cs_extends locked after_body` by
    metis_tac[CONJUNCT2 compile_stmt_labels, pairTheory.SND] >>
  `cs_extends after_body last` by
    (Cases_on `block_is_terminated after_body` >> fs[comp_return_def, cs_extends_refl] >>
     Cases_on `rt` >>
     qpat_x_assum `SND (comp_bind _ _ after_body) = last` mp_tac >>
     PURE_REWRITE_TAC [comp_bind_def, LET_THM, TypeBase.case_def_of ``:type option``] >> BETA_TAC >>
     Cases_on `(if nr then compile_nonreentrant_unlock key trans view else comp_return ()) after_body` >>
     ASM_SIMP_TAC bool_ss [pairTheory.UNCURRY, LET_THM] >> disch_tac >>
     Cases_on `nr` >> fs[comp_return_def, cs_extends_refl] >>
     metis_tac[List.nth (CONJUNCTS stmt_context_helpers_labels,5), emit_inst_labels,
       cs_extends_trans, cs_extends_refl, pairTheory.SND]) >>
  metis_tac[cs_extends_trans]
QED

Theorem internal_function_stack_param_spill:
  compile_internal_function ce params has_buf nr key trans view ctor ilen
    stmts ret_ty start = ((),end_fn) /\
  fn_has_code start end_fn func /\
  ALL_DISTINCT (MAP FST params) /\
  EVERY (\p. ?off sz. FLOOKUP ce.ce_vars (FST p) = SOME (MemLoc off sz)) params /\
  j < LENGTH params /\ SND (EL j params) ==>
  ?param spill v dst.
    MEM param (fn_insts func) /\ param.inst_opcode = PARAM /\
    param.inst_operands = [Lit (n2w ((if has_buf then 1 else 0) + j))] /\
    param.inst_outputs = [v] /\
    MEM spill (fn_insts func) /\ spill.inst_opcode = MSTORE /\
    spill.inst_operands = [dst; Var v]
Proof
  strip_tac >> drule internal_function_entry_cut >> strip_tac >>
  drule compile_internal_function_entry_stages >> strip_tac >>
  drule_all cs_extends_internal_entry_stages >> strip_tac >>
  rename1 `compile_internal_prologue_args ce params _ rb_end = (pr,args_end)` >>
  `fn_has_code rb_end args_end func` by
    metis_tac[fn_has_code_mid, cs_extends_trans] >>
  drule interleaved_prologue_user_params >>
  disch_then (funpow 3 (CONJUNCTS_THEN2 ASSUME_TAC) MP_TAC) >>
  impl_tac >- simp[] >>
  disch_then (qspec_then `j` mp_tac) >> impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`p`,`v`,`spill`,`dst`]
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  `MEM p (FILTER (\i. i.inst_opcode = PARAM) (added_insts rb_end args_end))` by
    (qpat_assum `p = _` SUBST1_TAC >> irule EL_MEM >> simp[]) >>
  `param_inst_at ((if has_buf then 1 else 0) + j) p` by
    (qpat_assum `p = _` SUBST1_TAC >> irule param_insts_from_at >> simp[]) >>
  qexistsl_tac [`p`,`spill`,`v`,`dst`] >>
  fs[MEM_FILTER, param_inst_at_def] >>
  metis_tac[added_insts_function_member]
QED

Triviality internal_entry_reserved_prefix:
  (if ctor /\ ilen > 0 then
     do ar <- compile_fixed_region_with_id ilen;
        return (SOME (SND ar).buf_operand) od
   else return NONE) entry = (imm,reserved) ==>
  reserved.cs_current_bb = entry.cs_current_bb /\
  reserved.cs_blocks = entry.cs_blocks /\
  FILTER (\i. i.inst_opcode = PARAM) reserved.cs_current_insts =
    FILTER (\i. i.inst_opcode = PARAM) entry.cs_current_insts
Proof
  IF_CASES_TAC >>
  simp[compile_fixed_region_with_id_def, comp_bind_def, comp_ignore_bind_def,
    comp_return_def, fresh_id_def, fresh_var_def, emit_def, FILTER_APPEND, mk_inst_def] >>
  rpt strip_tac >> gvs[FILTER_APPEND, mk_inst_def]
QED

Triviality internal_entry_return_param:
  (if has_buf then
     do p <- emit_op PARAM [Lit 0w]; return (SOME p) od
   else return NONE) reserved = (rb,rb_end) ==>
  rb_end.cs_current_bb = reserved.cs_current_bb /\
  rb_end.cs_blocks = reserved.cs_blocks /\
  ?params.
    FILTER (\i. i.inst_opcode = PARAM) rb_end.cs_current_insts =
      FILTER (\i. i.inst_opcode = PARAM) reserved.cs_current_insts ++ params /\
    LENGTH params = (if has_buf then 1 else 0) /\ param_insts_from 0 params
Proof
  Cases_on `has_buf` >>
  simp[emit_op_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
    fresh_id_def, fresh_var_def, emit_def] >>
  strip_tac >> gvs[FILTER_APPEND, mk_inst_def] >>
  simp[param_insts_from_def, param_inst_at_def, mk_inst_def, is_param_opcode_def]
QED

Theorem internal_function_user_param_prefix:
  compile_internal_function ce params has_buf nr key trans view ctor ilen
    stmts ret_ty start = ((),end_fn) /\
  fn_has_code start end_fn func /\ start.cs_current_insts = [] /\
  entry_block func = SOME entry /\ entry.bb_label = start.cs_current_bb ==>
  ?cut users.
    cs_extends start cut /\ cs_extends cut end_fn /\
    FILTER (\i. i.inst_opcode = PARAM) (added_insts start cut) = users /\
    isPREFIX users (fn_user_param_insts func) /\
    LENGTH users = (if has_buf then 1 else 0) + LENGTH params /\
    param_insts_from 0 users
Proof
  strip_tac >> drule internal_function_entry_cut >> strip_tac >>
  drule compile_internal_function_entry_stages >> strip_tac >>
  drule_all cs_extends_internal_entry_stages >> strip_tac >>
  drule internal_entry_reserved_prefix >> strip_tac >>
  drule internal_entry_return_param >> strip_tac >>
  rename1 `compile_internal_prologue_args ce params _ rb_end = (pr,args_end)` >>
  drule compile_internal_prologue_args_shape >> strip_tac >>
  drule interleaved_prologue_user_params >>
  disch_then (CONJUNCTS_THEN2 kall_tac
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC kall_tac))) >>
  `added_insts rb_end args_end = new` by
    (simp[added_insts_def, state_insts_def, all_blocks_def, FLAT_APPEND] >>
     PURE_REWRITE_TAC [GSYM LENGTH_APPEND, APPEND_ASSOC, DROP_LENGTH_APPEND] >> REFL_TAC) >>
  `added_insts start args_end = args_end.cs_current_insts` by
    (simp[added_insts_def, state_insts_def, all_blocks_def, FLAT_APPEND] >>
     PURE_REWRITE_TAC [APPEND_ASSOC |> GSYM, DROP_LENGTH_APPEND] >> REFL_TAC) >>
  `cs_extends start args_end /\ cs_extends args_end end_fn` by
    metis_tac[cs_extends_trans] >>
  `fn_has_code start args_end func` by
    metis_tac[fn_has_code_mid, cs_extends_refl] >>
  `lookup_block start.cs_current_bb func.fn_blocks = SOME entry` by
    (Cases_on `func.fn_blocks` >> fs[entry_block_def, lookup_block_def, FIND_thm] >> gvs[]) >>
  `args_end.cs_current_bb = start.cs_current_bb` by metis_tac[] >>
  `isPREFIX args_end.cs_current_insts entry.bb_instructions` by
    metis_tac[fn_has_code_def, optionTheory.SOME_11] >>
  qexistsl_tac [`args_end`,`FILTER (\i. i.inst_opcode = PARAM) args_end.cs_current_insts`] >>
  simp[] >> conj_tac
  >- (fs[rich_listTheory.IS_PREFIX_APPEND, fn_user_param_insts_def,
         fn_entry_insts_def] >> simp[FILTER_APPEND] >> metis_tac[rich_listTheory.IS_PREFIX_APPEND]) >>
  qpat_x_assum `args_end.cs_current_insts = _` SUBST1_TAC >>
  simp[FILTER_APPEND, param_insts_from_append] >> gvs[]
QED

Theorem internal_function_ordered_user_params:
  compile_internal_function ce params has_buf nr key trans view ctor ilen
    stmts ret_ty start = ((),end_fn) /\
  fn_has_code start end_fn func /\ start.cs_current_insts = [] /\
  entry_block func = SOME entry /\ entry.bb_label = start.cs_current_bb /\
  ALL_DISTINCT (fn_insts func) /\
  (!inst. MEM inst (fn_insts func) <=> MEM inst (added_insts start end_fn)) /\
  (!cut users. cs_extends start cut /\ cs_extends cut end_fn /\
     FILTER (\i. i.inst_opcode = PARAM) (added_insts start cut) = users /\
     LENGTH users = (if has_buf then 1 else 0) + LENGTH params /\
     param_insts_from 0 users ==>
     EVERY (\i. i.inst_opcode <> PARAM) (added_insts cut end_fn)) ==>
  LENGTH (fn_user_param_insts func) = (if has_buf then 1 else 0) + LENGTH params /\
  !k. k < LENGTH (fn_user_param_insts func) ==>
    param_inst_at k (EL k (fn_user_param_insts func))
Proof
  strip_tac >> drule_all internal_function_user_param_prefix >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> PARAM) (added_insts cut end_fn)` by
    (first_x_assum match_mp_tac >> qexists_tac `users` >> simp[]) >>
  `FILTER (\i. i.inst_opcode = PARAM) (added_insts start end_fn) = users` by
    (drule_all added_insts_append >> disch_then SUBST1_TAC >>
     simp[FILTER_APPEND, FILTER_EQ_NIL]) >>
  `?rest. func.fn_blocks = entry::rest` by
    (Cases_on `func.fn_blocks` >> gvs[entry_block_def]) >>
  `ALL_DISTINCT (fn_user_param_insts func) /\
   !inst. MEM inst (fn_user_param_insts func) ==> MEM inst users` by
    (simp[fn_user_param_insts_def, fn_entry_insts_def] >>
     conj_tac
     >- (irule FILTER_ALL_DISTINCT >>
         qpat_x_assum `ALL_DISTINCT (fn_insts func)` mp_tac >>
         simp[fn_insts_def, fn_insts_blocks_def, ALL_DISTINCT_APPEND]) >>
     qx_gen_tac `inst` >> simp[MEM_FILTER] >> strip_tac >>
     qpat_assum `FILTER _ (added_insts start end_fn) = users` (SUBST1_TAC o SYM) >>
     simp[MEM_FILTER] >>
     `MEM inst (fn_insts func)` by
       (PURE_REWRITE_TAC [fn_insts_def] >>
        qpat_assum `func.fn_blocks = _` SUBST1_TAC >> simp[fn_insts_blocks_def, MEM_APPEND]) >>
     metis_tac[]) >>
  `fn_user_param_insts func = users` by
    (qpat_x_assum `isPREFIX users _` (strip_assume_tac o
       REWRITE_RULE [rich_listTheory.IS_PREFIX_APPEND]) >>
     rename1 `fn_user_param_insts func = users ++ suffix` >>
     Cases_on `suffix` >> gvs[ALL_DISTINCT_APPEND, MEM_APPEND] >> metis_tac[]) >>
  simp[] >> metis_tac[SIMP_RULE bool_ss [arithmeticTheory.ADD_CLAUSES] (Q.SPEC `0` (Q.SPEC `users` param_insts_from_at)), arithmeticTheory.ADD_COMM]
QED

Triviality parameter_filter_agrees_on_user_prologue:
  EVERY (\i. i.inst_opcode = PARAM \/ i.inst_opcode = ALLOCA \/
             i.inst_opcode = MSTORE) insts ==>
  FILTER (\i. is_param_opcode i.inst_opcode) insts =
  FILTER (\i. i.inst_opcode = PARAM) insts
Proof
  Induct_on `insts` >> simp[] >>
  rpt strip_tac >> gvs[is_param_opcode_iff]
QED

Triviality entry_reservation_and_return_buffer_opcodes:
  start.cs_current_insts = [] /\
  (if ctor /\ ilen > 0 then
     do ar <- compile_fixed_region_with_id ilen;
        return (SOME (SND ar).buf_operand) od
   else return NONE) start = (imm,reserved) /\
  (if has_buf then
     do p <- emit_op PARAM [Lit 0w]; return (SOME p) od
   else return NONE) reserved = (rb,rb_end) ==>
  FILTER (\i. is_param_opcode i.inst_opcode) rb_end.cs_current_insts =
    FILTER (\i. i.inst_opcode = PARAM) rb_end.cs_current_insts /\
  LENGTH (FILTER (\i. i.inst_opcode = PARAM) rb_end.cs_current_insts) =
    (if has_buf then 1 else 0)
Proof
  Cases_on `ctor` >> Cases_on `ilen = 0` >> Cases_on `has_buf` >>
  simp[compile_fixed_region_with_id_def, emit_op_def, comp_bind_def, comp_ignore_bind_def,
      comp_return_def, fresh_id_def, fresh_var_def, emit_def, FILTER_APPEND,
      mk_inst_def, is_param_opcode_iff] >>
  rpt strip_tac >> gvs[FILTER_APPEND, mk_inst_def, is_param_opcode_iff]
QED

Theorem internal_function_parameter_prefix_with_retpc:
  compile_internal_function ce params has_buf nr key trans view ctor ilen
    stmts ret_ty start = ((),end_fn) /\
  fn_has_code start end_fn func /\ start.cs_current_insts = [] /\
  entry_block func = SOME entry /\ entry.bb_label = start.cs_current_bb ==>
  ?args_end cut pc users i suffix.
    cs_extends start args_end /\ cs_extends cut end_fn /\
    emit_op RETPC_PARAM [Lit (n2w (LENGTH users))] args_end = (pc,cut) /\
    entry.bb_instructions = cut.cs_current_insts ++ suffix /\
    FILTER (\i. is_param_opcode i.inst_opcode) cut.cs_current_insts = users ++ [i] /\
    FILTER (\i. i.inst_opcode = PARAM) cut.cs_current_insts = users /\
    LENGTH users = (if has_buf then 1 else 0) + LENGTH params /\
    i.inst_opcode = RETPC_PARAM /\ param_inst_at (LENGTH users) i
Proof
  strip_tac >> drule internal_function_entry_cut >> strip_tac >>
  drule compile_internal_function_entry_stages >> strip_tac >>
  drule_all cs_extends_internal_entry_stages >> strip_tac >>
  drule_all entry_reservation_and_return_buffer_opcodes >> strip_tac >>
  drule internal_entry_reserved_prefix >> strip_tac >>
  drule internal_entry_return_param >> strip_tac >>
  rename1 `compile_internal_prologue_args ce params _ rb_end = (pr,args_end)` >>
  drule compile_internal_prologue_args_shape >> strip_tac >>
  drule interleaved_prologue_user_params >>
  disch_then (CONJUNCTS_THEN2 kall_tac (CONJUNCTS_THEN2 ASSUME_TAC kall_tac)) >>
  `added_insts rb_end args_end = new` by
    (simp[added_insts_def, state_insts_def, all_blocks_def, FLAT_APPEND] >>
     PURE_REWRITE_TAC [GSYM LENGTH_APPEND, APPEND_ASSOC, DROP_LENGTH_APPEND] >> REFL_TAC) >>
  drule parameter_filter_agrees_on_user_prologue >> strip_tac >>
  rename1 `emit_op RETPC_PARAM _ args_end = (pc,pc_end)` >>
  drule loweringShapeRulesTheory.emit_op_facts >> strip_tac >>
  `cs_extends start args_end /\ cs_extends start pc_end /\ cs_extends pc_end end_fn` by
    metis_tac[cs_extends_trans] >>
  `fn_has_code start pc_end func` by
    metis_tac[fn_has_code_mid, cs_extends_refl] >>
  `lookup_block start.cs_current_bb func.fn_blocks = SOME entry` by
    (Cases_on `func.fn_blocks` >> fs[entry_block_def, lookup_block_def, FIND_thm] >> gvs[]) >>
  `pc_end.cs_current_bb = start.cs_current_bb` by metis_tac[] >>
  `isPREFIX pc_end.cs_current_insts entry.bb_instructions` by
    metis_tac[fn_has_code_def, optionTheory.SOME_11] >>
  qpat_x_assum `isPREFIX _ _`
    (strip_assume_tac o REWRITE_RULE [rich_listTheory.IS_PREFIX_APPEND]) >>
  qexistsl_tac [`args_end`,`pc_end`,`pc`,
    `FILTER (\i. i.inst_opcode = PARAM) args_end.cs_current_insts`,
    `mk_inst args_end.cs_next_id RETPC_PARAM [Lit (n2w (SND pr))] [out]`] >>
  fs[FILTER_APPEND, mk_inst_def, is_param_opcode_iff, param_inst_at_def]
QED
