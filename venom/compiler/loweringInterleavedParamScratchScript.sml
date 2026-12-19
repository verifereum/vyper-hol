Theory loweringInterleavedParamScratch
Ancestors
  compilerInstructionSuffix intCallPrologueShape moduleLowering compileEnv
  emitHelperProps exprLoweringProps loweringShapeDefs callLayoutDefs
  venomInst finite_map list rich_list pair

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
