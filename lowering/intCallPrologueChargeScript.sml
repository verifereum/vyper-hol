Theory intCallPrologueCharge
Ancestors
  intCallCallee intCallPrologueShape exprLoweringProps
  moduleLowering emitHelper compileEnv finite_map list venomInst

Triviality materialize_internal_param_charge:
  materialize_internal_params ce [(name,stack,arg)] st = (ce',st') /\
  (!off sz. FLOOKUP ce.ce_vars name = SOME (MemLoc off sz) ==> sz < dimword (:256)) ==>
  SUM (MAP alloca_lit_size (FILTER (\i. i.inst_opcode = ALLOCA) (emitted_insts st st'))) =
  internal_stack_size ce [(name,stack)]
Proof
  Cases_on `stack` >>
  Cases_on `FLOOKUP ce.ce_vars name` >>
  gvs[materialize_internal_params_def, internal_stack_size_def, comp_return_def,
      emitted_insts_def] >>
  Cases_on `x` >>
  gvs[materialize_internal_params_def, internal_stack_size_def, comp_return_def,
      comp_bind_def, comp_ignore_bind_def, emit_op_def, emit_void_def,
      fresh_var_def, fresh_id_def, emit_def, emitted_insts_def, mk_inst_def,
      alloca_lit_size_def, rich_listTheory.DROP_LENGTH_APPEND] >>
  strip_tac >> qpat_x_assum `_ = st'` (SUBST_ALL_TAC o SYM) >>
  simp[] >> PURE_ONCE_REWRITE_TAC [GSYM APPEND_ASSOC] >>
  simp[rich_listTheory.DROP_LENGTH_APPEND, alloca_lit_size_def]
QED

Theorem internal_prologue_args_alloca_charge:
  !params ce idx st pr st'.
    compile_internal_prologue_args ce params idx st = (pr,st') /\
    ALL_DISTINCT (MAP FST params) /\
    (!name off sz. MEM name (MAP FST params) /\
       FLOOKUP ce.ce_vars name = SOME (MemLoc off sz) ==> sz < dimword (:256)) ==>
    SUM (MAP alloca_lit_size (FILTER (\i. i.inst_opcode = ALLOCA) (emitted_insts st st'))) =
    internal_stack_size ce params
Proof
  Induct >- simp[compile_internal_prologue_args_def, comp_return_def,
                  internal_stack_size_def, emitted_insts_def] >>
  Cases >> rpt gen_tac >>
  simp[compile_internal_prologue_args_def, comp_bind_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >>
  rename1 `emit_op PARAM _ st = (arg,cap)` >>
  rename1 `materialize_internal_params ce [(name,stack,arg)] cap = (ce',mid)` >>
  drule materialize_internal_param_charge >> simp[] >> strip_tac >>
  qpat_assum `materialize_internal_params _ _ _ = _`
    (strip_assume_tac o MATCH_MP (SPEC_ALL materialize_internal_params_shape)) >>
  `internal_stack_size ce' params = internal_stack_size ce params` by
    (qabbrev_tac `rest = params` >>
     `!n. MEM n (MAP FST rest) ==> FLOOKUP ce'.ce_vars n = FLOOKUP ce.ce_vars n` by
       (rpt strip_tac >> first_x_assum irule >> fs[Abbr `rest`] >> metis_tac[]) >>
     qpat_x_assum `Abbrev (rest = params)` kall_tac >>
     qpat_x_assum `!n. MEM n (MAP FST rest) ==> _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     Induct_on `rest` >> simp[internal_stack_size_def] >>
     Cases >> simp[internal_stack_size_def] >> metis_tac[]) >>
  `!n off sz. MEM n (MAP FST params) /\
     FLOOKUP ce'.ce_vars n = SOME (MemLoc off sz) ==> sz < dimword (:256)` by
    (rpt gen_tac >> strip_tac >>
     `n <> name` by (CCONTR_TAC >> gvs[]) >>
     qpat_assum `!n. ~MEM n (MAP FST [(name,stack,arg)]) ==> _`
       (qspec_then `n` mp_tac) >>
     simp[] >> strip_tac >>
     qpat_assum `!n off sz. (n = name \/ _) /\ _ ==> _`
       (qspecl_then [`n`,`off`,`sz`] mp_tac) >> simp[]) >>
  qpat_assum `!ce idx st pr st'. _`
    (qspecl_then [`ce'`,`idx + 1`,`mid`,`pr`,`st'`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  strip_tac >>
  `cap.cs_current_insts = st.cs_current_insts ++ emitted_insts st cap /\
    FILTER (\i. i.inst_opcode = ALLOCA) (emitted_insts st cap) = []` by
    gvs[emit_op_def, comp_bind_def, comp_ignore_bind_def, fresh_var_def, fresh_id_def,
        emit_def, comp_return_def, emitted_insts_def, mk_inst_def,
        rich_listTheory.DROP_LENGTH_APPEND] >>
  `emitted_insts st st' =
     emitted_insts st cap ++ emitted_insts cap mid ++ emitted_insts mid st'` by
    (qpat_assum `compile_internal_prologue_args ce' params _ mid = _`
       (strip_assume_tac o MATCH_MP (SPEC_ALL compile_internal_prologue_args_shape)) >>
     `mid.cs_current_insts = cap.cs_current_insts ++ emitted_insts cap mid` by
       qpat_assum `mid.cs_current_insts = cap.cs_current_insts ++ _`
         (fn th => REWRITE_TAC[emitted_insts_def, th, rich_listTheory.DROP_LENGTH_APPEND]) >>
     `st'.cs_current_insts = mid.cs_current_insts ++ emitted_insts mid st'` by
       qpat_assum `st'.cs_current_insts = mid.cs_current_insts ++ _`
         (fn th => REWRITE_TAC[emitted_insts_def, th, rich_listTheory.DROP_LENGTH_APPEND]) >>
     mp_tac (Q.SPECL [`cap`,`mid`,`st'`] emitted_insts_append) >>
     (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
     `st'.cs_current_insts = cap.cs_current_insts ++ emitted_insts cap st'` by
       (qpat_assum `emitted_insts cap st' = _` SUBST1_TAC >>
        PURE_ONCE_REWRITE_TAC [APPEND_ASSOC] >> asm_rewrite_tac[]) >>
     mp_tac (Q.SPECL [`st`,`cap`,`st'`] emitted_insts_append) >>
     (impl_tac >- asm_rewrite_tac[]) >> asm_rewrite_tac[APPEND_ASSOC]) >>
  qpat_assum `emitted_insts st st' = _` SUBST1_TAC >>
  asm_simp_tac bool_ss [FILTER_APPEND_DISTRIB, MAP_APPEND, SUM_APPEND, MAP, SUM, arithmeticTheory.ADD_CLAUSES] >>
  simp[NoAsms, internal_stack_size_def]
QED
