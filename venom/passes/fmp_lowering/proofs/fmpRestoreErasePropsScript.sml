Theory fmpRestoreEraseProps
Ancestors
  fmpAnalysisDefs fmpRestoreCheck fmpRestoreErase venomInst list

Theorem strip_dalloca_restores_insts:
  fn_insts (strip_dalloca_restores fn) =
  FILTER (\i. i.inst_opcode <> SETFMP) (fn_insts fn)
Proof
  `!blocks. fn_insts_blocks (MAP (\bb. bb with bb_instructions :=
      FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions) blocks) =
    FILTER (\i. i.inst_opcode <> SETFMP) (fn_insts_blocks blocks)`
    by (Induct >> simp[fn_insts_blocks_def, FILTER_APPEND_DISTRIB]) >>
  simp[strip_dalloca_restores_def, fn_insts_def]
QED

Theorem strip_dalloca_restores_no_raw:
  no_raw_fmp_ops fn ==> strip_dalloca_restores fn = fn
Proof
  strip_tac >>
  `!bb. MEM bb fn.fn_blocks ==> EVERY (\i. i.inst_opcode <> SETFMP)
       bb.bb_instructions` by
    (rw[EVERY_MEM] >>
     fs[no_raw_fmp_ops_def, fn_insts_def] >>
     metis_tac[fmp_fn_insts_blocks_intro, is_raw_fmp_opcode_def]) >>
  `MAP (\bb. bb with bb_instructions :=
      FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions) fn.fn_blocks =
    fn.fn_blocks` suffices_by simp[strip_dalloca_restores_def] >>
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [GSYM (CONJUNCT2 MAP_ID)])) >>
  irule MAP_CONG >> simp[basic_block_component_equality, FILTER_EQ_ID]
QED

Theorem lookup_function_strip_ctx_dalloca_restores:
  lookup_function name ctx.ctx_functions = SOME fn /\ no_raw_fmp_ops fn ==>
  lookup_function name (strip_ctx_dalloca_restores ctx).ctx_functions =
    SOME fn
Proof
  strip_tac >>
  `!g. (strip_dalloca_restores g).fn_name = g.fn_name` by
    simp[strip_dalloca_restores_def] >>
  simp[strip_ctx_dalloca_restores_def, lookup_function_map,
       strip_dalloca_restores_no_raw]
QED

Theorem pre_fmp_syntax_ok_restore:
  pre_fmp_syntax_ok fn /\ MEM i (fn_insts fn) /\ i.inst_opcode = SETFMP ==>
  ?v alloc.
    i.inst_outputs = [] /\ i.inst_operands = [Var v] /\
    FILTER (\d. MEM v d.inst_outputs) (fn_insts fn) = [alloc] /\
    alloc.inst_opcode = DALLOCA /\ alloc.inst_outputs = [v]
Proof
  rw[pre_fmp_syntax_ok_def, EVERY_MEM] >>
  first_x_assum drule >>
  simp[pre_fmp_opcode_def, CasePreds ["list", "operand"]] >>
  strip_tac >> gvs[] >> metis_tac[]
QED

Theorem pre_fmp_syntax_ok_intro:
  (!i. MEM i (fn_insts fn) /\ ~pre_fmp_opcode i.inst_opcode ==>
    i.inst_opcode = SETFMP /\ i.inst_outputs = [] /\
    ?v alloc.
      i.inst_operands = [Var v] /\
      FILTER (\d. MEM v d.inst_outputs) (fn_insts fn) = [alloc] /\
      alloc.inst_opcode = DALLOCA /\ alloc.inst_outputs = [v]) ==>
  pre_fmp_syntax_ok fn
Proof
  strip_tac >> simp[pre_fmp_syntax_ok_def, EVERY_MEM] >>
  rpt strip_tac >> Cases_on `pre_fmp_opcode inst.inst_opcode` >> simp[] >>
  first_x_assum drule_all >> rpt strip_tac >> gvs[]
QED

Theorem pre_fmp_syntax_ok_opcode:
  pre_fmp_syntax_ok fn /\ MEM i (fn_insts fn) ==>
  pre_fmp_opcode i.inst_opcode \/ i.inst_opcode = SETFMP
Proof
  simp[pre_fmp_syntax_ok_def, EVERY_MEM] >> strip_tac >>
  first_x_assum drule >> metis_tac[]
QED

Theorem fmp_scan_insts_flags[local]:
  fmp_scan_insts insts =
    <|fi_needs_fmp := EXISTS (\i. fmp_opcode_needs_fmp i.inst_opcode) insts;
      fi_publishes_fmp := EXISTS (\i. fmp_opcode_publishes_fmp i.inst_opcode)
                                insts|>
Proof
  Induct_on `insts` >>
  simp[fmp_scan_insts_def, fmp_info_bottom_def, fmp_info_join_def]
QED

Theorem fmp_direct_info_strip_dalloca_restores:
  pre_fmp_syntax_ok fn ==>
  fmp_direct_info (strip_dalloca_restores fn) = fmp_direct_info fn
Proof
  strip_tac >>
  simp[fmp_direct_info_def, strip_dalloca_restores_insts, fmp_scan_insts_flags,
       EXISTS_MEM, MEM_FILTER, fmp_opcode_publishes_fmp_def] >>
  conj_tac >- (
    eq_tac >- metis_tac[] >>
    strip_tac >>
    rename1 `MEM inst (fn_insts fn)` >>
    Cases_on `inst.inst_opcode = SETFMP`
    >- (drule_all pre_fmp_syntax_ok_restore >> strip_tac >>
        `MEM alloc (fn_insts fn)` by metis_tac[MEM, MEM_FILTER] >>
        qexists_tac `alloc` >> simp[fmp_opcode_needs_fmp_def]) >>
    qexists_tac `inst` >> simp[]) >>
  eq_tac >- metis_tac[] >>
  strip_tac >> rename1 `MEM inst (fn_insts fn)` >>
  qexists_tac `inst` >> simp[]
QED
