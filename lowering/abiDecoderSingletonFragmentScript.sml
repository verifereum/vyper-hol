(* Offset-following singleton composition retains the actual parent's initial state.
   The child contract may describe a fragment with arbitrary decoder CFG. *)
Theory abiDecoderSingletonFragment
Ancestors rich_list[qualified,ignore_grammar]
  abiDecoderSingletonTyped abiDecoderSingletonSetup abiDecoderPointed
  abiDecoderMemorySingletonFragment
  abiDecoderTypedCompose abiDecoderTypedContract abiDecoderCoherence
  abiDecoderDynamic abiDecoderAppend abiDecoderContract
  abiDecoderEmpty abiDecoderReservation exprSimAbiDecodeCompositePrefix
  fragExec exprLoweringProps compileEnv emitHelper emitHelperProps valueEncoding
  venomExecSemantics venomState instIdxIndep combin list

Definition abi_decoder_pure_prefix_def:
  abi_decoder_pure_prefix initial mid <=>
    (!op w. eval_operand op initial = SOME w ==> eval_operand op mid = SOME w) /\
    mid.vs_memory = initial.vs_memory /\
    mid.vs_call_ctx = initial.vs_call_ctx /\
    mid.vs_data_section = initial.vs_data_section
End

Theorem abi_decoder_pure_prefix_inst_idx[simp]:
  abi_decoder_pure_prefix initial (mid with vs_inst_idx := ix) <=>
  abi_decoder_pure_prefix initial mid
Proof
  simp[abi_decoder_pure_prefix_def, eval_op_inst_idx]
QED

Theorem abi_decoder_memory_pure_prefix_to_pure_prefix:
  abi_decoder_memory_pure_prefix initial mid ==> abi_decoder_pure_prefix initial mid
Proof
  simp[abi_decoder_memory_pure_prefix_def, abi_decoder_pure_prefix_def]
QED

Theorem abi_decoder_memory_pure_prefix_conj:
  P /\ abi_decoder_memory_pure_prefix initial mid ==>
  P /\ abi_decoder_pure_prefix initial mid
Proof
  strip_tac >> conj_tac >- first_assum ACCEPT_TAC >>
  irule abi_decoder_memory_pure_prefix_to_pure_prefix >> first_assum ACCEPT_TAC
QED


Theorem abi_decoder_singleton_post_function:
  abi_decoder_post (TupleTV [tv]) (ArrayV (TupleV [v])) st' d outsz b cap initial =
  abi_decoder_post tv v st' d outsz b cap initial
Proof
  simp[FUN_EQ_THM, abi_decoder_singleton_post]
QED

Theorem abi_decoder_singleton_setup_fragment:
  abi_decode_singleton_setup dst src opc base_op hi st = ((child_src,child_dst),middle) /\
  abi_decoder_recursive_pre ce env sf (TupleT [ty]) (TupleTV [tv]) di
    (ListV [av]) (ArrayV (TupleV [v])) st last src dst opc base_op hi B sb d b cap initial /\
  is_dynamic (vyper_to_abi_type env ty) ==>
  frag_exec ctx st middle (\s. s = initial)
    (\mid. abi_decoder_recursive_pre ce env sf ty tv (type_to_abi_dec_info sf ce ty)
       av v middle last child_src child_dst opc base_op hi B (sb + 32) d b cap mid /\
       abi_decoder_pure_prefix initial mid) (K F)
Proof
  strip_tac >>
  `abi_decode_source_opcode opc` by
    fs[abi_decoder_recursive_pre_def, abi_decoder_pre_def, abi_decoder_ranges_def] >>
  drule_all abi_decode_singleton_setup_shape >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
     (emitted_insts st middle)` by fs[EVERY_CONJ] >>
  irule frag_exec_run_inst_seq >> simp[] >>
  drule_all abi_decoder_singleton_recursive_setup >> strip_tac >>
  qexists_tac `t` >>
  simp[abi_decoder_recursive_pre_inst_idx, abi_decoder_pure_prefix_def,
       eval_op_inst_idx]
QED

Theorem abi_decoder_singleton_child_fragment:
  frag_exec ctx middle st' (\s. s = mid)
    (abi_decoder_post tv v st' d outsz b cap mid) (K F) /\
  abi_decoder_pure_prefix initial mid ==>
  frag_exec ctx middle st' (\s. s = mid)
    (abi_decoder_post (TupleTV [tv]) (ArrayV (TupleV [v]))
       st' d outsz b cap initial) (K F)
Proof
  strip_tac >> irule frag_exec_conseq >>
  qexistsl_tac [`\s. s = mid`, `abi_decoder_post tv v st' d outsz b cap mid`, `K F`] >>
  simp[abi_decoder_singleton_post] >> rpt strip_tac >>
  irule abi_decoder_post_pure_prefix >> qexists_tac `mid` >>
  fs[abi_decoder_pure_prefix_def]
QED

Theorem abi_decoder_singleton_child_fragment_memory:
  frag_exec ctx middle st' (\s. s = mid)
    (abi_decoder_post tv v st' d outsz b cap mid) (K F) ==>
  abi_decoder_memory_pure_prefix initial mid ==>
  frag_exec ctx middle st' (\s. s = mid)
    (abi_decoder_post (TupleTV [tv]) (ArrayV (TupleV [v]))
       st' d outsz b cap initial) (K F)
Proof
  metis_tac[abi_decoder_singleton_child_fragment,
    abi_decoder_memory_pure_prefix_to_pure_prefix]
QED

Theorem abi_decoder_offset_singleton_child_compile:
  dec_info_needs_offset di /\ opc <> MLOAD /\
  compile_abi_decode_to_buf dst src opc base_op hi (DecComplex T [(di,32,mem_sz)]) st = ((),st') /\
  abi_decode_singleton_setup dst src opc base_op hi st = ((child_src,child_dst),middle) ==>
  compile_abi_decode_to_buf child_dst child_src opc base_op hi di middle = ((),st')
Proof
  strip_tac >>
  qhdtm_x_assum `compile_abi_decode_to_buf` mp_tac >>
  asm_simp_tac bool_ss [abi_decode_dynamic_singleton_phases, comp_bind_def, LET_THM,
                       pairTheory.FST, pairTheory.SND, pairTheory.UNCURRY_DEF]
QED

Theorem abi_decoder_offset_singleton_fragment:
  compile_abi_decode_to_buf dst src opc base_op hi
    (DecComplex T [(type_to_abi_dec_info sf ce ty,32,mem_sz)]) st = ((),st') /\
  abi_decoder_recursive_pre ce env sf (TupleT [ty]) (TupleTV [tv])
    (DecComplex T [(type_to_abi_dec_info sf ce ty,32,mem_sz)])
    (ListV [av]) (ArrayV (TupleV [v])) st last src dst opc base_op hi B sb d b cap initial /\
  dec_info_needs_offset (type_to_abi_dec_info sf ce ty) /\
  (!child_src child_dst middle mid.
    ((opc = MLOAD /\
        abi_decode_memory_singleton_setup dst src base_op hi st = ((child_src,child_dst),middle)) \/
     (opc <> MLOAD /\
        abi_decode_singleton_setup dst src opc base_op hi st = ((child_src,child_dst),middle))) /\
    abi_decoder_recursive_pre ce env sf ty tv (type_to_abi_dec_info sf ce ty)
      av v middle last child_src child_dst opc base_op hi B (sb + 32) d b cap mid ==>
    frag_exec ctx middle st' (\s. s = mid)
      (abi_decoder_post tv v st' d (type_memory_bytes ce ty) b cap mid) (K F)) ==>
  frag_exec ctx st st' (\s. s = initial)
    (abi_decoder_post (TupleTV [tv]) (ArrayV (TupleV [v]))
       st' d (type_memory_bytes ce ty) b cap initial) (K F)
Proof
  strip_tac >>
  qhdtm_assum `abi_decoder_recursive_pre`
    (strip_assume_tac o PURE_REWRITE_RULE [abi_decoder_recursive_pre_def]) >>
  drule_all abi_decoder_coherent_singleton_dynamic >> strip_tac >>
  `abi_decoder_coherent ce env sf ty tv` by
    fs[abi_decoder_recursive_pre_def, abi_decoder_coherent_tuple_iff] >>
  `abi_decoder_dynamic (type_to_abi_dec_info sf ce ty)` by
    (drule_all abi_decoder_coherent_dynamic >> simp[]) >>
  qhdtm_x_assum `compile_abi_decode_to_buf` mp_tac >>
  Cases_on `opc = MLOAD`
  >- (gvs[] >> strip_tac >>
      qhdtm_x_assum `compile_abi_decode_to_buf` mp_tac >>
      qpat_assum `DecComplex T [(type_to_abi_dec_info sf ce ty,32,mem_sz)] =
        type_to_abi_dec_info sf ce (TupleT [ty])`
        (fn th => REWRITE_TAC [GSYM th]) >>
      asm_simp_tac bool_ss [abi_decode_memory_singleton_phases, comp_bind_def, LET_THM] >>
      pairarg_tac >> strip_tac >>
      PairCases_on `child_ops` >> gvs[] >>
      rename1 `abi_decode_memory_singleton_setup dst src base_op hi st = ((child_src,child_dst),middle)` >>
      qpat_assum `!mid. abi_decoder_recursive_pre ce env sf ty tv
         (type_to_abi_dec_info sf ce ty) av v middle last child_src child_dst MLOAD base_op hi B
         (sb + 32) d b cap mid ==> frag_exec ctx middle st' (\s. s = mid)
         (abi_decoder_post tv v st' d (type_memory_bytes ce ty) b cap mid) (K F)` assume_tac >>
      qpat_assum `abi_decode_memory_singleton_setup dst src base_op hi st = ((child_src,child_dst),middle)` assume_tac >>
      drule_all abi_decoder_memory_singleton_setup_fragment >> strip_tac >>
      qpat_x_assum `abi_decode_memory_singleton_setup dst src base_op hi st = ((child_src,child_dst),middle)` mp_tac >>
      Cases_on `abi_decode_complex_end_guard src hi 32 st` >>
      rename1 `_ = (guard_result,c1)` >>
      Cases_on `compile_getelemptr_abi src T 0 MLOAD base_op hi c1` >>
      Cases_on `emit_op ADD [dst; Lit 0w] r` >>
      simp[abi_decode_memory_singleton_setup_def, comp_bind_def,
        comp_ignore_bind_def, comp_return_def, LET_THM] >>
      `abi_decode_complex_end_guard src hi 32 st = ((),c1)` by
        (qpat_x_assum `abi_decode_complex_end_guard _ _ _ _ = (guard_result,c1)` mp_tac >> simp[]) >>
      drule_all abi_decoder_complex_end_guard_code >> strip_tac >>
      drule_all abi_decode_member_pointer_prefix_shape >> strip_tac >>
      `emit_op ADD [dst; Lit 0w] r = (child_dst,middle)` by
        (qpat_x_assum `abi_decode_memory_singleton_setup dst src base_op hi st = ((child_src,child_dst),middle)` mp_tac >>
         qpat_x_assum `emit_op ADD [dst; Lit 0w] r = (q',r'')` mp_tac >>
         simp[abi_decode_memory_singleton_setup_def, comp_bind_def,
           comp_ignore_bind_def, comp_return_def, LET_THM]) >>
      `inst_extends r middle` by
        (drule_all emitted_insts_emit_op >> strip_tac >> simp[inst_extends_def]) >>
      `middle.cs_blocks = st.cs_blocks /\ middle.cs_current_bb = st.cs_current_bb` by
        (drule_all emit_op_extends >> gvs[same_blocks_def]) >>
      `isPREFIX c1.cs_current_insts r.cs_current_insts` by
        (qpat_x_assum `inst_extends c1 r` mp_tac >> simp[inst_extends_def]) >>
      `isPREFIX r.cs_current_insts middle.cs_current_insts` by
        (qpat_x_assum `inst_extends r middle` mp_tac >> simp[inst_extends_def]) >>
      `isPREFIX st.cs_current_insts r.cs_current_insts` by
        (irule listTheory.isPREFIX_TRANS >> qexists_tac `c1.cs_current_insts` >> simp[]) >>
      `isPREFIX st.cs_current_insts middle.cs_current_insts` by
        (irule listTheory.isPREFIX_TRANS >> qexists_tac `r.cs_current_insts` >> simp[]) >>
      `cs_extends st middle` by
        (irule cs_extends_same_block >> simp[]) >>
      `cs_extends middle st'` by (drule_all cs_extends_abi_decode >> simp[]) >>
      irule frag_exec_initial_seq >>
      qexistsl_tac [`\mid. abi_decoder_recursive_pre ce env sf ty tv
         (type_to_abi_dec_info sf ce ty) av v middle last child_src child_dst MLOAD base_op hi B
         (sb + 32) d b cap mid /\ abi_decoder_memory_pure_prefix initial mid`, `middle`] >>
      simp[] >> (boolLib.rpt boolLib.gen_tac >> boolLib.rpt boolLib.disch_tac >>
        boolLib.irule (DB.fetch "abiDecoderSingletonFragment" "abi_decoder_singleton_child_fragment_memory") >> simp[]))
  >- (gvs[] >> strip_tac >>
      qhdtm_x_assum `compile_abi_decode_to_buf` mp_tac >>
      qpat_assum `DecComplex T [(type_to_abi_dec_info sf ce ty,32,mem_sz)] =
        type_to_abi_dec_info sf ce (TupleT [ty])`
        (fn th => REWRITE_TAC [GSYM th]) >>
      asm_simp_tac bool_ss [abi_decode_dynamic_singleton_phases, comp_bind_def, LET_THM] >>
      pairarg_tac >> strip_tac >>
      rename1 `abi_decode_singleton_setup dst src opc base_op hi st = (child_ops,middle)` >>
      PairCases_on `child_ops` >> gvs[] >>
      rename1 `abi_decode_singleton_setup dst src opc base_op hi st = ((child_src,child_dst),middle)` >>
      `compile_abi_decode_to_buf child_dst child_src opc base_op hi
         (type_to_abi_dec_info sf ce ty) middle = ((),st')` by
        (qpat_x_assum `_ = ((),st')` mp_tac >> asm_simp_tac bool_ss [pairTheory.UNCURRY_DEF]) >>
      drule_all abi_decoder_singleton_setup_fragment >> strip_tac >>
      `abi_decode_source_opcode opc` by
        fs[abi_decoder_recursive_pre_def, abi_decoder_pre_def, abi_decoder_ranges_def] >>
      drule_all abi_decode_singleton_setup_shape >> strip_tac >>
      `cs_extends st middle` by (irule cs_extends_same_block >> simp[]) >>
      `cs_extends middle st'` by (drule_all cs_extends_abi_decode >> simp[]) >>
      irule frag_exec_initial_seq >>
      qexistsl_tac [`\mid. abi_decoder_recursive_pre ce env sf ty tv
         (type_to_abi_dec_info sf ce ty) av v middle last child_src child_dst opc base_op hi B
         (sb + 32) d b cap mid /\ abi_decoder_pure_prefix initial mid`, `middle`] >>
      simp[] >> rpt strip_tac >>
      irule abi_decoder_singleton_child_fragment >> conj_tac
      >- (first_x_assum irule >> simp[]) >> simp[])
QED
