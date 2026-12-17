Theory bodyFullAbiDecodeComplexPrefix
Ancestors
  bodyFullHashKeccakFixed[qualified,ignore_grammar]
  exprSimWordBuiltins[qualified,ignore_grammar]
  bodyPtrBopScalarOutcome
  bodyFullAbiDecodeInterface bodyFullAbiDecodeFiniteGuard
  bodyFullAbiDecodeFiniteObserved bodyFullAbiDecodeRelativeLoadExact
  abiDecoderComplexHead abiDecodePtrMemberFrame abiDecodeRejectComplexHead
  abiDecodeValidMemberTraversal abiMalformedEntryProps stateFrame
  bodyFullAbiDecodeFiniteGuardEffect[qualified,ignore_grammar]
  bodyFullAbiDecodeBytesArithmetic abiDecodePtrPrims abiDecoderCoherence abiDecoderMemberInfos vyperABI valueEncoding
  abiDecoderAppend allocasBelowFmpUpdatesProps
  abiDecoderReentry bodyPtrTypeBuiltinsBounds loweringStateRelDefs
  emitHelper compileEnv emitHelperProps exprLowering exprLoweringProps abiEncoder venomExecSemantics
  venomInst venomState words list rich_list finite_map

(* Runtime guard totality needs operand liveness, not global freshness. *)
Theorem abi_decode_complex_header_run[local]:
  emit_op ADD [pos;Lit (n2w static_sz)] sa = (e,sm) /\
  compile_abi_decode_end_check e hi sm = ((),sb) /\
  abi_decoder_operand_live sa.cs_next_var pos /\
  abi_decoder_operand_live sa.cs_next_var hi /\
  eval_operand pos s = SOME (n2w off) /\
  eval_operand hi s = SOME (n2w h) /\
  off+static_sz < dimword (:256) /\ h < dimword (:256) ==>
  if off+static_sz <= h then ?t. run_inst_seq (emitted_insts sa sb) s = OK t
  else ?t. run_inst_seq (emitted_insts sa sb) s = Abort Revert_abort t
Proof
  simp[compile_abi_decode_end_check_def, comp_bind_def, comp_ignore_bind_def,
    emit_op_def, emit_void_def, fresh_var_def, fresh_id_def,
    emit_def, comp_return_def] >>
  strip_tac >> gvs[] >>
  `!n w u. sa.cs_next_var <= n ==>
    eval_operand pos (update_var (STRING #"%" (toString n)) w u) = eval_operand pos u /\
    eval_operand hi (update_var (STRING #"%" (toString n)) w u) = eval_operand hi u` by
    (rpt strip_tac >> irule exprSimWordBuiltinsTheory.eval_operand_update_not_fresh >>
     qexists_tac `sa` >> simp[] >> rpt strip_tac >>
     gvs[abi_decoder_operand_live_def, abi_decoder_older_vars_def, not_fresh_at_def]) >>
  simp_tac (srw_ss()) [emitted_insts_def] >>
  pure_rewrite_tac[GSYM APPEND_ASSOC] >>
  simp_tac (srw_ss()) [DROP_LENGTH_APPEND] >>
  `!w u. eval_operand (Lit w) u = SOME w` by simp[eval_operand_def] >>
  `!x w u. eval_operand (Var x) (update_var x w u) = SOME w` by
    simp[eval_operand_update_var] >>
  simp[Once run_inst_seq_def, mk_inst_def, step_inst_base_opcode_eqs, exec_pure2_def] >>
  simp[Once run_inst_seq_def, step_inst_base_opcode_eqs, exec_pure2_def,
       word_add_n2w, w2n_n2w, arithmeticTheory.LESS_MOD] >>
  simp[Once run_inst_seq_def, step_inst_base_opcode_eqs, exec_pure1_def] >>
  simp[run_inst_seq_def, step_inst_base_opcode_eqs, bool_to_word_def] >>
  Cases_on `off + static_sz <= h` >>
  simp[exec_pure2_def, exec_pure1_def, bool_to_word_def,
       word_add_n2w, w2n_n2w, arithmeticTheory.LESS_MOD]
QED

Theorem abi_decode_coherent_dynamic_memory[local]:
  !ce env sf ty tv. abi_decoder_coherent ce env sf ty tv ==>
    (is_dynamic (vyper_to_abi_type env ty) ==> 32 <= type_memory_size tv)
Proof
  `!tys tvs env.
    LIST_REL (\ty tv. is_dynamic (vyper_to_abi_type env ty) ==>
                       32 <= type_memory_size tv) tys tvs ==>
    (any_dynamic (vyper_to_abi_types env tys) ==>
       32 <= type_memory_size_list tvs)` by
    (Induct_on `tys` >- simp[] >>
     Cases_on `tvs` >> simp[] >> rpt strip_tac >>
     gvs[type_memory_size_def] >> res_tac >> decide_tac) >>
  ho_match_mp_tac abi_decoder_coherent_ind >> rpt conj_tac
  >- (rpt strip_tac >> Cases_on `bt` >>
      gvs[type_memory_size_def] >> Cases_on `b` >>
      gvs[type_memory_size_def])
  >- simp[type_memory_size_def]
  >- (rpt gen_tac >> strip_tac >> Cases_on `bound` >>
      gvs[type_memory_size_def, abi_decoder_header_def,
          vyperValueTheory.evaluate_type_def, AllCaseEqs()] >>
      rpt strip_tac >> first_x_assum drule >> strip_tac >>
      `type_memory_size tv <= n * type_memory_size tv` by
        (Cases_on `n` >> gvs[arithmeticTheory.MULT_SUC]) >>
      metis_tac[arithmeticTheory.LESS_EQ_TRANS])
  >- (rpt gen_tac >> strip_tac >> simp[type_memory_size_def] >>
      metis_tac[])
  >> rpt gen_tac >> strip_tac >>
  `LENGTH (MAP FST args) = LENGTH tvs` by
    (imp_res_tac LIST_REL_LENGTH >> gvs[]) >>
  simp[type_memory_size_def, valueEncodingTypingTheory.type_memory_size_fields_zip] >>
  gvs[] >> metis_tac[]
QED

Theorem abi_decode_coherent_head_memory[local]:
  abi_decoder_coherent ce env sf ty tv ==>
  abi_embedded_static_size ce.ce_struct_fields ty <= type_memory_size tv
Proof
  strip_tac >> drule abi_decoder_coherent_header >>
  simp[abi_decoder_header_def] >> strip_tac >>
  Cases_on `is_dynamic (vyper_to_abi_type env ty)` >>
  gvs[abiDecodeRangesTheory.abi_member_head_size_def] >>
  metis_tac[abi_decode_coherent_dynamic_memory]
QED

Theorem abi_decode_complex_schema[local]:
  abi_decoder_coherent ce env sf ty tv /\
  type_to_abi_dec_info sf ce ty = DecComplex dyn infos ==>
  ?env' sf' tys tvs.
    infos = abi_decoder_member_infos sf' ce tys /\
    LIST_REL (abi_decoder_coherent ce env' sf') tys tvs /\
    type_memory_size tv = SUM (MAP (type_memory_bytes ce) tys)
Proof
  Cases_on `ty`
  >- (Cases_on `b` >> simp[type_to_abi_dec_info_def] >>
      Cases_on `b'` >> simp[type_to_abi_dec_info_def])
  >- (simp[abi_decoder_coherent_tuple_iff, abi_decoder_tuple_infos] >>
      rpt strip_tac >> gvs[] >>
      qexistsl_tac [`env`, `sf`, `l`, `tvs`] >> simp[type_memory_size_def] >>
      drule abi_decoder_member_infos_layout >> simp[])
  >- (Cases_on `b` >>
      simp[type_to_abi_dec_info_def, abi_decoder_fixed_array_infos,
           abi_decoder_coherent_array_iff] >>
      rpt strip_tac >> gvs[] >>
      qexistsl_tac [`env`, `sf`, `REPLICATE n t`, `REPLICATE n tv'`] >>
      simp[LIST_REL_REPLICATE_same, type_memory_size_def,
           abi_decoder_member_infos_def, GSYM REPLICATE_GENLIST,
           SUM_REPLICATE] >>
      drule abi_decoder_coherent_header >> simp[abi_decoder_header_def])
  >- (simp[abi_decoder_coherent_struct_iff] >> rpt strip_tac >>
      drule abi_decoder_struct_infos >>
      disch_then (qspec_then `ce` assume_tac) >>
      `MAP SND (MAP (\(name,ty,sz). (name,ty)) fields) =
            MAP (FST o SND) fields` by
        (simp[MAP_MAP_o, combinTheory.o_DEF, pairTheory.LAMBDA_PROD]) >>
      gvs[] >>
      qexistsl_tac [`env \\ p`, `sf \\ nsid_to_string p`, `MAP (FST o SND) fields`, `tvs`] >>
      simp[type_memory_size_def] >>
      `LENGTH fields = LENGTH tvs` by
        (imp_res_tac LIST_REL_LENGTH >> gvs[]) >>
      simp[valueEncodingTypingTheory.type_memory_size_fields_zip] >>
      drule abi_decoder_member_infos_layout >> simp[])
  >> simp[type_to_abi_dec_info_def]
QED

Theorem abi_decode_member_head_bound[local]:
  !tys tvs. LIST_REL (abi_decoder_coherent ce env sf) tys tvs ==>
  FOLDR (\(_,asz,_) acc. asz + acc) 0
    (abi_decoder_member_infos sf ce tys) <= SUM (MAP (type_memory_bytes ce) tys)
Proof
  Induct_on `tys` >- simp[abi_decoder_member_infos_def] >>
  Cases_on `tvs` >> simp[] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >>
  drule abi_decode_coherent_head_memory >>
  drule abi_decoder_coherent_header >>
  simp[abi_decoder_header_def] >> rpt strip_tac >>
  gvs[abi_decoder_member_infos_def]
QED

Theorem abi_decode_complex_head_fits_memory:
  abi_decoder_coherent ce env sf ty tv /\
  type_to_abi_dec_info sf ce ty = DecComplex dyn infos ==>
  FOLDR (\(_,asz,_) acc. asz+acc) 0 infos <= type_memory_size tv
Proof
  strip_tac >> drule_all abi_decode_complex_schema >> strip_tac >>
  drule abi_decode_member_head_bound >> simp[]
QED

Theorem abi_decode_member_head_sum[local]:
  !tys. FOLDR (\(_,asz,_) acc. asz + acc) 0
    (abi_decoder_member_infos sf ce tys) =
    SUM (MAP (abi_embedded_static_size ce.ce_struct_fields) tys)
Proof
  Induct >> simp[abi_decoder_member_infos_def] >>
  gvs[abi_decoder_member_infos_def]
QED

(* Syntactic quotations from Interface; no new HOL predicates. *)
val owned_decoder_state = ``\st s G tn.
  alloca_history fn s /\ lo <= s.vs_alloca_next /\
  s0.vs_alloca_next <= s.vs_alloca_next /\
  abi_decode_ptr_window G tn s input input_word (LENGTH input_bytes) /\
  mem_bytes_at (w2n input_word) (LENGTH input_bytes) s.vs_memory = input_bytes /\
  w2n input_word + LENGTH input_bytes <= s.vs_alloca_next /\
  FLOOKUP s.vs_allocas output_id = SOME (output_base,output_cap) /\
  lookup_var output s = SOME (n2w output_base) /\
  ptr_covers G tn output s output_cap /\
  output_base + output_cap < dimword (:256) /\
  (!aid off sz. FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\
      aid < origin.cs_next_id ==> off+sz <= s.vs_alloca_next) /\
  (!name b sz. local_region ce es0.scopes s0 name b sz ==>
      b+sz <= s.vs_alloca_next) /\
  EVERY (\(aid,p,b,k,bytes).
    aid < st.cs_next_id /\ FLOOKUP s.vs_allocas aid = SOME (b,k) /\
    lookup_var p s = SOME (n2w b) /\ ptr_covers G tn p s k /\
    op_taint tn (Var p) = {} /\ k = LENGTH bytes /\
    mem_bytes_at b k s.vs_memory = bytes /\ b+k <= s.vs_alloca_next) live /\
  EVERY (\(a,bytes). mem_bytes_at a (LENGTH bytes) s.vs_memory = bytes) protected /\
  (!H. V H ==> stmt_state_rel H ctx fn ce cx es s /\
    ghost_inv_at (DF H) lo delta ce cx es G tn s /\
    ghost_kept_at lo ce es0 origin G0 tn0 s0 G tn) /\
  (?inst. MEM inst (fn_insts fn) /\ inst.inst_opcode = ALLOCA /\
    inst.inst_outputs = [output] /\ inst.inst_id = output_id) /\
  not_local_ptr ce es.scopes output /\ lo <= output_base /\
  (!name b k. local_region ce es.scopes s name b k ==>
    output_base+output_cap <= b \/ b+k <= output_base) /\
  output_id < st.cs_next_id /\ not_fresh_at st output /\
  origin.cs_next_var <= st.cs_next_var /\
  EVERY (\(aid:num,p:string,b:num,k:num,bytes:word8 list). not_fresh_at st p) live``;

val guarded_decoder_pre = ``\start finish dst src opc base_op hi d write_start size s G tn.
  opc = MLOAD /\ fn_has_code start finish fn /\ fn_inst_ids_distinct fn /\
  local_ptrs_reserved ce start /\ (?H. V H) /\
  w2n input_word+LENGTH input_bytes < dimword (:256) /\
  (!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at origin x) /\
  (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at origin x) /\
  ~s.vs_halted /\ s.vs_current_bb = start.cs_current_bb /\
  s.vs_inst_idx = LENGTH start.cs_current_insts /\
  eval_operand dst s = SOME (n2w d) /\
  (?p. dst = Var p /\ ptr_covers G tn p s (write_start-d+size) /\
       FLOOKUP G p = SOME (output_base,output_cap)) /\
  base_op = Lit 0w /\
  (?src_var hi_var off h ib isz.
     src = Var src_var /\ hi = Var hi_var /\
     ~retpc_var fn src_var /\ ~retpc_var fn hi_var /\
     eval_operand src s = SOME (n2w off) /\ eval_operand hi s = SOME (n2w h) /\
     FLOOKUP G input = SOME (ib,isz) /\ FLOOKUP G src_var = SOME (ib,isz) /\
     0 < isz /\ ib+isz < 2 ** 254 /\ ib <= off /\ off <= ib+isz /\ ib <= h /\ h <= ib+isz /\
     w2n input_word <= off /\ off < dimword (:256) /\
     w2n input_word <= h /\ h <= w2n input_word+LENGTH input_bytes) /\
  abi_decode_end_operand G tn src hi /\
  op_taint tn dst = {} /\ op_taint tn src = {} /\
  abi_decoder_operand_live start.cs_next_var dst /\
  abi_decoder_operand_live start.cs_next_var src /\
  abi_decoder_operand_live start.cs_next_var hi /\
  abi_decoder_operand_live start.cs_next_var (Var input) /\
  output_base <= d /\ d <= write_start /\ write_start+size <= output_base+output_cap /\
  (w2n input_word+LENGTH input_bytes <= write_start \/
    write_start+size <= w2n input_word) /\
  EVERY (\(aid,p,b,k,bytes). aid < start.cs_next_id /\
    (b+k <= write_start \/ write_start+size <= b)) live /\
  EVERY (\(a,bytes). a+LENGTH bytes <= write_start \/ write_start+size <= a) protected /\
  (^owned_decoder_state) start s G tn /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ALL_DISTINCT (fn_labels fn) /\ retpc_shape_ok fn /\
  (!bb. MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb ==>
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb)``;

val guarded_to_buf_entry = ``\dst src opc base_op hi info env sf ty tv live protected start finish s G tn d.
    abi_decoder_coherent ce env sf ty tv /\
    info = type_to_abi_dec_info sf ce ty /\
    (?off h. eval_operand src s = SOME (n2w off) /\
       eval_operand hi s = SOME (n2w h) /\ off < dimword (:256) /\
       h <= w2n input_word+LENGTH input_bytes /\
       ((?clamp. info = DecPrimWord clamp) ==>
         off + abi_member_head_size (vyper_to_abi_type env ty) <= h)) /\
    compile_abi_decode_to_buf dst src opc base_op hi info start = ((),finish) /\
    (^guarded_decoder_pre) start finish dst src opc base_op hi d d
      (type_memory_size tv) s G tn``;

(* Exact bounded member antecedent, with the empty prefixes reduced. *)
val empty_member_entry = ``\dst src opc base_op hi elems env sf tys tvs live protected start finish s G tn d.
    LIST_REL (abi_decoder_coherent ce env sf) tys tvs /\
    elems = abi_decoder_member_infos sf ce tys /\ hi <> Lit 0w /\
    (?off h. eval_operand src s = SOME (n2w off) /\
      eval_operand hi s = SOME (n2w h) /\
      off+SUM (MAP (abi_embedded_static_size ce.ce_struct_fields) tys) <= h /\
      h <= w2n input_word+LENGTH input_bytes) /\
    compile_abi_decode_complex_elems dst src opc base_op hi elems 0 0 start =
      ((),finish) /\
    eval_operand dst s = SOME (n2w d) /\
    (^guarded_decoder_pre) start finish dst src opc base_op hi d d
      (SUM (MAP (type_memory_bytes ce) tys)) s G tn``;

Theorem abi_decode_complex_prefix_raw_endpoint_effect:
  !finish.
  (!off. eval_operand src s = SOME (n2w off) /\ off < dimword (:256) ==>
     off + FOLDR (\(_,asz,_) acc. asz+acc) 0 infos < dimword (:256)) /\
  (^guarded_to_buf_entry) dst src opc base_op hi (DecComplex dyn infos)
    env sf ty tv live protected start finish s G tn d ==>
  (?t Gf tnf. (!H. V H ==> gas_origin_ptr_path
    (DF H,lo,explicit,ctx,fn,PG) (s,G,tn) [] (Abort Revert_abort t,Gf,tnf)) /\
    (?e sm sb raw j.
      emit_op ADD [src;Lit (n2w (FOLDR (\(_,asz,_) acc. asz+acc) 0 infos))]
        start = (e,sm) /\
      compile_abi_decode_end_check e hi sm = ((),sb) /\
      run_inst_seq (emitted_insts start sb) s = Abort Revert_abort raw /\
      t = raw with vs_inst_idx := j)) \/
  (?env' sf' tys tvs e sm sb t Gf tnf.
    (?raw. run_inst_seq (emitted_insts start sb) s = OK raw /\
      t = raw with vs_inst_idx := LENGTH sb.cs_current_insts) /\
    infos = abi_decoder_member_infos sf' ce tys /\
    type_memory_size tv = SUM (MAP (type_memory_bytes ce) tys) /\
    emit_op ADD [src;Lit (n2w (SUM (MAP (abi_embedded_static_size ce.ce_struct_fields) tys)))]
      start = (e,sm) /\
    compile_abi_decode_end_check e hi sm = ((),sb) /\
    (!H. V H ==> gas_origin_ptr_path
      (DF H,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK t,Gf,tnf)) /\
    (!x. not_fresh_at start x ==>
      lookup_var x t = lookup_var x s /\ FLOOKUP Gf x = FLOOKUP G x /\
      op_taint tnf (Var x) = op_taint tn (Var x)) /\
    (^empty_member_entry) dst src opc base_op hi infos env' sf' tys tvs live protected
      sb finish t Gf tnf d /\
    tnf.t_mem = tn.t_mem)
Proof
  BETA_TAC >> gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?src_var hi_var off h ib isz. _`
    strip_assume_tac >>
  `type_to_abi_dec_info sf ce ty = DecComplex dyn infos` by metis_tac[] >>
  drule_all abi_decode_complex_schema >> strip_tac >>
  `compile_abi_decode_to_buf dst src MLOAD base_op hi (DecComplex dyn infos) start =
      ((),finish')` by metis_tac[] >>
  `off + FOLDR (\(_,asz,_) acc. asz+acc) 0 infos < dimword (:256)` by
    (first_x_assum drule_all >> simp[]) >>
  `hi <> Lit 0w` by
    (qpat_assum `hi = Var hi_var` (fn th => simp[th])) >>
  drule_all abi_decode_complex_memory_bounded_split >> strip_tac >>
  `FOLDR (\(_,asz,_) acc. asz+acc) 0 infos < dimword (:256)` by
    (drule abi_decode_member_head_bound >>
     asm_rewrite_tac[] >> decide_tac) >>
  `h < dimword (:256)` by decide_tac >>
  drule_all abi_decode_complex_memory_header_shape >> strip_tac >>
  `cs_extends start sb /\ cs_extends sb finish'` by
    (conj_tac
     >- (irule cs_extends_same_block >>
         conj_tac
         >- (qpat_x_assum `compile_abi_decode_end_check _ _ _ = _` mp_tac >>
             qpat_x_assum `emit_op ADD _ _ = _` mp_tac >>
             simp[compile_abi_decode_end_check_def, comp_bind_def,
               comp_ignore_bind_def, emit_op_def, emit_void_def,
               fresh_var_def, fresh_id_def, emit_def, comp_return_def] >>
             rpt strip_tac >> gvs[]) >>
         simp[] >> gvs[inst_extends_def, IS_PREFIX_APPEND]) >>
     metis_tac[cj 2 cs_appends_abi_decode_mutual, fragExecTheory.cs_appends_def]) >>
  `fn_has_code start sb fn /\ fn_has_code sb finish' fn` by
    metis_tac[fragExecTheory.fn_has_code_split] >>
  qabbrev_tac `head_size = FOLDR (\(_,asz,_) acc. asz+acc) 0 infos` >>
  `abi_decode_complex_end_guard src hi head_size start = ((),sb)` by
    (qpat_assum `compile_abi_decode_end_check e hi sm = _` mp_tac >>
     qpat_assum `emit_op ADD _ start = _` mp_tac >>
     qpat_assum `hi <> Lit 0w` (fn th =>
       simp_tac bool_ss [abi_decode_complex_end_guard_def, comp_bind_def,
         Abbr `head_size`, th, LET_THM, pairTheory.UNCURRY]) >>
     disch_then (fn th => rewrite_tac[th]) >> simp[]) >>
  `base_op = Lit 0w /\
    abi_decode_end_operand G tn (Var src_var) (Var hi_var) /\
    abi_decoder_operand_live start.cs_next_var (Var src_var) /\
    abi_decoder_operand_live start.cs_next_var (Var hi_var) /\
    lookup_var src_var s = SOME (n2w off) /\ lookup_var hi_var s = SOME (n2w h) /\
    FLOOKUP G hi_var = SOME (ib,isz) /\
    op_taint tn (Var src_var) = {} /\ op_taint tn (Var hi_var) = {}` by
    (MAP_EVERY (fn pat => qpat_assum pat mp_tac)
       [`abi_decode_end_operand G tn src hi`, `op_taint tn src = {}`,
        `eval_operand src s = SOME (n2w off)`, `eval_operand hi s = SOME (n2w h)`,
        `abi_decoder_operand_live start.cs_next_var src`,
        `abi_decoder_operand_live start.cs_next_var hi`,
        `FLOOKUP G src_var = SOME (ib,isz)`, `base_op = Lit 0w`] >>
     qpat_assum `src = Var src_var` (fn th => rewrite_tac[th]) >>
     qpat_assum `hi = Var hi_var` (fn th => rewrite_tac[th]) >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[abi_decode_end_operand_def, ptrDisciplineTheory.op_prov_def, eval_operand_def]) >>
  `not_fresh_at start src_var /\ not_fresh_at start hi_var /\ not_fresh_at start input` by
    (qpat_assum `abi_decoder_operand_live start.cs_next_var (Var src_var)` mp_tac >>
     qpat_assum `abi_decoder_operand_live start.cs_next_var (Var hi_var)` mp_tac >>
     qpat_assum `abi_decoder_operand_live start.cs_next_var (Var input)` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[abi_decoder_operand_live_def, abi_decoder_older_vars_def, not_fresh_at_def] >>
     metis_tac[]) >>
  `allocas_from lo s /\ output_base+output_cap < 2 ** 254` by
    (qpat_assum `?H. V H` strip_assume_tac >>
     qpat_assum `!H. V H ==> stmt_state_rel H _ _ _ _ _ s /\ _`
       (drule_then (map_every assume_tac o CONJUNCTS)) >>
     conj_tac >- fs[bodyPtrDefsTheory.ghost_inv_at_def] >>
     drule_all abi_decode_source_alloca_bound >> simp[]) >>
  `head_size <= type_memory_size tv` by
    (drule_all abi_decode_complex_head_fits_memory >> simp[Abbr `head_size`]) >>
  `head_size < 2 ** 254` by decide_tac >>
  `sb.cs_current_insts = start.cs_current_insts ++ emitted_insts start sb` by
    (qpat_assum `inst_extends start sb` (ACCEPT_TAC o REWRITE_RULE [inst_extends_def])) >>
  `EVERY (\i. i.inst_opcode <> ALLOCA /\ i.inst_opcode <> GAS /\
                 i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
         (emitted_insts start sb)` by
    (qpat_assum `compile_abi_decode_end_check e hi sm = _` mp_tac >>
     qpat_assum `emit_op ADD _ start = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[compile_abi_decode_end_check_def, comp_bind_def, comp_ignore_bind_def,
          comp_return_def, emit_op_def, emit_void_def, fresh_var_def, fresh_id_def, emit_def] >>
     rpt strip_tac >> gvs[emitted_insts_def] >>
     PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >>
     simp[DROP_LENGTH_APPEND, mk_inst_def, is_terminator_def]) >>
  `(!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at start x) /\
    (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at start x)` by
    (MAP_EVERY (fn pat => qpat_assum pat mp_tac)
       [`!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at origin x`,
        `!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at origin x`,
        `origin.cs_next_var <= start.cs_next_var`] >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[freshWritesTheory.not_fresh_at_mono]) >>
  pop_assum (map_every assume_tac o CONJUNCTS) >>
  Cases_on `off+head_size <= h`
  >- (
    `?t. run_inst_seq (emitted_insts start sb) s = OK t` by
      (drule_all abi_decode_complex_header_run >> simp[]) >>
    pop_assum strip_assume_tac >>
    `abi_decode_ptr_window G tn s src_var (n2w off) (w2n (n2w h:bytes32) - w2n (n2w off:bytes32))` by
      (rewrite_tac[abi_decode_ptr_window_def] >>
       conj_tac >- first_assum ACCEPT_TAC >>
       conj_tac
       >- (rewrite_tac[bodyPtrDefsTheory.ptr_covers_def] >>
           conj_tac >- first_assum ACCEPT_TAC >>
           qexistsl [`n2w off`, `ib`, `isz`] >>
           simp[w2n_n2w, arithmeticTheory.LESS_MOD] >> decide_tac) >>
       qpat_assum `abi_decode_ptr_window G tn s input input_word (LENGTH input_bytes)`
         (mp_tac o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE [abi_decode_ptr_window_def]) >>
       simp[w2n_n2w, arithmeticTheory.LESS_MOD] >>
       disch_then (fn th => rpt strip_tac >> irule th) >> decide_tac) >>
    `abi_decode_complex_end_guard (Var src_var) (Var hi_var) head_size start = ((),sb)` by
      (qpat_assum `abi_decode_complex_end_guard src hi head_size start = _` mp_tac >>
       MAP_EVERY (fn pat => qpat_assum pat (PURE_ONCE_REWRITE_TAC o single))
         [`src = Var src_var`, `hi = Var hi_var`] >> simp[]) >>
    `w2n (n2w off:bytes32)+head_size <= w2n (n2w h:bytes32)` by
      simp[w2n_n2w, arithmeticTheory.LESS_MOD] >>
    drule_all allocated_complex_end_guard_origin >>
    disch_then (qspec_then `PG` (qx_choosel_then [`Gf`, `tnf`]
       (map_every assume_tac o CONJUNCTS))) >>
    qabbrev_tac `u = t with vs_inst_idx := LENGTH sb.cs_current_insts` >>
    `~u.vs_halted /\ u.vs_current_bb = sb.cs_current_bb /\
     u.vs_inst_idx = LENGTH sb.cs_current_insts /\ u.vs_labels = s.vs_labels /\
     u.vs_allocas = s.vs_allocas /\
     state_frame u = state_frame (s with vs_inst_idx := u.vs_inst_idx)` by
      (qpat_assum `Abbrev (u = _)`
         (PURE_ONCE_REWRITE_TAC o single o REWRITE_RULE [markerTheory.Abbrev_def]) >>
       qpat_assum `t = s with vs_vars := _` (PURE_ONCE_REWRITE_TAC o single) >>
       simp[state_frame_def]) >>
    `!x. not_fresh_at start x ==> lookup_var x u = lookup_var x s /\
       FLOOKUP Gf x = FLOOKUP G x /\ op_taint tnf (Var x) = op_taint tn (Var x)` by
      (qpat_assum `!x. not_fresh_at start x ==> lookup_var x t = _ /\ _`
         (fn th => simp[Abbr `u`, lookup_var_def, REWRITE_RULE [lookup_var_def] th])) >>
    `alloca_history fn u` by
      (irule abi_decode_no_alloca_endpoint_history_lower >>
       qexistsl [`s`, `start`, `sb`] >> fs[IS_PREFIX_APPEND, EVERY_MEM]) >>
    `(^owned_decoder_state) start s G tn` by
      (BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
    `(^owned_decoder_state) sb u Gf tnf` by
      (BETA_TAC >> MATCH_MP_TAC
         (Q.INST [`sa` |-> `start`, `s` |-> `s`, `G` |-> `G`, `tn` |-> `tn`]
           (BETA_RULE abi_decode_owned_scalar_frame_with_history_lower)) >>
       qpat_assum `(^owned_decoder_state) start s G tn`
         (map_every assume_tac o CONJUNCTS o BETA_RULE) >>
       rpt conj_tac >> TRY (first_assum ACCEPT_TAC)) >>
    disj2_tac >>
  qexistsl_tac [`env'`, `sf'`, `tys`, `tvs`, `e`, `sm`, `sb`, `u`, `Gf`, `tnf`] >>
  conj_tac
  >- (qexists_tac `t` >> conj_tac >- first_assum ACCEPT_TAC >>
      qpat_assum `Abbrev (u = _)` (ACCEPT_TAC o REWRITE_RULE [markerTheory.Abbrev_def])) >>
  `!op. abi_decoder_operand_live start.cs_next_var op ==>
    eval_operand op u = eval_operand op s /\
    op_prov Gf op = op_prov G op /\
    op_taint tnf op = op_taint tn op` by
    (qpat_assum `!x. not_fresh_at start x ==> lookup_var x u = _ /\ _` mp_tac >>
     qpat_assum `u.vs_labels = s.vs_labels` mp_tac >>
     rpt (pop_assum kall_tac) >>
     simp_tac (srw_ss()) [not_fresh_at_def, ptrDisciplineTheory.op_taint_def] >>
     rpt strip_tac >> Cases_on `op` >>
     gvs[abi_decoder_operand_live_def, abi_decoder_older_vars_def,
       eval_operand_def, ptrDisciplineTheory.op_prov_def,
       ptrDisciplineTheory.op_taint_def] >> metis_tac[]) >>
  `FOLDR (\(_,asz,_) acc. asz+acc) 0 infos =
     SUM (MAP (abi_embedded_static_size ce.ce_struct_fields) tys)` by
    (qpat_assum `infos = _` (fn th => rewrite_tac[th]) >>
     rewrite_tac[abi_decode_member_head_sum]) >>
  qpat_x_assum `FOLDR _ _ infos = _`
    (fn th => rule_assum_tac (REWRITE_RULE [th])) >>
  `local_ptrs_reserved ce sb` by
    metis_tac[exprLoweringPropsTheory.local_ptrs_reserved_next_var] >>
  `!op. abi_decoder_operand_live start.cs_next_var op ==>
    abi_decoder_operand_live sb.cs_next_var op` by
    (Cases >> simp[abi_decoder_operand_live_def, abi_decoder_older_vars_def] >>
     rpt strip_tac >> gvs[not_fresh_at_def] >> decide_tac) >>
  `?p. dst = Var p /\ ptr_covers Gf tnf p u (type_memory_size tv) /\
    FLOOKUP Gf p = SOME (output_base,output_cap)` by
    (qpat_x_assum `?p. dst = Var p /\ _` strip_assume_tac >>
     qexists_tac `p` >>
     `not_fresh_at start p` by
       (qpat_x_assum `abi_decoder_operand_live _ dst` mp_tac >>
        qpat_assum `dst = Var p` (fn th => rewrite_tac[th]) >>
        simp[abi_decoder_operand_live_def, abi_decoder_older_vars_def,
          not_fresh_at_def]) >>
     qpat_assum `!x. not_fresh_at start x ==> lookup_var x u = _ /\ _`
       (qspec_then `p` mp_tac) >>
     MAP_EVERY (fn pat => qpat_assum pat mp_tac)
       [`dst = Var p`, `not_fresh_at start p`, `FLOOKUP G p = SOME (output_base,output_cap)`,
        `ptr_covers G tn p s _`] >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[bodyPtrDefsTheory.ptr_covers_def] >> rpt strip_tac >> gvs[] >>
     qexists_tac `w` >> simp[]) >>
  `eval_operand dst u = SOME (n2w d) /\ op_taint tnf dst = {} /\
    eval_operand src u = SOME (n2w off) /\ eval_operand hi u = SOME (n2w h) /\
    abi_decode_end_operand Gf tnf src hi /\ op_taint tnf src = {}` by
    (qpat_assum `!op. abi_decoder_operand_live start.cs_next_var op ==>
       eval_operand op u = _ /\ _`
       (fn th => MAP_EVERY (fn operand => qspec_then operand mp_tac th) [`dst`,`src`,`hi`]) >>
     MAP_EVERY (fn pat => qpat_assum pat mp_tac)
       [`eval_operand dst s = SOME (n2w d)`, `op_taint tn dst = {}`,
        `eval_operand src s = SOME (n2w off)`, `eval_operand hi s = SOME (n2w h)`,
        `op_taint tn src = {}`, `abi_decode_end_operand G tn src hi`,
        `abi_decoder_operand_live start.cs_next_var dst`,
        `abi_decoder_operand_live start.cs_next_var src`,
        `abi_decoder_operand_live start.cs_next_var hi`] >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[abi_decode_end_operand_def] >> metis_tac[]) >>
  pop_assum (map_every assume_tac o CONJUNCTS) >>
  `FLOOKUP Gf input = SOME (ib,isz) /\ FLOOKUP Gf src_var = SOME (ib,isz)` by
    (qpat_assum `!x. not_fresh_at start x ==> lookup_var x u = _ /\ _`
       (fn th => MAP_EVERY (fn v => qspec_then v mp_tac th) [`input`,`src_var`]) >>
     simp[]) >>
  pop_assum (map_every assume_tac o CONJUNCTS) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp u` by
    (qpat_assum `Abbrev (u = _)`
       (PURE_ONCE_REWRITE_TAC o single o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     qpat_assum `t = s with vs_vars := _` (PURE_ONCE_REWRITE_TAC o single) >>
     REWRITE_TAC [allocas_below_fmp_updates] >> first_assum ACCEPT_TAC) >>
  `!bb. MEM bb fn.fn_blocks /\ bb.bb_label = u.vs_current_bb ==>
     lookup_block u.vs_current_bb fn.fn_blocks = SOME bb` by
    (`u.vs_current_bb = s.vs_current_bb` by
       (MAP_EVERY (fn pat => qpat_assum pat mp_tac)
          [`u.vs_current_bb = sb.cs_current_bb`, `sb.cs_current_bb = start.cs_current_bb`,
           `s.vs_current_bb = start.cs_current_bb`] >>
        POP_ASSUM_LIST (K all_tac) >> simp[]) >>
     pop_assum (PURE_ONCE_REWRITE_TAC o single) >> first_assum ACCEPT_TAC) >>
  `off+SUM (MAP (abi_embedded_static_size ce.ce_struct_fields) tys) <= h` by
    (qpat_assum `off+head_size <= h` mp_tac >>
     qpat_assum `Abbrev (head_size = _)`
       (PURE_ONCE_REWRITE_TAC o single o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     qpat_assum `infos = _` (PURE_ONCE_REWRITE_TAC o single) >>
     rewrite_tac[abi_decode_member_head_sum]) >>
  `emit_op ADD [src;Lit (n2w (SUM (MAP (abi_embedded_static_size ce.ce_struct_fields) tys)))]
      start = (e,sm)` by
    (qpat_assum `emit_op ADD _ start = (e,sm)` mp_tac >>
     qpat_assum `Abbrev (head_size = _)`
       (PURE_ONCE_REWRITE_TAC o single o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     qpat_assum `infos = _` (PURE_ONCE_REWRITE_TAC o single) >>
     rewrite_tac[abi_decode_member_head_sum]) >>
  `!H. V H ==> gas_origin_ptr_path (DF H,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK u,Gf,tnf)` by
    (rpt strip_tac >>
     qpat_assum `!D explicit. gas_origin_ptr_path _ (s,G,tn) [] (OK u,Gf,tnf)`
       (qspecl_then [`DF H`, `explicit`] ACCEPT_TAC)) >>
  `compile_abi_decode_complex_elems dst src opc base_op hi infos 0 0 sb = ((),finish')` by
    (qpat_assum `opc = MLOAD` (PURE_ONCE_REWRITE_TAC o single) >> first_assum ACCEPT_TAC) >>
  ntac 6 (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- (
    BETA_TAC >>
    qpat_assum `(^owned_decoder_state) sb u Gf tnf`
       (map_every assume_tac o CONJUNCTS o BETA_RULE) >>
    qpat_assum `type_memory_size tv = _`
       (fn th => RULE_ASSUM_TAC (PURE_ONCE_REWRITE_RULE [th])) >>
    rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, ALL_TAC]
    >- (qexistsl [`off`,`h`] >> rpt conj_tac >> first_assum ACCEPT_TAC)
    >- (REWRITE_TAC [arithmeticTheory.SUB_EQUAL_0, arithmeticTheory.ADD_CLAUSES] >>
        qexists_tac `p` >> rpt conj_tac >> first_assum ACCEPT_TAC)
    >- (qexistsl [`src_var`,`hi_var`,`off`,`h`,`ib`,`isz`] >>
        rpt conj_tac >> first_assum ACCEPT_TAC)
    >> FIRST [first_assum ACCEPT_TAC, decide_tac,
              qpat_assum `!op. abi_decoder_operand_live start.cs_next_var op ==>
                              abi_decoder_operand_live sb.cs_next_var op`
                (fn th => MATCH_MP_TAC th >> first_assum ACCEPT_TAC),
              qpat_assum `EVERY (\(aid,p,b,k,bytes). aid < start.cs_next_id /\
                (b+k <= d \/ d + SUM (MAP (type_memory_bytes ce) tys) <= b)) live` mp_tac >>
              PURE_REWRITE_TAC [EVERY_MEM] >>
              disch_then (fn th => qx_gen_tac `entry` >> disch_tac >>
                qspec_then `entry` mp_tac th) >>
              PairCases_on `entry` >> simp[] >> rpt strip_tac >> decide_tac]) >>
  first_assum ACCEPT_TAC) >>
  `?raw. run_inst_seq (emitted_insts start sb) s = Abort Revert_abort raw` by
    (drule_all abi_decode_complex_header_run >> simp[]) >>
  pop_assum strip_assume_tac >>
  `abi_decode_complex_end_guard (Var src_var) (Var hi_var) head_size start = ((),sb)` by
    (qpat_assum `abi_decode_complex_end_guard src hi head_size start = _` mp_tac >>
       MAP_EVERY (fn pat => qpat_assum pat (PURE_ONCE_REWRITE_TAC o single))
         [`src = Var src_var`, `hi = Var hi_var`] >> simp[]) >>
  `ib+(off-ib) = off /\ ib+(h-ib) = h /\ h-ib < off-ib+head_size /\
    off-ib <= isz /\ h-ib <= isz` by decide_tac >>
  mp_tac (Q.INST [`p` |-> `off-ib`, `h` |-> `h-ib`,
       `src` |-> `src_var`, `hi` |-> `hi_var`,
       `k` |-> `head_size`, `sa` |-> `start`, `sb` |-> `sb`, `func` |-> `fn`,
       `G` |-> `G`, `tn` |-> `tn`, `s` |-> `s`, `lo` |-> `lo`,
       `ctx` |-> `ctx`, `PG` |-> `PG`, `b` |-> `ib`, `cap` |-> `isz`]
    malformed_complex_end_guard_abort) >>
  (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`post`, `Gf`, `tnf`] (map_every assume_tac o CONJUNCTS)) >>
  `?j. post = raw with vs_inst_idx := j` by
    (qpat_assum `?H. V H` strip_assume_tac >>
     qpat_assum `!D explicit. gas_origin_ptr_path _ (s,G,tn) [] (Abort Revert_abort post,Gf,tnf)`
       (qspecl_then [`DF H`, `explicit`] assume_tac) >>
     `EVERY (\i. i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE /\
             ~is_terminator i.inst_opcode) (emitted_insts start sb)` by fs[EVERY_MEM] >>
     drule_all abi_decode_revert_observed_pc >> simp[]) >>
  pop_assum strip_assume_tac >>
  disj1_tac >> qexistsl [`post`, `Gf`, `tnf`] >>
  conj_tac >- simp[] >>
  qexistsl [`e`, `sm`, `sb`, `raw`, `j`] >> simp[Abbr `head_size`]
QED

Theorem abi_decode_complex_prefix_raw_endpoint:
  !finish.
  (!off. eval_operand src s = SOME (n2w off) /\ off < dimword (:256) ==>
     off + FOLDR (\(_,asz,_) acc. asz+acc) 0 infos < dimword (:256)) /\
  (^guarded_to_buf_entry) dst src opc base_op hi (DecComplex dyn infos)
    env sf ty tv live protected start finish s G tn d ==>
  (?t Gf tnf. (!H. V H ==> gas_origin_ptr_path
    (DF H,lo,explicit,ctx,fn,PG) (s,G,tn) [] (Abort Revert_abort t,Gf,tnf)) /\
    (?e sm sb raw j.
      emit_op ADD [src;Lit (n2w (FOLDR (\(_,asz,_) acc. asz+acc) 0 infos))]
        start = (e,sm) /\
      compile_abi_decode_end_check e hi sm = ((),sb) /\
      run_inst_seq (emitted_insts start sb) s = Abort Revert_abort raw /\
      t = raw with vs_inst_idx := j)) \/
  (?env' sf' tys tvs e sm sb t Gf tnf.
    (?raw. run_inst_seq (emitted_insts start sb) s = OK raw /\
      t = raw with vs_inst_idx := LENGTH sb.cs_current_insts) /\
    infos = abi_decoder_member_infos sf' ce tys /\
    type_memory_size tv = SUM (MAP (type_memory_bytes ce) tys) /\
    emit_op ADD [src;Lit (n2w (SUM (MAP (abi_embedded_static_size ce.ce_struct_fields) tys)))]
      start = (e,sm) /\
    compile_abi_decode_end_check e hi sm = ((),sb) /\
    (!H. V H ==> gas_origin_ptr_path
      (DF H,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK t,Gf,tnf)) /\
    (!x. not_fresh_at start x ==>
      lookup_var x t = lookup_var x s /\ FLOOKUP Gf x = FLOOKUP G x /\
      op_taint tnf (Var x) = op_taint tn (Var x)) /\
    (^empty_member_entry) dst src opc base_op hi infos env' sf' tys tvs live protected
      sb finish t Gf tnf d)
Proof
  BETA_TAC >> gen_tac >>
  disch_then (mp_tac o MATCH_MP
    (SPEC_ALL (BETA_RULE abi_decode_complex_prefix_raw_endpoint_effect))) >>
  disch_then (DISJ_CASES_THEN2 assume_tac
    (REPEAT_TCL CHOOSE_THEN (map_every assume_tac o CONJUNCTS)))
  >- (disj1_tac >> asm_rewrite_tac[]) >>
  disj2_tac >>
  qexistsl_tac [`env'`, `sf'`, `tys`, `tvs`, `e`, `sm`, `sb`, `t`, `Gf`, `tnf`] >>
  asm_rewrite_tac[]
QED

Theorem abi_decode_complex_prefix_joint:
  !finish.
  (!off. eval_operand src s = SOME (n2w off) /\ off < dimword (:256) ==>
     off + FOLDR (\(_,asz,_) acc. asz+acc) 0 infos < dimword (:256)) /\
  (^guarded_to_buf_entry) dst src opc base_op hi (DecComplex dyn infos)
    env sf ty tv live protected start finish s G tn d ==>
  (?t Gf tnf. !H. V H ==> gas_origin_ptr_path
    (DF H,lo,explicit,ctx,fn,PG) (s,G,tn) [] (Abort Revert_abort t,Gf,tnf)) \/
  (?env' sf' tys tvs e sm sb t Gf tnf.
    infos = abi_decoder_member_infos sf' ce tys /\
    type_memory_size tv = SUM (MAP (type_memory_bytes ce) tys) /\
    emit_op ADD [src;Lit (n2w (SUM (MAP (abi_embedded_static_size ce.ce_struct_fields) tys)))]
      start = (e,sm) /\
    compile_abi_decode_end_check e hi sm = ((),sb) /\
    (!H. V H ==> gas_origin_ptr_path
      (DF H,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK t,Gf,tnf)) /\
    (!x. not_fresh_at start x ==>
      lookup_var x t = lookup_var x s /\ FLOOKUP Gf x = FLOOKUP G x /\
      op_taint tnf (Var x) = op_taint tn (Var x)) /\
    (^empty_member_entry) dst src opc base_op hi infos env' sf' tys tvs live protected
      sb finish t Gf tnf d)
Proof
  BETA_TAC >> gen_tac >>
  disch_then (mp_tac o MATCH_MP
    (SPEC_ALL (BETA_RULE abi_decode_complex_prefix_raw_endpoint))) >>
  disch_then (DISJ_CASES_THEN2
    (REPEAT_TCL CHOOSE_THEN (assume_tac o CONJUNCT1))
    (REPEAT_TCL CHOOSE_THEN (assume_tac o CONJUNCT2)))
  >- (disj1_tac >> qexistsl_tac [`t`, `Gf`, `tnf`] >> asm_rewrite_tac[]) >>
  disj2_tac >>
  qexistsl_tac [`env'`, `sf'`, `tys`, `tvs`, `e`, `sm`, `sb`, `t`, `Gf`, `tnf`] >>
  asm_rewrite_tac[]
QED
