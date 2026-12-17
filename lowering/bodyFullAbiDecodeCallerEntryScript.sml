(* Caller resources at the physical child endpoint and guarded decoder entry. *)
Theory bodyFullAbiDecodeCallerEntry
Ancestors
  bodyFullAbiDecodeInterface abiBuiltinDecodeSetup
  bodyFullHashKeccakFixed[qualified,ignore_grammar]
  exprSimAbiDecodeResources exprSimAbiDecodeInputBound
  exprSimAbiDecodeChildBounds exprSimAbiDecodeMinimumLayout abiDecoderLayoutBounds
  representationCleanPtr exprLoweringProps abiArgsLabelBoundary
  compileAllocaProvenance abiBuiltinDecodeHeader abiDecoderIndexInit
  abiBuiltinLengthGuard emitHelperProps compileEnv
  unitShapeDefs venomExecProps venomInst rich_list list
  bodyInvSplit linkedRawUnitShape runtimeUnitShapeMods ctorDeployShapeMods
  compileUnit vyperCompiler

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
     0 < isz /\ ib + isz < 2 ** 254 /\ ib <= off /\ off <= ib+isz /\ ib <= h /\ h <= ib+isz /\
     w2n input_word <= off /\ off < dimword (:256) /\
     w2n input_word <= h /\ h <= w2n input_word+LENGTH input_bytes) /\
  abi_decode_end_operand G tn src hi /\
  op_taint tn dst = {} /\ op_taint tn src = {} /\
  abi_decoder_operand_live start.cs_next_var dst /\
  abi_decoder_operand_live start.cs_next_var src /\
  abi_decoder_operand_live start.cs_next_var hi /\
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

val caller_setup_pre = ``\data min_size max_size outsz st ready ops s G tn b data_var d.
  abi_builtin_decode_setup data min_size max_size outsz st = (ops,ready) /\
  fn_has_code st ready fn /\ fn_inst_ids_distinct fn /\
  local_ptrs_reserved ce st /\ origin.cs_next_var <= st.cs_next_var /\
  (!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at origin x) /\
  (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at origin x) /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\ (?H. V H) /\
  alloca_history fn s /\ lo <= s.vs_alloca_next /\
  s0.vs_alloca_next <= s.vs_alloca_next /\
  (!aid off sz. FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\
    aid < origin.cs_next_id ==> off+sz <= s.vs_alloca_next) /\
  (!name a sz. local_region ce es0.scopes s0 name a sz ==>
    a+sz <= s.vs_alloca_next) /\
  (!H. V H ==> stmt_state_rel H ctx fn ce cx es s /\
    ghost_inv_at (DF H) lo delta ce cx es G tn s /\
    ghost_kept_at lo ce es0 origin G0 tn0 s0 G tn) /\
  data = Var data_var /\ eval_operand data s = SOME (n2w b) /\
  op_taint tn data = {} /\ abi_decoder_operand_live st.cs_next_var data /\
  abi_decode_ptr_window G tn s data_var (n2w b) (32+LENGTH input_bytes) /\
  mload b s = n2w (LENGTH input_bytes) /\
  mem_bytes_at (b+32) (LENGTH input_bytes) s.vs_memory = input_bytes /\
  b+32+LENGTH input_bytes <= s.vs_alloca_next /\
  b+32+LENGTH input_bytes < dimword (:256) /\
  min_size <= max_size /\ max_size < dimword (:256) /\
  outsz < dimword (:256) /\ d+outsz < dimword (:256) /\
  (b+32+LENGTH input_bytes <= d \/ d+outsz <= b+32) /\
  ((FLOOKUP s.vs_allocas (abi_builtin_decode_output_site st min_size max_size) = NONE /\
      d = s.vs_alloca_next) \/
   FLOOKUP s.vs_allocas (abi_builtin_decode_output_site st min_size max_size) =
     SOME (d,outsz))``;

val caller_setup_success = ``\st ready ops s G tn b min_size max_size outsz t G' tn' d.
  ?output input.
    ~t.vs_halted /\ t.vs_current_bb = ready.cs_current_bb /\
    t.vs_inst_idx = LENGTH ready.cs_current_insts /\
    FST ops = Var output /\ FST (SND ops) = Var input /\
    eval_operand (SND (SND ops)) t = SOME (n2w (b+32+LENGTH input_bytes)) /\
    min_size <= LENGTH input_bytes /\ LENGTH input_bytes <= max_size /\
    (\live protected input_word output_base output_cap output_id.
       (^owned_decoder_state) ready t G' tn')
      [] [] (n2w (b+32)) d outsz
      (abi_builtin_decode_output_site st min_size max_size) /\
    FLOOKUP G' output = SOME (d,outsz) /\
    (b+32+LENGTH input_bytes <= d \/ d+outsz <= b+32) /\
    ((FLOOKUP s.vs_allocas (abi_builtin_decode_output_site st min_size max_size) = NONE /\
        d = s.vs_alloca_next) \/
     FLOOKUP s.vs_allocas (abi_builtin_decode_output_site st min_size max_size) =
       SOME (d,outsz)) /\
    abi_decode_end_operand G' tn' (FST (SND ops)) (SND (SND ops)) /\
    (?ib isz. op_prov G' (FST (SND ops)) = SOME (ib,isz) /\ 0 < isz) /\
    op_taint tn' (FST ops) = {} /\ op_taint tn' (FST (SND ops)) = {} /\
    abi_decoder_operand_live ready.cs_next_var (FST ops) /\
    abi_decoder_operand_live ready.cs_next_var (FST (SND ops)) /\
    abi_decoder_operand_live ready.cs_next_var (SND (SND ops)) /\
    (!x. not_fresh_at st x ==>
      lookup_var x t = lookup_var x s /\ FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x))``;

val caller_guarded_root_entry = ``\ready finish ops t G' tn' env sf ty tv outsz b st min_size max_size (s:venom_state) d.
  (\live protected input output input_word output_base output_cap output_id.
    (^guarded_to_buf_entry) (FST ops) (FST (SND ops)) MLOAD (Lit 0w)
      (SND (SND ops)) (type_to_abi_dec_info sf ce ty) env sf ty tv
      live protected ready finish t G' tn' output_base)
    [] [] (THE (case FST (SND ops) of Var x => SOME x | _ => NONE))
    (THE (case FST ops of Var x => SOME x | _ => NONE))
    (n2w (b+32)) d outsz
    (abi_builtin_decode_output_site st min_size max_size)``;

Theorem setup_addresses_not_retpc[local]:
  abi_builtin_decode_setup data min_size max_size outsz st = (ops,ready) /\
  fn_has_code st ready fn /\ retpc_shape_ok fn ==>
  !x. FST (SND ops) = Var x \/ SND (SND ops) = Var x ==> ~retpc_var fn x
Proof
  strip_tac >> drule abi_builtin_decode_setup_trace >> strip_tac >>
  `isPREFIX header_st.cs_current_insts ready.cs_current_insts` by
    (drule abi_decode_alloc_buffer_inst_extends >> simp[inst_extends_def]) >>
  qpat_x_assum `abi_builtin_decode_header _ _ _ _ = _` mp_tac >>
  simp_tac bool_ss [abi_builtin_decode_header_def, comp_bind_def,
    comp_ignore_bind_def, comp_return_def, LET_THM] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
  rpt (pairarg_tac >> gvs[]) >>
  imp_res_tac emitted_insts_emit_op >>
  rename1 `abi_builtin_length_guard len min_size max_size end_st = ((),header_st)` >>
  drule abi_builtin_length_guard_shape >> strip_tac >>
  `!i. MEM i header_st.cs_current_insts ==> MEM i (fn_insts fn)` by
    (rpt strip_tac >> irule fn_has_code_current_member >>
     qexistsl_tac [`st`, `ready`] >> simp[] >>
     metis_tac[IS_PREFIX_MEM]) >>
  `!i x. MEM i header_st.cs_current_insts /\ MEM x i.inst_outputs /\
    i.inst_opcode = ADD ==> ~retpc_var fn x` by
    (rpt strip_tac >> fs[retpc_shape_ok_def] >> res_tac >> fs[]) >>
  gvs[IS_PREFIX_APPEND] >>
  rpt strip_tac >> gvs[] >>
  first_x_assum irule >> simp[mk_inst_def, MEM_APPEND]
QED

Theorem abi_decode_caller_function_shape:
  contract_inv mods exps ctx ce cx /\ MEM fn ctx.ctx_functions ==>
  ALL_DISTINCT (MAP (\bb. bb.bb_label) fn.fn_blocks) /\ retpc_shape_ok fn
Proof
  strip_tac >>
  qpat_x_assum `contract_inv _ _ _ _ _`
    (mp_tac o REWRITE_RULE [contract_inv_def]) >>
  strip_tac >> rename1 `ctx = u.cu_context` >>
  `lowering_context_ok u.cu_context /\ o1_source_unit_ok u` by
    (Cases_on `cx.in_deploy` >> gvs[] >-
       metis_tac[lower_vyper_deploy_unit_raw_shape_mods,
         lowered_deploy_unit_source_shape_mods] >>
     metis_tac[lower_vyper_runtime_unit_raw_shape_mods,
       lowered_runtime_unit_source_shape_mods]) >>
  fs[lowering_context_ok_def, fn_labels_def, o1_source_unit_ok_def,
     unit_shape_ok_def, fn_shape_ok_def, EVERY_MEM]
QED

Theorem abi_decode_caller_guarded_entry:
  !finish.
  (^caller_setup_pre) data min_size max_size outsz st ready ops s G tn b data_var d /\
  (^caller_setup_success) st ready ops s G tn b min_size max_size outsz t G' tn' d /\
  abi_decoder_coherent ce env ce.ce_struct_fields ty tv /\
  min_size = abi_static_size ce.ce_struct_fields ty /\
  outsz = type_memory_size tv /\
  fn_has_code ready finish fn /\
  compile_abi_decode_to_buf (FST ops) (FST (SND ops)) MLOAD (Lit 0w)
    (SND (SND ops)) (type_to_abi_dec_info ce.ce_struct_fields ce ty) ready = ((),finish) /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) fn.fn_blocks) /\ retpc_shape_ok fn ==>
  (^caller_guarded_root_entry) ready finish ops t G' tn' env ce.ce_struct_fields ty tv
    outsz b st min_size max_size s d
Proof
  BETA_TAC >> rpt gen_tac >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qpat_x_assum `?output input. _`
    (qx_choose_then `output` (qx_choose_then `input`
      (REPEAT_TCL CONJUNCTS_THEN assume_tac))) >>
  drule abi_builtin_decode_setup_shape >> strip_tac >>
  `local_ptrs_reserved ce ready` by
    (irule local_ptrs_reserved_next_var >> qexists_tac `st` >> simp[]) >>
  `b+32 < dimword (:256) /\
    w2n (n2w (b+32):256 word) = b+32` by simp[] >>
  qpat_assum `abi_decode_ptr_window G' tn' t input _ _`
    (map_every assume_tac o CONJUNCTS o
     REWRITE_RULE [abiDecodePtrMemberFrameTheory.abi_decode_ptr_window_def]) >>
  `?ib isz. FLOOKUP G' input = SOME (ib,isz) /\ 0 < isz /\
      ib <= b+32 /\ b+32+LENGTH input_bytes <= ib+isz` by
    (qpat_x_assum `ptr_covers G' tn' input t (LENGTH input_bytes)` mp_tac >>
     qpat_x_assum `?ib isz. op_prov _ _ = _ /\ _` mp_tac >>
     asm_simp_tac (srw_ss()) [bodyPtrDefsTheory.ptr_covers_def, ptrDisciplineTheory.op_prov_def] >>
     metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ]) >>
  rename1 `FLOOKUP G' input = SOME (ib,isz)` >>
  `?hi. SND (SND ops) = Var hi` by
    (Cases_on `SND (SND ops)` >>
     gvs[abiDecodePtrMemberFrameTheory.abi_decode_end_operand_def,
         ptrDisciplineTheory.op_prov_def]) >>
  rename1 `SND (SND ops) = Var hi` >>
  `~retpc_var fn input /\ ~retpc_var fn hi` by
    (drule setup_addresses_not_retpc >>
     disch_then (qspecl_then [`fn`] mp_tac) >> simp[] >>
     metis_tac[]) >>
  `!bb. MEM bb fn.fn_blocks /\ bb.bb_label = t.vs_current_bb ==>
    lookup_block t.vs_current_bb fn.fn_blocks = SOME bb` by
    (rpt strip_tac >> irule venomExecPropsTheory.MEM_lookup_block >> simp[]) >>
  `!clamp. type_to_abi_dec_info ce.ce_struct_fields ce ty = DecPrimWord clamp ==>
    abi_member_head_size (vyper_to_abi_type env ty) <= LENGTH input_bytes` by
    (rpt strip_tac >>
     drule_all abi_decode_scalar_member_head >> strip_tac >>
     drule abi_decode_coherent_shape >>
     simp[abiCallerAbiShapeTheory.abi_caller_abi_shape_def] >>
     strip_tac >> simp[abiDecodeRangesTheory.abi_member_head_size_def] >>
     metis_tac[arithmeticTheory.LESS_EQ_TRANS]) >>
  `ALL_DISTINCT (fn_labels fn)` by simp[fn_labels_def] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp t` by
    (qpat_assum `?H. V H`
       (qx_choose_then `H0`
         (fn th => qpat_assum `!H. V H ==> stmt_state_rel H ctx fn ce cx es t /\ _`
           (ACCEPT_TAC o MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp o
             CONJUNCT1 o C MATCH_MP th)))) >>
  qpat_x_assum `outsz = type_memory_size tv` SUBST_ALL_TAC >>
  qpat_x_assum `min_size = abi_static_size ce.ce_struct_fields ty` SUBST_ALL_TAC >>
  asm_simp_tac (srw_ss()) [venomStateTheory.eval_operand_def] >>
  conj_tac >-
    (qexistsl_tac [`b+32`, `b+32+LENGTH input_bytes`] >>
     asm_simp_tac (srw_ss()) []) >>
  conj_tac >-
    (qexistsl_tac [`b+32`, `b+32+LENGTH input_bytes`] >> simp[]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
