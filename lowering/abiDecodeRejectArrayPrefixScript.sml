(* First failure in the common dynamic-array guards, or entry to the loop arm. *)
Theory abiDecodeRejectArrayPrefix
Ancestors
  abiDecodeRejectArrayCountLoad abiDecoderDynarrayMemoryPrefix abiDecoderArrayLoopInit
  abiDecoderPrimitiveArrayMemoryInit abiDecoderBulk abiDecoderIndexInit
  exprLoweringProps exprSimAbiDecodeWidthBoundary abiMalformedNavigation
  stateRelProj allocaSiteResource abiDecodePtrMemberFrame abiDecoderContract
  fragExec compileEnv venomInst venomState decodeAbortDefs bodyPtrDefs
  finite_map emitHelperProps loweringStateRelDefs abiEncoder externalEntryShape rich_list
  abiDecodeRejectBulkDomain abiMalformedAggregateFirstBadChild
  abiDecoderRecursiveArray abiMalformedBoundedContract abiDecoderCoherence
  abiMalformedRecursiveInterface valueEncodingProps fragGasOriginPtr
  abiDecoderReentry unitShapeDefs exprLowering contractABI vyperABI vyperTypeSystem words list arithmetic
  abiDecodePtrBytesMember abiDecoderRange
Libs
  markerLib

(* Notation for the selected arm of malformed_aggregate_first_bad_child. *)
val abi_view = ``\a q. if is_dynamic a then DROP q (xs:word8 list)
                         else TAKE (static_length a) (DROP q xs)``;
val abi_ok = ``\e t z. vyper_decode_valid_enc (vyper_to_abi_type e t) z /\
                       abi_vyper_admissible e t (dec (vyper_to_abi_type e t) z)``;
val head_prefix = ``\e ts j. SUM (MAP abi_member_head_size (MAP (vyper_to_abi_type e) (TAKE j ts)))``;
val member_position = ``\ce (f:string |-> (string # type # num) list) b ao t. b +
  (if dec_info_needs_offset (type_to_abi_dec_info f ce t)
   then abi_head_word (DROP (b+ao) xs) else ao)``;
val member_meta = ``\ce e f par v0 ts j.
  abi_decode_bytes_widths e (EL j ts) /\
  (?u. abi_decoder_coherent ce e f (EL j ts) u /\
       type_memory_size u = type_memory_bytes ce (EL j ts)) /\
  abi_size_bound f (EL j ts) < dimword (:256) /\
  v0 + SUM (MAP (type_memory_bytes ce) (TAKE j ts)) + type_memory_bytes ce (EL j ts) <=
    type_memory_bytes ce par``;
val member_good = ``\ce e f b ao t.
  (b + ao + abi_member_head_size (vyper_to_abi_type e t) <= LENGTH xs /\
   (^abi_ok) e t
     (abi_decode_member_bytes (vyper_to_abi_type e t) (DROP b xs) (DROP (b+ao) xs))) /\
  (^member_position) ce f b ao t <= LENGTH xs /\
  (is_dynamic (vyper_to_abi_type e t) \/
   (^member_position) ce f b ao t + static_length (vyper_to_abi_type e t) <= LENGTH xs) /\
  vyper_decode_valid_enc (vyper_to_abi_type e t) (DROP ((^member_position) ce f b ao t) xs) /\
  dec (vyper_to_abi_type e t)
    (abi_decode_member_bytes (vyper_to_abi_type e t) (DROP b xs) (DROP (b+ao) xs)) =
  dec (vyper_to_abi_type e t) (DROP ((^member_position) ce f b ao t) xs) /\
  (?v. abi_to_vyper e t
         (dec (vyper_to_abi_type e t) (DROP ((^member_position) ce f b ao t) xs)) = SOME v)``;
val member_bad = ``\ce e f b ao t.
  LENGTH xs < b + ao + abi_member_head_size (vyper_to_abi_type e t) \/
  (b + ao + abi_member_head_size (vyper_to_abi_type e t) <= LENGTH xs /\
   ~(^abi_ok) e t
     (abi_decode_member_bytes (vyper_to_abi_type e t) (DROP b xs) (DROP (b+ao) xs)) /\
   ~(^abi_ok) e t ((^abi_view) (vyper_to_abi_type e t) ((^member_position) ce f b ao t)) /\
   (dimword (:256) <= (^member_position) ce f b ao t \/
    (LENGTH xs < (^member_position) ce f b ao t /\
     (^member_position) ce f b ao t < dimword (:256)) \/
    (^member_position) ce f b ao t <= LENGTH xs))``;
val member_scan = ``\ce e f par b v0 ts.
  LENGTH ts < dimword (:256) /\ ?i. i < LENGTH ts /\
  (!j. j < i ==> (^member_meta) ce e f par v0 ts j /\
     (^member_good) ce e f b ((^head_prefix) e ts j) (EL j ts)) /\
  (^member_meta) ce e f par v0 ts i /\
  (^member_bad) ce e f b ((^head_prefix) e ts i) (EL i ts)``;


Theorem absolute_dynarray_guard_contained:
  compile_abi_decode_to_buf dst (Var src) MLOAD (Lit 0w) (Var hi)
     (DecDynArray ei stride mem_sz elem_dyn cap) st = ((),en) /\
  fn_has_code st en func ==>
  ?addr sp.
    abi_decode_dynarray_memory_prefix (Var src) (Lit 0w) (Var hi)
      cap stride st = (addr,sp) /\ fn_has_code st sp func
Proof
  strip_tac >>
  `abi_decode_source_opcode MLOAD` by simp[abi_decode_source_opcode_def] >>
  Cases_on `elem_dyn \/ dec_info_needs_clamp ei`
  >- (drule_all abi_decode_memory_loop_array_trace >> strip_tac >>
      drule abi_decode_memory_array_loop_init_trace >> strip_tac >>
      drule abi_decode_dynarray_memory_prefix_shape >> strip_tac >>
      drule_all abi_decode_array_header_shape >> strip_tac >>
      drule abi_decode_index_init_shape >> strip_tac >>
      `cs_extends loop_st en` by
        metis_tac[cj 1 (cj 3 compile_abi_decode_labels), pairTheory.SND] >>
      gns[inst_extends_def] >>
      `cs_extends st guard_st /\ cs_extends guard_st header_st /\
       cs_extends header_st loop_st` by
        (rpt conj_tac >> irule cs_extends_same_block >> simp[IS_PREFIX_APPEND]) >>
      `cs_extends guard_st en` by metis_tac[cs_extends_trans] >>
      metis_tac[fn_has_code_split]) >>
  fs[] >>
  qpat_x_assum `compile_abi_decode_to_buf _ _ _ _ _ _ _ = _` mp_tac >>
  simp[abi_decode_bulk_phases, comp_bind_def] >>
  pairarg_tac >> strip_tac >> gvs[] >>
  drule_all abi_decode_bulk_body_shape >> strip_tac >>
  drule abi_decode_dynarray_memory_prefix_shape >> strip_tac >>
  rename1 `abi_decode_bulk_body _ _ _ _ _ _ sp = ((),en)` >>
  `cs_extends sp en` by
    (irule cs_extends_same_block >> fs[inst_extends_def, IS_PREFIX_APPEND, APPEND_ASSOC] >>
     simp[GSYM APPEND_ASSOC, IS_PREFIX_APPEND]) >>
  `cs_extends st sp` by
    (irule cs_extends_same_block >> fs[inst_extends_def, IS_PREFIX_APPEND]) >>
  simp[] >> metis_tac[fn_has_code_split]
QED

Theorem malformed_dynarray_prefix_or_bulk_joint_mode:
  abi_decoder_coherent ce env sf (ArrayT ty (Dynamic cap)) (ArrayTV tv (Dynamic cap)) /\
  abi_decode_bytes_widths env (ArrayT ty (Dynamic cap)) /\
  type_to_abi_dec_info sf ce (ArrayT ty (Dynamic cap)) =
    DecDynArray ei stride mem_sz elem_dyn cap /\
  compile_abi_decode_to_buf (Var output) (Var src) MLOAD (Lit 0w) (Var hi)
    (DecDynArray ei stride mem_sz elem_dyn cap) st = ((),en) /\
  fn_has_code st en func /\
  (?av. has_type (vyper_to_abi_type env (ArrayT ty (Dynamic cap))) av) /\
  assignable_type env (ArrayT ty (Dynamic cap)) /\
  type_memory_size (ArrayTV tv (Dynamic cap)) < dimword(:256) /\
  abi_size_bound sf (ArrayT ty (Dynamic cap)) < dimword(:256) /\
  stmt_state_rel H0 ctx func cenv cx es s /\
  abi_malformed_destination func cenv es.scopes dstid d
    (type_memory_bytes ce (ArrayT ty (Dynamic cap))) s /\
  FLOOKUP s.vs_allocas live = SOME (B,sz) /\
  FLOOKUP G src = SOME (site,site_sz) /\ FLOOKUP G hi = SOME (site,site_sz) /\
  0 < site_sz /\ site+site_sz < 2 ** 254 /\
  p <= L /\ L <= sz /\ mem_bytes_at B L s.vs_memory = xs /\
  abi_decoder_operand_live st.cs_next_var (Var src) /\
  abi_decoder_operand_live st.cs_next_var (Var hi) /\
  ALL_DISTINCT (fn_labels func) /\ retpc_shape_ok func /\
  ~retpc_var func src /\ ~retpc_var func hi /\
  (!bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\ p+32 > L ==>
     anchored_before bb.bb_instructions s.vs_inst_idx (s.vs_inst_idx+7) hi) /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\
  ~(^abi_ok) env (ArrayT ty (Dynamic cap)) (DROP p xs) /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\
  abi_decode_ptr_window G tn s src (n2w (B+p)) (L-p) /\
  lookup_var hi s = SOME (n2w (B+L)) /\ op_taint tn (Var hi) = {} ==>
  (?u H z.
    u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
    u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (Abort Revert_abort u,H,z))) \/
  ((elem_dyn \/ dec_info_needs_clamp ei) /\ p+32 <= L /\ ?n.
    n = abi_head_word (DROP p xs) /\ n = w2n (mload (B+p) s) /\
    n <= cap /\ p+32+n*stride <= L /\
    (^member_scan) ce env sf (ArrayT ty (Dynamic cap)) (p+32) 32 (REPLICATE n ty))
Proof
  BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `alloca_inv s /\ s.vs_alloca_next < 2 ** 254` by
    fs[stmt_state_rel_def, alloca_room_def] >>
  `B+sz <= s.vs_alloca_next` by metis_tac[alloca_site_registered_below] >>
  `B+sz < 2 ** 254 /\ B+L < dimword (:256) /\ p <= sz /\ p < dimword (:256)` by
    (fs[dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac) >>
  `LENGTH xs = L /\ L < dimword (:256)` by
    (conj_tac >- metis_tac[LENGTH_mem_bytes_at] >> decide_tac) >>
  `d+type_memory_bytes ce (ArrayT ty (Dynamic cap)) <= s.vs_alloca_next` by
    (qpat_assum `abi_malformed_destination _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [abi_malformed_destination_def]) >>
     drule_all alloca_site_registered_below >> decide_tac) >>
  `abi_decoder_coherent ce env sf ty tv` by fs[abi_decoder_coherent_array_iff] >>
  `cap*stride < 2 ** 254` by
    (drule abi_decoder_coherent_header >> simp_tac bool_ss [abi_decoder_header_def] >>
     strip_tac >>
     `stride = abi_member_head_size (vyper_to_abi_type env ty)` by
       fs[type_to_abi_dec_info_def] >>
     `assignable_type env ty` by fs[assignable_type_def] >>
     `stride <= type_memory_bytes ce ty` by metis_tac[abi_decode_embedded_head_le_memory] >>
     `cap*stride <= cap*type_memory_bytes ce ty` by simp[LE_MULT_LCANCEL] >>
     qpat_assum `d+type_memory_bytes _ _ <= _` (mp_tac o SRULE [type_memory_bytes_def]) >> decide_tac) >>
  `cap < dimword (:256)` by metis_tac[abi_decoder_coherent_array_capacity] >>
  drule_all absolute_dynarray_guard_contained >> strip_tac >>
  qabbrev_tac `n = w2n (mload (B+p) s)` >>
  `n = w2n (mload (B+p) s) /\ B+L <= s.vs_alloca_next` by
    (simp[Abbr `n`] >> decide_tac) >>
  `site <= B+p /\ B+L <= site+site_sz` by
    (qpat_assum `abi_decode_ptr_window _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [abi_decode_ptr_window_def,ptr_covers_def]) >>
     gvs[w2n_n2w,LESS_MOD] >> decide_tac) >>
  qabbrev_tac `src_off = B+p-site` >>
  qabbrev_tac `hi_off = B+L-site` >>
  `site+src_off = B+p /\ site+hi_off = B+L /\ hi_off-src_off = L-p /\
   src_off <= hi_off /\ hi_off <= site_sz` by
    (fs[Abbr `src_off`,Abbr `hi_off`] >> decide_tac) >>
  mp_tac (Q.INST [`b` |-> `site`,`cap` |-> `site_sz`,`max_count` |-> `cap`,
    `sa` |-> `st`,`sb` |-> `sp`]
    malformed_dynarray_head_load_outcome_mode) >>
  (impl_tac >-
    (asm_rewrite_tac[] >> gen_tac >> strip_tac >>
     `p+32 > L` by (fs[Abbr `src_off`,Abbr `hi_off`] >> decide_tac) >> metis_tac[])) >>
  disch_then (DISJ_CASES_THEN2 (fn th => disj1_tac >> ACCEPT_TAC th) STRIP_ASSUME_TAC) >>
  `p+32 <= L /\ p+32+n*stride <= L` by decide_tac >>
  `n = abi_head_word (DROP p xs)` by
        (`mem_bytes_at B L (abi_decode_source MLOAD s) = xs` by
           (simp[NoAsms,abi_decode_source_def] >> first_assum ACCEPT_TAC) >>
         drule_all abi_checked_offset_load >>
         `B+p < dimword (:256)` by decide_tac >>
         disch_then (CONJUNCTS_THEN2
           (mp_tac o Q.AP_TERM `w2n:bytes32 -> num`) assume_tac) >>
         `w2n (n2w (B+p):bytes32) = B+p /\
          w2n (n2w (abi_head_word (DROP p xs)):bytes32) = abi_head_word (DROP p xs)` by
           (conj_tac >> PURE_REWRITE_TAC [w2n_n2w] >> irule LESS_MOD >> first_assum ACCEPT_TAC) >>
         simp_tac bool_ss [abi_decode_load_def] >>
         qpat_assum `w2n (n2w (B+p):bytes32) = _` (pure_once_rewrite_tac o single) >>
         qpat_assum `w2n (n2w (abi_head_word _):bytes32) = _` (pure_once_rewrite_tac o single) >>
         qpat_assum `n = w2n (mload _ s)` (pure_once_rewrite_tac o single) >> simp_tac bool_ss []) >>
      drule_all_then assume_tac malformed_dynarray_passing_not_bulk >>
      disj2_tac >> conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >> qexists_tac `n` >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- REFL_TAC >>
      ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
      `~(^abi_ok) env (ArrayT ty (Dynamic cap))
           ((^abi_view) (vyper_to_abi_type env (ArrayT ty (Dynamic cap))) p)` by
        (simp_tac bool_ss [vyper_to_abi_type_def, is_dynamic_def, optionTheory.IS_NONE_DEF] >>
         qpat_assum `~(vyper_decode_valid_enc _ _ /\ _)`
           (ACCEPT_TAC o SIMP_RULE bool_ss [vyper_to_abi_type_def])) >>
      `LENGTH xs < dimword(:256)` by asm_rewrite_tac[] >>
      RULE_ASSUM_TAC BETA_RULE >>
      `~(LENGTH xs < p+32) /\ ~(cap < n)` by decide_tac >>
      drule_all (BETA_RULE malformed_aggregate_first_bad_child) >>
      disch_then (mp_tac o SIMP_RULE bool_ss
        [TypeBase.case_def_of ``:type``, vyperASTTheory.bound_case_def, LET_THM]) >>
      qpat_assum `n = abi_head_word _` (pure_once_rewrite_tac o single o SYM) >>
      qpat_assum `~(LENGTH xs < p+32)` (rewrite_tac o single) >>
      qpat_assum `~(cap < n)` (rewrite_tac o single) >>
      simp_tac bool_ss [LET_THM] >>
      disch_then (fn th => ACCEPT_TAC (List.last (CONJUNCTS th)))
QED

Theorem malformed_dynarray_prefix_or_bulk_joint:
  abi_decoder_coherent ce env sf (ArrayT ty (Dynamic cap)) (ArrayTV tv (Dynamic cap)) /\
  abi_decode_bytes_widths env (ArrayT ty (Dynamic cap)) /\
  type_to_abi_dec_info sf ce (ArrayT ty (Dynamic cap)) =
    DecDynArray ei stride mem_sz elem_dyn cap /\
  compile_abi_decode_to_buf (Var output) (Var src) MLOAD (Lit 0w) (Var hi)
    (DecDynArray ei stride mem_sz elem_dyn cap) st = ((),en) /\
  fn_has_code st en func /\
  (?av. has_type (vyper_to_abi_type env (ArrayT ty (Dynamic cap))) av) /\
  assignable_type env (ArrayT ty (Dynamic cap)) /\
  type_memory_size (ArrayTV tv (Dynamic cap)) < dimword(:256) /\
  abi_size_bound sf (ArrayT ty (Dynamic cap)) < dimword(:256) /\
  stmt_state_rel H0 ctx func cenv cx es s /\
  abi_malformed_destination func cenv es.scopes dstid d
    (type_memory_bytes ce (ArrayT ty (Dynamic cap))) s /\
  FLOOKUP s.vs_allocas live = SOME (B,sz) /\
  FLOOKUP G src = SOME (site,site_sz) /\ FLOOKUP G hi = SOME (site,site_sz) /\
  0 < site_sz /\ site+site_sz < 2 ** 254 /\
  p <= L /\ L <= sz /\ mem_bytes_at B L s.vs_memory = xs /\
  abi_decoder_operand_live st.cs_next_var (Var src) /\
  abi_decoder_operand_live st.cs_next_var (Var hi) /\
  ALL_DISTINCT (fn_labels func) /\ retpc_shape_ok func /\
  ~retpc_var func src /\ ~retpc_var func hi /\
  (!bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\ p+32 > L ==>
     anchored_before bb.bb_instructions s.vs_inst_idx (s.vs_inst_idx+7) hi) /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\
  ~(^abi_ok) env (ArrayT ty (Dynamic cap)) (DROP p xs) /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\
  abi_decode_ptr_window G tn s src (n2w (B+p)) (L-p) /\
  lookup_var hi s = SOME (n2w (B+L)) /\ op_taint tn (Var hi) = {} ==>
  (?u H z.
    u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
    u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (Abort Revert_abort u,H,z))) \/
  ((elem_dyn \/ dec_info_needs_clamp ei) /\ p+32 <= L /\ ?n.
    n = abi_head_word (DROP p xs) /\ n = w2n (mload (B+p) s) /\
    n <= cap /\ p+32+n*stride <= L /\
    (^member_scan) ce env sf (ArrayT ty (Dynamic cap)) (p+32) 32 (REPLICATE n ty))
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] malformed_dynarray_prefix_or_bulk_joint_mode)
QED

(* The selector's ASSERT still supplies the end operand after the
   destination ADD and the straight-line child header. *)
Theorem member_child_end_anchored[local]:
  compile_getelemptr_abi parent T ao MLOAD (Lit 0w) (Var hi) sa = (child,select_end) /\
  emit_op ADD args select_end = (dst,head_start) /\
  abi_decoder_operand_live sa.cs_next_var (Var hi) /\
  insts = head_start.cs_current_insts ++ code ++ rest /\
  n <= LENGTH code /\ EVERY (\i. ~MEM hi i.inst_outputs) code ==>
  anchored_before insts (LENGTH head_start.cs_current_insts)
                        (LENGTH head_start.cs_current_insts+n) hi
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `?mid. compile_abi_decode_ptr_bound child parent (Var hi) mid = ((),select_end) /\
     sa.cs_next_var <= mid.cs_next_var /\ sa.cs_next_var <= select_end.cs_next_var` by
    (qpat_assum `compile_getelemptr_abi _ _ _ _ _ _ _ = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[compile_getelemptr_abi_def, abiDecoderRangeTheory.compile_abi_dec_addr_zero,
       comp_bind_def, comp_ignore_bind_def, comp_return_def,
       emitHelperTheory.emit_op_def, fresh_var_def, fresh_id_def, emit_def] >>
     pairarg_tac >> strip_tac >> gvs[] >>
     goal_assum (drule_at Any) >>
     qpat_x_assum `compile_abi_decode_ptr_bound _ _ _ _ = _` mp_tac >>
     simp[compile_abi_decode_ptr_bound_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, emitHelperTheory.emit_op_def, emitHelperTheory.emit_void_def,
       fresh_var_def, fresh_id_def, emit_def] >>
     strip_tac >> gvs[]) >>
  pop_assum strip_assume_tac >>
  `abi_decoder_operand_live mid.cs_next_var (Var hi) /\
    hi <> STRING #"%" (toString select_end.cs_next_var)` by
    (conj_tac
     >- (irule abi_decoder_operand_live_mono >> qexists_tac `sa.cs_next_var` >> simp[]) >>
     qpat_assum `abi_decoder_operand_live sa.cs_next_var (Var hi)`
       (mp_tac o SIMP_RULE (srw_ss()) [abi_decoder_operand_live_def, abi_decoder_older_vars_def]) >>
     disch_then (qspec_then `select_end.cs_next_var` mp_tac) >> simp[]) >>
  drule emitted_insts_emit_op >> strip_tac >>
  irule abi_decode_ptr_bound_anchors_end >>
  conj_tac >- simp[] >>
  qexistsl [`child`, `parent`,
    `[mk_inst select_end.cs_next_id ADD args [STRING #"%" (toString select_end.cs_next_var)]] ++
      code ++ rest`, `mid`, `select_end`] >>
  reverse conj_tac
  >- (asm_simp_tac bool_ss [] >>
      MAP_EVERY (fn pat => qpat_assum pat (PURE_ONCE_REWRITE_TAC o single))
        [`insts = _`, `head_start.cs_current_insts = _`] >>
      simp[APPEND_ASSOC]) >>
  MAP_EVERY (fn pat => qpat_assum pat (PURE_ONCE_REWRITE_TAC o single))
    [`insts = _`, `head_start.cs_current_insts = _`] >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC] >>
  strip_tac >>
  qpat_x_assum `writes_between _ hi _ _`
    (qx_choose_then `i` (map_every assume_tac o CONJUNCTS) o
     REWRITE_RULE [writes_between_def]) >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [LENGTH_APPEND, LENGTH]) >>

  Cases_on `i = LENGTH select_end.cs_current_insts`
  >- gvs[EL_APPEND_EQN, mk_inst_def] >>
  `i - LENGTH select_end.cs_current_insts - 1 < LENGTH code` by gvs[] >>
  qpat_assum `EVERY _ code` (mp_tac o REWRITE_RULE [EVERY_EL]) >>
  disch_then (qspec_then `i - LENGTH select_end.cs_current_insts - 1` mp_tac) >>
  gvs[EL_APPEND_EQN, mk_inst_def]
QED

val child_anchor_witnesses =
  conj_tac
  >- (asm "child_shape" (EXISTS_TAC o find_term listSyntax.is_list o rhs o concl) >>
      simp[GSYM IS_PREFIX_APPEND, ALL_DISTINCT, mk_inst_def]) >>
  qexistsl [`ao`, `args`, `Var child_src`, `Var child_dst`, `parent`, `sa`, `select_end`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC;

Theorem member_dynamic_child_anchored:
  compile_getelemptr_abi parent T ao MLOAD (Lit 0w) (Var hi) sa = (Var child_src,select_end) /\
  emit_op ADD args select_end = (Var child_dst,head_start) /\
  abi_decoder_operand_live sa.cs_next_var (Var hi) /\
  abi_decoder_operand_live head_start.cs_next_var (Var child_src) /\
  abi_decoder_operand_live head_start.cs_next_var (Var hi) /\
  fn_has_code head_start sf_end fn /\
  compile_abi_decode_to_buf (Var child_dst) (Var child_src) MLOAD (Lit 0w) (Var hi)
    info head_start = ((),sf_end) /\
  lookup_block head_start.cs_current_bb fn.fn_blocks = SOME bb ==>
  (((?maxn. info = DecBytestring maxn) ==>
     anchored_before bb.bb_instructions (LENGTH head_start.cs_current_insts)
       (LENGTH head_start.cs_current_insts+6) hi) /\
   ((?ei stride msz dyn maxn. info = DecDynArray ei stride msz dyn maxn) ==>
     anchored_before bb.bb_instructions (LENGTH head_start.cs_current_insts)
       (LENGTH head_start.cs_current_insts+7) hi))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> conj_tac >> strip_tac
  >- (qpat_x_assum `info = DecBytestring _` SUBST_ALL_TAC >>
      drule_all abi_decode_bytes_absolute_prefix_code >> strip_tac >>
      qpat_assum `sf_end.cs_current_insts = _` (mk_asm "child_shape") >>
      qpat_assum `fn_has_code head_start sf_end fn`
        (mp_tac o CONJUNCT2 o REWRITE_RULE [fn_has_code_def]) >>
      simp[IS_PREFIX_APPEND] >> strip_tac >> gvs[] >>
      irule member_child_end_anchored >>
      asm_simp_tac bool_ss [GSYM APPEND_ASSOC] >>
      child_anchor_witnesses) >>
  qpat_x_assum `info = DecDynArray _ _ _ _ _` SUBST_ALL_TAC >>
  drule_all absolute_dynarray_guard_contained >> strip_tac >>
  drule_all abi_decode_dynarray_absolute_prefix_code >> strip_tac >>
  qpat_assum `sp.cs_current_insts = _` (mk_asm "child_shape") >>
      qpat_assum `fn_has_code head_start sp fn`
        (mp_tac o CONJUNCT2 o REWRITE_RULE [fn_has_code_def]) >>
      simp[IS_PREFIX_APPEND] >> strip_tac >> gvs[] >>
      irule member_child_end_anchored >>
      asm_simp_tac bool_ss [GSYM APPEND_ASSOC] >>
      child_anchor_witnesses
QED
