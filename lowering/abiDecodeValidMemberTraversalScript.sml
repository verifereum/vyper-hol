(* Actual-run setup for allocated decoder member traversal. *)
Theory abiDecodeValidMemberTraversal
Ancestors
  valueInfMemory
  abiDecoderComplexGuard abiDecoderComplexHead abiEncoder
  bodyPtrBopScalarSeq bodyPtrBopScalarOutcome entryDecoderHistoryFrame
  fragGasCopyLoop fragGasSeqPtr fragExecMem instMemFrontier memSafeRun ptrDiscipline allocasBelowFmpUpdatesProps
  fragGasCopySeqLiftProps
  emitHelper emitHelperProps exprLoweringProps compileEnv loweringStateRelDefs
  abiDecodePtrMemberFrame abiValidAllocatedMembers abiValidAllocatedContract abiValidMembers
  abiDecoderMemberInfos abiDecoderContract abiMalformedRecursiveInterface
  abiDecoderTypedCompose abiDecoderLoop abiMalformedSiteFrame
  fragGasOriginPtr bodyPtrDefs allocaHistory
  vyperABI valueEncoding valueEncodingDefs abiDecoderEmpty
  venomState venomInst finite_map pred_set list rich_list arithmetic
  abiDecoderMemberSetup abiDecoderReentryPointer exprSimAbiDecodeCompositePrefix bodyPtrBopHashSuffix
  abiDecodeStaticProps abiDecodePtrHead abiDecodePtrRead abiDecodePtrBytesMember
  assignTuplePtrLocalBytesCopy
  decoderNavigationPtr fragExec venomExecSemantics words
  stateRelProj allocaSiteResource decoderMemberPrefixPtr ghostPcTransportPtr
  exprSimConvertBytes instIdxIndep abiValidAllocatedNavigate
  abiValidAllocatedSource abiDecoderMemberCode abiDecoderSequenceReach
  abiDecoderMemberCons abiDecoderCoherence abiDecodeRanges abiDecoderRange
  abiValidAllocatedMemberJoin abiValidAllocatedMemberEntry abiDecoderReentry
  decoderGhostFramePtr valueEncodingTyping valueEncodingProofs
  robustCopyTransportPtr exprSimProps vyperTypeABI bodyFullHashKeccakFixed
  abiDecoderComplexExecute abiMalformedMemberSetup abiMalformedConstructorContract
  abiDecoderDynamicLoopSetup freshWrites abiValidAllocatedComplex
  abiDecoderMembers contractABI abiDecoderStruct abiDecoderFixedMemory
  abiValidAggregateHeads vyperABIValid exprSimAggregateEncoding vyperValue

(* Conditional child contract, generalized over its actual entry. *)
val decode_child_run = ``\ty tv.
 !v ctx func cenv cx es st en source hi output B L xs p d dstid live ceiling s H0.
 abi_valid_allocated_entry H0 ce env sf ty tv v ctx func cenv cx es
   st en (Lit 0w) hi (Var source) (Var output) B L xs p d dstid live ceiling s ==>
 !G tn PG lo.
 abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
 ptr_covers G tn output s (type_memory_bytes ce ty) /\
 (?b sz. FLOOKUP G source = SOME (b,sz) /\ 0 < sz) /\
 abi_decode_end_operand G tn (Var source) hi /\
 allocas_from lo s /\ lo <= s.vs_alloca_next /\ alloca_history func s ==>
 ?u G' tn'.
 abi_valid_allocated_post tv v ctx func cenv cx es st en ceiling dstid
   d (type_memory_bytes ce ty) s u /\
 u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
 u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
 (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
   (s,G,tn) [] (OK u,G',tn')) /\
 ptr_covers G' tn' output u (type_memory_bytes ce ty) /\
 abi_decode_ptr_window G' tn' u source (n2w (B+p)) (L-p) /\
 (!mem. mem_agree_outside tn'.t_mem u.vs_memory mem ==> val_in_memory tv v d mem) /\
 (!x. abi_decoder_operand_live st.cs_next_var (Var x) ==>
   FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
 tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
 (!a. ~(d <= a /\ a < d+type_memory_bytes ce ty) /\
   ~abi_malformed_site_range (abi_malformed_scratch_sites st en func) s u a 1 ==>
   (a IN tn'.t_mem <=> a IN tn.t_mem)) /\
 alloca_history func u /\ allocas_from lo u /\ lo <= u.vs_alloca_next``;

(* The induction keeps the whole destination allocation and the source
   window live, even when the completed member interval is empty. *)
val decode_members_run = ``\tys tvs.
 !vs ctx func cenv cx es st en source hi output B L xs p d outsz ao vo dstid live ceiling s H0.
 abi_valid_allocated_members_entry H0 ce env sf tys tvs vs ctx func cenv cx es
   st en (Lit 0w) hi (Var source) (Var output) B L xs p d outsz ao vo dstid live ceiling s ==>
 !G tn PG lo.
 abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
 ptr_covers G tn output s outsz /\
 (?b sz. FLOOKUP G source = SOME (b,sz) /\ 0 < sz) /\
 abi_decode_end_operand G tn (Var source) hi /\
 allocas_from lo s /\ lo <= s.vs_alloca_next /\ alloca_history func s ==>
 ?u G' tn'.
 abi_valid_allocated_members_post tvs vs ctx func cenv cx es st en ceiling dstid
   (d+vo) (type_memory_size_list tvs) s u /\
 u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
 u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
 (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
   (s,G,tn) [] (OK u,G',tn')) /\
 ptr_covers G' tn' output u outsz /\
 abi_decode_ptr_window G' tn' u source (n2w (B+p)) (L-p) /\
 (!mem. mem_agree_outside tn'.t_mem u.vs_memory mem ==>
   tuple_in_memory vs tvs (d+vo) mem) /\
 (!x. abi_decoder_operand_live st.cs_next_var (Var x) ==>
   FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
 tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
 (!a. ~(d+vo <= a /\ a < d+vo+type_memory_size_list tvs) /\
   ~abi_malformed_site_range (abi_malformed_scratch_sites st en func) s u a 1 ==>
   (a IN tn'.t_mem <=> a IN tn.t_mem)) /\
 alloca_history func u /\ allocas_from lo u /\ lo <= u.vs_alloca_next``;

Theorem decoder_joint_members_nil_mode[local]:
  (^(Term.subst [``gas_origin_ptr_path F`` |-> ``gas_origin_ptr_path (retaint:bool)``] decode_members_run)) [] []
Proof
  BETA_TAC >>
  simp_tac bool_ss [abi_valid_allocated_members_entry_def,
    abi_decoder_member_infos_def, Once compile_abi_decode_to_buf_def,
    comp_return_def, abi_decode_members_def, Once abi_to_vyper_def,
    MAP, SUM, LIST_REL_EL_EQN] >>
  rpt gen_tac >> strip_tac >> gvs[] >> rpt gen_tac >> strip_tac >>
  qexistsl_tac [`s`, `G`, `tn`] >>
  simp[abi_valid_allocated_members_post_def, val_in_memory_def,
    abi_decode_sim_refl, abi_valid_allocated_frame_refl,
    gas_origin_ptr_path_rules] >>
  fs[abi_malformed_entry_def] >> irule abi_malformed_resource_refl >>
  metis_tac[]
QED

Theorem decoder_joint_members_nil[local]:
  (^decode_members_run) [] []
Proof
  ACCEPT_TAC (REWRITE_RULE [] (Q.INST [`retaint` |-> `F`] decoder_joint_members_nil_mode))
QED

Theorem allocated_member_setup_split[local]:
  abi_decode_member_setup dst src MLOAD base_op hi dyn ao vo st = (ops,ready) /\
  run_inst_seq (emitted_insts st ready) s = OK t ==>
  ?mid r. compile_getelemptr_abi src dyn ao MLOAD base_op hi st = (FST ops,mid) /\
    emit_op ADD [dst;Lit (n2w vo)] mid = (SND ops,ready) /\
    mid.cs_blocks = st.cs_blocks /\ mid.cs_current_bb = st.cs_current_bb /\
    inst_extends st mid /\ inst_extends mid ready /\
    run_inst_seq (emitted_insts st mid) s = OK r /\
    run_inst_seq (emitted_insts mid ready) r = OK t
Proof
  strip_tac >>
  qpat_x_assum `abi_decode_member_setup _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp_tac bool_ss [abi_decode_member_setup_def, comp_bind_def, comp_return_def, LET_THM] >>
  pairarg_tac >> strip_tac >> gvs[] >> pairarg_tac >> gvs[] >>
  rename1 `compile_getelemptr_abi _ _ _ _ _ _ st = (_,mid)` >>
  rename1 `emit_op ADD _ mid = (_,ready)` >>
  drule abi_decode_member_pointer_prefix_shape >> strip_tac >>
  `inst_extends mid ready` by metis_tac[inst_extends_emit_op] >>
  `emitted_insts st ready = emitted_insts st mid ++ emitted_insts mid ready` by
    (irule emitted_insts_append >> fs[inst_extends_def]) >>
  fs[bop_run_inst_seq_append_ok] >> metis_tac[]
QED

Theorem allocated_member_add_origin_mode[local]:
  emit_op ADD [Var source; Lit (n2w ao)] sa = (out,sb) /\
  lookup_var source s = SOME aw /\ op_taint tn (Var source) = {} /\
  not_fresh_at sa source /\ run_inst_seq (emitted_insts sa sb) s = OK t /\
  fn_has_code sa sb func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\ allocas_from lo s ==>
  ?x H u. out = Var x /\ FLOOKUP H x = FLOOKUP G source /\ op_taint u out = {} /\
    sa.cs_next_var <= sb.cs_next_var /\ abi_decoder_operand_live sb.cs_next_var out /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),H,u)) /\
    t = s with vs_vars := t.vs_vars /\ allocas_from lo t /\
    u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP H x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x))
Proof
  strip_tac >> drule emitted_insts_emit_op >> strip_tac >>
  qabbrev_tac `x = STRING #"%" (toString sa.cs_next_var)` >>
  `out = Var x /\ emit_op ADD [Var source; Lit (n2w ao)] sa = (Var x,sb)` by
    simp[Abbr `x`] >>
  `eval_operand (Var source) s = SOME aw /\
   eval_operand (Lit (n2w ao)) s = SOME (n2w ao) /\
   op_taint tn (Lit (n2w ao)) = {} /\ op_prov G (Lit (n2w ao)) = NONE` by
    simp[eval_operand_def, op_taint_def, op_prov_def] >>
  `t = update_var x (aw + n2w ao) s` by
    (drule_all buffer_emit_add_run >> qunabbrev_tac `x` >> metis_tac[exec_result_11]) >>
  `t = s with vs_vars := t.vs_vars` by simp[update_var_def] >>
  drule_all (SRULE [] (Q.INST [`opc` |-> `ADD`, `f` |-> `word_add`]
    emit_copy_len_binop_normalized_ptr)) >>
  disch_then (qspecl_then [`func`,`PG`,`G`,`ARB:dead`]
    (qx_choosel_then [`H`,`u`,`next`] strip_assume_tac)) >>
  `t = next with vs_inst_idx := s.vs_inst_idx` by
    metis_tac[exec_result_11] >>
  `abi_decode_end_operand H u (Var source) out` by
    (drule_all abi_decode_end_operand_add >> simp[]) >>
  `sb.cs_current_bb = sa.cs_current_bb /\
   isPREFIX sa.cs_current_insts sb.cs_current_insts` by
    (drule emit_op_same_blocks >> simp[same_blocks_def, IS_PREFIX_APPEND]) >>
  drule_all entry_straight_line_code_slice >> strip_tac >>
  `run_inst_seq_mem_ok (emitted_insts sa sb) s` by
    (irule run_inst_seq_mem_ok_every >>
     simp[mk_inst_def, below_frontier_no_ranges, inst_dload_in_section_other]) >>
  `!D. inst_seq_ptr F D 0 ctx func PG G tn (emitted_insts sa sb) s H u` by
    (gen_tac >>
     drule_all (SRULE [] (Q.INST [`opc` |-> `ADD`, `f` |-> `word_add`]
       emit_copy_len_binop_normalized_ptr)) >>
     disch_then (qspecl_then [`func`,`PG`,`G`,`D`] strip_assume_tac) >>
     metis_tac[inst_seq_ptr_ghost_unique]) >>
  `allocas_from lo t` by
    (qpat_assum `t = update_var _ _ _` (fn th => once_rewrite_tac [th]) >>
     fs[allocas_from_def, update_var_def] >> first_assum ACCEPT_TAC) >>
  `FLOOKUP H source = FLOOKUP G source` by
    (qpat_assum `!p. not_fresh_at sa p ==> _` (qspec_then `source` mp_tac) >> simp[]) >>
  `FLOOKUP H x = FLOOKUP G source` by
    (qpat_x_assum `abi_decode_end_operand H u _ _` mp_tac >>
     simp[abi_decode_end_operand_def, op_prov_def]) >>
  `abi_decoder_operand_live sb.cs_next_var out` by (drule abi_decoder_operand_live_emit >> simp[]) >>
  `t.vs_vars = next.vs_vars` by
    (qpat_assum `t = next with vs_inst_idx := _`
       (ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o Q.AP_TERM `venom_state_vs_vars`)) >>
  `!p. not_fresh_at sa p ==> lookup_var p t = lookup_var p s /\
       FLOOKUP H p = FLOOKUP G p /\ op_taint u (Var p) = op_taint tn (Var p)` by
    (gen_tac >> disch_tac >>
     qpat_x_assum `!p. not_fresh_at sa p ==> _` (qspec_then `p` mp_tac) >>
     simp[lookup_var_def]) >>
  `!D. inst_seq_ptr retaint D 0 ctx func PG G tn (emitted_insts sa sb) s H u` by
    simp[inst_seq_ptr_non_alloca, mk_inst_def] >>
  qexistsl_tac [`x`,`H`,`u`] >> simp[] >>
  rpt gen_tac >>
  `s.vs_inst_idx + LENGTH (emitted_insts sa sb) = LENGTH sb.cs_current_insts` by simp[] >>
  mp_tac (Q.INST [`code` |-> `emitted_insts sa sb`, `bb` |-> `bb`,
     `G'` |-> `H`, `tn'` |-> `u`] run_inst_seq_origin_ptr_lift) >>
  impl_tac
  >- (simp[mk_inst_def, is_terminator_def, IS_PREFIX_APPEND] >> rpt strip_tac >>
      `i.inst_opcode <> DALLOCA` suffices_by simp[] >> Cases_on `pre` >> gvs[]) >>
  simp[]
QED

Theorem allocated_member_add_origin[local]:
  emit_op ADD [Var source; Lit (n2w ao)] sa = (out,sb) /\
  lookup_var source s = SOME aw /\ op_taint tn (Var source) = {} /\
  not_fresh_at sa source /\ run_inst_seq (emitted_insts sa sb) s = OK t /\
  fn_has_code sa sb func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\ allocas_from lo s ==>
  ?x H u. out = Var x /\ FLOOKUP H x = FLOOKUP G source /\ op_taint u out = {} /\
    sa.cs_next_var <= sb.cs_next_var /\ abi_decoder_operand_live sb.cs_next_var out /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),H,u)) /\
    t = s with vs_vars := t.vs_vars /\ allocas_from lo t /\
    u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP H x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x))
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] allocated_member_add_origin_mode)
QED

Theorem allocated_dynamic_source_origin_mode[local]:
  compile_getelemptr_abi (Var source) T ao MLOAD (Lit 0w) (Var hi) sa = (out,sb) /\
  run_inst_seq (emitted_insts sa sb) s = OK t /\
  fn_has_code sa sb func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  allocas_from lo s /\ abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  abi_decode_end_operand G tn (Var source) (Var hi) /\ lookup_var hi s = SOME (n2w (B+L)) /\
  not_fresh_at sa source /\ not_fresh_at sa hi /\
  p+ao+32 <= L /\ B+L < dimword (:256) /\ B+p+ao+32 <= s.vs_alloca_next ==>
  ?x H u. out = Var x /\ FLOOKUP H x = FLOOKUP G source /\ op_taint u out = {} /\
    sa.cs_next_var <= sb.cs_next_var /\ abi_decoder_operand_live sb.cs_next_var out /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),H,u)) /\
    t = s with vs_vars := t.vs_vars /\ allocas_from lo t /\
    u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP H x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x))
Proof
  strip_tac >>
  `w2n (n2w (B+p) : bytes32) = B+p /\
   w2n (n2w (B+L) : bytes32) = B+L` by
    (simp[w2n_n2w, LESS_MOD] >> decide_tac) >>
  `?ib isz. FLOOKUP G source = SOME (ib,isz) /\ 0 < isz` by
    (fs[abi_decode_ptr_window_def, ptr_covers_def] >> gvs[] >>
     rename1 `FLOOKUP G source = SOME (base,size)` >>
     qexistsl_tac [`base`,`size`] >> simp[] >> decide_tac) >>
  `abi_decode_ptr_window G tn s source (n2w (B+p))
     (w2n (n2w (B+L) : bytes32) - w2n (n2w (B+p) : bytes32)) /\
   ao+32 <= w2n (n2w (B+L) : bytes32) - w2n (n2w (B+p) : bytes32) /\
   w2n (n2w (B+p) : bytes32)+ao+32 <= s.vs_alloca_next` by
    (simp[] >> decide_tac) >>
  drule_all abi_decode_getelemptr_success_origin_mode >>
  disch_then (qspecl_then [`retaint`,`PG`] (qx_choosel_then [`x`,`H`,`u`] strip_assume_tac)) >>
  `FLOOKUP H x = SOME (ib,isz)` by
    (qpat_x_assum `op_prov H out = _` mp_tac >> simp[op_prov_def]) >>
  qexistsl_tac [`x`,`H`,`u`] >> simp[] >>
  drule abi_decoder_member_pointer_counters >>
  simp[abi_decoder_operand_live_def, abi_decoder_older_vars_def, GSYM not_fresh_at_def]
QED

Theorem allocated_dynamic_source_origin[local]:
  compile_getelemptr_abi (Var source) T ao MLOAD (Lit 0w) (Var hi) sa = (out,sb) /\
  run_inst_seq (emitted_insts sa sb) s = OK t /\
  fn_has_code sa sb func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  allocas_from lo s /\ abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  abi_decode_end_operand G tn (Var source) (Var hi) /\ lookup_var hi s = SOME (n2w (B+L)) /\
  not_fresh_at sa source /\ not_fresh_at sa hi /\
  p+ao+32 <= L /\ B+L < dimword (:256) /\ B+p+ao+32 <= s.vs_alloca_next ==>
  ?x H u. out = Var x /\ FLOOKUP H x = FLOOKUP G source /\ op_taint u out = {} /\
    sa.cs_next_var <= sb.cs_next_var /\ abi_decoder_operand_live sb.cs_next_var out /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),H,u)) /\
    t = s with vs_vars := t.vs_vars /\ allocas_from lo t /\
    u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP H x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x))
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] allocated_dynamic_source_origin_mode)
QED

Theorem allocated_member_source_origin_mode:
  compile_getelemptr_abi (Var source) dyn ao MLOAD (Lit 0w) (Var hi) sa = (out,sb) /\
  run_inst_seq (emitted_insts sa sb) s = OK t /\
  fn_has_code sa sb func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  allocas_from lo s /\ abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  abi_decode_end_operand G tn (Var source) (Var hi) /\ lookup_var hi s = SOME (n2w (B+L)) /\
  not_fresh_at sa source /\ not_fresh_at sa hi /\ B+L < dimword (:256) /\
  (dyn ==> p+ao+32 <= L /\ B+p+ao+32 <= s.vs_alloca_next) ==>
  ?x H u. out = Var x /\ FLOOKUP H x = FLOOKUP G source /\ op_taint u out = {} /\
    sa.cs_next_var <= sb.cs_next_var /\ abi_decoder_operand_live sb.cs_next_var out /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),H,u)) /\
    t = s with vs_vars := t.vs_vars /\ allocas_from lo t /\
    u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP H x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x))
Proof
  Cases_on `dyn`
  >- (simp_tac bool_ss [] >> strip_tac >> drule_all allocated_dynamic_source_origin_mode >> simp[]) >>
  simp_tac bool_ss [] >> strip_tac >>
  drule getelemptr_static_emit >> strip_tac >>
  `lookup_var source s = SOME (n2w (B+p)) /\ op_taint tn (Var source) = {}` by
    gvs[abi_decode_ptr_window_def, ptr_covers_def, op_taint_def] >>
  drule_all allocated_member_add_origin_mode >> simp[]
QED

Theorem allocated_member_source_origin:
  compile_getelemptr_abi (Var source) dyn ao MLOAD (Lit 0w) (Var hi) sa = (out,sb) /\
  run_inst_seq (emitted_insts sa sb) s = OK t /\
  fn_has_code sa sb func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  allocas_from lo s /\ abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  abi_decode_end_operand G tn (Var source) (Var hi) /\ lookup_var hi s = SOME (n2w (B+L)) /\
  not_fresh_at sa source /\ not_fresh_at sa hi /\ B+L < dimword (:256) /\
  (dyn ==> p+ao+32 <= L /\ B+p+ao+32 <= s.vs_alloca_next) ==>
  ?x H u. out = Var x /\ FLOOKUP H x = FLOOKUP G source /\ op_taint u out = {} /\
    sa.cs_next_var <= sb.cs_next_var /\ abi_decoder_operand_live sb.cs_next_var out /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),H,u)) /\
    t = s with vs_vars := t.vs_vars /\ allocas_from lo t /\
    u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP H x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x))
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] allocated_member_source_origin_mode)
QED

(* Join the destination ADD at the source-navigation cut of the same run. *)
Theorem allocated_member_setup_origin_mode[local]:
  abi_decode_member_setup (Var output) (Var source) MLOAD (Lit 0w) (Var hi) dyn ao vo st = (ops,en) /\
  run_inst_seq (emitted_insts st en) s = OK t /\ fn_has_code st en func /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\ allocas_from lo s /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  not_fresh_at st source /\ not_fresh_at st output /\ not_fresh_at st hi /\
  abi_decode_end_operand G tn (Var source) (Var hi) /\ lookup_var hi s = SOME (n2w (B+L)) /\
  B+L < dimword (:256) /\
  (dyn ==> p+ao+32 <= L /\ B+p+ao+32 <= s.vs_alloca_next) /\
  lookup_var output s = SOME (n2w d) /\ ptr_covers G tn output s capacity /\
  vo + n <= capacity /\ d + vo < dimword (:256) ==>
  ?y x H u. FST ops = Var y /\ SND ops = Var x /\ ptr_covers H u x t n /\
    op_taint u (Var y) = {} /\ FLOOKUP H y = FLOOKUP G source /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (t with vs_inst_idx := LENGTH en.cs_current_insts),H,u)) /\
    t = s with vs_vars := t.vs_vars /\ allocas_from lo t /\
    u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
    (!x. not_fresh_at st x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP H x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x))
Proof
  strip_tac >> drule_all allocated_member_setup_split >> strip_tac >>
  `fn_has_code st mid func /\ fn_has_code mid en func` by
    (`cs_extends st mid` by fs[cs_extends_def, inst_extends_def, IS_PREFIX_APPEND] >>
     qpat_assum `emit_op ADD _ mid = _`
       (mp_then Any assume_tac (REWRITE_RULE [cs_appends_def] (cj 2 cs_appends_emit_helpers))) >>
     metis_tac[fn_has_code_split]) >>
  drule_all allocated_member_source_origin_mode >>
  disch_then (qspecl_then [`retaint`,`PG`]
    (qx_choosel_then [`y`,`G1`,`tn1`] strip_assume_tac)) >>
  `!x. not_fresh_at st x ==> not_fresh_at mid x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `~r.vs_halted /\ r.vs_current_bb = mid.cs_current_bb` by
    (qpat_assum `r = s with vs_vars := r.vs_vars` (fn th => once_rewrite_tac [th]) >> simp[]) >>
  `lookup_var output r = SOME (n2w d) /\ ptr_covers G1 tn1 output r capacity` by
    (simp[] >> irule decoderGhostFramePtrTheory.ptr_covers_frame >>
     qexistsl_tac [`G`,`s`,`tn`] >> simp[]) >>
  `eval_operand (Lit (n2w vo)) r = SOME (n2w vo) /\
   op_taint tn1 (Lit (n2w vo)) = {} /\ op_prov G1 (Lit (n2w vo)) = NONE` by
    simp[eval_operand_def, op_taint_def, op_prov_def] >>
  `w2n (n2w d : bytes32) + vo < dimword (:256)` by
    (`d < dimword (:256)` by decide_tac >> simp[w2n_n2w, LESS_MOD]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp r` by
    (qpat_assum `r = s with vs_vars := r.vs_vars` (fn th => once_rewrite_tac [th]) >>
     rewrite_tac[allocas_below_fmp_updates] >> first_assum ACCEPT_TAC) >>
  drule_all member_navigation_emit_pointer_pc_uniform_origin_mode >>
  disch_then (qspecl_then [`retaint`,`PG`] (qx_choose_then `x`
    (qx_choose_then `H` (qx_choose_then `u` strip_assume_tac)))) >>
  `t = r with vs_vars := t.vs_vars` by
    (`eval_operand (Var output) r = SOME (n2w d)` by simp[eval_operand_def] >>
     drule_all buffer_emit_add_run >> simp[update_var_def]) >>
  `t = s with vs_vars := t.vs_vars` by
    (map_every (fn pat => qpat_assum pat (fn th => once_rewrite_tac [th]))
      [`t = r with vs_vars := t.vs_vars`, `r = s with vs_vars := r.vs_vars`] >> simp[]) >>
  `allocas_from lo t` by
    (qpat_assum `t = s with vs_vars := t.vs_vars` (fn th => once_rewrite_tac [th]) >>
     simp[allocas_from_def] >>
     qpat_assum `allocas_from lo s` (ACCEPT_TAC o REWRITE_RULE [allocas_from_def])) >>
  `not_fresh_at mid y /\ op_taint tn1 (Var y) = {}` by
    gvs[abi_decoder_operand_live_def, abi_decoder_older_vars_def, GSYM not_fresh_at_def] >>
  `op_taint u (Var y) = {} /\ FLOOKUP H y = FLOOKUP G source` by
    (qpat_assum `!q. not_fresh_at mid q ==> _` (qspec_then `y` mp_tac) >> simp[]) >>
  qexistsl_tac [`y`,`x`,`H`,`u`] >> simp[] >>
  rpt gen_tac >>
  qpat_assum `!D explicit. gas_origin_ptr_path retaint _ (_,G,tn) _ _`
    (qspecl_then [`D`,`explicit`] mp_tac) >>
  qpat_assum `~r.vs_halted ==> !D explicit. gas_origin_ptr_path retaint _ _ _ _`
    (fn th => qpat_assum `~r.vs_halted` (qspecl_then [`D`,`explicit`] mp_tac o MATCH_MP th)) >>
  POP_ASSUM_LIST (K all_tac) >> metis_tac[gas_origin_ptr_path_append, APPEND_NIL]
QED

Theorem allocated_member_setup_origin[local]:
  abi_decode_member_setup (Var output) (Var source) MLOAD (Lit 0w) (Var hi) dyn ao vo st = (ops,en) /\
  run_inst_seq (emitted_insts st en) s = OK t /\ fn_has_code st en func /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\ allocas_from lo s /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  not_fresh_at st source /\ not_fresh_at st output /\ not_fresh_at st hi /\
  abi_decode_end_operand G tn (Var source) (Var hi) /\ lookup_var hi s = SOME (n2w (B+L)) /\
  B+L < dimword (:256) /\
  (dyn ==> p+ao+32 <= L /\ B+p+ao+32 <= s.vs_alloca_next) /\
  lookup_var output s = SOME (n2w d) /\ ptr_covers G tn output s capacity /\
  vo + n <= capacity /\ d + vo < dimword (:256) ==>
  ?y x H u. FST ops = Var y /\ SND ops = Var x /\ ptr_covers H u x t n /\
    op_taint u (Var y) = {} /\ FLOOKUP H y = FLOOKUP G source /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (t with vs_inst_idx := LENGTH en.cs_current_insts),H,u)) /\
    t = s with vs_vars := t.vs_vars /\ allocas_from lo t /\
    u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
    (!x. not_fresh_at st x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP H x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x))
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] allocated_member_setup_origin_mode)
QED

Theorem decoder_member_setup_reentry_ghosts_mode[local]:
  abi_decode_member_setup (Var output) (Var source) MLOAD (Lit 0w) hi dyn ao vo st = (ops,middle) /\
  abi_malformed_entry H ctx func cenv cx es st sites dstid live
    (Lit 0w) hi (Var source) (Var output) B L xs p d outsz s /\
  run_inst_seq (emitted_insts st middle) s = OK t /\
  fn_has_code st middle func /\ fn_inst_ids_distinct func /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\
  (dyn ==> p + ao + 32 <= L) /\ vo + n <= outsz /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  ptr_covers G tn output s outsz /\
  abi_decode_end_operand G tn (Var source) hi /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ alloca_history func s ==>
  ?y x G' tn'. FST ops = Var y /\ SND ops = Var x /\
  ptr_covers G' tn' x (t with vs_inst_idx := LENGTH middle.cs_current_insts) n /\
    abi_decode_ptr_window G' tn' (t with vs_inst_idx := LENGTH middle.cs_current_insts)
      source (n2w (B+p)) (L-p) /\
    op_taint tn' (Var y) = {} /\ FLOOKUP G' y = FLOOKUP G source /\
    FLOOKUP G' source = FLOOKUP G source /\
    abi_decode_end_operand G' tn' (Var y) hi /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (t with vs_inst_idx := LENGTH middle.cs_current_insts),G',tn')) /\
    (t with vs_inst_idx := LENGTH middle.cs_current_insts).vs_memory = s.vs_memory /\
    (t with vs_inst_idx := LENGTH middle.cs_current_insts).vs_allocas = s.vs_allocas /\
    (t with vs_inst_idx := LENGTH middle.cs_current_insts).vs_alloca_next = s.vs_alloca_next /\
    (t with vs_inst_idx := LENGTH middle.cs_current_insts).vs_accounts = s.vs_accounts /\
    (t with vs_inst_idx := LENGTH middle.cs_current_insts).vs_transient = s.vs_transient /\
    (t with vs_inst_idx := LENGTH middle.cs_current_insts).vs_call_ctx = s.vs_call_ctx /\
    (t with vs_inst_idx := LENGTH middle.cs_current_insts).vs_immutables = s.vs_immutables /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!x. abi_decoder_operand_live st.cs_next_var (Var x) ==>
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    alloca_history func (t with vs_inst_idx := LENGTH middle.cs_current_insts) /\
    allocas_from lo (t with vs_inst_idx := LENGTH middle.cs_current_insts) /\
    lo <= (t with vs_inst_idx := LENGTH middle.cs_current_insts).vs_alloca_next
Proof
  strip_tac >> simp[LET_THM] >>
  `abi_decode_source_opcode MLOAD` by simp[abi_decode_source_opcode_def] >>
  drule_all abi_decode_member_setup_shape >> strip_tac >>
  qpat_x_assum `middle.cs_current_insts = _` kall_tac >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts st middle)` by
    fs[EVERY_MEM] >>
  `alloca_inv s` by
    metis_tac[abi_malformed_entry_def, stmt_state_rel_local_ptrs_alloca] >>
  drule_all entry_straight_line_alloca_history >> strip_tac >>
  `?h. hi = Var h` by
    (Cases_on `hi` >> gvs[abi_decode_ptr_window_def, ptr_covers_def, abi_decode_end_operand_def, op_prov_def]) >>
  qpat_x_assum `hi = Var _` SUBST_ALL_TAC >>
  `B+L < dimword (:256) /\ (dyn ==> B+p+ao+32 <= s.vs_alloca_next)` by
    (fs[abi_malformed_entry_def, abi_malformed_allocated_window_def] >>
     strip_tac >> fs[] >> drule_all alloca_site_registered_below >> decide_tac) >>
  `d+vo < dimword (:256) /\ lookup_var h s = SOME (n2w (B+L)) /\
   lookup_var output s = SOME (n2w d) /\
   not_fresh_at st source /\ not_fresh_at st output /\ not_fresh_at st h` by
    (fs[abi_malformed_entry_def, EVAL ``EVERY f [a;b;c;d]``,
        eval_operand_def, abi_decoder_operand_live_def, abi_decoder_older_vars_def,
        not_fresh_at_def] >> decide_tac) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by
    (fs[abi_malformed_entry_def] >>
     qpat_assum `stmt_state_rel _ ctx func cenv cx es s`
       (mp_tac o MATCH_MP
         bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp) >>
     DISCH_THEN ACCEPT_TAC) >>
  `dyn ==> p+ao+32 <= L /\ B+p+ao+32 <= s.vs_alloca_next` by simp[] >>
  drule_all allocated_member_setup_origin_mode >>
  disch_then (qspecl_then [`retaint`,`PG`] (qx_choosel_then [`y`,`x`,`H1`,`tn1`] strip_assume_tac)) >>
  `abi_decode_end_operand H1 tn1 (Var y) (Var h)` by
    (fs[abi_decode_end_operand_def, op_prov_def] >> metis_tac[]) >>
  `abi_decode_ptr_window H1 tn1 (t with vs_inst_idx := LENGTH middle.cs_current_insts)
     source (n2w (B+p)) (L-p)` by
    (qpat_assum `!x. not_fresh_at st x ==> _`
       (drule_then strip_assume_tac) >>
     irule abi_decode_ptr_window_frame >> qexistsl_tac [`G`,`s`,`tn`] >>
     gvs[lookup_var_def]) >>
  qexistsl_tac [`y`,`x`,`H1`,`tn1`] >> simp[] >>
  `t.vs_memory = s.vs_memory /\ t.vs_allocas = s.vs_allocas /\
   t.vs_alloca_next = s.vs_alloca_next /\ t.vs_accounts = s.vs_accounts /\
   t.vs_transient = s.vs_transient /\ t.vs_call_ctx = s.vs_call_ctx /\
   t.vs_immutables = s.vs_immutables` by
    (qpat_assum `t = s with vs_vars := t.vs_vars` (fn th => once_rewrite_tac [th]) >> simp[]) >>
  gs[abiDecoderReentryTheory.abi_decoder_operand_live_def,
     abiDecoderReentryTheory.abi_decoder_older_vars_def, GSYM not_fresh_at_def,
     allocas_from_def] >>
  rpt strip_tac >> metis_tac[]
QED

Theorem decoder_member_setup_reentry_ghosts[local]:
  abi_decode_member_setup (Var output) (Var source) MLOAD (Lit 0w) hi dyn ao vo st = (ops,middle) /\
  abi_malformed_entry H ctx func cenv cx es st sites dstid live
    (Lit 0w) hi (Var source) (Var output) B L xs p d outsz s /\
  run_inst_seq (emitted_insts st middle) s = OK t /\
  fn_has_code st middle func /\ fn_inst_ids_distinct func /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\
  (dyn ==> p + ao + 32 <= L) /\ vo + n <= outsz /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  ptr_covers G tn output s outsz /\
  abi_decode_end_operand G tn (Var source) hi /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ alloca_history func s ==>
  ?y x G' tn'. FST ops = Var y /\ SND ops = Var x /\
  ptr_covers G' tn' x (t with vs_inst_idx := LENGTH middle.cs_current_insts) n /\
    abi_decode_ptr_window G' tn' (t with vs_inst_idx := LENGTH middle.cs_current_insts)
      source (n2w (B+p)) (L-p) /\
    op_taint tn' (Var y) = {} /\ FLOOKUP G' y = FLOOKUP G source /\
    FLOOKUP G' source = FLOOKUP G source /\
    abi_decode_end_operand G' tn' (Var y) hi /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (t with vs_inst_idx := LENGTH middle.cs_current_insts),G',tn')) /\
    (t with vs_inst_idx := LENGTH middle.cs_current_insts).vs_memory = s.vs_memory /\
    (t with vs_inst_idx := LENGTH middle.cs_current_insts).vs_allocas = s.vs_allocas /\
    (t with vs_inst_idx := LENGTH middle.cs_current_insts).vs_alloca_next = s.vs_alloca_next /\
    (t with vs_inst_idx := LENGTH middle.cs_current_insts).vs_accounts = s.vs_accounts /\
    (t with vs_inst_idx := LENGTH middle.cs_current_insts).vs_transient = s.vs_transient /\
    (t with vs_inst_idx := LENGTH middle.cs_current_insts).vs_call_ctx = s.vs_call_ctx /\
    (t with vs_inst_idx := LENGTH middle.cs_current_insts).vs_immutables = s.vs_immutables /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!x. abi_decoder_operand_live st.cs_next_var (Var x) ==>
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    alloca_history func (t with vs_inst_idx := LENGTH middle.cs_current_insts) /\
    allocas_from lo (t with vs_inst_idx := LENGTH middle.cs_current_insts) /\
    lo <= (t with vs_inst_idx := LENGTH middle.cs_current_insts).vs_alloca_next
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] decoder_member_setup_reentry_ghosts_mode)
QED

(* Transport the entry and ghosts through the very same navigation run. *)
Theorem decoder_joint_members_head_entry_mode[local]:
  abi_valid_allocated_members_entry H ce env sf (ty::tys) (tv::tvs) vs
    ctx func cenv cx es st en (Lit 0w) hi (Var source) (Var output) B L xs p d outsz ao vo dstid live ceiling s /\
  abi_decode_member_setup (Var output) (Var source) MLOAD (Lit 0w) hi
    (dec_info_needs_offset (type_to_abi_dec_info sf ce ty)) ao vo st = (ops,middle) /\
  compile_abi_decode_to_buf (SND ops) (FST ops) MLOAD (Lit 0w) hi
    (type_to_abi_dec_info sf ce ty) middle = ((),end_st) /\
  compile_abi_decode_complex_elems (Var output) (Var source) MLOAD (Lit 0w) hi
    (abi_decoder_member_infos sf ce tys)
    (ao + abi_embedded_static_size ce.ce_struct_fields ty)
    (vo + type_memory_bytes ce ty) end_st = ((),en) /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  ptr_covers G tn output s outsz /\
  FLOOKUP G source = SOME (b,sz) /\ 0 < sz /\
  abi_decode_end_operand G tn (Var source) hi /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ alloca_history func s ==>
  ?v rest r y x G' tn'. vs = v::rest /\ FST ops = Var y /\ SND ops = Var x /\
    abi_valid_allocated_entry H ce env sf ty tv v ctx func cenv cx es middle end_st
      (Lit 0w) hi (Var y) (Var x) B L xs
      (p + if dec_info_needs_offset (type_to_abi_dec_info sf ce ty)
           then abi_head_word (DROP (p+ao) xs) else ao)
      (d+vo) dstid live ceiling r /\
    abi_decode_sim ctx func s r /\
    abi_malformed_resource_post ctx func cenv cx es st.cs_next_var
      (abi_malformed_scratch_sites st en func) dstid s r /\
    ptr_covers G' tn' x r (type_memory_bytes ce ty) /\
    abi_decode_ptr_window G' tn' r source (n2w (B+p)) (L-p) /\
    (!q. q = p + (if dec_info_needs_offset (type_to_abi_dec_info sf ce ty)
           then abi_head_word (DROP (p+ao) xs) else ao) ==>
       abi_decode_ptr_window G' tn' r y (n2w (B+q)) (L-q)) /\
    FLOOKUP G' y = FLOOKUP G source /\ FLOOKUP G' source = FLOOKUP G source /\
    abi_decode_end_operand G' tn' (Var y) hi /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK r,G',tn')) /\
    r.vs_memory = s.vs_memory /\ r.vs_allocas = s.vs_allocas /\
    r.vs_alloca_next = s.vs_alloca_next /\ r.vs_accounts = s.vs_accounts /\
    r.vs_transient = s.vs_transient /\ r.vs_call_ctx = s.vs_call_ctx /\
    r.vs_immutables = s.vs_immutables /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!x. abi_decoder_operand_live st.cs_next_var (Var x) ==>
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    alloca_history func r /\ allocas_from lo r /\ lo <= r.vs_alloca_next
Proof
  strip_tac >>
  qhdtm_assum `abi_valid_allocated_members_entry`
    (strip_assume_tac o PURE_REWRITE_RULE [abi_valid_allocated_members_entry_def]) >>
  fs[LIST_REL_CONS1] >>
  drule (SIMP_RULE bool_ss [MAP] abi_valid_source_cons_values) >> strip_tac >>
  `abi_decode_source_opcode MLOAD` by simp[abi_decode_source_opcode_def] >>
  drule_all abi_decoder_member_cons_code >> strip_tac >>
  drule abi_decoder_coherent_header >> strip_tac >>
  `LENGTH xs = L` by
    (fs[abi_malformed_entry_def, abi_malformed_allocated_window_def] >>
     qpat_x_assum `mem_bytes_at B L s.vs_memory = xs`
       (mp_tac o Q.AP_TERM `LENGTH`) >> simp[]) >>
  `p+ao+abi_member_head_size (vyper_to_abi_type env ty) <= L /\
   vo+type_memory_bytes ce ty <= outsz /\ middle.cs_next_var <= ceiling.cs_next_var` by
    (fs[abi_decoder_header_def, type_memory_size_def] >> decide_tac) >>
  `vyper_decode_valid_enc (vyper_to_abi_type env ty)
    (abi_decode_member_bytes (vyper_to_abi_type env ty) (DROP p xs) (DROP (p+ao) xs))` by
    (Cases_on `is_dynamic (vyper_to_abi_type env ty)` >>
     fs[vyper_decode_valid_enc_def, abi_decode_member_bytes_def, abi_head_word_def,
        contractABITheory.dec_number_def, contractABITheory.dest_NumV_def]) >>
  drule_all abi_valid_allocated_member_navigate >>
  disch_then (qx_choose_then `t` strip_assume_tac) >>
  drule_all abi_decode_member_setup_shape >> strip_tac >>
  `inst_extends st middle` by (irule abi_decoder_inst_extends_prefix >> simp[]) >>
  qpat_x_assum `middle.cs_current_insts = _` kall_tac >>
  `fn_has_code st middle func` by metis_tac[fn_has_code_split] >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts st middle)` by fs[EVERY_MEM] >>
  drule_all abi_decoder_run_sequence_reach >>
  disch_then (qspec_then `ctx` (qx_choose_then `r` strip_assume_tac)) >>
  `(dec_info_needs_offset (type_to_abi_dec_info sf ce ty) ==> p+ao+32 <= L)` by
    (drule abiDecoderDynamicTheory.abi_decoder_coherent_dynamic >> strip_tac >>
     fs[abiDecoderOffsetTheory.abi_decoder_needs_offset_iff, abi_member_head_size_def] >>
     strip_tac >> gvs[]) >>
  drule_all decoder_member_setup_reentry_ghosts_mode >>
  disch_then (qspecl_then [`retaint`,`PG`] mp_tac) >>
  simp_tac bool_ss [LET_THM] >>
  disch_then (qx_choosel_then [`y`,`x`,`G1`,`tn1`] strip_assume_tac) >>
  qpat_x_assum `r = _` SUBST_ALL_TAC >>
  qexistsl_tac [`v`,`rest`,`t with vs_inst_idx := LENGTH middle.cs_current_insts`,
    `y`,`x`,`G1`,`tn1`] >> simp[abiMalformedMemberSetupTheory.abi_malformed_resource_post_inst_idx] >>
  qabbrev_tac `q = p + (if dec_info_needs_offset (type_to_abi_dec_info sf ce ty)
                         then abi_head_word (DROP (ao+p) xs) else ao)` >>
  `q <= L /\ vyper_decode_valid_enc (vyper_to_abi_type env ty) (DROP q xs) /\
   (is_dynamic (vyper_to_abi_type env ty) \/
    q + static_length (vyper_to_abi_type env ty) <= L) /\
   dec (vyper_to_abi_type env ty)
     (abi_decode_member_bytes (vyper_to_abi_type env ty) (DROP p xs) (DROP (p+ao) xs)) =
   dec (vyper_to_abi_type env ty) (DROP q xs)` by
    (irule abi_valid_source_member_position >> simp[Abbr `q`] >> metis_tac[]) >>
  `abi_malformed_scratch_sites middle end_st func SUBSET
   abi_malformed_scratch_sites st en func` by
    (irule abi_malformed_scratch_sites_nested >> decide_tac) >>
  `fn_has_code middle end_st func` by metis_tac[fn_has_code_split] >>
  `~t.vs_halted` by
    (drule_all abiValidAllocatedMemberSetupTheory.abi_valid_allocated_member_setup_frame >> simp[]) >>
  `B+L < dimword (:256)` by fs[abi_malformed_entry_def, abi_malformed_allocated_window_def] >>
  `p <= q` by simp[Abbr `q`] >>
  `w2n (n2w (B+p) : bytes32) = B+p /\ w2n (n2w (B+q) : bytes32) = B+q` by
    (simp[w2n_n2w, LESS_MOD] >> decide_tac) >>
  `!i. B+q <= i /\ i < B+q+(L-q) ==> i NOTIN tn1.t_mem` by
    (qpat_assum `abi_decode_ptr_window G tn s source _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [abi_decode_ptr_window_def]) >>
     qx_gen_tac `i` >> strip_tac >>
     `B+p <= i /\ i < B+p+(L-p)` by decide_tac >>
     qpat_x_assum `!i. _ ==> i NOTIN tn.t_mem` (qspec_then `i` mp_tac) >> simp[]) >>
  `abi_decode_ptr_window G1 tn1 (t with vs_inst_idx := LENGTH middle.cs_current_insts)
     y (n2w (B+q)) (L-q)` by
    (fs[abi_malformed_entry_def, abi_decode_ptr_window_def, ptr_covers_def,
        eval_operand_def, lookup_var_def] >> gvs[] >> decide_tac) >>
  simp[abi_valid_allocated_entry_def, fresh_vars_wrt_def,
       abiMalformedMemberSetupTheory.abi_malformed_entry_inst_idx] >>
  `ao+p = p+ao` by decide_tac >>
  gs[Abbr `q`, abi_malformed_entry_def, SUBSET_DEF, fresh_vars_wrt_def] >>
  metis_tac[]
QED

Theorem decoder_joint_members_head_entry[local]:
  abi_valid_allocated_members_entry H ce env sf (ty::tys) (tv::tvs) vs
    ctx func cenv cx es st en (Lit 0w) hi (Var source) (Var output) B L xs p d outsz ao vo dstid live ceiling s /\
  abi_decode_member_setup (Var output) (Var source) MLOAD (Lit 0w) hi
    (dec_info_needs_offset (type_to_abi_dec_info sf ce ty)) ao vo st = (ops,middle) /\
  compile_abi_decode_to_buf (SND ops) (FST ops) MLOAD (Lit 0w) hi
    (type_to_abi_dec_info sf ce ty) middle = ((),end_st) /\
  compile_abi_decode_complex_elems (Var output) (Var source) MLOAD (Lit 0w) hi
    (abi_decoder_member_infos sf ce tys)
    (ao + abi_embedded_static_size ce.ce_struct_fields ty)
    (vo + type_memory_bytes ce ty) end_st = ((),en) /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  ptr_covers G tn output s outsz /\
  FLOOKUP G source = SOME (b,sz) /\ 0 < sz /\
  abi_decode_end_operand G tn (Var source) hi /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ alloca_history func s ==>
  ?v rest r y x G' tn'. vs = v::rest /\ FST ops = Var y /\ SND ops = Var x /\
    abi_valid_allocated_entry H ce env sf ty tv v ctx func cenv cx es middle end_st
      (Lit 0w) hi (Var y) (Var x) B L xs
      (p + if dec_info_needs_offset (type_to_abi_dec_info sf ce ty)
           then abi_head_word (DROP (p+ao) xs) else ao)
      (d+vo) dstid live ceiling r /\
    abi_decode_sim ctx func s r /\
    abi_malformed_resource_post ctx func cenv cx es st.cs_next_var
      (abi_malformed_scratch_sites st en func) dstid s r /\
    ptr_covers G' tn' x r (type_memory_bytes ce ty) /\
    abi_decode_ptr_window G' tn' r source (n2w (B+p)) (L-p) /\
    (!q. q = p + (if dec_info_needs_offset (type_to_abi_dec_info sf ce ty)
           then abi_head_word (DROP (p+ao) xs) else ao) ==>
       abi_decode_ptr_window G' tn' r y (n2w (B+q)) (L-q)) /\
    FLOOKUP G' y = FLOOKUP G source /\ FLOOKUP G' source = FLOOKUP G source /\
    abi_decode_end_operand G' tn' (Var y) hi /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK r,G',tn')) /\
    r.vs_memory = s.vs_memory /\ r.vs_allocas = s.vs_allocas /\
    r.vs_alloca_next = s.vs_alloca_next /\ r.vs_accounts = s.vs_accounts /\
    r.vs_transient = s.vs_transient /\ r.vs_call_ctx = s.vs_call_ctx /\
    r.vs_immutables = s.vs_immutables /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!x. abi_decoder_operand_live st.cs_next_var (Var x) ==>
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    alloca_history func r /\ allocas_from lo r /\ lo <= r.vs_alloca_next
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] decoder_joint_members_head_entry_mode)
QED

(* The tail writes after the head, and its scratch sites cannot overlap
   the destination allocation. Preserve the head for arbitrary clean witnesses. *)
Theorem decoder_member_robust_head_frame[local]:
  val_wf tv v /\
  abi_valid_allocated_frame sites (q+type_memory_size tv) n t u /\
  alloca_inv t /\ abi_malformed_destination func cenv scopes dstid q (type_memory_size tv) t /\
  dstid NOTIN sites /\
  (!a. ~(q+type_memory_size tv <= a /\ a < q+type_memory_size tv+n) /\
       ~abi_malformed_site_range sites t u a 1 ==> (a IN tn' <=> a IN tn)) /\
  (!m. mem_agree_outside tn t.vs_memory m ==> val_in_memory tv v q m) ==>
  !m. mem_agree_outside tn' u.vs_memory m ==> val_in_memory tv v q m
Proof
  strip_tac >>
  `!a. q <= a /\ a < q+type_memory_size tv ==>
       ~(q+type_memory_size tv <= a /\ a < q+type_memory_size tv+n) /\
       ~abi_malformed_site_range sites t u a 1` by
    (rpt gen_tac >> strip_tac >> conj_tac >- decide_tac >>
     qhdtm_assum `abi_malformed_destination`
       (strip_assume_tac o PURE_REWRITE_RULE [abi_malformed_destination_def]) >>
     strip_tac >>
     `b+sz <= a \/ a+1 <= b` by
       (irule abi_malformed_site_range_protected >>
        goal_assum (drule_at Any) >> goal_assum (drule_at Any) >> simp[]) >>
     decide_tac) >>
  drule_all abi_valid_allocated_frame_slice >> strip_tac >>
  `!i. i < type_memory_size tv ==> (q+i IN tn' <=> q+i IN tn)` by
    (rpt gen_tac >> disch_tac >>
     qpat_assum `!a. _ ==> (a IN tn' <=> a IN tn)` (qspec_then `q+i` mp_tac) >>
     qpat_assum `!a. q <= a /\ _ ==> _` (qspec_then `q+i` mp_tac) >> simp[]) >>
  `val_footprint tv v <= type_memory_size tv` by simp[val_footprint_le] >>
  rpt strip_tac >> irule robust_val_in_memory_copy_transport >>
  rpt (goal_assum (drule_at Any))
QED

Theorem decoder_joint_members_cons_mode[local]:
  (^(Term.subst [``gas_origin_ptr_path F`` |-> ``gas_origin_ptr_path (retaint:bool)``] decode_child_run)) ty tv /\ (^(Term.subst [``gas_origin_ptr_path F`` |-> ``gas_origin_ptr_path (retaint:bool)``] decode_members_run)) tys tvs ==> (^(Term.subst [``gas_origin_ptr_path F`` |-> ``gas_origin_ptr_path (retaint:bool)``] decode_members_run)) (ty::tys) (tv::tvs)
Proof
  BETA_TAC >>
  disch_then (CONJUNCTS_THEN2 (mk_asm "child") (mk_asm "tail")) >>
  rpt gen_tac >> disch_tac >> rpt gen_tac >> strip_tac >>
  qhdtm_assum `abi_valid_allocated_members_entry`
    (strip_assume_tac o PURE_REWRITE_RULE [abi_valid_allocated_members_entry_def]) >>
  drule abi_decoder_member_cons_trace >>
  disch_then (qx_choose_then `ops` (qx_choose_then `middle`
    (qx_choose_then `end_st` strip_assume_tac))) >>
  drule_all decoder_joint_members_head_entry_mode >>
  disch_then (qspecl_then [`retaint`,`PG`]
    (qx_choosel_then [`v`,`rest`,`r`,`y`,`x`,`G1`,`tn1`] strip_assume_tac)) >>
  asm "child" drule >>
  disch_then (qspecl_then [`G1`,`tn1`,`PG`,`lo`] mp_tac) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choose_then `t` (qx_choose_then `G2` (qx_choose_then `tn2` strip_assume_tac))) >>
  asm_x "child" kall_tac >>
  qpat_x_assum `vs = v::rest` SUBST_ALL_TAC >>
  drule_all abi_valid_allocated_members_tail_entry >> strip_tac >>
  `abi_decode_source_opcode MLOAD` by simp[abi_decode_source_opcode_def] >>
  drule_all abi_decoder_member_cons_code >> strip_tac >>
  `!q. abi_decoder_operand_live st.cs_next_var (Var q) ==>
       FLOOKUP G2 q = FLOOKUP G q /\ op_taint tn2 (Var q) = op_taint tn (Var q)` by
    (gen_tac >> disch_tac >>
     `abi_decoder_operand_live middle.cs_next_var (Var q)` by
       (irule abi_decoder_operand_live_mono >> qexists_tac `st.cs_next_var` >> simp[]) >>
     qpat_assum `!x. abi_decoder_operand_live st.cs_next_var (Var x) ==> _`
       (qspec_then `q` mp_tac) >>
     qpat_assum `!x. abi_decoder_operand_live middle.cs_next_var (Var x) ==> _`
       (qspec_then `q` mp_tac) >>
     simp[]) >>
  `abi_decoder_operand_live st.cs_next_var (Var output) /\
   abi_decoder_operand_live st.cs_next_var (Var source) /\ abi_decoder_operand_live st.cs_next_var hi /\
   lookup_var output t = lookup_var output s /\ lookup_var source t = lookup_var source s` by
    (qpat_assum `abi_valid_allocated_members_entry _ _ _ _ tys tvs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t`
       (mp_tac o PURE_REWRITE_RULE [abi_valid_allocated_members_entry_def]) >>
     fs[abi_malformed_entry_def, eval_operand_def]) >>
  `ptr_covers G2 tn2 output t outsz` by
    (irule ptr_covers_frame >> qexistsl_tac [`G`,`s`,`tn`] >>
     qpat_assum `!q. abi_decoder_operand_live st.cs_next_var (Var q) ==> _ /\ _`
       (qspec_then `output` mp_tac) >> simp[]) >>
  `abi_decode_end_operand G2 tn2 (Var source) hi /\ FLOOKUP G2 source = FLOOKUP G source` by
    (Cases_on `hi` >>
     fs[abi_decoder_operand_live_def, abi_decode_end_operand_def, op_prov_def, op_taint_def] >>
     metis_tac[]) >>
  `abi_decode_ptr_window G2 tn2 t source (n2w (B+p)) (L-p)` by
    (irule abi_decode_ptr_window_frame >> qexistsl_tac [`G`,`s`,`tn`] >>
     `op_taint tn2 (Var source) = op_taint tn (Var source)` by
       (qpat_assum `!q. abi_decoder_operand_live st.cs_next_var (Var q) ==> _ /\ _`
          (qspec_then `source` mp_tac) >> simp[]) >>
     simp[] >>
     `alloca_inv r /\ live <> dstid /\
       live NOTIN abi_malformed_scratch_sites middle end_st func /\
       abi_malformed_allocated_window live B L xs r /\
       abi_malformed_destination func cenv es.scopes dstid (d+vo) (type_memory_bytes ce ty) r` by
       (qhdtm_assum `abi_valid_allocated_entry`
          (strip_assume_tac o PURE_REWRITE_RULE [abi_valid_allocated_entry_def]) >>
        qpat_assum `abi_malformed_entry _ _ _ _ _ _ middle
          (abi_malformed_scratch_sites middle end_st func) dstid live
          _ _ _ _ B L xs _ (d+vo) (type_memory_bytes ce ty) r`
          (strip_assume_tac o PURE_REWRITE_RULE [abi_malformed_entry_def]) >>
        qpat_assum `stmt_state_rel _ ctx func cenv cx es r`
          (assume_tac o CONJUNCT2 o MATCH_MP stmt_state_rel_local_ptrs_alloca) >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
     fs[abi_malformed_allocated_window_def] >>
     `w2n (n2w (B+p):bytes32) = B+p` by
       (simp[w2n_n2w, LESS_MOD] >>
        fs[abi_malformed_entry_def] >> decide_tac) >>
     qx_gen_tac `i` >> strip_tac >>
     `B <= i /\ i < B+L` by (fs[abi_malformed_entry_def] >> decide_tac) >>
     rename1 `FLOOKUP r.vs_allocas live = SOME (B,cap)` >>
     `!sites. live NOTIN sites ==> ~abi_malformed_site_range sites r t i 1` by
       (rpt strip_tac >> drule_all abi_malformed_site_range_protected >> decide_tac) >>
     `~(d+vo <= i /\ i < d+vo+type_memory_bytes ce ty)` by
       (strip_tac >>
        `abi_malformed_site_range {dstid} r t i 1` by
          (qhdtm_assum `abi_malformed_destination`
             (strip_assume_tac o PURE_REWRITE_RULE [abi_malformed_destination_def]) >>
           rename1 `FLOOKUP r.vs_allocas dstid = SOME (dbase,dcap)` >>
           rewrite_tac[abi_malformed_site_range_def] >> disj1_tac >>
           qexistsl_tac [`dstid`,`dbase`,`dcap`] >> simp[] >> decide_tac) >>
        qpat_assum `!sites. live NOTIN sites ==> _` (qspec_then `{dstid}` mp_tac) >> simp[]) >>
     qpat_assum `!a. _ ==> (a IN tn2.t_mem <=> a IN tn1.t_mem)`
       (qspec_then `i` mp_tac) >> simp[] >> fs[]) >>
  asm_x "tail" drule >>
  disch_then (qspecl_then [`G2`,`tn2`,`PG`,`lo`] mp_tac) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choose_then `u` (qx_choose_then `G3` (qx_choose_then `tn3` strip_assume_tac))) >>
  qexistsl_tac [`u`, `G3`, `tn3`] >>
  conj_tac >- (drule_all abi_valid_allocated_members_cons_post >> simp[]) >>
  simp[] >> conj_tac
  >- (rpt gen_tac >>
      qpat_assum `!D explicit. gas_origin_ptr_path retaint _ (s,G,tn) _ _`
        (qspecl_then [`D`,`explicit`] mp_tac) >>
      qpat_assum `!D explicit. gas_origin_ptr_path retaint _ (r,G1,tn1) _ _`
        (qspecl_then [`D`,`explicit`] mp_tac) >>
      qpat_assum `!D explicit. gas_origin_ptr_path retaint _ (t,G2,tn2) _ _`
        (qspecl_then [`D`,`explicit`] mp_tac) >>
      POP_ASSUM_LIST (K all_tac) >> metis_tac[gas_origin_ptr_path_append, APPEND_NIL]) >>
  `type_memory_size tv = type_memory_bytes ce ty /\ val_wf tv v` by
    (qhdtm_assum `abi_valid_allocated_entry`
       (strip_assume_tac o PURE_REWRITE_RULE [abi_valid_allocated_entry_def]) >>
     drule abi_decoder_coherent_header >> strip_tac >>
     fs[abi_decoder_header_def] >>
     qhdtm_assum `abi_valid_allocated_post`
       (strip_assume_tac o PURE_REWRITE_RULE [abi_valid_allocated_post_def]) >>
     drule_at (Pat `val_in_memory tv v _ _`) (cj 1 typed_value_in_memory_wf) >>
     disch_then MATCH_MP_TAC >>
     irule (cj 1 abi_to_vyper_well_typed) >>
     goal_assum (drule_at Any) >> goal_assum (drule_at Any)) >>
  qhdtm_assum `abi_valid_allocated_post`
    (strip_assume_tac o PURE_REWRITE_RULE [abi_valid_allocated_post_def]) >>
  qpat_assum `abi_valid_allocated_members_post tvs rest _ _ _ _ _ end_st en _ _ _ _ t u`
    (strip_assume_tac o PURE_REWRITE_RULE [abi_valid_allocated_members_post_def]) >>
  `alloca_inv t` by
    (qpat_assum `abi_malformed_resource_post _ _ _ _ _ _ _ _ r t`
       (mp_then Any irule abi_malformed_resource_post_alloca_inv)) >>
  `abi_malformed_destination func cenv es.scopes dstid (d+vo) (type_memory_size tv) t /\
   dstid NOTIN abi_malformed_scratch_sites end_st en func` by
    (qpat_assum `abi_valid_allocated_members_entry _ _ _ _ tys tvs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t`
       (mp_tac o PURE_REWRITE_RULE [abi_valid_allocated_members_entry_def]) >>
     simp[abi_malformed_entry_def] >> strip_tac >> simp[] >>
     irule abi_malformed_destination_subrange >>
     qexistsl_tac [`d`, `outsz`] >> simp[] >> fs[type_memory_size_def] >> decide_tac) >>
  conj_tac
  >- (rpt strip_tac >> once_rewrite_tac[val_in_memory_def] >>
      simp[] >> irule decoder_member_robust_head_frame >>
      `d + vo + type_memory_size tv = d + (vo + type_memory_bytes ce ty)` by decide_tac >>
      pop_assum SUBST1_TAC >> rpt (goal_assum (drule_at Any))) >>
  conj_tac
  >- (gen_tac >> disch_tac >>
      `abi_decoder_operand_live end_st.cs_next_var (Var x')` by
        (irule abi_decoder_operand_live_mono >> qexists_tac `st.cs_next_var` >> simp[]) >>
      qpat_assum `!q. abi_decoder_operand_live st.cs_next_var (Var q) ==> _ /\ _`
        (qspec_then `x'` mp_tac) >>
      qpat_assum `!q. abi_decoder_operand_live end_st.cs_next_var (Var q) ==> _`
        (qspec_then `x'` mp_tac) >> simp[]) >>
  qpat_assum `abi_malformed_resource_post _ _ _ _ _ _ _ _ r t`
    (strip_assume_tac o PURE_REWRITE_RULE [abi_malformed_resource_post_def]) >>
  qpat_assum `abi_malformed_resource_post _ _ _ _ _ _ _ _ t u`
    (strip_assume_tac o PURE_REWRITE_RULE [abi_malformed_resource_post_def]) >>
  `s.vs_alloca_next <= t.vs_alloca_next` by simp[] >>
  `!id b sz. FLOOKUP t.vs_allocas id = SOME (b,sz) ==>
     FLOOKUP s.vs_allocas id = SOME (b,sz) \/ s.vs_alloca_next <= b` by
    (qpat_assum `!id b sz. FLOOKUP t.vs_allocas id = _ ==>
        FLOOKUP r.vs_allocas id = _ \/ r.vs_alloca_next <= b` mp_tac >> gvs[]) >>
  `abi_malformed_scratch_sites middle end_st func SUBSET abi_malformed_scratch_sites st en func /\
   abi_malformed_scratch_sites end_st en func SUBSET abi_malformed_scratch_sites st en func` by
    (conj_tac >> irule abi_malformed_scratch_sites_nested >> decide_tac) >>
  qx_gen_tac `a` >>
  disch_then (CONJUNCTS_THEN2 (mk_asm "outside") assume_tac) >>
  `~abi_malformed_site_range (abi_malformed_scratch_sites middle end_st func) r t a 1` by
    (disch_tac >> qpat_x_assum `~abi_malformed_site_range _ s u a 1` mp_tac >>
     simp[] >>
     qpat_x_assum `abi_malformed_site_range _ r t a 1`
       (strip_assume_tac o PURE_REWRITE_RULE [abi_malformed_site_range_def]) >>
     rewrite_tac[abi_malformed_site_range_def]
     >- (disj1_tac >>
         rename1 `FLOOKUP r.vs_allocas childid = SOME (sitebase,sitesize)` >>
         qexistsl_tac [`childid`,`sitebase`,`sitesize`] >> gvs[SUBSET_DEF]) >>
     disj2_tac >> simp[] >> decide_tac) >>
  `~abi_malformed_site_range (abi_malformed_scratch_sites end_st en func) t u a 1` by
    (disch_tac >> drule_all abi_valid_allocated_site_sequence >> disch_tac >>
     qpat_x_assum `~abi_malformed_site_range _ s u a 1` mp_tac >> simp[] >>
     qpat_x_assum `abi_malformed_site_range _ s u a 1`
       (strip_assume_tac o PURE_REWRITE_RULE [abi_malformed_site_range_def]) >>
     rewrite_tac[abi_malformed_site_range_def]
     >- (disj1_tac >>
         rename1 `FLOOKUP s.vs_allocas childid = SOME (sitebase,sitesize)` >>
         qexistsl_tac [`childid`,`sitebase`,`sitesize`] >> gvs[SUBSET_DEF]) >>
     disj2_tac >> simp[]) >>
  qpat_assum `!a. _ ==> (a IN tn3.t_mem <=> a IN tn2.t_mem)` (qspec_then `a` mp_tac) >>
  qpat_assum `!a. _ ==> (a IN tn2.t_mem <=> a IN tn1.t_mem)` (qspec_then `a` mp_tac) >>
  asm_x "outside" mp_tac >> simp[type_memory_size_list_sum] >> decide_tac
QED

Theorem decoder_joint_members_cons[local]:
  (^decode_child_run) ty tv /\ (^decode_members_run) tys tvs ==> (^decode_members_run) (ty::tys) (tv::tvs)
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] decoder_joint_members_cons_mode)
QED

Theorem decoder_joint_members_fold_mode[local]:
  LIST_REL (^(Term.subst [``gas_origin_ptr_path F`` |-> ``gas_origin_ptr_path (retaint:bool)``] decode_child_run)) tys tvs ==> (^(Term.subst [``gas_origin_ptr_path F`` |-> ``gas_origin_ptr_path (retaint:bool)``] decode_members_run)) tys tvs
Proof
  BETA_TAC >> qid_spec_tac `tvs` >> Induct_on `tys` >-
    (simp_tac bool_ss [LIST_REL_NIL] >>
     ACCEPT_TAC (SIMP_RULE bool_ss [] (BETA_RULE decoder_joint_members_nil_mode))) >>
  pure_rewrite_tac [LIST_REL_CONS1, PULL_EXISTS] >> BETA_TAC >>
  rpt gen_tac >> disch_then strip_assume_tac >>
  qpat_x_assum `_ = _::_` SUBST_ALL_TAC >>
  match_mp_tac (BETA_RULE decoder_joint_members_cons_mode) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rename1 `LIST_REL _ tys tail` >>
  last_x_assum (qspec_then `tail` mp_tac) >> asm_rewrite_tac[]
QED

Theorem decoder_joint_members_fold[local]:
  LIST_REL (^decode_child_run) tys tvs ==> (^decode_members_run) tys tvs
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] decoder_joint_members_fold_mode)
QED

Theorem member_end_check_origin_mode[local]:
  compile_abi_decode_end_check (Var endpoint) (Var hi) sa = ((),sb) /\
  lookup_var endpoint s = SOME q /\ lookup_var hi s = SOME h /\
  FLOOKUP G endpoint = SOME (b,sz) /\
  abi_decode_end_operand G tn (Var endpoint) (Var hi) /\
  0 < sz /\ b <= w2n q /\ w2n q <= w2n h /\ w2n h <= b+sz /\
  op_taint tn (Var endpoint) = {} /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  fn_has_code sa sb func /\ ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\ allocas_from lo s ==>
  ?t H u. run_inst_seq (emitted_insts sa sb) s = OK t /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),H,u)) /\
    t = s with vs_vars := t.vs_vars /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP H x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x)) /\
    u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\
    u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm
Proof
  strip_tac >>
  drule_all abi_decode_end_check_pass_ptr >>
  disch_then (fn th => assume_tac th >>
    qspecl_then [`func`,`PG`,`ARB:dead`] (qx_choosel_then [`t`,`H`,`u`] strip_assume_tac) th) >>
  drule compile_abi_decode_end_check_fragment_shape >> strip_tac >>
  `isPREFIX sa.cs_current_insts sb.cs_current_insts` by fs[inst_extends_def] >>
  drule_all entry_straight_line_code_slice >> strip_tac >>
  `EVERY (\i. i.inst_opcode = GT \/ i.inst_opcode = ISZERO \/ i.inst_opcode = ASSERT)
     (emitted_insts sa sb)` by
    (qpat_x_assum `compile_abi_decode_end_check _ _ _ = _` mp_tac >>
     simp[compile_abi_decode_end_check_def, comp_bind_def, comp_ignore_bind_def,
          comp_return_def, emit_op_def, emit_void_def, fresh_var_def, fresh_id_def,
          emit_def, emitted_insts_def] >> strip_tac >> gvs[] >>
     pure_rewrite_tac[GSYM APPEND_ASSOC] >> simp[DROP_LENGTH_APPEND, mk_inst_def]) >>
  `run_inst_seq_mem_ok (emitted_insts sa sb) s` by
    (irule run_inst_seq_mem_ok_every >> fs[EVERY_MEM] >> rpt strip_tac >>
     first_x_assum drule >> strip_tac >> gvs[below_frontier_no_ranges, inst_dload_in_section_other]) >>
  qexistsl_tac [`t`,`H`,`u`] >> simp[] >> rpt gen_tac >>
  `inst_seq_ptr F D 0 ctx func PG G tn (emitted_insts sa sb) s H u` by
    (qpat_assum `!fn PG D. _` (qspecl_then [`func`,`PG`,`D`] strip_assume_tac) >>
     metis_tac[inst_seq_ptr_ghost_unique]) >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
          i.inst_opcode <> ALLOCA /\ i.inst_opcode <> GAS) (emitted_insts sa sb)` by
    (fs[EVERY_MEM] >> rpt strip_tac >>
     qpat_assum `!i. MEM i _ ==> i.inst_opcode = GT \/ _` drule >> simp[]) >>
  `(ctx_has_dalloca ctx ==> !pre i post v. emitted_insts sa sb = pre ++ i::post /\
      run_inst_seq pre s = OK v ==> unitTransformDefs$dalloca_no_wrap i v /\
      (LENGTH v.vs_call_ctx.cc_calldata < 2 ** 64 ==> memSafeRun$dalloca_size_bound i v))` by
    (rpt strip_tac >> `i.inst_opcode <> DALLOCA` suffices_by simp[] >>
     `MEM i (emitted_insts sa sb)` by fs[MEM_APPEND] >>
     qpat_assum `EVERY (\i. i.inst_opcode = GT \/ _) _`
       (qspec_then `i` mp_tac o REWRITE_RULE [EVERY_MEM]) >> simp[] >> strip_tac >> gvs[]) >>
  `inst_seq_ptr retaint D 0 ctx func PG G tn (emitted_insts sa sb) s H u` by
    (fs[EVERY_CONJ] >> simp[inst_seq_ptr_non_alloca]) >>
  `s.vs_inst_idx + LENGTH (emitted_insts sa sb) = LENGTH sb.cs_current_insts` by
    (fs[IS_PREFIX_APPEND] >> simp[emitted_insts_def, DROP_LENGTH_APPEND]) >>
  mp_tac (Q.INST [`code` |-> `emitted_insts sa sb`, `bb` |-> `bb`,
    `G'` |-> `H`, `tn'` |-> `u`] run_inst_seq_origin_ptr_lift) >>
  impl_tac >- (simp[IS_PREFIX_APPEND] >> rpt conj_tac >>
    first_assum (ACCEPT_TAC o SRULE [])) >>
  simp[]
QED

Theorem member_end_check_origin[local]:
  compile_abi_decode_end_check (Var endpoint) (Var hi) sa = ((),sb) /\
  lookup_var endpoint s = SOME q /\ lookup_var hi s = SOME h /\
  FLOOKUP G endpoint = SOME (b,sz) /\
  abi_decode_end_operand G tn (Var endpoint) (Var hi) /\
  0 < sz /\ b <= w2n q /\ w2n q <= w2n h /\ w2n h <= b+sz /\
  op_taint tn (Var endpoint) = {} /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  fn_has_code sa sb func /\ ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\ allocas_from lo s ==>
  ?t H u. run_inst_seq (emitted_insts sa sb) s = OK t /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),H,u)) /\
    t = s with vs_vars := t.vs_vars /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP H x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x)) /\
    u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\
    u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] member_end_check_origin_mode)
QED

Theorem allocated_complex_end_guard_origin_mode:
  abi_decode_complex_end_guard (Var source) (Var hi) n sa = ((),sb) /\
  fn_has_code sa sb func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  abi_decode_ptr_window G tn s source q (w2n h - w2n q) /\
  lookup_var hi s = SOME h /\ w2n q + n <= w2n h /\
  FLOOKUP G source = SOME (b,sz) /\ 0 < sz /\
  abi_decode_end_operand G tn (Var source) (Var hi) /\
  not_fresh_at sa source /\ not_fresh_at sa hi /\
  allocas_from lo s /\ run_inst_seq (emitted_insts sa sb) s = OK u ==>
  ?G' tn'.
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (u with vs_inst_idx := LENGTH sb.cs_current_insts),G',tn')) /\
    u = s with vs_vars := u.vs_vars /\
    (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\ allocas_from lo u
Proof
  simp[abi_decode_complex_end_guard_def, comp_bind_def] >>
  pairarg_tac >> strip_tac >> gvs[] >>
  rename1 `emit_op ADD [Var source; Lit (n2w n)] sa = (out,mid)` >>
  `lookup_var source s = SOME q /\ op_taint tn (Var source) = {} /\
    b <= w2n q /\ w2n h <= b+sz` by
    (gvs[abi_decode_ptr_window_def, ptr_covers_def] >> decide_tac) >>
  `eval_operand (Var source) s = SOME q` by simp[eval_operand_def] >>
  qabbrev_tac `r = update_var (STRING #"%" (toString sa.cs_next_var)) (q + n2w n) s` >>
  `run_inst_seq (emitted_insts sa mid) s = OK r` by
    (drule_all buffer_emit_add_run >> simp[Abbr `r`]) >>
  drule inst_extends_emit_op >> strip_tac >>
  drule emit_op_same_blocks >> strip_tac >>
  drule compile_abi_decode_end_check_fragment_shape >> strip_tac >>
  `cs_extends sa mid /\ cs_extends mid sb` by
    (conj_tac >> irule cs_extends_same_block >> fs[inst_extends_def, emit_op_same_blocks,
      same_blocks_def]) >>
  `fn_has_code sa mid func /\ fn_has_code mid sb func` by metis_tac[fn_has_code_split] >>
  drule_all allocated_member_add_origin_mode >>
  disch_then (qspecl_then [`retaint`,`PG`,`G`] (qx_choosel_then [`endpoint`,`G1`,`tn1`] strip_assume_tac)) >>
  drule emitted_insts_emit_op >> strip_tac >>
  `endpoint = STRING #"%" (toString sa.cs_next_var)` by fs[] >>
  qabbrev_tac `r' = r with vs_inst_idx := LENGTH mid.cs_current_insts` >>
  `q + n2w n = (n2w (w2n q+n) : bytes32)` by
    (CONV_TAC (LAND_CONV (LAND_CONV (ONCE_REWRITE_CONV [GSYM n2w_w2n]))) >>
     simp[word_add_n2w]) >>
  `lookup_var hi r = SOME h` by simp[] >>
  `lookup_var endpoint r' = SOME (n2w (w2n q+n)) /\ lookup_var hi r' = SOME h` by
    (conj_tac
     >- simp[Abbr `r'`, Abbr `r`, update_var_def, lookup_var_def, FLOOKUP_UPDATE] >>
     qpat_assum `lookup_var hi r = _` (fn th => simp[Abbr `r'`, lookup_var_def,
       REWRITE_RULE [lookup_var_def] th])) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp r'` by
    (simp[Abbr `r'`, allocas_below_fmp_updates] >>
     qpat_assum `r = s with vs_vars := _` (fn th => once_rewrite_tac[th]) >>
     simp[allocas_below_fmp_updates]) >>
  `w2n (n2w (w2n q+n) : bytes32) = w2n q+n` by
    (`w2n h < dimword (:256)` by simp[w2n_lt] >>
     `w2n q+n < dimword (:256)` by decide_tac >>
     simp[w2n_n2w, LESS_MOD]) >>
  `not_fresh_at mid hi` by
    (irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `sa` >> simp[]) >>
  `abi_decode_end_operand G1 tn1 (Var endpoint) (Var hi)` by
    (qpat_assum `!x. not_fresh_at sa x ==> _` (qspec_then `hi` strip_assume_tac) >>
     fs[abi_decode_end_operand_def, op_prov_def]) >>
  `b <= w2n (n2w (w2n q+n):bytes32) /\ w2n (n2w (w2n q+n):bytes32) <= w2n h` by
    simp[] >>
  `~r'.vs_halted /\ r'.vs_current_bb = mid.cs_current_bb /\
    r'.vs_inst_idx = LENGTH mid.cs_current_insts /\ allocas_from lo r'` by
    (simp[Abbr `r'`, allocas_from_def] >>
     qpat_assum `r = s with vs_vars := _` (fn th => once_rewrite_tac[th]) >>
     fs[allocas_from_def, emit_op_same_blocks, same_blocks_def]) >>
  `compile_abi_decode_end_check (Var endpoint) (Var hi) mid = ((),sb) /\
   FLOOKUP G1 endpoint = SOME (b,sz) /\ op_taint tn1 (Var endpoint) = {}` by gvs[] >>
  drule_all member_end_check_origin_mode >>
  disch_then (qspecl_then [`retaint`,`PG`] (qx_choosel_then [`t`,`H`,`tn2`] strip_assume_tac)) >>
  `r with vs_inst_idx := s.vs_inst_idx = r` by
    (qpat_assum `r = s with vs_vars := _` (fn th => once_rewrite_tac[th]) >> simp[]) >>
  `run_inst_seq (emitted_insts mid sb) r = OK (t with vs_inst_idx := s.vs_inst_idx)` by
    (`EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts mid sb)` by fs[EVERY_MEM] >>
     qpat_x_assum `s.vs_inst_idx = _` kall_tac >>
     mp_tac (Q.SPECL [`emitted_insts mid sb`,`r'`,`s.vs_inst_idx`] run_inst_seq_inst_idx) >>
     asm_simp_tac bool_ss [exec_result_map_def] >> simp[Abbr `r'`]) >>
  `u = t with vs_inst_idx := s.vs_inst_idx` by
    (drule_all (SIMP_RULE bool_ss [GSYM inst_extends_def] emitted_insts_append) >>
     disch_then (fn split =>
       qpat_x_assum `run_inst_seq (emitted_insts sa sb) s = OK u`
         (mp_tac o PURE_REWRITE_RULE [split])) >>
     qpat_assum `run_inst_seq (emitted_insts sa mid) s = OK r`
       (fn th => pure_once_rewrite_tac [MATCH_MP run_inst_seq_append th]) >>
     qpat_assum `run_inst_seq (emitted_insts mid sb) r = _` (fn th => pure_rewrite_tac [th]) >>
     simp[]) >>
  `t.vs_inst_idx = LENGTH mid.cs_current_insts` by
    (qpat_assum `t = r' with vs_vars := _` (fn th => once_rewrite_tac[th]) >> simp[Abbr `r'`]) >>
  `u = s with vs_vars := u.vs_vars` by
    (map_every (fn pat => qpat_assum pat (fn th => once_rewrite_tac[th]))
      [`u = t with vs_inst_idx := _`, `t = r' with vs_vars := _`] >>
     qunabbrev_tac `r'` >>
     qpat_x_assum `s.vs_inst_idx = _` kall_tac >>
     qpat_assum `r = s with vs_vars := _` (fn th => once_rewrite_tac[th]) >> simp[]) >>
  `allocas_from lo u` by
    (qpat_assum `u = s with vs_vars := _` (fn th => once_rewrite_tac [th]) >>
     qpat_x_assum `allocas_from lo s` mp_tac >> simp[allocas_from_def]) >>
  qexistsl_tac [`H`,`tn2`] >> simp[] >>
  conj_tac
  >- (rpt gen_tac >>
      `u with vs_inst_idx := LENGTH sb.cs_current_insts =
       t with vs_inst_idx := LENGTH sb.cs_current_insts` by simp[] >>
      pop_assum (fn th => once_rewrite_tac [th]) >>
      qpat_assum `!D explicit. gas_origin_ptr_path retaint _ (s,G,tn) _ _`
        (qspecl_then [`D`,`explicit`] mp_tac) >>
      qpat_assum `!D explicit. gas_origin_ptr_path retaint _ (r',G1,tn1) _ _`
        (qspecl_then [`D`,`explicit`] mp_tac) >>
      simp[Abbr `r'`] >>
      metis_tac[gas_origin_ptr_path_append, APPEND_NIL]) >>
  gen_tac >> disch_tac >>
  `not_fresh_at mid x` by
    (irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `sa` >> simp[]) >>
  qpat_x_assum `!x. not_fresh_at sa x ==> _` (qspec_then `x` mp_tac) >>
  qpat_x_assum `!x. not_fresh_at mid x ==> _` (qspec_then `x` mp_tac) >>
  simp[Abbr `r'`, lookup_var_def]
QED

Theorem allocated_complex_end_guard_origin:
  abi_decode_complex_end_guard (Var source) (Var hi) n sa = ((),sb) /\
  fn_has_code sa sb func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  abi_decode_ptr_window G tn s source q (w2n h - w2n q) /\
  lookup_var hi s = SOME h /\ w2n q + n <= w2n h /\
  FLOOKUP G source = SOME (b,sz) /\ 0 < sz /\
  abi_decode_end_operand G tn (Var source) (Var hi) /\
  not_fresh_at sa source /\ not_fresh_at sa hi /\
  allocas_from lo s /\ run_inst_seq (emitted_insts sa sb) s = OK u ==>
  ?G' tn'.
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (u with vs_inst_idx := LENGTH sb.cs_current_insts),G',tn')) /\
    u = s with vs_vars := u.vs_vars /\
    (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\ allocas_from lo u
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] allocated_complex_end_guard_origin_mode)
QED

(* The physical guard and the pointer path start with the same sequence run. *)
Theorem decoder_joint_complex_guard_mode:
  abi_decode_complex_end_guard (Var source) hi headsz st = ((),middle) /\
  fn_has_code st middle func /\ fn_inst_ids_distinct func /\
  abi_malformed_entry H ctx func cenv cx es st sites dstid live
    (Lit 0w) hi (Var source) (Var output) B L xs p d n s /\
  p + headsz <= L /\ middle.cs_next_var <= ceiling.cs_next_var /\
  fresh_vars_wrt ceiling s /\ ~s.vs_halted /\
  s.vs_current_bb = st.cs_current_bb /\ s.vs_inst_idx = LENGTH st.cs_current_insts /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  ptr_covers G tn output s n /\
  FLOOKUP G source = SOME (b,sz) /\ 0 < sz /\
  abi_decode_end_operand G tn (Var source) hi /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ alloca_history func s ==>
  ?r G' tn'. abi_decode_sim ctx func s r /\
    abi_malformed_resource_post ctx func cenv cx es st.cs_next_var sites dstid s r /\
    fresh_vars_wrt ceiling r /\ ~r.vs_halted /\
    r.vs_current_bb = middle.cs_current_bb /\ r.vs_inst_idx = LENGTH middle.cs_current_insts /\
    r.vs_memory = s.vs_memory /\ r.vs_allocas = s.vs_allocas /\
    r.vs_alloca_next = s.vs_alloca_next /\ r.vs_accounts = s.vs_accounts /\
    r.vs_transient = s.vs_transient /\ r.vs_call_ctx = s.vs_call_ctx /\
    r.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK r,G',tn')) /\
    abi_decode_ptr_window G' tn' r source (n2w (B+p)) (L-p) /\ ptr_covers G' tn' output r n /\
    abi_decode_end_operand G' tn' (Var source) hi /\
    FLOOKUP G' source = FLOOKUP G source /\
    (!x. abi_decoder_operand_live st.cs_next_var (Var x) ==>
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    alloca_history func r /\ allocas_from lo r /\ lo <= r.vs_alloca_next
Proof
  strip_tac >>
  qhdtm_assum `abi_malformed_entry`
    (map_every assume_tac o CONJUNCTS o PURE_REWRITE_RULE [abi_malformed_entry_def]) >>
  `?h. hi = Var h` by
    (Cases_on `hi` >> gvs[abi_decode_end_operand_def, op_prov_def]) >>
  gvs[] >>
  `B+L < dimword (:256) /\ B+p+headsz <= B+L /\
   abi_decoder_operand_live st.cs_next_var (Var source) /\
   abi_decoder_operand_live st.cs_next_var (Var h)` by
    (fs[abi_malformed_allocated_window_def] >> decide_tac) >>
  drule_all abi_decode_complex_end_guard_reentry >>
  disch_then (qx_choose_then `t` strip_assume_tac) >>
  drule abi_malformed_complex_end_guard_writes >> strip_tac >>
  `abi_malformed_resource_post ctx func cenv cx es st.cs_next_var sites dstid s t` by
    (first_assum (mp_then (Pat `stmt_state_rel _ _ _ _ _ _ _`) irule abi_malformed_read_sequence_resource) >>
     simp[] >> qexists_tac `emitted_insts st middle` >> simp[]) >>
  drule abi_decoder_complex_end_guard_code >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
     (emitted_insts st middle)` by fs[EVERY_MEM] >>
  drule_all abi_decoder_run_sequence_reach >>
  disch_then (qspec_then `ctx` (qx_choose_then `r` strip_assume_tac)) >>
  `alloca_inv s` by metis_tac[stmt_state_rel_local_ptrs_alloca] >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts st middle)` by fs[EVERY_MEM] >>
  drule_all entry_straight_line_alloca_history >> strip_tac >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by
    (qpat_assum `stmt_state_rel H ctx func cenv cx es s`
       (ACCEPT_TAC o MATCH_MP stmt_state_rel_allocas_below_fmp)) >>
  `w2n (n2w (B+L):bytes32) = B+L /\ w2n (n2w (B+p):bytes32) = B+p` by
    (simp[w2n_n2w, LESS_MOD] >> decide_tac) >>
  `abi_decode_ptr_window G tn s source (n2w (B+p))
    (w2n (n2w (B+L):bytes32) - w2n (n2w (B+p):bytes32)) /\
   lookup_var h s = SOME (n2w (B+L)) /\
   w2n (n2w (B+p):bytes32) + headsz <= w2n (n2w (B+L):bytes32) /\
   not_fresh_at st source /\ not_fresh_at st h` by
    fs[eval_operand_def, abi_decoder_operand_live_def, GSYM not_fresh_at_def,
       abi_decoder_older_vars_def] >>
  drule_all allocated_complex_end_guard_origin_mode >>
  disch_then (qspecl_then [`retaint`,`PG`] (qx_choose_then `G1` (qx_choose_then `tn1` strip_assume_tac))) >>
  qpat_x_assum `r = _` SUBST_ALL_TAC >>
  `t.vs_memory = s.vs_memory /\ t.vs_allocas = s.vs_allocas /\
   t.vs_alloca_next = s.vs_alloca_next /\ t.vs_accounts = s.vs_accounts /\
   t.vs_transient = s.vs_transient /\ t.vs_call_ctx = s.vs_call_ctx /\
   t.vs_immutables = s.vs_immutables /\ ~t.vs_halted` by
    (qpat_assum `t = s with vs_vars := t.vs_vars` (once_rewrite_tac o single) >> simp[]) >>
  `!x. abi_decoder_operand_live st.cs_next_var (Var x) ==>
       lookup_var x t = lookup_var x s /\ FLOOKUP G1 x = FLOOKUP G x /\
       op_taint tn1 (Var x) = op_taint tn (Var x)` by
    fs[abi_decoder_operand_live_def, abi_decoder_older_vars_def, GSYM not_fresh_at_def] >>
  `abi_decoder_operand_live st.cs_next_var (Var source) /\
   abi_decoder_operand_live st.cs_next_var (Var output)` by fs[] >>
  qexistsl_tac [`t with vs_inst_idx := LENGTH middle.cs_current_insts`,`G1`,`tn1`] >>
  fs[abi_malformed_resource_post_inst_idx, fresh_vars_wrt_def, allocas_from_def] >>
  conj_tac
  >- (irule abi_decode_ptr_window_frame >> qexistsl_tac [`G`,`s`,`tn`] >>
      fs[lookup_var_def]) >>
  conj_tac
  >- (irule ptr_covers_frame >> qexistsl_tac [`G`,`s`,`tn`] >> simp[]) >>
  fs[abi_decode_end_operand_def, op_prov_def, op_taint_def] >> metis_tac[]
QED

Theorem decoder_joint_complex_guard:
  abi_decode_complex_end_guard (Var source) hi headsz st = ((),middle) /\
  fn_has_code st middle func /\ fn_inst_ids_distinct func /\
  abi_malformed_entry H ctx func cenv cx es st sites dstid live
    (Lit 0w) hi (Var source) (Var output) B L xs p d n s /\
  p + headsz <= L /\ middle.cs_next_var <= ceiling.cs_next_var /\
  fresh_vars_wrt ceiling s /\ ~s.vs_halted /\
  s.vs_current_bb = st.cs_current_bb /\ s.vs_inst_idx = LENGTH st.cs_current_insts /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  ptr_covers G tn output s n /\
  FLOOKUP G source = SOME (b,sz) /\ 0 < sz /\
  abi_decode_end_operand G tn (Var source) hi /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ alloca_history func s ==>
  ?r G' tn'. abi_decode_sim ctx func s r /\
    abi_malformed_resource_post ctx func cenv cx es st.cs_next_var sites dstid s r /\
    fresh_vars_wrt ceiling r /\ ~r.vs_halted /\
    r.vs_current_bb = middle.cs_current_bb /\ r.vs_inst_idx = LENGTH middle.cs_current_insts /\
    r.vs_memory = s.vs_memory /\ r.vs_allocas = s.vs_allocas /\
    r.vs_alloca_next = s.vs_alloca_next /\ r.vs_accounts = s.vs_accounts /\
    r.vs_transient = s.vs_transient /\ r.vs_call_ctx = s.vs_call_ctx /\
    r.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK r,G',tn')) /\
    abi_decode_ptr_window G' tn' r source (n2w (B+p)) (L-p) /\ ptr_covers G' tn' output r n /\
    abi_decode_end_operand G' tn' (Var source) hi /\
    FLOOKUP G' source = FLOOKUP G source /\
    (!x. abi_decoder_operand_live st.cs_next_var (Var x) ==>
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    alloca_history func r /\ allocas_from lo r /\ lo <= r.vs_alloca_next
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] decoder_joint_complex_guard_mode)
QED

Theorem decoder_joint_complex_members_mode[local]:
  (^(Term.subst [``gas_origin_ptr_path F`` |-> ``gas_origin_ptr_path (retaint:bool)``] decode_members_run)) tys tvs /\
  compile_abi_decode_to_buf (Var output) (Var source) MLOAD (Lit 0w) hi
    (DecComplex dyn (abi_decoder_member_infos sf ce tys)) st = ((),en) /\
  fn_has_code st en func /\ fn_inst_ids_distinct func /\
  abi_malformed_entry H ctx func cenv cx es st
    (abi_malformed_scratch_sites st en func) dstid live
    (Lit 0w) hi (Var source) (Var output) B L xs p d (type_memory_size_list tvs) s /\
  LIST_REL (abi_decoder_coherent ce env sf) tys tvs /\ p <= L /\
  vyper_decode_valid_enc_tuple (MAP (vyper_to_abi_type env) tys) (DROP p xs) (DROP p xs) /\
  abi_to_vyper_list env tys
    (abi_decode_members (MAP (vyper_to_abi_type env) tys) (DROP p xs) (DROP p xs)) = SOME vs /\
  en.cs_next_var <= ceiling.cs_next_var /\ fresh_vars_wrt ceiling s /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\ s.vs_inst_idx = LENGTH st.cs_current_insts /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  ptr_covers G tn output s (type_memory_size_list tvs) /\
  FLOOKUP G source = SOME (b,sz) /\ 0 < sz /\
  abi_decode_end_operand G tn (Var source) hi /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ alloca_history func s ==>
  ?u G' tn'.
  abi_valid_allocated_members_post tvs vs ctx func cenv cx es st en ceiling dstid
    d (type_memory_size_list tvs) s u /\
  u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
  u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
  (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
    (s,G,tn) [] (OK u,G',tn')) /\
  ptr_covers G' tn' output u (type_memory_size_list tvs) /\
  abi_decode_ptr_window G' tn' u source (n2w (B+p)) (L-p) /\
  (!mem. mem_agree_outside tn'.t_mem u.vs_memory mem ==> tuple_in_memory vs tvs d mem) /\
  (!x. abi_decoder_operand_live st.cs_next_var (Var x) ==>
    FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
  tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
  (!a. ~(d <= a /\ a < d+type_memory_size_list tvs) /\
     ~abi_malformed_site_range (abi_malformed_scratch_sites st en func) s u a 1 ==>
     (a IN tn'.t_mem <=> a IN tn.t_mem)) /\
  alloca_history func u /\ allocas_from lo u /\ lo <= u.vs_alloca_next
Proof
  BETA_TAC >> disch_then (CONJUNCTS_THEN2 (mk_asm "members") strip_assume_tac) >>
  drule abi_decoder_complex_trace >> disch_then (qx_choose_then `middle` strip_assume_tac) >>
  `abi_decode_source_opcode MLOAD` by simp[abi_decode_source_opcode_def] >>
  drule_all abi_decoder_complex_code >> strip_tac >>
  qpat_x_assum `(if _ then _ else _) _ = _` (assume_tac o SIMP_RULE bool_ss []) >>
  drule abi_decoder_member_infos_layout >> strip_tac >>
  `LENGTH xs = L` by
    (fs[abi_malformed_entry_def, abi_malformed_allocated_window_def] >>
     qpat_x_assum `mem_bytes_at B L s.vs_memory = xs`
       (mp_tac o Q.AP_TERM `LENGTH`) >> simp[]) >>
  `p + SUM (MAP abi_member_head_size (MAP (vyper_to_abi_type env) tys)) <= L` by
    (drule abiValidMembersTheory.abi_valid_members_view >> simp[LENGTH_DROP] >> decide_tac) >>
  `p + FOLDR (\(_,asz,_) acc. asz + acc) 0 (abi_decoder_member_infos sf ce tys) <= L /\
   middle.cs_next_var <= ceiling.cs_next_var` by (simp[] >> decide_tac) >>
  drule_all decoder_joint_complex_guard_mode >>
  disch_then (qspecl_then [`retaint`,`PG`] (qx_choose_then `r` (qx_choose_then `G1`
    (qx_choose_then `tn1` strip_assume_tac)))) >>
  `abi_malformed_scratch_sites middle en func SUBSET abi_malformed_scratch_sites st en func` by
    (irule abi_malformed_scratch_sites_nested >> decide_tac) >>
  `local_ptrs_reserved cenv middle` by
    (irule local_ptrs_reserved_next_var >> qexists_tac `st` >> fs[abi_malformed_entry_def]) >>
  `abi_malformed_entry H ctx func cenv cx es middle
    (abi_malformed_scratch_sites middle en func) dstid live
    (Lit 0w) hi (Var source) (Var output) B L xs p d (type_memory_size_list tvs) r` by
    (drule_all abi_malformed_aggregate_reentry >> simp[]) >>
  `abi_valid_allocated_members_entry H ce env sf tys tvs vs ctx func cenv cx es
    middle en (Lit 0w) hi (Var source) (Var output) B L xs p d (type_memory_size_list tvs)
    0 0 dstid live ceiling r` by simp[abi_valid_allocated_members_entry_def] >>
  asm_x "members" drule >>
  disch_then (qspecl_then [`G1`,`tn1`,`PG`,`lo`] mp_tac) >> (impl_tac >- simp[]) >>
  disch_then (qx_choose_then `u` (qx_choose_then `G2` (qx_choose_then `tn2` strip_assume_tac))) >>
  rule_assum_tac (PURE_REWRITE_RULE [ADD_CLAUSES]) >>
  qexistsl_tac [`u`,`G2`,`tn2`] >>
  conj_tac >- (irule abi_valid_allocated_complex_members_post >>
               qexistsl_tac [`middle`,`r`] >> gvs[]) >>
  simp[] >> conj_tac
  >- (rpt gen_tac >> metis_tac[gas_origin_ptr_path_append, APPEND_NIL]) >>
  conj_tac
  >- (gen_tac >> disch_tac >>
      `abi_decoder_operand_live middle.cs_next_var (Var x)` by
        (irule abi_decoder_operand_live_mono >> qexists_tac `st.cs_next_var` >> simp[]) >>
      simp[]) >>
  qx_gen_tac `a` >> disch_then (CONJUNCTS_THEN2 (mk_asm "outside") assume_tac) >>
  `~abi_malformed_site_range (abi_malformed_scratch_sites middle en func) r u a 1` by
    (disch_tac >> qpat_x_assum `~abi_malformed_site_range _ s u a 1` mp_tac >> simp[] >>
     qpat_x_assum `abi_malformed_site_range _ r u a 1`
       (strip_assume_tac o PURE_REWRITE_RULE [abi_malformed_site_range_def]) >>
     rewrite_tac[abi_malformed_site_range_def]
     >- (disj1_tac >>
         rename1 `FLOOKUP r.vs_allocas childid = SOME (sitebase,sitesize)` >>
         qexistsl_tac [`childid`,`sitebase`,`sitesize`] >> gvs[SUBSET_DEF]) >>
     disj2_tac >> simp[]) >>
  qpat_assum `!a. _ ==> (a IN tn2.t_mem <=> a IN tn1.t_mem)` (qspec_then `a` mp_tac) >>
  asm_x "outside" mp_tac >> simp[]
QED

Theorem decoder_joint_complex_members[local]:
  (^decode_members_run) tys tvs /\
  compile_abi_decode_to_buf (Var output) (Var source) MLOAD (Lit 0w) hi
    (DecComplex dyn (abi_decoder_member_infos sf ce tys)) st = ((),en) /\
  fn_has_code st en func /\ fn_inst_ids_distinct func /\
  abi_malformed_entry H ctx func cenv cx es st
    (abi_malformed_scratch_sites st en func) dstid live
    (Lit 0w) hi (Var source) (Var output) B L xs p d (type_memory_size_list tvs) s /\
  LIST_REL (abi_decoder_coherent ce env sf) tys tvs /\ p <= L /\
  vyper_decode_valid_enc_tuple (MAP (vyper_to_abi_type env) tys) (DROP p xs) (DROP p xs) /\
  abi_to_vyper_list env tys
    (abi_decode_members (MAP (vyper_to_abi_type env) tys) (DROP p xs) (DROP p xs)) = SOME vs /\
  en.cs_next_var <= ceiling.cs_next_var /\ fresh_vars_wrt ceiling s /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\ s.vs_inst_idx = LENGTH st.cs_current_insts /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  ptr_covers G tn output s (type_memory_size_list tvs) /\
  FLOOKUP G source = SOME (b,sz) /\ 0 < sz /\
  abi_decode_end_operand G tn (Var source) hi /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ alloca_history func s ==>
  ?u G' tn'.
  abi_valid_allocated_members_post tvs vs ctx func cenv cx es st en ceiling dstid
    d (type_memory_size_list tvs) s u /\
  u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
  u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
  (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
    (s,G,tn) [] (OK u,G',tn')) /\
  ptr_covers G' tn' output u (type_memory_size_list tvs) /\
  abi_decode_ptr_window G' tn' u source (n2w (B+p)) (L-p) /\
  (!mem. mem_agree_outside tn'.t_mem u.vs_memory mem ==> tuple_in_memory vs tvs d mem) /\
  (!x. abi_decoder_operand_live st.cs_next_var (Var x) ==>
    FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
  tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
  (!a. ~(d <= a /\ a < d+type_memory_size_list tvs) /\
     ~abi_malformed_site_range (abi_malformed_scratch_sites st en func) s u a 1 ==>
     (a IN tn'.t_mem <=> a IN tn.t_mem)) /\
  alloca_history func u /\ allocas_from lo u /\ lo <= u.vs_alloca_next
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] decoder_joint_complex_members_mode)
QED

Theorem abi_valid_allocated_joint_tuple_mode:
  LIST_REL (abi_decoder_coherent ce env sf) tys tvs /\
  LIST_REL (^(Term.subst [``gas_origin_ptr_path F`` |-> ``gas_origin_ptr_path (retaint:bool)``] decode_child_run)) tys tvs ==> (^(Term.subst [``gas_origin_ptr_path F`` |-> ``gas_origin_ptr_path (retaint:bool)``] decode_child_run)) (TupleT tys) (TupleTV tvs)
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac
    (mk_asm "members" o MP decoder_joint_members_fold_mode)) >>
  BETA_TAC >> rpt gen_tac >> disch_tac >> rpt gen_tac >> strip_tac >>
  qhdtm_assum `abi_valid_allocated_entry`
    (map_every assume_tac o CONJUNCTS o PURE_REWRITE_RULE [abi_valid_allocated_entry_def]) >>
  drule abi_decoder_coherent_header >> strip_tac >>
  `type_memory_bytes ce (TupleT tys) = type_memory_size_list tvs` by
    fs[abi_decoder_header_def, type_memory_size_def] >>
  `vyper_decode_valid_enc_tuple (MAP (vyper_to_abi_type env) tys)
     (DROP p xs) (DROP p xs)` by
    (fs[vyper_to_abi_type_def, vyper_to_abi_types_MAP] >>
     gvs[Once vyper_decode_valid_enc_def]) >>
  `dec (vyper_to_abi_type env (TupleT tys)) (DROP p xs) =
     ListV (abi_decode_members (MAP (vyper_to_abi_type env) tys) (DROP p xs) (DROP p xs))` by
    simp[vyper_to_abi_type_def, vyper_to_abi_types_MAP, Once dec_def, abi_decode_members_value] >>
  `?vs. v = ArrayV (TupleV vs) /\ abi_to_vyper_list env tys
      (abi_decode_members (MAP (vyper_to_abi_type env) tys) (DROP p xs) (DROP p xs)) = SOME vs` by
    (fs[Once abi_to_vyper_def, AllCaseEqs()] >> metis_tac[]) >>
  qpat_x_assum `v = ArrayV (TupleV vs)` SUBST_ALL_TAC >>
  `compile_abi_decode_to_buf (Var output) (Var source) MLOAD (Lit 0w) hi
     (DecComplex (EXISTS (is_abi_dynamic ce.ce_struct_fields) tys)
       (abi_decoder_member_infos sf ce tys)) st = ((),en)` by
    fs[abi_decoder_tuple_infos] >>
  qpat_assum `type_memory_bytes ce (TupleT tys) = _`
    (fn th => rewrite_tac[th] >> rule_assum_tac (PURE_REWRITE_RULE [th])) >>
  asm_x "members" (assume_tac o BETA_RULE) >>
  `p <= L` by fs[abi_malformed_entry_def] >>
  drule_all (BETA_RULE decoder_joint_complex_members_mode) >>
  disch_then (qspec_then `PG`
    (qx_choose_then `u` (qx_choose_then `G'` (qx_choose_then `tn'` strip_assume_tac)))) >>
  qexistsl_tac [`u`,`G'`,`tn'`] >>
  fs[abi_valid_allocated_post_def, abi_valid_allocated_members_post_def, val_in_memory_def] >>
  first_assum ACCEPT_TAC
QED

Theorem abi_valid_allocated_joint_tuple:
  LIST_REL (abi_decoder_coherent ce env sf) tys tvs /\
  LIST_REL (^decode_child_run) tys tvs ==> (^decode_child_run) (TupleT tys) (TupleTV tvs)
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] abi_valid_allocated_joint_tuple_mode)
QED

Theorem abi_valid_allocated_joint_fixed_array_mode:
  abi_decoder_coherent ce env sf ty tv /\ (^(Term.subst [``gas_origin_ptr_path F`` |-> ``gas_origin_ptr_path (retaint:bool)``] decode_child_run)) ty tv ==>
  (^(Term.subst [``gas_origin_ptr_path F`` |-> ``gas_origin_ptr_path (retaint:bool)``] decode_child_run)) (ArrayT ty (Fixed n)) (ArrayTV tv (Fixed n))
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac (mk_asm "child")) >>
  `LIST_REL (^(Term.subst [``gas_origin_ptr_path F`` |-> ``gas_origin_ptr_path (retaint:bool)``] decode_child_run)) (REPLICATE n ty) (REPLICATE n tv)` by
    (simp[LIST_REL_REPLICATE_same] >> strip_tac >>
     asm "child" (ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o BETA_RULE)) >>
  asm_x "child" kall_tac >>
  qpat_x_assum `LIST_REL _ (REPLICATE n ty) (REPLICATE n tv)`
    (mk_asm "members" o MP (Q.INST [`tys` |-> `REPLICATE n ty`,
      `tvs` |-> `REPLICATE n tv`] decoder_joint_members_fold_mode)) >>
  `LIST_REL (abi_decoder_coherent ce env sf) (REPLICATE n ty) (REPLICATE n tv)` by
    simp[LIST_REL_REPLICATE_same] >>
  BETA_TAC >> rpt gen_tac >> disch_tac >> rpt gen_tac >> strip_tac >>
  qhdtm_assum `abi_valid_allocated_entry`
    (map_every assume_tac o CONJUNCTS o PURE_REWRITE_RULE [abi_valid_allocated_entry_def]) >>
  `evaluate_type env ty = SOME tv` by
    (rev_drule abi_decoder_coherent_header >> simp[abi_decoder_header_def]) >>
  `type_memory_bytes ce (ArrayT ty (Fixed n)) = type_memory_size_list (REPLICATE n tv)` by
    (drule_at Any abi_decoder_coherent_header >>
     simp[abi_decoder_header_def, type_memory_size_def, type_memory_size_list_replicate]) >>
  `vyper_decode_valid_enc_tuple (MAP (vyper_to_abi_type env) (REPLICATE n ty))
     (DROP p xs) (DROP p xs)` by
    (fs[vyper_to_abi_type_def, Once vyper_decode_valid_enc_def] >>
     simp[map_replicate, vyper_decode_valid_enc_tuple_REPLICATE]) >>
  `dec (vyper_to_abi_type env (ArrayT ty (Fixed n))) (DROP p xs) = ListV
     (abi_decode_members (MAP (vyper_to_abi_type env) (REPLICATE n ty)) (DROP p xs) (DROP p xs))` by
    simp[vyper_to_abi_type_def, Once dec_def, abi_decode_array_members,
         map_replicate, abi_decode_members_value] >>
  qpat_assum `dec (vyper_to_abi_type env (ArrayT ty (Fixed n))) _ = _`
    (fn th => RULE_ASSUM_TAC (PURE_REWRITE_RULE [th])) >>
  `LENGTH (abi_decode_members (MAP (vyper_to_abi_type env) (REPLICATE n ty))
     (DROP p xs) (DROP p xs)) = n` by
    (drule abi_valid_members_view >> strip_tac >>
     drule has_types_length >> simp[]) >>
  `?vs. abi_to_vyper_list env (REPLICATE n ty)
     (abi_decode_members (MAP (vyper_to_abi_type env) (REPLICATE n ty)) (DROP p xs) (DROP p xs)) = SOME vs /\
     v = ArrayV (SArrayV (enumerate_static_array (default_value tv) 0 vs))` by
    (fs[Once abi_to_vyper_def, make_array_value_def, AllCaseEqs()] >> metis_tac[]) >>
  `LENGTH vs = n` by (drule abi_to_vyper_list_lengths >> simp[]) >>
  qpat_x_assum `v = ArrayV _` SUBST_ALL_TAC >>
  `compile_abi_decode_to_buf (Var output) (Var source) MLOAD (Lit 0w) hi
     (DecComplex (is_abi_dynamic ce.ce_struct_fields ty)
       (abi_decoder_member_infos sf ce (REPLICATE n ty))) st = ((),en)` by
    fs[abi_decoder_fixed_array_infos] >>
  qpat_assum `type_memory_bytes ce (ArrayT ty (Fixed n)) = _`
    (fn th => rewrite_tac[th] >> rule_assum_tac (PURE_REWRITE_RULE [th])) >>
  asm_x "members" (assume_tac o BETA_RULE) >>
  `p <= L` by fs[abi_malformed_entry_def] >>
  drule_all (BETA_RULE decoder_joint_complex_members_mode) >>
  disch_then (qspec_then `PG`
    (qx_choose_then `u` (qx_choose_then `G'` (qx_choose_then `tn'` strip_assume_tac)))) >>
  `!mem. mem_agree_outside tn'.t_mem u.vs_memory mem ==>
     val_in_memory (ArrayTV tv (Fixed n))
       (ArrayV (SArrayV (enumerate_static_array (default_value tv) 0 vs))) d mem` by
    (rpt strip_tac >> irule abi_decoder_fixed_array_memory >> simp[]) >>
  `val_in_memory (ArrayTV tv (Fixed n))
     (ArrayV (SArrayV (enumerate_static_array (default_value tv) 0 vs))) d u.vs_memory` by
    (irule abi_decoder_fixed_array_memory >> fs[abi_valid_allocated_members_post_def]) >>
  qexistsl_tac [`u`,`G'`,`tn'`] >>
  fs[abi_valid_allocated_post_def, abi_valid_allocated_members_post_def] >>
  first_assum ACCEPT_TAC
QED

Theorem abi_valid_allocated_joint_fixed_array:
  abi_decoder_coherent ce env sf ty tv /\ (^decode_child_run) ty tv ==>
  (^decode_child_run) (ArrayT ty (Fixed n)) (ArrayTV tv (Fixed n))
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] abi_valid_allocated_joint_fixed_array_mode)
QED

Theorem abi_valid_allocated_joint_struct_mode:
  FLOOKUP env nsid = SOME (StructArgs args) /\
  FLOOKUP sf (nsid_to_string nsid) = SOME fields /\
  MAP (\(name,ty,sz). (name,ty)) fields = args /\
  LIST_REL (abi_decoder_coherent ce (env \\ nsid) (sf \\ nsid_to_string nsid))
    (MAP SND args) tvs /\
  LIST_REL (^(decode_child_run |> Term.subst [``gas_origin_ptr_path F`` |-> ``gas_origin_ptr_path (retaint:bool)``] |> subst [``env:nsid |-> type_args`` |-> ``(env:nsid |-> type_args) \\ nsid``,
    ``sf:string |-> (string # vyperAST$type # num) list`` |->
      ``(sf:string |-> (string # vyperAST$type # num) list) \\ nsid_to_string nsid``]))
    (MAP SND args) tvs ==>
  (^(Term.subst [``gas_origin_ptr_path F`` |-> ``gas_origin_ptr_path (retaint:bool)``] decode_child_run)) (StructT nsid) (StructTV (ZIP (MAP FST args,tvs)))
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
      (CONJUNCTS_THEN2 assume_tac
        (mk_asm "members" o MP (Q.INST
          [`env` |-> `env \\ nsid`, `sf` |-> `sf \\ nsid_to_string nsid`,
           `tys` |-> `MAP SND (args:(string # vyperAST$type) list)`] decoder_joint_members_fold_mode)))))) >>
  `LENGTH (MAP FST args) = LENGTH tvs` by
    (drule LIST_REL_LENGTH >> simp[]) >>
  `MAP (FST o SND) fields = MAP SND args` by
    (qpat_assum `MAP _ fields = args` (SUBST1_TAC o SYM) >>
     simp[MAP_MAP_o, combinTheory.o_DEF] >>
     irule MAP_CONG >> simp[pairTheory.FORALL_PROD]) >>
  BETA_TAC >> rpt gen_tac >> disch_tac >> rpt gen_tac >> strip_tac >>
  qhdtm_assum `abi_valid_allocated_entry`
    (map_every assume_tac o CONJUNCTS o PURE_REWRITE_RULE [abi_valid_allocated_entry_def]) >>
  drule abi_decoder_coherent_header >> strip_tac >>
  `type_memory_bytes ce (StructT nsid) = type_memory_size_list tvs` by
    (`type_memory_size_fields (ZIP (MAP FST args,tvs)) = type_memory_size_list tvs` by
       (irule type_memory_size_fields_zip >> simp[]) >>
     fs[abi_decoder_header_def, type_memory_size_def]) >>
  `vyper_decode_valid_enc_tuple (MAP (vyper_to_abi_type (env \\ nsid)) (MAP SND args))
     (DROP p xs) (DROP p xs)` by
    (fs[vyper_to_abi_type_def, vyper_to_abi_types_MAP] >>
     gvs[Once vyper_decode_valid_enc_def]) >>
  `dec (vyper_to_abi_type env (StructT nsid)) (DROP p xs) = ListV
     (abi_decode_members (MAP (vyper_to_abi_type (env \\ nsid)) (MAP SND args)) (DROP p xs) (DROP p xs))` by
    simp[vyper_to_abi_type_def, vyper_to_abi_types_MAP, Once dec_def, abi_decode_members_value] >>
  qpat_assum `dec (vyper_to_abi_type env (StructT nsid)) _ = _`
    (fn th => RULE_ASSUM_TAC (PURE_REWRITE_RULE [th])) >>
  drule abi_decoder_struct_values >> strip_tac >>
  qpat_x_assum `v = StructV _` SUBST_ALL_TAC >>
  drule_all abi_decoder_struct_conversion >> strip_tac >>
  `compile_abi_decode_to_buf (Var output) (Var source) MLOAD (Lit 0w) hi
     (DecComplex (EXISTS (is_abi_dynamic ce.ce_struct_fields) (MAP SND args))
       (abi_decoder_member_infos (sf \\ nsid_to_string nsid) ce (MAP SND args))) st = ((),en)` by
    (drule abi_decoder_struct_infos >> disch_then (qspec_then `ce` mp_tac) >>
     simp[] >> strip_tac >> gvs[]) >>
  qpat_assum `type_memory_bytes ce (StructT nsid) = _`
    (fn th => rewrite_tac[th] >> rule_assum_tac (PURE_REWRITE_RULE [th])) >>
  asm_x "members" (assume_tac o BETA_RULE) >>
  `p <= L` by fs[abi_malformed_entry_def] >>
  drule_all (BETA_RULE decoder_joint_complex_members_mode) >>
  disch_then (qspec_then `PG`
    (qx_choose_then `u` (qx_choose_then `G'` (qx_choose_then `tn'` strip_assume_tac)))) >>
  qexistsl_tac [`u`,`G'`,`tn'`] >>
  fs[abi_valid_allocated_post_def, abi_valid_allocated_members_post_def,
     val_in_memory_def, fields_in_memory_tuple, MAP_ZIP] >> first_assum ACCEPT_TAC
QED

Theorem abi_valid_allocated_joint_struct:
  FLOOKUP env nsid = SOME (StructArgs args) /\
  FLOOKUP sf (nsid_to_string nsid) = SOME fields /\
  MAP (\(name,ty,sz). (name,ty)) fields = args /\
  LIST_REL (abi_decoder_coherent ce (env \\ nsid) (sf \\ nsid_to_string nsid))
    (MAP SND args) tvs /\
  LIST_REL (^(decode_child_run |> subst [``env:nsid |-> type_args`` |-> ``(env:nsid |-> type_args) \\ nsid``,
    ``sf:string |-> (string # vyperAST$type # num) list`` |->
      ``(sf:string |-> (string # vyperAST$type # num) list) \\ nsid_to_string nsid``]))
    (MAP SND args) tvs ==>
  (^decode_child_run) (StructT nsid) (StructTV (ZIP (MAP FST args,tvs)))
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] abi_valid_allocated_joint_struct_mode)
QED
