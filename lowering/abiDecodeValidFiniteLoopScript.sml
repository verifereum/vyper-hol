(* Joint execution cuts for the nonbulk dynamic-array decoder. *)
Theory abiDecodeValidFiniteLoop
Ancestors vyperTypeBuiltins[qualified] valueInfMemory abiDecoderLoopEmit[qualified,ignore_grammar] pair[qualified,ignore_grammar] abiEncoderWindowJointLeaves[qualified,ignore_grammar] abiDecodePtrMemberFrame[qualified] bodyPtrDefs[qualified,ignore_grammar] ghostPcTransportPtr[qualified,ignore_grammar]
  abiEncoderWindowJointPhases fragGasOriginPtr
  fragGasOrigin venomState venomInst venomMemDefs emitHelperProps
  abiMalformedRecursiveInterface stateRelProj allocaSiteResource allocaHistory
  ptrDiscipline finite_map pred_set words list abiCallerAllocation decoderGhostFramePtr
  decoderNavigationPtr decoderSetupStepPtr instMemFrontier wordLoadStorePtr
  venomExecSemantics memSafeRun ptrSafetyTransport bodyPtrBopScalarStep typedCopyPtr
  unitTransformDefs contextCodegenRel codegenRel abiDecoderExecution
  fragGasOriginPtrLoop abiValidAllocatedArrayInit abiValidAllocatedArrayPrefix
  abiMalformedTraversal abiMalformedNavigation abiDecoderArrayBackedge
  abiDecoderContract abiValidAllocatedContract normalizationPrefixPtr
  decoderArraySetupPtr abiDecoderDynamicLoopSetup abiDecoderStaticLoopSetup
  exprLoweringProps fragExec emitHelper compileEnv abiDecoderReentry
  bodyPtrBopScalarSeq[qualified,ignore_grammar]
  bodyPtrBopScalarOutcome[qualified,ignore_grammar]
  bodyFullBopWordSuccess[qualified,ignore_grammar]
  loweringStateRelDefs instIdxIndep calldataDynOwned exprSimAbiDecodeArrayRuntimeSetup
  entryDecoderHistoryFrame[qualified,ignore_grammar]
  abiValidAllocatedArrayLoop abiValidAllocatedArraySource abiValidAggregateHeads
  vyperTypeABI abiDecoderCoherence vyperTyping valueEncodingTyping
  abiDecoderSequenceReach abiMalformedMemberSetup
  abiDecoderOffset abiDecoderDynamic abiDecoderOffsetHead abiDecodeRanges arithmetic
  rich_list[qualified,ignore_grammar]
  bodyMemBopRestWordPath[qualified,ignore_grammar]
  bodyFullHashKeccakFixed[qualified]
  abiDecodeRejectIndexedPass abiDecodeRejectIndexedReads abiMalformedEntryProps
  fragGasOriginPtrExec abiDecoderLoop abiMalformedBulkConstructor bodyFullPathHistory abiMalformedSiteFrame

Theorem finite_array_empty_edge_explicit_mode[local]:
  gas_origin_ptr_edge retaint (D,lo,explicit,ctx,func,PG) st [] out ==>
  gas_origin_ptr_edge retaint (D,lo,explicit',ctx,func,PG) st [] out
Proof
  PairCases_on `st` >> PairCases_on `out` >>
  simp[gas_origin_ptr_edge_def, gas_origin_edge_def] >> metis_tac[]
QED

Theorem finite_array_empty_edge_explicit[local]:
  gas_origin_ptr_edge F (D,lo,explicit,ctx,func,PG) st [] out ==>
  gas_origin_ptr_edge F (D,lo,explicit',ctx,func,PG) st [] out
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] finite_array_empty_edge_explicit_mode)
QED

(* An empty list of marks means no events, not merely all-false marks. *)
Theorem finite_array_empty_path_explicit_mode:
  gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) st [] out ==>
  gas_origin_ptr_path retaint (D,lo,explicit',ctx,func,PG) st [] out
Proof
  qsuff_tac `!cx st marks out. gas_origin_ptr_path retaint cx st marks out ==>
    !D lo explicit ctx func PG explicit'.
      cx = (D,lo,explicit,ctx,func,PG) /\ marks = [] ==>
      gas_origin_ptr_path retaint (D,lo,explicit',ctx,func,PG) st [] out`
  >- metis_tac[] >>
  ho_match_mp_tac gas_origin_ptr_path_ind >> rpt conj_tac >>
  rpt strip_tac >> gvs[]
  >- simp[gas_origin_ptr_path_rules]
  >- (once_rewrite_tac[GSYM (Q.SPEC `[]` APPEND_NIL)] >>
      irule (cj 2 gas_origin_ptr_path_rules) >>
      metis_tac[finite_array_empty_edge_explicit_mode])
  >- (irule (cj 3 gas_origin_ptr_path_rules) >>
      metis_tac[finite_array_empty_edge_explicit_mode]) >>
  irule (cj 4 gas_origin_ptr_path_rules) >>
  simp[] >> metis_tac[]
QED

Theorem finite_array_empty_path_explicit:
  gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) st [] out ==>
  gas_origin_ptr_path F (D,lo,explicit',ctx,func,PG) st [] out
Proof
  ACCEPT_TAC (REWRITE_RULE []
    (Q.INST [`retaint` |-> `F`] finite_array_empty_path_explicit_mode))
QED

(* The backedge changes one variable and one counter word. Keep the
   original encoder supplier's exact ghost update, and frame the source. *)
Theorem finite_array_backedge_window_mode:
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  bb.bb_instructions = prefix ++ abi_decode_backedge_insts id iv nv (Var ip) hdr /\
  lookup_block hdr func.fn_blocks = SOME hdr_bb /\
  phi_prefix_length hdr_bb.bb_instructions = 0 /\
  s.vs_inst_idx = LENGTH prefix /\ ~s.vs_halted /\
  eval_operand (Var iv) s = SOME (n2w k) /\
  eval_operand (Var ip) s = SOME (n2w slot) /\
  k < nitems /\ nitems < dimword (:256) /\
  ip <> nv /\ ptr_covers G tn ip s 32 /\
  slot+32 <= s.vs_alloca_next /\
  op_prov G (Var iv) = NONE /\ op_taint tn (Var iv) = {} /\
  alloca_inv s /\ alloca_room ctx func s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\
  abi_decode_ptr_window G tn s p b n /\ p <> nv /\
  (w2n b+n <= slot \/ slot+32 <= w2n b) /\
  t = jump_to hdr (mstore slot (n2w (SUC k))
    (update_var nv (n2w (SUC k)) s)) ==>
  ?G' tn'.
    abi_encode_exec_frame func s t /\
    abi_decode_ptr_window G' tn' t p b n /\
    allocas_from lo t /\ lo <= t.vs_alloca_next /\
    (!x. x <> nv ==>
      lookup_var x t = lookup_var x s /\ FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x)) /\
    FLOOKUP G' nv = NONE /\ op_taint tn' (Var nv) = {} /\
    (!i. i < slot \/ slot+32 <= i ==> (i IN tn'.t_mem <=> i IN tn.t_mem)) /\
    (!i. slot <= i /\ i < slot+32 ==> i NOTIN tn'.t_mem) /\
    tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\
    tn'.t_imm = tn.t_imm /\
    !D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,G',tn')
Proof
  strip_tac >>
  drule_all_then (qx_choosel_then [`G1`,`tn1`] strip_assume_tac o SPEC_ALL)
    (Q.INST [`explicit` |-> `{}`] window_array_backedge_joint_mode) >>
  `!x. x <> nv ==> lookup_var x t = lookup_var x s` by
    (qpat_assum `t = jump_to _ _` (rewrite_tac o single) >>
     simp[jump_to_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE]) >>
  `!i. i < slot \/ slot+32 <= i ==> (i IN tn1.t_mem <=> i IN tn.t_mem)` by
    (rpt strip_tac >> simp[IN_DIFF]) >>
  `abi_decode_ptr_window G1 tn1 t p b n` by
    (irule abiDecodePtrMemberFrameTheory.abi_decode_ptr_window_frame >>
     qexistsl [`G`,`s`,`tn`] >> simp[] >>
     rpt strip_tac >>
     qpat_assum `!i. i < slot \/ _ ==> _` irule >> decide_tac) >>
  `!i. slot <= i /\ i < slot+32 ==> i NOTIN tn1.t_mem` by
    (rpt gen_tac >> disch_tac >> gs[IN_DIFF]) >>
  qexistsl [`G1`,`tn1`] >> simp[] >>
  rpt gen_tac >> irule finite_array_empty_path_explicit_mode >>
  qexists_tac `{}` >>
  qpat_assum `!D. gas_origin_ptr_path retaint _ _ _ _`
    (qspec_then `D` mp_tac) >> gvs[]
QED

Theorem finite_array_backedge_window:
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  bb.bb_instructions = prefix ++ abi_decode_backedge_insts id iv nv (Var ip) hdr /\
  lookup_block hdr func.fn_blocks = SOME hdr_bb /\
  phi_prefix_length hdr_bb.bb_instructions = 0 /\
  s.vs_inst_idx = LENGTH prefix /\ ~s.vs_halted /\
  eval_operand (Var iv) s = SOME (n2w k) /\
  eval_operand (Var ip) s = SOME (n2w slot) /\
  k < nitems /\ nitems < dimword (:256) /\
  ip <> nv /\ ptr_covers G tn ip s 32 /\
  slot+32 <= s.vs_alloca_next /\
  op_prov G (Var iv) = NONE /\ op_taint tn (Var iv) = {} /\
  alloca_inv s /\ alloca_room ctx func s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\
  abi_decode_ptr_window G tn s p b n /\ p <> nv /\
  (w2n b+n <= slot \/ slot+32 <= w2n b) /\
  t = jump_to hdr (mstore slot (n2w (SUC k))
    (update_var nv (n2w (SUC k)) s)) ==>
  ?G' tn'.
    abi_encode_exec_frame func s t /\
    abi_decode_ptr_window G' tn' t p b n /\
    allocas_from lo t /\ lo <= t.vs_alloca_next /\
    (!x. x <> nv ==>
      lookup_var x t = lookup_var x s /\ FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x)) /\
    FLOOKUP G' nv = NONE /\ op_taint tn' (Var nv) = {} /\
    (!i. i < slot \/ slot+32 <= i ==> (i IN tn'.t_mem <=> i IN tn.t_mem)) /\
    (!i. slot <= i /\ i < slot+32 ==> i NOTIN tn'.t_mem) /\
    tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\
    tn'.t_imm = tn.t_imm /\
    !D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,G',tn')
Proof
  ACCEPT_TAC (REWRITE_RULE []
    (Q.INST [`retaint` |-> `F`] finite_array_backedge_window_mode))
QED

Theorem finite_array_child_backedge_at_mode[local]:
  lookup_block u.vs_current_bb func.fn_blocks = SOME bb /\
  bb.bb_instructions = prefix ++ abi_decode_backedge_insts id iv nv (Var ip) hdr /\
  lookup_block hdr func.fn_blocks = SOME hdr_bb /\
  phi_prefix_length hdr_bb.bb_instructions = 0 /\
  u.vs_inst_idx = LENGTH prefix /\ ~u.vs_halted /\
  abi_malformed_resource_post ctx func cenv cx es next sites dstid b u /\
  abi_decoder_operand_live next (Var iv) /\
  abi_decoder_operand_live next (Var ip) /\
  eval_operand (Var iv) b = SOME (n2w k) /\
  eval_operand (Var ip) b = SOME (n2w slot) /\
  FLOOKUP b.vs_allocas counter = SOME (slot,32) /\
  FLOOKUP b.vs_allocas live = SOME (B,cap) /\ live <> counter /\
  p <= L /\ L <= cap /\ B+L < dimword (:256) /\
  k < nitems /\ nitems < dimword (:256) /\
  ip <> nv /\ source <> nv /\ output <> nv /\
  ptr_covers G tn ip u 32 /\ ptr_covers G tn output u outsz /\
  op_prov G (Var iv) = NONE /\ op_taint tn (Var iv) = {} /\
  allocas_from lo u /\ lo <= u.vs_alloca_next /\
  alloca_history func u /\ abi_decode_ptr_window G tn u source (n2w (B+p)) (L-p) /\
  t = jump_to hdr (mstore slot (n2w (SUC k))
    (update_var nv (n2w (SUC k)) u)) ==>
  ?G' tn'.
    abi_encode_exec_frame func u t /\
    abi_decode_ptr_window G' tn' t source (n2w (B+p)) (L-p) /\
    ptr_covers G' tn' ip t 32 /\ ptr_covers G' tn' output t outsz /\
    alloca_history func t /\ allocas_from lo t /\ lo <= t.vs_alloca_next /\
    (!x. x <> nv ==>
      lookup_var x t = lookup_var x u /\ FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x)) /\
    (!i. i < slot \/ slot+32 <= i ==> (i IN tn'.t_mem <=> i IN tn.t_mem)) /\
    (!i. slot <= i /\ i < slot+32 ==> i NOTIN tn'.t_mem) /\
    tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\
    tn'.t_imm = tn.t_imm /\
    !D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (u,G,tn) [] (OK t,G',tn')
Proof
  strip_tac >>
  qhdtm_assum `abi_malformed_resource_post`
    (strip_assume_tac o PURE_REWRITE_RULE [abi_malformed_resource_post_def]) >>
  drule stmt_state_rel_local_ptrs_alloca >> strip_tac >>
  drule stmt_state_rel_alloca_room >> strip_tac >>
  `FLOOKUP u.vs_allocas counter = SOME (slot,32) /\
   FLOOKUP u.vs_allocas live = SOME (B,cap)` by metis_tac[] >>
  `slot+32 <= u.vs_alloca_next` by
    metis_tac[alloca_site_registered_below] >>
  Q_TAC (fn tm => SUBGOAL_THEN tm ASSUME_TAC)
    `w2n (n2w (B+p):bytes32) + (L-p) <= slot \/ slot+32 <= w2n (n2w (B+p):bytes32)`
  >- (`B+p < dimword (:256)` by decide_tac >> simp[w2n_n2w] >>
      `B+cap <= slot \/ slot+32 <= B` by
        metis_tac[abi_caller_allocation_separate] >> decide_tac) >>
  `eval_operand (Var iv) u = SOME (n2w k) /\
   eval_operand (Var ip) u = SOME (n2w slot)` by metis_tac[] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp u` by
    metis_tac[bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp] >>
  drule_all_then (qx_choosel_then [`G1`,`tn1`] strip_assume_tac o SPEC_ALL) finite_array_backedge_window_mode >>
  `alloca_history func t` by
    (irule alloca_history_jump >> conj_tac
     >- simp[jump_to_def] >>
     qexists_tac `u` >>
     simp[jump_to_def, mstore_def, update_var_def, write_memory_with_expansion_def]) >>
  `ptr_covers G1 tn1 ip t 32 /\ ptr_covers G1 tn1 output t outsz` by
    (conj_tac >> irule ptr_covers_frame >>
     qexistsl [`G`,`u`,`tn`] >> simp[]) >>
  qexistsl [`G1`,`tn1`] >> simp[] >>
  qpat_assum `!i. i < slot \/ _ ==> _` ACCEPT_TAC
QED

Theorem finite_array_child_backedge_at[local]:
  lookup_block u.vs_current_bb func.fn_blocks = SOME bb /\
  bb.bb_instructions = prefix ++ abi_decode_backedge_insts id iv nv (Var ip) hdr /\
  lookup_block hdr func.fn_blocks = SOME hdr_bb /\
  phi_prefix_length hdr_bb.bb_instructions = 0 /\
  u.vs_inst_idx = LENGTH prefix /\ ~u.vs_halted /\
  abi_malformed_resource_post ctx func cenv cx es next sites dstid b u /\
  abi_decoder_operand_live next (Var iv) /\
  abi_decoder_operand_live next (Var ip) /\
  eval_operand (Var iv) b = SOME (n2w k) /\
  eval_operand (Var ip) b = SOME (n2w slot) /\
  FLOOKUP b.vs_allocas counter = SOME (slot,32) /\
  FLOOKUP b.vs_allocas live = SOME (B,cap) /\ live <> counter /\
  p <= L /\ L <= cap /\ B+L < dimword (:256) /\
  k < nitems /\ nitems < dimword (:256) /\
  ip <> nv /\ source <> nv /\ output <> nv /\
  ptr_covers G tn ip u 32 /\ ptr_covers G tn output u outsz /\
  op_prov G (Var iv) = NONE /\ op_taint tn (Var iv) = {} /\
  allocas_from lo u /\ lo <= u.vs_alloca_next /\
  alloca_history func u /\ abi_decode_ptr_window G tn u source (n2w (B+p)) (L-p) /\
  t = jump_to hdr (mstore slot (n2w (SUC k))
    (update_var nv (n2w (SUC k)) u)) ==>
  ?G' tn'.
    abi_encode_exec_frame func u t /\
    abi_decode_ptr_window G' tn' t source (n2w (B+p)) (L-p) /\
    ptr_covers G' tn' ip t 32 /\ ptr_covers G' tn' output t outsz /\
    alloca_history func t /\ allocas_from lo t /\ lo <= t.vs_alloca_next /\
    (!x. x <> nv ==>
      lookup_var x t = lookup_var x u /\ FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x)) /\
    (!i. i < slot \/ slot+32 <= i ==> (i IN tn'.t_mem <=> i IN tn.t_mem)) /\
    (!i. slot <= i /\ i < slot+32 ==> i NOTIN tn'.t_mem) /\
    tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\
    tn'.t_imm = tn.t_imm /\
    !D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (u,G,tn) [] (OK t,G',tn')
Proof
  ACCEPT_TAC (REWRITE_RULE []
    (Q.INST [`retaint` |-> `F`] finite_array_child_backedge_at_mode))
QED

Theorem finite_array_child_backedge:
  lookup_block u.vs_current_bb func.fn_blocks = SOME bb /\
  bb.bb_instructions = prefix ++ abi_decode_backedge_insts id iv nv (Var ip) hdr /\
  lookup_block hdr func.fn_blocks = SOME hdr_bb /\
  phi_prefix_length hdr_bb.bb_instructions = 0 /\
  u.vs_inst_idx = LENGTH prefix /\ ~u.vs_halted /\
  abi_malformed_resource_post ctx func cenv cx es next sites dstid b u /\
  abi_decoder_operand_live next (Var iv) /\
  abi_decoder_operand_live next (Var ip) /\
  eval_operand (Var iv) b = SOME (n2w k) /\
  eval_operand (Var ip) b = SOME (n2w slot) /\
  FLOOKUP b.vs_allocas counter = SOME (slot,32) /\
  FLOOKUP b.vs_allocas live = SOME (B,cap) /\ live <> counter /\
  L <= cap /\ B+L < dimword (:256) /\
  k < nitems /\ nitems < dimword (:256) /\
  ip <> nv /\ source <> nv /\ output <> nv /\
  ptr_covers G tn ip u 32 /\ ptr_covers G tn output u outsz /\
  op_prov G (Var iv) = NONE /\ op_taint tn (Var iv) = {} /\
  allocas_from lo u /\ lo <= u.vs_alloca_next /\
  alloca_history func u /\ abi_decode_ptr_window G tn u source (n2w B) L /\
  t = jump_to hdr (mstore slot (n2w (SUC k))
    (update_var nv (n2w (SUC k)) u)) ==>
  ?G' tn'.
    abi_encode_exec_frame func u t /\
    abi_decode_ptr_window G' tn' t source (n2w B) L /\
    ptr_covers G' tn' ip t 32 /\ ptr_covers G' tn' output t outsz /\
    alloca_history func t /\ allocas_from lo t /\ lo <= t.vs_alloca_next /\
    (!x. x <> nv ==>
      lookup_var x t = lookup_var x u /\ FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x)) /\
    (!i. i < slot \/ slot+32 <= i ==> (i IN tn'.t_mem <=> i IN tn.t_mem)) /\
    (!i. slot <= i /\ i < slot+32 ==> i NOTIN tn'.t_mem) /\
    tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\
    tn'.t_imm = tn.t_imm /\
    !D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (u,G,tn) [] (OK t,G',tn')
Proof
  mp_tac (Q.INST [`p` |-> `0:num`] finite_array_child_backedge_at) >> simp[]
QED

(* The two loop-test loads have the same read-only cursor effect. *)
Theorem finite_loop_read_word_mode[local]:
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME (mk_inst id MLOAD [Var q] [x]) /\
  ~s.vs_halted /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  allocas_from lo s /\
  lookup_var q s = SOME a /\ ptr_covers G tn q s 32 /\
  w2n a + 32 <= s.vs_alloca_next /\
  (!i. w2n a <= i /\ i < w2n a + 32 ==> i NOTIN tn.t_mem) /\
  v = mload (w2n a) s /\
  t = ((update_var x v s) with vs_inst_idx := SUC s.vs_inst_idx) ==>
  ?G' tn'.
    op_taint tn' (Var x) = {} /\ op_prov G' (Var x) = NONE /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!y. y <> x ==> lookup_var y t = lookup_var y s /\
      FLOOKUP G' y = FLOOKUP G y /\ op_taint tn' (Var y) = op_taint tn (Var y)) /\
    !D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,G',tn')
Proof
  strip_tac >>
  qabbrev_tac `raw = update_var x (mload (w2n a) s) s` >>
  qabbrev_tac `ins = mk_inst id MLOAD [Var q] [x]` >>
  qabbrev_tac `gp = step_prov PG G ins raw` >>
  qabbrev_tac `tp = step_taint ins s raw tn` >>
  `t = raw with vs_inst_idx := SUC s.vs_inst_idx` by simp[Abbr `raw`] >>
  `!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
     (s,G,tn) [] (OK t,gp,tp)` by
    (rpt gen_tac >> simp[Abbr `gp`] >>
     `tp = mode_step_taint retaint ins s raw tn` by
       simp[Abbr `tp`, Abbr `ins`, mode_step_taint_non_alloca, mk_inst_def] >>
     pop_assum SUBST1_TAC >>
     irule straight_line_step_origin_mode >>
     simp[Abbr `ins`, Abbr `raw`, mk_inst_def, is_terminator_def,
       inst_dload_in_section_other, eval_operand_def,
       SRULE [mk_inst_def] below_frontier_MLOAD,
       SRULE [mk_inst_def, eval_operand_def] step_MLOAD] >>
     irule ptr_inst_ok_lower_bound_transport >> simp[] >>
     qexists_tac `0` >> simp[SRULE [mk_inst_def] ptr_inst_ok_mload]) >>
  `op_taint tp (Var x) = {} /\ op_prov gp (Var x) = NONE /\
   raw.vs_memory = s.vs_memory /\ raw.vs_call_ctx = s.vs_call_ctx /\
   raw.vs_allocas = s.vs_allocas /\
   tp.t_mem = tn.t_mem /\ tp.t_stor = tn.t_stor /\
   tp.t_trans = tn.t_trans /\ tp.t_imm = tn.t_imm /\
   (!y. y <> x ==> lookup_var y raw = lookup_var y s /\
     FLOOKUP gp y = FLOOKUP G y /\ op_taint tp (Var y) = op_taint tn (Var y))` by
    (irule setup_mload_ghost >>
     qexistsl [`PG`,`a`,`id`,`q`] >> simp[Abbr `gp`, Abbr `tp`, Abbr `ins`, Abbr `raw`]) >>
  qexistsl [`gp`,`tp`] >> simp[] >> rpt strip_tac >>
  gvs[lookup_var_def] >> metis_tac[]
QED

Theorem finite_loop_read_word[local]:
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME (mk_inst id MLOAD [Var q] [x]) /\
  ~s.vs_halted /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  allocas_from lo s /\
  lookup_var q s = SOME a /\ ptr_covers G tn q s 32 /\
  w2n a + 32 <= s.vs_alloca_next /\
  (!i. w2n a <= i /\ i < w2n a + 32 ==> i NOTIN tn.t_mem) /\
  v = mload (w2n a) s /\
  t = ((update_var x v s) with vs_inst_idx := SUC s.vs_inst_idx) ==>
  ?G' tn'.
    op_taint tn' (Var x) = {} /\ op_prov G' (Var x) = NONE /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!y. y <> x ==> lookup_var y t = lookup_var y s /\
      FLOOKUP G' y = FLOOKUP G y /\ op_taint tn' (Var y) = op_taint tn (Var y)) /\
    !D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,G',tn')
Proof
  ACCEPT_TAC (REWRITE_RULE []
    (Q.INST [`retaint` |-> `F`] finite_loop_read_word_mode))
QED

(* Arithmetic in the header does not write memory. ADD can carry the
   source pointer; the two comparisons produce only scalar metadata. *)
Theorem finite_loop_test_op_mode[local]:
  MEM opc [ADD;LT;ISZERO] /\
  (opc = ADD ==> ?left right. ops = [left;right]) /\
  EVERY (\op. op_taint tn op = {}) ops /\
  (opc <> ADD ==> EVERY (\op. op_prov G op = NONE) ops) /\
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME (mk_inst id opc ops [x]) /\
  ~s.vs_halted /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  allocas_from lo s /\
  step_inst_base (mk_inst id opc ops [x]) s = OK (update_var x v s) /\
  t = ((update_var x v s) with vs_inst_idx := SUC s.vs_inst_idx) ==>
  ?G' tn'.
    op_taint tn' (Var x) = {} /\
    FLOOKUP G' x = (if opc = ADD then first_prov G ops else NONE) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!y. y <> x ==> lookup_var y t = lookup_var y s /\
      FLOOKUP G' y = FLOOKUP G y /\ op_taint tn' (Var y) = op_taint tn (Var y)) /\
    !D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,G',tn')
Proof
  strip_tac >>
  qabbrev_tac `raw = update_var x v s` >>
  qabbrev_tac `ins = mk_inst id opc ops [x]` >>
  qabbrev_tac `gp = step_prov PG G ins raw` >>
  qabbrev_tac `tp = step_taint ins s raw tn` >>
  `!D. ptr_inst_ok D lo 0 ctx func G tn ins s` by
    (gen_tac >> irule ptr_inst_ok_lower_bound_transport >> simp[] >>
     qexists_tac `0` >> simp[Abbr `ins`] >>
     Cases_on `opc = ADD`
     >- (gvs[] >> irule ptr_inst_ok_copy_len_binop >> simp[]) >>
     irule bop_scalar_ptr_inst_ok >> simp[] >>
     gvs[EVERY_CONJ, Abbr `raw`]) >>
  `!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
     (s,G,tn) [] (OK t,gp,tp)` by
    (rpt gen_tac >> simp[Abbr `gp`] >>
     `tp = mode_step_taint retaint ins s raw tn` by
       fs[Abbr `tp`, Abbr `ins`, mode_step_taint_non_alloca, mk_inst_def] >>
     pop_assum SUBST1_TAC >>
     irule straight_line_step_origin_mode >> simp[] >>
     `ins.inst_opcode = opc` by simp[Abbr `ins`] >>
     gvs[is_terminator_def, inst_mem_below_frontier_def,
         source_memory_read_ranges_def, source_memory_write_ranges_def]) >>
  qexistsl [`gp`,`tp`] >> simp[] >>
  Cases_on `opc = ADD`
  >- (gvs[] >> simp[Abbr `gp`, Abbr `tp`, Abbr `ins`, Abbr `raw`,
          copy_len_binop_ghost_frame, lookup_var_def, update_var_def, FLOOKUP_UPDATE,
          step_taint_def, imm_taint_def, mk_inst_def, step_prov_def,
          out_prov_def, set_prov_def, FLOOKUP_DRESTRICT] >>
      Cases_on `first_prov G [left;right]` >> simp[FLOOKUP_UPDATE, FLOOKUP_DRESTRICT]) >>
  `MEM opc [ADD; SUB; MUL; Div; SDIV; Mod; SMOD; Exp; ADDMOD; MULMOD;
     LT; GT; SLT; SGT; EQ; ISZERO; AND; OR; XOR; NOT;
     SHL; SHR; SAR; SIGNEXTEND; BYTE; ASSIGN]` by gvs[] >>
  mp_tac (Q.INST [`u` |-> `raw`, `tmp` |-> `x`] bop_scalar_ghost_frame) >>
  simp[Abbr `gp`, Abbr `tp`, Abbr `ins`, Abbr `raw`, EVERY_CONJ,
       update_var_def, lookup_var_def, op_prov_def, op_taint_def, FLOOKUP_UPDATE]
QED

Theorem finite_loop_test_op[local]:
  MEM opc [ADD;LT;ISZERO] /\
  (opc = ADD ==> ?left right. ops = [left;right]) /\
  EVERY (\op. op_taint tn op = {}) ops /\
  (opc <> ADD ==> EVERY (\op. op_prov G op = NONE) ops) /\
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME (mk_inst id opc ops [x]) /\
  ~s.vs_halted /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  allocas_from lo s /\
  step_inst_base (mk_inst id opc ops [x]) s = OK (update_var x v s) /\
  t = ((update_var x v s) with vs_inst_idx := SUC s.vs_inst_idx) ==>
  ?G' tn'.
    op_taint tn' (Var x) = {} /\
    FLOOKUP G' x = (if opc = ADD then first_prov G ops else NONE) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!y. y <> x ==> lookup_var y t = lookup_var y s /\
      FLOOKUP G' y = FLOOKUP G y /\ op_taint tn' (Var y) = op_taint tn (Var y)) /\
    !D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,G',tn')
Proof
  ACCEPT_TAC (REWRITE_RULE []
    (Q.INST [`retaint` |-> `F`] finite_loop_test_op_mode))
QED

(* Test the counter against the count word in the source allocation. The
   PC-normalized edge sequence ends at the same jump as the physical run. *)
Theorem finite_array_position_test_joint_mode[local]:
  lookup_block hdr func.fn_blocks = SOME
    <|bb_label := hdr; bb_instructions :=
      abi_decode_position_header_insts id (Var ip) (Var source) MLOAD (Lit 0w)
        first body_lbl exit_lbl|> /\
  abi_decode_position_loop_ready hdr (Var ip) (Var source) MLOAD (Lit 0w)
    0 (B+p) iw n j s /\ n < dimword (:256) /\
  source <> STRING #"%" (toString first) /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  p+32 <= L /\ B+L < dimword (:256) /\ B+L <= s.vs_alloca_next /\
  ptr_covers G tn ip s 32 /\ w2n iw + 32 <= s.vs_alloca_next /\
  (!a. w2n iw <= a /\ a < w2n iw + 32 ==> a NOTIN tn.t_mem) /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\
  t = jump_to (if j < n then body_lbl else exit_lbl)
    (abi_decode_position_header_state (Lit 0w) first 0 (B+p) j n s) ==>
  ?G' tn'.
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!x. (!k. k < 4 ==> x <> STRING #"%" (toString (first+k))) ==>
      lookup_var x t = lookup_var x s /\ FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x)) /\
    op_prov G' (Var (STRING #"%" (toString first))) = NONE /\
    op_taint tn' (Var (STRING #"%" (toString first))) = {} /\
    !D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,G',tn')
Proof
  strip_tac >>
  qhdtm_assum `abi_decode_position_loop_ready`
    (strip_assume_tac o REWRITE_RULE [abi_decode_position_loop_ready_def]) >>
  qabbrev_tac `iv = STRING #"%" (toString first)` >>
  qabbrev_tac `cv = STRING #"%" (toString (first+1))` >>
  qabbrev_tac `tv = STRING #"%" (toString (first+2))` >>
  qabbrev_tac `dv = STRING #"%" (toString (first+3))` >>
  qmatch_asmsub_abbrev_tac `lookup_block hdr func.fn_blocks = SOME bb` >>
  `get_instruction bb 0 = SOME (mk_inst id MLOAD [Var ip] [iv]) /\
   get_instruction bb 1 = SOME (mk_inst (id+1) MLOAD [Var source] [cv]) /\
   get_instruction bb 2 = SOME (mk_inst (id+2) LT [Var iv;Var cv] [tv]) /\
   get_instruction bb 3 = SOME (mk_inst (id+3) ISZERO [Var tv] [dv]) /\
   get_instruction bb 4 = SOME (mk_inst (id+4) JNZ [Var dv;Label exit_lbl;Label body_lbl] [])` by
    simp[Abbr `bb`, get_instruction_def, abi_decode_position_header_insts_def,
         abi_decode_position_header_delta_def, Abbr `iv`, Abbr `cv`, Abbr `tv`, Abbr `dv`] >>
  qabbrev_tac `s1 = (update_var iv (n2w j) s) with vs_inst_idx := 1` >>
  `lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
   get_instruction bb s.vs_inst_idx = SOME (mk_inst id MLOAD [Var ip] [iv]) /\
   lookup_var ip s = SOME iw /\
   s1 = (update_var iv (n2w j) s) with vs_inst_idx := SUC s.vs_inst_idx` by
    simp[Abbr `s1`, GSYM eval_operand_def] >>
  drule_at (Pat `s1 = _`) finite_loop_read_word_mode >>
  disch_then (drule_at (Pat `lookup_var _ s = SOME _`)) >>
  disch_then (drule_at (Pat `ptr_covers _ _ ip s 32`)) >>
  disch_then (drule_at (Pat `ctx_has_dalloca ctx ==> allocas_below_fmp s`)) >>
  disch_then (drule_at (Pat `allocas_from _ _`)) >>
  disch_then (drule_at (Pat `get_instruction _ _ = _`)) >>
  disch_then (drule_at (Pat `lookup_block _ _ = _`)) >>
  disch_then (mp_tac o SPEC_ALL) >>
  (impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, sym_tac >> first_assum ACCEPT_TAC])) >>
  disch_then (qx_choosel_then [`G1`,`tn1`] strip_assume_tac) >>
  qpat_x_assum `s1 = _` kall_tac >>
  `lookup_var source s1 = SOME (n2w (B+p)) /\ ptr_covers G1 tn1 source s1 32` by
    (qpat_assum `abi_decode_ptr_window G tn s source _ _`
       (strip_assume_tac o REWRITE_RULE [abiDecodePtrMemberFrameTheory.abi_decode_ptr_window_def]) >>
     qpat_assum `!y. y <> iv ==> _` (qspec_then `source` strip_assume_tac) >>
     `ptr_covers G tn source s 32` by
       (fs[bodyPtrDefsTheory.ptr_covers_def] >>
        goal_assum (drule_at Any) >> simp[] >> decide_tac) >>
     simp[] >> irule ptr_covers_frame >> qexistsl [`G`,`s`,`tn`] >> simp[]) >>
  `w2n (n2w (B+p):bytes32) = B+p` by simp[w2n_n2w] >>
  `w2n (n2w (B+p):bytes32) + 32 <= s1.vs_alloca_next /\
   (!a. w2n (n2w (B+p):bytes32) <= a /\ a < w2n (n2w (B+p):bytes32) + 32 ==>
      a NOTIN tn1.t_mem)` by
    (qpat_assum `abi_decode_ptr_window G tn s source _ _`
       (strip_assume_tac o REWRITE_RULE [abiDecodePtrMemberFrameTheory.abi_decode_ptr_window_def]) >>
     `(B+p)+(L-p) = B+L` by decide_tac >>
     conj_tac
     >- (simp[Abbr `s1`, update_var_def] >> decide_tac) >>
     rpt strip_tac >>
     `B+p <= a /\ a < (B+p)+(L-p)` by decide_tac >>
     metis_tac[]) >>
  qabbrev_tac `s3 = (update_var cv (n2w n) s1) with vs_inst_idx := 2` >>
  `mload (w2n (n2w (B+p):bytes32)) s1 = n2w n` by
    (qpat_assum `abi_decode_load MLOAD _ s = _` mp_tac >>
     simp[NoAsms, Abbr `s1`, abiDecoderContractTheory.abi_decode_load_def,
          mload_def, update_var_def]) >>
  `lookup_block s1.vs_current_bb func.fn_blocks = SOME bb /\
   get_instruction bb s1.vs_inst_idx = SOME (mk_inst (id+1) MLOAD [Var source] [cv]) /\
   ~s1.vs_halted /\ allocas_from lo s1 /\
   s3 = (update_var cv (n2w n) s1) with vs_inst_idx := SUC s1.vs_inst_idx` by
    (qpat_assum `allocas_from lo s` (assume_tac o REWRITE_RULE [allocas_from_def]) >>
     simp[Abbr `s1`, Abbr `s3`, update_var_def, allocas_from_def] >>
     first_assum ACCEPT_TAC) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s1` by
    (qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp s` mp_tac >>
     simp[Abbr `s1`, allocas_below_fmp_def, update_var_def]) >>
  drule_at (Pat `s3 = _`) finite_loop_read_word_mode >>
  disch_then (drule_at (Pat `lookup_var source s1 = SOME _`)) >>
  disch_then (drule_at (Pat `ptr_covers _ _ source s1 32`)) >>
  disch_then (drule_at (Pat `ctx_has_dalloca ctx ==> allocas_below_fmp s1`)) >>
  disch_then (drule_at (Pat `allocas_from _ _`)) >>
  disch_then (drule_at (Pat `get_instruction _ _ = _`)) >>
  disch_then (drule_at (Pat `lookup_block _ _ = _`)) >>
  disch_then (mp_tac o SPEC_ALL) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choosel_then [`G3`,`tn3`] strip_assume_tac) >>
  qpat_x_assum `s3 = _` kall_tac >>
  `iv <> cv /\ iv <> tv /\ iv <> dv` by
    simp[Abbr `iv`, Abbr `cv`, Abbr `tv`, Abbr `dv`,
         ASCIInumbersTheory.toString_11] >>
  `op_prov G3 (Var iv) = NONE /\ op_taint tn3 (Var iv) = {}` by
    (qpat_assum `!y. y <> cv ==> _` (qspec_then `iv` mp_tac) >>
     qpat_assum `op_prov G1 (Var iv) = NONE`
       (assume_tac o SRULE [op_prov_def]) >>
     simp[op_prov_def]) >>
  qabbrev_tac `s4 = (update_var tv (bool_to_word (j < n)) s3) with vs_inst_idx := 3` >>
  `step_inst_base (mk_inst (id+2) LT [Var iv; Var cv] [tv]) s3 =
     OK (update_var tv (bool_to_word (j < n)) s3)` by
    (`j < dimword (:256)` by decide_tac >>
     mp_tac (Q.SPECL [`Var iv`,`Var cv`,`n2w j`,`n2w n`,`id+2`,`tv`,`s3`] step_LT) >>
     simp[Abbr `s3`, Abbr `s1`, eval_operand_def,
          lookup_var_def, update_var_def, FLOOKUP_UPDATE, w2n_n2w]) >>
  `lookup_block s3.vs_current_bb func.fn_blocks = SOME bb /\
   get_instruction bb s3.vs_inst_idx = SOME (mk_inst (id+2) LT [Var iv;Var cv] [tv]) /\
   ~s3.vs_halted /\ allocas_from lo s3 /\
   s4 = (update_var tv (bool_to_word (j < n)) s3) with vs_inst_idx := SUC s3.vs_inst_idx` by
    (qpat_assum `allocas_from lo s` (assume_tac o REWRITE_RULE [allocas_from_def]) >>
     simp[Abbr `s1`, Abbr `s3`, Abbr `s4`, update_var_def, allocas_from_def, arithmeticTheory.ADD1] >>
     first_assum ACCEPT_TAC) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s3` by
    (qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp s1` mp_tac >>
     simp[Abbr `s3`, allocas_below_fmp_def, update_var_def]) >>
  drule_at (Pat `s4 = _`) finite_loop_test_op_mode >>
  disch_then (drule_at (Pat `step_inst_base _ _ = _`)) >>
  disch_then (drule_at (Pat `get_instruction _ _ = _`)) >>
  disch_then (drule_at (Pat `lookup_block _ _ = _`)) >>
  disch_then (drule_at (Pat `allocas_from _ _`)) >>
  disch_then (drule_at (Pat `ctx_has_dalloca ctx ==> allocas_below_fmp s3`)) >>
  disch_then (mp_tac o Q.INST [`tn` |-> `tn3`, `G` |-> `G3`] o SPEC_ALL) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choosel_then [`G4`,`tn4`] strip_assume_tac) >>
  qpat_x_assum `s4 = _` kall_tac >>
  qabbrev_tac `done = bool_to_word (~(j < n))` >>
  qabbrev_tac `s5 = (update_var dv done s4) with vs_inst_idx := 4` >>
  `eval_operand (Var tv) s4 = SOME (bool_to_word (j < n))` by
    simp[Abbr `s4`, eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
  `step_inst_base (mk_inst (id+3) ISZERO [Var tv] [dv]) s4 =
     OK (update_var dv done s4)` by
    (drule step_ISZERO >> simp[Abbr `done`, arithmeticPropsTheory.bool_to_word_iszero]) >>
  `lookup_block s4.vs_current_bb func.fn_blocks = SOME bb /\
   get_instruction bb s4.vs_inst_idx = SOME (mk_inst (id+3) ISZERO [Var tv] [dv]) /\
   ~s4.vs_halted /\ allocas_from lo s4 /\
   s5 = (update_var dv done s4) with vs_inst_idx := SUC s4.vs_inst_idx` by
    (qpat_assum `allocas_from lo s` (assume_tac o REWRITE_RULE [allocas_from_def]) >>
     simp[Abbr `s1`, Abbr `s3`, Abbr `s4`, Abbr `s5`, update_var_def, allocas_from_def, arithmeticTheory.ADD1] >>
     first_assum ACCEPT_TAC) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s4` by
    (qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp s3` mp_tac >>
     simp[Abbr `s4`, allocas_below_fmp_def, update_var_def]) >>
  drule_at (Pat `s5 = _`) finite_loop_test_op_mode >>
  disch_then (drule_at (Pat `step_inst_base _ _ = _`)) >>
  disch_then (drule_at (Pat `get_instruction _ _ = _`)) >>
  disch_then (drule_at (Pat `lookup_block _ _ = _`)) >>
  disch_then (drule_at (Pat `allocas_from _ _`)) >>
  disch_then (drule_at (Pat `ctx_has_dalloca ctx ==> allocas_below_fmp s4`)) >>
  disch_then (mp_tac o Q.INST [`tn` |-> `tn4`, `G` |-> `G4`] o SPEC_ALL) >>
  (impl_tac >- simp[op_prov_def]) >>
  disch_then (qx_choosel_then [`G5`,`tn5`] strip_assume_tac) >>
  qpat_x_assum `s5 = _` kall_tac >>
  `lookup_block s5.vs_current_bb func.fn_blocks = SOME bb /\
   get_instruction bb s5.vs_inst_idx = SOME (mk_inst (id+4) JNZ [Var dv;Label exit_lbl;Label body_lbl] []) /\
   ~s5.vs_halted /\ allocas_from lo s5 /\ eval_operand (Var dv) s5 = SOME done` by
    (qpat_assum `allocas_from lo s` (assume_tac o REWRITE_RULE [allocas_from_def]) >>
     simp[Abbr `s1`, Abbr `s3`, Abbr `s4`, Abbr `s5`, update_var_def,
          allocas_from_def, eval_operand_def, lookup_var_def, FLOOKUP_UPDATE] >>
     first_assum ACCEPT_TAC) >>
  `t = jump_to (if done <> 0w then exit_lbl else body_lbl) s5` by
    (qpat_assum `t = _` (rewrite_tac o single) >>
     simp[Abbr `s5`, Abbr `s4`, Abbr `s3`, Abbr `s1`, Abbr `done`,
          Abbr `iv`, Abbr `cv`, Abbr `tv`, Abbr `dv`, jump_to_def, update_var_def,
          abi_decode_position_header_state_def, abi_decode_position_header_delta_def,
          arithmeticPropsTheory.bool_to_word_neq_0w] >>
     Cases_on `j < n` >> simp[]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s5` by
    (qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp s4` mp_tac >>
     simp[Abbr `s5`, allocas_below_fmp_def, update_var_def]) >>
  `!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
         (s5,G5,tn5) [] (OK t,G5,tn5)` by
    (rpt gen_tac >> qpat_assum `t = jump_to (if done <> 0w then _ else _) s5` (rewrite_tac o single) >>
     irule fragGasOriginPtrLoopTheory.jnz_origin_ptr_path >>
     (metis_tac[])) >>
  `!x. lookup_var x t = lookup_var x s5` by
    (gen_tac >> qpat_assum `t = jump_to (if done <> 0w then _ else _) s5`
       (rewrite_tac o single) >> simp[jump_to_def, lookup_var_def]) >>
  `op_prov G5 (Var iv) = NONE /\ op_taint tn5 (Var iv) = {}` by
    (qpat_assum `!y. y <> dv ==> _` (qspec_then `iv` mp_tac) >>
     qpat_assum `!y. y <> tv ==> _` (qspec_then `iv` mp_tac) >>
     qpat_assum `op_prov G3 (Var iv) = NONE`
       (assume_tac o SRULE [op_prov_def]) >>
     simp[op_prov_def]) >>
  qexistsl [`G5`,`tn5`] >>
  simp[Abbr `iv`, IgnAsm `t = _`, IgnAsm `lookup_var _ t = _`] >>
  conj_tac
  >- (qx_gen_tac `x` >> disch_tac >>
      `x <> STRING #"%" (toString first) /\ x <> cv /\ x <> tv /\ x <> dv` by
        (qpat_assum `!k. k < 4 ==> _` (fn th =>
           map_every (fn q => assume_tac (SRULE [] (Q.SPEC q th)))
             [`0`,`1`,`2`,`3`]) >>
         simp[Abbr `cv`, Abbr `tv`, Abbr `dv`]) >>
      qpat_assum `!y. y <> dv ==> _` (qspec_then `x` mp_tac) >>
      qpat_assum `!y. y <> tv ==> _` (qspec_then `x` mp_tac) >>
      qpat_assum `!y. y <> cv ==> _` (qspec_then `x` mp_tac) >>
      qpat_assum `!y. y <> STRING #"%" (toString first) ==> _` (qspec_then `x` mp_tac) >>
      simp[IgnAsm `t = _`]) >>
  rpt gen_tac >>
  map_every (fn edge =>
    qpat_assum edge (qspecl_then [`D`,`explicit`]
      (mp_then Any irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans)))
    [`!D explicit. gas_origin_ptr_path retaint _ (s,G,tn) [] _`,
     `!D explicit. gas_origin_ptr_path retaint _ (s1,G1,tn1) [] _`,
     `!D explicit. gas_origin_ptr_path retaint _ (s3,G3,tn3) [] _`,
     `!D explicit. gas_origin_ptr_path retaint _ (s4,G4,tn4) [] _`] >>
  first_assum MATCH_ACCEPT_TAC
QED

Theorem finite_array_position_test_joint[local]:
  lookup_block hdr func.fn_blocks = SOME
    <|bb_label := hdr; bb_instructions :=
      abi_decode_position_header_insts id (Var ip) (Var source) MLOAD (Lit 0w)
        first body_lbl exit_lbl|> /\
  abi_decode_position_loop_ready hdr (Var ip) (Var source) MLOAD (Lit 0w)
    0 (B+p) iw n j s /\ n < dimword (:256) /\
  source <> STRING #"%" (toString first) /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  p+32 <= L /\ B+L < dimword (:256) /\ B+L <= s.vs_alloca_next /\
  ptr_covers G tn ip s 32 /\ w2n iw + 32 <= s.vs_alloca_next /\
  (!a. w2n iw <= a /\ a < w2n iw + 32 ==> a NOTIN tn.t_mem) /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\
  t = jump_to (if j < n then body_lbl else exit_lbl)
    (abi_decode_position_header_state (Lit 0w) first 0 (B+p) j n s) ==>
  ?G' tn'.
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!x. (!k. k < 4 ==> x <> STRING #"%" (toString (first+k))) ==>
      lookup_var x t = lookup_var x s /\ FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x)) /\
    op_prov G' (Var (STRING #"%" (toString first))) = NONE /\
    op_taint tn' (Var (STRING #"%" (toString first))) = {} /\
    !D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,G',tn')
Proof
  ACCEPT_TAC (REWRITE_RULE []
    (Q.INST [`retaint` |-> `F`] finite_array_position_test_joint_mode))
QED

(* Read-only loop header, shared by the recursive and equal-count branches.
   Both simulations use the displayed jump endpoint. *)
Theorem finite_array_header_from_inv_mode[local]:
  abi_valid_allocated_array_inv H ctx func cenv cx es start ceiling
    sites dstid live (Lit 0w) hi (Var source) (Var output) B L xs p d outsz
    (Var ip) slot inst q hdr tv vs origin j s /\ j <= LENGTH vs /\
  lookup_block hdr func.fn_blocks = SOME
    <|bb_label := hdr; bb_instructions :=
      abi_decode_position_header_insts hid (Var ip) (Var source) MLOAD (Lit 0w)
        first body_lbl exit_lbl|> /\
  start.cs_next_var <= first /\ first+4 <= ceiling.cs_next_var /\
  abi_decoder_operand_live first (Var source) /\
  abi_decoder_operand_live first (Var output) /\
  abi_decoder_operand_live first (Var ip) /\
  LENGTH vs < dimword (:256) /\ LENGTH vs = abi_head_word (DROP p xs) /\ p+32 <= L /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\
  alloca_history func s /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  ptr_covers G tn output s outsz /\ ptr_covers G tn ip s 32 /\
  (!a. slot <= a /\ a < slot+32 ==> a NOTIN tn.t_mem) /\
  h = jump_to (if j < LENGTH vs then body_lbl else exit_lbl)
    (abi_decode_position_header_state (Lit 0w) first 0 (B+p) j (LENGTH vs) s) ==>
  ?G' tn'.
    abi_decode_sim ctx func s h /\
    abi_malformed_resource_post ctx func cenv cx es start.cs_next_var sites dstid s h /\
    abi_valid_allocated_effect ctx func cenv cx es start.cs_next_var
      sites dstid d outsz origin h /\
    fresh_vars_wrt ceiling h /\ ~h.vs_halted /\
    h.vs_current_bb = (if j < LENGTH vs then body_lbl else exit_lbl) /\
    h.vs_inst_idx = 0 /\ h.vs_memory = s.vs_memory /\
    h.vs_allocas = s.vs_allocas /\ h.vs_alloca_next = s.vs_alloca_next /\
    h.vs_accounts = s.vs_accounts /\ h.vs_transient = s.vs_transient /\
    h.vs_call_ctx = s.vs_call_ctx /\ h.vs_immutables = s.vs_immutables /\
    alloca_history func h /\ allocas_from lo h /\ lo <= h.vs_alloca_next /\
    abi_decode_ptr_window G' tn' h source (n2w (B+p)) (L-p) /\
    ptr_covers G' tn' output h outsz /\ ptr_covers G' tn' ip h 32 /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!x. abi_decoder_operand_live first (Var x) ==>
      lookup_var x h = lookup_var x s /\ FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x)) /\
    op_prov G' (Var (STRING #"%" (toString first))) = NONE /\
    op_taint tn' (Var (STRING #"%" (toString first))) = {} /\
    !D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK h,G',tn')
Proof
  strip_tac >>
  qhdtm_assum `abi_valid_allocated_array_inv`
    (map_every assume_tac o CONJUNCTS o PURE_REWRITE_RULE [abi_valid_allocated_array_inv_def]) >>
  qhdtm_assum `abi_malformed_entry`
    (map_every assume_tac o CONJUNCTS o PURE_REWRITE_RULE [abi_malformed_entry_def]) >>
  qhdtm_assum `abi_malformed_allocated_window`
    (strip_assume_tac o PURE_REWRITE_RULE [abi_malformed_allocated_window_def]) >>
  `abi_decode_load MLOAD (n2w (B+p):bytes32) s = n2w (LENGTH vs)` by
    (`mem_bytes_at B L (abi_decode_source MLOAD s) = xs` by
       simp[abi_decode_source_def] >>
     drule_all abi_checked_offset_load >> simp[]) >>
  `abi_decode_position_loop_ready hdr (Var ip) (Var source) MLOAD (Lit 0w)
     0 (B+p) (n2w slot) (LENGTH vs) j s` by
    simp[abi_decode_position_loop_ready_def, w2n_n2w, eval_operand_def] >>
  `alloca_inv s` by metis_tac[stmt_state_rel_local_ptrs_alloca] >>
  `B+L <= s.vs_alloca_next /\ w2n (n2w slot:bytes32)+32 <= s.vs_alloca_next` by
    (`B+cap <= s.vs_alloca_next /\ slot+32 <= s.vs_alloca_next` by
       metis_tac[alloca_site_registered_below] >>
     simp[w2n_n2w] >> decide_tac) >>
  `!a. w2n (n2w slot:bytes32) <= a /\ a < w2n (n2w slot:bytes32)+32 ==>
       a NOTIN tn.t_mem` by simp[w2n_n2w] >>
  `source <> STRING #"%" (toString first)` by
    (`Var source <> Var (STRING #"%" (toString first))` by
       metis_tac[abi_decoder_live_excludes_output, arithmeticTheory.LESS_EQ_REFL] >>
     fs[]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by
    metis_tac[bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp] >>
  drule_all_then (qx_choosel_then [`G1`,`tn1`] strip_assume_tac o SPEC_ALL) finite_array_position_test_joint_mode >>
  `abi_decode_source_opcode MLOAD` by simp[abi_decode_source_opcode_def] >>
  `abi_decode_sim ctx func s h` by
    (qpat_assum `h = jump_to _ _` (rewrite_tac o single) >>
     irule abi_malformed_position_header_sim >>
     qhdtm_assum `abi_decode_position_loop_ready` (irule_at Any) >>
     qpat_assum `lookup_block hdr func.fn_blocks = SOME _` (irule_at Any) >>
     simp[]) >>
  `abi_malformed_resource_post ctx func cenv cx es first sites dstid s h /\
   fresh_vars_wrt ceiling h` by
    (qpat_assum `h = jump_to _ _` (rewrite_tac o single) >>
     irule abi_malformed_header_resource >>
     simp[abi_decode_position_header_delta_def] >>
     conj_tac >- (qexists_tac `start` >> simp[]) >>
     qexists_tac `H` >> simp[]) >>
  `~h.vs_halted /\ h.vs_current_bb = (if j < LENGTH vs then body_lbl else exit_lbl) /\
   h.vs_inst_idx = 0 /\ h.vs_memory = s.vs_memory /\
   h.vs_allocas = s.vs_allocas /\ h.vs_alloca_next = s.vs_alloca_next /\
   h.vs_accounts = s.vs_accounts /\ h.vs_transient = s.vs_transient /\
   h.vs_call_ctx = s.vs_call_ctx /\ h.vs_immutables = s.vs_immutables` by
    (qpat_assum `h = jump_to _ _` (rewrite_tac o single) >>
     simp[abi_decode_position_header_state_def, abi_decode_position_header_delta_def,
          jump_to_def, update_var_def]) >>
  `alloca_history func h /\ allocas_from lo h` by
    (conj_tac >- (irule alloca_history_jump >> simp[] >>
                  qexists_tac `s` >> simp[]) >>
     simp[allocas_from_def] >> fs[allocas_from_def]) >>
  `abi_valid_allocated_effect ctx func cenv cx es first sites dstid d outsz s h` by
    simp[abi_valid_allocated_effect_def, abi_valid_allocated_frame_def] >>
  `abi_valid_allocated_effect ctx func cenv cx es start.cs_next_var
     sites dstid d outsz origin h` by
    (irule abi_valid_allocated_effect_trans >> qexists_tac `s` >>
     simp[] >> metis_tac[abi_valid_allocated_effect_weaken]) >>
  `!x. abi_decoder_operand_live first (Var x) ==>
     lookup_var x h = lookup_var x s /\ FLOOKUP G1 x = FLOOKUP G x /\
     op_taint tn1 (Var x) = op_taint tn (Var x)` by
    (rpt strip_tac >>
     qpat_assum `!x. (!k. k < 4 ==> _) ==> _` (qspec_then `x` mp_tac) >>
     (impl_tac >- (rpt strip_tac >>
       `Var x <> Var (STRING #"%" (toString (first+k)))` by
         metis_tac[abi_decoder_live_excludes_output, arithmeticTheory.LESS_EQ_ADD] >> gvs[])) >>
     simp[IgnAsm `h = jump_to _ _`]) >>
  `abi_decode_ptr_window G1 tn1 h source (n2w (B+p)) (L-p)` by
    (irule abiDecodePtrMemberFrameTheory.abi_decode_ptr_window_frame >> qexistsl [`G`,`s`,`tn`] >>
     simp[IgnAsm `h = jump_to _ _`]) >>
  `ptr_covers G1 tn1 output h outsz /\ ptr_covers G1 tn1 ip h 32` by
    (conj_tac >> irule ptr_covers_frame >> qexistsl [`G`,`s`,`tn`] >>
     simp[IgnAsm `h = jump_to _ _`]) >>
  qexistsl [`G1`,`tn1`] >> simp[IgnAsm `h = jump_to _ _`] >>
  irule abi_malformed_resource_weaken >>
  qhdtm_assum `abi_malformed_resource_post` (irule_at Any) >> simp[]
QED

Theorem finite_array_header_from_inv[local]:
  abi_valid_allocated_array_inv H ctx func cenv cx es start ceiling
    sites dstid live (Lit 0w) hi (Var source) (Var output) B L xs p d outsz
    (Var ip) slot inst q hdr tv vs origin j s /\ j <= LENGTH vs /\
  lookup_block hdr func.fn_blocks = SOME
    <|bb_label := hdr; bb_instructions :=
      abi_decode_position_header_insts hid (Var ip) (Var source) MLOAD (Lit 0w)
        first body_lbl exit_lbl|> /\
  start.cs_next_var <= first /\ first+4 <= ceiling.cs_next_var /\
  abi_decoder_operand_live first (Var source) /\
  abi_decoder_operand_live first (Var output) /\
  abi_decoder_operand_live first (Var ip) /\
  LENGTH vs < dimword (:256) /\ LENGTH vs = abi_head_word (DROP p xs) /\ p+32 <= L /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\
  alloca_history func s /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  ptr_covers G tn output s outsz /\ ptr_covers G tn ip s 32 /\
  (!a. slot <= a /\ a < slot+32 ==> a NOTIN tn.t_mem) /\
  h = jump_to (if j < LENGTH vs then body_lbl else exit_lbl)
    (abi_decode_position_header_state (Lit 0w) first 0 (B+p) j (LENGTH vs) s) ==>
  ?G' tn'.
    abi_decode_sim ctx func s h /\
    abi_malformed_resource_post ctx func cenv cx es start.cs_next_var sites dstid s h /\
    abi_valid_allocated_effect ctx func cenv cx es start.cs_next_var
      sites dstid d outsz origin h /\
    fresh_vars_wrt ceiling h /\ ~h.vs_halted /\
    h.vs_current_bb = (if j < LENGTH vs then body_lbl else exit_lbl) /\
    h.vs_inst_idx = 0 /\ h.vs_memory = s.vs_memory /\
    h.vs_allocas = s.vs_allocas /\ h.vs_alloca_next = s.vs_alloca_next /\
    h.vs_accounts = s.vs_accounts /\ h.vs_transient = s.vs_transient /\
    h.vs_call_ctx = s.vs_call_ctx /\ h.vs_immutables = s.vs_immutables /\
    alloca_history func h /\ allocas_from lo h /\ lo <= h.vs_alloca_next /\
    abi_decode_ptr_window G' tn' h source (n2w (B+p)) (L-p) /\
    ptr_covers G' tn' output h outsz /\ ptr_covers G' tn' ip h 32 /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!x. abi_decoder_operand_live first (Var x) ==>
      lookup_var x h = lookup_var x s /\ FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x)) /\
    op_prov G' (Var (STRING #"%" (toString first))) = NONE /\
    op_taint tn' (Var (STRING #"%" (toString first))) = {} /\
    !D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK h,G',tn')
Proof
  ACCEPT_TAC (REWRITE_RULE []
    (Q.INST [`retaint` |-> `F`] finite_array_header_from_inv_mode))
QED

(* At the equal count the header jumps straight to the exit. Since it
   writes no memory, the robust initialized prefix is the whole array. *)
Theorem finite_array_exit_from_inv_mode[local]:
  abi_valid_allocated_array_inv H ctx func cenv cx es start ceiling
    sites dstid live (Lit 0w) hi (Var source) (Var output) B L xs p d outsz
    (Var ip) slot inst q hdr tv vs origin (LENGTH vs) s /\
  lookup_block hdr func.fn_blocks = SOME
    <|bb_label := hdr; bb_instructions :=
      abi_decode_position_header_insts hid (Var ip) (Var source) MLOAD (Lit 0w)
        first body_lbl exit_lbl|> /\
  start.cs_next_var <= first /\ first+4 <= ceiling.cs_next_var /\
  abi_decoder_operand_live first (Var source) /\
  abi_decoder_operand_live first (Var output) /\
  abi_decoder_operand_live first (Var ip) /\
  LENGTH vs < dimword (:256) /\ LENGTH vs = abi_head_word (DROP p xs) /\ p+32 <= L /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\
  alloca_history func s /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  ptr_covers G tn output s outsz /\ ptr_covers G tn ip s 32 /\
  (!a. slot <= a /\ a < slot+32 ==> a NOTIN tn.t_mem) /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
     mem_word_at d m = n2w (LENGTH vs)) /\
  (!k m. k < LENGTH vs /\ mem_agree_outside tn.t_mem s.vs_memory m ==>
     val_in_memory tv (EL k vs) (d+32+k*type_memory_size tv) m) ==>
  ?h G' tn'.
    abi_decode_sim ctx func s h /\
    abi_valid_allocated_effect ctx func cenv cx es start.cs_next_var
      sites dstid d outsz origin h /\
    fresh_vars_wrt ceiling h /\ ~h.vs_halted /\
    h.vs_current_bb = exit_lbl /\ h.vs_inst_idx = 0 /\
    h.vs_memory = s.vs_memory /\ h.vs_allocas = s.vs_allocas /\
    h.vs_alloca_next = s.vs_alloca_next /\
    h.vs_accounts = s.vs_accounts /\ h.vs_transient = s.vs_transient /\
    h.vs_call_ctx = s.vs_call_ctx /\ h.vs_immutables = s.vs_immutables /\
    alloca_history func h /\ allocas_from lo h /\ lo <= h.vs_alloca_next /\
    abi_decode_ptr_window G' tn' h source (n2w (B+p)) (L-p) /\
    ptr_covers G' tn' output h outsz /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!x. abi_decoder_operand_live first (Var x) ==>
      lookup_var x h = lookup_var x s /\ FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x)) /\
    (!m. mem_agree_outside tn'.t_mem h.vs_memory m ==>
      val_in_memory (ArrayTV tv (Dynamic maxn)) (ArrayV (DynArrayV vs)) d m) /\
    !D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK h,G',tn')
Proof
  strip_tac >>
  qabbrev_tac `h = jump_to exit_lbl
      (abi_decode_position_header_state (Lit 0w) first 0 (B+p)
        (LENGTH vs) (LENGTH vs) s)` >>
  `LENGTH vs <= LENGTH vs /\
   h = jump_to (if LENGTH vs < LENGTH vs then body_lbl else exit_lbl)
      (abi_decode_position_header_state (Lit 0w) first 0 (B+p)
        (LENGTH vs) (LENGTH vs) s)` by simp[Abbr `h`] >>
  drule_all_then (qx_choosel_then [`G1`,`tn1`] strip_assume_tac o SPEC_ALL)
    (Q.INST [`j` |-> `LENGTH (vs:value list)`] finite_array_header_from_inv_mode) >>
  qexistsl [`h`,`G1`,`tn1`] >> simp[IgnAsm `h = jump_to _ _`] >>
  metis_tac[robust_dynarray_assemble]
QED

Theorem finite_array_exit_from_inv[local]:
  abi_valid_allocated_array_inv H ctx func cenv cx es start ceiling
    sites dstid live (Lit 0w) hi (Var source) (Var output) B L xs p d outsz
    (Var ip) slot inst q hdr tv vs origin (LENGTH vs) s /\
  lookup_block hdr func.fn_blocks = SOME
    <|bb_label := hdr; bb_instructions :=
      abi_decode_position_header_insts hid (Var ip) (Var source) MLOAD (Lit 0w)
        first body_lbl exit_lbl|> /\
  start.cs_next_var <= first /\ first+4 <= ceiling.cs_next_var /\
  abi_decoder_operand_live first (Var source) /\
  abi_decoder_operand_live first (Var output) /\
  abi_decoder_operand_live first (Var ip) /\
  LENGTH vs < dimword (:256) /\ LENGTH vs = abi_head_word (DROP p xs) /\ p+32 <= L /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\
  alloca_history func s /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  ptr_covers G tn output s outsz /\ ptr_covers G tn ip s 32 /\
  (!a. slot <= a /\ a < slot+32 ==> a NOTIN tn.t_mem) /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
     mem_word_at d m = n2w (LENGTH vs)) /\
  (!k m. k < LENGTH vs /\ mem_agree_outside tn.t_mem s.vs_memory m ==>
     val_in_memory tv (EL k vs) (d+32+k*type_memory_size tv) m) ==>
  ?h G' tn'.
    abi_decode_sim ctx func s h /\
    abi_valid_allocated_effect ctx func cenv cx es start.cs_next_var
      sites dstid d outsz origin h /\
    fresh_vars_wrt ceiling h /\ ~h.vs_halted /\
    h.vs_current_bb = exit_lbl /\ h.vs_inst_idx = 0 /\
    h.vs_memory = s.vs_memory /\ h.vs_allocas = s.vs_allocas /\
    h.vs_alloca_next = s.vs_alloca_next /\
    h.vs_accounts = s.vs_accounts /\ h.vs_transient = s.vs_transient /\
    h.vs_call_ctx = s.vs_call_ctx /\ h.vs_immutables = s.vs_immutables /\
    alloca_history func h /\ allocas_from lo h /\ lo <= h.vs_alloca_next /\
    abi_decode_ptr_window G' tn' h source (n2w (B+p)) (L-p) /\
    ptr_covers G' tn' output h outsz /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!x. abi_decoder_operand_live first (Var x) ==>
      lookup_var x h = lookup_var x s /\ FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x)) /\
    (!m. mem_agree_outside tn'.t_mem h.vs_memory m ==>
      val_in_memory (ArrayTV tv (Dynamic maxn)) (ArrayV (DynArrayV vs)) d m) /\
    !D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK h,G',tn')
Proof
  ACCEPT_TAC (REWRITE_RULE []
    (Q.INST [`retaint` |-> `F`] finite_array_exit_from_inv_mode))
QED

(* The MLOAD and scalar address arithmetic are common to both element
   layouts. The raw endpoint is supplied by the caller's successful run. *)
(* The checked read slice and the passing guard enter the same child PC
   used by the recursive decoder contract. *)
Theorem finite_array_setup_child_joint_mode[local]:
  abi_malformed_entry H ctx func cenv cx es st sites dstid live
    (Lit 0w) hi (Var source) (Var output) B L xs p d outsz s /\
  abi_decode_array_element_setup (Var ip) (Var source) (Var output) MLOAD (Lit 0w) hi di
    abi_sz mem_sz st = (ops,ready) /\
  fn_has_code st ready func /\ fn_inst_ids_distinct func /\ ready.cs_next_var <= ceiling.cs_next_var /\
  fresh_vars_wrt ceiling s /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\ ~s.vs_halted /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ alloca_history func s /\
  lookup_var ip s = SOME (n2w slot) /\ ptr_covers G tn ip s 32 /\
  slot < dimword (:256) /\ FLOOKUP s.vs_allocas counter = SOME (slot,32) /\ mload slot s = n2w j /\
  (!i. slot <= i /\ i < slot+32 ==> i NOTIN tn.t_mem) /\
  abi_decoder_operand_live st.cs_next_var (Var ip) /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  abi_decode_end_operand G tn (Var source) hi /\
  (?base sz. FLOOKUP G source = SOME (base,sz) /\ 0 < sz) /\
  ptr_covers G tn output s outsz /\
  j < n /\ p+32+n*abi_sz <= L /\ (dec_info_needs_offset di ==> 32 <= abi_sz) /\
  childpos = p+32+(if dec_info_needs_offset di then
    abi_head_word (DROP (p+32+j*abi_sz) xs) else j*abi_sz) /\ childpos <= L /\
  32+j*mem_sz+mem_sz <= outsz /\ child_sites SUBSET sites ==>
  ?b G' tn' child childsrc.
    abi_malformed_entry H ctx func cenv cx es ready child_sites dstid live
      (Lit 0w) hi (Var childsrc) (Var child) B L xs childpos (d+32+j*mem_sz) mem_sz b /\
    abi_malformed_resource_post ctx func cenv cx es st.cs_next_var sites dstid s b /\
    abi_decode_sim ctx func s b /\
    SND (SND ops) = Var child /\ ptr_covers G' tn' child b mem_sz /\
    FST (SND ops) = Var childsrc /\
    abi_decode_ptr_window G' tn' b childsrc (n2w (B+childpos)) (L-childpos) /\
    (?base sz. FLOOKUP G' childsrc = SOME (base,sz) /\ 0 < sz) /\
    abi_decode_end_operand G' tn' (Var childsrc) hi /\
    ptr_covers G' tn' output b outsz /\ ptr_covers G' tn' ip b 32 /\
    abi_decode_ptr_window G' tn' b source (n2w (B+p)) (L-p) /\
    op_prov G' (FST ops) = NONE /\ op_taint tn' (FST ops) = {} /\
    eval_operand (FST ops) b = SOME (n2w j) /\
    abi_decoder_operand_live ready.cs_next_var (FST ops) /\
    eval_operand (Var ip) b = SOME (n2w slot) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    fresh_vars_wrt ceiling b /\ ~b.vs_halted /\
    b.vs_current_bb = ready.cs_current_bb /\ b.vs_inst_idx = LENGTH ready.cs_current_insts /\
    b.vs_memory = s.vs_memory /\ b.vs_allocas = s.vs_allocas /\
    b.vs_alloca_next = s.vs_alloca_next /\
    b.vs_accounts = s.vs_accounts /\ b.vs_transient = s.vs_transient /\
    b.vs_call_ctx = s.vs_call_ctx /\ b.vs_immutables = s.vs_immutables /\
    alloca_history func b /\ allocas_from lo b /\ lo <= b.vs_alloca_next /\
    (!x. abi_decoder_operand_live st.cs_next_var (Var x) ==>
      lookup_var x b = lookup_var x s /\ FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x)) /\
    !D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK b,G',tn')
Proof
  strip_tac >> PairCases_on `ops` >>
  qhdtm_assum `abi_malformed_entry`
    (map_every assume_tac o CONJUNCTS o PURE_REWRITE_RULE [abi_malformed_entry_def]) >>
  qhdtm_assum `abi_malformed_allocated_window`
    (strip_assume_tac o PURE_REWRITE_RULE [abi_malformed_allocated_window_def]) >>
  `alloca_inv s` by metis_tac[stmt_state_rel_local_ptrs_alloca] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by
    metis_tac[bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp] >>
  `B+L <= s.vs_alloca_next /\ slot+32 <= s.vs_alloca_next` by
    (`B+cap <= s.vs_alloca_next /\ slot+32 <= s.vs_alloca_next` by
       metis_tac[alloca_site_registered_below] >> decide_tac) >>
  `not_fresh_at st output /\ not_fresh_at st source /\ not_fresh_at st ip` by
    fs[EVERY_DEF,calldata_operand_live_not_fresh] >>
  `w2n (n2w slot:bytes32)+32 <= s.vs_alloca_next /\
   mload (w2n (n2w slot:bytes32)) s = n2w j /\
   (!i. w2n (n2w slot:bytes32) <= i /\ i < w2n (n2w slot:bytes32)+32 ==>
      i NOTIN tn.t_mem)` by simp[w2n_n2w] >>
  drule_all_then (qx_choosel_then [`data`,`head`,`cut`,`r`,`GR`,`tnR`] strip_assume_tac o SPEC_ALL) malformed_indexed_reads_joint_frame_mode >>
  `abi_malformed_resource_post ctx func cenv cx es st.cs_next_var sites dstid s r` by
    (`abi_malformed_resource_post ctx func cenv cx es st.cs_next_var sites dstid s s` by
       metis_tac[abi_malformed_resource_refl] >>
     irule abi_malformed_resource_register_update >> simp[] >>
     qexists `s with vs_inst_idx := LENGTH cut.cs_current_insts` >>
     fs[abi_malformed_resource_post_inst_idx, lookup_var_def]) >>
  `abi_malformed_entry H ctx func cenv cx es cut sites dstid live
      (Lit 0w) hi (Var source) (Var output) B L xs p d outsz r` by
    (irule abi_malformed_aggregate_reentry >>
     qpat_assum `abi_malformed_entry _ _ _ _ _ _ st _ _ _ _ _ _ _ _ _ _ _ _ _ s` (irule_at Any) >>
     simp[] >> irule local_ptrs_reserved_next_var >> qexists_tac `st` >> simp[]) >>
  `abi_decode_end_operand GR tnR (Var source) hi /\
   op_prov GR (Var source) = op_prov G (Var source)` by
    (Cases_on `hi` >> fs[op_prov_def,abiDecodePtrMemberFrameTheory.abi_decode_end_operand_def,calldata_operand_live_not_fresh] >>
     metis_tac[]) >>
  `ptr_covers GR tnR output r outsz /\ ~r.vs_halted /\
   abi_decoder_operand_live cut.cs_next_var ops0` by fs[EVERY_DEF] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp r` by
    metis_tac[abiMalformedEntryPropsTheory.abi_malformed_entry_allocas_below_fmp] >>
  Q_TAC (fn tm => SUBGOAL_THEN tm ASSUME_TAC)
    `?sg off0 cmp0. abi_decode_indexed_address (Var output) ops0 mem_sz sg = (ops2,ready) /\
      fn_has_code sg ready func /\
      cut.cs_next_var <= sg.cs_next_var /\ sg.cs_next_var <= ceiling.cs_next_var /\
      (if dec_info_needs_offset di then
        emit_op ADD [data;off0] cut = (ops1,cmp0) /\
        compile_abi_decode_ptr_bound ops1 data hi cmp0 = ((),sg) /\
        fn_has_code cut sg func /\
        eval_operand data r = SOME (n2w (B+p+32)) /\
        eval_operand off0 r = SOME (n2w (abi_head_word (DROP (p+32+j*abi_sz) xs))) /\
        abi_decoder_operand_live cut.cs_next_var data /\
        B+p+32 < dimword (:256) /\ abi_head_word (DROP (p+32+j*abi_sz) xs) < dimword (:256) /\
        ~(w2n (n2w (B+p+32+abi_head_word (DROP (p+32+j*abi_sz) xs)) : bytes32) < B+p+32 \/
          B+L < w2n (n2w (B+p+32+abi_head_word (DROP (p+32+j*abi_sz) xs)) : bytes32)) /\
        op_prov GR data = op_prov GR (Var source) /\ op_taint tnR data = {} /\
        op_prov GR off0 = NONE /\ op_taint tnR off0 = {} /\
        childpos = p+32+abi_head_word (DROP (p+32+j*abi_sz) xs)
      else sg = cut /\ childpos = p+32+j*abi_sz /\ childpos <= L /\
        eval_operand ops1 r = SOME (n2w (B+childpos)) /\
        abi_decoder_operand_live cut.cs_next_var ops1 /\
        op_prov GR ops1 = op_prov GR (Var source) /\ op_taint tnR ops1 = {})`
  >- (Cases_on `dec_info_needs_offset di` >> fs[]
      >- (qexistsl_tac [`nav`,`off`,`cmp`] >>
          drule abiDecodePtrHeadTheory.abi_decode_ptr_bound_fragment >> strip_tac >>
          drule indexed_destination_structure >> strip_tac >>
          imp_res_tac exprSimAccountsTheory.emit_op_extends_next_var >>
          `childpos = p+32+abi_head_word (DROP (p+32+j*abi_sz) xs)` by
             (qpat_assum `childpos = _` mp_tac >>
              simp_tac bool_ss [AC ADD_ASSOC ADD_COMM, AC MULT_ASSOC MULT_COMM]) >>
          `B+p+32+abi_head_word (DROP (p+32+j*abi_sz) xs) < dimword (:256) /\
           abi_head_word (DROP (p+32+j*abi_sz) xs) < dimword (:256)` by decide_tac >>
          qpat_x_assum `data = Var _` SUBST_ALL_TAC >>
          qpat_x_assum `off = Var _` SUBST_ALL_TAC >>
          simp[w2n_n2w,LESS_MOD,AC ADD_ASSOC ADD_COMM] >> decide_tac) >>
      qexistsl_tac [`cut`,`Lit 0w`,`cut`] >>
      fs[AC ADD_ASSOC ADD_COMM] >> decide_tac) >>
  pop_assum (qx_choosel_then [`sg`,`off0`,`cmp0`] strip_assume_tac) >>
  mp_tac (Q.INST [`ops` |-> `(ops0,ops1,ops2)`, `G` |-> `GR`, `tn` |-> `tnR`,
    `s` |-> `r`, `sa` |-> `cut`, `sb` |-> `cmp0`, `child` |-> `ready`,
    `root` |-> `output`, `idx` |-> `ops0`, `pos` |-> `ops1`, `posN` |-> `childpos`,
    `off` |-> `off0`, `delta` |-> `abi_head_word (DROP (p+32+j*abi_sz) xs)`,
    `stride` |-> `abi_sz`, `lower` |-> `lo`] malformed_indexed_pass_joint_mode) >>
  simp_tac bool_ss [pairTheory.FST,pairTheory.SND] >>
  impl_tac >- (Cases_on `dec_info_needs_offset di` >> fs[]) >>
  disch_then (qx_choosel_then [`b`,`GB`,`tnB`,`out`] strip_assume_tac) >>
  rename1 `ops1 = Var src` >>
  `abi_malformed_resource_post ctx func cenv cx es st.cs_next_var sites dstid s b` by
    (irule abi_malformed_resource_trans >> qexists_tac `r` >> simp[] >>
     irule abi_malformed_resource_weaken >> qexistsl_tac [`cut.cs_next_var`,`sites`] >> simp[]) >>
  `!x. not_fresh_at st x ==> lookup_var x b = lookup_var x s /\
      FLOOKUP GB x = FLOOKUP G x /\ op_taint tnB (Var x) = op_taint tn (Var x)` by
    (rpt strip_tac >> `not_fresh_at cut x` by metis_tac[freshWritesTheory.not_fresh_at_mono] >>
     qpat_assum `!x. not_fresh_at st x ==> _` (qspec_then `x` mp_tac) >>
     qpat_assum `!x. not_fresh_at cut x ==> _` (qspec_then `x` mp_tac) >> simp[]) >>
  `abi_decode_end_operand GB tnB (Var src) hi /\
    (?base sz. FLOOKUP GB src = SOME (base,sz) /\ 0 < sz)` by
    (Cases_on `hi` >>
     fs[GSYM calldata_operand_live_not_fresh,op_prov_def,abiDecodePtrMemberFrameTheory.abi_decode_end_operand_def] >>
     metis_tac[]) >>
  `!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK b,GB,tnB)` by
    (rpt gen_tac >> irule gas_origin_ptr_path_trans >> qexistsl_tac [`GR`,`r`,`tnR`] >> simp[]) >>
  `abi_decode_sim ctx func s b` by
    (qpat_assum `!D explicit. gas_origin_ptr_path retaint _ (s,G,tn) [] _`
       (qspecl_then [`ARB:dead`,`{}`] (mp_tac o MATCH_MP gas_origin_ptr_path_exec)) >>
     simp[exit_result_def,abi_decode_sim_def] >> metis_tac[]) >>
  `alloca_history func b` by
    (irule body_full_path_alloca_history >> simp[] >>
     qexistsl_tac [`ARB:dead`,`G`,`GB`,`PG`,`ctx`,`{}`,`lo`,`[]`,`retaint`,`s`,`tn`,`tnB`] >> simp[]) >>
  `ptr_covers GB tnB ip b 32 /\ lookup_var ip b = SOME (n2w slot)` by
    (qpat_assum `!x. not_fresh_at st x ==> _` (qspec_then `ip` mp_tac) >>
     simp_tac bool_ss [] >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     conj_tac >- (irule ptr_covers_frame >> qpat_assum `ptr_covers G tn ip s 32` (irule_at Any) >> simp[]) >>
     simp[]) >>
  qexistsl_tac [`b`,`GB`,`tnB`,`out`,`src`] >>
  fs[eval_operand_def,calldata_operand_live_not_fresh,IgnAsm `childpos = _`]
QED

Theorem finite_array_setup_child_joint[local]:
  abi_malformed_entry H ctx func cenv cx es st sites dstid live
    (Lit 0w) hi (Var source) (Var output) B L xs p d outsz s /\
  abi_decode_array_element_setup (Var ip) (Var source) (Var output) MLOAD (Lit 0w) hi di
    abi_sz mem_sz st = (ops,ready) /\
  fn_has_code st ready func /\ fn_inst_ids_distinct func /\ ready.cs_next_var <= ceiling.cs_next_var /\
  fresh_vars_wrt ceiling s /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\ ~s.vs_halted /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ alloca_history func s /\
  lookup_var ip s = SOME (n2w slot) /\ ptr_covers G tn ip s 32 /\
  slot < dimword (:256) /\ FLOOKUP s.vs_allocas counter = SOME (slot,32) /\ mload slot s = n2w j /\
  (!i. slot <= i /\ i < slot+32 ==> i NOTIN tn.t_mem) /\
  abi_decoder_operand_live st.cs_next_var (Var ip) /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  abi_decode_end_operand G tn (Var source) hi /\
  (?base sz. FLOOKUP G source = SOME (base,sz) /\ 0 < sz) /\
  ptr_covers G tn output s outsz /\
  j < n /\ p+32+n*abi_sz <= L /\ (dec_info_needs_offset di ==> 32 <= abi_sz) /\
  childpos = p+32+(if dec_info_needs_offset di then
    abi_head_word (DROP (p+32+j*abi_sz) xs) else j*abi_sz) /\ childpos <= L /\
  32+j*mem_sz+mem_sz <= outsz /\ child_sites SUBSET sites ==>
  ?b G' tn' child childsrc.
    abi_malformed_entry H ctx func cenv cx es ready child_sites dstid live
      (Lit 0w) hi (Var childsrc) (Var child) B L xs childpos (d+32+j*mem_sz) mem_sz b /\
    abi_malformed_resource_post ctx func cenv cx es st.cs_next_var sites dstid s b /\
    abi_decode_sim ctx func s b /\
    SND (SND ops) = Var child /\ ptr_covers G' tn' child b mem_sz /\
    FST (SND ops) = Var childsrc /\
    abi_decode_ptr_window G' tn' b childsrc (n2w (B+childpos)) (L-childpos) /\
    (?base sz. FLOOKUP G' childsrc = SOME (base,sz) /\ 0 < sz) /\
    abi_decode_end_operand G' tn' (Var childsrc) hi /\
    ptr_covers G' tn' output b outsz /\ ptr_covers G' tn' ip b 32 /\
    abi_decode_ptr_window G' tn' b source (n2w (B+p)) (L-p) /\
    op_prov G' (FST ops) = NONE /\ op_taint tn' (FST ops) = {} /\
    eval_operand (FST ops) b = SOME (n2w j) /\
    abi_decoder_operand_live ready.cs_next_var (FST ops) /\
    eval_operand (Var ip) b = SOME (n2w slot) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    fresh_vars_wrt ceiling b /\ ~b.vs_halted /\
    b.vs_current_bb = ready.cs_current_bb /\ b.vs_inst_idx = LENGTH ready.cs_current_insts /\
    b.vs_memory = s.vs_memory /\ b.vs_allocas = s.vs_allocas /\
    b.vs_alloca_next = s.vs_alloca_next /\
    b.vs_accounts = s.vs_accounts /\ b.vs_transient = s.vs_transient /\
    b.vs_call_ctx = s.vs_call_ctx /\ b.vs_immutables = s.vs_immutables /\
    alloca_history func b /\ allocas_from lo b /\ lo <= b.vs_alloca_next /\
    (!x. abi_decoder_operand_live st.cs_next_var (Var x) ==>
      lookup_var x b = lookup_var x s /\ FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x)) /\
    !D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK b,G',tn')
Proof
  ACCEPT_TAC (REWRITE_RULE []
    (Q.INST [`retaint` |-> `F`] finite_array_setup_child_joint_mode))
QED

Theorem finite_array_child_position[local]:
  abi_decoder_coherent ce env sf ty tv /\
  di = type_to_abi_dec_info sf ce ty /\
  abi_sz = abi_member_head_size (vyper_to_abi_type env ty) /\
  LENGTH xs = L /\ j < LENGTH vs /\ p+32+LENGTH vs*abi_sz <= L /\
  vyper_decode_valid_enc_tuple (REPLICATE (LENGTH vs) (vyper_to_abi_type env ty))
    (DROP (p+32) xs) (DROP (p+32) xs) /\
  abi_to_vyper_list env (REPLICATE (LENGTH vs) ty)
    (abi_decode_members (REPLICATE (LENGTH vs) (vyper_to_abi_type env ty))
      (DROP (p+32) xs) (DROP (p+32) xs)) = SOME vs /\
  q = p+32+(if dec_info_needs_offset di then
    abi_head_word (DROP (p+32+j*abi_sz) xs) else j*abi_sz) ==>
  q <= L /\ vyper_decode_valid_enc (vyper_to_abi_type env ty) (DROP q xs) /\
  abi_to_vyper env ty (dec (vyper_to_abi_type env ty) (DROP q xs)) = SOME (EL j vs) /\
  (is_dynamic (vyper_to_abi_type env ty) \/ q+static_length (vyper_to_abi_type env ty) <= L) /\
  (dec_info_needs_offset di ==> p+32+j*abi_sz+32 <= L /\ q+abi_sz <= L)
Proof
  strip_tac >>
  `q <= L /\ vyper_decode_valid_enc (vyper_to_abi_type env ty) (DROP q xs) /\
   abi_to_vyper env ty (dec (vyper_to_abi_type env ty) (DROP q xs)) = SOME (EL j vs) /\
   (is_dynamic (vyper_to_abi_type env ty) \/ q+static_length (vyper_to_abi_type env ty) <= L)` by
    metis_tac[abi_valid_allocated_array_child_position] >>
  simp[IgnAsm `q = _`] >> strip_tac >>
  `is_dynamic (vyper_to_abi_type env ty) /\
   (!elem. vyper_to_abi_type env ty <> Array (SOME 0) elem)` by
    metis_tac[abi_decoder_needs_offset_iff, abi_decoder_coherent_dynamic,
       abi_decoder_nonempty_readable_head] >>
  `abi_sz = 32` by simp[abi_member_head_size_def] >>
  `SUC j*abi_sz <= LENGTH vs*abi_sz` by
    (irule LESS_MONO_MULT2 >> decide_tac) >>
  `32 <= LENGTH (DROP q xs)` by metis_tac[abi_valid_dynamic_head_min] >>
  qpat_x_assum `SUC j*abi_sz <= _` mp_tac >>
  qpat_x_assum `32 <= LENGTH (DROP q xs)` mp_tac >>
  gvs[LENGTH_DROP, MULT_CLAUSES, abi_member_head_size_def, IgnAsm `q = _`] >> decide_tac
QED

Theorem finite_array_end_site_frame[local]:
  abi_decode_end_operand G tn (Var source) hi /\
  (?base sz. FLOOKUP G source = SOME (base,sz) /\ 0 < sz) /\
  op_prov G' (Var source) = op_prov G (Var source) /\
  op_prov G' hi = op_prov G hi /\ op_taint tn' hi = op_taint tn hi ==>
  abi_decode_end_operand G' tn' (Var source) hi /\
  (?base sz. FLOOKUP G' source = SOME (base,sz) /\ 0 < sz)
Proof
  simp[abiDecodePtrMemberFrameTheory.abi_decode_end_operand_def,op_prov_def] >>
  metis_tac[]
QED

(* The coherent induction hypothesis is used at the normalized child PC.
   The live parent operands are recovered at its chosen finishing state. *)
local
val C_at_mode = ``\retaint. \ce env sf ty tv.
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
 (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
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
val C_mode = rhs (concl (BETA_CONV ``^C_at_mode (retaint:bool)``));
val C = rhs (concl (BETA_CONV ``^C_at_mode F``));
in
Theorem finite_array_decode_child_joint_mode[local]:
  (^C_mode) ce env sf ty tv /\
  abi_valid_allocated_entry H ce env sf ty tv v ctx func cenv cx es
    child child_end (Lit 0w) hi (Var childsrc) (Var child_out) B L xs q cd dstid live ceiling b /\
  abi_decode_ptr_window G tn b childsrc (n2w (B+q)) (L-q) /\
  (?base sz. FLOOKUP G childsrc = SOME (base,sz) /\ 0 < sz) /\
  abi_decode_end_operand G tn (Var childsrc) hi /\
  abi_decode_ptr_window G tn b source (n2w (B+p)) (L-p) /\ p <= L /\
  abi_decoder_operand_live child.cs_next_var (Var source) /\
  ptr_covers G tn child_out b (type_memory_bytes ce ty) /\
  allocas_from lo b /\ lo <= b.vs_alloca_next /\ alloca_history func b /\
  ptr_covers G tn output b outsz /\ ptr_covers G tn ip b 32 /\
  abi_decoder_operand_live child.cs_next_var (Var output) /\
  abi_decoder_operand_live child.cs_next_var (Var ip) /\
  abi_decoder_operand_live child.cs_next_var (Var iv) /\
  op_prov G (Var iv) = NONE /\ op_taint tn (Var iv) = {} ==>
  ?u G' tn'.
    abi_valid_allocated_post tv v ctx func cenv cx es child child_end ceiling dstid
      cd (type_memory_bytes ce ty) b u /\
    u.vs_accounts = b.vs_accounts /\ u.vs_transient = b.vs_transient /\
    u.vs_call_ctx = b.vs_call_ctx /\ u.vs_immutables = b.vs_immutables /\
    ptr_covers G' tn' output u outsz /\ ptr_covers G' tn' ip u 32 /\
    op_prov G' (Var iv) = NONE /\ op_taint tn' (Var iv) = {} /\
    abi_decode_ptr_window G' tn' u source (n2w (B+p)) (L-p) /\
    (!mem. mem_agree_outside tn'.t_mem u.vs_memory mem ==>
       val_in_memory tv v cd mem) /\
    (!x. abi_decoder_operand_live child.cs_next_var (Var x) ==>
       FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!a. ~(cd <= a /\ a < cd+type_memory_bytes ce ty) /\
       ~abi_malformed_site_range (abi_malformed_scratch_sites child child_end func) b u a 1 ==>
       (a IN tn'.t_mem <=> a IN tn.t_mem)) /\
    alloca_history func u /\ allocas_from lo u /\ lo <= u.vs_alloca_next /\
    !D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (b,G,tn) [] (OK u,G',tn')
Proof
  CONV_TAC (LAND_CONV (DEPTH_CONV BETA_CONV)) >>
  strip_tac >>
  qpat_x_assum `!v ctx. _` drule >>
  disch_then (qspecl_then [`G`,`tn`,`PG`,`lo`] mp_tac) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choosel_then [`u`,`G1`,`tn1`] strip_assume_tac) >>
  `!x w. abi_decoder_operand_live child.cs_next_var (Var x) /\
         lookup_var x b = SOME w ==> lookup_var x u = SOME w` by
    (map_every qx_gen_tac [`x`,`w`] >>
     qhdtm_assum `abi_valid_allocated_post`
       (strip_assume_tac o REWRITE_RULE [abi_valid_allocated_post_def]) >>
     qhdtm_assum `abi_malformed_resource_post`
       (mp_tac o List.last o CONJUNCTS o
        REWRITE_RULE [abi_malformed_resource_post_def]) >>
     disch_then (qspecl_then [`Var x`,`w`] mp_tac) >>
     simp[eval_operand_def]) >>
  `!pointer_name n. ptr_covers G tn pointer_name b n /\ abi_decoder_operand_live child.cs_next_var (Var pointer_name) ==>
         ptr_covers G1 tn1 pointer_name u n` by
    (map_every qx_gen_tac [`pointer_name`,`n`] >> strip_tac >>
     `lookup_var pointer_name u = lookup_var pointer_name b` by
       (qpat_assum `ptr_covers G tn pointer_name b n`
          (strip_assume_tac o REWRITE_RULE [bodyPtrDefsTheory.ptr_covers_def]) >>
        simp[]) >>
     irule ptr_covers_frame >>
     qpat_assum `ptr_covers G tn pointer_name b n` (irule_at Any) >>
     qpat_assum `!x. abi_decoder_operand_live child.cs_next_var (Var x) ==> _`
       (qspec_then `pointer_name` mp_tac) >> simp[]) >>
  `ptr_covers G1 tn1 output u outsz /\ ptr_covers G1 tn1 ip u 32` by
    (conj_tac >>
     qpat_assum `!pointer_name n. _ ==> ptr_covers G1 tn1 pointer_name u n` irule >> simp[]) >>
  `op_prov G1 (Var iv) = NONE /\ op_taint tn1 (Var iv) = {}` by
    (qpat_assum `op_prov G (Var iv) = NONE`
       (assume_tac o SIMP_RULE (srw_ss()) [op_prov_def]) >>
     qpat_assum `!x. abi_decoder_operand_live child.cs_next_var (Var x) ==> _`
       (qspec_then `iv` mp_tac) >> simp[op_prov_def]) >>
  `abi_decode_ptr_window G1 tn1 u source (n2w (B+p)) (L-p)` by
    (irule abiDecodePtrMemberFrameTheory.abi_decode_ptr_window_frame >> qexistsl_tac [`G`,`b`,`tn`] >>
     `lookup_var source u = lookup_var source b` by
       (qpat_assum `abi_decode_ptr_window G tn b source _ _`
          (mp_tac o REWRITE_RULE [abiDecodePtrMemberFrameTheory.abi_decode_ptr_window_def]) >>
        strip_tac >> metis_tac[]) >>
     `FLOOKUP G1 source = FLOOKUP G source /\
      op_taint tn1 (Var source) = op_taint tn (Var source)` by
       (qpat_assum `!x. abi_decoder_operand_live child.cs_next_var (Var x) ==> _`
          (qspec_then `source` mp_tac) >> simp[]) >>
     simp[] >>
     qhdtm_assum `abi_valid_allocated_entry`
       (strip_assume_tac o PURE_REWRITE_RULE
         [abi_valid_allocated_entry_def, abi_malformed_entry_def,
          abi_malformed_allocated_window_def, abi_malformed_destination_def]) >>
     `alloca_inv b` by metis_tac[stmt_state_rel_local_ptrs_alloca] >>
     `w2n (n2w (B+p):bytes32) = B+p` by
       (simp[w2n_n2w, LESS_MOD] >> decide_tac) >>
     simp[] >> qx_gen_tac `i` >> strip_tac >>
     `B <= i /\ i < B+L` by decide_tac >>
     rename1 `FLOOKUP b.vs_allocas live = SOME (B,cap)` >>
     `!sites. live NOTIN sites ==> ~abi_malformed_site_range sites b u i 1` by
       (rpt strip_tac >> drule_all abi_malformed_site_range_protected >> decide_tac) >>
     `~(cd <= i /\ i < cd+type_memory_bytes ce ty)` by
       (strip_tac >>
        `abi_malformed_site_range {dstid} b u i 1` by
          (rename1 `FLOOKUP b.vs_allocas dstid = SOME (dbase,dcap)` >>
           rewrite_tac[abi_malformed_site_range_def] >> disj1_tac >>
           qexistsl_tac [`dstid`,`dbase`,`dcap`] >> simp[] >> decide_tac) >>
        qpat_assum `!sites. live NOTIN sites ==> _` (qspec_then `{dstid}` mp_tac) >> simp[]) >>
     qpat_assum `!a. _ ==> (a IN tn1.t_mem <=> a IN tn.t_mem)`
       (qspec_then `i` mp_tac) >> simp[]) >>
  qexistsl [`u`,`G1`,`tn1`] >> simp[]
QED

Theorem finite_array_decode_child_joint[local]:
  (^C) ce env sf ty tv /\
  abi_valid_allocated_entry H ce env sf ty tv v ctx func cenv cx es
    child child_end (Lit 0w) hi (Var childsrc) (Var child_out) B L xs q cd dstid live ceiling b /\
  abi_decode_ptr_window G tn b childsrc (n2w (B+q)) (L-q) /\
  (?base sz. FLOOKUP G childsrc = SOME (base,sz) /\ 0 < sz) /\
  abi_decode_end_operand G tn (Var childsrc) hi /\
  abi_decode_ptr_window G tn b source (n2w (B+p)) (L-p) /\ p <= L /\
  abi_decoder_operand_live child.cs_next_var (Var source) /\
  ptr_covers G tn child_out b (type_memory_bytes ce ty) /\
  allocas_from lo b /\ lo <= b.vs_alloca_next /\ alloca_history func b /\
  ptr_covers G tn output b outsz /\ ptr_covers G tn ip b 32 /\
  abi_decoder_operand_live child.cs_next_var (Var output) /\
  abi_decoder_operand_live child.cs_next_var (Var ip) /\
  abi_decoder_operand_live child.cs_next_var (Var iv) /\
  op_prov G (Var iv) = NONE /\ op_taint tn (Var iv) = {} ==>
  ?u G' tn'.
    abi_valid_allocated_post tv v ctx func cenv cx es child child_end ceiling dstid
      cd (type_memory_bytes ce ty) b u /\
    u.vs_accounts = b.vs_accounts /\ u.vs_transient = b.vs_transient /\
    u.vs_call_ctx = b.vs_call_ctx /\ u.vs_immutables = b.vs_immutables /\
    ptr_covers G' tn' output u outsz /\ ptr_covers G' tn' ip u 32 /\
    op_prov G' (Var iv) = NONE /\ op_taint tn' (Var iv) = {} /\
    abi_decode_ptr_window G' tn' u source (n2w (B+p)) (L-p) /\
    (!mem. mem_agree_outside tn'.t_mem u.vs_memory mem ==>
       val_in_memory tv v cd mem) /\
    (!x. abi_decoder_operand_live child.cs_next_var (Var x) ==>
       FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!a. ~(cd <= a /\ a < cd+type_memory_bytes ce ty) /\
       ~abi_malformed_site_range (abi_malformed_scratch_sites child child_end func) b u a 1 ==>
       (a IN tn'.t_mem <=> a IN tn.t_mem)) /\
    alloca_history func u /\ allocas_from lo u /\ lo <= u.vs_alloca_next /\
    !D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (b,G,tn) [] (OK u,G',tn')
Proof
  ACCEPT_TAC (REWRITE_RULE []
    (Q.INST [`retaint` |-> `F`] finite_array_decode_child_joint_mode))
QED
end

Theorem abi_valid_allocated_finite_loop_joint_mode:
  abi_decoder_coherent ce env sf ty tv /\
  ((\ce env sf ty tv.
     !v ctx func cenv cx es st en source hi output B L xs p d dstid live ceiling s H0.
     abi_valid_allocated_entry H0 ce env sf ty tv v ctx func cenv cx es
       st en (Lit 0w) hi (Var source) (Var output) B L xs p d dstid live ceiling s ==>
     !G tn PG lo.
     abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
     ptr_covers G tn output s (type_memory_bytes ce ty) /\
     (?source_base sz. FLOOKUP G source = SOME (source_base,sz) /\ 0 < sz) /\
     abi_decode_end_operand G tn (Var source) hi /\
     allocas_from lo s /\ lo <= s.vs_alloca_next /\ alloca_history func s ==>
     ?u G' tn'.
     abi_valid_allocated_post tv v ctx func cenv cx es st en ceiling dstid
       d (type_memory_bytes ce ty) s u /\
     u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
     u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
     (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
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
     alloca_history func u /\ allocas_from lo u /\ lo <= u.vs_alloca_next) ce env sf ty tv) /\
  type_to_abi_dec_info sf ce (ArrayT ty (Dynamic maxn)) =
    DecDynArray di abi_sz mem_sz dyn maxn /\
  (dyn \/ dec_info_needs_clamp di) /\
  abi_decode_memory_array_loop_init (Var output) (Var source) (Lit 0w) hi maxn abi_sz
      start = ((Var ip,cnt),loop_st) /\
  compile_abi_decode_dyn_loop (Var output) (Var source) MLOAD (Lit 0w) hi
    di abi_sz mem_sz (Var ip) cnt loop_st = ((),en) /\
  abi_decoder_operand_live loop_st.cs_next_var (Var ip) /\
  hdr = fresh_label_output "dec_dyn_hdr" loop_st.cs_next_label /\
  inst = mk_inst (loop_st.cs_next_id-2) ALLOCA [Lit 32w] [q] /\
  fn_has_code start en func /\ fn_inst_ids_distinct func /\
  en.cs_next_var <= ceiling.cs_next_var /\
  abi_malformed_scratch_sites start en func SUBSET sites /\
  abi_valid_allocated_array_inv H ctx func cenv cx es start ceiling
    sites dstid live (Lit 0w) hi (Var source) (Var output) B L xs p d outsz
    (Var ip) slot inst q hdr tv vs origin j s /\
  abi_valid_allocated_entry H ce env sf (ArrayT ty (Dynamic maxn))
    (ArrayTV tv (Dynamic maxn)) (ArrayV (DynArrayV vs)) ctx func cenv cx es
    start en (Lit 0w) hi (Var source) (Var output) B L xs p d dstid live ceiling origin /\
  outsz = type_memory_bytes ce (ArrayT ty (Dynamic maxn)) /\
  LENGTH vs = abi_head_word (DROP p xs) /\ LENGTH vs <= maxn /\
  maxn < dimword (:256) /\ j <= LENGTH vs /\ p+32+LENGTH vs*abi_sz <= L /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\
  alloca_history func s /\
  (?source_base sz. FLOOKUP G source = SOME (source_base,sz) /\ 0 < sz) /\
  abi_decode_end_operand G tn (Var source) hi /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  ptr_covers G tn output s outsz /\ ptr_covers G tn ip s 32 /\
  (!a. slot <= a /\ a < slot+32 ==> a NOTIN tn.t_mem) /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
     mem_word_at d m = n2w (LENGTH vs)) /\
  (!k m. k < j /\ mem_agree_outside tn.t_mem s.vs_memory m ==>
     val_in_memory tv (EL k vs) (d+32+k*type_memory_size tv) m) ==>
  ?h G' tn'.
    abi_decode_sim ctx func s h /\
    abi_valid_allocated_effect ctx func cenv cx es start.cs_next_var
      sites dstid d outsz origin h /\
    fresh_vars_wrt ceiling h /\ ~h.vs_halted /\
    h.vs_current_bb = en.cs_current_bb /\ h.vs_inst_idx = 0 /\
    h.vs_accounts = s.vs_accounts /\ h.vs_transient = s.vs_transient /\
    h.vs_call_ctx = s.vs_call_ctx /\ h.vs_immutables = s.vs_immutables /\
    alloca_history func h /\ allocas_from lo h /\ lo <= h.vs_alloca_next /\
    abi_decode_ptr_window G' tn' h source (n2w (B+p)) (L-p) /\
    ptr_covers G' tn' output h outsz /\
    (!a. ~(d <= a /\ a < d+outsz) /\
         ~abi_malformed_site_range sites s h a 1 ==>
         (a IN tn'.t_mem <=> a IN tn.t_mem)) /\
    tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!x. abi_decoder_operand_live start.cs_next_var (Var x) ==>
      (!w. lookup_var x s = SOME w ==> lookup_var x h = SOME w) /\ FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x)) /\
    (!m. mem_agree_outside tn'.t_mem h.vs_memory m ==>
      val_in_memory (ArrayTV tv (Dynamic maxn)) (ArrayV (DynArrayV vs)) d m) /\
    !D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK h,G',tn')
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `abi_decode_source_opcode MLOAD` by simp[abi_decode_source_opcode_def] >>
  drule_all abiDecoderPrimitiveArrayMemoryInitTheory.abi_decode_memory_array_loop_init_shape >> strip_tac >>
  drule_all abiDecoderPrimitiveArrayMemoryInitTheory.abi_decode_memory_array_loop_init_counters >> strip_tac >>
  drule_all abiDecoderRecursiveArrayTheory.abi_decoder_recursive_loop_end >> strip_tac >>
  `fn_has_code loop_st en func` by
    (`cs_extends start loop_st` by (irule cs_extends_same_block >> simp[]) >>
     drule_all fn_has_code_split >> simp[]) >>
  drule abiDecoderLoopEmitTheory.abi_decode_dyn_loop_trace >>
  disch_then (qx_choosel_then [`labels`,`setup`,`ops`,`child`,`child_end`] strip_assume_tac) >>
  drule_all abiDecoderRecursiveLoopLayoutTheory.abi_decoder_loop_phase_lookups >> strip_tac >>
  drule abiDecoderRecursiveLoopLayoutTheory.abi_decoder_loop_prefix_facts >>
  simp[abi_decode_position_header_delta_def] >> strip_tac >>
  `FST labels = hdr /\ SND (SND labels) = en.cs_current_bb` by
    (qpat_assum `abi_decode_loop_prefix _ _ _ _ _ = _` mp_tac >>
     simp_tac bool_ss [abiDecoderLoopEmitTheory.abi_decode_loop_prefix_shape,
                       pairTheory.PAIR_EQ] >>
     disch_then (SUBST1_TAC o SYM o CONJUNCT1) >> simp[]) >>
  drule_all abiDecoderLoopCodeTheory.abi_decoder_loop_phase_containment >> strip_tac >>
  drule_all abiDecoderArraySetupCodeTheory.abi_decoder_array_body_code >> strip_tac >>
  drule abiDecoderArraySetupCodeTheory.abi_decoder_array_setup_head >> strip_tac >>
  `en.cs_next_var = child_end.cs_next_var + 1` by
    (qpat_x_assum `abi_decode_loop_suffix _ _ _ _ _ = _` mp_tac >>
     asm_simp_tac bool_ss [] >> strip_tac >>
     drule abiDecoderRecursiveLoopLayoutTheory.abi_decoder_loop_suffix_facts >> simp[]) >>
  `loop_st.cs_next_var+4 <= ceiling.cs_next_var` by decide_tac >>
  `abi_decoder_operand_live start.cs_next_var (Var source) /\
   abi_decoder_operand_live start.cs_next_var (Var output)` by
    (qhdtm_assum `abi_valid_allocated_entry`
       (mp_tac o cj 5 o REWRITE_RULE [abi_valid_allocated_entry_def]) >>
     simp_tac bool_ss [abi_malformed_entry_def,EVERY_DEF] >>
     disch_then (map_every assume_tac o CONJUNCTS) >> simp[]) >>
  `abi_decoder_operand_live loop_st.cs_next_var (Var source) /\
   abi_decoder_operand_live loop_st.cs_next_var (Var output)` by
    (rpt conj_tac >> irule abi_decoder_operand_live_mono >>
     qexists_tac `start.cs_next_var` >> simp[]) >>
  `LENGTH vs < dimword (:256) /\ p+32 <= L` by decide_tac >>
  `lookup_block hdr func.fn_blocks = SOME
    <|bb_label := hdr; bb_instructions := abi_decode_position_header_insts
      (loop_st.cs_next_id+1) (Var ip) (Var source) MLOAD (Lit 0w)
      loop_st.cs_next_var setup.cs_current_bb en.cs_current_bb|>` by
    (qpat_assum `FST labels = hdr` (SUBST1_TAC o SYM) >>
     qpat_assum `SND (SND labels) = en.cs_current_bb` (SUBST1_TAC o SYM) >>
     first_assum ACCEPT_TAC) >>
  qpat_x_assum `!k m. k < j /\ _ ==> _` mp_tac >>
  qpat_x_assum `!m. mem_agree_outside tn.t_mem s.vs_memory m ==> _` mp_tac >>
  qpat_x_assum `!a. slot <= a /\ _ ==> a NOTIN tn.t_mem` mp_tac >>
  qpat_x_assum `ptr_covers G tn ip s 32` mp_tac >>
  qpat_x_assum `ptr_covers G tn output s outsz` mp_tac >>
  qpat_x_assum `abi_decode_ptr_window G tn s source _ _` mp_tac >>
  qhdtm_x_assum `abi_decode_end_operand` mp_tac >>
  qpat_x_assum `?source_base sz. FLOOKUP G source = SOME (source_base,sz) /\ 0 < sz` mp_tac >>
  qpat_x_assum `alloca_history func s` mp_tac >>
  qpat_x_assum `lo <= s.vs_alloca_next` mp_tac >>
  qpat_x_assum `allocas_from lo s` mp_tac >>
  qpat_x_assum `j <= LENGTH vs` mp_tac >>
  qhdtm_x_assum `abi_valid_allocated_array_inv` mp_tac >>
  map_every qid_spec_tac [`tn`,`G`,`s`,`j`] >>
  completeInduct_on `LENGTH vs-j` >> rpt strip_tac >>
  Cases_on `j = LENGTH vs`
  >- suspend "exit" >>
  suspend "iterate"
QED

Resume abi_valid_allocated_finite_loop_joint_mode[exit]:
  qpat_x_assum `j = LENGTH vs` SUBST_ALL_TAC >>
  qpat_x_assum `lookup_block (FST labels) _ = SOME _` kall_tac >>
  drule_all finite_array_exit_from_inv_mode >>
  disch_then (qx_choosel_then [`h`,`G1`,`tn1`] (map_every assume_tac o CONJUNCTS) o SPEC_ALL) >>
  qexistsl [`h`,`G1`,`tn1`] >>
  qpat_x_assum `outsz = type_memory_bytes _ _` SUBST_ALL_TAC >> simp[] >>
  qx_gen_tac `x` >> disch_tac >>
  `abi_decoder_operand_live loop_st.cs_next_var (Var x)` by
    (irule abi_decoder_operand_live_mono >> qexists_tac `start.cs_next_var` >> simp[]) >>
  simp[]
QED

Resume abi_valid_allocated_finite_loop_joint_mode[iterate]:
  `j < LENGTH vs` by decide_tac >>
  qabbrev_tac `a0 = jump_to (if j < LENGTH vs then setup.cs_current_bb else en.cs_current_bb)
     (abi_decode_position_header_state (Lit 0w) loop_st.cs_next_var 0 (B+p) j (LENGTH vs) s)` >>
  `a0 = jump_to (if j < LENGTH vs then setup.cs_current_bb else en.cs_current_bb)
     (abi_decode_position_header_state (Lit 0w) loop_st.cs_next_var 0 (B+p) j (LENGTH vs) s)` by
    simp[Abbr `a0`] >>
  qpat_x_assum `lookup_block (FST labels) _ = SOME _` kall_tac >>
  drule_all finite_array_header_from_inv_mode >>
  disch_then (qx_choosel_then [`G0`,`tn0`] (map_every assume_tac o CONJUNCTS) o SPEC_ALL) >>
  `child_end.cs_next_id <= en.cs_next_id` by
    (qpat_x_assum `abi_decode_loop_suffix _ _ _ _ _ = _` mp_tac >>
     asm_simp_tac bool_ss [] >> strip_tac >>
     drule abiDecoderRecursiveLoopLayoutTheory.abi_decoder_loop_suffix_facts >> simp[]) >>
  `abi_malformed_scratch_sites child child_end func SUBSET
     abi_malformed_scratch_sites start en func` by
    (irule abi_malformed_scratch_sites_nested >> decide_tac) >>
  `abi_malformed_scratch_sites child child_end func SUBSET sites` by
    metis_tac[SUBSET_TRANS] >>
  qhdtm_assum `abi_valid_allocated_array_inv`
    (map_every assume_tac o CONJUNCTS o PURE_REWRITE_RULE [abi_valid_allocated_array_inv_def]) >>
  `start.cs_next_var <= setup.cs_next_var /\ child_end.cs_next_var <= ceiling.cs_next_var` by
    decide_tac >>
  `local_ptrs_reserved cenv setup` by
    (irule local_ptrs_reserved_next_var >> qexists_tac `start` >>
     fs[abi_malformed_entry_def]) >>
  `abi_malformed_entry H ctx func cenv cx es setup sites dstid live
     (Lit 0w) hi (Var source) (Var output) B L xs p d outsz a0` by
    (irule abi_malformed_aggregate_reentry >>
     qpat_assum `abi_malformed_entry _ _ _ _ _ _ start _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (irule_at Any) >> simp[]) >>
  `abi_decoder_operand_live setup.cs_next_var (Var ip)` by
    (irule abi_decoder_operand_live_mono >> qexists_tac `loop_st.cs_next_var` >> simp[]) >>
  `lookup_var ip a0 = SOME (n2w slot) /\ mload slot a0 = n2w j` by
    fs[eval_operand_def,mload_def] >>
  `eval_operand (Var ip) a0 = SOME (n2w slot) /\
   a0.vs_current_bb = setup.cs_current_bb /\ a0.vs_inst_idx = LENGTH setup.cs_current_insts /\
   child.cs_next_var <= ceiling.cs_next_var` by (simp[eval_operand_def] >> decide_tac) >>
  `abi_decoder_coherent ce env sf (ArrayT ty (Dynamic maxn)) (ArrayTV tv (Dynamic maxn)) /\
   vyper_decode_valid_enc (Array NONE (vyper_to_abi_type env ty)) (DROP p xs) /\
   abi_to_vyper env (ArrayT ty (Dynamic maxn))
     (dec (Array NONE (vyper_to_abi_type env ty)) (DROP p xs)) =
       SOME (ArrayV (DynArrayV vs))` by
    (qhdtm_assum `abi_valid_allocated_entry` mp_tac >>
     rewrite_tac[abi_valid_allocated_entry_def,cj 3 vyperABITheory.vyper_to_abi_type_def] >>
     strip_tac >> simp[]) >>
  `di = type_to_abi_dec_info sf ce ty /\
   abi_sz = abi_member_head_size (vyper_to_abi_type env ty) /\
   mem_sz = type_memory_bytes ce ty /\ mem_sz = type_memory_size tv` by
    (qpat_assum `abi_decoder_coherent ce env sf ty tv`
       (mp_tac o MATCH_MP abiDecoderCoherenceTheory.abi_decoder_coherent_header) >>
     qpat_assum `type_to_abi_dec_info _ _ (ArrayT _ _) = _` mp_tac >>
     simp_tac (srw_ss()) [cj 3 exprLoweringTheory.type_to_abi_dec_info_def,
                         abiDecoderCoherenceTheory.abi_decoder_header_def] >> metis_tac[]) >>
  `LENGTH xs = L` by
    (`mem_bytes_at B L s.vs_memory = xs` by
       fs[abi_malformed_entry_def,abi_malformed_allocated_window_def] >>
     metis_tac[valueEncodingPropsTheory.LENGTH_mem_bytes_at]) >>
  drule_all abi_valid_allocated_array_source_view >>
  disch_then (qx_choose_then `payload` strip_assume_tac) >>
  `payload = vs` by
    (qpat_assum `ArrayV (DynArrayV vs) = ArrayV (DynArrayV payload)` mp_tac >> simp[]) >>
  qpat_x_assum `payload = vs` SUBST_ALL_TAC >>
  `32+LENGTH vs*type_memory_size tv <= outsz /\
   (!k. k < LENGTH vs ==> d+32+k*type_memory_size tv+type_memory_size tv <= d+outsz)` by
    (irule abi_valid_allocated_array_output_bounds >>
     qpat_assum `abi_decoder_coherent _ _ _ (ArrayT _ _) _` (irule_at Any) >> simp[]) >>
  `d+32+j*mem_sz+type_memory_bytes ce ty <= d+outsz` by
    (qpat_assum `!k. k < LENGTH vs ==> d+32+k*type_memory_size tv+type_memory_size tv <= d+outsz`
       (qspec_then `j` (drule_then mp_tac)) >>
     qpat_assum `mem_sz = type_memory_size tv` SUBST1_TAC >>
     qpat_assum `mem_sz = type_memory_bytes ce ty` (SUBST1_TAC o SYM) >>
     qpat_assum `mem_sz = type_memory_size tv` SUBST1_TAC >>
     simp_tac bool_ss []) >>
  qabbrev_tac `childpos = p+32+(if dec_info_needs_offset di then
    abi_head_word (DROP (p+32+j*abi_sz) xs) else j*abi_sz)` >>
  `childpos = p+32+(if dec_info_needs_offset di then
    abi_head_word (DROP (p+32+j*abi_sz) xs) else j*abi_sz)` by
    simp[Abbr `childpos`] >>
  drule_all finite_array_child_position >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `dec_info_needs_offset di ==> 32 <= abi_sz` by
    (strip_tac >>
     `is_dynamic (vyper_to_abi_type env ty)` by
       metis_tac[abi_decoder_needs_offset_iff, abi_decoder_coherent_dynamic] >>
     simp[abi_member_head_size_def]) >>
  `FLOOKUP a0.vs_allocas inst.inst_id = SOME (slot,32) /\
   (!i. slot <= i /\ i < slot+32 ==> i NOTIN tn0.t_mem)` by
    (conj_tac
     >- (qpat_assum `a0.vs_allocas = s.vs_allocas` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
     qpat_assum `tn0.t_mem = tn.t_mem` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  `abi_decoder_operand_live loop_st.cs_next_var hi` by
    (irule abi_decoder_operand_live_mono >> qexists_tac `start.cs_next_var` >>
     simp_tac bool_ss [] >>
     qpat_assum `abi_malformed_entry _ _ _ _ _ _ start _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     simp_tac bool_ss [abi_malformed_entry_def,EVERY_DEF] >> strip_tac >>
     asm_simp_tac bool_ss []) >>
  `!op. abi_decoder_operand_live loop_st.cs_next_var op ==>
     op_prov G0 op = op_prov G op /\ op_taint tn0 op = op_taint tn op` by
    (Cases >> TRY (rename1 `abi_decoder_operand_live _ (Var x) ==> _` >>
       qpat_assum `!x. abi_decoder_operand_live loop_st.cs_next_var (Var x) ==> _`
         (qspec_then `x` mp_tac) >> simp[op_prov_def] >> NO_TAC) >>
     simp[op_prov_def,op_taint_def]) >>
  Q_TAC (fn tm => SUBGOAL_THEN tm (map_every assume_tac o CONJUNCTS))
    `abi_decode_end_operand G0 tn0 (Var source) hi /\
     (?base sz. FLOOKUP G0 source = SOME (base,sz) /\ 0 < sz)`
  >- (irule finite_array_end_site_frame >> qexistsl_tac [`G`,`tn`] >>
      qpat_assum `!op. abi_decoder_operand_live loop_st.cs_next_var op ==> _`
        (fn th => map_every (fn q => qspec_then q mp_tac th) [`Var source`,`hi`]) >>
      asm_simp_tac bool_ss [] >> rpt strip_tac >>
      asm_simp_tac bool_ss [] >>
      qexistsl_tac [`source_base`,`sz`] >> asm_simp_tac bool_ss []) >>
  `32+j*mem_sz+mem_sz <= outsz` by
    (qpat_assum `d+32+j*mem_sz+type_memory_bytes ce ty <= d+outsz` mp_tac >>
     qpat_assum `mem_sz = type_memory_bytes ce ty` (SUBST1_TAC o SYM) >>
     simp_tac bool_ss [GSYM ADD_ASSOC,LE_ADD_LCANCEL]) >>
  mp_tac (Q.INST [`st` |-> `setup`, `ready` |-> `child`,
    `s` |-> `a0`, `G` |-> `G0`, `tn` |-> `tn0`, `n` |-> `LENGTH (vs:value list)`,
    `counter` |-> `inst.inst_id`, `child_sites` |-> `abi_malformed_scratch_sites child child_end func`]
    finite_array_setup_child_joint_mode) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`b`,`GB`,`tnB`,`outB`,`childsrc`]
    (map_every assume_tac o CONJUNCTS)) >>
  `compile_abi_decode_to_buf (Var outB) (Var childsrc) MLOAD (Lit 0w) hi
     (type_to_abi_dec_info sf ce ty) child = ((),child_end)` by
    (map_every (fn p => qpat_assum p (SUBST1_TAC o SYM))
       [`FST (SND ops) = Var childsrc`,`SND (SND ops) = Var outB`,
        `di = type_to_abi_dec_info sf ce ty`] >> first_assum ACCEPT_TAC) >>
  `abi_valid_allocated_entry H ce env sf ty tv (EL j vs) ctx func cenv cx es
     child child_end (Lit 0w) hi (Var childsrc) (Var outB) B L xs childpos
     (d+32+j*mem_sz) dstid live ceiling b` by
    (pure_rewrite_tac[abi_valid_allocated_entry_def] >>
     qpat_assum `mem_sz = type_memory_bytes ce ty` (SUBST1_TAC o SYM) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `ptr_covers GB tnB outB b (type_memory_bytes ce ty)` by
    (qpat_assum `mem_sz = type_memory_bytes ce ty` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  `loop_st.cs_next_var <= child.cs_next_var` by
    (qpat_assum `setup.cs_next_var <= child.cs_next_var` mp_tac >>
     qpat_assum `setup.cs_next_var = loop_st.cs_next_var + 4` SUBST1_TAC >>
     simp_tac arith_ss []) >>
  `abi_decoder_operand_live child.cs_next_var (Var output) /\
   abi_decoder_operand_live child.cs_next_var (Var ip)` by
    (conj_tac >> irule abi_decoder_operand_live_mono >>
     qexists_tac `loop_st.cs_next_var` >> asm_simp_tac bool_ss []) >>
  `abi_decoder_operand_live child.cs_next_var (Var (STRING #"%" (toString setup.cs_next_var))) /\
   op_prov GB (Var (STRING #"%" (toString setup.cs_next_var))) = NONE /\
   op_taint tnB (Var (STRING #"%" (toString setup.cs_next_var))) = {}` by
    (qpat_assum `FST ops = Var _` (SUBST1_TAC o SYM) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `abi_decoder_operand_live child.cs_next_var (Var source)` by
    (irule abi_decoder_operand_live_mono >> qexists_tac `loop_st.cs_next_var` >> simp[]) >>
  `p <= L` by (qpat_assum `p+32 <= L` mp_tac >> simp_tac arith_ss []) >>
  mp_tac (Q.INST [`v` |-> `EL j (vs:value list)`,`q` |-> `childpos`,`cd` |-> `d+32+j*mem_sz`,
    `child_out` |-> `outB`,`G` |-> `GB`,`tn` |-> `tnB`,
    `iv` |-> `STRING #"%" (toString setup.cs_next_var)`] finite_array_decode_child_joint_mode) >>
  (impl_tac >- (BETA_TAC >> rule_assum_tac BETA_RULE >>
                rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`u`,`GU`,`tnU`] (map_every assume_tac o CONJUNCTS)) >>
  qhdtm_assum `abi_valid_allocated_post`
    (map_every assume_tac o CONJUNCTS o PURE_REWRITE_RULE [abi_valid_allocated_post_def]) >>
  `FLOOKUP b.vs_allocas inst.inst_id = SOME (slot,32)` by
    (qpat_assum `b.vs_allocas = a0.vs_allocas` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  Q_TAC (fn tm => SUBGOAL_THEN tm (qx_choose_then `cap` strip_assume_tac))
    `?cap. FLOOKUP b.vs_allocas live = SOME (B,cap) /\ L <= cap /\
           B+L < dimword (:256) /\ live <> inst.inst_id`
  >- (qpat_assum `b.vs_allocas = a0.vs_allocas` SUBST1_TAC >>
      qpat_assum `abi_malformed_entry _ _ _ _ _ _ setup sites _ live _ _ _ _ B L xs _ _ _ a0`
        (mp_tac o REWRITE_RULE [abi_malformed_entry_def,abi_malformed_allocated_window_def]) >>
      strip_tac >> qexists_tac `cap` >> simp_tac bool_ss [] >> metis_tac[]) >>
  `eval_operand (Var (STRING #"%" (toString setup.cs_next_var))) b = SOME (n2w j)` by
    (qpat_assum `FST ops = Var _` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  `!op. abi_decoder_operand_live loop_st.cs_next_var op ==>
     op <> Var (STRING #"%" (toString child_end.cs_next_var))` by
    (rpt strip_tac >>
     `loop_st.cs_next_var <= child_end.cs_next_var` by
       metis_tac[LESS_EQ_TRANS] >>
     metis_tac[abi_decoder_live_excludes_output]) >>
  qmatch_asmsub_abbrev_tac `lookup_block hdr func.fn_blocks = SOME hdr_bb` >>
  `phi_prefix_length hdr_bb.bb_instructions = 0` by
    simp[Abbr `hdr_bb`,abi_decode_position_header_insts_def,phi_prefix_length_def,mk_inst_def] >>
  qmatch_asmsub_abbrev_tac `lookup_block child_end.cs_current_bb func.fn_blocks = SOME tail_bb` >>
  `lookup_block u.vs_current_bb func.fn_blocks = SOME tail_bb /\
   tail_bb.bb_instructions = child_end.cs_current_insts ++
     abi_decode_backedge_insts child_end.cs_next_id (STRING #"%" (toString setup.cs_next_var))
       (STRING #"%" (toString child_end.cs_next_var)) (Var ip) hdr` by
    simp[Abbr `tail_bb`] >>
  qabbrev_tac `t = jump_to hdr (mstore slot (n2w (SUC j))
    (update_var (STRING #"%" (toString child_end.cs_next_var)) (n2w (SUC j)) u))` >>
  `t = jump_to hdr (mstore slot (n2w (SUC j))
    (update_var (STRING #"%" (toString child_end.cs_next_var)) (n2w (SUC j)) u))` by
    simp[Abbr `t`] >>
  `ip <> STRING #"%" (toString child_end.cs_next_var) /\
   source <> STRING #"%" (toString child_end.cs_next_var) /\
   output <> STRING #"%" (toString child_end.cs_next_var)` by
    (rpt conj_tac >> qpat_assum `!op. abi_decoder_operand_live loop_st.cs_next_var op ==> _`
       (fn th => irule (SIMP_RULE (srw_ss()) [] (Q.SPEC `Var x` th))) >> simp[]) >>
  drule_all (Q.INST [`p` |-> `p:num`] finite_array_child_backedge_at_mode) >>
  disch_then (mp_tac o SPEC_ALL) >>
  disch_then (qx_choosel_then [`Gstep`,`tnT`] (map_every assume_tac o CONJUNCTS)) >>
  `eval_operand (Var (STRING #"%" (toString setup.cs_next_var))) u = SOME (n2w j) /\
   eval_operand (Var ip) u = SOME (n2w slot)` by
    (qpat_assum `abi_malformed_resource_post _ _ _ _ _ child.cs_next_var _ _ b u`
       (strip_assume_tac o PURE_REWRITE_RULE [abi_malformed_resource_post_def]) >>
     metis_tac[]) >>
  `abi_decode_sim ctx func u t` by
    (`Var ip <> Var (STRING #"%" (toString child_end.cs_next_var))` by simp[] >>
     qpat_assum `eval_operand (Var (STRING #"%" _)) u = SOME (n2w j)`
       (mp_then (Pos (el 7)) drule_all abi_decode_backedge_sim) >>
     qpat_assum `t = jump_to _ _` SUBST1_TAC >>
     disch_then (qspec_then `ctx` mp_tac) >>
     `w2n (n2w slot:bytes32) = slot` by simp[w2n_n2w] >>
     qpat_assum `w2n (n2w slot:bytes32) = slot` (rewrite_tac o single)) >>
  `abi_valid_allocated_effect ctx func cenv cx es start.cs_next_var
     sites dstid d outsz s a0` by
    (pure_rewrite_tac[abi_valid_allocated_effect_def,abi_valid_allocated_frame_def] >>
     qpat_assum `a0.vs_memory = s.vs_memory` SUBST1_TAC >>
     qpat_assum `a0.vs_allocas = s.vs_allocas` SUBST1_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >> simp_tac bool_ss []) >>
  `abi_valid_allocated_effect ctx func cenv cx es setup.cs_next_var
     sites dstid d outsz a0 b` by
    (pure_rewrite_tac[abi_valid_allocated_effect_def,abi_valid_allocated_frame_def] >>
     qpat_assum `b.vs_memory = a0.vs_memory` SUBST1_TAC >>
     qpat_assum `b.vs_allocas = a0.vs_allocas` SUBST1_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >> simp_tac bool_ss []) >>
  `abi_valid_allocated_effect ctx func cenv cx es start.cs_next_var
     sites dstid d outsz a0 b` by
    (irule abi_valid_allocated_effect_weaken >>
     qpat_assum `abi_valid_allocated_effect _ _ _ _ _ setup.cs_next_var _ _ _ _ a0 b`
       (irule_at Any) >> simp[]) >>
  `abi_valid_allocated_effect ctx func cenv cx es start.cs_next_var
     sites dstid d outsz b u` by
    (pure_rewrite_tac[abi_valid_allocated_effect_def] >> conj_tac
     >- (irule abi_malformed_resource_weaken >>
         qpat_assum `abi_malformed_resource_post _ _ _ _ _ child.cs_next_var _ _ b u`
           (irule_at Any) >> conj_tac
         >- (irule LESS_EQ_TRANS >> qexists_tac `setup.cs_next_var` >>
             conj_tac >> first_assum ACCEPT_TAC) >>
         first_assum ACCEPT_TAC) >>
     reverse conj_tac >- first_assum ACCEPT_TAC >>
     irule abi_valid_allocated_frame_weaken >>
     qpat_assum `abi_valid_allocated_frame _ _ _ b u` (irule_at Any) >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp_tac arith_ss [])) >>
  `abi_valid_allocated_effect ctx func cenv cx es start.cs_next_var
     sites dstid d outsz s u` by
    (irule abi_valid_allocated_effect_trans >> qexists_tac `a0` >>
     conj_tac >- first_assum ACCEPT_TAC >>
     irule abi_valid_allocated_effect_trans >> qexists_tac `b` >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  `EVERY (value_has_type tv) vs` by
    (`value_has_type (ArrayTV tv (Dynamic maxn)) (ArrayV (DynArrayV vs))` by
       (irule (cj 1 abi_to_vyper_well_typed) >>
        qpat_assum `abi_to_vyper env (ArrayT _ _) _ = SOME (ArrayV _)` (irule_at Any) >>
        qpat_assum `abi_decoder_coherent _ _ _ (ArrayT _ _) _`
          (mp_tac o MATCH_MP abi_decoder_coherent_header) >>
        simp_tac bool_ss [abi_decoder_header_def]) >>
     pop_assum mp_tac >>
     simp_tac bool_ss [value_has_type_def, all_have_type_EVERY]) >>
  `EVERY (val_wf tv) vs` by
    (qpat_assum `abi_decoder_coherent ce env sf ty tv`
       (strip_assume_tac o MATCH_MP coherent_decoder_value_no_inf) >>
     rewrite_tac[EVERY_EL] >> gen_tac >> strip_tac >>
     irule (cj 1 valueEncodingTypingTheory.value_has_type_val_wf) >> fs[EVERY_EL] >>
     first_assum irule >> simp[]) >>
  `alloca_inv b` by
    (qpat_assum `abi_valid_allocated_entry H ce env sf ty tv (EL j vs) ctx func cenv cx es child child_end _ _ _ _ B L xs childpos _ dstid live ceiling b`
       (strip_assume_tac o PURE_REWRITE_RULE [abi_valid_allocated_entry_def,abi_malformed_entry_def]) >>
     drule_then (fn th => ACCEPT_TAC (CONJUNCT2 th)) stmt_state_rel_local_ptrs_alloca) >>
  `abi_valid_allocated_array_prefix tv vs j d b` by
    (pure_rewrite_tac[abi_valid_allocated_array_prefix_def] >>
     map_every (fn p => qpat_assum p SUBST1_TAC)
       [`b.vs_memory = a0.vs_memory`,`a0.vs_memory = s.vs_memory`] >>
     qpat_assum `abi_valid_allocated_array_prefix tv vs j d s`
       (ACCEPT_TAC o PURE_REWRITE_RULE [abi_valid_allocated_array_prefix_def])) >>
  `abi_valid_allocated_array_prefix tv vs (SUC j) d u` by
    (irule abi_valid_allocated_array_child_prefix >>
     qpat_assum `abi_valid_allocated_array_prefix tv vs j d b` (irule_at Any) >>
     qpat_assum `mem_sz = type_memory_size tv` (SUBST1_TAC o SYM) >>
     qpat_assum `abi_valid_allocated_frame (abi_malformed_scratch_sites child child_end func) _ _ b u`
       (irule_at Any) >>
     qpat_assum `abi_malformed_entry H ctx func cenv cx es start sites dstid live _ _ _ _ B L xs p d outsz s`
       (strip_assume_tac o PURE_REWRITE_RULE [abi_malformed_entry_def,abi_malformed_destination_def]) >>
     map_every (fn p => qpat_assum p SUBST1_TAC)
       [`b.vs_allocas = a0.vs_allocas`,`a0.vs_allocas = s.vs_allocas`] >>
     rename1 `FLOOKUP s.vs_allocas dstid = SOME (dst_base0,dst_cap0)` >>
     qpat_assum `FLOOKUP s.vs_allocas dstid = SOME _` (irule_at Any) >>
     `dstid NOTIN abi_malformed_scratch_sites child child_end func` by
       (qpat_assum `abi_malformed_scratch_sites child child_end func SUBSET sites`
          (mp_tac o PURE_REWRITE_RULE [SUBSET_DEF]) >>
        qpat_assum `dstid NOTIN sites` mp_tac >> metis_tac[]) >>
     `d + (j * mem_sz + 32) <= dst_base0 + dst_cap0` by
       (qpat_assum `!k. k < LENGTH vs ==> d + 32 + k * type_memory_size tv + _ <= _`
          (qspec_then `j` mp_tac) >>
        qpat_assum `mem_sz = type_memory_size tv` (SUBST1_TAC o SYM) >>
        qpat_assum `j < LENGTH vs` mp_tac >>
        qpat_assum `d + outsz <= dst_base0 + dst_cap0` mp_tac >>
        simp_tac arith_ss []) >>
     rpt conj_tac >> FIRST_PROVE
       [first_assum ACCEPT_TAC,
        qpat_assum `d + (j * mem_sz + 32) <= dst_base0 + dst_cap0` mp_tac >>
          simp_tac arith_ss [],
        qpat_assum `val_in_memory tv (EL j vs) _ u.vs_memory` mp_tac >>
          simp_tac bool_ss [AC ADD_ASSOC ADD_COMM]]) >>
  `32 + SUC j * type_memory_size tv <= outsz` by
    (qpat_assum `!k. k < LENGTH vs ==> d + 32 + k * type_memory_size tv + _ <= _`
       (qspec_then `j` mp_tac) >>
     qpat_assum `j < LENGTH vs` mp_tac >> simp_tac arith_ss [MULT]) >>
  `start.cs_next_var <= child_end.cs_next_var /\ child_end.cs_next_var < ceiling.cs_next_var` by
    (conj_tac >- metis_tac[LESS_EQ_TRANS] >>
     qpat_assum `en.cs_next_var = child_end.cs_next_var + 1` mp_tac >>
     qpat_assum `en.cs_next_var <= ceiling.cs_next_var` mp_tac >>
     simp_tac arith_ss []) >>
  `abi_valid_allocated_array_inv H ctx func cenv cx es start ceiling
     sites dstid live (Lit 0w) hi (Var source) (Var output) B L xs p d outsz
     (Var ip) slot inst q hdr tv vs origin (SUC j) t` by
    (qpat_assum `t = jump_to _ _` SUBST1_TAC >>
     irule abi_valid_allocated_array_backedge_advance >>
     qpat_assum `abi_valid_allocated_array_inv H ctx func cenv cx es start ceiling
       sites dstid live (Lit 0w) hi (Var source) (Var output) B L xs p d outsz
       (Var ip) slot inst q hdr tv vs origin j s` (irule_at Any) >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
       (qpat_assum `ip <> STRING #"%" _` mp_tac >> simp_tac (srw_ss()) []))) >>
  `?dst_base dst_cap. FLOOKUP b.vs_allocas dstid = SOME (dst_base,dst_cap) /\
              dst_base <= d /\ d + outsz <= dst_base+dst_cap /\ dstid NOTIN sites` by
    (qpat_assum `abi_malformed_entry H ctx func cenv cx es start sites dstid live _ _ _ _ B L xs p d outsz s`
       (strip_assume_tac o PURE_REWRITE_RULE [abi_malformed_entry_def,abi_malformed_destination_def]) >>
     map_every (fn p => qpat_assum p SUBST1_TAC)
       [`b.vs_allocas = a0.vs_allocas`,`a0.vs_allocas = s.vs_allocas`] >>
     goal_assum (drule_at Any) >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `FLOOKUP u.vs_allocas dstid = SOME (dst_base,dst_cap) /\
   FLOOKUP u.vs_allocas inst.inst_id = SOME (slot,32) /\ alloca_inv u` by
    (qpat_assum `abi_malformed_resource_post _ _ _ _ _ _ _ _ b u`
       (strip_assume_tac o PURE_REWRITE_RULE[abi_malformed_resource_post_def]) >>
     rpt conj_tac >> FIRST_PROVE
       [first_x_assum irule >> first_assum ACCEPT_TAC,
        drule_then ACCEPT_TAC abi_malformed_resource_post_alloca_inv]) >>
  `!a. d <= a /\ a < d+outsz ==> a < slot \/ slot+32 <= a` by
    (qx_gen_tac `byte` >> strip_tac >> spose_not_then strip_assume_tac >>
     `dst_base <= byte /\ byte < dst_base+dst_cap /\ slot <= byte /\ byte < slot+32` by
       (qpat_assum `dst_base <= d` mp_tac >> qpat_assum `d+outsz <= dst_base+dst_cap` mp_tac >>
        qpat_assum `d <= byte` mp_tac >> qpat_assum `byte < d+outsz` mp_tac >>
        qpat_assum `~(byte < slot)` mp_tac >> qpat_assum `~(slot+32 <= byte)` mp_tac >>
        simp_tac arith_ss []) >>
     `dstid = inst.inst_id` by
       (irule (cj 1 frameActivationSeparationTheory.alloca_inv_byte_unique) >>
        qpat_assum `FLOOKUP u.vs_allocas dstid = SOME (dst_base,dst_cap)` (irule_at Any) >>
        qpat_assum `FLOOKUP u.vs_allocas inst.inst_id = SOME (slot,32)` (irule_at Any) >>
        qexists_tac `byte` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     qpat_assum `abi_valid_allocated_array_inv H ctx func cenv cx es start ceiling
       sites dstid live (Lit 0w) hi (Var source) (Var output) B L xs p d outsz
       (Var ip) slot inst q hdr tv vs origin j s`
       (strip_assume_tac o PURE_REWRITE_RULE[abi_valid_allocated_array_inv_def]) >>
     qpat_assum `inst.inst_id IN sites` mp_tac >>
     qpat_assum `dstid NOTIN sites` mp_tac >>
     qpat_assum `dstid = inst.inst_id` SUBST1_TAC >> simp_tac bool_ss []) >>
  `!byte. d <= byte /\ byte < d+32+j*mem_sz ==>
          ~(d+32+j*mem_sz <= byte /\ byte < d+32+j*mem_sz+type_memory_bytes ce ty) /\
          ~abi_malformed_site_range (abi_malformed_scratch_sites child child_end func) b u byte 1` by
    (qx_gen_tac `byte` >> strip_tac >> conj_tac >-
       (qpat_assum `byte < d+32+j*mem_sz` mp_tac >> simp_tac arith_ss []) >>
     strip_tac >>
     `dstid NOTIN abi_malformed_scratch_sites child child_end func` by
       (qpat_assum `abi_malformed_scratch_sites child child_end func SUBSET sites`
          (mp_tac o PURE_REWRITE_RULE[SUBSET_DEF]) >>
        qpat_assum `dstid NOTIN sites` mp_tac >> metis_tac[]) >>
     `dst_cap <= dst_cap` by simp[] >>
     `dst_base+dst_cap <= byte \/ byte+1 <= dst_base` by
       (irule abiMalformedSiteFrameTheory.abi_malformed_site_range_protected >>
        qpat_assum `FLOOKUP b.vs_allocas dstid = SOME (dst_base,dst_cap)` (irule_at Any) >>
        qpat_assum `abi_malformed_site_range (abi_malformed_scratch_sites child child_end func) b u byte 1` (irule_at Any) >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
     FIRST [qpat_assum `dst_base+dst_cap <= byte` mp_tac,
            qpat_assum `byte+1 <= dst_base` mp_tac] >>
     map_every (fn p => qpat_assum p mp_tac)
       [`dst_base <= d`,
        `d+outsz <= dst_base+dst_cap`, `d <= byte`, `byte < d+32+j*mem_sz`,
        `32 + SUC j * type_memory_size tv <= outsz`] >>
     qpat_assum `mem_sz = type_memory_size tv` (SUBST1_TAC o SYM) >>
     simp_tac arith_ss [MULT]) >>
  `!byte. d <= byte /\ byte < d+outsz ==>
     mem_bytes_at byte 1 t.vs_memory = mem_bytes_at byte 1 u.vs_memory /\
     (byte IN tnT.t_mem <=> byte IN tnU.t_mem)` by
    (qx_gen_tac `byte` >> strip_tac >>
     Q_TAC (fn tm => SUBGOAL_THEN tm assume_tac) `byte < slot \/ slot+32 <= byte`
     >- (qpat_assum `!a. d <= a /\ _ ==> a < slot \/ _`
           (qspec_then `byte` mp_tac) >> asm_simp_tac bool_ss []) >>
     conj_tac >-
       (qpat_assum `t = jump_to _ _` SUBST1_TAC >>
        simp_tac (srw_ss()) [jump_to_def] >>
        drule abiDecodeStaticPropsTheory.mem_bytes_at_mstore_outside >>
        simp_tac (srw_ss()) [update_var_def]) >>
     qpat_assum `!i. i < slot \/ _ ==> (i IN tnT.t_mem <=> _)`
       (qspec_then `byte` mp_tac) >> asm_simp_tac bool_ss []) >>
  `!byte. d <= byte /\ byte < d+32+j*mem_sz ==>
     mem_bytes_at byte 1 u.vs_memory = mem_bytes_at byte 1 s.vs_memory /\
     (byte IN tnU.t_mem <=> byte IN tn.t_mem)` by
    (qx_gen_tac `byte` >> strip_tac >>
     qpat_assum `!i. d <= i /\ i < d+32+j*mem_sz ==> _`
       (qspec_then `byte` mp_tac) >>
     (impl_tac >- asm_simp_tac bool_ss []) >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     conj_tac >-
       (map_every (fn p => qpat_assum p (SUBST1_TAC o SYM))
          [`a0.vs_memory = s.vs_memory`,`b.vs_memory = a0.vs_memory`] >>
        irule abi_valid_allocated_frame_slice >>
        qpat_assum `abi_valid_allocated_frame _ _ _ b u` (irule_at Any) >>
        `!i. byte <= i /\ i < byte+1 ==> i = byte` by simp_tac arith_ss [] >>
        gen_tac >> strip_tac >>
        qpat_assum `!i. byte <= i /\ i < byte+1 ==> _` drule_all >>
        disch_then SUBST1_TAC >> conj_tac >> first_assum ACCEPT_TAC) >>
     map_every (fn p => qpat_assum p (SUBST1_TAC o SYM))
       [`tn0.t_mem = tn.t_mem`,`tnB.t_mem = tn0.t_mem`] >>
     qpat_assum `!a. _ /\ ~abi_malformed_site_range _ b u a 1 ==> _`
       (qspec_then `byte` irule) >> conj_tac >> first_assum ACCEPT_TAC) >>
  `!byte. d <= byte /\ byte < d+32+j*mem_sz ==>
     mem_bytes_at byte 1 t.vs_memory = mem_bytes_at byte 1 s.vs_memory /\
     (byte IN tnT.t_mem <=> byte IN tn.t_mem)` by
    (qx_gen_tac `byte` >> strip_tac >>
     `byte < d+outsz` by
       (map_every (fn p => qpat_assum p mp_tac)
          [`byte < d+32+j*mem_sz`,`32 + SUC j * type_memory_size tv <= outsz`] >>
        qpat_assum `mem_sz = type_memory_size tv` (SUBST1_TAC o SYM) >>
        simp_tac arith_ss [MULT]) >>
     MAP_EVERY (fn p => qpat_assum p (qspec_then `byte` mp_tac) >>
       (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >>
       disch_then (map_every assume_tac o CONJUNCTS))
       [`!i. d <= i /\ i < d+outsz ==> _`,
        `!i. d <= i /\ i < d+32+j*mem_sz ==>
           mem_bytes_at i 1 u.vs_memory = _ /\ _`] >>
     conj_tac >- metis_tac[] >>
     qpat_assum `(byte IN tnT.t_mem) = _` (SUBST1_TAC) >> first_assum ACCEPT_TAC) >>
  `!byte. d <= byte /\ byte < d+32 ==> byte NOTIN tnT.t_mem` by
    (drule representationCleanPtrTheory.robust_mem_word_at_clean >>
     disch_then (fn th => qx_gen_tac `byte` >> strip_tac >> qspec_then `byte` mp_tac th) >>
     (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >>
     qpat_assum `!i. d <= i /\ i < d+32+j*mem_sz ==>
         mem_bytes_at i 1 t.vs_memory = _ /\ _` (qspec_then `byte` mp_tac) >>
     (impl_tac >- (qpat_assum `byte < d+32` mp_tac >>
        qpat_assum `d <= byte` mp_tac >> simp_tac arith_ss [])) >>
     simp_tac bool_ss []) >>
  `!m. mem_agree_outside tnT.t_mem t.vs_memory m ==>
     mem_word_at d m = n2w (LENGTH vs)` by
    (qx_gen_tac `m` >> disch_tac >>
     `mem_bytes_at d 32 m = mem_bytes_at d 32 t.vs_memory` by
       (irule abiDecodeStaticPropsTheory.mem_bytes_at_bytewise >>
        qpat_assum `mem_agree_outside tnT.t_mem t.vs_memory m`
          (mp_tac o REWRITE_RULE [bodyPtrDefsTheory.mem_agree_outside_def]) >>
        qpat_assum `!i. d <= i /\ _ ==> i NOTIN tnT.t_mem` mp_tac >> metis_tac[]) >>
     qpat_assum `abi_valid_allocated_array_inv H ctx func cenv cx es start ceiling
        sites dstid live (Lit 0w) hi (Var source) (Var output) B L xs p d outsz
        (Var ip) slot inst q hdr tv vs origin (SUC j) t`
       (mp_tac o CONJUNCT1 o CONJUNCT2 o CONJUNCT1 o CONJUNCT2 o
        PURE_REWRITE_RULE [abi_valid_allocated_array_inv_def,abi_valid_allocated_array_prefix_def]) >>
     qpat_assum `mem_bytes_at d 32 m = _` (fn th =>
       simp_tac bool_ss [abiStaticAggregatePropsTheory.mem_word_at_bytes,th])) >>
  `!k tm before.
     k < LENGTH vs /\
     (!byte. d+32+k*type_memory_size tv <= byte /\
             byte < d+32+k*type_memory_size tv+type_memory_size tv ==>
        mem_bytes_at byte 1 t.vs_memory = mem_bytes_at byte 1 before /\
        (byte IN tnT.t_mem <=> byte IN tm)) /\
     (!m. mem_agree_outside tm before m ==>
          val_in_memory tv (EL k vs) (d+32+k*type_memory_size tv) m) ==>
     !m. mem_agree_outside tnT.t_mem t.vs_memory m ==>
         val_in_memory tv (EL k vs) (d+32+k*type_memory_size tv) m` by
    (map_every qx_gen_tac [`k`,`tm`,`before`] >> strip_tac >>
     `val_wf tv (EL k vs)` by
       (qpat_assum `EVERY (val_wf tv) vs` (qspec_then `k` match_mp_tac o REWRITE_RULE[EVERY_EL]) >>
        first_assum ACCEPT_TAC) >>
     qx_gen_tac `m` >> disch_tac >>
     irule robustCopyTransportPtrTheory.robust_val_in_memory_copy_transport >>
     qpat_assum `mem_agree_outside tnT.t_mem t.vs_memory m` (irule_at Any) >>
     qexistsl [`tm`,`d+32+k*type_memory_size tv`,`type_memory_size tv`,`before`] >>
     rpt conj_tac
     >- first_assum ACCEPT_TAC
     >- first_assum ACCEPT_TAC
     >- (qx_gen_tac `i` >> disch_tac >>
         qpat_assum `!byte. _ ==> mem_bytes_at byte 1 t.vs_memory = mem_bytes_at byte 1 before /\ _`
           (qspec_then `d+32+k*type_memory_size tv+i` mp_tac) >>
         qpat_assum `i < type_memory_size tv` mp_tac >> simp_tac arith_ss [])
     >- (irule exprSimPropsTheory.val_footprint_le >> first_assum ACCEPT_TAC) >>
     irule abiDecodeStaticPropsTheory.mem_bytes_at_bytewise >>
     qx_gen_tac `byte` >> strip_tac >>
     qpat_assum `!byte. _ ==> mem_bytes_at byte 1 t.vs_memory = mem_bytes_at byte 1 before /\ _`
       (qspec_then `byte` mp_tac) >>
     (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >> simp_tac bool_ss []) >>
  `!k m. k < SUC j /\ mem_agree_outside tnT.t_mem t.vs_memory m ==>
     val_in_memory tv (EL k vs) (d+32+k*type_memory_size tv) m` by
    (map_every qx_gen_tac [`k`,`m`] >> strip_tac >>
     Cases_on `k < j` >-
       (`SUC k * type_memory_size tv <= j * type_memory_size tv` by
          (simp_tac bool_ss [LE_MULT_RCANCEL] >>
           qpat_assum `k < j` mp_tac >> simp_tac arith_ss []) >>
        qpat_assum `!k tm before. _ ==> !m. mem_agree_outside tnT.t_mem t.vs_memory m ==> _`
          (qspecl_then [`k`,`tn.t_mem`,`s.vs_memory`] mp_tac) >>
        (impl_tac >-
          (conj_tac >-
             (map_every (fn p => qpat_assum p mp_tac)
               [`k < j`,`j < LENGTH vs`] >> simp_tac arith_ss []) >>
           conj_tac >-
             (qx_gen_tac `byte` >> strip_tac >>
              qpat_assum `!byte. d <= byte /\ byte < d+32+j*mem_sz ==>
                  mem_bytes_at byte 1 t.vs_memory = mem_bytes_at byte 1 s.vs_memory /\ _`
                (qspec_then `byte` irule) >>
              map_every (fn p => qpat_assum p mp_tac)
                [`SUC k * type_memory_size tv <= j * type_memory_size tv`,
                 `byte < d+32+k*type_memory_size tv+type_memory_size tv`,
                 `d+32+k*type_memory_size tv <= byte`] >>
              qpat_assum `mem_sz = type_memory_size tv` SUBST1_TAC >>
              simp_tac bool_ss [MULT] >>
              map_every qabbrev_tac [`ki = k*type_memory_size tv`,
                `ji = j*type_memory_size tv`,`sz = type_memory_size tv`] >>
              simp_tac arith_ss []) >>
           qx_gen_tac `mem` >> disch_tac >>
           qpat_assum `!k m. k < j /\ mem_agree_outside tn.t_mem s.vs_memory m ==> _`
             (qspecl_then [`k`,`mem`] irule) >> conj_tac >> first_assum ACCEPT_TAC)) >>
        disch_then (qspec_then `m` irule) >> first_assum ACCEPT_TAC) >>
     `k = j` by (map_every (fn p => qpat_assum p mp_tac)
       [`~(k < j)`,`k < SUC j`] >> simp_tac arith_ss []) >>
     qpat_assum `k = j` SUBST1_TAC >>
     qpat_assum `!k tm before. _ ==> !m. mem_agree_outside tnT.t_mem t.vs_memory m ==> _`
       (qspecl_then [`j`,`tnU.t_mem`,`u.vs_memory`] mp_tac) >>
     (impl_tac >-
       (conj_tac >- first_assum ACCEPT_TAC >>
        conj_tac >-
          (qx_gen_tac `byte` >> strip_tac >>
           qpat_assum `!byte. d <= byte /\ byte < d+outsz ==>
             mem_bytes_at byte 1 t.vs_memory = mem_bytes_at byte 1 u.vs_memory /\ _`
             (qspec_then `byte` irule) >>
           map_every (fn p => qpat_assum p mp_tac)
             [`32 + SUC j * type_memory_size tv <= outsz`,
              `byte < d+32+j*type_memory_size tv+type_memory_size tv`,
              `d+32+j*type_memory_size tv <= byte`] >> simp_tac arith_ss [MULT]) >>
        qpat_assum `mem_sz = type_memory_size tv` (SUBST1_TAC o SYM) >>
        first_assum ACCEPT_TAC)) >>
     disch_then (qspec_then `m` irule) >> first_assum ACCEPT_TAC) >>
  `!x. abi_decoder_operand_live loop_st.cs_next_var (Var x) ==>
     FLOOKUP Gstep x = FLOOKUP G0 x /\
     op_taint tnT (Var x) = op_taint tn0 (Var x)` by
    (qx_gen_tac `x` >> disch_tac >>
     `abi_decoder_operand_live setup.cs_next_var (Var x)` by
       (irule abi_decoder_operand_live_mono >>
        qexists_tac `loop_st.cs_next_var` >> simp[]) >>
     `abi_decoder_operand_live child.cs_next_var (Var x)` by
       (irule abi_decoder_operand_live_mono >>
        qexists_tac `loop_st.cs_next_var` >> simp[]) >>
     `x <> STRING #"%" (toString child_end.cs_next_var)` by
       (qpat_assum `!op. abi_decoder_operand_live loop_st.cs_next_var op ==> op <> _`
          (qspec_then `Var x` mp_tac) >> simp[]) >>
     qpat_assum `!x. _ ==> lookup_var x t = _ /\ _`
       (qspec_then `x` mp_tac) >>
     qpat_assum `!x. _ ==> FLOOKUP GU x = _ /\ _`
       (qspec_then `x` mp_tac) >>
     qpat_assum `!x. _ ==> lookup_var x b = _ /\ _`
       (qspec_then `x` mp_tac) >> simp[]) >>
  `!op. abi_decoder_operand_live loop_st.cs_next_var op ==>
      op_prov Gstep op = op_prov G op /\ op_taint tnT op = op_taint tn op` by
    (qx_gen_tac `op` >> disch_tac >>
     qpat_assum `!op. _ ==> op_prov G0 op = _ /\ _`
       (qspec_then `op` mp_tac) >>
     Cases_on `op` >> simp[op_prov_def,op_taint_def] >>
     qpat_assum `!x. _ ==> FLOOKUP Gstep x = _ /\ _` mp_tac >>
     simp[op_taint_def]) >>
  Q_TAC (fn tm => SUBGOAL_THEN tm (map_every assume_tac o CONJUNCTS))
    `abi_decode_end_operand Gstep tnT (Var source) hi /\
     (?base sz. FLOOKUP Gstep source = SOME (base,sz) /\ 0 < sz)`
  >- (irule finite_array_end_site_frame >> qexistsl_tac [`G`,`tn`] >>
      qpat_assum `!op. _ ==> op_prov Gstep op = _ /\ _`
        (fn th => map_every (fn q => qspec_then q mp_tac th) [`Var source`,`hi`]) >>
      asm_simp_tac bool_ss [] >> rpt strip_tac >>
      asm_simp_tac bool_ss [] >>
      qexistsl_tac [`source_base`,`sz`] >> asm_simp_tac bool_ss []) >>
  `LENGTH vs - SUC j < v` by
    (map_every (fn p => qpat_assum p mp_tac)
       [`v = LENGTH vs - j`,`j < LENGTH vs`] >> simp_tac arith_ss []) >>
  `SUC j <= LENGTH vs` by
    (qpat_assum `j < LENGTH vs` mp_tac >> simp_tac arith_ss []) >>
  qpat_assum `!m. m < v ==> _` (qspec_then `LENGTH vs - SUC j` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`vs`,`SUC j`] mp_tac) >>
  (impl_tac >- REFL_TAC) >>
  ntac 5 (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`t`,`Gstep`,`tnT`] mp_tac) >>
  ntac 13 (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `h` (qx_choose_then `GH` (qx_choose_then `tnH` strip_assume_tac))) >>
  `!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK h,GH,tnH)` by
    (map_every qx_gen_tac [`D`,`explicit`] >>
     map_every (fn p =>
       irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >>
       qpat_assum p (qspecl_then [`D`,`explicit`] (irule_at Any)))
       [`!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK a0,G0,tn0)`,
        `!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (a0,G0,tn0) [] (OK b,GB,tnB)`,
        `!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (b,GB,tnB) [] (OK u,GU,tnU)`,
        `!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (u,GU,tnU) [] (OK t,Gstep,tnT)`] >>
     qpat_assum `!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (t,Gstep,tnT) [] (OK h,GH,tnH)`
       (qspecl_then [`D`,`explicit`] ACCEPT_TAC)) >>
  qexistsl_tac [`h`,`GH`,`tnH`] >>
  `t.vs_accounts = u.vs_accounts /\ t.vs_transient = u.vs_transient /\
   t.vs_call_ctx = u.vs_call_ctx /\ t.vs_immutables = u.vs_immutables` by
    (qpat_assum `t = jump_to _ _` SUBST1_TAC >>
     simp[NoAsms,jump_to_def,mstore_def,update_var_def]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (irule abiDecoderLoopTheory.abi_decode_sim_trans >> qexists_tac `a0` >>
      conj_tac >- first_assum ACCEPT_TAC >>
      irule abiDecoderLoopTheory.abi_decode_sim_trans >> qexists_tac `b` >>
      conj_tac >- first_assum ACCEPT_TAC >>
      irule abiDecoderLoopTheory.abi_decode_sim_trans >> qexists_tac `u` >>
      conj_tac >- first_assum ACCEPT_TAC >>
      irule abiDecoderLoopTheory.abi_decode_sim_trans >> qexists_tac `t` >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  TRY (goal_term (fn tm =>
    if boolSyntax.is_eq tm then asm_simp_tac bool_ss [] >> NO_TAC else NO_TAC)) >>
  all_tac >-
    (`t.vs_alloca_next <= h.vs_alloca_next` by
       (qpat_assum `!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (t,Gstep,tnT) [] (OK h,GH,tnH)`
          (mp_tac o SPEC_ALL) >>
        disch_then (mp_tac o CONJUNCT2 o MATCH_MP gas_origin_ptr_path_projections) >>
        disch_then (mp_tac o MATCH_MP fragGasPathPtrTheory.gas_path_ptr_erase) >>
        disch_then (mp_tac o MATCH_MP bodyMemBopRestWordPathTheory.rest_word_path_frontier) >>
        simp_tac bool_ss []) >>
     `t.vs_allocas = u.vs_allocas /\ t.vs_alloca_next = u.vs_alloca_next` by
       (qpat_assum `t = jump_to _ _` SUBST1_TAC >>
        simp[NoAsms,jump_to_def,mstore_def,update_var_def]) >>
     `b.vs_allocas = s.vs_allocas /\ b.vs_alloca_next = s.vs_alloca_next` by
       (conj_tac
        >- (qpat_assum `b.vs_allocas = a0.vs_allocas` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
        qpat_assum `b.vs_alloca_next = a0.vs_alloca_next` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
     `s.vs_alloca_next <= t.vs_alloca_next` by
       (qpat_assum `t.vs_alloca_next = u.vs_alloca_next` SUBST1_TAC >>
        qpat_assum `b.vs_alloca_next = s.vs_alloca_next` (SUBST1_TAC o SYM) >>
        qpat_assum `abi_malformed_resource_post _ _ _ _ _ child.cs_next_var _ _ b u`
          (mp_tac o PURE_REWRITE_RULE [abi_malformed_resource_post_def]) >> simp_tac bool_ss []) >>
     `alloca_inv t` by
       (rewrite_tac[alloca_inv_def,allocas_non_overlapping_def,alloca_next_valid_def] >>
        map_every (fn p => qpat_assum p SUBST1_TAC)
          [`t.vs_allocas = u.vs_allocas`,`t.vs_alloca_next = u.vs_alloca_next`] >>
        qpat_assum `alloca_inv u` (mp_tac o PURE_REWRITE_RULE
          [alloca_inv_def,allocas_non_overlapping_def,alloca_next_valid_def]) >>
        simp_tac bool_ss []) >>
     `!id base size. FLOOKUP t.vs_allocas id = SOME (base,size) ==>
        FLOOKUP s.vs_allocas id = SOME (base,size) \/ s.vs_alloca_next <= base` by
       (qpat_assum `t.vs_allocas = u.vs_allocas` SUBST1_TAC >>
        qpat_assum `abi_valid_allocated_effect _ _ _ _ _ _ _ _ _ _ s u`
          (mp_tac o PURE_REWRITE_RULE [abi_valid_allocated_effect_def]) >> simp_tac bool_ss []) >>
     qx_gen_tac `byte` >> disch_then (CONJUNCTS_THEN assume_tac) >>
     `~abi_malformed_site_range sites t h byte 1` by
       (strip_tac >>
        qpat_x_assum `abi_malformed_site_range sites t h byte 1`
          (DISJ_CASES_THEN2 (qx_choosel_then [`site_id`,`site_base`,`site_sz`] strip_assume_tac)
            strip_assume_tac o PURE_REWRITE_RULE [abiMalformedSiteFrameTheory.abi_malformed_site_range_def]) >>
        qpat_x_assum `~abi_malformed_site_range sites s h byte 1` mp_tac >>
        simp_tac bool_ss [] >>
        rewrite_tac[abiMalformedSiteFrameTheory.abi_malformed_site_range_def]
        >- (`site_base+site_sz <= t.vs_alloca_next` by
              (irule alloca_site_registered_below >> conj_tac
               >- first_assum ACCEPT_TAC >>
               qexists_tac `site_id` >> first_assum ACCEPT_TAC) >>
            qpat_assum `!id b sz. FLOOKUP t.vs_allocas id = SOME (b,sz) ==> _`
              (qspecl_then [`site_id`,`site_base`,`site_sz`] mp_tac) >>
            (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac
            >- (disj1_tac >> qexistsl_tac [`site_id`,`site_base`,`site_sz`] >>
                conj_tac >- first_assum ACCEPT_TAC >>
                conj_tac >- first_assum ACCEPT_TAC >>
                conj_tac >> first_assum ACCEPT_TAC) >>
            disj2_tac >>
            map_every (fn p => qpat_assum p mp_tac)
              [`s.vs_alloca_next <= site_base`,`site_base <= byte`, `byte + 1 <= site_base+site_sz`,
               `site_base+site_sz <= t.vs_alloca_next`,`t.vs_alloca_next <= h.vs_alloca_next`] >>
            simp_tac arith_ss []) >>
        disj2_tac >>
        map_every (fn p => qpat_assum p mp_tac)
          [`s.vs_alloca_next <= t.vs_alloca_next`, `t.vs_alloca_next <= byte`,
           `byte+1 <= h.vs_alloca_next`] >> simp_tac arith_ss []) >>
     `~abi_malformed_site_range (abi_malformed_scratch_sites child child_end func) b u byte 1` by
       (qpat_assum `~abi_malformed_site_range sites s h byte 1` mp_tac >>
        qpat_assum `abi_malformed_scratch_sites child child_end func SUBSET sites` mp_tac >>
        qpat_assum `t.vs_alloca_next <= h.vs_alloca_next` mp_tac >>
        simp_tac bool_ss [abiMalformedSiteFrameTheory.abi_malformed_site_range_def,SUBSET_DEF] >>
        map_every (fn p => qpat_assum p SUBST1_TAC)
          [`b.vs_allocas = s.vs_allocas`,`b.vs_alloca_next = s.vs_alloca_next`] >>
        qpat_assum `t.vs_alloca_next = u.vs_alloca_next` (SUBST1_TAC o SYM) >>
        POP_ASSUM_LIST (K ALL_TAC) >>
        disch_tac >> disch_tac >> disch_then (CONJUNCTS_THEN assume_tac) >>
        conj_tac >- metis_tac[] >>
        map_every (fn p => qpat_assum p mp_tac)
          [`t.vs_alloca_next <= h.vs_alloca_next`,
           `~(s.vs_alloca_next <= byte) \/ ~(byte+1 <= h.vs_alloca_next)`] >>
        numLib.ARITH_TAC) >>
     `byte < slot \/ slot+32 <= byte` by
       (spose_not_then strip_assume_tac >>
        qpat_x_assum `~abi_malformed_site_range sites s h byte 1` mp_tac >>
        simp_tac bool_ss [abiMalformedSiteFrameTheory.abi_malformed_site_range_def] >>
        disj1_tac >> qexistsl_tac [`inst.inst_id`,`slot`,`32`] >>
        map_every (fn p => qpat_assum p mp_tac)
          [`inst.inst_id IN sites`,`FLOOKUP s.vs_allocas inst.inst_id = SOME (slot,32)`,
           `~(byte < slot)`, `~(slot+32 <= byte)`] >>
        simp_tac arith_ss []) >>
     `~(d+32+j*mem_sz <= byte /\ byte < d+32+j*mem_sz+type_memory_bytes ce ty)` by
       (map_every (fn p => qpat_assum p mp_tac)
         [`d+32+j*mem_sz+type_memory_bytes ce ty <= d+outsz`,
          `~(d <= byte) \/ ~(byte < d + type_memory_bytes ce (ArrayT ty (Dynamic maxn)))`] >>
        qpat_assum `outsz = _` SUBST1_TAC >> simp_tac arith_ss []) >>
     qpat_assum `!a. _ /\ ~abi_malformed_site_range sites t h a 1 ==> _`
       (qspec_then `byte` mp_tac) >>
     (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >>
     qpat_assum `!a. _ /\ ~abi_malformed_site_range _ b u a 1 ==> _`
       (qspec_then `byte` mp_tac) >>
     (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >>
     qpat_assum `!a. a < slot \/ _ ==> (a IN tnT.t_mem <=> _)`
       (qspec_then `byte` mp_tac) >>
     (impl_tac >- asm_simp_tac bool_ss []) >>
     map_every (fn p => qpat_assum p SUBST1_TAC)
       [`tnB.t_mem = tn0.t_mem`,`tn0.t_mem = tn.t_mem`] >>
     tautLib.TAUT_TAC) >>
  qx_gen_tac `x` >> disch_tac >>
  `abi_decoder_operand_live loop_st.cs_next_var (Var x)` by
    (irule abi_decoder_operand_live_mono >>
     qexists_tac `start.cs_next_var` >> simp[]) >>
  `x <> STRING #"%" (toString child_end.cs_next_var)` by
    (qpat_assum `!op. abi_decoder_operand_live loop_st.cs_next_var op ==> op <> _`
       (qspec_then `Var x` mp_tac) >> simp[]) >>
  qpat_assum `!x. abi_decoder_operand_live start.cs_next_var (Var x) ==>
    (!w. lookup_var x t = SOME w ==> lookup_var x h = SOME w) /\
    FLOOKUP GH x = FLOOKUP Gstep x /\ op_taint tnH (Var x) = op_taint tnT (Var x)`
    (qspec_then `x` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!op. abi_decoder_operand_live loop_st.cs_next_var op ==>
    op_prov Gstep op = op_prov G op /\ op_taint tnT op = op_taint tn op`
    (qspec_then `Var x` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  simp_tac bool_ss [op_prov_def] >> strip_tac >>
  `lookup_var x t = lookup_var x u` by
    (qpat_assum `!x. _ ==> lookup_var x t = lookup_var x u /\ _`
       (qspec_then `x` mp_tac) >> simp[]) >>
  simp[] >> qx_gen_tac `w` >> disch_tac >>
  `eval_operand (Var x) u = SOME w` by
    (qpat_assum `abi_valid_allocated_effect _ _ _ _ _ _ _ _ _ _ s u`
       (strip_assume_tac o PURE_REWRITE_RULE [abi_valid_allocated_effect_def]) >>
     qpat_assum `abi_malformed_resource_post _ _ _ _ _ start.cs_next_var _ _ s u`
       (mp_tac o PURE_REWRITE_RULE [abi_malformed_resource_post_def]) >>
     disch_then (fn th => irule (List.last (CONJUNCTS th))) >> simp[eval_operand_def]) >>
  qpat_assum `!w. lookup_var x t = SOME w ==> lookup_var x h = SOME w`
    (qspec_then `w` irule) >>
  qpat_assum `lookup_var x t = lookup_var x u` SUBST1_TAC >>
  qpat_assum `eval_operand (Var x) u = SOME w`
    (ACCEPT_TAC o REWRITE_RULE [eval_operand_def])
QED

Finalise abi_valid_allocated_finite_loop_joint_mode

Theorem abi_valid_allocated_finite_loop_joint:
  abi_decoder_coherent ce env sf ty tv /\
  ((\ce env sf ty tv.
     !v ctx func cenv cx es st en source hi output B L xs p d dstid live ceiling s H0.
     abi_valid_allocated_entry H0 ce env sf ty tv v ctx func cenv cx es
       st en (Lit 0w) hi (Var source) (Var output) B L xs p d dstid live ceiling s ==>
     !G tn PG lo.
     abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
     ptr_covers G tn output s (type_memory_bytes ce ty) /\
     (?source_base sz. FLOOKUP G source = SOME (source_base,sz) /\ 0 < sz) /\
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
     alloca_history func u /\ allocas_from lo u /\ lo <= u.vs_alloca_next) ce env sf ty tv) /\
  type_to_abi_dec_info sf ce (ArrayT ty (Dynamic maxn)) =
    DecDynArray di abi_sz mem_sz dyn maxn /\
  (dyn \/ dec_info_needs_clamp di) /\
  abi_decode_memory_array_loop_init (Var output) (Var source) (Lit 0w) hi maxn abi_sz
      start = ((Var ip,cnt),loop_st) /\
  compile_abi_decode_dyn_loop (Var output) (Var source) MLOAD (Lit 0w) hi
    di abi_sz mem_sz (Var ip) cnt loop_st = ((),en) /\
  abi_decoder_operand_live loop_st.cs_next_var (Var ip) /\
  hdr = fresh_label_output "dec_dyn_hdr" loop_st.cs_next_label /\
  inst = mk_inst (loop_st.cs_next_id-2) ALLOCA [Lit 32w] [q] /\
  fn_has_code start en func /\ fn_inst_ids_distinct func /\
  en.cs_next_var <= ceiling.cs_next_var /\
  abi_malformed_scratch_sites start en func SUBSET sites /\
  abi_valid_allocated_array_inv H ctx func cenv cx es start ceiling
    sites dstid live (Lit 0w) hi (Var source) (Var output) B L xs p d outsz
    (Var ip) slot inst q hdr tv vs origin j s /\
  abi_valid_allocated_entry H ce env sf (ArrayT ty (Dynamic maxn))
    (ArrayTV tv (Dynamic maxn)) (ArrayV (DynArrayV vs)) ctx func cenv cx es
    start en (Lit 0w) hi (Var source) (Var output) B L xs p d dstid live ceiling origin /\
  outsz = type_memory_bytes ce (ArrayT ty (Dynamic maxn)) /\
  LENGTH vs = abi_head_word (DROP p xs) /\ LENGTH vs <= maxn /\
  maxn < dimword (:256) /\ j <= LENGTH vs /\ p+32+LENGTH vs*abi_sz <= L /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\
  alloca_history func s /\
  (?source_base sz. FLOOKUP G source = SOME (source_base,sz) /\ 0 < sz) /\
  abi_decode_end_operand G tn (Var source) hi /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  ptr_covers G tn output s outsz /\ ptr_covers G tn ip s 32 /\
  (!a. slot <= a /\ a < slot+32 ==> a NOTIN tn.t_mem) /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
     mem_word_at d m = n2w (LENGTH vs)) /\
  (!k m. k < j /\ mem_agree_outside tn.t_mem s.vs_memory m ==>
     val_in_memory tv (EL k vs) (d+32+k*type_memory_size tv) m) ==>
  ?h G' tn'.
    abi_decode_sim ctx func s h /\
    abi_valid_allocated_effect ctx func cenv cx es start.cs_next_var
      sites dstid d outsz origin h /\
    fresh_vars_wrt ceiling h /\ ~h.vs_halted /\
    h.vs_current_bb = en.cs_current_bb /\ h.vs_inst_idx = 0 /\
    h.vs_accounts = s.vs_accounts /\ h.vs_transient = s.vs_transient /\
    h.vs_call_ctx = s.vs_call_ctx /\ h.vs_immutables = s.vs_immutables /\
    alloca_history func h /\ allocas_from lo h /\ lo <= h.vs_alloca_next /\
    abi_decode_ptr_window G' tn' h source (n2w (B+p)) (L-p) /\
    ptr_covers G' tn' output h outsz /\
    (!a. ~(d <= a /\ a < d+outsz) /\
         ~abi_malformed_site_range sites s h a 1 ==>
         (a IN tn'.t_mem <=> a IN tn.t_mem)) /\
    tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!x. abi_decoder_operand_live start.cs_next_var (Var x) ==>
      (!w. lookup_var x s = SOME w ==> lookup_var x h = SOME w) /\ FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x)) /\
    (!m. mem_agree_outside tn'.t_mem h.vs_memory m ==>
      val_in_memory (ArrayTV tv (Dynamic maxn)) (ArrayV (DynArrayV vs)) d m) /\
    !D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK h,G',tn')
Proof
  ACCEPT_TAC (REWRITE_RULE []
    (Q.INST [`retaint` |-> `F`] abi_valid_allocated_finite_loop_joint_mode))
QED
