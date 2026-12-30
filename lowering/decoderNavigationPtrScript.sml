(* Pointer destination navigation, including stale output registers. *)
Theory decoderNavigationPtr
Ancestors unitTransformDefs fragGasOriginPtrLoop fragGasPathPtr fragGasPathMem fragGasOrigin gasCount venomExecProofs
  memSafeRun fragGasOriginPtr fragGasSeqPtr fragGasSeqMem stmtForRangeMemoryParts instMemFrontier wordLoadStorePtr ptrSafetyTransport decoderSetupStepPtr typedCopyPtr bodyPtrDefs fragExecPtr words venomState finite_map
  ptrDiscipline venomInst arithmetic abiEncoder abiDecoderContract
  decoderGhostFramePtr calldataDecodePtr entryDispatchPtr emitHelperProps
  exprLoweringProps venomExecSemantics pred_set ptrSafeRun codegenRel
  compileEnv loweringStateRelDefs emitHelper abiDecoderReentry calldataDynOwned instIdxIndep fragExec list
  abiDecoderMemberSetup abiDecoderValidMemberCons[qualified] memLocDefs venomInstProofs contextCodegenRel

(* The calldata address step: base Lit 0w adds no instruction. *)
val calldata_pos_addr = prove(
  ``compile_abi_dec_addr (Lit 0w) pos st = (pos,st)``,
  simp[abiEncoderTheory.compile_abi_dec_addr_def, compileEnvTheory.comp_return_def]);

(* The calldata instance of trunk's position-form decoder lemmas: the source
   base operand is Lit 0w and the numeric base is 0. *)
val calldata_pos_live_lit = prove(
  ``!n w. abiDecoderReentry$abi_decoder_operand_live n (Lit w)``,
  simp[abiDecoderReentryTheory.abi_decoder_operand_live_def]);
fun calldata_pos th =
  SIMP_RULE bool_ss
    [cj 1 venomStateTheory.eval_operand_def, cj 1 arithmeticTheory.ADD_CLAUSES,
     cj 2 arithmeticTheory.ADD_CLAUSES, calldata_pos_live_lit]
    (Q.INST [`base_op` |-> `Lit 0w`, `B` |-> `0:num`, `src_base` |-> `0:num`] th);

Theorem straight_line_step_origin_mode:
  ~s.vs_halted /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  i.inst_opcode <> INVOKE /\ i.inst_opcode <> GAS /\
  ~is_terminator i.inst_opcode /\
  inst_mem_below_frontier i s /\ inst_dload_in_section i s /\
  (ctx_has_dalloca ctx ==>
    dalloca_no_wrap i s /\
    (LENGTH s.vs_call_ctx.cc_calldata < 2 ** 64 ==> dalloca_size_bound i s)) /\
  ptr_inst_ok D lo 0 ctx fn G tn i s /\
  step_inst_base i s = OK t ==>
  gas_origin_ptr_path retaint (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
    (OK (t with vs_inst_idx := SUC s.vs_inst_idx),
     step_prov PG G i t, mode_step_taint retaint i s t tn)
Proof
  strip_tac >>
  `mem_safe_step 0 ctx i s` by simp[mem_safe_step_non_invoke] >>
  `gas_origin_ptr_edge retaint (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
     (OK (t with vs_inst_idx := SUC s.vs_inst_idx),
      step_prov PG G i t, mode_step_taint retaint i s t tn)` by
    (mp_tac (Q.INST [`func` |-> `fn`, `u` |-> `t`]
               straight_line_origin_ptr_edge_mem_safe) >> simp[]) >>
  drule (cj 2 gas_origin_ptr_path_rules) >>
  disch_then (qspec_then `[]` mp_tac) >>
  `~t.vs_halted` by metis_tac[step_preserves_halted, step_inst_non_invoke] >>
  simp[cj 1 gas_origin_ptr_path_rules]
QED

Theorem straight_line_step_origin:
  ~s.vs_halted /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  i.inst_opcode <> INVOKE /\ i.inst_opcode <> GAS /\
  ~is_terminator i.inst_opcode /\
  inst_mem_below_frontier i s /\ inst_dload_in_section i s /\
  (ctx_has_dalloca ctx ==>
    dalloca_no_wrap i s /\
    (LENGTH s.vs_call_ctx.cc_calldata < 2 ** 64 ==> dalloca_size_bound i s)) /\
  ptr_inst_ok D lo 0 ctx fn G tn i s /\
  step_inst_base i s = OK t ==>
  gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
    (OK (t with vs_inst_idx := SUC s.vs_inst_idx),
     step_prov PG G i t, step_taint i s t tn)
Proof
  ACCEPT_TAC (REWRITE_RULE [mode_step_taint_false]
    (Q.INST [`retaint` |-> `F`] straight_line_step_origin_mode))
QED

Theorem navigation_instruction_origin_mode:
  sb.cs_current_bb = sa.cs_current_bb /\
  sb.cs_current_insts = sa.cs_current_insts ++ [i] /\
  fn_has_code sa sb func /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  i.inst_opcode <> INVOKE /\ i.inst_opcode <> GAS /\
  ~is_terminator i.inst_opcode /\
  inst_mem_below_frontier i s /\ inst_dload_in_section i s /\
  (ctx_has_dalloca ctx ==>
    dalloca_no_wrap i s /\
    (LENGTH s.vs_call_ctx.cc_calldata < 2 ** 64 ==> dalloca_size_bound i s)) /\
  ptr_inst_ok D lower 0 ctx func G tn i s /\
  step_inst_base i s = OK t ==>
  gas_origin_ptr_path retaint (D,lower,explicit,ctx,func,PG) (s,G,tn) []
    (OK (t with vs_inst_idx := SUC s.vs_inst_idx),
     step_prov PG G i t, mode_step_taint retaint i s t tn)
Proof
  strip_tac >>
  `?bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME i` by
    (drule_all fn_has_code_same_block >> strip_tac >>
     qexists_tac `bb` >> simp[] >>
     first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  irule straight_line_step_origin_mode >> simp[] >> metis_tac[]
QED

Theorem navigation_instruction_origin:
  sb.cs_current_bb = sa.cs_current_bb /\
  sb.cs_current_insts = sa.cs_current_insts ++ [i] /\
  fn_has_code sa sb func /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  i.inst_opcode <> INVOKE /\ i.inst_opcode <> GAS /\
  ~is_terminator i.inst_opcode /\
  inst_mem_below_frontier i s /\ inst_dload_in_section i s /\
  (ctx_has_dalloca ctx ==>
    dalloca_no_wrap i s /\
    (LENGTH s.vs_call_ctx.cc_calldata < 2 ** 64 ==> dalloca_size_bound i s)) /\
  ptr_inst_ok D lower 0 ctx func G tn i s /\
  step_inst_base i s = OK t ==>
  gas_origin_ptr_path F (D,lower,explicit,ctx,func,PG) (s,G,tn) []
    (OK (t with vs_inst_idx := SUC s.vs_inst_idx),
     step_prov PG G i t, step_taint i s t tn)
Proof
  ACCEPT_TAC (REWRITE_RULE [mode_step_taint_false]
    (Q.INST [`retaint` |-> `F`] navigation_instruction_origin_mode))
QED

Theorem emitted_ptr_scalar_offset_frag_ptr_origin_core_mode[local]:
  !cx ctx PG sa sb id root offset out off s a G tn total n R.
    sb.cs_current_bb = sa.cs_current_bb /\
    sb.cs_current_insts = sa.cs_current_insts ++
      [mk_inst id ADD [Var root; offset] [out]] /\
    lookup_var root s = SOME a /\ ptr_covers G tn root s total /\
    eval_operand offset s = SOME (n2w off) /\
    op_taint tn offset = {} /\ op_prov G offset = NONE /\
    off + n <= total /\ w2n a + off < dimword(:256) ==>
    ?Gf tnf sf.
      sf = ((update_var out (a + n2w off) s) with
        vs_inst_idx := SUC s.vs_inst_idx) /\
      lookup_var out sf = SOME (n2w (w2n a + off)) /\
      ptr_covers Gf tnf out sf n /\
      (~retaint ==> frag_exec_ptr H cx ctx PG sa sb
        (\g t v. g = G /\ t = tn /\ v = s)
        (\g t v. g = Gf /\ t = tnf /\ v = sf) R) /\
      sf.vs_memory = s.vs_memory /\
      tnf.t_mem = tn.t_mem /\ tnf.t_stor = tn.t_stor /\
      tnf.t_trans = tn.t_trans /\
      (!q. q <> out ==>
        lookup_var q sf = lookup_var q s /\
        FLOOKUP Gf q = FLOOKUP G q /\
        op_taint tnf (Var q) = op_taint tn (Var q)) /\
      tnf.t_imm = tn.t_imm /\
      (~retaint ==> !D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG Gf tnf
          (sf with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s) /\
      (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path retaint (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (sf with vs_inst_idx := LENGTH sb.cs_current_insts),Gf,tnf)) /\
      (!q. q <> out ==> FLOOKUP tnf.t_var q = FLOOKUP tn.t_var q)
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `t = update_var out (a + n2w off) s` >>
  qabbrev_tac `gf = step_prov PG G
    (mk_inst id ADD [Var root; offset] [out]) t` >>
  qabbrev_tac `tf = step_taint
    (mk_inst id ADD [Var root; offset] [out]) s t tn` >>
  `tf.t_imm = tn.t_imm` by
    simp[Abbr `tf`, Abbr `t`, step_taint_def, mk_inst_def, imm_taint_def,
      step_writes_def, update_var_def] >>
  `!D lower ctx' func.
    fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
    s.vs_current_bb = sa.cs_current_bb /\
    s.vs_inst_idx = LENGTH sa.cs_current_insts /\
    (!fuel. ptr_safe_run F D lower fuel ctx' func PG gf tf
      (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
    !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s` by
   (rpt strip_tac >> irule setup_instruction_continuation >>
    qexistsl_tac [`gf`, `mk_inst id ADD [Var root;offset] [out]`, `sa`, `sb`, `t`, `tf`] >>
    simp[Abbr `gf`, Abbr `tf`] >> conj_tac >-
     (gen_tac >> irule ptr_inst_ok_lower_bound_transport >> simp[] >>
      qexists_tac `0` >> simp[] >> irule ptr_inst_ok_copy_len_binop >>
      gvs[ptr_covers_def, op_taint_def]) >>
    `eval_operand (Var root) s = SOME a` by simp[eval_operand_def] >>
    `step_inst_base (mk_inst id ADD [Var root;offset] [out]) s =
       OK (update_var out (a+n2w off) s)` by
      (irule step_ADD >> simp[]) >>
    simp[Abbr `t`, is_terminator_def, update_var_def]) >>
  `!D lower explicit ctx' func.
    fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
    ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
    s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
    gas_origin_ptr_path retaint (D,lower,explicit,ctx',func,PG) (s,G,tn) []
      (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),gf,tf)` by
   (rpt strip_tac >>
    `step_inst_base (mk_inst id ADD [Var root;offset] [out]) s = OK t` by
      (simp[Abbr `t`] >> irule step_ADD >> simp[eval_operand_def]) >>
    `ptr_inst_ok D lower 0 ctx' func G tn
      (mk_inst id ADD [Var root;offset] [out]) s` by
     (irule ptr_inst_ok_lower_bound_transport >> simp[] >>
      qexists_tac `0` >> simp[] >> irule ptr_inst_ok_copy_len_binop >>
      gvs[ptr_covers_def, op_taint_def]) >>
    `LENGTH sb.cs_current_insts = SUC s.vs_inst_idx` by simp[] >>
    `tf = mode_step_taint retaint (mk_inst id ADD [Var root; offset] [out]) s t tn` by
      simp[Abbr `tf`, mode_step_taint_non_alloca, mk_inst_def] >>
    pop_assum SUBST1_TAC >> qunabbrev_tac `gf` >>
    qpat_x_assum `LENGTH sb.cs_current_insts = SUC _` SUBST1_TAC >>
    irule navigation_instruction_origin_mode >>
    simp[mk_inst_def, is_terminator_def, unitTransformDefsTheory.inst_mem_below_frontier_def,
      memSafeRunTheory.inst_dload_in_section_def,
      source_memory_read_ranges_def, source_memory_write_ranges_def] >>
    qexistsl_tac [`sa`, `sb`] >> simp[mk_inst_def]) >>
  `!q. q <> out ==> FLOOKUP tf.t_var q = FLOOKUP tn.t_var q` by
    (rpt strip_tac >> simp[Abbr `tf`, step_taint_def, mk_inst_def,
       set_var_taint_def, FLOOKUP_UPDATE]) >>
  qexistsl_tac [`gf`, `tf`, `t with vs_inst_idx := SUC s.vs_inst_idx`] >>
  simp[] >> conj_tac >-
    simp[Abbr `t`, lookup_var_def, update_var_def, FLOOKUP_UPDATE,
      GSYM word_add_n2w, ADD_COMM, WORD_ADD_COMM] >>
  conj_tac >-
    (`op_taint tf (Var out) = {}` by
       simp[Abbr `tf`, Abbr `t`, copy_len_binop_ghost_frame] >>
     gvs[ptr_covers_def] >>
     `off < dimword(:256)` by decide_tac >>
     simp[Abbr `gf`, Abbr `t`, step_prov_def, set_prov_def, out_prov_def,
       first_prov_def, op_prov_def, mk_inst_def, FLOOKUP_UPDATE,
       lookup_var_def, update_var_def, w2n_add_2, w2n_n2w, LESS_MOD,
       eval_operand_def] >> decide_tac) >>
  conj_tac >-
    (strip_tac >> irule copy_len_binop_frag_ptr >> simp[mk_inst_def] >>
     simp[Abbr `gf`, Abbr `tf`, Abbr `t`, eval_operand_def, mk_inst_def,
       op_taint_def] >> gvs[ptr_covers_def, op_taint_def]) >>
  gvs[Abbr `tf`, Abbr `gf`, Abbr `t`, copy_len_binop_ghost_frame,
    update_var_def, lookup_var_def, FLOOKUP_UPDATE]
QED

Theorem emitted_ptr_scalar_offset_frag_ptr_origin_core[local]:
  !cx ctx PG sa sb id root offset out off s a G tn total n R.
    sb.cs_current_bb = sa.cs_current_bb /\
    sb.cs_current_insts = sa.cs_current_insts ++
      [mk_inst id ADD [Var root; offset] [out]] /\
    lookup_var root s = SOME a /\ ptr_covers G tn root s total /\
    eval_operand offset s = SOME (n2w off) /\
    op_taint tn offset = {} /\ op_prov G offset = NONE /\
    off + n <= total /\ w2n a + off < dimword(:256) ==>
    ?Gf tnf sf.
      sf = ((update_var out (a + n2w off) s) with
        vs_inst_idx := SUC s.vs_inst_idx) /\
      lookup_var out sf = SOME (n2w (w2n a + off)) /\
      ptr_covers Gf tnf out sf n /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g t v. g = G /\ t = tn /\ v = s)
        (\g t v. g = Gf /\ t = tnf /\ v = sf) R /\
      sf.vs_memory = s.vs_memory /\
      tnf.t_mem = tn.t_mem /\ tnf.t_stor = tn.t_stor /\
      tnf.t_trans = tn.t_trans /\
      (!q. q <> out ==>
        lookup_var q sf = lookup_var q s /\
        FLOOKUP Gf q = FLOOKUP G q /\
        op_taint tnf (Var q) = op_taint tn (Var q)) /\
      tnf.t_imm = tn.t_imm /\
      (!D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG Gf tnf
          (sf with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s) /\
      (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path F (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (sf with vs_inst_idx := LENGTH sb.cs_current_insts),Gf,tnf)) /\
      (!q. q <> out ==> FLOOKUP tnf.t_var q = FLOOKUP tn.t_var q)
Proof
  ACCEPT_TAC (REWRITE_RULE []
    (Q.INST [`retaint` |-> `F`] emitted_ptr_scalar_offset_frag_ptr_origin_core_mode))
QED

Theorem emitted_ptr_scalar_offset_frag_ptr_core[local]:
  !cx ctx PG sa sb id root offset out off s a G tn total n R.
    sb.cs_current_bb = sa.cs_current_bb /\
    sb.cs_current_insts = sa.cs_current_insts ++
      [mk_inst id ADD [Var root; offset] [out]] /\
    lookup_var root s = SOME a /\ ptr_covers G tn root s total /\
    eval_operand offset s = SOME (n2w off) /\
    op_taint tn offset = {} /\ op_prov G offset = NONE /\
    off + n <= total /\ w2n a + off < dimword(:256) ==>
    ?Gf tnf sf.
      sf = ((update_var out (a + n2w off) s) with
        vs_inst_idx := SUC s.vs_inst_idx) /\
      lookup_var out sf = SOME (n2w (w2n a + off)) /\
      ptr_covers Gf tnf out sf n /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g t v. g = G /\ t = tn /\ v = s)
        (\g t v. g = Gf /\ t = tnf /\ v = sf) R /\
      sf.vs_memory = s.vs_memory /\
      tnf.t_mem = tn.t_mem /\ tnf.t_stor = tn.t_stor /\
      tnf.t_trans = tn.t_trans /\
      (!q. q <> out ==>
        lookup_var q sf = lookup_var q s /\
        FLOOKUP Gf q = FLOOKUP G q /\
        op_taint tnf (Var q) = op_taint tn (Var q)) /\
      tnf.t_imm = tn.t_imm /\
      (!D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ ~ctx_has_dalloca ctx' /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG Gf tnf
          (sf with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s)
Proof
  rpt strip_tac >> drule_all emitted_ptr_scalar_offset_frag_ptr_origin_core >>
  disch_then (qspecl_then [`H`,`cx`,`ctx`,`PG`,`R`] strip_assume_tac) >>
  qexistsl_tac [`Gf`,`tnf`,`sf`] >> simp[]
QED

Theorem emitted_ptr_scalar_offset_frag_ptr[local]:
  !cx ctx PG sa sb id root offset out off s a G tn total n R.
    sb.cs_current_bb = sa.cs_current_bb /\
    sb.cs_current_insts = sa.cs_current_insts ++
      [mk_inst id ADD [Var root; offset] [out]] /\
    lookup_var root s = SOME a /\ ptr_covers G tn root s total /\
    eval_operand offset s = SOME (n2w off) /\
    op_taint tn offset = {} /\ op_prov G offset = NONE /\
    off + n <= total /\ w2n a + off < dimword(:256) ==>
    ?Gf tnf sf.
      sf = ((update_var out (a + n2w off) s) with
        vs_inst_idx := SUC s.vs_inst_idx) /\
      lookup_var out sf = SOME (n2w (w2n a + off)) /\
      ptr_covers Gf tnf out sf n /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g t v. g = G /\ t = tn /\ v = s)
        (\g t v. g = Gf /\ t = tnf /\ v = sf) R /\
      sf.vs_memory = s.vs_memory /\
      tnf.t_mem = tn.t_mem /\ tnf.t_stor = tn.t_stor /\
      tnf.t_trans = tn.t_trans /\
      (!q. q <> out ==>
        lookup_var q sf = lookup_var q s /\
        FLOOKUP Gf q = FLOOKUP G q /\
        op_taint tnf (Var q) = op_taint tn (Var q))
Proof
  rpt strip_tac >> drule_all emitted_ptr_scalar_offset_frag_ptr_core >>
  disch_then (qspecl_then [`H`,`cx`,`ctx`,`PG`,`R`] strip_assume_tac) >>
  qexistsl_tac [`Gf`,`tnf`,`sf`] >> simp[]
QED

Theorem emitted_ptr_offset_frag_ptr:
  !cx ctx PG sa sb id root out off s a G tn total n R.
    sb.cs_current_bb = sa.cs_current_bb /\
    sb.cs_current_insts = sa.cs_current_insts ++
      [mk_inst id ADD [Var root; Lit (n2w off)] [out]] /\
    lookup_var root s = SOME a /\ ptr_covers G tn root s total /\
    off + n <= total /\ w2n a + off < dimword(:256) ==>
    ?Gf tnf sf.
      sf = ((update_var out (a + n2w off) s) with
        vs_inst_idx := SUC s.vs_inst_idx) /\
      lookup_var out sf = SOME (n2w (w2n a + off)) /\
      ptr_covers Gf tnf out sf n /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g t v. g = G /\ t = tn /\ v = s)
        (\g t v. g = Gf /\ t = tnf /\ v = sf) R /\
      sf.vs_memory = s.vs_memory /\
      tnf.t_mem = tn.t_mem /\ tnf.t_stor = tn.t_stor /\
      tnf.t_trans = tn.t_trans /\
      (!q. q <> out ==>
        lookup_var q sf = lookup_var q s /\
        FLOOKUP Gf q = FLOOKUP G q /\
        op_taint tnf (Var q) = op_taint tn (Var q))
Proof
  rpt strip_tac >> irule emitted_ptr_scalar_offset_frag_ptr >>
  rename1 `ptr_covers G tn root s cap` >> simp[] >>
  qexistsl_tac [`id`, `Lit (n2w off)`, `root`, `cap`] >>
  simp[eval_operand_def, op_taint_def, op_prov_def] >> decide_tac
QED

Theorem binop_frag_ptr_origin_core_mode[local]:
  !cx ctx PG sa sb id opc f left right out s a b G tn R.
    (opc = ADD /\ f = word_add \/ opc = MUL /\ f = word_mul) /\
    sb.cs_current_bb = sa.cs_current_bb /\
    sb.cs_current_insts = sa.cs_current_insts ++
      [mk_inst id opc [left;right] [out]] /\
    eval_operand left s = SOME a /\ eval_operand right s = SOME b /\
    op_taint tn left = {} /\ op_taint tn right = {} /\
    (opc = MUL ==> op_prov G left = NONE) /\ op_prov G right = NONE ==>
    ?HG u.
      (~retaint ==> frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\
          v = (update_var out (f a b) s with vs_inst_idx := SUC s.vs_inst_idx)) R) /\
      op_taint u (Var out) = {} /\ op_prov HG (Var out) = (if opc = ADD then op_prov G left else NONE) /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!q. q <> out ==> FLOOKUP HG q = FLOOKUP G q /\
        op_taint u (Var q) = op_taint tn (Var q)) /\
      u.t_imm = tn.t_imm /\
      (~retaint ==> !D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (update_var out (f a b) s with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s) /\
      (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path retaint (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (update_var out (f a b) s with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u)) /\
      (!q. q <> out ==> FLOOKUP u.t_var q = FLOOKUP tn.t_var q)
Proof
  rpt gen_tac >> strip_tac >> (
  qabbrev_tac `t = update_var out (f a b) s` >>
  qabbrev_tac `HG = step_prov PG G (mk_inst id opc [left;right] [out]) t` >>
  qabbrev_tac `u = step_taint (mk_inst id opc [left;right] [out]) s t tn` >>
  `!D lower ctx' func.
    fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
    s.vs_current_bb = sa.cs_current_bb /\
    s.vs_inst_idx = LENGTH sa.cs_current_insts /\
    (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
      (update_var out (f a b) s with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
    !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s` by
    (rpt gen_tac >> strip_tac >>
     `step_inst_base (mk_inst id opc [left;right] [out]) s = OK t` by
       gvs[Abbr `t`, step_inst_base_opcode_eqs, mk_inst_def, exec_pure2_def] >>
     `!fuel. ptr_inst_ok D lower fuel ctx' func G tn
       (mk_inst id opc [left;right] [out]) s` by
       (gen_tac >> irule exprPtrUnwrapScalarEdgesTheory.ptr_inst_ok_copy_arith >> simp[]) >>
     irule setup_instruction_continuation >> simp[] >>
     goal_assum (drule_at Any) >> qexistsl_tac [`sa`,`sb`] >>
     gvs[Abbr `HG`, Abbr `u`, Abbr `t`, mk_inst_def, update_var_def,
       is_terminator_def]) >>
  `!D lower explicit ctx' func.
    fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
    ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
    s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
    gas_origin_ptr_path retaint (D,lower,explicit,ctx',func,PG) (s,G,tn) []
      (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u)` by
   (rpt strip_tac >>
    `step_inst_base (mk_inst id opc [left;right] [out]) s = OK t` by
      gvs[Abbr `t`, step_inst_base_opcode_eqs, mk_inst_def, exec_pure2_def] >>
    `ptr_inst_ok D lower 0 ctx' func G tn
      (mk_inst id opc [left;right] [out]) s` by
      (irule exprPtrUnwrapScalarEdgesTheory.ptr_inst_ok_copy_arith >> simp[]) >>
    `LENGTH sb.cs_current_insts = SUC s.vs_inst_idx` by simp[] >>
    `u = mode_step_taint retaint (mk_inst id opc [left;right] [out]) s t tn` by
      gvs[Abbr `u`, mode_step_taint_non_alloca, mk_inst_def] >>
    pop_assum SUBST1_TAC >> qunabbrev_tac `HG` >>
    qpat_x_assum `LENGTH sb.cs_current_insts = SUC _` SUBST1_TAC >>
    irule navigation_instruction_origin_mode >>
    simp[mk_inst_def, is_terminator_def, unitTransformDefsTheory.inst_mem_below_frontier_def,
      memSafeRunTheory.inst_dload_in_section_def,
      source_memory_read_ranges_def, source_memory_write_ranges_def] >>
    qexistsl_tac [`sa`, `sb`] >> gvs[mk_inst_def]) >>
  `!q. q <> out ==> FLOOKUP u.t_var q = FLOOKUP tn.t_var q` by
    (rpt strip_tac >> Cases_on `opc = ADD` >>
     gvs[Abbr `u`, step_taint_def, mk_inst_def, set_var_taint_def,
       FLOOKUP_UPDATE]) >>
  qexistsl_tac [`HG`, `u`] >> simp[] >> conj_tac >-
    (strip_tac >> irule ptr_fragment_step >> simp[] >>
     reverse conj_tac >- gvs[is_terminator_def] >>
     rpt strip_tac >> gvs[] >> qexists_tac `t` >>
     conj_tac >- gvs[Abbr `t`, step_inst_base_opcode_eqs, mk_inst_def, exec_pure2_def] >>
     simp[Abbr `HG`, Abbr `u`, Abbr `t`, update_var_def] >>
     rpt strip_tac >> gvs[] >>
     irule exprPtrUnwrapScalarEdgesTheory.ptr_inst_ok_copy_arith >> simp[allocas_from_def]) >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [markerTheory.Abbrev_def]) >>
  Cases_on `opc = ADD`
  >- (gvs[] >>
      simp[copy_len_binop_ghost_frame, op_prov_def, step_prov_def,
           out_prov_def, mk_inst_def, set_prov_def, FLOOKUP_DRESTRICT,
           first_prov_def, imm_taint_def, step_taint_def, update_var_def] >>
      Cases_on `op_prov G left` >> gvs[op_prov_def, FLOOKUP_UPDATE, FLOOKUP_DRESTRICT]) >>
  `opc = MUL` by metis_tac[] >>
  drule_at (Pat `HG = step_prov _ _ _ _`) setup_scalar_binop_ghost >>
  disch_then (qspecl_then [`f a b`, `u`, `tn`, `s`] mp_tac) >>
  asm_rewrite_tac [] >> strip_tac >> metis_tac[])
QED

Theorem binop_frag_ptr_origin_core[local]:
  !cx ctx PG sa sb id opc f left right out s a b G tn R.
    (opc = ADD /\ f = word_add \/ opc = MUL /\ f = word_mul) /\
    sb.cs_current_bb = sa.cs_current_bb /\
    sb.cs_current_insts = sa.cs_current_insts ++
      [mk_inst id opc [left;right] [out]] /\
    eval_operand left s = SOME a /\ eval_operand right s = SOME b /\
    op_taint tn left = {} /\ op_taint tn right = {} /\
    (opc = MUL ==> op_prov G left = NONE) /\ op_prov G right = NONE ==>
    ?HG u.
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\
          v = (update_var out (f a b) s with vs_inst_idx := SUC s.vs_inst_idx)) R /\
      op_taint u (Var out) = {} /\ op_prov HG (Var out) = (if opc = ADD then op_prov G left else NONE) /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!q. q <> out ==> FLOOKUP HG q = FLOOKUP G q /\
        op_taint u (Var q) = op_taint tn (Var q)) /\
      u.t_imm = tn.t_imm /\
      (!D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (update_var out (f a b) s with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s) /\
      (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path F (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (update_var out (f a b) s with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u)) /\
      (!q. q <> out ==> FLOOKUP u.t_var q = FLOOKUP tn.t_var q)
Proof
  ACCEPT_TAC (REWRITE_RULE []
    (Q.INST [`retaint` |-> `F`] binop_frag_ptr_origin_core_mode))
QED

Theorem scalar_binop_frag_ptr_origin_core[local]:
  !cx ctx PG sa sb id opc f left right out s a b G tn R.
    (opc = ADD /\ f = word_add \/ opc = MUL /\ f = word_mul) /\
    sb.cs_current_bb = sa.cs_current_bb /\
    sb.cs_current_insts = sa.cs_current_insts ++
      [mk_inst id opc [left;right] [out]] /\
    eval_operand left s = SOME a /\ eval_operand right s = SOME b /\
    op_taint tn left = {} /\ op_taint tn right = {} /\
    op_prov G left = NONE /\ op_prov G right = NONE ==>
    ?HG u.
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\
          v = (update_var out (f a b) s with vs_inst_idx := SUC s.vs_inst_idx)) R /\
      op_taint u (Var out) = {} /\ op_prov HG (Var out) = NONE /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!q. q <> out ==> FLOOKUP HG q = FLOOKUP G q /\
        op_taint u (Var q) = op_taint tn (Var q)) /\
      u.t_imm = tn.t_imm /\
      (!D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (update_var out (f a b) s with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s) /\
      (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path F (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (update_var out (f a b) s with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u)) /\
      (!q. q <> out ==> FLOOKUP u.t_var q = FLOOKUP tn.t_var q)
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`cx`,`ctx`,`PG`,`sa`,`sb`,`id`,`opc`,`f`,
    `left`,`right`,`out`,`s`,`a`,`b`,`G`,`tn`,`R`] binop_frag_ptr_origin_core) >>
  simp[]
QED

Theorem scalar_binop_frag_ptr_core[local]:
  !cx ctx PG sa sb id opc f left right out s a b G tn R.
    (opc = ADD /\ f = word_add \/ opc = MUL /\ f = word_mul) /\
    sb.cs_current_bb = sa.cs_current_bb /\
    sb.cs_current_insts = sa.cs_current_insts ++
      [mk_inst id opc [left;right] [out]] /\
    eval_operand left s = SOME a /\ eval_operand right s = SOME b /\
    op_taint tn left = {} /\ op_taint tn right = {} /\
    op_prov G left = NONE /\ op_prov G right = NONE ==>
    ?HG u.
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\
          v = (update_var out (f a b) s with vs_inst_idx := SUC s.vs_inst_idx)) R /\
      op_taint u (Var out) = {} /\ op_prov HG (Var out) = NONE /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!q. q <> out ==> FLOOKUP HG q = FLOOKUP G q /\
        op_taint u (Var q) = op_taint tn (Var q)) /\
      u.t_imm = tn.t_imm /\
      (!D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ ~ctx_has_dalloca ctx' /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (update_var out (f a b) s with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all scalar_binop_frag_ptr_origin_core >>
  disch_then (qspecl_then [`H`,`cx`,`ctx`,`PG`,`R`] strip_assume_tac) >>
  qexistsl_tac [`HG`,`u`] >> simp[]
QED

Theorem straight_line_checked_step_origin:
  ~s.vs_halted /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  i.inst_opcode <> INVOKE /\ i.inst_opcode <> GAS /\ ~is_terminator i.inst_opcode /\
  inst_mem_below_frontier i s /\ inst_dload_in_section i s /\
  (ctx_has_dalloca ctx ==>
    dalloca_no_wrap i s /\
    (LENGTH s.vs_call_ctx.cc_calldata < 2 ** 64 ==> dalloca_size_bound i s)) /\
  ptr_safe_step F D lo 0 ctx fn PG G tn i s /\ step_inst_base i s = OK u ==>
  gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
    (OK (u with vs_inst_idx := SUC s.vs_inst_idx),
     step_prov PG G i u, step_taint i s u tn)
Proof
  strip_tac >> irule straight_line_step_origin >>
  fs[ptr_safe_step_def] >> metis_tac[]
QED

Theorem jump_origin_ptr_path:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME (mk_inst id JMP [Label lbl] []) /\
  ~s.vs_halted /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  gas_origin_ptr_path retaint (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
    (OK (jump_to lbl s),G,tn)
Proof
  strip_tac >>
  `ptr_safe_step retaint D lo 0 ctx fn PG G tn
     (mk_inst id JMP [Label lbl] []) s` by
    simp[ptr_safe_step_def, ptr_inst_ok_def, access_ok_def, taint_ok_def,
      mk_inst_def, step_inst_non_invoke, step_inst_base_def, jump_to_def,
      source_memory_write_ranges_def, source_memory_read_ranges_def, op_taint_def] >>
  mp_tac (Q.INST
    [`i` |-> `mk_inst id JMP [Label lbl] []`, `func` |-> `fn`]
    fragGasOriginPtrLoopTheory.jump_origin_ptr_path) >>
  fs[mk_inst_def, is_terminator_def, inst_mem_below_frontier_def,
    inst_dload_in_section_def, source_memory_read_ranges_def,
    source_memory_write_ranges_def, step_inst_base_opcode_eqs] >> metis_tac[]
QED

Theorem jnz_origin_ptr_path:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME (mk_inst id JNZ [op;Label yes;Label no] []) /\
  ~s.vs_halted /\ eval_operand op s = SOME v /\ op_taint tn op = {} /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  gas_origin_ptr_path retaint (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
    (OK (jump_to (if v <> 0w then yes else no) s),G,tn)
Proof
  strip_tac >>
  qabbrev_tac `i = mk_inst id JNZ [op;Label yes;Label no] []` >>
  qabbrev_tac `t = jump_to (if v <> 0w then yes else no) s` >>
  `step_inst_base i s = OK t` by
    (Cases_on `v = 0w` >> simp[Abbr `i`, Abbr `t`, step_inst_base_opcode_eqs, mk_inst_def]) >>
  `ptr_safe_step retaint D lo 0 ctx fn PG G tn i s` by
    (simp[Abbr `i`, ptr_safe_step_def, ptr_inst_ok_def, access_ok_def, taint_ok_def,
       source_memory_write_ranges_def, source_memory_read_ranges_def,
       step_inst_non_invoke, step_inst_base_opcode_eqs, mk_inst_def,
       jump_to_def, op_taint_def] >>
     (conj_tac >- (gen_tac >> Cases_on `op' = op` >>
       Cases_on `op' = Label yes` >> Cases_on `op' = Label no` >> gvs[op_taint_def])) >>
     Cases_on `v = 0w` >> simp[jump_to_def] >>
     gvs[Abbr `t`, jump_to_def, allocas_from_def, allocas_below_fmp_def]) >>
  mp_tac (Q.INST
    [`i` |-> `i`, `func` |-> `fn`,
     `lbl` |-> `if (v:256 word) <> 0w then yes else no`]
    fragGasOriginPtrLoopTheory.jump_origin_ptr_path) >>
  fs[Abbr `i`, Abbr `t`, mk_inst_def, is_terminator_def,
    inst_mem_below_frontier_def, inst_dload_in_section_def,
    source_memory_read_ranges_def, source_memory_write_ranges_def] >> metis_tac[]
QED


Theorem scalar_binop_frag_ptr[local]:
  !cx ctx PG sa sb id opc f left right out s a b G tn R.
    (opc = ADD /\ f = word_add \/ opc = MUL /\ f = word_mul) /\
    sb.cs_current_bb = sa.cs_current_bb /\
    sb.cs_current_insts = sa.cs_current_insts ++
      [mk_inst id opc [left;right] [out]] /\
    eval_operand left s = SOME a /\ eval_operand right s = SOME b /\
    op_taint tn left = {} /\ op_taint tn right = {} /\
    op_prov G left = NONE /\ op_prov G right = NONE ==>
    ?HG u.
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\
          v = (update_var out (f a b) s with vs_inst_idx := SUC s.vs_inst_idx)) R /\
      op_taint u (Var out) = {} /\ op_prov HG (Var out) = NONE /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!q. q <> out ==> FLOOKUP HG q = FLOOKUP G q /\
        op_taint u (Var q) = op_taint tn (Var q))
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all scalar_binop_frag_ptr_core >>
  disch_then (qspecl_then [`H`,`cx`,`ctx`,`PG`,`R`] strip_assume_tac) >>
  qexistsl_tac [`HG`,`u`] >> simp[]
QED

(* Exact scalar successors, independent of stale output-register contents. *)
Theorem scalar_add_frag_ptr:
  !cx ctx PG sa sb id left right out s a b G tn R.
    sb.cs_current_bb = sa.cs_current_bb /\
    sb.cs_current_insts = sa.cs_current_insts ++
      [mk_inst id ADD [left;right] [out]] /\
    eval_operand left s = SOME a /\ eval_operand right s = SOME b /\
    op_taint tn left = {} /\ op_taint tn right = {} /\
    op_prov G left = NONE /\ op_prov G right = NONE ==>
    ?HG u.
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\
          v = (update_var out (a+b) s with vs_inst_idx := SUC s.vs_inst_idx)) R /\
      op_taint u (Var out) = {} /\ op_prov HG (Var out) = NONE /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!q. q <> out ==> FLOOKUP HG q = FLOOKUP G q /\
        op_taint u (Var q) = op_taint tn (Var q))
Proof
  rpt strip_tac >> irule scalar_binop_frag_ptr >> simp[] >> metis_tac[]
QED

Theorem calldata_load_frag_ptr_origin_core_joint_exact:
  !cx ctx PG sa sb id src out s a G tn R.
    sb.cs_current_bb = sa.cs_current_bb /\
    sb.cs_current_insts = sa.cs_current_insts ++
      [mk_inst id CALLDATALOAD [src] [out]] /\
    eval_operand src s = SOME a /\ op_taint tn src = {} ==>
    ?HG u.
      (!D lower ctx' func. allocas_from lower s /\ ~ctx_has_dalloca ctx' ==>
        !k. inst_seq_ptr F D lower ctx' func PG G tn [mk_inst id CALLDATALOAD [src] [out]]
          (s with vs_inst_idx := k) HG u) /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\
          v = (update_var out (abi_decode_load CALLDATALOAD a s) s with
                 vs_inst_idx := SUC s.vs_inst_idx)) R /\
      op_taint u (Var out) = {} /\ op_prov HG (Var out) = NONE /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!q. q <> out ==> FLOOKUP HG q = FLOOKUP G q /\
        op_taint u (Var q) = op_taint tn (Var q)) /\
      u.t_imm = tn.t_imm /\
      (!D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (update_var out (abi_decode_load CALLDATALOAD a s) s with
             vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s) /\
      (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path F (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (update_var out (abi_decode_load CALLDATALOAD a s) s with
             vs_inst_idx := LENGTH sb.cs_current_insts),HG,u)) /\
      (!q. q <> out ==> FLOOKUP u.t_var q = FLOOKUP tn.t_var q)
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `inst = mk_inst id CALLDATALOAD [src] [out]` >>
  qabbrev_tac `t = update_var out (abi_decode_load CALLDATALOAD a s) s` >>
  qabbrev_tac `HG = step_prov PG G inst t` >>
  qabbrev_tac `u = step_taint inst s t tn` >>
  `!D lower explicit ctx' func.
    fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
    ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
    s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
    gas_origin_ptr_path F (D,lower,explicit,ctx',func,PG) (s,G,tn) []
      (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u)` by
   (rpt strip_tac >>
    drule_all fn_has_code_same_block >> strip_tac >>
    `get_instruction bb s.vs_inst_idx = SOME inst` by
      (first_x_assum (qspec_then `0` mp_tac) >> simp[Abbr `inst`]) >>
    `LENGTH sb.cs_current_insts = SUC s.vs_inst_idx` by simp[] >>
    simp[NoAsms, Abbr `HG`, Abbr `u`] >>
    qpat_x_assum `LENGTH sb.cs_current_insts = SUC s.vs_inst_idx` (fn th => pure_rewrite_tac [th]) >>
    irule straight_line_step_origin >>
    simp[Abbr `inst`, Abbr `t`, mk_inst_def, is_terminator_def,
      update_var_def, below_frontier_no_ranges, inst_dload_in_section_other,
      step_inst_base_opcode_eqs, exec_read1_def, abi_decode_load_def,
      abi_decode_source_def] >>
    conj_tac >- (gvs[mk_inst_def]) >>
    irule (cj 1 (SRULE [ptr_safe_step_def, mk_inst_def] ptr_safe_dispatch_scalar_step)) >>
    simp[] >> qexists_tac `update_var out (abi_decode_load CALLDATALOAD a s) s` >>
    simp[mk_inst_def, step_inst_non_invoke,
      step_inst_base_opcode_eqs, exec_read1_def, abi_decode_load_def,
      abi_decode_source_def, update_var_def]) >>
  qexistsl_tac [`HG`, `u`] >>
  conj_tac >-
    (rpt gen_tac >> strip_tac >> gen_tac >>
     `step_inst_base inst s = OK t` by
       simp[Abbr `inst`, Abbr `t`, step_inst_base_opcode_eqs, mk_inst_def,
         exec_read1_def, abi_decode_load_def, abi_decode_source_def] >>
     `step_inst_base inst (s with vs_inst_idx := k) = OK (t with vs_inst_idx := k)` by
       simp[step_inst_inst_idx_indep, exec_result_map_def, Abbr `inst`, mk_inst_def, is_terminator_def] >>
     `!fuel. ptr_inst_ok D lower fuel ctx' func G tn inst (s with vs_inst_idx := k)` by
       (gen_tac >> simp[Abbr `inst`] >>
        irule (cj 1 (SRULE [ptr_safe_step_def] ptr_safe_dispatch_scalar_step)) >>
        simp[mk_inst_def, step_inst_non_invoke, update_var_def, allocas_from_def] >>
        gvs[allocas_from_def, Abbr `t`, update_var_def] >> metis_tac[]) >>
     simp[inst_seq_ptr_def, Abbr `inst`, Abbr `HG`, Abbr `u`] >> gvs[]) >>
  conj_tac >-
    (irule ptr_fragment_step >> simp[Abbr `inst`, mk_inst_def, is_terminator_def] >>
     rpt strip_tac >> gvs[] >> qexists_tac `t` >>
     simp[Abbr `t`, Abbr `HG`, Abbr `u`, mk_inst_def,
       step_inst_base_opcode_eqs, exec_read1_def, abi_decode_load_def,
       abi_decode_source_def, update_var_def] >>
     rpt strip_tac >>
     irule (cj 1 (SRULE [ptr_safe_step_def, mk_inst_def] ptr_safe_dispatch_scalar_step)) >>
     simp[allocas_from_def] >>
     qexists_tac `update_var out (abi_decode_load CALLDATALOAD a s) s` >>
     simp[mk_inst_def, step_inst_non_invoke,
       step_inst_base_opcode_eqs, exec_read1_def, abi_decode_load_def,
       abi_decode_source_def, update_var_def]) >>
  conj_tac >-
    (simp[Abbr `u`, Abbr `inst`] >> irule dispatch_scalar_output_clean >> simp[]) >>
  conj_tac >-
    simp[Abbr `HG`, Abbr `inst`, op_prov_def, step_prov_def,
      out_prov_def, set_prov_def, mk_inst_def, FLOOKUP_DRESTRICT] >>
  `!q. q <> out ==> FLOOKUP HG q = FLOOKUP G q /\
    op_taint u (Var q) = op_taint tn (Var q)` by
    (rpt strip_tac >> simp[Abbr `HG`, Abbr `u`, Abbr `inst`,
       step_prov_other_output, step_taint_other_output, mk_inst_def]) >>
  `u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\
   u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm` by
   (simp[Abbr `u`, Abbr `inst`, step_taint_def, mem_taint_def,
    new_site_bytes_def, step_writes_def, written_taint_def,
    store_taint_def, imm_taint_def, adopt_reset_def, Abbr `t`, update_var_def,
    mk_inst_def, EXTENSION, FLOOKUP_DEF, source_memory_write_ranges_def,
    range_bytes_def, SF CONJ_ss]) >>
  `!q. q <> out ==> FLOOKUP u.t_var q = FLOOKUP tn.t_var q` by
    (rpt strip_tac >> simp[Abbr `u`, Abbr `inst`, step_taint_def,
       mk_inst_def, set_var_taint_def, FLOOKUP_UPDATE]) >>
  simp[] >> rpt strip_tac >>
  irule setup_instruction_continuation >>
  qexistsl_tac [`HG`, `inst`, `sa`, `sb`, `t`, `u`] >>
  simp[Abbr `HG`, Abbr `u`] >>
  conj_tac >-
   (gen_tac >> simp[Abbr `inst`, mk_inst_def] >>
    irule (cj 1 (SRULE [ptr_safe_step_def, mk_inst_def] ptr_safe_dispatch_scalar_step)) >>
    simp[] >> qexists_tac `t` >>
    simp[Abbr `t`, mk_inst_def, step_inst_non_invoke,
      step_inst_base_opcode_eqs, exec_read1_def, abi_decode_load_def,
      abi_decode_source_def, update_var_def]) >>
  simp[Abbr `inst`, Abbr `t`, mk_inst_def, is_terminator_def,
    step_inst_base_opcode_eqs, exec_read1_def, abi_decode_load_def,
    abi_decode_source_def, update_var_def]
QED

Theorem calldata_load_frag_ptr_origin_core_joint:
  !cx ctx PG sa sb id src out s a G tn R.
    sb.cs_current_bb = sa.cs_current_bb /\
    sb.cs_current_insts = sa.cs_current_insts ++
      [mk_inst id CALLDATALOAD [src] [out]] /\
    eval_operand src s = SOME a /\ op_taint tn src = {} ==>
    ?HG u.
      (!D lower ctx' func. allocas_from lower s /\ ~ctx_has_dalloca ctx' ==>
        !k. inst_seq_ptr F D lower ctx' func PG G tn [mk_inst id CALLDATALOAD [src] [out]]
          (s with vs_inst_idx := k) HG u) /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\
          v = (update_var out (abi_decode_load CALLDATALOAD a s) s with
                 vs_inst_idx := SUC s.vs_inst_idx)) R /\
      op_taint u (Var out) = {} /\ op_prov HG (Var out) = NONE /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!q. q <> out ==> FLOOKUP HG q = FLOOKUP G q /\
        op_taint u (Var q) = op_taint tn (Var q)) /\
      u.t_imm = tn.t_imm /\
      (!D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (update_var out (abi_decode_load CALLDATALOAD a s) s with
             vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s) /\
      (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path F (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (update_var out (abi_decode_load CALLDATALOAD a s) s with
             vs_inst_idx := LENGTH sb.cs_current_insts),HG,u))
Proof
  rpt gen_tac >> strip_tac >> drule_all calldata_load_frag_ptr_origin_core_joint_exact >>
  disch_then (strip_assume_tac o SPEC_ALL) >>
  qexistsl_tac [`HG`, `u`] >> simp[] >> metis_tac[]
QED

Theorem calldata_load_frag_ptr_origin_core:
  !cx ctx PG sa sb id src out s a G tn R.
    sb.cs_current_bb = sa.cs_current_bb /\
    sb.cs_current_insts = sa.cs_current_insts ++
      [mk_inst id CALLDATALOAD [src] [out]] /\
    eval_operand src s = SOME a /\ op_taint tn src = {} ==>
    ?HG u.
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\
          v = (update_var out (abi_decode_load CALLDATALOAD a s) s with
                 vs_inst_idx := SUC s.vs_inst_idx)) R /\
      op_taint u (Var out) = {} /\ op_prov HG (Var out) = NONE /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!q. q <> out ==> FLOOKUP HG q = FLOOKUP G q /\
        op_taint u (Var q) = op_taint tn (Var q)) /\
      u.t_imm = tn.t_imm /\
      (!D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (update_var out (abi_decode_load CALLDATALOAD a s) s with
             vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s) /\
      (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path F (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (update_var out (abi_decode_load CALLDATALOAD a s) s with
             vs_inst_idx := LENGTH sb.cs_current_insts),HG,u))
Proof
  rpt gen_tac >> strip_tac >> drule_all calldata_load_frag_ptr_origin_core_joint >>
  disch_then (strip_assume_tac o SPEC_ALL) >>
  qexistsl_tac [`HG`, `u`] >> simp[] >> metis_tac[]
QED

Theorem calldata_load_frag_ptr_core:
  !cx ctx PG sa sb id src out s a G tn R.
    sb.cs_current_bb = sa.cs_current_bb /\
    sb.cs_current_insts = sa.cs_current_insts ++
      [mk_inst id CALLDATALOAD [src] [out]] /\
    eval_operand src s = SOME a /\ op_taint tn src = {} ==>
    ?HG u.
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\
          v = (update_var out (abi_decode_load CALLDATALOAD a s) s with
                 vs_inst_idx := SUC s.vs_inst_idx)) R /\
      op_taint u (Var out) = {} /\ op_prov HG (Var out) = NONE /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!q. q <> out ==> FLOOKUP HG q = FLOOKUP G q /\
        op_taint u (Var q) = op_taint tn (Var q)) /\
      u.t_imm = tn.t_imm /\
      (!D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ ~ctx_has_dalloca ctx' /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (update_var out (abi_decode_load CALLDATALOAD a s) s with
             vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s)
Proof
  rpt strip_tac >> drule_all calldata_load_frag_ptr_origin_core >>
  disch_then (qspecl_then [`H`,`cx`,`ctx`,`PG`,`G`,`R`] strip_assume_tac) >>
  qexistsl_tac [`HG`,`u`] >> simp[]
QED

Theorem calldata_load_frag_ptr:
  !cx ctx PG sa sb id src out s a G tn R.
    sb.cs_current_bb = sa.cs_current_bb /\
    sb.cs_current_insts = sa.cs_current_insts ++
      [mk_inst id CALLDATALOAD [src] [out]] /\
    eval_operand src s = SOME a /\ op_taint tn src = {} ==>
    ?HG u.
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\
          v = (update_var out (abi_decode_load CALLDATALOAD a s) s with
                 vs_inst_idx := SUC s.vs_inst_idx)) R /\
      op_taint u (Var out) = {} /\ op_prov HG (Var out) = NONE /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!q. q <> out ==> FLOOKUP HG q = FLOOKUP G q /\
        op_taint u (Var q) = op_taint tn (Var q))
Proof
  rpt strip_tac >> drule_all calldata_load_frag_ptr_core >>
  disch_then (qspecl_then [`H`,`cx`,`ctx`,`PG`,`G`,`R`] strip_assume_tac) >>
  qexistsl_tac [`HG`,`u`] >> simp[]
QED


Theorem emit_binop_endpoint_ptr_origin_core_exact_frame_mode:
  !opc left right sa out sb s t a b G tn cx ctx PG R.
    (opc = ADD \/ opc = MUL) /\
    emit_op opc [left;right] sa = (out,sb) /\
    eval_operand left s = SOME a /\ eval_operand right s = SOME b /\
    op_taint tn left = {} /\ op_taint tn right = {} /\
    (opc = MUL ==> op_prov G left = NONE) /\ op_prov G right = NONE /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u. op_taint u out = {} /\ op_prov HG out = (if opc = ADD then op_prov G left else NONE) /\
      (~retaint ==> frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R) /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!q. not_fresh_at sa q ==> lookup_var q t = lookup_var q s /\
        FLOOKUP HG q = FLOOKUP G q /\ op_taint u (Var q) = op_taint tn (Var q)) /\
      t.vs_allocas = s.vs_allocas /\ u.t_imm = tn.t_imm /\
      (~retaint ==> !D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s) /\
      (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path retaint (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u)) /\
      (!q. not_fresh_at sa q ==> FLOOKUP u.t_var q = FLOOKUP tn.t_var q)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule emitted_insts_emit_op >> strip_tac >>
  qabbrev_tac `x = "%" ++ toString sa.cs_next_var` >>
  qabbrev_tac `f : 256 word -> 256 word -> 256 word = if opc = ADD then word_add else word_mul` >>
  SUBGOAL_THEN ``opc = ADD /\ (f : 256 word -> 256 word -> 256 word) = word_add \/ opc = MUL /\ f = word_mul`` ASSUME_TAC
  >- fs[Abbr `f`] >>
  `sb.cs_current_bb = sa.cs_current_bb` by
    (drule emit_op_same_blocks >> simp[same_blocks_def]) >>
  `t = update_var x (f a b) s` by
    gvs[run_inst_seq_def, step_inst_base_opcode_eqs, mk_inst_def, exec_pure2_def] >>
  `!q. not_fresh_at sa q ==> q <> x` by
    (simp[not_fresh_at_def, Abbr `x`] >> metis_tac[LESS_EQ_REFL]) >>
  mp_tac (Q.SPECL [`cx`,`ctx`,`PG`,`sa`,`sb`,`sa.cs_next_id`,`opc`,`f`,
    `left`,`right`,`x`,`s`,`a`,`b`,`G`,`tn`,`R`] binop_frag_ptr_origin_core_mode) >>
  impl_tac >- simp[Abbr `x`] >>
  disch_then (qx_choosel_then [`HG`,`u`] strip_assume_tac) >>
  qexistsl_tac [`HG`,`u`] >>
  gvs[Abbr `x`, update_var_def, lookup_var_def, FLOOKUP_UPDATE] >> metis_tac[]
QED

Theorem emit_binop_endpoint_ptr_origin_core_exact_frame:
  !opc left right sa out sb s t a b G tn cx ctx PG R.
    (opc = ADD \/ opc = MUL) /\
    emit_op opc [left;right] sa = (out,sb) /\
    eval_operand left s = SOME a /\ eval_operand right s = SOME b /\
    op_taint tn left = {} /\ op_taint tn right = {} /\
    (opc = MUL ==> op_prov G left = NONE) /\ op_prov G right = NONE /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u. op_taint u out = {} /\ op_prov HG out = (if opc = ADD then op_prov G left else NONE) /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!q. not_fresh_at sa q ==> lookup_var q t = lookup_var q s /\
        FLOOKUP HG q = FLOOKUP G q /\ op_taint u (Var q) = op_taint tn (Var q)) /\
      t.vs_allocas = s.vs_allocas /\ u.t_imm = tn.t_imm /\
      (!D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s) /\
      (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path F (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u)) /\
      (!q. not_fresh_at sa q ==> FLOOKUP u.t_var q = FLOOKUP tn.t_var q)
Proof
  ACCEPT_TAC (REWRITE_RULE []
    (Q.INST [`retaint` |-> `F`] emit_binop_endpoint_ptr_origin_core_exact_frame_mode))
QED

Theorem emit_scalar_binop_endpoint_ptr_origin_core_exact_frame_mode:
  !opc left right sa out sb s t a b G tn cx ctx PG R.
    (opc = ADD \/ opc = MUL) /\
    emit_op opc [left;right] sa = (out,sb) /\
    eval_operand left s = SOME a /\ eval_operand right s = SOME b /\
    op_taint tn left = {} /\ op_taint tn right = {} /\
    op_prov G left = NONE /\ op_prov G right = NONE /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u. op_taint u out = {} /\ op_prov HG out = NONE /\
      (~retaint ==> frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R) /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!q. not_fresh_at sa q ==> lookup_var q t = lookup_var q s /\
        FLOOKUP HG q = FLOOKUP G q /\ op_taint u (Var q) = op_taint tn (Var q)) /\
      t.vs_allocas = s.vs_allocas /\ u.t_imm = tn.t_imm /\
      (~retaint ==> !D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s) /\
      (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path retaint (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u)) /\
      (!q. not_fresh_at sa q ==> FLOOKUP u.t_var q = FLOOKUP tn.t_var q)
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`opc`,`left`,`right`,`sa`,`out`,`sb`,`s`,`t`,`a`,`b`,
    `G`,`tn`,`cx`,`ctx`,`PG`,`R`] emit_binop_endpoint_ptr_origin_core_exact_frame_mode) >>
  simp[]
QED

Theorem emit_scalar_binop_endpoint_ptr_origin_core_exact_frame:
  !opc left right sa out sb s t a b G tn cx ctx PG R.
    (opc = ADD \/ opc = MUL) /\
    emit_op opc [left;right] sa = (out,sb) /\
    eval_operand left s = SOME a /\ eval_operand right s = SOME b /\
    op_taint tn left = {} /\ op_taint tn right = {} /\
    op_prov G left = NONE /\ op_prov G right = NONE /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u. op_taint u out = {} /\ op_prov HG out = NONE /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!q. not_fresh_at sa q ==> lookup_var q t = lookup_var q s /\
        FLOOKUP HG q = FLOOKUP G q /\ op_taint u (Var q) = op_taint tn (Var q)) /\
      t.vs_allocas = s.vs_allocas /\ u.t_imm = tn.t_imm /\
      (!D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s) /\
      (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path F (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u)) /\
      (!q. not_fresh_at sa q ==> FLOOKUP u.t_var q = FLOOKUP tn.t_var q)
Proof
  ACCEPT_TAC (REWRITE_RULE []
    (Q.INST [`retaint` |-> `F`] emit_scalar_binop_endpoint_ptr_origin_core_exact_frame_mode))
QED

Theorem emit_scalar_binop_endpoint_ptr_origin_core_mode:
  !opc left right sa out sb s t a b G tn cx ctx PG R.
    (opc = ADD \/ opc = MUL) /\
    emit_op opc [left;right] sa = (out,sb) /\
    eval_operand left s = SOME a /\ eval_operand right s = SOME b /\
    op_taint tn left = {} /\ op_taint tn right = {} /\
    op_prov G left = NONE /\ op_prov G right = NONE /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u. op_taint u out = {} /\ op_prov HG out = NONE /\
      (~retaint ==> frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R) /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!q. not_fresh_at sa q ==> lookup_var q t = lookup_var q s /\
        FLOOKUP HG q = FLOOKUP G q /\ op_taint u (Var q) = op_taint tn (Var q)) /\
      t.vs_allocas = s.vs_allocas /\ u.t_imm = tn.t_imm /\
      (~retaint ==> !D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run retaint D lower fuel ctx' func PG HG u
          (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run retaint D lower fuel ctx' func PG G tn s) /\
      (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path retaint (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u))
Proof
  rpt gen_tac >> disch_tac >>
  first_assum (mp_tac o MATCH_MP (SPEC_ALL emit_scalar_binop_endpoint_ptr_origin_core_exact_frame_mode)) >>
  disch_then strip_assume_tac >>
  qexistsl_tac [`HG`, `u`] >> simp[]
QED

Theorem emit_scalar_binop_endpoint_ptr_origin_core:
  !opc left right sa out sb s t a b G tn cx ctx PG R.
    (opc = ADD \/ opc = MUL) /\
    emit_op opc [left;right] sa = (out,sb) /\
    eval_operand left s = SOME a /\ eval_operand right s = SOME b /\
    op_taint tn left = {} /\ op_taint tn right = {} /\
    op_prov G left = NONE /\ op_prov G right = NONE /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u. op_taint u out = {} /\ op_prov HG out = NONE /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!q. not_fresh_at sa q ==> lookup_var q t = lookup_var q s /\
        FLOOKUP HG q = FLOOKUP G q /\ op_taint u (Var q) = op_taint tn (Var q)) /\
      t.vs_allocas = s.vs_allocas /\ u.t_imm = tn.t_imm /\
      (!D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s) /\
      (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path F (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u))
Proof
  ACCEPT_TAC (REWRITE_RULE [] (Q.INST [`retaint` |-> `F`] emit_scalar_binop_endpoint_ptr_origin_core_mode))
QED

Theorem emit_scalar_binop_endpoint_ptr_core:
  !opc left right sa out sb s t a b G tn cx ctx PG R.
    (opc = ADD \/ opc = MUL) /\
    emit_op opc [left;right] sa = (out,sb) /\
    eval_operand left s = SOME a /\ eval_operand right s = SOME b /\
    op_taint tn left = {} /\ op_taint tn right = {} /\
    op_prov G left = NONE /\ op_prov G right = NONE /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u. op_taint u out = {} /\ op_prov HG out = NONE /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!q. not_fresh_at sa q ==> lookup_var q t = lookup_var q s /\
        FLOOKUP HG q = FLOOKUP G q /\ op_taint u (Var q) = op_taint tn (Var q)) /\
      t.vs_allocas = s.vs_allocas /\ u.t_imm = tn.t_imm /\
      (!D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ ~ctx_has_dalloca ctx' /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all emit_scalar_binop_endpoint_ptr_origin_core >>
  disch_then (qspecl_then [`H`,`cx`,`ctx`,`PG`,`R`] strip_assume_tac) >>
  qexistsl_tac [`HG`,`u`] >> simp[]
QED

Theorem emit_scalar_binop_endpoint_ptr:
  !opc left right sa out sb s t a b G tn cx ctx PG R.
    (opc = ADD \/ opc = MUL) /\
    emit_op opc [left;right] sa = (out,sb) /\
    eval_operand left s = SOME a /\ eval_operand right s = SOME b /\
    op_taint tn left = {} /\ op_taint tn right = {} /\
    op_prov G left = NONE /\ op_prov G right = NONE /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u. op_taint u out = {} /\ op_prov HG out = NONE /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!q. not_fresh_at sa q ==> lookup_var q t = lookup_var q s /\
        FLOOKUP HG q = FLOOKUP G q /\ op_taint u (Var q) = op_taint tn (Var q))
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all emit_scalar_binop_endpoint_ptr_core >>
  disch_then (qspecl_then [`H`,`cx`,`ctx`,`PG`,`R`] strip_assume_tac) >>
  qexistsl_tac [`HG`,`u`] >> simp[]
QED

Theorem emit_scalar_add_endpoint_ptr:
  !left right sa out sb s t a b G tn cx ctx PG R.
    emit_op ADD [left;right] sa = (out,sb) /\
    eval_operand left s = SOME a /\ eval_operand right s = SOME b /\
    op_taint tn left = {} /\ op_taint tn right = {} /\
    op_prov G left = NONE /\ op_prov G right = NONE /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u. op_taint u out = {} /\ op_prov HG out = NONE /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!q. not_fresh_at sa q ==> lookup_var q t = lookup_var q s /\
        FLOOKUP HG q = FLOOKUP G q /\ op_taint u (Var q) = op_taint tn (Var q))
Proof
  rpt strip_tac >> irule emit_scalar_binop_endpoint_ptr >> simp[] >> metis_tac[]
QED

Theorem emit_calldata_load_endpoint_ptr_origin_core_joint_frame:
  !src sa out sb s t a G tn cx ctx PG R.
    emit_op CALLDATALOAD [src] sa = (out,sb) /\
    eval_operand src s = SOME a /\ op_taint tn src = {} /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u.
      (!D lower ctx' func. allocas_from lower s /\ ~ctx_has_dalloca ctx' ==>
        !k. inst_seq_ptr F D lower ctx' func PG G tn (emitted_insts sa sb)
          (s with vs_inst_idx := k) HG u) /\
      (?vars. t = s with vs_vars := vars) /\
      op_taint u out = {} /\ op_prov HG out = NONE /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!q. not_fresh_at sa q ==> lookup_var q t = lookup_var q s /\
        FLOOKUP HG q = FLOOKUP G q /\ op_taint u (Var q) = op_taint tn (Var q)) /\
      t.vs_allocas = s.vs_allocas /\ u.t_imm = tn.t_imm /\
      (!D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s) /\
      (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path F (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u)) /\
      (!q. not_fresh_at sa q ==> FLOOKUP u.t_var q = FLOOKUP tn.t_var q)
Proof
  rpt gen_tac >> strip_tac >> drule emitted_insts_emit_op >> strip_tac >> gvs[] >>
  qabbrev_tac `x = "%" ++ toString sa.cs_next_var` >>
  `sb.cs_current_bb = sa.cs_current_bb` by
    (drule emit_op_same_blocks >> simp[same_blocks_def]) >>
  `t = update_var x (abi_decode_load CALLDATALOAD a s) s` by
    gvs[run_inst_seq_def, step_inst_base_opcode_eqs, mk_inst_def, exec_read1_def,
      abi_decode_load_def, abi_decode_source_def] >>
  `!q. not_fresh_at sa q ==> q <> x` by
    (simp[not_fresh_at_def, Abbr `x`] >> metis_tac[LESS_EQ_REFL]) >>
  drule_all calldata_load_frag_ptr_origin_core_joint_exact >>
  disch_then (qspecl_then [`H`,`cx`, `ctx`, `PG`, `G`, `R`] mp_tac) >> strip_tac >>
  qexistsl_tac [`HG`, `u`] >>
  gvs[update_var_def, lookup_var_def, FLOOKUP_UPDATE] >> metis_tac[]
QED

Theorem emit_calldata_load_endpoint_ptr_origin_core_joint:
  !src sa out sb s t a G tn cx ctx PG R.
    emit_op CALLDATALOAD [src] sa = (out,sb) /\
    eval_operand src s = SOME a /\ op_taint tn src = {} /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u.
      (!D lower ctx' func. allocas_from lower s /\ ~ctx_has_dalloca ctx' ==>
        !k. inst_seq_ptr F D lower ctx' func PG G tn (emitted_insts sa sb)
          (s with vs_inst_idx := k) HG u) /\
      (?vars. t = s with vs_vars := vars) /\
      op_taint u out = {} /\ op_prov HG out = NONE /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!q. not_fresh_at sa q ==> lookup_var q t = lookup_var q s /\
        FLOOKUP HG q = FLOOKUP G q /\ op_taint u (Var q) = op_taint tn (Var q)) /\
      t.vs_allocas = s.vs_allocas /\ u.t_imm = tn.t_imm /\
      (!D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s) /\
      (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path F (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u))
Proof
  rpt gen_tac >> disch_tac >>
  first_assum (mp_tac o MATCH_MP (SPEC_ALL emit_calldata_load_endpoint_ptr_origin_core_joint_frame)) >>
  disch_then strip_assume_tac >>
  qexistsl_tac [`HG`, `u`] >> simp[] >> qexists_tac `vars` >> simp[]
QED

Theorem emit_calldata_load_endpoint_ptr_origin_frame:
  !src sa out sb s t a G tn cx ctx PG R.
    emit_op CALLDATALOAD [src] sa = (out,sb) /\
    eval_operand src s = SOME a /\ op_taint tn src = {} /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u. op_taint u out = {} /\ op_prov HG out = NONE /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!q. not_fresh_at sa q ==> lookup_var q t = lookup_var q s /\
        FLOOKUP HG q = FLOOKUP G q /\ op_taint u (Var q) = op_taint tn (Var q)) /\
      t.vs_allocas = s.vs_allocas /\ u.t_imm = tn.t_imm /\
      (!D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s) /\
      (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path F (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u)) /\
      (!q. not_fresh_at sa q ==> FLOOKUP u.t_var q = FLOOKUP tn.t_var q)
Proof
  rpt gen_tac >> disch_tac >>
  first_assum (mp_tac o MATCH_MP (SPEC_ALL emit_calldata_load_endpoint_ptr_origin_core_joint_frame)) >>
  disch_then strip_assume_tac >>
  qexistsl_tac [`HG`, `u`] >> simp[]
QED

Theorem emit_calldata_load_endpoint_ptr_origin_core:
  !src sa out sb s t a G tn cx ctx PG R.
    emit_op CALLDATALOAD [src] sa = (out,sb) /\
    eval_operand src s = SOME a /\ op_taint tn src = {} /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u. op_taint u out = {} /\ op_prov HG out = NONE /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!q. not_fresh_at sa q ==> lookup_var q t = lookup_var q s /\
        FLOOKUP HG q = FLOOKUP G q /\ op_taint u (Var q) = op_taint tn (Var q)) /\
      t.vs_allocas = s.vs_allocas /\ u.t_imm = tn.t_imm /\
      (!D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s) /\
      (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path F (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u))
Proof
  rpt gen_tac >> strip_tac >> drule_all emit_calldata_load_endpoint_ptr_origin_core_joint >>
  disch_then (strip_assume_tac o SPEC_ALL) >>
  qexistsl_tac [`HG`, `u`] >> simp[] >> metis_tac[]
QED

Theorem emit_calldata_load_endpoint_ptr_core:
  !src sa out sb s t a G tn cx ctx PG R.
    emit_op CALLDATALOAD [src] sa = (out,sb) /\
    eval_operand src s = SOME a /\ op_taint tn src = {} /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u. op_taint u out = {} /\ op_prov HG out = NONE /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!q. not_fresh_at sa q ==> lookup_var q t = lookup_var q s /\
        FLOOKUP HG q = FLOOKUP G q /\ op_taint u (Var q) = op_taint tn (Var q)) /\
      t.vs_allocas = s.vs_allocas /\ u.t_imm = tn.t_imm /\
      (!D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ ~ctx_has_dalloca ctx' /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s)
Proof
  rpt strip_tac >> drule_all emit_calldata_load_endpoint_ptr_origin_core >>
  disch_then (qspecl_then [`H`,`G`,`cx`,`ctx`,`PG`,`R`] strip_assume_tac) >>
  qexistsl_tac [`HG`,`u`] >> simp[]
QED

Theorem emit_calldata_load_endpoint_ptr:
  !src sa out sb s t a G tn cx ctx PG R.
    emit_op CALLDATALOAD [src] sa = (out,sb) /\
    eval_operand src s = SOME a /\ op_taint tn src = {} /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u. op_taint u out = {} /\ op_prov HG out = NONE /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!q. not_fresh_at sa q ==> lookup_var q t = lookup_var q s /\
        FLOOKUP HG q = FLOOKUP G q /\ op_taint u (Var q) = op_taint tn (Var q))
Proof
  rpt strip_tac >> drule_all emit_calldata_load_endpoint_ptr_core >>
  disch_then (qspecl_then [`H`,`G`,`cx`,`ctx`,`PG`,`R`] strip_assume_tac) >>
  qexistsl_tac [`HG`,`u`] >> simp[]
QED

Theorem emit_op_length:
  emit_op opc ops sa = (out,sb) ==> LENGTH (emitted_insts sa sb) = 1
Proof
  strip_tac >> drule emitted_insts_emit_op >> simp[]
QED

Theorem emit_op_run_index[local]:
  emit_op opc ops sa = (out,sb) /\ ~is_terminator opc /\
  run_inst_seq (emitted_insts sa sb) s = OK t ==>
  t.vs_inst_idx = s.vs_inst_idx
Proof
  strip_tac >> drule emitted_insts_emit_op >> strip_tac >>
  gvs[run_inst_seq_def, AllCaseEqs()] >>
  drule step_inst_base_preserves_inst_idx >> simp[mk_inst_def]
QED

Theorem emit_op_run_pc:
  emit_op opc ops sa = (out,sb) /\ ~is_terminator opc ==>
  run_inst_seq (emitted_insts sa sb) (s with vs_inst_idx := n) =
  exec_result_map (\v. v with vs_inst_idx := n)
    (run_inst_seq (emitted_insts sa sb) s)
Proof
  strip_tac >> drule emitted_insts_emit_op >> strip_tac >>
  irule run_inst_seq_inst_idx >> simp[mk_inst_def]
QED

Theorem calldata_ep_source_frag_ptr_origin_core:
  !src dyn ao sa ep sb s t p G tn cx ctx PG R.
    compile_getelemptr_abi src dyn ao CALLDATALOAD (Lit 0w) (Lit 0w) sa = (ep,sb) /\
    eval_operand src s = SOME p /\
    (!q. src = Var q ==> not_fresh_at sa q) /\
    op_taint tn src = {} /\ op_prov G src = NONE /\ ~s.vs_halted /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u. op_taint u ep = {} /\ op_prov HG ep = NONE /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\
          v = (t with vs_inst_idx := LENGTH (emitted_insts sa sb) + s.vs_inst_idx)) R /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!q. not_fresh_at sa q ==> lookup_var q t = lookup_var q s /\
        FLOOKUP HG q = FLOOKUP G q /\ op_taint u (Var q) = op_taint tn (Var q)) /\
      t.vs_allocas = s.vs_allocas /\ u.t_imm = tn.t_imm /\
      (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ ~ctx_has_dalloca ctx' /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path F (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u))
Proof
  rpt gen_tac >> Cases_on `dyn`
  >- suspend "dynamic"
  >> simp[compile_getelemptr_abi_def, calldata_pos_addr, comp_bind_def, comp_return_def] >>
  pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  `eval_operand (Lit (n2w ao)) s = SOME (n2w ao) /\
   op_taint tn (Lit (n2w ao)) = {} /\ op_prov G (Lit (n2w ao)) = NONE` by
    simp[eval_operand_def, op_taint_def, op_prov_def] >>
  drule_all (SIMP_RULE (srw_ss()) []
    (Q.SPEC `ADD` emit_scalar_binop_endpoint_ptr_origin_core)) >>
  disch_then (qspecl_then [`H`,`cx`,`ctx`,`PG`,`R`] mp_tac) >> strip_tac >>
  drule emitted_insts_emit_op >> strip_tac >>
  qexistsl_tac [`HG`,`u`] >> gvs[ADD1]
QED

Resume calldata_ep_source_frag_ptr_origin_core[dynamic]:
  simp[compile_getelemptr_abi_def, calldata_pos_addr, comp_bind_def, comp_return_def] >>
  pairarg_tac >> simp[] >> pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  rename1 `emit_op ADD [src; Lit (n2w ao)] sa = (head,c1)` >>
  rename1 `emit_op CALLDATALOAD [head] c1 = (off,c2)` >>
  pairarg_tac >> gvs[comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  `eval_operand (Lit (n2w ao)) s = SOME (n2w ao) /\
   op_taint tn (Lit (n2w ao)) = {} /\ op_prov G (Lit (n2w ao)) = NONE` by
    simp[eval_operand_def, op_taint_def, op_prov_def] >>
  drule_all (SIMP_RULE (srw_ss()) [] (Q.INST [`opc` |-> `ADD`] calldata_binary_repeat)) >> simp[] >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts sa c1) s = OK s1` >>
  drule_all (SIMP_RULE (srw_ss()) []
    (Q.SPEC `ADD` emit_scalar_binop_endpoint_ptr_origin_core)) >>
  disch_then (qspecl_then [`H`,`cx`,`ctx`,`PG`,`R`] mp_tac) >> strip_tac >>
  rename1 `op_taint u1 head = {}` >>
  rename1 `op_prov H1 head = NONE` >>
  `eval_operand head (s1 with vs_inst_idx := SUC s.vs_inst_idx) = SOME (p + n2w ao)` by simp[] >>
  drule_all (Q.INST [`s` |-> `s1 with vs_inst_idx := SUC s.vs_inst_idx`] calldata_read_repeat) >>
  strip_tac >> rename1 `run_inst_seq (emitted_insts c1 c2) _ = OK s2` >>
  qpat_x_assum `s2 = update_var _ _ _` kall_tac >>
  drule_all emit_calldata_load_endpoint_ptr_origin_core >>
  disch_then (qspecl_then [`H`,`H1`,`cx`,`ctx`,`PG`,`R`] mp_tac) >> strip_tac >>
  rename1 `op_taint u2 off = {}` >> rename1 `op_prov H2 off = NONE` >>
  `sa.cs_next_var <= c1.cs_next_var /\ c1.cs_next_var <= c2.cs_next_var /\
   cs_extends sa c1 /\ cs_extends c1 c2 /\ cs_extends c2 cs'` by
    metis_tac[ci_mono_emit_op, ci_mono_def, pairTheory.SND] >>
  `!q. not_fresh_at sa q ==> not_fresh_at c1 q` by
    (simp[not_fresh_at_def] >> metis_tac[LESS_EQ_TRANS]) >>
  `abi_decoder_operand_live sa.cs_next_var src /\
   abi_decoder_operand_live c1.cs_next_var src` by
    (Cases_on `src` >> gvs[abi_decoder_operand_live_def,
      abi_decoder_older_vars_def, not_fresh_at_def] >> metis_tac[]) >>
  `eval_operand src s2 = SOME p` by (fs[] >> metis_tac[]) >>
  `op_taint u2 src = {} /\ op_prov H2 src = NONE` by
    (Cases_on `src` >> gvs[op_taint_def, op_prov_def] >> metis_tac[]) >>
  `eval_operand src (s2 with vs_inst_idx := SUC (SUC s.vs_inst_idx)) = SOME p /\
   eval_operand off (s2 with vs_inst_idx := SUC (SUC s.vs_inst_idx)) =
     eval_operand off s2` by simp[] >>
  drule_all (SIMP_RULE (srw_ss()) [] (Q.INST [`opc` |-> `ADD`,
    `s` |-> `s2 with vs_inst_idx := SUC (SUC s.vs_inst_idx)`] calldata_binary_repeat)) >>
  disch_then (qspec_then `s` strip_assume_tac) >>
  rename1 `run_inst_seq (emitted_insts c2 cs') _ = OK s3` >>
  qpat_assum `emit_op ADD [src;off] c2 = _`
    (mp_then Any mp_tac (SIMP_RULE (srw_ss()) []
      (Q.SPEC `ADD` emit_scalar_binop_endpoint_ptr_origin_core))) >>
  disch_then (qspecl_then [`H`, `s2 with vs_inst_idx := SUC (SUC s.vs_inst_idx)`,
    `s3`] mp_tac) >> simp[] >>
  disch_then (qspecl_then [`H2`,`u2`,`cx`,`ctx`,`PG`,`R`] mp_tac) >> simp[] >> strip_tac >>
  rename1 `op_taint u3 actual_ptr = {}` >> rename1 `op_prov H3 actual_ptr = NONE` >>
  fs[] >>
  `frag_exec_ptr H cx ctx PG sa c2
    (\g z v. g = G /\ z = tn /\ v = s)
    (\g z v. g = H2 /\ z = u2 /\ v = (s2 with vs_inst_idx := SUC (SUC s.vs_inst_idx))) R` by
    (irule frag_exec_ptr_seq >> goal_assum (drule_at Any) >> simp[] >>
     goal_assum (drule_at Any) >> simp[]) >>
  `frag_exec_ptr H cx ctx PG sa cs'
    (\g z v. g = G /\ z = tn /\ v = s)
    (\g z v. g = H3 /\ z = u3 /\ v = (s3 with vs_inst_idx := SUC (SUC (SUC s.vs_inst_idx)))) R` by
    (irule frag_exec_ptr_seq >> goal_assum (drule_at Any) >> metis_tac[cs_extends_trans]) >>
  suspend "align"

QED

Resume calldata_ep_source_frag_ptr_origin_core[align]:
  `s1.vs_inst_idx = s.vs_inst_idx` by
    (irule emit_op_run_index >> goal_assum (drule_at Any) >>
     goal_assum (drule_at Any) >> simp[is_terminator_def]) >>
  `s1 with vs_inst_idx := s.vs_inst_idx = s1` by simp[venom_state_component_equality] >>
  `run_inst_seq (emitted_insts c1 c2) s1 = OK (s2 with vs_inst_idx := s.vs_inst_idx)` by
    (qpat_assum `emit_op CALLDATALOAD _ c1 = _` (mp_then Any mp_tac emit_op_run_pc) >>
     disch_then (qspecl_then [`s1 with vs_inst_idx := SUC s.vs_inst_idx`, `s.vs_inst_idx`] mp_tac) >>
     simp[is_terminator_def, exec_result_map_def]) >>
  `run_inst_seq (emitted_insts c2 cs') (s2 with vs_inst_idx := s.vs_inst_idx) =
    OK (s3 with vs_inst_idx := s.vs_inst_idx)` by
    (qpat_assum `emit_op ADD [src;off] c2 = _` (mp_then Any mp_tac emit_op_run_pc) >>
     disch_then (qspecl_then [`s2 with vs_inst_idx := SUC (SUC s.vs_inst_idx)`, `s.vs_inst_idx`] mp_tac) >>
     simp[is_terminator_def, exec_result_map_def]) >>
  `cs'.cs_current_insts = c1.cs_current_insts ++ emitted_insts c1 cs' /\
   emitted_insts c1 cs' = emitted_insts c1 c2 ++ emitted_insts c2 cs'` by
    (fs[inst_extends_def] >> metis_tac[emitted_insts_append, APPEND_ASSOC]) >>
  `run_inst_seq (emitted_insts c1 cs') s1 = OK (s3 with vs_inst_idx := s.vs_inst_idx)` by
    (qpat_assum `run_inst_seq (emitted_insts c1 c2) s1 = _`
       (mp_then Any mp_tac run_inst_seq_append) >>
     disch_then (qspec_then `emitted_insts c2 cs'` mp_tac) >> simp[]) >>
  `t = (s3 with vs_inst_idx := s.vs_inst_idx)` by
    (`emitted_insts sa cs' = emitted_insts sa c1 ++ emitted_insts c1 cs'` by
       (qspecl_then [`sa`,`c1`,`cs'`] mp_tac emitted_insts_append >>
        metis_tac[inst_extends_def, APPEND_ASSOC]) >>
     qpat_assum `run_inst_seq (emitted_insts sa c1) s = _`
       (mp_then Any mp_tac run_inst_seq_append) >>
     disch_then (qspec_then `emitted_insts c1 cs'` mp_tac) >> fs[]) >>
  `LENGTH (emitted_insts sa cs') = 3` by
    (`emitted_insts sa cs' = emitted_insts sa c1 ++ emitted_insts c1 cs'` by
       (qspecl_then [`sa`,`c1`,`cs'`] mp_tac emitted_insts_append >>
        metis_tac[inst_extends_def, APPEND_ASSOC]) >>
     `LENGTH (emitted_insts sa c1) = 1 /\
      LENGTH (emitted_insts c1 c2) = 1 /\
      LENGTH (emitted_insts c2 cs') = 1` by metis_tac[emit_op_length] >> simp[]) >>
  qexistsl_tac [`H3`,`u3`] >> simp[] >>
  conj_tac >- (fs[ADD1] >> metis_tac[]) >>
  conj_tac
  >- (rpt strip_tac >> fs[lookup_var_def] >>
      `not_fresh_at c1 q /\ not_fresh_at c2 q` by
        (gvs[not_fresh_at_def] >> metis_tac[LESS_EQ_TRANS]) >> metis_tac[]) >>
  suspend "origin"
QED

Resume calldata_ep_source_frag_ptr_origin_core[origin]:
  rpt strip_tac >>
  `c1.cs_current_bb = sa.cs_current_bb /\
   c2.cs_current_bb = c1.cs_current_bb /\
   LENGTH c1.cs_current_insts = SUC (LENGTH sa.cs_current_insts) /\
   LENGTH c2.cs_current_insts = SUC (LENGTH c1.cs_current_insts)` by
    (map_every (fn pat => qpat_assum pat
       (mp_then Any strip_assume_tac emitted_insts_emit_op))
       [`emit_op ADD [src; Lit _] _ = _`, `emit_op CALLDATALOAD _ _ = _`] >>
     imp_res_tac emit_op_same_blocks >> fs[same_blocks_def, inst_extends_def]) >>
  `s1.vs_current_bb = s.vs_current_bb /\ ~s1.vs_halted /\
   s2.vs_current_bb = s1.vs_current_bb` by
    (map_every (fn pat => qpat_assum pat
       (mp_then Any strip_assume_tac emitted_insts_emit_op))
       [`emit_op ADD [src; Lit _] _ = _`, `emit_op CALLDATALOAD _ _ = _`] >>
     gvs[run_inst_seq_def, step_inst_base_opcode_eqs, mk_inst_def,
       exec_pure2_def, exec_read1_def, update_var_def,
       eval_operand_def, lookup_var_def, FLOOKUP_UPDATE]) >>
  `fn_has_code sa c1 func /\ fn_has_code c1 c2 func /\ fn_has_code c2 cs' func` by
    metis_tac[fn_has_code_split, cs_extends_trans] >>
  `allocas_from lower (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
   allocas_from lower (s2 with vs_inst_idx := SUC (SUC s.vs_inst_idx))` by
    (gvs[allocas_from_def] >> metis_tac[]) >>
  map_every (fn pat => qpat_x_assum pat
    (qspecl_then [`D`,`lower`,`explicit`,`ctx'`,`func`] mp_tac))
    [`!D lower explicit ctx' func. _ ==> gas_origin_ptr_path F _ (s,G,tn) _ _`,
     `!D lower explicit ctx' func. _ ==> gas_origin_ptr_path F _ (_,H1,u1) _ _`,
     `!D lower explicit ctx' func. _ ==> gas_origin_ptr_path F _ (_,H2,u2) _ _`] >>
  simp[] >> rpt strip_tac >>
  metis_tac[gas_origin_ptr_path_append, APPEND]
QED

Finalise calldata_ep_source_frag_ptr_origin_core

Theorem calldata_ep_source_frag_ptr:
  !src dyn ao sa ep sb s t p G tn cx ctx PG R.
    compile_getelemptr_abi src dyn ao CALLDATALOAD (Lit 0w) (Lit 0w) sa = (ep,sb) /\
    eval_operand src s = SOME p /\
    (!q. src = Var q ==> not_fresh_at sa q) /\
    op_taint tn src = {} /\ op_prov G src = NONE /\ ~s.vs_halted /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u. op_taint u ep = {} /\ op_prov HG ep = NONE /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\
          v = (t with vs_inst_idx := LENGTH (emitted_insts sa sb) + s.vs_inst_idx)) R /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!q. not_fresh_at sa q ==> lookup_var q t = lookup_var q s /\
        FLOOKUP HG q = FLOOKUP G q /\ op_taint u (Var q) = op_taint tn (Var q))
Proof
  rpt gen_tac >> strip_tac >> drule_all calldata_ep_source_frag_ptr_origin_core >>
  disch_then (strip_assume_tac o SPEC_ALL) >>
  qexistsl_tac [`HG`,`u`] >> simp[]
QED

Theorem emit_ptr_offset_endpoint_ptr_origin_core_exact_frame_mode:
  !sa out sb root offset off s t a G tn total n cx ctx PG R.
    emit_op ADD [Var root; offset] sa = (out,sb) /\
    lookup_var root s = SOME a /\ ptr_covers G tn root s total /\
    eval_operand offset s = SOME (n2w off) /\
    op_taint tn offset = {} /\ op_prov G offset = NONE /\
    off + n <= total /\ w2n a + off < dimword(:256) /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u q. out = Var q /\
      lookup_var q t = SOME (n2w (w2n a + off)) /\
      ptr_covers HG u q (t with vs_inst_idx := SUC s.vs_inst_idx) n /\
      (~retaint ==> frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R) /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
        FLOOKUP HG x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x)) /\
      t.vs_allocas = s.vs_allocas /\ u.t_imm = tn.t_imm /\
      (~retaint ==> !D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s) /\
      (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path retaint (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u)) /\
      (!x. not_fresh_at sa x ==> FLOOKUP u.t_var x = FLOOKUP tn.t_var x)
Proof
  rpt gen_tac >> strip_tac >> drule emitted_insts_emit_op >> strip_tac >> gvs[] >>
  qabbrev_tac `q = "%" ++ toString sa.cs_next_var` >>
  `sb.cs_current_bb = sa.cs_current_bb` by
    (drule emit_op_same_blocks >> simp[same_blocks_def]) >>
  `t = update_var q (a + n2w off) s` by
    gvs[run_inst_seq_def, step_inst_base_opcode_eqs, mk_inst_def, exec_pure2_def,
      eval_operand_def] >>
  `!x. not_fresh_at sa x ==> x <> q` by
    (simp[not_fresh_at_def, Abbr `q`] >> metis_tac[LESS_EQ_REFL]) >>
  rename1 `ptr_covers G tn root s cap` >>
  `off + n <= cap /\ w2n a + off < dimword(:256)` by decide_tac >>
  drule_all_then (mp_tac o SPEC_ALL) emitted_ptr_scalar_offset_frag_ptr_origin_core_mode >>
  strip_tac >>
  qexistsl_tac [`Gf`,`tnf`] >>
  gvs[update_var_def, lookup_var_def, FLOOKUP_UPDATE, ptr_covers_def] >> metis_tac[]
QED

Theorem emit_ptr_offset_endpoint_ptr_origin_core_exact_frame:
  !sa out sb root offset off s t a G tn total n cx ctx PG R.
    emit_op ADD [Var root; offset] sa = (out,sb) /\
    lookup_var root s = SOME a /\ ptr_covers G tn root s total /\
    eval_operand offset s = SOME (n2w off) /\
    op_taint tn offset = {} /\ op_prov G offset = NONE /\
    off + n <= total /\ w2n a + off < dimword(:256) /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u q. out = Var q /\
      lookup_var q t = SOME (n2w (w2n a + off)) /\
      ptr_covers HG u q (t with vs_inst_idx := SUC s.vs_inst_idx) n /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
        FLOOKUP HG x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x)) /\
      t.vs_allocas = s.vs_allocas /\ u.t_imm = tn.t_imm /\
      (!D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s) /\
      (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path F (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u)) /\
      (!x. not_fresh_at sa x ==> FLOOKUP u.t_var x = FLOOKUP tn.t_var x)
Proof
  ACCEPT_TAC (REWRITE_RULE []
    (Q.INST [`retaint` |-> `F`] emit_ptr_offset_endpoint_ptr_origin_core_exact_frame_mode))
QED

Theorem emit_ptr_offset_endpoint_ptr_origin_core_mode:
  !sa out sb root offset off s t a G tn total n cx ctx PG R.
    emit_op ADD [Var root; offset] sa = (out,sb) /\
    lookup_var root s = SOME a /\ ptr_covers G tn root s total /\
    eval_operand offset s = SOME (n2w off) /\
    op_taint tn offset = {} /\ op_prov G offset = NONE /\
    off + n <= total /\ w2n a + off < dimword(:256) /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u q. out = Var q /\
      lookup_var q t = SOME (n2w (w2n a + off)) /\
      ptr_covers HG u q (t with vs_inst_idx := SUC s.vs_inst_idx) n /\
      (~retaint ==> frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R) /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
        FLOOKUP HG x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x)) /\
      t.vs_allocas = s.vs_allocas /\ u.t_imm = tn.t_imm /\
      (~retaint ==> !D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run retaint D lower fuel ctx' func PG HG u
          (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run retaint D lower fuel ctx' func PG G tn s) /\
      (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path retaint (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u))
Proof
  rpt gen_tac >> disch_tac >>
  first_assum (mp_tac o MATCH_MP (SPEC_ALL emit_ptr_offset_endpoint_ptr_origin_core_exact_frame_mode)) >>
  disch_then strip_assume_tac >>
  qexistsl_tac [`HG`, `u`, `q`] >> simp[] >>
  qpat_x_assum `ptr_covers HG u q (t with vs_inst_idx := _) n` mp_tac >>
  simp[ptr_covers_def, lookup_var_def]
QED

Theorem emit_ptr_offset_endpoint_ptr_origin_core:
  !sa out sb root offset off s t a G tn total n cx ctx PG R.
    emit_op ADD [Var root; offset] sa = (out,sb) /\
    lookup_var root s = SOME a /\ ptr_covers G tn root s total /\
    eval_operand offset s = SOME (n2w off) /\
    op_taint tn offset = {} /\ op_prov G offset = NONE /\
    off + n <= total /\ w2n a + off < dimword(:256) /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u q. out = Var q /\
      lookup_var q t = SOME (n2w (w2n a + off)) /\
      ptr_covers HG u q (t with vs_inst_idx := SUC s.vs_inst_idx) n /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
        FLOOKUP HG x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x)) /\
      t.vs_allocas = s.vs_allocas /\ u.t_imm = tn.t_imm /\
      (!D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s) /\
      (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path F (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u))
Proof
  ACCEPT_TAC (REWRITE_RULE [] (Q.INST [`retaint` |-> `F`] emit_ptr_offset_endpoint_ptr_origin_core_mode))
QED

Theorem emit_ptr_offset_endpoint_ptr_core:
  !sa out sb root offset off s t a G tn total n cx ctx PG R.
    emit_op ADD [Var root; offset] sa = (out,sb) /\
    lookup_var root s = SOME a /\ ptr_covers G tn root s total /\
    eval_operand offset s = SOME (n2w off) /\
    op_taint tn offset = {} /\ op_prov G offset = NONE /\
    off + n <= total /\ w2n a + off < dimword(:256) /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u q. out = Var q /\
      lookup_var q t = SOME (n2w (w2n a + off)) /\
      ptr_covers HG u q (t with vs_inst_idx := SUC s.vs_inst_idx) n /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
        FLOOKUP HG x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x)) /\
      t.vs_allocas = s.vs_allocas /\ u.t_imm = tn.t_imm /\
      (!D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ ~ctx_has_dalloca ctx' /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s)
Proof
  rpt strip_tac >> drule_all emit_ptr_offset_endpoint_ptr_origin_core >>
  disch_then (qspecl_then [`H`,`cx`,`ctx`,`PG`,`R`] strip_assume_tac) >>
  qexistsl_tac [`HG`,`u`,`q`] >> simp[]
QED

Theorem emit_ptr_offset_endpoint_ptr:
  !sa out sb root offset off s t a G tn total n cx ctx PG R.
    emit_op ADD [Var root; offset] sa = (out,sb) /\
    lookup_var root s = SOME a /\ ptr_covers G tn root s total /\
    eval_operand offset s = SOME (n2w off) /\
    op_taint tn offset = {} /\ op_prov G offset = NONE /\
    off + n <= total /\ w2n a + off < dimword(:256) /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u q. out = Var q /\
      lookup_var q t = SOME (n2w (w2n a + off)) /\
      ptr_covers HG u q (t with vs_inst_idx := SUC s.vs_inst_idx) n /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
        FLOOKUP HG x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x))
Proof
  rpt strip_tac >> drule_all emit_ptr_offset_endpoint_ptr_core >>
  disch_then (qspecl_then [`H`,`cx`,`ctx`,`PG`,`R`] strip_assume_tac) >>
  qexistsl_tac [`HG`,`u`,`q`] >> simp[]
QED

(* Supplied ordinary endpoint for a destination-navigation ADD. *)
Theorem emit_ptr_literal_offset_endpoint_ptr[local]:
  !sa out sb root vo s t a G tn total n cx ctx PG R.
    emit_op ADD [Var root; Lit (n2w vo)] sa = (out,sb) /\
    lookup_var root s = SOME a /\ ptr_covers G tn root s total /\
    vo + n <= total /\ w2n a + vo < dimword(:256) /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u q. out = Var q /\
      lookup_var q t = SOME (n2w (w2n a + vo)) /\
      ptr_covers HG u q (t with vs_inst_idx := SUC s.vs_inst_idx) n /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
        FLOOKUP HG x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x))
Proof
  rpt strip_tac >> irule emit_ptr_offset_endpoint_ptr >>
  rename1 `ptr_covers G tn root s cap` >> simp[] >>
  qexistsl_tac [`Lit (n2w vo)`, `root`, `cap`] >>
  simp[eval_operand_def, op_taint_def, op_prov_def] >> decide_tac
QED

Theorem calldata_member_setup_frag_ptr:
  !root src dyn ao vo sa ops sb s t a p G tn total n cx ctx PG R.
    abi_decode_member_setup (Var root) src CALLDATALOAD (Lit 0w) (Lit 0w) dyn ao vo sa = (ops,sb) /\
    eval_operand (Var root) s = SOME a /\ eval_operand src s = SOME p /\
    not_fresh_at sa root /\ (!q. src = Var q ==> not_fresh_at sa q) /\
    ptr_covers G tn root s total /\ op_taint tn src = {} /\ op_prov G src = NONE /\
    vo + n <= total /\ w2n a + vo < dimword(:256) /\ ~s.vs_halted /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u q. SND ops = Var q /\
      eval_operand (SND ops) t = SOME (n2w (w2n a + vo)) /\
      op_taint u (FST ops) = {} /\ op_prov HG (FST ops) = NONE /\
      ptr_covers HG u q (t with vs_inst_idx := LENGTH (emitted_insts sa sb) + s.vs_inst_idx) n /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := LENGTH (emitted_insts sa sb) + s.vs_inst_idx)) R /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
        FLOOKUP HG x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x))
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `abi_decode_member_setup _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp_tac bool_ss [abi_decode_member_setup_def, comp_bind_def, comp_return_def, LET_THM] >>
  pairarg_tac >> strip_tac >> gvs[] >> pairarg_tac >> gvs[] >>
  rename1 `compile_getelemptr_abi src dyn ao CALLDATALOAD (Lit 0w) (Lit 0w) sa = (ep,mid)` >>
  rename1 `emit_op ADD [Var root; Lit (n2w vo)] mid = (dst,sb)` >>
  `inst_extends sa mid /\ inst_extends mid sb` by
    (conj_tac >-
      (Cases_on `dyn` >>
       qpat_x_assum `compile_getelemptr_abi _ _ _ _ _ _ _ = _` mp_tac >>
       simp[compile_getelemptr_abi_def, calldata_pos_addr, comp_bind_def, comp_ignore_bind_def,
         comp_return_def] >> rpt (pairarg_tac >> gvs[]) >>
       strip_tac >> gvs[] >>
       imp_res_tac inst_extends_emit_op >>
       metis_tac[inst_extends_trans]) >>
     metis_tac[inst_extends_emit_op]) >>
  `emitted_insts sa sb = emitted_insts sa mid ++ emitted_insts mid sb` by
    (qspecl_then [`sa`,`mid`,`sb`] mp_tac emitted_insts_append >>
     fs[inst_extends_def]) >>
  `?v. run_inst_seq (emitted_insts sa mid) s = OK v` by
    (spose_not_then assume_tac >>
     qspecl_then [`emitted_insts sa mid`,`emitted_insts mid sb`,`s`] mp_tac run_inst_seq_append_err >>
     gvs[]) >>
  rename1 `run_inst_seq (emitted_insts sa mid) s = OK prepared` >>
  `run_inst_seq (emitted_insts mid sb) prepared = OK t` by
    (qpat_assum `run_inst_seq (emitted_insts sa mid) s = _`
       (mp_then Any mp_tac run_inst_seq_append) >>
     disch_then (qspec_then `emitted_insts mid sb` mp_tac) >> fs[]) >>
  drule_all calldata_ep_source_frag_ptr >>
  disch_then (qspecl_then [`H`,`cx`,`ctx`,`PG`,`R`] strip_assume_tac) >>
  rename1 `op_taint u1 ep = {}` >> rename1 `op_prov H1 ep = NONE` >>
  `lookup_var root prepared = SOME a /\ ptr_covers H1 u1 root prepared total'` by
    (gvs[eval_operand_def, ptr_covers_def] >> metis_tac[]) >>
  qabbrev_tac `sp = prepared with vs_inst_idx := LENGTH (emitted_insts sa mid) + s.vs_inst_idx` >>
  `run_inst_seq (emitted_insts mid sb) sp =
     OK (t with vs_inst_idx := sp.vs_inst_idx)` by
    (qpat_assum `emit_op ADD _ mid = _` (mp_then Any mp_tac emit_op_run_pc) >>
     disch_then (qspecl_then [`prepared`,`sp.vs_inst_idx`] mp_tac) >>
     simp[is_terminator_def, exec_result_map_def, Abbr `sp`]) >>
  `lookup_var root sp = SOME a /\ ptr_covers H1 u1 root sp total' /\
   vo + n <= total' /\ w2n a + vo < dimword(:256)` by
    (gvs[Abbr `sp`, lookup_var_def, ptr_covers_def] >> decide_tac) >>
  drule_all emit_ptr_literal_offset_endpoint_ptr >>
  disch_then (qspecl_then [`H`,`cx`,`ctx`,`PG`,`R`] strip_assume_tac) >>
  `LENGTH (emitted_insts mid sb) = 1` by metis_tac[emit_op_length] >>
  `same_blocks sa mid /\ same_blocks mid sb` by
    (conj_tac >-
      (Cases_on `dyn` >>
       qpat_x_assum `compile_getelemptr_abi _ _ _ _ _ _ _ = _` mp_tac >>
       simp[compile_getelemptr_abi_def, calldata_pos_addr, comp_bind_def, comp_ignore_bind_def,
         comp_return_def] >> rpt (pairarg_tac >> gvs[]) >>
       metis_tac[emit_op_same_blocks, same_blocks_trans]) >>
     metis_tac[emit_op_same_blocks]) >>
  `cs_extends sa mid /\ cs_extends mid sb` by
    (conj_tac >> irule cs_extends_same_block >> fs[inst_extends_def, same_blocks_def]) >>
  `frag_exec_ptr H cx ctx PG sa sb
    (\g z v. g = G /\ z = tn /\ v = s)
    (\g z v. g = HG /\ z = u /\
      v = (t with vs_inst_idx := LENGTH (emitted_insts sa sb) + s.vs_inst_idx)) R` by
    (irule frag_exec_ptr_seq >>
     qexistsl_tac [`(\g z v. g = H1 /\ z = u1 /\ v = sp)`, `mid`] >>
     `LENGTH (emitted_insts sa sb) + s.vs_inst_idx = SUC sp.vs_inst_idx` by
       simp[Abbr `sp`, ADD1] >>
     simp[] >>
     qpat_x_assum `frag_exec_ptr _ _ _ _ mid sb _ _ _` mp_tac >>
     simp_tac (srw_ss()) []) >>
  `!x. not_fresh_at sa x ==> not_fresh_at mid x` by
    (drule (calldata_pos abiDecoderReentryPointerTheory.abi_decoder_member_pointer_counters) >> strip_tac >>
     Cases_on `dyn` >> gvs[not_fresh_at_def] >> metis_tac[LESS_EQ_TRANS, LESS_EQ_ADD]) >>
  `!x. ep = Var x ==> not_fresh_at mid x` by
    (drule (calldata_pos abiDecoderReentryPointerTheory.abi_decoder_member_pointer_counters) >> strip_tac >>
     Cases_on `ep` >> gvs[abi_decoder_operand_live_def, abi_decoder_older_vars_def, not_fresh_at_def]) >>
  `op_taint u ep = {} /\ op_prov HG ep = NONE` by
    (Cases_on `ep` >> gvs[op_taint_def, op_prov_def] >> metis_tac[]) >>
  qexistsl_tac [`HG`,`u`,`q`] >>
  gvs[Abbr `sp`, eval_operand_def, lookup_var_def, ptr_covers_def] >>
  metis_tac[]
QED

Theorem emit_mload_clean_endpoint_ptr_origin_core_exact_frame_mode:
  !sa out sb q s t a G tn cx ctx PG R.
    emit_op MLOAD [Var q] sa = (out,sb) /\
    lookup_var q s = SOME a /\ ptr_covers G tn q s 32 /\
    (!i. w2n a <= i /\ i < w2n a + 32 ==> i NOTIN tn.t_mem) /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u. op_taint u out = {} /\ op_prov HG out = NONE /\
      (~retaint ==> frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R) /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
        FLOOKUP HG x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x)) /\
      t.vs_allocas = s.vs_allocas /\ u.t_imm = tn.t_imm /\
      (~retaint ==> !D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s) /\
      (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        ~s.vs_halted /\ w2n a + 32 <= s.vs_alloca_next /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path retaint (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u)) /\
      (!x. not_fresh_at sa x ==> FLOOKUP u.t_var x = FLOOKUP tn.t_var x)
Proof
  rpt gen_tac >> strip_tac >> drule emitted_insts_emit_op >> strip_tac >> gvs[] >>
  qabbrev_tac `x = "%" ++ toString sa.cs_next_var` >>
  `sb.cs_current_bb = sa.cs_current_bb` by
    (drule emit_op_same_blocks >> simp[same_blocks_def]) >>
  `t = update_var x (mload (w2n a) s) s` by
    gvs[run_inst_seq_def, step_inst_base_opcode_eqs, mk_inst_def, exec_read1_def,
      eval_operand_def] >>
  qabbrev_tac `ins = mk_inst sa.cs_next_id MLOAD [Var q] [x]` >>
  qabbrev_tac `HG = step_prov PG G ins t` >>
  qabbrev_tac `u = step_taint ins s t tn` >>
  `op_taint u (Var x) = {} /\ op_prov HG (Var x) = NONE /\
   t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
   t.vs_allocas = s.vs_allocas /\
   u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\
   u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
   (!y. y <> x ==> lookup_var y t = lookup_var y s /\
     FLOOKUP HG y = FLOOKUP G y /\ op_taint u (Var y) = op_taint tn (Var y))` by
    (irule setup_mload_ghost >> qexistsl_tac [`PG`,`a`,`sa.cs_next_id`,`q`] >>
     simp[Abbr `HG`, Abbr `u`, Abbr `ins`]) >>
  `!y. not_fresh_at sa y ==> y <> x` by
    (simp[not_fresh_at_def, Abbr `x`] >> metis_tac[LESS_EQ_REFL]) >>
  `!y. not_fresh_at sa y ==> FLOOKUP u.t_var y = FLOOKUP tn.t_var y` by
    (rpt strip_tac >>
     simp[Abbr `u`, Abbr `ins`, step_taint_def, mk_inst_def,
       set_var_taint_def, FLOOKUP_UPDATE]) >>
  `!D lower ctx' func.
    fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
    s.vs_current_bb = sa.cs_current_bb /\
    s.vs_inst_idx = LENGTH sa.cs_current_insts /\
    (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
      (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
    !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s` by
    (rpt gen_tac >> strip_tac >>
     irule setup_mload_continuation >> simp[] >>
     goal_assum (drule_at Any) >> simp[Abbr `HG`, Abbr `u`, Abbr `ins`] >>
     goal_assum (drule_at Any) >> gvs[Abbr `x`]) >>
  `!D lower explicit ctx' func.
    fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
    ~s.vs_halted /\ w2n a + 32 <= s.vs_alloca_next /\
    s.vs_current_bb = sa.cs_current_bb /\
    s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
    gas_origin_ptr_path retaint (D,lower,explicit,ctx',func,PG) (s,G,tn) []
      (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u)` by
   (rpt strip_tac >>
    drule_all fn_has_code_same_block >> strip_tac >>
    `get_instruction bb s.vs_inst_idx = SOME ins` by
      (first_x_assum (qspec_then `0` mp_tac) >> simp[Abbr `ins`, Abbr `x`]) >>
    `LENGTH sb.cs_current_insts = SUC s.vs_inst_idx` by simp[] >>
    `u = mode_step_taint retaint ins s t tn` by
      simp[Abbr `u`, Abbr `ins`, mk_inst_def, mode_step_taint_non_alloca] >>
    pop_assum SUBST1_TAC >>
    simp[NoAsms, Abbr `HG`] >>
    qpat_x_assum `LENGTH sb.cs_current_insts = SUC s.vs_inst_idx`
      (fn th => pure_rewrite_tac [th]) >>
    irule straight_line_step_origin_mode >>
    simp[Abbr `ins`, mk_inst_def, is_terminator_def,
      inst_dload_in_section_other] >>
    rpt conj_tac >>
    TRY (gvs[update_var_def] >> NO_TAC) >>
    TRY (gvs[step_inst_base_opcode_eqs, exec_read1_def, eval_operand_def] >> NO_TAC) >>
    TRY (gvs[mk_inst_def] >> NO_TAC) >>
    TRY (gvs[SRULE [mk_inst_def] below_frontier_MLOAD, eval_operand_def] >> NO_TAC) >>
    gvs[ptr_covers_def] >>
    simp[ptr_inst_ok_def, access_ok_def, taint_ok_def,
      source_memory_write_ranges_def, source_memory_read_ranges_def,
      eval_operand_def] >>
    conj_tac >- (rpt strip_tac >> gvs[mem_read_ops_def] >> metis_tac[]) >>
    simp[step_inst_non_invoke] >>
    asm_simp_tac bool_ss [step_inst_base_opcode_eqs, instruction_accessors,
      instruction_accfupds, combinTheory.K_THM, opcode_case_def] >>
    simp[exec_read1_def, eval_operand_def, update_var_def]) >>
  qexistsl_tac [`HG`,`u`] >>
  gvs[Abbr `x`] >>
  (reverse conj_tac >- metis_tac[]) >>
  strip_tac >> irule ptr_fragment_step >> simp[Abbr `ins`, mk_inst_def, is_terminator_def] >>
  rpt strip_tac >> gvs[] >> qexists_tac `update_var (STRING #"%" (toString sa.cs_next_var)) (mload (w2n a) s) s` >>
  simp[Abbr `HG`, Abbr `u`, step_inst_base_opcode_eqs, mk_inst_def,
    exec_read1_def, eval_operand_def, update_var_def] >>
  rpt strip_tac >> irule (SRULE [mk_inst_def] ptr_inst_ok_mload) >> simp[]
QED

Theorem emit_mload_clean_endpoint_ptr_origin_core_exact_frame:
  !sa out sb q s t a G tn cx ctx PG R.
    emit_op MLOAD [Var q] sa = (out,sb) /\
    lookup_var q s = SOME a /\ ptr_covers G tn q s 32 /\
    (!i. w2n a <= i /\ i < w2n a + 32 ==> i NOTIN tn.t_mem) /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u. op_taint u out = {} /\ op_prov HG out = NONE /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
        FLOOKUP HG x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x)) /\
      t.vs_allocas = s.vs_allocas /\ u.t_imm = tn.t_imm /\
      (!D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s) /\
      (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        ~s.vs_halted /\ w2n a + 32 <= s.vs_alloca_next /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path F (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u)) /\
      (!x. not_fresh_at sa x ==> FLOOKUP u.t_var x = FLOOKUP tn.t_var x)
Proof
  ACCEPT_TAC (REWRITE_RULE []
    (Q.INST [`retaint` |-> `F`] emit_mload_clean_endpoint_ptr_origin_core_exact_frame_mode))
QED

Theorem emit_mload_clean_endpoint_ptr_origin_core_mode:
  !sa out sb q s t a G tn cx ctx PG R.
    emit_op MLOAD [Var q] sa = (out,sb) /\
    lookup_var q s = SOME a /\ ptr_covers G tn q s 32 /\
    (!i. w2n a <= i /\ i < w2n a + 32 ==> i NOTIN tn.t_mem) /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u. op_taint u out = {} /\ op_prov HG out = NONE /\
      (~retaint ==> frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R) /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
        FLOOKUP HG x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x)) /\
      t.vs_allocas = s.vs_allocas /\ u.t_imm = tn.t_imm /\
      (~retaint ==> !D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run retaint D lower fuel ctx' func PG HG u
          (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run retaint D lower fuel ctx' func PG G tn s) /\
      (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        ~s.vs_halted /\ w2n a + 32 <= s.vs_alloca_next /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path retaint (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u))
Proof
  rpt gen_tac >> disch_tac >>
  first_assum (mp_tac o MATCH_MP (SPEC_ALL emit_mload_clean_endpoint_ptr_origin_core_exact_frame_mode)) >>
  disch_then strip_assume_tac >>
  qexistsl_tac [`HG`, `u`] >> simp[]
QED

Theorem emit_mload_clean_endpoint_ptr_origin_core:
  !sa out sb q s t a G tn cx ctx PG R.
    emit_op MLOAD [Var q] sa = (out,sb) /\
    lookup_var q s = SOME a /\ ptr_covers G tn q s 32 /\
    (!i. w2n a <= i /\ i < w2n a + 32 ==> i NOTIN tn.t_mem) /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u. op_taint u out = {} /\ op_prov HG out = NONE /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
        FLOOKUP HG x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x)) /\
      t.vs_allocas = s.vs_allocas /\ u.t_imm = tn.t_imm /\
      (!D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s) /\
      (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        ~s.vs_halted /\ w2n a + 32 <= s.vs_alloca_next /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path F (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u))
Proof
  ACCEPT_TAC (REWRITE_RULE [] (Q.INST [`retaint` |-> `F`] emit_mload_clean_endpoint_ptr_origin_core_mode))
QED

Theorem emit_mload_clean_endpoint_ptr_core:
  !sa out sb q s t a G tn cx ctx PG R.
    emit_op MLOAD [Var q] sa = (out,sb) /\
    lookup_var q s = SOME a /\ ptr_covers G tn q s 32 /\
    (!i. w2n a <= i /\ i < w2n a + 32 ==> i NOTIN tn.t_mem) /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u. op_taint u out = {} /\ op_prov HG out = NONE /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
        FLOOKUP HG x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x)) /\
      t.vs_allocas = s.vs_allocas /\ u.t_imm = tn.t_imm /\
      (!D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ ~ctx_has_dalloca ctx' /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s)
Proof
  rpt strip_tac >> drule_all emit_mload_clean_endpoint_ptr_origin_core >>
  disch_then (qspecl_then [`H`,`cx`,`ctx`,`PG`,`R`] strip_assume_tac) >>
  qexistsl_tac [`HG`,`u`] >> simp[] >> metis_tac[]
QED

Theorem emit_mload_clean_endpoint_ptr:
  !sa out sb q s t a G tn cx ctx PG R.
    emit_op MLOAD [Var q] sa = (out,sb) /\
    lookup_var q s = SOME a /\ ptr_covers G tn q s 32 /\
    (!i. w2n a <= i /\ i < w2n a + 32 ==> i NOTIN tn.t_mem) /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u. op_taint u out = {} /\ op_prov HG out = NONE /\
      frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R /\
      t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
      u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
      (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
        FLOOKUP HG x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x))
Proof
  rpt strip_tac >> drule_all emit_mload_clean_endpoint_ptr_core >>
  disch_then (qspecl_then [`H`,`cx`,`ctx`,`PG`,`R`] strip_assume_tac) >>
  qexistsl_tac [`HG`,`u`] >> simp[]
QED
