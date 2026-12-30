(* One member's setup, before the child decoder is entered. *)
Theory abiDecodeRejectMemberSetup
Ancestors
  abiDecoderMemberSetup abiDecoderMemberCode exprSimAbiDecodeCompositePrefix
  emitHelper emitHelperProps compileEnv fragExec exprSimAccounts
  abiDecoderReentryAddress abiDecoderReentryPointer abiDecoderReentry abiDecodeStaticProps
  decoderNavigationPtr abiDecodePtrRead loweringStateRelDefs fragGasOriginPtr bodyPtrDefs
  allocaHistory venomState words arithmetic ptrDiscipline finite_map
  ghostPcTransportPtr abiEncoderPathProps decoderMemberPrefixPtr
  abiMalformedRecursiveInterface abiDecodePtrMemberFrame decoderGhostFramePtr
  bodyPtrSignedConvertSourceFrame bodyBinopFragMemory stmtReasonLitFragMemory
  freshWrites abiDecodeRejectMemberOffset abiMalformedNavigation allocaSiteResource
  abiDecoderContract[qualified,ignore_grammar] exprLoweringProps[qualified,ignore_grammar]

Theorem malformed_table_setup_split[local]:
  abi_decode_member_setup dst src MLOAD base_op hi dyn ao vo st = (ops,en) /\
  fn_has_code st en func ==>
  ?mid. compile_getelemptr_abi src dyn ao MLOAD base_op hi st = (FST ops,mid) /\
    emit_op ADD [dst;Lit (n2w vo)] mid = (SND ops,en) /\
    mid.cs_blocks = st.cs_blocks /\ mid.cs_current_bb = st.cs_current_bb /\
    inst_extends st mid /\ inst_extends mid en /\
    fn_has_code st mid func /\ fn_has_code mid en func /\
    mid.cs_next_var <= en.cs_next_var
Proof
  strip_tac >>
  qpat_x_assum `abi_decode_member_setup _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp_tac bool_ss [abi_decode_member_setup_def, comp_bind_def, comp_return_def, LET_THM] >>
  pairarg_tac >> strip_tac >> gvs[] >> pairarg_tac >> gvs[] >>
  rename1 `compile_getelemptr_abi _ _ _ _ _ _ st = (_,mid)` >>
  rename1 `emit_op ADD _ mid = (_,en)` >>
  drule abi_decode_member_pointer_prefix_shape >> strip_tac >>
  `inst_extends mid en` by metis_tac[inst_extends_emit_op] >>
  `cs_extends st mid` by
    (simp[cs_extends_def] >> fs[inst_extends_def]) >>
  drule emit_op_extends_next_var >> strip_tac >>
  drule_all fn_has_code_split >> strip_tac >>
  simp[]
QED

(* Static navigation changes just the temporary and the physical PC. *)
Theorem malformed_table_static_position_mode[local]:
  compile_getelemptr_abi (Var source) F ao MLOAD (Lit 0w) hi sa = (out,sb) /\
  fn_has_code sa sb func /\ retpc_shape_ok func /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  lookup_var source s = SOME (n2w p) /\ p < dimword (:256) /\
  op_taint tn (Var source) = {} /\ not_fresh_at sa source /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\
  sb.cs_next_var <= ceiling.cs_next_var /\ fresh_vars_wrt ceiling s ==>
  ?r H u y. out = Var y /\ eval_operand out r = SOME (n2w (p+ao)) /\
    op_taint u out = {} /\ op_prov H out = op_prov G (Var source) /\
    (?i. MEM i (fn_insts func) /\ i.inst_opcode = ADD /\ MEM y i.inst_outputs) /\
    r = s with <|vs_vars := r.vs_vars; vs_inst_idx := LENGTH sb.cs_current_insts|> /\
    fresh_vars_wrt ceiling r /\
    u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\
    u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==> lookup_var x r = lookup_var x s /\
      FLOOKUP H x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x)) /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK r,H,u))
Proof
  strip_tac >> drule getelemptr_static_emit >> strip_tac >>
  `eval_operand (Lit (n2w ao)) s = SOME (n2w ao) /\
   op_taint tn (Lit (n2w ao)) = {} /\ op_prov G (Lit (n2w ao)) = NONE` by
    simp[eval_operand_def, op_taint_def, op_prov_def] >>
  drule_all abi_decode_pointer_add_origin_mode >>
  disch_then (qspecl_then [`retaint`,`PG`] (qx_choosel_then [`y`,`r`,`H`,`u`] strip_assume_tac)) >>
  `op_prov H (Var source) = op_prov G (Var source)` by simp[op_prov_def] >>
  `fresh_vars_wrt ceiling r` by
    (drule emitted_insts_emit_op >> strip_tac >> gvs[fresh_vars_wrt_def] >>
     rpt strip_tac >>
     `n <> sa.cs_next_var` by decide_tac >>
     qpat_assum `!n. _ ==> _ NOTIN FDOM s.vs_vars` (qspec_then `n` mp_tac) >>
     simp[ASCIInumbersTheory.toString_inj]) >>
  qexistsl_tac [`r`,`H`,`u`,`y`] >>
  fs[abi_decode_end_operand_def, w2n_n2w, LESS_MOD, venom_state_component_equality] >>
  qexists_tac `i` >> simp[]
QED

Theorem malformed_table_static_position[local]:
  compile_getelemptr_abi (Var source) F ao MLOAD (Lit 0w) hi sa = (out,sb) /\
  fn_has_code sa sb func /\ retpc_shape_ok func /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  lookup_var source s = SOME (n2w p) /\ p < dimword (:256) /\
  op_taint tn (Var source) = {} /\ not_fresh_at sa source /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\
  sb.cs_next_var <= ceiling.cs_next_var /\ fresh_vars_wrt ceiling s ==>
  ?r H u y. out = Var y /\ eval_operand out r = SOME (n2w (p+ao)) /\
    op_taint u out = {} /\ op_prov H out = op_prov G (Var source) /\
    (?i. MEM i (fn_insts func) /\ i.inst_opcode = ADD /\ MEM y i.inst_outputs) /\
    r = s with <|vs_vars := r.vs_vars; vs_inst_idx := LENGTH sb.cs_current_insts|> /\
    fresh_vars_wrt ceiling r /\
    u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\
    u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==> lookup_var x r = lookup_var x s /\
      FLOOKUP H x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x)) /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK r,H,u))
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] malformed_table_static_position_mode)
QED

Theorem malformed_table_destination_add_mode[local]:
  emit_op ADD [Var output; Lit (n2w vo)] mid = (dst,en) /\
  fn_has_code mid en func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp r) /\ ~r.vs_halted /\
  r.vs_current_bb = mid.cs_current_bb /\ r.vs_inst_idx = LENGTH mid.cs_current_insts /\
  lookup_var output r = SOME (n2w d) /\ ptr_covers G tn output r outsz /\
  vo + k <= outsz /\ d + vo < dimword (:256) /\ allocas_from lo r /\
  en.cs_next_var <= ceiling.cs_next_var /\ fresh_vars_wrt ceiling r ==>
  ?t H u x. dst = Var x /\ eval_operand dst t = SOME (n2w (d+vo)) /\
    ptr_covers H u x t k /\ fresh_vars_wrt ceiling t /\
    t = r with <|vs_vars := t.vs_vars; vs_inst_idx := LENGTH en.cs_current_insts|> /\
    u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\
    u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
    (!x. not_fresh_at mid x ==> lookup_var x t = lookup_var x r /\
      FLOOKUP H x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x)) /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (r,G,tn) [] (OK t,H,u))
Proof
  strip_tac >>
  `eval_operand (Var output) r = SOME (n2w d) /\
   eval_operand (Lit (n2w vo)) r = SOME (n2w vo) /\
   op_taint tn (Lit (n2w vo)) = {} /\ op_prov G (Lit (n2w vo)) = NONE` by
    simp[eval_operand_def, op_taint_def, op_prov_def] >>
  drule_all (SIMP_RULE bool_ss [] (Q.INST [`opc` |-> `ADD`] abi_decoder_binary_reentry)) >>
  strip_tac >> qmatch_asmsub_abbrev_tac `OK raw` >>
  `w2n (n2w d : bytes32) = d` by simp[w2n_n2w, LESS_MOD] >>
  `w2n (n2w d : bytes32) + vo < dimword (:256)` by simp[] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp r` by simp[] >>
  drule_all member_navigation_emit_pointer_pc_uniform_origin_mode >>
  disch_then (qspecl_then [`retaint`,`PG`] (qx_choose_then `x`
    (qx_choose_then `H` (qx_choose_then `u` strip_assume_tac)))) >>
  qexistsl_tac [`raw with vs_inst_idx := LENGTH en.cs_current_insts`,`H`,`u`,`x`] >>
  simp[fresh_vars_wrt_inst_idx, eval_operand_def, word_add_n2w] >>
  conj_tac >- simp[Abbr `raw`, update_var_def] >>
  `r with vs_inst_idx := LENGTH mid.cs_current_insts = r` by
    (qpat_assum `r.vs_inst_idx = _` (fn th => once_rewrite_tac [GSYM th]) >>
     simp[venom_state_fupdselfid]) >>
  gvs[lookup_var_def]
QED

Theorem malformed_table_destination_add[local]:
  emit_op ADD [Var output; Lit (n2w vo)] mid = (dst,en) /\
  fn_has_code mid en func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp r) /\ ~r.vs_halted /\
  r.vs_current_bb = mid.cs_current_bb /\ r.vs_inst_idx = LENGTH mid.cs_current_insts /\
  lookup_var output r = SOME (n2w d) /\ ptr_covers G tn output r outsz /\
  vo + k <= outsz /\ d + vo < dimword (:256) /\ allocas_from lo r /\
  en.cs_next_var <= ceiling.cs_next_var /\ fresh_vars_wrt ceiling r ==>
  ?t H u x. dst = Var x /\ eval_operand dst t = SOME (n2w (d+vo)) /\
    ptr_covers H u x t k /\ fresh_vars_wrt ceiling t /\
    t = r with <|vs_vars := t.vs_vars; vs_inst_idx := LENGTH en.cs_current_insts|> /\
    u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\
    u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
    (!x. not_fresh_at mid x ==> lookup_var x t = lookup_var x r /\
      FLOOKUP H x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x)) /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (r,G,tn) [] (OK t,H,u))
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] malformed_table_destination_add_mode)
QED

(* Read-only setup changes the physical PC and temporary registers only. *)
Theorem malformed_table_resource_frame[local]:
  stmt_state_rel (H : (bool # bytes32 # type_value) list # num list)
    ctx func cenv cx es s /\ local_ptrs_reserved cenv st /\
  t = s with <|vs_vars := t.vs_vars; vs_inst_idx := t.vs_inst_idx|> /\
  (!x. not_fresh_at st x ==> lookup_var x t = lookup_var x s) ==>
  abi_malformed_resource_post ctx func cenv cx es st.cs_next_var sites dstid s t
Proof
  strip_tac >> irule abi_malformed_resource_post_frame_intro >>
  `!H0 : (bool # bytes32 # type_value) list # num list.
      stmt_state_rel H0 ctx func cenv cx es s ==>
      stmt_state_rel H0 ctx func cenv cx es t` by
    (rpt strip_tac >> irule stmt_state_rel_readonly_vars_pc >>
     qexistsl_tac [`s`,`st`] >> simp[]) >>
  `stmt_state_rel H ctx func cenv cx es t` by simp[] >>
  `t.vs_allocas = s.vs_allocas /\ t.vs_alloca_next = s.vs_alloca_next /\
   t.vs_memory = s.vs_memory /\ t.vs_labels = s.vs_labels` by
    (qpat_assum `t = s with <|vs_vars := _; vs_inst_idx := _|>`
       (fn th => once_rewrite_tac [th]) >> simp[]) >>
  simp[] >> conj_tac
  >- (Cases >> simp[eval_operand_def, abi_decoder_operand_live_def,
                   abi_decoder_older_vars_def, GSYM not_fresh_at_def]) >>
  qexists_tac `H` >> simp[]
QED

Theorem malformed_table_setup_history[local]:
  abi_decode_member_setup dst pos MLOAD src hi dyn ao vo st = (ops,en) /\
  fn_has_code st en func /\ alloca_history func s /\
  s.vs_current_bb = st.cs_current_bb /\ s.vs_inst_idx = LENGTH st.cs_current_insts /\
  t = s with <|vs_vars := t.vs_vars; vs_inst_idx := LENGTH en.cs_current_insts|> ==>
  alloca_history func t /\ en.cs_current_bb = st.cs_current_bb
Proof
  strip_tac >>
  `abi_decode_source_opcode MLOAD` by simp[abiDecoderContractTheory.abi_decode_source_opcode_def] >>
  drule_all abi_decode_member_setup_shape >> strip_tac >> simp[] >>
  `en.cs_current_insts = st.cs_current_insts ++ emitted_insts st en` by
    simp[exprLoweringPropsTheory.emitted_insts_def, rich_listTheory.DROP_LENGTH_APPEND] >>
  drule_all fn_has_code_code >> strip_tac >>
  `?rest. DROP s.vs_inst_idx bb.bb_instructions = emitted_insts st en ++ rest` by
    fs[rich_listTheory.IS_PREFIX_APPEND] >>
  `EVERY (\i. i.inst_opcode <> ALLOCA) (emitted_insts st en)` by
    (fs[listTheory.EVERY_MEM] >> metis_tac[venomInstTheory.is_alloca_op_def]) >>
  `t.vs_allocas = s.vs_allocas /\ t.vs_current_bb = s.vs_current_bb /\
   t.vs_inst_idx = s.vs_inst_idx + LENGTH (emitted_insts st en)` by
    (qpat_assum `t = s with <|vs_vars := _; vs_inst_idx := _|>`
       (fn th => once_rewrite_tac [th]) >> simp[listTheory.LENGTH_APPEND]) >>
  `alloca_history func (t with vs_inst_idx := s.vs_inst_idx + LENGTH (emitted_insts st en))` by
    (irule alloca_history_no_alloca_slice >> gvs[]) >>
  qpat_x_assum `alloca_history func (t with vs_inst_idx := _)` mp_tac >>
  qpat_x_assum `t.vs_inst_idx = _` (fn th => simp[GSYM th, venom_state_fupdselfid])
QED

Theorem malformed_table_member_setup_mode:
  abi_decode_member_setup (Var output) (Var source) MLOAD (Lit 0w) hi dyn ao vo st = (ops,en) /\
  abi_malformed_entry H ctx func cenv cx es st sites dstid live
    (Lit 0w) hi (Var source) (Var output) B L xs b d outsz s /\
  fn_has_code st en func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ ~s.vs_halted /\
  s.vs_current_bb = st.cs_current_bb /\ s.vs_inst_idx = LENGTH st.cs_current_insts /\
  alloca_history func s /\ allocas_from lo s /\ lo <= s.vs_alloca_next /\
  abi_decode_ptr_window G tn s source (n2w (B+b)) (L-b) /\ ptr_covers G tn output s outsz /\
  (?b sz. FLOOKUP G source = SOME (b,sz) /\ 0 < sz /\ b+sz < 2 ** 254) /\
  ~retpc_var func source /\ (?ep. hi = Var ep /\ ~retpc_var func ep) /\
  abi_decode_end_operand G tn (Var source) hi /\
  en.cs_next_var <= ceiling.cs_next_var /\ fresh_vars_wrt ceiling s /\
  vo + k <= outsz /\ b + ao + (if dyn then 32 else 0) <= L ==>
  (?r G1 tn1. r.vs_accounts = s.vs_accounts /\ r.vs_transient = s.vs_transient /\
    r.vs_immutables = s.vs_immutables /\ r.vs_call_ctx = s.vs_call_ctx /\
    !D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (Abort Revert_abort r,G1,tn1)) \/
  (?t H1 u x y. SND ops = Var x /\ FST ops = Var y /\
    abi_malformed_entry H ctx func cenv cx es en sites dstid live
      (Lit 0w) hi (FST ops) (Var x) B L xs
      (b + (if dyn then abi_head_word (DROP (b+ao) xs) else ao)) (d+vo) k t /\
    abi_malformed_resource_post ctx func cenv cx es st.cs_next_var sites dstid s t /\
    ptr_covers H1 u x t k /\
    abi_decode_ptr_window H1 u t y
      (n2w (B+(b + (if dyn then abi_head_word (DROP (b+ao) xs) else ao))))
      (L-(b + (if dyn then abi_head_word (DROP (b+ao) xs) else ao))) /\
    abi_decode_end_operand H1 u (Var y) hi /\
    FLOOKUP H1 y = FLOOKUP G source /\
    (?i. MEM i (fn_insts func) /\ i.inst_opcode = ADD /\ MEM y i.inst_outputs) /\
    ~t.vs_halted /\ t.vs_current_bb = en.cs_current_bb /\
    t.vs_inst_idx = LENGTH en.cs_current_insts /\ fresh_vars_wrt ceiling t /\
    alloca_history func t /\ allocas_from lo t /\ lo <= t.vs_alloca_next /\
    t.vs_accounts = s.vs_accounts /\ t.vs_transient = s.vs_transient /\
    t.vs_immutables = s.vs_immutables /\ t.vs_call_ctx = s.vs_call_ctx /\
    u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
    (!x. not_fresh_at st x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP H1 x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x)) /\
    !D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,H1,u))
Proof
  strip_tac >> drule_all malformed_table_setup_split >> strip_tac >>
  drule abi_decoder_member_pointer_counters >> strip_tac >>
  drule abi_decode_member_setup_counters >> strip_tac >>
  `st.cs_next_var <= mid.cs_next_var /\ mid.cs_next_var <= ceiling.cs_next_var /\
   st.cs_next_var <= en.cs_next_var` by
    (Cases_on `dyn` >> Cases_on `hi = Lit 0w` >> gvs[] >> decide_tac) >>
  `B + L < dimword (:256) /\ d + outsz < dimword (:256) /\
   lookup_var source s = SOME (n2w (B+b)) /\ lookup_var output s = SOME (n2w d) /\
   retpc_shape_ok func /\
   EVERY (abi_decoder_operand_live st.cs_next_var) [Lit 0w;hi;Var source;Var output]` by
    fs[abi_malformed_entry_def,abi_malformed_allocated_window_def,eval_operand_def] >>
  qabbrev_tac `q = b + (if dyn then abi_head_word (DROP (b+ao) xs) else ao)` >>
  `(?r G1 tn1. r.vs_accounts = s.vs_accounts /\ r.vs_transient = s.vs_transient /\
      r.vs_immutables = s.vs_immutables /\ r.vs_call_ctx = s.vs_call_ctx /\
      !D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (Abort Revert_abort r,G1,tn1)) \/
   (q <= L /\
    ?r G1 tn1 y. FST ops = Var y /\ eval_operand (FST ops) r = SOME (n2w (B+q)) /\
      op_taint tn1 (FST ops) = {} /\ op_prov G1 (FST ops) = op_prov G (Var source) /\
      (?i. MEM i (fn_insts func) /\ i.inst_opcode = ADD /\ MEM y i.inst_outputs) /\
      r = s with <|vs_vars := r.vs_vars; vs_inst_idx := LENGTH mid.cs_current_insts|> /\
      fresh_vars_wrt ceiling r /\
      tn1.t_mem = tn.t_mem /\ tn1.t_stor = tn.t_stor /\
      tn1.t_trans = tn.t_trans /\ tn1.t_imm = tn.t_imm /\
      (!x. not_fresh_at st x ==> lookup_var x r = lookup_var x s /\
        FLOOKUP G1 x = FLOOKUP G x /\ op_taint tn1 (Var x) = op_taint tn (Var x)) /\
      !D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (OK r,G1,tn1))` by
    (Cases_on `dyn`
     >- (`alloca_inv s /\ ALL_DISTINCT (fn_labels func) /\
          mem_bytes_at B L (abi_decode_source MLOAD s) = xs /\
          ?cap. FLOOKUP s.vs_allocas live = SOME (B,cap) /\ L <= cap` by
           fs[abi_malformed_entry_def, abi_malformed_allocated_window_def,
              abiDecoderContractTheory.abi_decode_source_def,
              exprLoweringPropsTheory.stmt_state_rel_def] >>
         `B+L <= s.vs_alloca_next` by
           (drule_all alloca_site_registered_below >> decide_tac) >>
         `b+ao+32 <= L` by fs[] >>
         drule_all abi_checked_offset_load >> strip_tac >>
         `B+(b+ao) < dimword (:256)` by decide_tac >>
         `w2n (mload (B+b+ao) s) = abi_head_word (DROP (b+ao) xs)` by
           (qpat_assum `B+(b+ao) < dimword (:256)` (fn address =>
              qpat_assum `abi_decode_load MLOAD _ s = _`
                (mp_tac o Q.AP_TERM `w2n : bytes32 -> num` o
                 SIMP_RULE (srw_ss()) [abiDecoderContractTheory.abi_decode_load_def,
                   w2n_n2w, LESS_MOD, address])) >>
            qpat_assum `abi_head_word _ < dimword (:256)` (fn offset =>
              simp_tac bool_ss [GSYM ADD_ASSOC, w2n_n2w, LESS_MOD, offset])) >>
         Cases_on `hi` >> gvs[] >>
         rename1 `compile_getelemptr_abi _ _ _ _ _ (Var ep) st = _` >>
         `lookup_var ep s = SOME (n2w (B+L)) /\
          abi_decoder_operand_live st.cs_next_var (Var source) /\
          abi_decoder_operand_live st.cs_next_var (Var ep)` by
           fs[abi_malformed_entry_def, eval_operand_def] >>
         `L-b = B+L-(B+b) /\ B+b+ao+32 <= B+L /\
          mid.cs_next_var <= ceiling.cs_next_var` by decide_tac >>
         qpat_assum `L-b = _` (fn th => rule_assum_tac (PURE_REWRITE_RULE [th])) >>
         rename1 `FLOOKUP G source = SOME (ib,isz)` >>
         mp_tac (Q.INST [`parent` |-> `source`, `hi` |-> `ep`, `sa` |-> `st`,
           `sb` |-> `mid`, `off` |-> `ao`, `out` |-> `FST (ops : operand # operand)`,
           `p` |-> `B+b`, `h` |-> `B+L`, `b` |-> `ib`, `cap` |-> `isz`]
           (SPEC_ALL malformed_dynamic_member_offset_window_mode)) >>
         impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[]]) >>
         simp[Abbr `q`, AC ADD_ASSOC ADD_COMM]) >>
     disj2_tac >> simp[Abbr `q`] >>
     conj_tac >- (fs[] >> decide_tac) >>
     `B+b < dimword (:256) /\ op_taint tn (Var source) = {} /\ not_fresh_at st source` by
       (fs[abi_decode_ptr_window_def, ptr_covers_def, abi_decoder_operand_live_def,
           abi_decoder_older_vars_def, not_fresh_at_def] >> decide_tac) >>
     drule_all malformed_table_static_position_mode >>
     disch_then (qspecl_then [`retaint`,`PG`] mp_tac) >> simp[GSYM ADD_ASSOC]) >-
    (disj1_tac >> qexistsl_tac [`r`,`G1`,`tn1`] >> simp[]) >>
  `not_fresh_at st output /\ not_fresh_at st source /\
   (!x. hi = Var x ==> not_fresh_at st x)` by
    (Cases_on `hi` >> gvs[abi_decoder_operand_live_def,
       abi_decoder_older_vars_def, not_fresh_at_def]) >>
  `~r.vs_halted /\ r.vs_current_bb = mid.cs_current_bb /\
   r.vs_inst_idx = LENGTH mid.cs_current_insts /\ allocas_from lo r` by
    (qpat_assum `r = s with <|vs_vars := _; vs_inst_idx := _|>` (fn th => once_rewrite_tac [th]) >>
     simp[allocas_from_def] >>
     qpat_assum `allocas_from lo s` (ACCEPT_TAC o REWRITE_RULE [allocas_from_def])) >>
  `lookup_var output r = SOME (n2w d) /\ ptr_covers G1 tn1 output r outsz` by
    (qpat_assum `!x. not_fresh_at st x ==> _` (drule_then strip_assume_tac) >>
     simp[] >> irule decoderGhostFramePtrTheory.ptr_covers_frame >>
     qexistsl_tac [`G`,`s`,`tn`] >> simp[]) >>
  `d + vo < dimword (:256)` by decide_tac >>
  `allocas_below_fmp r = allocas_below_fmp s` by
    (qpat_assum `r = s with <|vs_vars := _; vs_inst_idx := _|>`
       (fn th => once_rewrite_tac[th]) >>
     simp[NoAsms,allocas_below_fmp_def]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp r` by metis_tac[] >>
  drule_all malformed_table_destination_add_mode >>
  disch_then (qspecl_then [`retaint`,`PG`] (qx_choose_then `t` (qx_choose_then `H1`
    (qx_choose_then `u` (qx_choose_then `x` strip_assume_tac))))) >>
  `t = s with <|vs_vars := t.vs_vars; vs_inst_idx := LENGTH en.cs_current_insts|>` by
    (map_every (fn pat => qpat_assum pat (fn th => once_rewrite_tac [th]))
      [`t = r with <|vs_vars := _; vs_inst_idx := _|>`,`r = s with <|vs_vars := _; vs_inst_idx := _|>`] >> simp[]) >>
  `!x. not_fresh_at st x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP H1 x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x)` by
    (rpt strip_tac >> `not_fresh_at mid x'` by metis_tac[freshWritesTheory.not_fresh_at_mono] >>
     fs[]) >>
  `eval_operand (FST ops) t = SOME (n2w (B+q)) /\
   op_taint u (FST ops) = {} /\ op_prov H1 (FST ops) = op_prov G (Var source)` by
    (`t.vs_labels = r.vs_labels` by
       (qpat_assum `t = r with <|vs_vars := _; vs_inst_idx := _|>`
          (fn th => once_rewrite_tac [th]) >> simp[]) >>
     Cases_on `FST ops` >>
     gvs[eval_operand_def, op_taint_def, op_prov_def,
         abi_decoder_operand_live_def, abi_decoder_older_vars_def, GSYM not_fresh_at_def] >>
     qpat_assum `!x. not_fresh_at mid x ==> _` (drule_then strip_assume_tac) >> simp[]) >>
  `abi_decode_end_operand H1 u (Var y) hi` by
    (Cases_on `hi` >>
     gvs[abi_decode_end_operand_def, op_taint_def, op_prov_def,
         abi_decoder_operand_live_def, abi_decoder_older_vars_def, GSYM not_fresh_at_def]) >>
  `stmt_state_rel H ctx func cenv cx es s /\ local_ptrs_reserved cenv st` by
    fs[abi_malformed_entry_def] >>
  `abi_malformed_resource_post ctx func cenv cx es st.cs_next_var sites dstid s t` by
    (irule malformed_table_resource_frame >>
     `t.vs_inst_idx = LENGTH en.cs_current_insts` by
        (qpat_assum `t = s with <|vs_vars := _; vs_inst_idx := _|>`
           (fn th => once_rewrite_tac [th]) >> simp[]) >>
     simp[] >> metis_tac[]) >>
  `alloca_history func t /\ en.cs_current_bb = st.cs_current_bb` by
    (drule_all malformed_table_setup_history >> simp[]) >>
  `local_ptrs_reserved cenv en` by
    metis_tac[exprLoweringPropsTheory.local_ptrs_reserved_next_var] >>
  `abi_decoder_operand_live st.cs_next_var hi` by
    (qhdtm_assum `abi_malformed_entry` mp_tac >>
     simp_tac bool_ss [abi_malformed_entry_def, listTheory.EVERY_DEF]) >>
  `abi_decoder_operand_live en.cs_next_var hi` by
    (irule abiDecoderReentryTheory.abi_decoder_operand_live_mono >>
     qexists_tac `st.cs_next_var` >> asm_simp_tac bool_ss []) >>
  `EVERY (abi_decoder_operand_live en.cs_next_var) [Lit 0w;hi;FST ops;Var x]` by
    (`abi_decoder_operand_live en.cs_next_var (Lit 0w)` by
       simp[abi_decoder_operand_live_def] >>
     `abi_decoder_operand_live en.cs_next_var (FST ops) /\
      abi_decoder_operand_live en.cs_next_var (SND ops)` by
       (drule abi_decode_member_setup_counters >> simp[]) >>
     qpat_assum `SND ops = Var x` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     asm_simp_tac bool_ss [listTheory.EVERY_DEF]) >>
  `abi_malformed_entry H ctx func cenv cx es en sites dstid live (Lit 0w) hi
     (FST ops) (Var x) B L xs q (d+vo) k t` by
    (irule abi_malformed_child_entry >>
     `d <= d+vo /\ d+vo+k <= d+outsz /\ d+vo+k < dimword (:256)` by decide_tac >>
     `eval_operand (Var x) t = SOME (n2w (d+vo))` by metis_tac[] >>
     simp[] >>
     qexistsl_tac [`d`,`Var output`,`outsz`,`b`,`s`,`sites`,`Var source`,`st`] >>
     simp[] >>
     qpat_assum `hi = Var ep` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     first_assum ACCEPT_TAC) >>
  `b <= q` by simp[Abbr `q`] >>
  `B+b < dimword (:256) /\ B+q < dimword (:256)` by decide_tac >>
  `lookup_var y t = SOME (n2w (B+q)) /\
   op_taint u (Var y) = {} /\ FLOOKUP H1 y = FLOOKUP G source` by
    (qpat_assum `FST ops = Var y` (fn th =>
       map_every (fn pat => qpat_assum pat (mp_tac o REWRITE_RULE [th]))
         [`eval_operand (FST ops) t = _`,`op_taint u (FST ops) = _`,
          `op_prov H1 (FST ops) = _`]) >>
     simp_tac (srw_ss()) [eval_operand_def, op_prov_def]) >>
  `?ib cap. FLOOKUP G source = SOME (ib,cap) /\
            ib <= B+b /\ B+L <= ib+cap` by
    (qhdtm_assum `abi_decode_ptr_window`
       (strip_assume_tac o PURE_REWRITE_RULE
          [abi_decode_ptr_window_def, ptr_covers_def]) >>
     rename1 `FLOOKUP G source = SOME (ib,cap)` >>
     qexistsl_tac [`ib`,`cap`] >>
     `w = (n2w (B+b):bytes32)` by
       (qpat_assum `lookup_var source s = SOME w` mp_tac >>
        qpat_assum `lookup_var source s = SOME (n2w (B+b))`
          (fn th => PURE_REWRITE_TAC [th, optionTheory.SOME_11]) >>
        metis_tac[]) >>
     gvs[w2n_n2w, LESS_MOD] >> decide_tac) >>
  `abi_decode_ptr_window H1 u t y (n2w (B+q)) (L-q)` by
    (simp_tac bool_ss [abi_decode_ptr_window_def, ptr_covers_def] >>
     asm_simp_tac bool_ss [w2n_n2w, LESS_MOD] >>
     conj_tac >-
       (qexistsl_tac [`n2w (B+q):bytes32`,`ib`,`cap`] >>
        asm_simp_tac bool_ss [w2n_n2w, LESS_MOD] >> decide_tac) >>
     qhdtm_assum `abi_decode_ptr_window`
       (strip_assume_tac o PURE_REWRITE_RULE [abi_decode_ptr_window_def]) >>
     gen_tac >> disch_tac >>
     qpat_assum `!i. w2n _ <= i /\ _ ==> i NOTIN tn.t_mem`
       irule >>
     asm_simp_tac bool_ss [w2n_n2w, LESS_MOD] >> decide_tac) >>
  `~t.vs_halted /\ t.vs_current_bb = en.cs_current_bb /\
   t.vs_inst_idx = LENGTH en.cs_current_insts /\ allocas_from lo t /\
   lo <= t.vs_alloca_next /\ t.vs_accounts = s.vs_accounts /\
   t.vs_transient = s.vs_transient /\ t.vs_immutables = s.vs_immutables /\
   t.vs_call_ctx = s.vs_call_ctx` by
    (qpat_assum `t = s with <|vs_vars := _; vs_inst_idx := _|>`
       (fn th => once_rewrite_tac [th]) >>
     simp[allocas_from_def] >>
     qpat_assum `allocas_from lo s` (ACCEPT_TAC o REWRITE_RULE [allocas_from_def])) >>
  disj2_tac >> qexistsl_tac [`t`,`H1`,`u`,`x`,`y`] >> simp[Abbr `q`] >>
  metis_tac[fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans]
QED

Theorem malformed_table_member_setup:
  abi_decode_member_setup (Var output) (Var source) MLOAD (Lit 0w) hi dyn ao vo st = (ops,en) /\
  abi_malformed_entry H ctx func cenv cx es st sites dstid live
    (Lit 0w) hi (Var source) (Var output) B L xs b d outsz s /\
  fn_has_code st en func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ ~s.vs_halted /\
  s.vs_current_bb = st.cs_current_bb /\ s.vs_inst_idx = LENGTH st.cs_current_insts /\
  alloca_history func s /\ allocas_from lo s /\ lo <= s.vs_alloca_next /\
  abi_decode_ptr_window G tn s source (n2w (B+b)) (L-b) /\ ptr_covers G tn output s outsz /\
  (?b sz. FLOOKUP G source = SOME (b,sz) /\ 0 < sz /\ b+sz < 2 ** 254) /\
  ~retpc_var func source /\ (?ep. hi = Var ep /\ ~retpc_var func ep) /\
  abi_decode_end_operand G tn (Var source) hi /\
  en.cs_next_var <= ceiling.cs_next_var /\ fresh_vars_wrt ceiling s /\
  vo + k <= outsz /\ b + ao + (if dyn then 32 else 0) <= L ==>
  (?r G1 tn1. r.vs_accounts = s.vs_accounts /\ r.vs_transient = s.vs_transient /\
    r.vs_immutables = s.vs_immutables /\ r.vs_call_ctx = s.vs_call_ctx /\
    !D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (Abort Revert_abort r,G1,tn1)) \/
  (?t H1 u x y. SND ops = Var x /\ FST ops = Var y /\
    abi_malformed_entry H ctx func cenv cx es en sites dstid live
      (Lit 0w) hi (FST ops) (Var x) B L xs
      (b + (if dyn then abi_head_word (DROP (b+ao) xs) else ao)) (d+vo) k t /\
    abi_malformed_resource_post ctx func cenv cx es st.cs_next_var sites dstid s t /\
    ptr_covers H1 u x t k /\
    abi_decode_ptr_window H1 u t y
      (n2w (B+(b + (if dyn then abi_head_word (DROP (b+ao) xs) else ao))))
      (L-(b + (if dyn then abi_head_word (DROP (b+ao) xs) else ao))) /\
    abi_decode_end_operand H1 u (Var y) hi /\
    FLOOKUP H1 y = FLOOKUP G source /\
    (?i. MEM i (fn_insts func) /\ i.inst_opcode = ADD /\ MEM y i.inst_outputs) /\
    ~t.vs_halted /\ t.vs_current_bb = en.cs_current_bb /\
    t.vs_inst_idx = LENGTH en.cs_current_insts /\ fresh_vars_wrt ceiling t /\
    alloca_history func t /\ allocas_from lo t /\ lo <= t.vs_alloca_next /\
    t.vs_accounts = s.vs_accounts /\ t.vs_transient = s.vs_transient /\
    t.vs_immutables = s.vs_immutables /\ t.vs_call_ctx = s.vs_call_ctx /\
    u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
    (!x. not_fresh_at st x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP H1 x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x)) /\
    !D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,H1,u))
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] malformed_table_member_setup_mode)
QED
