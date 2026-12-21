Theory intCallPrologueCapture
Ancestors
  intCallCallee intCallEntryFull intCallPrologueShape
  fragGasSeqPtr fragGasOriginPtr fragExecMem ptrSafeRun
  ptrDiscipline venomExecSemantics venomInst venomState list
  contextCodegenRel codegenRel memSafeRun unitTransformDefs
  instIdxIndep venomExecProofs exprLoweringProps fragExec
  venomMemProps venomMemDefs finite_map pred_set contextProps venomInstProofs1
  compileEnv emitHelper localPtrsProps loweringStateRelDefs rich_list

Theorem internal_prologue_capture_full:
  emit_op (if is_retpc then RETPC_PARAM else PARAM) [Lit (n2w idx)] st = (arg,st') /\
  (~is_retpc ==> idx < LENGTH s.vs_params /\ idx < dimword (:256)) /\
  fn_has_code st st' func /\ mat_inv func cenv env st s floor mr /\
  lo <= floor /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ?t x.
    arg = Var x /\ not_fresh_at st' x /\
    lookup_var x t = SOME (if is_retpc then s.vs_return_pc_token
                          else EL idx s.vs_params) /\
    run_inst_seq (emitted_insts st st') s = OK t /\
    mat_inv func cenv env st' t floor mr /\ mat_frame st s t /\
    t = s with vs_vars := t.vs_vars /\
    !D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (t with vs_inst_idx := LENGTH st'.cs_current_insts),
       set_prov G [x] (if ~is_retpc /\ idx < LENGTH PG then EL idx PG else NONE),
       tn with t_var := tn.t_var |+ (x,{}))
Proof
  strip_tac >>
  `?t x.
      arg = Var x /\ not_fresh_at st' x /\
      lookup_var x t = SOME (if is_retpc then s.vs_return_pc_token
                             else EL idx s.vs_params) /\
      run_inst_seq (emitted_insts st st') s = OK t /\
      mat_inv func cenv env st' t floor mr /\ mat_frame st s t /\
      t = s with vs_vars := t.vs_vars` by
    (qpat_x_assum `emit_op _ _ _ = _` mp_tac >>
     simp[NoAsms, emit_op_def, comp_bind_def, comp_return_def, comp_ignore_bind_def,
          fresh_id_def, fresh_var_def, emit_def] >> strip_tac >> gvs[] >>
     qabbrev_tac `x = STRING #"%" (toString st.cs_next_var)` >>
     qabbrev_tac `v = if is_retpc then s.vs_return_pc_token else EL idx s.vs_params` >>
     qabbrev_tac `t = update_var x v s` >>
     `run_inst_seq [mk_inst st.cs_next_id (if is_retpc then RETPC_PARAM else PARAM)
          [Lit (n2w idx)] [x]] s = OK t` by
       (Cases_on `is_retpc` >> simp[run_inst_seq_def] >>
        PURE_ONCE_REWRITE_TAC[step_inst_base_def] >>
        gvs[Abbr `t`, Abbr `v`, mk_inst_def, wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD]) >>
     `not_scope_ptr cenv [env] x` by
       (simp[Abbr `x`] >> irule local_ptrs_rel_fresh_not_scope_ptr >>
        qexistsl_tac [`func`, `s`, `st`] >> fs[mat_inv_def]) >>
     `!n b sz. local_region cenv [env] t n b sz ==>
       local_region cenv [env] s n b sz` by
       (`!n b sz. local_region cenv [env] t n b sz <=>
           local_region cenv [env] s n b sz` suffices_by simp[] >>
        rpt gen_tac >> irule local_region_lookup_cong >> rpt strip_tac >>
        `p <> x` by (fs[not_scope_ptr_def] >> metis_tac[]) >>
        simp[Abbr `t`, update_var_def, lookup_var_def, FLOOKUP_UPDATE]) >>
     `local_ptrs_rel func cenv [env] t` by
       (simp[Abbr `t`] >> irule local_ptrs_rel_update_var >> fs[mat_inv_def]) >>
     qexists_tac `t` >>
     simp[emitted_insts_def, DROP_LENGTH_APPEND, Abbr `t`, Abbr `v`, Abbr `x`,
          not_fresh_at_def, fresh_vars_wrt_def, lookup_var_def, update_var_def,
          FLOOKUP_UPDATE, ASCIInumbersTheory.toString_inj, mat_frame_def,
          venom_state_component_equality] >>
     fs[mat_inv_def, update_var_def, alloca_inv_def, allocas_non_overlapping_def,
        alloca_next_valid_def] >>
     rpt conj_tac >> rpt strip_tac >>
     fs[fresh_vars_wrt_def, FLOOKUP_UPDATE, ASCIInumbersTheory.toString_inj] >>
     res_tac >> fs[] >> decide_tac) >>
  pop_assum strip_assume_tac >>
  drule emitHelperPropsTheory.emitted_insts_emit_op >> strip_tac >>
  qexistsl_tac [`t`,`x`] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qpat_x_assum `t = s with vs_vars := t.vs_vars` kall_tac >>
  qabbrev_tac `inst = mk_inst st.cs_next_id (if is_retpc then RETPC_PARAM else PARAM)
    [Lit (n2w idx)] [x]` >>
  `emitted_insts st st' = [inst] /\ st'.cs_current_insts = st.cs_current_insts ++ [inst]` by
    gvs[Abbr `inst`] >>
  `st'.cs_current_bb = st.cs_current_bb` by
    (qpat_x_assum `emit_op _ _ _ = _` mp_tac >>
     simp[NoAsms, emitHelperTheory.emit_op_def, compileEnvTheory.comp_bind_def,
          compileEnvTheory.comp_ignore_bind_def, compileEnvTheory.comp_return_def,
          compileEnvTheory.fresh_id_def, compileEnvTheory.fresh_var_def,
          compileEnvTheory.emit_def] >>
     disch_then (once_rewrite_tac o single o SYM o CONJUNCT2) >>
     simp[NoAsms]) >>
  `?bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
        isPREFIX [inst] (DROP s.vs_inst_idx bb.bb_instructions)` by
    (qpat_assum `fn_has_code st st' func`
       (strip_assume_tac o REWRITE_RULE [fn_has_code_def]) >>
     qexists_tac `bb` >> conj_tac
     >- (qpat_assum `s.vs_current_bb = st.cs_current_bb` (once_rewrite_tac o single) >>
         qpat_assum `st'.cs_current_bb = st.cs_current_bb` (once_rewrite_tac o single o SYM) >>
         first_assum ACCEPT_TAC) >>
     qpat_assum `isPREFIX st'.cs_current_insts bb.bb_instructions`
       (strip_assume_tac o REWRITE_RULE [rich_listTheory.IS_PREFIX_APPEND]) >>
     map_every (fn q => qpat_assum q (once_rewrite_tac o single))
       [`bb.bb_instructions = st'.cs_current_insts ++ _`,
        `st'.cs_current_insts = st.cs_current_insts ++ [inst]`,
        `s.vs_inst_idx = LENGTH st.cs_current_insts`] >>
     PURE_REWRITE_TAC[GSYM APPEND_ASSOC, rich_listTheory.DROP_LENGTH_APPEND] >>
     simp[NoAsms, rich_listTheory.IS_PREFIX]) >>
  `allocas_from lo s` by
    (qpat_assum `mat_inv func cenv env st s floor mr`
       (mp_tac o cj 6 o REWRITE_RULE [mat_inv_def]) >>
     qpat_assum `lo <= floor` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[allocas_from_def] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]) >>
  qpat_assum `emitted_insts st st' = [inst]` (fn code =>
    qpat_assum `run_inst_seq (emitted_insts st st') s = OK t`
      (assume_tac o REWRITE_RULE [code])) >>
  `step_inst_base inst s = OK t` by
    (qpat_assum `run_inst_seq [inst] s = OK t` mp_tac >>
     simp[NoAsms, run_inst_seq_def, AllCaseEqs()]) >>
  `MEM inst.inst_opcode [PARAM; RETPC_PARAM; ASSIGN] /\
    inst.inst_operands = [Lit (n2w idx)] /\ inst.inst_outputs = [x]` by
    (Cases_on `is_retpc` >> simp[Abbr `inst`, mk_inst_def]) >>
  `step_prov PG G inst t =
      set_prov G [x] (if ~is_retpc /\ idx < LENGTH PG then EL idx PG else NONE) /\
    step_taint inst s t tn = tn with t_var := tn.t_var |+ (x,{})` by
    (drule_all internal_capture_step_ghost >>
     Cases_on `is_retpc` >>
     simp[Abbr `inst`, mk_inst_def, wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD]) >>
  `!D. inst_seq_ptr retaint D lo ctx func PG G tn [inst] s
        (step_prov PG G inst t) (step_taint inst s t tn)` by
    (gen_tac >>
     `inst.inst_opcode <> ALLOCA` by (fs[MEM] >> metis_tac[]) >>
     simp[inst_seq_ptr_def, mode_step_taint_non_alloca] >>
     irule internal_capture_inst_ptr >> simp[] >> metis_tac[]) >>
  mp_tac (Q.INST [`code` |-> `[inst]`, `G'` |-> `step_prov PG G inst t`,
    `tn'` |-> `step_taint inst s t tn`] internal_capture_seq_origin_ptr_path) >>
  simp[]
QED

Theorem internal_prologue_retbuf_capture_full:
  (if has_rb then do p <- emit_op PARAM [Lit 0w]; return (SOME p) od
   else return NONE) st = (rb,st') /\
  (has_rb ==> 0 < LENGTH s.vs_params) /\
  fn_has_code st st' func /\ mat_inv func cenv env st s floor mr /\
  lo <= floor /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ?t G' tn'.
    mat_inv func cenv env st' t floor mr /\
    t = s with vs_vars := t.vs_vars /\ t.vs_current_bb = st'.cs_current_bb /\
    (!x. not_fresh_at st x ==>
       not_fresh_at st' x /\ lookup_var x t = lookup_var x s /\
       FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    (if has_rb then
       ?x. rb = SOME (Var x) /\ not_fresh_at st' x /\
           lookup_var x t = SOME (EL 0 s.vs_params) /\
           FLOOKUP G' x = (if 0 < LENGTH PG then EL 0 PG else NONE) /\
           op_taint tn' (Var x) = {}
     else rb = NONE) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    !D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (t with vs_inst_idx := LENGTH st'.cs_current_insts),G',tn')
Proof
  reverse (Cases_on `has_rb`) >>
  simp[compileEnvTheory.comp_return_def]
  >- (strip_tac >> gvs[] >> qexistsl_tac [`s`,`G`,`tn`] >>
      simp[venom_state_component_equality] >>
      qpat_assum `s.vs_inst_idx = _` (once_rewrite_tac o single o SYM) >>
      simp[gas_origin_ptr_path_rules]) >>
  simp[compileEnvTheory.comp_bind_def] >>
  pairarg_tac >> simp[compileEnvTheory.comp_return_def] >> strip_tac >>
  rename1 `emit_op PARAM [Lit 0w] st = (retbuf,mid)` >>
  `?t x. retbuf = Var x /\ not_fresh_at mid x /\
    lookup_var x t = SOME (EL 0 s.vs_params) /\
    mat_inv func cenv env mid t floor mr /\ mat_frame st s t /\
    t = s with vs_vars := t.vs_vars /\
    !D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (t with vs_inst_idx := LENGTH mid.cs_current_insts),
       set_prov G [x] (if 0 < LENGTH PG then EL 0 PG else NONE),
       tn with t_var := tn.t_var |+ (x,{}))` by
    (mp_tac (Q.INST [`is_retpc` |-> `F`, `idx` |-> `0`, `arg` |-> `retbuf`,
       `st'` |-> `mid`] internal_prologue_capture_full) >>
     simp[wordsTheory.dimword_def] >>
     rpt strip_tac >> qexistsl_tac [`t`,`x`] >>
     rpt (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  pop_assum strip_assume_tac >>
  drule emitHelperPropsTheory.emitted_insts_emit_op >> strip_tac >>
  `x = STRING #"%" (toString st.cs_next_var)` by metis_tac[operand_11] >>
  `mid.cs_current_bb = st.cs_current_bb` by
    (qpat_x_assum `emit_op _ _ _ = _` mp_tac >>
     simp[NoAsms, emitHelperTheory.emit_op_def, compileEnvTheory.comp_bind_def,
          compileEnvTheory.comp_ignore_bind_def, compileEnvTheory.comp_return_def,
          compileEnvTheory.fresh_id_def, compileEnvTheory.fresh_var_def,
          compileEnvTheory.emit_def] >>
     disch_then (once_rewrite_tac o single o SYM o CONJUNCT2) >> simp[NoAsms]) >>
  qpat_x_assum `mid = st'` (SUBST_ALL_TAC o SYM) >>
  `t.vs_current_bb = mid.cs_current_bb` by
    (qpat_assum `t = s with vs_vars := _` (once_rewrite_tac o single) >> simp[]) >>
  `rb = SOME (Var x)` by metis_tac[] >>
  qexistsl_tac [`t`, `set_prov G [x] (if 0 < LENGTH PG then EL 0 PG else NONE)`,
                 `tn with t_var := tn.t_var |+ (x,{})`] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  simp[] >> conj_tac
  >- (gen_tac >> disch_tac >> rename1 `not_fresh_at st old` >>
      `old <> x /\ not_fresh_at mid old` by
        (qpat_assum `not_fresh_at st old` mp_tac >>
         PURE_REWRITE_TAC[loweringStateRelDefsTheory.not_fresh_at_def] >>
         disch_tac >> conj_tac
         >- (qpat_assum `!n. st.cs_next_var <= n ==> _`
                (qspec_then `st.cs_next_var` mp_tac) >> simp[]) >>
         simp[] >> gen_tac >> disch_tac >>
         qpat_assum `!k. st.cs_next_var <= k ==> _` (qspec_then `n` irule) >>
         decide_tac) >>
      `old <> STRING #"%" (toString st.cs_next_var)` by metis_tac[] >>
      qpat_assum `mat_frame st s t`
        (strip_assume_tac o REWRITE_RULE [mat_frame_def]) >>
      Cases_on `if 0 < LENGTH PG then HD PG else NONE` >>
      simp[set_prov_def, op_taint_def, FLOOKUP_UPDATE, FLOOKUP_DRESTRICT]) >>
  qpat_assum `x = STRING _ _` (fn x_eq =>
    qpat_assum `not_fresh_at mid x` (assume_tac o REWRITE_RULE [x_eq]) >>
    qpat_assum `lookup_var x t = _` (assume_tac o REWRITE_RULE [x_eq]) >>
    qpat_assum `!D explicit. gas_origin_ptr_path retaint _ _ _ _`
      (assume_tac o REWRITE_RULE [x_eq])) >>
  Cases_on `if 0 < LENGTH PG then HD PG else NONE` >>
  simp[set_prov_def, op_taint_def, FLOOKUP_UPDATE, FLOOKUP_DRESTRICT]
QED

Theorem internal_prologue_reserve_path:
  (if reserve then
     comp_bind (compile_fixed_region_with_id ilen)
       (\ar. comp_return (SOME (SND ar).buf_operand))
   else comp_return NONE) sa = (imm,sb) /\
  fn_has_code sa sb func /\ fresh_vars_wrt sa s /\ ~s.vs_halted /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?u G' tn'.
    u = s with <|vs_vars := u.vs_vars; vs_inst_idx := LENGTH sb.cs_current_insts|> /\
    u.vs_current_bb = sb.cs_current_bb /\ fresh_vars_wrt sb u /\
    (!x. not_fresh_at sa x ==>
      lookup_var x u = lookup_var x s /\ FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x) /\ not_fresh_at sb x) /\
    (if reserve then
       ?x. imm = SOME (Var x) /\ not_fresh_at sb x /\
           lookup_var x u = SOME 0w /\ FLOOKUP G' x = NONE /\
           op_taint tn' (Var x) = {}
     else imm = NONE) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    !D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
                   (OK u,G',tn')
Proof
  reverse (Cases_on `reserve`)
  >- (simp[compileEnvTheory.comp_return_def] >> strip_tac >> gvs[] >>
      qexistsl_tac [`s`,`G`,`tn`] >>
      simp[venom_state_component_equality, fragGasOriginPtrTheory.gas_origin_ptr_path_rules]) >>
  simp[compileEnvTheory.comp_bind_def, compileEnvTheory.comp_return_def] >>
  pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  PairCases_on `ar` >>
  rename1 `compile_fixed_region_with_id ilen sa = ((id,buf),sb)` >>
  drule compile_fixed_region_as_assign >>
  disch_then (assume_tac o MATCH_MP (SPEC_ALL emit_op_same_blocks)) >>
  drule_then strip_assume_tac contextTheory.compile_fixed_region_with_id_result >>
  `isPREFIX sa.cs_current_insts sb.cs_current_insts` by
    simp[rich_listTheory.IS_PREFIX_APPEND] >>
  `?bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
        isPREFIX (emitted_insts sa sb) (DROP s.vs_inst_idx bb.bb_instructions)` by
    (qpat_assum `fn_has_code sa sb func`
       (strip_assume_tac o REWRITE_RULE [fn_has_code_def]) >>
     qpat_assum `same_blocks sa sb`
       (strip_assume_tac o REWRITE_RULE [same_blocks_def]) >>
     qexists_tac `bb` >> conj_tac
     >- (qpat_assum `s.vs_current_bb = sa.cs_current_bb` (once_rewrite_tac o single) >>
         qpat_assum `sb.cs_current_bb = sa.cs_current_bb` (once_rewrite_tac o single o SYM) >>
         first_assum ACCEPT_TAC) >>
     qpat_assum `sb.cs_current_insts ≼ bb.bb_instructions`
       (strip_assume_tac o REWRITE_RULE [rich_listTheory.IS_PREFIX_APPEND]) >>
     qpat_assum `bb.bb_instructions = _` (once_rewrite_tac o single) >>
     qpat_assum `sb.cs_current_insts = _` (once_rewrite_tac o single) >>
     qpat_assum `s.vs_inst_idx = _` (once_rewrite_tac o single) >>
     PURE_REWRITE_TAC[GSYM APPEND_ASSOC, rich_listTheory.DROP_LENGTH_APPEND] >>
     simp[NoAsms, emitted_insts_def] >>
     qpat_assum `sb.cs_current_insts = _` (once_rewrite_tac o single) >>
     simp[NoAsms, rich_listTheory.DROP_LENGTH_APPEND, rich_listTheory.IS_PREFIX]) >>
  pop_assum strip_assume_tac >>
  drule_all compile_internal_fixed_region_joint >>
  disch_then (qspecl_then [`tn`,`PG`,`G`] strip_assume_tac) >>
  rename1 `run_inst_seq (emitted_insts sa sb) s = OK v` >>
  `s.vs_inst_idx + LENGTH (emitted_insts sa sb) = LENGTH sb.cs_current_insts` by
    simp[emitted_insts_def, rich_listTheory.DROP_LENGTH_APPEND] >>
  `!x. not_fresh_at sa x ==>
    lookup_var x v = lookup_var x s /\ FLOOKUP G' x = FLOOKUP G x /\
    op_taint tn' (Var x) = op_taint tn (Var x) /\ not_fresh_at sb x` by
    (rpt strip_tac >>
     `x <> STRING #"%" (toString sa.cs_next_var) /\ not_fresh_at sb x` by
       fs[loweringStateRelDefsTheory.not_fresh_at_def] >>
     `emitted_insts sa sb = [mk_inst sa.cs_next_id ASSIGN [Lit 0w]
         [STRING #"%" (toString sa.cs_next_var)]]` by
       simp[emitted_insts_def, rich_listTheory.DROP_LENGTH_APPEND] >>
     qpat_assum `!D. inst_seq_ptr F _ _ _ _ _ _ _ _ _ _ _ /\ _`
       (qspec_then `D` strip_assume_tac) >>
     `EVERY (\i. MEM i.inst_opcode [PARAM; RETPC_PARAM; ASSIGN] /\
       ?idx out. i.inst_operands = [Lit idx] /\ i.inst_outputs = [out])
       (emitted_insts sa sb)` by simp[venomInstTheory.mk_inst_def] >>
     drule_all internal_capture_seq_ghost_frame >> strip_tac >>
     first_x_assum (qspec_then `x` mp_tac) >> simp[venomInstTheory.mk_inst_def] >>
     gvs[run_inst_seq_def, venomInstTheory.mk_inst_def,
         venomExecSemanticsTheory.step_inst_base_opcode_eqs,
         eval_operand_def, update_var_def, lookup_var_def,
         finite_mapTheory.FLOOKUP_UPDATE]) >>
  qexistsl_tac [`v with vs_inst_idx := LENGTH sb.cs_current_insts`,`G'`,`tn'`] >>
  fs[same_blocks_def, loweringStateRelDefsTheory.fresh_vars_wrt_def,
     venom_state_component_equality, eval_operand_def, lookup_var_def,
     ptrDisciplineTheory.op_prov_def] >>
  gvs[loweringStateRelDefsTheory.not_fresh_at_def, ASCIInumbersTheory.toString_inj,
      eval_operand_def, lookup_var_def, ptrDisciplineTheory.op_prov_def]
QED
