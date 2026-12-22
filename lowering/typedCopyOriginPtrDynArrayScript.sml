(* The joint typed memory copy of a dynamic array: length, check, data. *)
Theory typedCopyOriginPtrDynArray
Ancestors
  typedCopyOriginPtrBase placeTypedCopyRecursivePath fragGasOriginPtr fragGasSeqPtr
  bodyPtrDefs ptrSafeRun ptrDiscipline typedMemoryCopy representationCleanPtr
  compileEnv emitHelper loweringStateRelDefs robustCopyTransportPtr
  ghostPcTransportPtr instIdxIndep memSafeRun[qualified]

(* A single checked emitted instruction, with its concrete ghosts. *)
Theorem typed_copy_emit_inst_origin_ptr_path_mem_safe:
  emit_inst opc args outs sa = ((),sb) /\ fn_has_code sa sb func /\
  opc <> INVOKE /\ opc <> GAS /\ opc <> DALLOCA /\ ~is_terminator opc /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  memSafeRun$mem_safe_step 0 ctx (mk_inst sa.cs_next_id opc args outs) s /\
  ptr_inst_ok D lo 0 ctx func G tn (mk_inst sa.cs_next_id opc args outs) s /\
  step_inst_base (mk_inst sa.cs_next_id opc args outs) s = OK u ==>
  gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
    (OK (u with vs_inst_idx := SUC s.vs_inst_idx),
     step_prov PG G (mk_inst sa.cs_next_id opc args outs) u,
     mode_step_taint retaint (mk_inst sa.cs_next_id opc args outs) s u tn)
Proof
  strip_tac >> drule emitHelperPropsTheory.emit_inst_extends >> strip_tac >>
  drule_all fragExecTheory.fn_has_code_same_block >> strip_tac >>
  `get_instruction bb (LENGTH sa.cs_current_insts) =
    SOME (mk_inst sa.cs_next_id opc args outs)` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `gas_origin_ptr_edge retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
    (OK (u with vs_inst_idx := SUC s.vs_inst_idx),
     step_prov PG G (mk_inst sa.cs_next_id opc args outs) u,
     mode_step_taint retaint (mk_inst sa.cs_next_id opc args outs) s u tn)` by
    (mp_tac (straight_line_origin_ptr_edge_mem_safe |> Q.INST
       [`i` |-> `mk_inst sa.cs_next_id opc args outs`]) >>
     simp[venomInstTheory.mk_inst_def] >>
     disch_then irule >> simp[]) >>
  `~u.vs_halted` by
    ( `step_inst 0 ctx (mk_inst sa.cs_next_id opc args outs) s = OK u` by
        simp[venomExecSemanticsTheory.step_inst_non_invoke, venomInstTheory.mk_inst_def] >>
      drule venomInstProofsTheory.step_preserves_halted >>
      simp[venomInstTheory.mk_inst_def]) >>
  drule (cj 2 gas_origin_ptr_path_rules) >>
  simp[] >> disch_then irule >>
  irule (cj 1 gas_origin_ptr_path_rules) >> simp[]
QED

Theorem typed_copy_emit_inst_origin_ptr_path:
  emit_inst opc args outs sa = ((),sb) /\ fn_has_code sa sb func /\
  opc <> INVOKE /\ opc <> GAS /\ opc <> DALLOCA /\ ~is_terminator opc /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  inst_mem_below_frontier (mk_inst sa.cs_next_id opc args outs) s /\
  inst_dload_in_section (mk_inst sa.cs_next_id opc args outs) s /\
  ptr_inst_ok D lo 0 ctx func G tn (mk_inst sa.cs_next_id opc args outs) s /\
  step_inst_base (mk_inst sa.cs_next_id opc args outs) s = OK u ==>
  gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
    (OK (u with vs_inst_idx := SUC s.vs_inst_idx),
     step_prov PG G (mk_inst sa.cs_next_id opc args outs) u,
     mode_step_taint retaint (mk_inst sa.cs_next_id opc args outs) s u tn)
Proof
  strip_tac >>
  `memSafeRun$mem_safe_step 0 ctx (mk_inst sa.cs_next_id opc args outs) s` by
    gvs[memSafeRunTheory.mem_safe_step_non_invoke, venomInstTheory.mk_inst_def] >>
  drule_all typed_copy_emit_inst_origin_ptr_path_mem_safe >> simp[]
QED

(* Package the emitted dynamic-array payload loop; the shared loop theorem
   owns the recursive execution and ghost invariant. *)
Theorem typed_copy_origin_ptr_dynarray_slow_data_path:
  fresh_label "typed_dyn_cond" sa = (hdr,l1) /\
  fresh_label "typed_dyn_body" l1 = (blabel,l2) /\
  fresh_label "typed_dyn_exit" l2 = (exit,l3) /\
  fresh_var l3 = (counter,init) /\
  emit_inst ASSIGN [Lit 0w] [counter] init = ((),st0) /\
  emit_inst JMP [Label hdr] [] st0 = ((),st1) /\
  new_block hdr st1 = (u1,sth) /\
  emit_op LT [Var counter; length] sth = (lt,h1) /\
  emit_op ISZERO [lt] h1 = (done,stj) /\
  emit_inst JNZ [done; Label exit; Label blabel] [] stj = ((),st2) /\
  new_block blabel st2 = (u2,stb) /\
  emit_op MUL [Var counter; Lit (n2w (type_memory_size stv))] stb = (so,b1) /\
  emit_op MUL [Var counter; Lit (n2w (type_memory_size dtv))] b1 = (doff,b2) /\
  emit_op ADD [Var xs;so] b2 = (sp,b3) /\
  emit_op ADD [Var xd;doff] b3 = (dp,b4) /\
  compile_store_memory_typed cenv dp dty sp sty b4 = ((),b5) /\
  emit_op ADD [Var counter; Lit 1w] b5 = (inc,b6) /\
  emit_inst ASSIGN [inc] [counter] b6 = ((),ste) /\
  emit_inst JMP [Label hdr] [] ste = ((),st3) /\
  new_block exit st3 = (u3,stx) /\
  (!x. length = Var x ==>
       not_fresh_at sa x /\ FLOOKUP G x = NONE /\ op_taint tn (Var x) = {}) /\
  eval_operand length s = SOME (n2w N) /\ N < dimword (:256) /\
  (!i. i < N ==> typed_copy_origin_ptr_entry retaint cenv ctx dty sty dtv stv (f i) /\
                   val_wf stv (f i) /\ val_wf dtv (f i)) /\
  not_fresh_at sa xs /\ not_fresh_at sa xd /\
  lookup_var xs s = SOME sw /\ lookup_var xd s = SOME dw /\
  (!i mem. i < N /\ mem_agree_outside tn.t_mem s.vs_memory mem ==>
     val_in_memory stv (f i) (w2n sw + i * type_memory_size stv) mem) /\
  w2n sw + N * type_memory_size stv < dimword (:256) /\
  w2n dw + N * type_memory_size dtv < dimword (:256) /\
  (N * type_memory_size stv = 0 \/
   w2n sw + N * type_memory_size stv <= s.vs_alloca_next) /\
  copy_range_below_frontiers ctx s (w2n dw) (N * type_memory_size dtv) /\
  (w2n sw + N * type_memory_size stv <= w2n dw \/
   w2n dw + N * type_memory_size dtv <= w2n sw) /\
  ptr_covers G tn xs s (N * type_memory_size stv) /\
  ptr_covers G tn xd s (N * type_memory_size dtv) /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  fn_has_code sa stx func /\ fn_inst_ids_distinct func /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?t Gf tnf.
    gas_origin_ptr_path retaint
      (<| d_stor := K (K {}); d_trans := K (K {}); d_imm := K {};
          d_ret := K {} |>,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,Gf,tnf) /\
    (!i. i < N ==> val_in_memory dtv (f i)
       (w2n dw + i * type_memory_size dtv) t.vs_memory) /\
    typed_copy_state_frame sa (w2n dw) (N * type_memory_size dtv) s t /\
    ~t.vs_halted /\ t.vs_current_bb = stx.cs_current_bb /\
    t.vs_inst_idx = LENGTH stx.cs_current_insts /\
    tnf.t_imm = tn.t_imm /\ tnf.t_stor = tn.t_stor /\ tnf.t_trans = tn.t_trans /\
    (!i. ~(w2n dw <= i /\ i < w2n dw + N * type_memory_size dtv) ==>
         (i IN tnf.t_mem <=> i IN tn.t_mem)) /\
    (!i mem. i < N /\ mem_agree_outside tnf.t_mem t.vs_memory mem ==>
       val_in_memory dtv (f i) (w2n dw + i * type_memory_size dtv) mem) /\
    (!p. not_fresh_at sa p ==>
       FLOOKUP Gf p = FLOOKUP G p /\ op_taint tnf (Var p) = op_taint tn (Var p))
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule_all typed_copy_dynarray_slow_layout >> strip_tac >>
  irule typed_copy_origin_ptr_index_loop >> simp[] >>
  qpat_assum `emit_inst ASSIGN [Lit 0w] _ _ = _`
    (irule_at (Pat `emit_inst ASSIGN [Lit 0w] _ _ = _`)) >>
  qpat_assum `emit_op LT _ _ = _` (irule_at (Pat `emit_op LT _ _ = _`)) >>
  qpat_assum `emit_op ISZERO _ _ = _` (irule_at (Pat `emit_op ISZERO _ _ = _`)) >>
  qpat_assum `emit_inst JNZ _ _ _ = _` (irule_at (Pat `emit_inst JNZ _ _ _ = _`)) >>
  qpat_assum `compile_store_memory_typed _ _ _ _ _ _ = _`
    (irule_at (Pat `compile_store_memory_typed _ _ _ _ _ _ = _`)) >>
  qpat_assum `emit_op ADD [Var xs;so] b2 = (sp,b3)`
    (irule_at (Pat `emit_op ADD [Var _;_] _ = _`)) >>
  qpat_assum `emit_op MUL [Var counter; Lit (n2w (type_memory_size stv))] stb = (so,b1)`
    (irule_at (Pat `emit_op MUL _ stb = _`)) >>
  rpt (goal_assum (drule_at Any)) >> gvs[]
QED

Theorem typed_copy_origin_ptr_dyn_check_path:
  emit_op GT [Var lv; Lit (n2w C)] a = (too_long,b) /\
  emit_op ISZERO [too_long] b = (ok,c) /\
  emit_void ASSERT [ok] c = ((),d) /\
  not_fresh_at a lv /\ eval_operand (Var lv) s = SOME (n2w N) /\
  FLOOKUP G lv = NONE /\ op_taint tn (Var lv) = {} /\
  N <= C /\ C < dimword (:256) /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  fn_has_code a d func /\ fn_inst_ids_distinct func /\ ~s.vs_halted /\
  s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts ==>
  ?t Gf tnf.
    gas_origin_ptr_path retaint
      (<| d_stor := K (K {}); d_trans := K (K {}); d_imm := K {};
          d_ret := K {} |>,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,Gf,tnf) /\
    typed_copy_state_frame a off len s t /\
    t.vs_memory = s.vs_memory /\ tnf.t_mem = tn.t_mem /\
    tnf.t_imm = tn.t_imm /\ tnf.t_stor = tn.t_stor /\ tnf.t_trans = tn.t_trans /\
    t.vs_alloca_next = s.vs_alloca_next /\
    ~t.vs_halted /\ t.vs_current_bb = d.cs_current_bb /\
    t.vs_inst_idx = LENGTH d.cs_current_insts /\
    (!p. not_fresh_at a p ==>
      lookup_var p t = lookup_var p s /\ FLOOKUP Gf p = FLOOKUP G p /\
      op_taint tnf (Var p) = op_taint tn (Var p)) /\
    (!p sz. not_fresh_at a p /\ ptr_covers G tn p s sz ==>
      ptr_covers Gf tnf p t sz) /\
    eval_operand (Var lv) t = SOME (n2w N) /\
    FLOOKUP Gf lv = NONE /\ op_taint tnf (Var lv) = {}
Proof
  strip_tac >>
  qpat_assum `emit_op GT _ _ = _`
    (mp_tac o MATCH_MP emitHelperPropsTheory.emitted_insts_emit_op) >> strip_tac >>
  qpat_assum `emit_op ISZERO _ _ = _`
    (mp_tac o MATCH_MP emitHelperPropsTheory.emitted_insts_emit_op) >> strip_tac >>
  `N < dimword (:256)` by decide_tac >>
  `b.cs_current_bb = a.cs_current_bb /\ c.cs_current_bb = b.cs_current_bb /\
   d.cs_current_bb = c.cs_current_bb` by
    metis_tac[exprLoweringPropsTheory.emit_op_same_blocks,
      exprLoweringPropsTheory.emit_void_same_blocks, exprLoweringPropsTheory.same_blocks_def] >>
  drule emitHelperPropsTheory.emitted_insts_emit_void >> strip_tac >>
  qabbrev_tac `v1 = STRING #"%" (toString a.cs_next_var)` >>
  qabbrev_tac `v2 = STRING #"%" (toString b.cs_next_var)` >>
  `lv <> v1 /\ lv <> v2 /\ v1 <> v2` by
    gvs[Abbr `v1`, Abbr `v2`, loweringStateRelDefsTheory.not_fresh_at_def] >>
  qabbrev_tac `i1 = mk_inst a.cs_next_id GT [Var lv; Lit (n2w C)] [v1]` >>
  qabbrev_tac `i2 = mk_inst b.cs_next_id ISZERO [Var v1] [v2]` >>
  qabbrev_tac `i3 = mk_inst c.cs_next_id ASSERT [Var v2] []` >>
  qabbrev_tac `u = update_var v2 1w (update_var v1 0w s)` >>
  `run_inst_seq [i1;i2;i3] s = OK u` by
    (simp[Abbr `i1`, Abbr `i2`, Abbr `i3`, Abbr `u`,
       exprLoweringPropsTheory.run_inst_seq_def, venomExecSemanticsTheory.step_inst_base_opcode_eqs,
       venomInstTheory.mk_inst_def, venomExecSemanticsTheory.exec_pure1_def,
       venomExecSemanticsTheory.exec_pure2_def, venomStateTheory.eval_operand_def,
       emitHelperPropsTheory.lookup_var_update_var, wordsTheory.w2n_n2w,
       arithmeticTheory.LESS_MOD, venomExecSemanticsTheory.bool_to_word_def,
       arithmeticTheory.NOT_LESS]) >>
  qabbrev_tac `Gf = DRESTRICT (DRESTRICT G (COMPL {v1})) (COMPL {v2})` >>
  qabbrev_tac `tnf = tn with t_var := tn.t_var |+ (v1,{}) |+ (v2,{})` >>
  `inst_seq_ptr retaint
      (<| d_stor := K (K {}); d_trans := K (K {}); d_imm := K {};
          d_ret := K {} |>) lo ctx func PG G tn [i1;i2;i3] s Gf tnf` by
    (simp[inst_seq_ptr_def, mode_step_taint_non_alloca,
      Abbr `i1`, Abbr `i2`, Abbr `i3`,
      venomExecSemanticsTheory.step_inst_base_opcode_eqs, venomInstTheory.mk_inst_def,
      venomExecSemanticsTheory.exec_pure1_def, venomExecSemanticsTheory.exec_pure2_def,
      venomStateTheory.eval_operand_def, emitHelperPropsTheory.lookup_var_update_var,
      wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD,
      venomExecSemanticsTheory.bool_to_word_def, arithmeticTheory.NOT_LESS] >>
     simp[step_prov_def, set_prov_def, out_prov_def] >>
     simp[step_taint_def] >>
     simp[set_var_taint_def, out_taint_def] >>
     simp[mem_taint_def, new_site_bytes_def, step_writes_def, written_taint_def,
       range_bytes_def, store_taint_def, adopt_reset_def, imm_taint_def,
       contextCodegenRelTheory.source_memory_read_ranges_def,
       codegenRelTheory.source_memory_write_ranges_def,
       venomStateTheory.update_var_def] >>
     simp[finite_mapTheory.FLOOKUP_DEF, venomStateTheory.eval_operand_def,
       venomStateTheory.lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE,
       Abbr `tnf`, taint_component_equality] >>
     simp[ptr_inst_ok_def, access_ok_def, taint_ok_def,
       contextCodegenRelTheory.source_memory_read_ranges_def,
       codegenRelTheory.source_memory_write_ranges_def, op_taint_def,
       finite_mapTheory.FLOOKUP_UPDATE, allocas_from_def] >>
     simp[venomExecSemanticsTheory.step_inst_non_invoke,
       venomExecSemanticsTheory.step_inst_base_opcode_eqs,
       venomExecSemanticsTheory.exec_pure1_def, venomExecSemanticsTheory.exec_pure2_def,
       venomStateTheory.eval_operand_def, venomStateTheory.lookup_var_def,
       finite_mapTheory.FLOOKUP_UPDATE, wordsTheory.w2n_n2w,
       arithmeticTheory.LESS_MOD, venomExecSemanticsTheory.bool_to_word_def,
       arithmeticTheory.NOT_LESS, venomStateTheory.update_var_def] >>
     gvs[op_taint_def, allocas_from_def] >>
     simp[finite_mapTheory.DRESTRICT_UNIV, SF CONJ_ss] >>
     reverse conj_tac >- (gvs[allocas_below_fmp_def] >> metis_tac[]) >>
     gen_tac >> Cases_on `op = Var lv` >>
     simp[] >> Cases_on `op = Lit (n2w C)` >> gvs[]) >>
  `run_inst_seq_mem_ok [i1;i2;i3] s` by
    (simp[fragExecMemTheory.run_inst_seq_mem_ok_def,
      unitTransformDefsTheory.inst_mem_below_frontier_def,
      memSafeRunTheory.inst_dload_in_section_def,
      Abbr `i1`, Abbr `i2`, Abbr `i3`, venomInstTheory.mk_inst_def,
      contextCodegenRelTheory.source_memory_read_ranges_def,
      codegenRelTheory.source_memory_write_ranges_def,
      venomExecSemanticsTheory.step_inst_base_opcode_eqs,
      venomExecSemanticsTheory.exec_pure1_def, venomExecSemanticsTheory.exec_pure2_def,
      venomStateTheory.eval_operand_def, emitHelperPropsTheory.lookup_var_update_var,
      wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD,
      venomExecSemanticsTheory.bool_to_word_def, arithmeticTheory.NOT_LESS,
      Abbr `u`]) >>
  qpat_assum `fn_has_code _ _ _`
    (strip_assume_tac o REWRITE_RULE [fragExecTheory.fn_has_code_def]) >>
  `isPREFIX [i1;i2;i3] (DROP s.vs_inst_idx bb.bb_instructions)` by
    (gvs[rich_listTheory.IS_PREFIX_APPEND] >>
     pure_rewrite_tac [GSYM listTheory.APPEND_ASSOC] >>
     simp[rich_listTheory.DROP_LENGTH_APPEND]) >>
  `gas_origin_ptr_path retaint
      (<| d_stor := K (K {}); d_trans := K (K {}); d_imm := K {};
          d_ret := K {} |>,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK (u with vs_inst_idx := s.vs_inst_idx + 3),Gf,tnf)` by
    (`lookup_block s.vs_current_bb func.fn_blocks = SOME bb` by gvs[] >>
     `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
        [i1;i2;i3]` by
       simp[Abbr `i1`, Abbr `i2`, Abbr `i3`, venomInstTheory.mk_inst_def,
         venomInstTheory.is_terminator_def] >>
     `EVERY (\i. i.inst_opcode <> DALLOCA) [i1;i2;i3]` by
       simp[Abbr `i1`, Abbr `i2`, Abbr `i3`, venomInstTheory.mk_inst_def] >>
     `(ctx_has_dalloca ctx ==>
       !pre i post v. [i1;i2;i3] = pre ++ i::post /\
         run_inst_seq pre s = OK v ==> unitTransformDefs$dalloca_no_wrap i v /\
        (LENGTH v.vs_call_ctx.cc_calldata < 2 ** 64 ==> memSafeRun$dalloca_size_bound i v))` by
       (rpt disch_tac >> rpt gen_tac >> strip_tac >>
        qpat_x_assum `[i1;i2;i3] = _` (fn split =>
          qpat_x_assum `EVERY (\j. j.inst_opcode <> DALLOCA) _`
            (mp_tac o PURE_REWRITE_RULE [split])) >>
        simp[listTheory.EVERY_APPEND, memSafeRunTheory.dalloca_no_wrap_non_dalloca]) >>
     drule_all run_inst_seq_gas_origin_ptr_path >>
     simp[Abbr `i1`, Abbr `i2`, Abbr `i3`, venomInstTheory.mk_inst_def]) >>
  qexistsl [`u with vs_inst_idx := s.vs_inst_idx + 3`, `Gf`, `tnf`] >>
  simp[Abbr `u`, Abbr `Gf`, Abbr `tnf`, venomStateTheory.update_var_def] >>
  `!p. not_fresh_at a p ==> p <> v1 /\ p <> v2` by
    gvs[loweringStateRelDefsTheory.not_fresh_at_def, Abbr `v1`, Abbr `v2`] >>
  simp[typed_copy_state_frame_def, typed_copy_frame_def,
    venomStateTheory.lookup_var_def, venomStateTheory.eval_operand_def,
    finite_mapTheory.FLOOKUP_UPDATE, finite_mapTheory.FLOOKUP_DRESTRICT,
    op_taint_def, SF CONJ_ss] >>
  conj_tac >- (qpat_x_assum `s.vs_current_bb = _` (SUBST1_TAC o SYM) >>
    qpat_x_assum `s.vs_inst_idx = _` (SUBST1_TAC o SYM) >> simp[]) >>
  rpt strip_tac >> gvs[ptr_covers_def, venomStateTheory.eval_operand_def,
    venomStateTheory.lookup_var_def,
    op_taint_def, finite_mapTheory.FLOOKUP_UPDATE,
    finite_mapTheory.FLOOKUP_DRESTRICT]

QED

Theorem typed_copy_origin_ptr_offset_path:
  !k N.
  emit_op ADD [Var x; Lit (n2w k)] a = (Var r,b) /\
  not_fresh_at a x /\ lookup_var x s = SOME w /\ ptr_covers G tn x s N /\
  k <= N /\ w2n w + N < dimword (:256) /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  fn_has_code a b func /\ fn_inst_ids_distinct func /\ ~s.vs_halted /\
  s.vs_current_bb = a.cs_current_bb /\ s.vs_inst_idx = LENGTH a.cs_current_insts ==>
  ?t Gf tnf.
    gas_origin_ptr_path retaint
      (<| d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {} |>,
       lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tnf) /\
    t = ((update_var r (w+n2w k) s) with vs_inst_idx := SUC s.vs_inst_idx) /\
    ~t.vs_halted /\ t.vs_current_bb = b.cs_current_bb /\
    t.vs_inst_idx = LENGTH b.cs_current_insts /\
    ptr_covers Gf tnf r t (N-k) /\ eval_operand (Var r) t = SOME (w+n2w k) /\
    tnf.t_mem = tn.t_mem /\ tnf.t_imm = tn.t_imm /\
    tnf.t_stor = tn.t_stor /\ tnf.t_trans = tn.t_trans /\
    (!p. p <> r ==> FLOOKUP Gf p = FLOOKUP G p /\
      op_taint tnf (Var p) = op_taint tn (Var p))
Proof
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qabbrev_tac `u = update_var r (w+n2w k) s` >>
  qabbrev_tac `i = mk_inst a.cs_next_id ADD [Var x; Lit (n2w k)] [r]` >>
  qabbrev_tac `a0 = a with cs_next_var := a.cs_next_var+1` >>
  `emit_inst ADD [Var x; Lit (n2w k)] [r] a0 = ((),b)` by
    (gvs[Abbr `a0`, emit_op_def, emit_inst_def, emit_def, comp_bind_def,
         comp_ignore_bind_def, comp_return_def, fresh_var_def, fresh_id_def]) >>
  suspend "offset"
QED

Resume typed_copy_origin_ptr_offset_path[offset]:
  `fn_has_code a0 b func` by
    gvs[Abbr `a0`, fragExecTheory.fn_has_code_def, fragExecTheory.emitted_blocks_def] >>
  `gas_origin_ptr_path retaint
      (<| d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {} |>,
       lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (u with vs_inst_idx := SUC s.vs_inst_idx),step_prov PG G i u,step_taint i s u tn)` by
    (mp_tac (typed_copy_emit_inst_origin_ptr_path |> Q.INST
       [`sa` |-> `a0`, `sb` |-> `b`, `opc` |-> `ADD`,
        `args` |-> `[Var x; Lit (n2w k)]`, `outs` |-> `[r]`,
        `D` |-> `<| d_stor := K (K {}); d_trans := K (K {});
                     d_imm := K {}; d_ret := K {} |>`]) >>
     simp[Abbr `i`, Abbr `a0`, venomInstTheory.mk_inst_def,
          mode_step_taint_non_alloca] >> disch_then irule >>
     simp[venomInstTheory.is_terminator_def] >> rpt conj_tac
     >~ [`inst_mem_below_frontier _ _`] >-
       simp[unitTransformDefsTheory.inst_mem_below_frontier_def,
            contextCodegenRelTheory.source_memory_read_ranges_def,
            codegenRelTheory.source_memory_write_ranges_def, venomInstTheory.mk_inst_def]
     >~ [`ptr_inst_ok _ _ _ _ _ _ _ _ _`] >- suspend "offset_ptr" >>
     simp[Abbr `u`, venomExecSemanticsTheory.step_inst_base_opcode_eqs,
          venomInstTheory.mk_inst_def, venomStateTheory.eval_operand_def,
          venomExecSemanticsTheory.exec_pure2_def]) >>
  qexistsl_tac [`u with vs_inst_idx := SUC s.vs_inst_idx`,
               `step_prov PG G i u`, `step_taint i s u tn`] >>
  simp[] >> suspend "offset_post"
QED

Resume typed_copy_origin_ptr_offset_path[offset_ptr]:
  gvs[ptr_covers_def] >>
  simp[ptr_inst_ok_def, access_ok_def, taint_ok_def,
       venomInstTheory.mk_inst_def, op_taint_def,
       contextCodegenRelTheory.source_memory_read_ranges_def,
       codegenRelTheory.source_memory_write_ranges_def] >>
  simp[venomExecSemanticsTheory.step_inst_non_invoke,
       venomExecSemanticsTheory.step_inst_base_opcode_eqs,
       venomExecSemanticsTheory.exec_pure2_def,
       venomStateTheory.eval_operand_def, venomStateTheory.update_var_def] >>
  gen_tac >> Cases_on `op = Var x` >- gvs[op_taint_def] >>
  Cases_on `op = Lit (n2w k)` >> gvs[]
QED

Resume typed_copy_origin_ptr_offset_path[offset_post]:
  `b.cs_current_bb = a.cs_current_bb /\
   LENGTH b.cs_current_insts = SUC (LENGTH a.cs_current_insts)` by
    (gvs[emit_op_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
         fresh_var_def, fresh_id_def, emit_def]) >>
  gvs[ptr_covers_def] >>
  `w2n (w+n2w k : bytes32) = w2n w+k` by
    (`k < dimword (:256) /\ w2n w+k < dimword (:256)` by decide_tac >>
     simp[wordsTheory.w2n_add_2, wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD]) >>
  simp[Abbr `i`, Abbr `u`, venomStateTheory.update_var_def,
       venomStateTheory.lookup_var_def, venomStateTheory.eval_operand_def,
       step_prov_def, out_prov_def, first_prov_def, op_prov_def, set_prov_def,
       step_taint_def, set_var_taint_def, out_taint_def, op_taint_def,
       store_taint_def, adopt_reset_def, mem_taint_def, step_writes_def,
       codegenRelTheory.source_memory_write_ranges_def, written_taint_def,
       range_bytes_def, new_site_bytes_def, finite_mapTheory.FLOOKUP_DEF,
       finite_mapTheory.FLOOKUP_UPDATE, finite_mapTheory.FLOOKUP_DRESTRICT,
       imm_taint_def, pred_setTheory.EXTENSION, SF CONJ_ss] >>
  rpt strip_tac >> simp[finite_mapTheory.FAPPLY_FUPDATE_THM]
QED

Finalise typed_copy_origin_ptr_offset_path

Theorem typed_copy_origin_ptr_dyn_data_path:
  !S T.
  emit_void MSTORE [Var xd; Var lv] a = ((),b) /\
  emit_op ADD [Var xs; Lit 32w] b = (Var sdv,c) /\
  emit_op ADD [Var xd; Lit 32w] c = (Var ddv,d) /\
  not_fresh_at a xs /\ not_fresh_at a xd /\ not_fresh_at a lv /\
  lookup_var xs s = SOME sw /\ lookup_var xd s = SOME dw /\
  eval_operand (Var lv) s = SOME w /\
  FLOOKUP G lv = NONE /\ op_taint tn (Var lv) = {} /\
  ptr_covers G tn xs s S /\ ptr_covers G tn xd s T /\
  32 <= S /\ 32 <= T /\
  w2n sw + S < dimword (:256) /\ w2n dw + T < dimword (:256) /\
  w2n sw + S <= s.vs_alloca_next /\ copy_range_below_frontiers ctx s (w2n dw) T /\
  (w2n sw + S <= w2n dw \/ w2n dw + T <= w2n sw) /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  fn_has_code a d func /\ fn_inst_ids_distinct func /\ ~s.vs_halted /\
  s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts ==>
  ?t Gf tnf.
    gas_origin_ptr_path retaint
      (<| d_stor := K (K {}); d_trans := K (K {}); d_imm := K {};
          d_ret := K {} |>,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,Gf,tnf) /\
    typed_copy_state_frame a (w2n dw) 32 s t /\
    ~t.vs_halted /\ t.vs_current_bb = d.cs_current_bb /\
    t.vs_inst_idx = LENGTH d.cs_current_insts /\
    t.vs_alloca_next = s.vs_alloca_next /\
    tnf.t_imm = tn.t_imm /\ tnf.t_stor = tn.t_stor /\ tnf.t_trans = tn.t_trans /\
    (!p. not_fresh_at a p ==>
      lookup_var p t = lookup_var p s /\ FLOOKUP Gf p = FLOOKUP G p /\
      op_taint tnf (Var p) = op_taint tn (Var p)) /\
    ptr_covers Gf tnf xs t S /\ ptr_covers Gf tnf xd t T /\
    eval_operand (Var lv) t = SOME w /\
    FLOOKUP Gf lv = NONE /\ op_taint tnf (Var lv) = {} /\
    eval_operand (Var sdv) t = SOME (sw+32w) /\
    eval_operand (Var ddv) t = SOME (dw+32w) /\
    ptr_covers Gf tnf sdv t (S-32) /\ ptr_covers Gf tnf ddv t (T-32) /\
    (!i. ~(w2n dw <= i /\ i < w2n dw+32) ==>
      (i IN tnf.t_mem <=> i IN tn.t_mem)) /\
    (!mem. mem_agree_outside tnf.t_mem t.vs_memory mem ==>
      mem_word_at (w2n dw) mem = w)
Proof
  qx_genl_tac [`src_size`, `dst_size`] >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `!p. not_fresh_at a p ==> p <> sdv /\ p <> ddv` by
    (gvs[emit_void_def, emit_op_def, comp_bind_def, comp_ignore_bind_def,
         comp_return_def, fresh_var_def, fresh_id_def, emit_def,
         not_fresh_at_def] >> metis_tac[]) >>
  `cs_extends a b /\ cs_extends b c /\ cs_extends c d` by
    (gvs[emit_void_def, emit_op_def, comp_bind_def, comp_ignore_bind_def,
         comp_return_def, fresh_var_def, fresh_id_def, emit_def,
         cs_extends_def] >> simp[]) >>
  `fn_has_code a b func /\ fn_has_code b d func` by
    metis_tac[fragExecTheory.fn_has_code_split, cs_extends_trans] >>
  qabbrev_tac `u = mstore (w2n dw) w s` >>
  qabbrev_tac `tn0 = tn with t_mem := tn.t_mem DIFF
    {i | w2n dw <= i /\ i < w2n dw+32}` >>
  `step_prov PG G (mk_inst a.cs_next_id MSTORE [Var xd; Var lv] []) u = G /\
   step_taint (mk_inst a.cs_next_id MSTORE [Var xd; Var lv] []) s u tn = tn0` by
    suspend "store_ghost" >>
  `gas_origin_ptr_path retaint
    (<| d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {} |>,
       lo,explicit,ctx,func,PG) (s,G,tn) []
    (OK (u with vs_inst_idx := SUC s.vs_inst_idx),G,tn0)` by
    suspend "store_path" >>
  suspend "adds"
QED

Resume typed_copy_origin_ptr_dyn_data_path[store_ghost]:
  rpt strip_tac >>
  simp[Abbr `u`, Abbr `tn0`, step_prov_def, set_prov_def, out_prov_def,
       step_taint_def, venomInstTheory.mk_inst_def, set_var_taint_def,
       finite_mapTheory.DRESTRICT_UNIV, store_taint_def, adopt_reset_def,
       mem_taint_def, step_writes_def, codegenRelTheory.source_memory_write_ranges_def,
       codegenRelTheory.fixed_source_write_range_def, venomStateTheory.eval_operand_def,
       written_taint_def, range_bytes_def, new_site_bytes_def,
       venomStateTheory.mstore_def, finite_mapTheory.FLOOKUP_DEF,
       imm_taint_def, taint_component_equality, pred_setTheory.EXTENSION, SF CONJ_ss]
QED

Resume typed_copy_origin_ptr_dyn_data_path[store_path]:
  mp_tac (typed_copy_emit_inst_origin_ptr_path_mem_safe |> Q.INST
    [`sa` |-> `a`, `sb` |-> `b`, `opc` |-> `MSTORE`,
     `args` |-> `[Var xd; Var lv]`, `outs` |-> `[]`,
     `D` |-> `<| d_stor := K (K {}); d_trans := K (K {});
                  d_imm := K {}; d_ret := K {} |>`]) >>
  simp[venomInstTheory.mk_inst_def, mode_step_taint_non_alloca] >>
  simp[GSYM venomInstTheory.mk_inst_def] >>
  disch_then irule >>
  simp[emit_inst_def, GSYM emit_void_def, venomInstTheory.is_terminator_def] >>
  rpt conj_tac
  >~ [`mem_safe_step _ _ _ _`] >- suspend "store_mem"
  >~ [`ptr_inst_ok _ _ _ _ _ _ _ _ _`] >- suspend "store_ptr" >>
  simp[Abbr `u`, venomExecSemanticsTheory.step_inst_base_opcode_eqs,
       venomInstTheory.mk_inst_def, venomStateTheory.eval_operand_def,
       venomExecSemanticsTheory.exec_write2_def] >>
  gvs[venomStateTheory.eval_operand_def]
QED

Resume typed_copy_origin_ptr_dyn_data_path[store_mem]:
  irule copy_range_below_frontiers_mstore >>
  qexists_tac `dw` >> simp[venomStateTheory.eval_operand_def] >>
  qpat_assum `copy_range_below_frontiers ctx s (w2n dw) dst_size`
    (mp_then Any match_mp_tac copy_range_below_frontiers_subinterval) >>
  simp[]
QED

Resume typed_copy_origin_ptr_dyn_data_path[store_ptr]:
  simp[ptr_inst_ok_def, access_ok_def, taint_ok_def,
       venomInstTheory.mk_inst_def,
       contextCodegenRelTheory.source_memory_read_ranges_def,
       codegenRelTheory.source_memory_write_ranges_def,
       codegenRelTheory.fixed_source_write_range_def,
       venomStateTheory.eval_operand_def] >>
  gvs[ptr_covers_def] >>
  simp[memLocDefsTheory.mem_write_ops_def, op_prov_def,
       venomExecSemanticsTheory.step_inst_non_invoke,
       venomExecSemanticsTheory.step_inst_base_opcode_eqs,
       venomExecSemanticsTheory.exec_write2_def,
       venomStateTheory.eval_operand_def, venomStateTheory.mstore_def] >>
  metis_tac[arithmeticTheory.LESS_EQ_TRANS, arithmeticTheory.LESS_EQ_ADD]
QED

Resume typed_copy_origin_ptr_dyn_data_path[adds]:
  qabbrev_tac `s0 = u with vs_inst_idx := SUC s.vs_inst_idx` >>
  `fn_has_code b c func /\ fn_has_code c d func` by
    metis_tac[fragExecTheory.fn_has_code_split, cs_extends_trans] >>
  `not_fresh_at b xs /\ not_fresh_at c xd /\ sdv <> ddv` by
    (gvs[emit_void_def, emit_op_def, comp_bind_def, comp_ignore_bind_def,
         comp_return_def, fresh_var_def, fresh_id_def, emit_def,
         not_fresh_at_def] >> simp[]) >>
  `b.cs_current_bb = a.cs_current_bb /\
   LENGTH b.cs_current_insts = SUC (LENGTH a.cs_current_insts)` by
    gvs[emit_void_def, comp_bind_def, comp_ignore_bind_def,
        comp_return_def, fresh_id_def, emit_def] >>
  `lookup_var xs s0 = SOME sw /\ ptr_covers G tn0 xs s0 src_size /\
   allocas_from lo s0 /\ lo <= s0.vs_alloca_next /\ ~s0.vs_halted /\
   s0.vs_current_bb = b.cs_current_bb /\
   s0.vs_inst_idx = LENGTH b.cs_current_insts` by
    (gvs[Abbr `s0`, Abbr `u`, Abbr `tn0`, venomStateTheory.mstore_def,
         venomStateTheory.lookup_var_def, ptr_covers_def, op_taint_def, allocas_from_def] >>
     metis_tac[]) >>
  `(ctx_has_dalloca ctx ==> allocas_below_fmp s0)` by
    (simp[Abbr `s0`, Abbr `u`, venomStateTheory.mstore_def, allocas_below_fmp_def] >>
     metis_tac[allocas_below_fmp_def]) >>
  drule_all (typed_copy_origin_ptr_offset_path |> Q.SPECL [`32`,`src_size`]) >>
  disch_then ((qx_choose_then `s1` (qx_choose_then `G1`
      (qx_choose_then `tn1` strip_assume_tac))) o SPEC_ALL) >>
  suspend "second_add"
QED

Resume typed_copy_origin_ptr_dyn_data_path[second_add]:
  `xd <> sdv` by metis_tac[] >>
  `lookup_var xd s1 = SOME dw /\ ptr_covers G1 tn1 xd s1 dst_size /\
   allocas_from lo s1 /\ lo <= s1.vs_alloca_next` by
    (simp[Abbr `s0`, Abbr `u`, Abbr `tn0`, venomStateTheory.mstore_def,
          venomStateTheory.update_var_def, venomStateTheory.lookup_var_def,
          finite_mapTheory.FLOOKUP_UPDATE, ptr_covers_def, op_taint_def,
          allocas_from_def] >>
     gvs[ptr_covers_def, op_taint_def,
         venomStateTheory.lookup_var_def, allocas_from_def] >> metis_tac[]) >>
  `(ctx_has_dalloca ctx ==> allocas_below_fmp s1)` by
    (simp[Abbr `s0`, Abbr `u`, venomStateTheory.mstore_def,
          venomStateTheory.update_var_def, allocas_below_fmp_def] >>
     metis_tac[allocas_below_fmp_def]) >>
  drule_all (typed_copy_origin_ptr_offset_path |> Q.SPECL [`32`,`dst_size`]
    |> Q.INST [`s` |-> `s1`, `a` |-> `c`]) >>
  disch_then ((qx_choose_then `s2` (qx_choose_then `G2`
      (qx_choose_then `tn2` strip_assume_tac))) o SPEC_ALL) >>
  qexistsl_tac [`s2`,`G2`,`tn2`] >>
  conj_tac >- suspend "compose" >>
  suspend "data_post"
QED

Resume typed_copy_origin_ptr_dyn_data_path[compose]:
  metis_tac[gas_origin_ptr_path_append, listTheory.APPEND_NIL]
QED

Resume typed_copy_origin_ptr_dyn_data_path[data_post]:
  `!p. not_fresh_at a p ==>
      lookup_var p s2 = lookup_var p s /\ FLOOKUP G2 p = FLOOKUP G p /\
      op_taint tn2 (Var p) = op_taint tn (Var p)` by
    (rpt strip_tac >>
     `p <> sdv /\ p <> ddv` by metis_tac[] >>
     simp[Abbr `s0`, Abbr `u`, venomStateTheory.update_var_def,
          venomStateTheory.mstore_def, venomStateTheory.lookup_var_def,
          finite_mapTheory.FLOOKUP_UPDATE] >>
     `op_taint tn0 (Var p) = op_taint tn (Var p)` by
       simp[Abbr `tn0`, op_taint_def] >> metis_tac[]) >>
  conj_tac >- suspend "data_frame" >>
  simp[Abbr `tn0`] >>
  rpt conj_tac
  >~ [`ptr_covers _ _ xs _ _`] >- suspend "old_coverage"
  >~ [`ptr_covers _ _ xd _ _`] >- suspend "old_coverage"
  >~ [`ptr_covers _ _ sdv _ _`] >- suspend "sdv_coverage"
  >~ [`mem_word_at _ _`] >- suspend "header_robust" >>
  simp[Abbr `s0`, Abbr `u`, venomStateTheory.update_var_def,
       venomStateTheory.mstore_def, venomStateTheory.eval_operand_def,
       venomStateTheory.lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE]
  >- (gvs[venomStateTheory.eval_operand_def, venomStateTheory.lookup_var_def,
          ptr_covers_def, venomStateTheory.update_var_def,
          venomStateTheory.mstore_def, finite_mapTheory.FLOOKUP_UPDATE] >>
      metis_tac[]) >>
  simp[venomStateTheory.eval_operand_def, venomStateTheory.lookup_var_def,
      ptr_covers_def, venomStateTheory.update_var_def,
      venomStateTheory.mstore_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  qpat_assum `ptr_covers G1 tn1 sdv s1 _` mp_tac >>
  qpat_assum `eval_operand (Var sdv) s1 = SOME (sw + 32w)` mp_tac >>
  qpat_assum `32 <= src_size` mp_tac >>
  POP_ASSUM_LIST (K all_tac) >>
  simp[ptr_covers_def, venomStateTheory.eval_operand_def,
       venomStateTheory.lookup_var_def] >>
  rpt strip_tac >> gvs[] >>
  rpt (goal_assum (drule_at Any)) >> decide_tac
QED

Resume typed_copy_origin_ptr_dyn_data_path[data_frame]:
  `typed_copy_state_frame a (w2n dw) 32 s s0` by
    simp[Abbr `s0`, Abbr `u`, typed_copy_mstore_state_frame] >>
  gvs[typed_copy_state_frame_def, Abbr `s0`, Abbr `u`,
       venomStateTheory.update_var_def] >>
  metis_tac[]
QED

Resume typed_copy_origin_ptr_dyn_data_path[old_coverage]:
  markerLib.RESUME_TAC >>
  fs[ptr_covers_def] >>
  simp[Abbr `s0`, Abbr `u`, venomStateTheory.update_var_def,
       venomStateTheory.mstore_def, venomStateTheory.lookup_var_def,
       finite_mapTheory.FLOOKUP_UPDATE] >>
  fs[venomStateTheory.lookup_var_def] >> metis_tac[]
QED

Resume typed_copy_origin_ptr_dyn_data_path[sdv_coverage]:
  gvs[ptr_covers_def, venomStateTheory.update_var_def,
      venomStateTheory.lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE] >> metis_tac[]
QED

Resume typed_copy_origin_ptr_dyn_data_path[header_robust]:
  gen_tac >> strip_tac >>
  `s2.vs_memory = (mstore (w2n dw) w s).vs_memory` by
    simp[Abbr `s0`, Abbr `u`, venomStateTheory.update_var_def] >>
  `mem_bytes_at (w2n dw) 32 mem =
   mem_bytes_at (w2n dw) 32 s2.vs_memory` by
    (irule abiDecodeStaticPropsTheory.mem_bytes_at_bytewise >>
     gvs[mem_agree_outside_def] >> rpt strip_tac >>
     first_x_assum irule >> simp[]) >>
  fs[GSYM entryDecodeStaticPropsTheory.mem_bytes_at_word_eq, Abbr `u`,
     valueEncodingPropsTheory.mem_bytes_at_mstore_same]
QED

Finalise typed_copy_origin_ptr_dyn_data_path

Theorem typed_copy_origin_ptr_dyn_read_path_bounded:
  emit_op MLOAD [Var xs] a = (Var lv,b) /\
  not_fresh_at a xs /\ lookup_var xs s = SOME sw /\
  ptr_covers G tn xs s 32 /\
  w2n sw + 32 < dimword (:256) /\
  (w2n sw + 32 <= s.vs_alloca_next \/
   ctx_has_dalloca ctx /\ w2n s.vs_initial_fmp <= w2n sw /\
   w2n sw + 32 <= w2n s.vs_fmp) /\
  (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
     mem_word_at (w2n sw) mem = n2w N) /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  fn_has_code a b func /\ fn_inst_ids_distinct func /\ ~s.vs_halted /\
  s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts ==>
  ?t Gf tnf.
    gas_origin_ptr_path retaint
      (<|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>,
       lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tnf) /\
    ~t.vs_halted /\ t.vs_current_bb = b.cs_current_bb /\
    t.vs_inst_idx = LENGTH b.cs_current_insts /\
    t.vs_alloca_next = s.vs_alloca_next /\
    eval_operand (Var lv) t = SOME (n2w N) /\ FLOOKUP Gf lv = NONE /\
    op_taint tnf (Var lv) = {} /\ t.vs_memory = s.vs_memory /\
    tnf.t_mem = tn.t_mem /\ tnf.t_imm = tn.t_imm /\
    tnf.t_stor = tn.t_stor /\ tnf.t_trans = tn.t_trans /\
    typed_copy_state_frame a off len s t /\
    (!p. not_fresh_at a p ==>
       lookup_var p t = lookup_var p s /\ FLOOKUP Gf p = FLOOKUP G p /\
       op_taint tnf (Var p) = op_taint tn (Var p)) /\
    (!p n. not_fresh_at a p /\ ptr_covers G tn p s n ==>
       ptr_covers Gf tnf p t n)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!i. w2n sw <= i /\ i < w2n sw + 32 ==> i NOTIN tn.t_mem` by
    (drule robust_mem_word_at_clean >> simp[]) >>
  `mem_word_at (w2n sw) s.vs_memory = n2w N` by
    (first_x_assum irule >> simp[mem_agree_outside_def]) >>
  `b.cs_current_bb = a.cs_current_bb /\
   b.cs_current_insts = a.cs_current_insts ++
     [mk_inst a.cs_next_id MLOAD [Var xs] [lv]] /\
   ~not_fresh_at a lv` by
    gvs[emitHelperTheory.emit_op_def, compileEnvTheory.comp_bind_def,
        compileEnvTheory.comp_ignore_bind_def, compileEnvTheory.comp_return_def,
        compileEnvTheory.fresh_var_def, compileEnvTheory.fresh_id_def,
        compileEnvTheory.emit_def, loweringStateRelDefsTheory.not_fresh_at_def] >>
  qmatch_goalsub_abbrev_tac `gas_origin_ptr_path retaint cx _ _ _` >>
  qabbrev_tac `inst = mk_inst a.cs_next_id MLOAD [Var xs] [lv]` >>
  qabbrev_tac `u = update_var lv (n2w N) s` >>
  qabbrev_tac `gf = step_prov PG G inst u` >>
  qabbrev_tac `tf = step_taint inst s u tn` >>
  `step_inst_base inst s = OK u` by
    simp[Abbr `inst`, Abbr `u`, venomExecSemanticsTheory.step_inst_base_opcode_eqs,
         venomInstTheory.mk_inst_def, venomExecSemanticsTheory.exec_read1_def,
         venomStateTheory.eval_operand_def,
         GSYM valueEncodingPropsTheory.mem_word_at_eq_mload] >>
  `ptr_inst_ok (FST cx) lo 0 ctx func G tn inst s` by
    (simp[Abbr `inst`, ptr_inst_ok_def, access_ok_def, taint_ok_def,
          venomInstTheory.mk_inst_def,
          codegenRelTheory.source_memory_write_ranges_def,
          contextCodegenRelTheory.source_memory_read_ranges_def,
          venomStateTheory.eval_operand_def] >>
     conj_tac >-
       (gvs[ptr_covers_def] >> rpt strip_tac >>
        gvs[memLocDefsTheory.mem_read_ops_def] >> metis_tac[]) >>
     gvs[ptr_covers_def] >>
     simp[venomExecSemanticsTheory.step_inst_non_invoke] >>
     asm_simp_tac bool_ss
       [venomExecSemanticsTheory.step_inst_base_opcode_eqs,
        venomInstTheory.instruction_accessors,
        venomInstTheory.instruction_accfupds,
        venomInstTheory.opcode_case_def, combinTheory.K_THM] >>
     simp[venomExecSemanticsTheory.exec_read1_def,
          venomStateTheory.eval_operand_def, AllCaseEqs(),
          venomStateTheory.update_var_def] >> rpt strip_tac >> gvs[]) >>
  `emit_inst MLOAD [Var xs] [lv] a =
     ((), b with cs_next_var := a.cs_next_var)` by
    (qpat_x_assum `emit_op _ _ _ = _` mp_tac >>
     simp[emitHelperTheory.emit_op_def, emitHelperTheory.emit_inst_def,
          compileEnvTheory.comp_bind_def, compileEnvTheory.comp_ignore_bind_def,
          compileEnvTheory.comp_return_def, compileEnvTheory.fresh_var_def,
          compileEnvTheory.fresh_id_def, compileEnvTheory.emit_def] >>
     strip_tac >> gvs[] >>
     simp[compileEnvTheory.compile_state_component_equality]) >>
  `fn_has_code a (b with cs_next_var := a.cs_next_var) func` by
    gvs[fragExecTheory.fn_has_code_def, fragExecTheory.emitted_blocks_def] >>
  `memSafeRun$mem_safe_step 0 ctx inst s` by
    gvs[Abbr `inst`, memSafeRunTheory.mem_safe_step_non_invoke,
         unitTransformDefsTheory.inst_mem_below_frontier_def,
         unitTransformDefsTheory.inst_mem_below_frontiers_def,
         codegenRelTheory.source_memory_write_ranges_def,
         contextCodegenRelTheory.source_memory_read_ranges_def,
         venomStateTheory.eval_operand_def, venomInstTheory.mk_inst_def] >>
  `gas_origin_ptr_path retaint cx (s,G,tn) []
     (OK (u with vs_inst_idx := SUC s.vs_inst_idx),gf,
      mode_step_taint retaint inst s u tn)` by
    (simp[NoAsms, Abbr `cx`, Abbr `gf`, Abbr `inst`] >>
     irule typed_copy_emit_inst_origin_ptr_path_mem_safe >>
     simp[venomInstTheory.is_terminator_def] >> gvs[]) >>
  `mode_step_taint retaint inst s u tn = tf` by
    simp[Abbr `tf`, Abbr `inst`, venomInstTheory.mk_inst_def,
         mode_step_taint_non_alloca] >>
  qpat_x_assum `mode_step_taint retaint inst s u tn = tf` (fn ghost_eq =>
    qpat_x_assum `gas_origin_ptr_path retaint cx (s,G,tn) [] _`
      (assume_tac o REWRITE_RULE [ghost_eq])) >>
  qexistsl [`u with vs_inst_idx := SUC s.vs_inst_idx`, `gf`, `tf`] >>
  simp[Abbr `u`, venomStateTheory.update_var_def,
       venomStateTheory.eval_operand_def, venomStateTheory.lookup_var_def,
       finite_mapTheory.FLOOKUP_UPDATE] >>
  simp[Abbr `gf`, Abbr `tf`, Abbr `inst`, step_prov_def, set_prov_def,
       out_prov_def, step_taint_def, set_var_taint_def, out_taint_def,
       op_taint_def, venomInstTheory.mk_inst_def,
       mem_word_taint_def, mem_taint_def, new_site_bytes_def,
       step_writes_def, written_taint_def,
       codegenRelTheory.source_memory_write_ranges_def, range_bytes_def,
       venomStateTheory.update_var_def, store_taint_def, adopt_reset_def,
       finite_mapTheory.FLOOKUP_UPDATE, finite_mapTheory.FLOOKUP_DRESTRICT] >>
  `!p. not_fresh_at a p ==> p <> lv` by metis_tac[] >>
  `!k. k < 32 ==> k + w2n sw NOTIN tn.t_mem` by
    (gen_tac >> strip_tac >>
     qpat_x_assum `!i. _ /\ _ ==> i NOTIN _` irule >> decide_tac) >>
  simp[venomStateTheory.eval_operand_def, imm_taint_def,
       finite_mapTheory.FLOOKUP_DEF, pred_setTheory.EXTENSION] >>
  conj_tac >- metis_tac[] >>
  conj_tac >- metis_tac[] >>
  conj_tac >-
    (simp[typed_copy_state_frame_def, typed_copy_frame_def,
          venomStateTheory.lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE,
          venomStateTheory.venom_state_component_equality]) >>
  rpt strip_tac >>
  gvs[ptr_covers_def, op_taint_def, venomStateTheory.lookup_var_def,
      finite_mapTheory.FLOOKUP_DRESTRICT, finite_mapTheory.FLOOKUP_UPDATE] >>
  Cases_on `lv = p` >> gvs[]
QED

Theorem typed_copy_origin_ptr_dyn_read_path:
  emit_op MLOAD [Var xs] a = (Var lv,b) /\
  not_fresh_at a xs /\ lookup_var xs s = SOME sw /\
  ptr_covers G tn xs s 32 /\
  w2n sw + 32 < dimword (:256) /\ w2n sw + 32 <= s.vs_alloca_next /\
  (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
     mem_word_at (w2n sw) mem = n2w N) /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  fn_has_code a b func /\ fn_inst_ids_distinct func /\ ~s.vs_halted /\
  s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts ==>
  ?t Gf tnf.
    gas_origin_ptr_path retaint
      (<|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>,
       lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tnf) /\
    ~t.vs_halted /\ t.vs_current_bb = b.cs_current_bb /\
    t.vs_inst_idx = LENGTH b.cs_current_insts /\
    t.vs_alloca_next = s.vs_alloca_next /\
    eval_operand (Var lv) t = SOME (n2w N) /\ FLOOKUP Gf lv = NONE /\
    op_taint tnf (Var lv) = {} /\ t.vs_memory = s.vs_memory /\
    tnf.t_mem = tn.t_mem /\ tnf.t_imm = tn.t_imm /\
    tnf.t_stor = tn.t_stor /\ tnf.t_trans = tn.t_trans /\
    typed_copy_state_frame a off len s t /\
    (!p. not_fresh_at a p ==>
       lookup_var p t = lookup_var p s /\ FLOOKUP Gf p = FLOOKUP G p /\
       op_taint tnf (Var p) = op_taint tn (Var p)) /\
    (!p n. not_fresh_at a p /\ ptr_covers G tn p s n ==>
       ptr_covers Gf tnf p t n)
Proof
  strip_tac >>
  irule typed_copy_origin_ptr_dyn_read_path_bounded >>
  simp[] >> rpt (goal_assum (drule_at Any)) >> simp[]
QED

(* The bulk suffix copies just the live payload, including its taint. *)
Theorem typed_copy_origin_ptr_dynarray_fast_data_path:
  emit_op MUL [Var lv; Lit (n2w (type_memory_size tv))] a = (bytes,b) /\
  compile_copy_memory_dynamic (Var xd) (Var xs) bytes b = ((),c) /\
  not_fresh_at a lv /\ FLOOKUP G lv = NONE /\ op_taint tn (Var lv) = {} /\
  eval_operand (Var lv) s = SOME (n2w N) /\ N < dimword (:256) /\
  (!i. i < N ==> val_wf tv (f i)) /\
  not_fresh_at a xs /\ not_fresh_at a xd /\
  lookup_var xs s = SOME sw /\ lookup_var xd s = SOME dw /\
  (!i mem. i < N /\ mem_agree_outside tn.t_mem s.vs_memory mem ==>
    val_in_memory tv (f i) (w2n sw + i * type_memory_size tv) mem) /\
  w2n sw + N * type_memory_size tv < dimword (:256) /\
  w2n dw + N * type_memory_size tv < dimword (:256) /\
  (N * type_memory_size tv = 0 \/
    w2n sw + N * type_memory_size tv <= s.vs_alloca_next) /\
  copy_range_below_frontiers ctx s (w2n dw) (N * type_memory_size tv) /\
  (w2n sw + N * type_memory_size tv <= w2n dw \/
    w2n dw + N * type_memory_size tv <= w2n sw) /\
  ptr_covers G tn xs s (N * type_memory_size tv) /\
  ptr_covers G tn xd s (N * type_memory_size tv) /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  fn_has_code a c func /\ fn_inst_ids_distinct func /\ ~s.vs_halted /\
  s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts ==>
  ?t Gf tnf.
    gas_origin_ptr_path retaint
      (<|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>,
       lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tnf) /\
    (!i. i < N ==> val_in_memory tv (f i)
      (w2n dw + i * type_memory_size tv) t.vs_memory) /\
    typed_copy_state_frame a (w2n dw) (N * type_memory_size tv) s t /\
    ~t.vs_halted /\ t.vs_current_bb = c.cs_current_bb /\
    t.vs_inst_idx = LENGTH c.cs_current_insts /\
    tnf.t_imm = tn.t_imm /\ tnf.t_stor = tn.t_stor /\ tnf.t_trans = tn.t_trans /\
    (!i. ~(w2n dw <= i /\ i < w2n dw + N * type_memory_size tv) ==>
      (i IN tnf.t_mem <=> i IN tn.t_mem)) /\
    (!i mem. i < N /\ mem_agree_outside tnf.t_mem t.vs_memory mem ==>
      val_in_memory tv (f i) (w2n dw + i * type_memory_size tv) mem) /\
    (!p. not_fresh_at a p ==>
      FLOOKUP Gf p = FLOOKUP G p /\ op_taint tnf (Var p) = op_taint tn (Var p))
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qpat_assum `emit_op MUL _ _ = _`
    (mp_tac o MATCH_MP emitHelperPropsTheory.emitted_insts_emit_op) >> strip_tac >>
  `b.cs_current_bb = a.cs_current_bb /\ c.cs_current_bb = b.cs_current_bb` by
    (gvs[contextTheory.compile_copy_memory_dynamic_def] >>
     metis_tac[exprLoweringPropsTheory.emit_op_same_blocks,
       exprLoweringPropsTheory.emit_void_same_blocks, exprLoweringPropsTheory.same_blocks_def]) >>
  `emit_void MCOPY [Var xd; Var xs; bytes] b = ((),c)` by
    gvs[contextTheory.compile_copy_memory_dynamic_def] >>
  drule emitHelperPropsTheory.emitted_insts_emit_void >> strip_tac >>
  qabbrev_tac `bv = STRING #"%" (toString a.cs_next_var)` >>
  `lv <> bv /\ xs <> bv /\ xd <> bv` by
    (gvs[Abbr `bv`, not_fresh_at_def] >> metis_tac[DECIDE ``~(n < n)``]) >>
  qabbrev_tac `n = N * type_memory_size tv` >>
  `n < dimword (:256)` by decide_tac >>
  qabbrev_tac `i1 = mk_inst a.cs_next_id MUL
    [Var lv; Lit (n2w (type_memory_size tv))] [bv]` >>
  qabbrev_tac `i2 = mk_inst b.cs_next_id MCOPY [Var xd; Var xs; Var bv] []` >>
  qabbrev_tac `s1 = update_var bv (n2w n) s` >>
  qabbrev_tac `u = mcopy (w2n dw) (w2n sw) n s1` >>
  `step_inst_base i1 s = OK s1 /\ step_inst_base i2 s1 = OK u` by
    (simp[Abbr `i1`, Abbr `i2`, Abbr `s1`, Abbr `u`, Abbr `n`,
      venomExecSemanticsTheory.step_inst_base_opcode_eqs,
      venomInstTheory.mk_inst_def, venomExecSemanticsTheory.exec_pure2_def,
      venomStateTheory.eval_operand_def, emitHelperPropsTheory.lookup_var_update_var,
      wordsTheory.word_mul_n2w]) >>
  qabbrev_tac `g1 = DRESTRICT G (COMPL {bv})` >>
  qabbrev_tac `t1 = tn with t_var := tn.t_var |+ (bv,{})` >>
  qabbrev_tac `tf = step_taint i2 s1 u t1` >>
  `step_prov PG G i1 s1 = g1 /\ step_taint i1 s s1 tn = t1` by
    suspend "mul_ghost" >>
  `step_prov PG g1 i2 u = g1 /\ tf.t_var = t1.t_var /\
    tf.t_imm = tn.t_imm /\ tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\
    tf.t_mem = (tn.t_mem DIFF {i | w2n dw <= i /\ i < w2n dw+n}) UNION
      {w2n dw+i | i < n /\ w2n sw+i IN tn.t_mem}` by suspend "copy_ghost" >>
  `inst_seq_ptr retaint
    (<|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>)
    lo ctx func PG G tn [i1;i2] s g1 tf` by suspend "ptr" >>
  `!pre i post v. [i1;i2] = pre ++ i::post /\
      run_inst_seq pre s = OK v ==> mem_safe_step 0 ctx i v` by suspend "mem" >>
  `gas_origin_ptr_path retaint
    (<|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>,
     lo,explicit,ctx,func,PG) (s,G,tn) []
     (OK (u with vs_inst_idx := s.vs_inst_idx+2),g1,tf)` by suspend "path" >>
  `!i mem. i < N /\ mem_agree_outside tf.t_mem u.vs_memory mem ==>
    val_in_memory tv (f i) (w2n dw + i * type_memory_size tv) mem` by
    suspend "transport" >>
  qexistsl [`u with vs_inst_idx := s.vs_inst_idx+2`, `g1`, `tf`] >>
  simp[] >> suspend "post"
QED

Resume typed_copy_origin_ptr_dynarray_fast_data_path[mul_ghost]:
  markerLib.RESUME_TAC >> simp[Abbr `i1`, Abbr `s1`, Abbr `g1`, Abbr `t1`, step_prov_def,
    set_prov_def, out_prov_def, step_taint_def, set_var_taint_def, out_taint_def,
    op_taint_def, venomInstTheory.mk_inst_def, mem_taint_def, new_site_bytes_def,
    step_writes_def, written_taint_def, range_bytes_def, store_taint_def,
    adopt_reset_def, imm_taint_def, codegenRelTheory.source_memory_write_ranges_def,
    venomStateTheory.update_var_def, finite_mapTheory.FLOOKUP_DEF,
    venomStateTheory.eval_operand_def, finite_mapTheory.DRESTRICT_UNIV,
    pred_setTheory.EXTENSION, taint_component_equality] >>
  qpat_x_assum `op_taint tn (Var lv) = {}` mp_tac >>
  simp[op_taint_def, finite_mapTheory.FLOOKUP_DEF] >>
  Cases_on `lv IN FDOM tn.t_var` >> simp[] >> metis_tac[]
QED

Resume typed_copy_origin_ptr_dynarray_fast_data_path[copy_ghost]:
  markerLib.RESUME_TAC >> simp[Abbr `tf`, Abbr `i2`, Abbr `s1`, Abbr `u`, Abbr `t1`,
    step_prov_def, set_prov_def, out_prov_def, step_taint_def,
    venomInstTheory.mk_inst_def, set_var_taint_def,
    finite_mapTheory.DRESTRICT_UNIV, store_taint_def, adopt_reset_def,
    mem_taint_def, imm_taint_def, step_writes_def,
    codegenRelTheory.source_memory_write_ranges_def,
    codegenRelTheory.fixed_source_write_range_def,
    codegenRelTheory.sized_source_write_range_def,
    written_taint_def, range_bytes_def, new_site_bytes_def,
    venomExecSemanticsTheory.mcopy_def,
    venomStateTheory.write_memory_with_expansion_def,
    venomStateTheory.eval_operand_def, emitHelperPropsTheory.lookup_var_update_var,
    finite_mapTheory.FLOOKUP_DEF, wordsTheory.w2n_n2w,
    arithmeticTheory.LESS_MOD] >>
  simp[finite_mapTheory.FLOOKUP_DEF, pred_setTheory.EXTENSION] >> metis_tac[]
QED

Resume typed_copy_origin_ptr_dynarray_fast_data_path[ptr]:
  `i1.inst_opcode <> ALLOCA /\ i2.inst_opcode <> ALLOCA` by
    simp[Abbr `i1`, Abbr `i2`, venomInstTheory.mk_inst_def] >>
  simp[Once inst_seq_ptr_def, mode_step_taint_non_alloca] >>
  conj_tac >- suspend "ptr_mul" >>
  `step_inst_base i2 (s1 with vs_inst_idx := SUC s.vs_inst_idx) =
    OK (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (simp[instIdxIndepTheory.step_inst_inst_idx_indep, Abbr `i2`,
      venomInstTheory.mk_inst_def, venomInstTheory.is_terminator_def] >>
     simp[instIdxIndepTheory.exec_result_map_def]) >>
  simp[inst_seq_ptr_def, mode_step_taint_non_alloca, Abbr `tf`] >>
  suspend "ptr_copy"
QED
Resume typed_copy_origin_ptr_dynarray_fast_data_path[mem]:
  `mem_safe_step 0 ctx i1 s` by
    simp[Abbr `i1`, memSafeRunTheory.mem_safe_step_non_invoke,
         venomInstTheory.mk_inst_def, instMemFrontierTheory.below_frontier_no_ranges] >>
  `mem_safe_step 0 ctx i2 s1` by
    (simp[Abbr `i2`] >> irule copy_range_below_frontiers_mcopy >>
     qexistsl_tac [`dw`, `n2w n`, `sw`] >>
     simp[Abbr `s1`, venomStateTheory.eval_operand_def,
          emitHelperPropsTheory.lookup_var_update_var, wordsTheory.w2n_n2w,
          Abbr `n`] >>
     qpat_x_assum `copy_range_below_frontiers ctx s (w2n dw) _` mp_tac >>
     qpat_x_assum `N * type_memory_size tv = 0 \/ _ <= s.vs_alloca_next` mp_tac >>
     simp[copy_range_below_frontiers_def, venomStateTheory.update_var_def] >>
     metis_tac[]) >>
  Cases >> simp[exprLoweringPropsTheory.run_inst_seq_def] >>
  rpt gen_tac >> strip_tac >> Cases_on `t` >>
  gvs[exprLoweringPropsTheory.run_inst_seq_def]
QED
Resume typed_copy_origin_ptr_dynarray_fast_data_path[path]:
  `run_inst_seq [i1;i2] s = OK u` by
    simp[exprLoweringPropsTheory.run_inst_seq_def] >>
  qpat_assum `fn_has_code _ _ _`
    (strip_assume_tac o REWRITE_RULE [fragExecTheory.fn_has_code_def]) >>
  `isPREFIX [i1;i2] (DROP s.vs_inst_idx bb.bb_instructions)` by
    (gvs[rich_listTheory.IS_PREFIX_APPEND, Abbr `i2`] >>
     pure_rewrite_tac[GSYM listTheory.APPEND_ASSOC] >>
     simp[rich_listTheory.DROP_LENGTH_APPEND]) >>
  `lookup_block s.vs_current_bb func.fn_blocks = SOME bb` by gvs[] >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode) [i1;i2]` by
    simp[Abbr `i1`, Abbr `i2`, venomInstTheory.mk_inst_def,
      venomInstTheory.is_terminator_def] >>
  drule_all run_inst_seq_gas_origin_ptr_path_mem_safe >>
  simp[Abbr `i1`, Abbr `i2`, venomInstTheory.mk_inst_def] >>
  `(ctx_has_dalloca ctx ==>
    !pre i post v. [i1;i2] = pre ++ i::post /\
      run_inst_seq pre s = OK v ==> unitTransformDefs$dalloca_no_wrap i v /\
        (LENGTH v.vs_call_ctx.cc_calldata < 2 ** 64 ==> memSafeRun$dalloca_size_bound i v))` by
    (rpt strip_tac >>
     qpat_x_assum `[i1;i2] = _` (fn split =>
       qpat_x_assum `EVERY (\j. j.inst_opcode <> DALLOCA) _`
         (mp_tac o PURE_REWRITE_RULE [split])) >>
     simp[listTheory.EVERY_APPEND, memSafeRunTheory.dalloca_no_wrap_non_dalloca]) >>
  drule_all run_inst_seq_gas_origin_ptr_path >>
  simp[Abbr `i1`, Abbr `i2`, venomInstTheory.mk_inst_def]
QED
Resume typed_copy_origin_ptr_dynarray_fast_data_path[transport]:
  rpt strip_tac >> irule robust_val_in_memory_copy_transport >>
  conj_tac >- simp[] >>
  qexistsl [`s.vs_memory`, `u.vs_memory`, `type_memory_size tv`,
    `w2n sw + i * type_memory_size tv`, `tn.t_mem`, `tf.t_mem`] >>
  simp[exprSimPropsTheory.val_footprint_le] >>
  `i * type_memory_size tv + type_memory_size tv <= n` by
    (`i * type_memory_size tv + type_memory_size tv =
      (i+1) * type_memory_size tv` by simp[arithmeticTheory.RIGHT_ADD_DISTRIB] >>
     pure_asm_rewrite_tac[] >> simp[Abbr `n`, NoAsms] >>
     decide_tac) >>
  rpt conj_tac
  >~ [`mem_bytes_at _ _ _ = mem_bytes_at _ _ _`] >-
    (irule valueEncodingPropsTheory.mem_bytes_at_translated_window >>
     qexists `n` >> simp[Abbr `u`, Abbr `s1`,
       valueEncodingPropsTheory.mcopy_mem_bytes_at_same,
       venomStateTheory.update_var_def]) >>
  qx_gen_tac `byte_offset` >> strip_tac >>
  `i * type_memory_size tv + byte_offset < n` by decide_tac >>
  simp[pred_setTheory.IN_UNION, pred_setTheory.IN_DIFF,
    pred_setTheory.GSPECIFICATION] >>
  eq_tac >-
    (disch_then (qx_choose_then `copy_offset` strip_assume_tac) >> gvs[] >>
     `copy_offset = byte_offset + i * type_memory_size tv` by decide_tac >>
     metis_tac[arithmeticTheory.ADD_ASSOC, arithmeticTheory.ADD_COMM]) >>
  strip_tac >> qexists `i * type_memory_size tv + byte_offset` >>
  conj_tac >- decide_tac >>
  conj_tac >- decide_tac >>
  metis_tac[arithmeticTheory.ADD_ASSOC, arithmeticTheory.ADD_COMM]
QED
Resume typed_copy_origin_ptr_dynarray_fast_data_path[post]:
  conj_tac >-
    (rpt strip_tac >> first_x_assum irule >> simp[mem_agree_outside_def]) >>
  `!p. not_fresh_at a p ==> p <> bv` by
    (gvs[Abbr `bv`, not_fresh_at_def] >> metis_tac[DECIDE ``~(n < n)``]) >>
  conj_tac >- suspend "post_frame" >>
  simp[Abbr `u`, Abbr `s1`, venomExecSemanticsTheory.mcopy_def,
    venomStateTheory.write_memory_with_expansion_def, venomStateTheory.update_var_def] >>
  conj_tac >-
    (rpt strip_tac >> eq_tac >> strip_tac >> simp[] >>
     metis_tac[arithmeticTheory.LE_ADD, arithmeticTheory.LESS_MONO_ADD,
       arithmeticTheory.ADD_COMM]) >>
  rpt strip_tac >> simp[Abbr `g1`, op_taint_def, Abbr `t1`,
    finite_mapTheory.FLOOKUP_DRESTRICT, finite_mapTheory.FLOOKUP_UPDATE]
QED
Resume typed_copy_origin_ptr_dynarray_fast_data_path[ptr_mul]:
  simp[ptr_inst_ok_def, Abbr `i1`, venomInstTheory.mk_inst_def,
    access_ok_def, taint_ok_def,
    codegenRelTheory.source_memory_write_ranges_def,
    contextCodegenRelTheory.source_memory_read_ranges_def,
    venomExecSemanticsTheory.step_inst_non_invoke] >>
  asm_simp_tac bool_ss
    [venomExecSemanticsTheory.step_inst_base_opcode_eqs,
     venomInstTheory.instruction_accessors, venomInstTheory.instruction_accfupds,
     venomInstTheory.opcode_case_def, combinTheory.K_THM] >>
  simp[venomExecSemanticsTheory.exec_pure2_def,
    venomStateTheory.eval_operand_def, wordsTheory.word_mul_n2w,
    Abbr `s1`, venomStateTheory.update_var_def] >>
  gen_tac >> Cases_on `op = Var lv` >> simp[] >>
  Cases_on `op = Lit (n2w (type_memory_size tv))` >> simp[op_taint_def]
QED
Resume typed_copy_origin_ptr_dynarray_fast_data_path[ptr_copy]:
  qpat_x_assum `step_inst_base _ (_ with vs_inst_idx := _) = _` mp_tac >>
  simp[] >> strip_tac >> simp[] >>
  simp[ptr_inst_ok_def, Abbr `i2`, venomInstTheory.mk_inst_def,
    venomExecSemanticsTheory.step_inst_non_invoke] >>
  asm_simp_tac bool_ss
    [venomExecSemanticsTheory.step_inst_base_opcode_eqs,
     venomInstTheory.instruction_accessors, venomInstTheory.instruction_accfupds,
     venomInstTheory.opcode_case_def, combinTheory.K_THM] >>
  simp[Abbr `s1`, Abbr `u`, venomStateTheory.update_var_def,
    venomExecSemanticsTheory.mcopy_def, venomStateTheory.write_memory_with_expansion_def,
    venomStateTheory.eval_operand_def, venomStateTheory.lookup_var_def,
    finite_mapTheory.FLOOKUP_UPDATE, wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD] >>
  simp[access_ok_def, taint_ok_def,
    codegenRelTheory.source_memory_write_ranges_def,
    contextCodegenRelTheory.source_memory_read_ranges_def,
    codegenRelTheory.sized_source_write_range_def,
    venomStateTheory.eval_operand_def, venomStateTheory.lookup_var_def,
    finite_mapTheory.FLOOKUP_UPDATE, wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD] >>
  qpat_x_assum `lookup_var xs s = _` (mp_tac o REWRITE_RULE [venomStateTheory.lookup_var_def]) >>
  qpat_x_assum `lookup_var xd s = _` (mp_tac o REWRITE_RULE [venomStateTheory.lookup_var_def]) >>
  rpt strip_tac >> simp[wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD] >>
  qpat_x_assum `ptr_covers G tn xs s n` mp_tac >>
  qpat_x_assum `ptr_covers G tn xd s n` mp_tac >>
  simp[ptr_covers_def, venomStateTheory.lookup_var_def] >> rpt strip_tac >>
  simp[Abbr `g1`, Abbr `t1`, op_taint_def,
    finite_mapTheory.FLOOKUP_DRESTRICT, finite_mapTheory.FLOOKUP_UPDATE,
    memLocDefsTheory.mem_write_ops_def, memLocDefsTheory.mem_read_ops_def,
    venomInstTheory.mk_inst_def]
  >~ [`allocas_below_fmp (s with <|vs_vars := _; vs_inst_idx := _|>)`] >-
    (qpat_x_assum `ctx_has_dalloca ctx ==> allocas_below_fmp s` mp_tac >>
     simp[allocas_below_fmp_def] >> POP_ASSUM_LIST (K all_tac) >> metis_tac[])
  >~ [`allocas_from lo (s with <|vs_vars := _; vs_inst_idx := _|>)`] >-
    (qpat_x_assum `allocas_from lo s` mp_tac >> simp[allocas_from_def]) >>
  qpat_x_assum `!i mem. _ ==> val_in_memory _ _ _ _` kall_tac >>
  qpat_x_assum `!i. i < N ==> val_wf tv (f i)` kall_tac >>
  rpt (qpat_x_assum `_ (step_taint _ _ _ _) = _` kall_tac) >>
  rpt (qpat_x_assum `step_taint _ _ _ _ = _` kall_tac) >>
  rpt (qpat_x_assum `step_prov _ _ _ _ = _` kall_tac) >>
  rpt (qpat_x_assum `step_inst_base _ _ = _` kall_tac) >>
  gns[op_taint_def, memLocDefsTheory.mem_write_ops_def,
    memLocDefsTheory.mem_read_ops_def] >>
  gnvs[allocas_from_def]
  >- (Cases_on `op = Var xd` >> simp[] >>
      Cases_on `op = Var xs` >> simp[] >>
      Cases_on `op = Var bv` >> simp[] >> gvs[])
QED
Resume typed_copy_origin_ptr_dynarray_fast_data_path[post_frame]:
  `typed_copy_state_frame a (w2n dw) n s1
    (u with vs_inst_idx := LENGTH a.cs_current_insts + 2)` by
    (simp[Abbr `u`] >> irule typed_copy_mcopy_state_frame) >>
  pop_assum mp_tac >>
  simp[typed_copy_state_frame_def, Abbr `u`, Abbr `s1`,
    venomStateTheory.update_var_def, venomStateTheory.lookup_var_def,
    finite_mapTheory.FLOOKUP_UPDATE, venomStateTheory.venom_state_component_equality] >>
  metis_tac[]
QED
Finalise typed_copy_origin_ptr_dynarray_fast_data_path

Theorem typed_copy_origin_ptr_dynarray_entry:
  !cenv tenv ctx de cap sty dtv stv v.
    acyclic_struct_metadata cenv.ce_struct_fields /\
    sfields_tenv_consistent cenv.ce_struct_fields tenv /\
    (!name fields. FLOOKUP cenv.ce_struct_fields name = SOME fields ==>
      ALL_DISTINCT (MAP FST fields) /\
      EVERY (\(fname, fty, sz). !tv.
        evaluate_type tenv fty = SOME tv ==> sz = type_memory_size tv) fields) /\
    type_widens_to tenv sty (ArrayT de (Dynamic cap)) /\
    evaluate_type tenv sty = SOME stv /\
    evaluate_type tenv (ArrayT de (Dynamic cap)) = SOME dtv /\
    value_has_type stv v /\ value_has_type dtv v /\
    val_wf stv v /\ val_wf dtv v /\
    (!cd cs cdt cst cv.
      type_rank cenv.ce_struct_fields cd <
        type_rank cenv.ce_struct_fields (ArrayT de (Dynamic cap)) ==>
      type_widens_to tenv cs cd /\ evaluate_type tenv cs = SOME cst /\
      evaluate_type tenv cd = SOME cdt /\ value_has_type cst cv /\
      value_has_type cdt cv /\ val_wf cst cv /\ val_wf cdt cv ==>
      typed_copy_origin_ptr_entry retaint cenv ctx cd cs cdt cst cv) ==>
    typed_copy_origin_ptr_entry retaint cenv ctx (ArrayT de (Dynamic cap)) sty dtv stv v
Proof
  rpt gen_tac >> strip_tac >>
  drule_all typed_copy_array_source >> strip_tac >> gvs[] >>
  `?scap. sb = Dynamic scap /\ scap <= cap` by
    (drule typed_copy_array_widening >> strip_tac >> gvs[]) >> gvs[] >>
  gvs[vyperValueTheory.evaluate_type_def, AllCaseEqs()] >>
  rename1 `evaluate_type tenv se = SOME src_tv` >>
  rename1 `evaluate_type tenv de = SOME dst_tv` >>
  `type_widens_to tenv se de` by
    (qpat_x_assum `type_widens_to _ _ _` mp_tac >>
     simp[vyperTypeSystemTheory.type_widens_to_def,
          vyperTypeSystemTheory.arg_type_fits_def, vyperTypeSystemTheory.well_formed_type_def,
          vyperValueTheory.evaluate_type_def] >> metis_tac[]) >>
  Cases_on `v` >> gvs[vyperTypingTheory.value_has_type_def] >>
  rename1 `ArrayV av` >> Cases_on `av` >> gvs[vyperTypingTheory.value_has_type_def] >>
  `cap < dimword (:256)` by
    (qpat_x_assum `type_slot_size (ArrayTV dst_tv (Dynamic cap)) < _` mp_tac >>
     simp[vyperValueTheory.type_slot_size_def] >>
     `cap <= cap * type_slot_size dst_tv` by
       (Cases_on `type_slot_size dst_tv` >> gvs[arithmeticTheory.MULT_CLAUSES]) >> decide_tac) >>
  `type_memory_bytes cenv de = type_memory_size dst_tv /\
   type_memory_bytes cenv se = type_memory_size src_tv` by
    (conj_tac >> irule typed_copy_memory_size >>
     qexists_tac `tenv` >> simp[] >> metis_tac[]) >>
  `!i. i < LENGTH l ==> typed_copy_origin_ptr_entry retaint cenv ctx de se dst_tv src_tv (EL i l)` by
    (rpt strip_tac >> first_x_assum irule >>
     simp[Once typedCopyDomainTheory.type_rank_def] >>
     gvs[typed_copy_dynarray_wf, vyperTypingTheory.all_have_type_EVERY, listTheory.EVERY_EL]) >>
  qpat_x_assum `!cd cs cdt cst cv. _` kall_tac >>
  simp[typed_copy_origin_ptr_entry_def] >> rpt gen_tac >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  gnvs[valueEncodingTheory.type_memory_size_def] >>
  qpat_x_assum `compile_store_memory_typed _ _ _ _ _ _ = _` mp_tac >>
  simp[Once contextTheory.compile_store_memory_typed_def, is_word_type_def,
       is_bytestring_type_def] >> strip_tac >>
  qpat_x_assum `compile_copy_dynarray_typed _ _ _ _ _ _ _ = _` mp_tac >>
  simp[Once contextTheory.compile_store_memory_typed_def] >>
  simp[comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gnvs[]) >>
  rename1 `emit_op ADD [Var xd; Lit 32w] a6 = (dd,b)` >>
  rename1 `emit_op ADD [Var xs; Lit 32w] a5 = (sd,a6)` >> disch_tac >>
  rename1 `emit_op MLOAD [Var xs] sa = (length,loaded)` >>
  drule_all typed_copy_dyn_prefix_mono >> strip_tac >>
  `ci_mono b sb` by
    (qmatch_asmsub_abbrev_tac `suffix b = ((),sb)` >>
     `ci_mono b (SND (suffix b))` suffices_by gvs[] >>
     unabbrev_all_tac >> IF_CASES_TAC >>
     rpt (FIRST [irule exprLoweringPropsTheory.ci_mono_bind,
                 irule exprLoweringPropsTheory.ci_mono_ignore_bind] >>
          rpt conj_tac >> rpt gen_tac >> BETA_TAC) >>
     simp[exprLoweringPropsTheory.ci_mono_emit_op,
          exprLoweringPropsTheory.ci_mono_emit_inst,
          exprLoweringPropsTheory.ci_mono_new_block,
          exprLoweringPropsTheory.ci_mono_fresh_label,
          exprLoweringPropsTheory.ci_mono_fresh_var,
          exprLoweringPropsTheory.ci_mono_comp_return,
          cj 1 exprLoweringPropsTheory.ci_mono_typed_memory_family,
          contextTheory.compile_copy_memory_dynamic_def,
          exprLoweringPropsTheory.ci_mono_emit_void]) >>
  `cs_extends sa b /\ cs_extends b sb` by
    gnvs[exprLoweringPropsTheory.ci_mono_def] >>
  `fn_has_code sa b func /\ fn_has_code b sb func` by
    metis_tac[fragExecTheory.fn_has_code_split] >>
  `ci_mono sa loaded` by
    metis_tac[exprLoweringPropsTheory.ci_mono_emit_op, pairTheory.SND] >>
  `ci_mono loaded b` by
    metis_tac[exprLoweringPropsTheory.ci_mono_trans] >>
  `cs_extends sa loaded /\ cs_extends loaded b` by
    gnvs[exprLoweringPropsTheory.ci_mono_def] >>
  `fn_has_code sa loaded func /\ fn_has_code loaded b func` by
    metis_tac[fragExecTheory.fn_has_code_split] >>
  `?lv. length = Var lv` by
    metis_tac[emitHelperPropsTheory.emitted_insts_emit_op] >> gnvs[] >>
  `ptr_covers G tn xs s 32` by
    (qpat_x_assum `ptr_covers G tn xs s _` mp_tac >>
     simp[ptr_covers_def] >> rpt strip_tac >>
     goal_assum (drule_at Any) >> simp[]) >>
  `w2n sw + 32 < dimword (:256) /\ w2n sw + 32 <= s.vs_alloca_next` by
    decide_tac >>
  `!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
     mem_word_at (w2n sw) mem = n2w (LENGTH l)` by
    (rpt strip_tac >>
     qpat_x_assum `!mem. _ ==> val_in_memory _ _ _ _` drule >>
     simp[typed_copy_dynarray_representation]) >>
  drule_all typed_copy_origin_ptr_dyn_read_path >>
  disch_then (qspecl_then [`retaint`, `w2n dw`,`cap * type_memory_size dst_tv + 32`,
      `explicit`,`PG`]
    (qx_choose_then `s1` (qx_choose_then `G1`
      (qx_choose_then `tn1` strip_assume_tac)))) >>
  rename1 `emit_void ASSERT [ok] check3 = ((),check4)` >>
  `cs_extends loaded check4 /\ cs_extends check4 b` by
    gnvs[exprLoweringPropsTheory.ci_mono_def] >>
  `fn_has_code loaded check4 func /\ fn_has_code check4 b func` by
    metis_tac[fragExecTheory.fn_has_code_split] >>
  `not_fresh_at loaded lv` by
    metis_tac[typed_copy_emit_op_fresh] >>
  `allocas_from lo s1 /\ lo <= s1.vs_alloca_next` by
    (qpat_assum `typed_copy_state_frame sa _ _ s s1`
       (mp_tac o REWRITE_RULE [typed_copy_state_frame_def]) >>
     disch_then (mp_tac o AP_TERM ``\q:venom_state. q.vs_allocas`` o CONJUNCT1) >>
     simp[] >> disch_tac >> gvs[allocas_from_def] >> metis_tac[]) >>
  `(ctx_has_dalloca ctx ==> allocas_below_fmp s1)` by
    metis_tac[typed_copy_state_frame_allocas_below_fmp] >>
  `LENGTH l <= cap` by decide_tac >>
  drule_all typed_copy_origin_ptr_dyn_check_path >>
  disch_then (qspecl_then [`retaint`, `w2n dw`,`cap * type_memory_size dst_tv + 32`,
      `explicit`,`PG`]
    (qx_choose_then `s2` (qx_choose_then `G2`
      (qx_choose_then `tn2` strip_assume_tac)))) >>
  `not_fresh_at check4 xs /\ not_fresh_at check4 xd` by
    metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh] >>
  `lookup_var xs s2 = SOME sw /\ lookup_var xd s2 = SOME dw` by
    metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh] >>
  `ptr_covers G2 tn2 xs s2 (scap * type_memory_size src_tv + 32) /\
   ptr_covers G2 tn2 xd s2 (cap * type_memory_size dst_tv + 32)` by
    metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh] >>
  `?sdv ddv. sd = Var sdv /\ dd = Var ddv` by
    metis_tac[emitHelperPropsTheory.emitted_insts_emit_op] >> gnvs[] >>
  `allocas_from lo s2 /\ lo <= s2.vs_alloca_next` by
    (qpat_assum `typed_copy_state_frame loaded _ _ s1 s2`
       (mp_tac o REWRITE_RULE [typed_copy_state_frame_def]) >>
     disch_then (mp_tac o AP_TERM ``\q:venom_state. q.vs_allocas`` o CONJUNCT1) >>
     simp[] >> disch_tac >> gvs[allocas_from_def] >> metis_tac[]) >>
  `w2n sw + (scap * type_memory_size src_tv + 32) <= s2.vs_alloca_next` by
    metis_tac[] >>
  `copy_range_below_frontiers ctx s (w2n dw) (cap * type_memory_size dst_tv + 32)` by
    fs[valueEncodingTheory.type_memory_size_def, arithmeticTheory.ADD_COMM] >>
  `copy_range_below_frontiers ctx s2 (w2n dw) (cap * type_memory_size dst_tv + 32)` by
    (qpat_assum `typed_copy_state_frame loaded _ _ s1 s2`
       (mp_then Any (fn th => rewrite_tac[th]) copy_range_below_frontiers_frame) >>
     qpat_assum `typed_copy_state_frame sa _ _ s s1`
       (mp_then Any (fn th => rewrite_tac[th]) copy_range_below_frontiers_frame) >>
     simp[]) >>
  `32 <= scap * type_memory_size src_tv + 32 /\
   32 <= cap * type_memory_size dst_tv + 32` by decide_tac >>
  `FLOOKUP G2 lv = NONE /\ op_taint tn2 (Var lv) = {}` by
    metis_tac[] >>
  `(ctx_has_dalloca ctx ==> allocas_below_fmp s2)` by
    metis_tac[typed_copy_state_frame_allocas_below_fmp] >>
  drule_all typed_copy_origin_ptr_dyn_data_path >>
  disch_then ((qx_choose_then `s3` (qx_choose_then `G3`
      (qx_choose_then `tn3` strip_assume_tac))) o SPEC_ALL) >>
  `!mem. mem_agree_outside tn3.t_mem s3.vs_memory mem ==>
    val_in_memory (ArrayTV src_tv (Dynamic scap)) (ArrayV (DynArrayV l)) (w2n sw) mem` by
    (rpt strip_tac >>
     irule robustCopyTransportPtrTheory.robust_val_in_memory_exterior_frame >>
     conj_tac >- simp[] >>
     qexistsl_tac [`s2.vs_memory`,`s3.vs_memory`,`tn2.t_mem`,`tn3.t_mem`,
       `{i | w2n dw <= i /\ i < w2n dw+32}`] >>
     conj_tac >- metis_tac[] >>
     conj_tac >- (simp[] >> metis_tac[]) >>
     conj_tac >-
       (qpat_assum `typed_copy_state_frame check4 _ _ s2 s3`
          (strip_assume_tac o REWRITE_RULE
            [typed_copy_state_frame_def, typed_copy_frame_def]) >>
        simp[] >> rpt strip_tac >> simp[]) >>
     conj_tac >-
       (simp[loweringPostsTheory.val_footprint_def,
             valueEncodingTheory.type_memory_size_def] >> decide_tac) >>
     simp[]) >>
  `w2n (sw + 32w) = w2n sw + 32 /\
   w2n (dw + 32w) = w2n dw + 32` by
    (simp[wordsTheory.word_add_def, wordsTheory.w2n_n2w,
          arithmeticTheory.LESS_MOD]) >>
  `LENGTH l < dimword (:256)` by decide_tac >>
  `!i. i < LENGTH l ==> val_wf src_tv (EL i l) /\ val_wf dst_tv (EL i l)` by
    (qpat_assum `val_wf (ArrayTV src_tv (Dynamic scap)) _` mp_tac >>
     qpat_assum `val_wf (ArrayTV dst_tv (Dynamic cap)) _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[typed_copy_dynarray_wf]) >>
  `!i mem. i < LENGTH l /\ mem_agree_outside tn3.t_mem s3.vs_memory mem ==>
     val_in_memory src_tv (EL i l)
       (w2n (sw + 32w) + i * type_memory_size src_tv) mem` by
    (rpt strip_tac >>
     qpat_assum `!mem. mem_agree_outside tn3.t_mem _ _ ==> val_in_memory _ _ _ _`
       (mp_tac o REWRITE_RULE [typed_copy_dynarray_representation]) >>
     simp[]) >>
  `LENGTH l * type_memory_size src_tv <= scap * type_memory_size src_tv /\
   LENGTH l * type_memory_size dst_tv <= cap * type_memory_size dst_tv` by simp[] >>
  `lookup_var sdv s3 = SOME (sw + 32w) /\
   lookup_var ddv s3 = SOME (dw + 32w)` by
    (qpat_assum `eval_operand (Var sdv) s3 = _` mp_tac >>
     qpat_assum `eval_operand (Var ddv) s3 = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[venomStateTheory.eval_operand_def]) >>
  `w2n (sw + 32w) + LENGTH l * type_memory_size src_tv < dimword (:256) /\
   w2n (dw + 32w) + LENGTH l * type_memory_size dst_tv < dimword (:256) /\
   w2n (sw + 32w) + LENGTH l * type_memory_size src_tv <= s3.vs_alloca_next /\
   (w2n (sw + 32w) + LENGTH l * type_memory_size src_tv <= w2n (dw + 32w) \/
    w2n (dw + 32w) + LENGTH l * type_memory_size dst_tv <= w2n (sw + 32w))` by
    (simp[] >> decide_tac) >>
  `copy_range_below_frontiers ctx s3 (w2n dw) (cap * type_memory_size dst_tv + 32)` by
    metis_tac[copy_range_below_frontiers_frame] >>
  `copy_range_below_frontiers ctx s3 (w2n (dw + 32w))
     (LENGTH l * type_memory_size dst_tv)` by
    (qpat_assum `copy_range_below_frontiers ctx s3 (w2n dw) _`
       (mp_then Any match_mp_tac copy_range_below_frontiers_subinterval) >>
     simp[] >> decide_tac) >>
  `ptr_covers G3 tn3 sdv s3 (LENGTH l * type_memory_size src_tv) /\
   ptr_covers G3 tn3 ddv s3 (LENGTH l * type_memory_size dst_tv)` by
    (conj_tac
     >- (qpat_assum `ptr_covers G3 tn3 sdv s3 _`
           (strip_assume_tac o REWRITE_RULE [ptr_covers_def]) >>
         simp[ptr_covers_def] >> rpt (goal_assum (drule_at Any)) >>
         simp[] >> decide_tac) >>
     qpat_assum `ptr_covers G3 tn3 ddv s3 _`
       (strip_assume_tac o REWRITE_RULE [ptr_covers_def]) >>
     simp[ptr_covers_def] >> rpt (goal_assum (drule_at Any)) >>
     simp[] >> decide_tac) >>
  `allocas_from lo s3 /\ lo <= s3.vs_alloca_next` by
    (qpat_assum `typed_copy_state_frame check4 _ _ s2 s3`
       (mp_tac o REWRITE_RULE [typed_copy_state_frame_def]) >>
     disch_then (mp_tac o AP_TERM ``\q:venom_state. q.vs_allocas`` o CONJUNCT1) >>
     simp[] >> disch_tac >> gvs[allocas_from_def] >> metis_tac[]) >>
  `(ctx_has_dalloca ctx ==> allocas_below_fmp s3)` by
    metis_tac[typed_copy_state_frame_allocas_below_fmp] >>
  `?t Gf tnf.
    gas_origin_ptr_path retaint
      (<|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>,
       lo,explicit,ctx,func,PG) (s3,G3,tn3) [] (OK t,Gf,tnf) /\
    (!i. i < LENGTH l ==> val_in_memory dst_tv (EL i l)
      (w2n (dw + 32w) + i * type_memory_size dst_tv) t.vs_memory) /\
    typed_copy_state_frame b (w2n (dw + 32w)) (LENGTH l * type_memory_size dst_tv) s3 t /\
    ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
    t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    tnf.t_imm = tn3.t_imm /\ tnf.t_stor = tn3.t_stor /\ tnf.t_trans = tn3.t_trans /\
    (!i. ~(w2n (dw + 32w) <= i /\
           i < w2n (dw + 32w) + LENGTH l * type_memory_size dst_tv) ==>
       (i IN tnf.t_mem <=> i IN tn3.t_mem)) /\
    (!i mem. i < LENGTH l /\ mem_agree_outside tnf.t_mem t.vs_memory mem ==>
       val_in_memory dst_tv (EL i l)
         (w2n (dw + 32w) + i * type_memory_size dst_tv) mem) /\
    (!p. not_fresh_at b p ==>
       FLOOKUP Gf p = FLOOKUP G3 p /\ op_taint tnf (Var p) = op_taint tn3 (Var p))` by
    (Cases_on `type_memory_size dst_tv = type_memory_size src_tv /\ de = se`
     >- suspend "fast_suffix" >> suspend "slow_suffix") >>
  suspend "reconstruction"
QED

Resume typed_copy_origin_ptr_dynarray_entry[fast_suffix]:
  markerLib.RESUME_TAC >>
  rpt (qpat_x_assum `!mem. mem_agree_outside _ _ _ ==> _` kall_tac) >>
  rpt (qpat_x_assum `gas_origin_ptr_path retaint _ _ _ _` kall_tac) >>
  rpt (qpat_x_assum `typed_copy_state_frame _ _ _ _ _` kall_tac) >>
  rpt (qpat_x_assum `ci_mono _ _` kall_tac) >>
  rpt (qpat_x_assum `cs_extends _ _` kall_tac) >>
  rpt (qpat_x_assum `emit_op _ _ _ = _` kall_tac) >>
  rpt (qpat_x_assum `emit_void _ _ _ = _` kall_tac) >>
  `dst_tv = src_tv` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `dst_tv = src_tv` SUBST_ALL_TAC >>
  qpat_x_assum `type_memory_size src_tv = type_memory_size src_tv /\ de = se`
    (strip_assume_tac o REWRITE_RULE []) >>
  qpat_x_assum `de = se` SUBST_ALL_TAC >>
  qpat_x_assum `(if _ then _ else _) b = _` mp_tac >>
  simp[comp_bind_def, comp_ignore_bind_def] >>
  pairarg_tac >> gvs[] >> strip_tac >>
  simp[AC arithmeticTheory.ADD_ASSOC arithmeticTheory.ADD_COMM] >>
  `tn3.t_imm = tn.t_imm /\ tn3.t_stor = tn.t_stor /\ tn3.t_trans = tn.t_trans` by
    metis_tac[] >>
  qpat_assum `w2n (sw + 32w) = _` (fn sh =>
    qpat_assum `w2n (dw + 32w) = _` (fn dh =>
    qpat_assum `tn3.t_imm = _` (fn ih =>
    qpat_assum `tn3.t_stor = _` (fn sth =>
    qpat_assum `tn3.t_trans = _` (fn trh =>
      irule (SIMP_RULE (srw_ss()) [sh,dh,ih,sth,trh,
          AC arithmeticTheory.ADD_ASSOC arithmeticTheory.ADD_COMM]
        (Q.INST [`f` |-> `\i. EL i l`, `sw` |-> `sw + 32w`, `dw` |-> `dw + 32w`,
                 `tn` |-> `tn3`]
          (SPEC_ALL typed_copy_origin_ptr_dynarray_fast_data_path)))))))) >>
  simp[] >>
  rpt (goal_assum (drule_at Any)) >>
  simp[]
QED

Resume typed_copy_origin_ptr_dynarray_entry[slow_suffix]:
  markerLib.RESUME_TAC >>
  rpt (qpat_x_assum `!mem. mem_agree_outside _ _ _ ==> _` kall_tac) >>
  rpt (qpat_x_assum `gas_origin_ptr_path retaint _ _ _ _` kall_tac) >>
  rpt (qpat_x_assum `typed_copy_state_frame _ _ _ _ _` kall_tac) >>
  rpt (qpat_x_assum `ci_mono _ _` kall_tac) >>
  rpt (qpat_x_assum `cs_extends _ _` kall_tac) >>
  rpt (qpat_x_assum `emit_op _ _ _ = _` kall_tac) >>
  rpt (qpat_x_assum `emit_void _ _ _ = _` kall_tac) >>
  qpat_x_assum `(if _ then _ else _) b = _` mp_tac >>
  simp[comp_bind_def, comp_ignore_bind_def] >>
  pairarg_tac >> gvs[] >>
  pairarg_tac >> gvs[] >>
  pairarg_tac >> gvs[] >>
  pairarg_tac >> gvs[] >>
  pairarg_tac >> gvs[] >>
  pairarg_tac >> gvs[] >>
  pairarg_tac >> gvs[] >>
  pairarg_tac >> gvs[] >>
  pairarg_tac >> gvs[] >>
  pairarg_tac >> gvs[] >>
  pairarg_tac >> gvs[] >>
  pairarg_tac >> gvs[] >>
  pairarg_tac >> gvs[] >>
  pairarg_tac >> gvs[] >>
  pairarg_tac >> gvs[] >>
  pairarg_tac >> gvs[] >>
  pairarg_tac >> gvs[] >>
  pairarg_tac >> gvs[] >>
  pairarg_tac >> gvs[] >>
  pairarg_tac >> gvs[] >>
  strip_tac >>
  simp[AC arithmeticTheory.ADD_ASSOC arithmeticTheory.ADD_COMM] >>
  `tn3.t_imm = tn.t_imm /\ tn3.t_stor = tn.t_stor /\ tn3.t_trans = tn.t_trans` by
    metis_tac[] >>
  qpat_assum `w2n (sw + 32w) = _` (fn sh =>
    qpat_assum `w2n (dw + 32w) = _` (fn dh =>
    qpat_assum `tn3.t_imm = _` (fn ih =>
    qpat_assum `tn3.t_stor = _` (fn sth =>
    qpat_assum `tn3.t_trans = _` (fn trh =>
      irule (SIMP_RULE (srw_ss()) [sh,dh,ih,sth,trh,
          AC arithmeticTheory.ADD_ASSOC arithmeticTheory.ADD_COMM]
        (Q.INST [`f` |-> `\i. EL i l`, `sw` |-> `sw + 32w`, `dw` |-> `dw + 32w`,
                 `tn` |-> `tn3`]
          (SPEC_ALL typed_copy_origin_ptr_dynarray_slow_data_path)))))))) >>
  qpat_assum `compile_store_memory_typed cenv dst_elem de src_elem se _ = _`
    (irule_at (Pat `compile_store_memory_typed _ _ _ _ _ _ = _`)) >>
  qpat_assum `emit_op LT [Var counter; Var lv] _ = _`
    (irule_at (Pat `emit_op LT _ _ = _`)) >>
  qpat_assum `emit_op ADD [Var sdv; src_off] _ = _`
    (irule_at (Pat `emit_op ADD [Var _; _] _ = _`)) >>
  qpat_assum `emit_op MUL [Var counter; Lit (n2w (type_memory_size src_tv))] _ = _`
    (irule_at (Pat `emit_op MUL _ _ = _`)) >>
  simp[comp_return_def] >> rpt (goal_assum (drule_at Any)) >>
  gvs[comp_return_def]
QED

Resume typed_copy_origin_ptr_dynarray_entry[reconstruction]:
  markerLib.RESUME_TAC >> (
  `mem_bytes_at (w2n dw) 32 t.vs_memory =
   mem_bytes_at (w2n dw) 32 s3.vs_memory` by
    (qpat_assum `typed_copy_state_frame b _ _ s3 t`
       (strip_assume_tac o REWRITE_RULE
         [typed_copy_state_frame_def, typed_copy_frame_def]) >>
     first_x_assum irule >> simp[] >> decide_tac) >>
  `!i. i < 32 ==> (w2n dw + i IN tnf.t_mem <=> w2n dw + i IN tn3.t_mem)` by
    (rpt strip_tac >> first_x_assum irule >> simp[] >> decide_tac) >>
  `!mem. mem_agree_outside tnf.t_mem t.vs_memory mem ==>
     mem_word_at (w2n dw) mem = n2w (LENGTH l)` by
    (rpt strip_tac >>
     drule_all robustCopyTransportPtrTheory.copied_window_agree_witness >>
     disch_then (qx_choose_then `mix` strip_assume_tac) >>
     `mem_word_at (w2n dw) mix = n2w (LENGTH l)` by metis_tac[] >>
     gvs[valueEncodingDefsTheory.mem_word_at_def,
         GSYM valueEncodingDefsTheory.mem_bytes_at_def]) >>
  `!mem. mem_agree_outside tnf.t_mem t.vs_memory mem ==>
    val_in_memory (ArrayTV dst_tv (Dynamic cap)) (ArrayV (DynArrayV l)) (w2n dw) mem` by
    (rpt strip_tac >> simp[typed_copy_dynarray_representation] >>
     rpt strip_tac >>
     qpat_assum `!i mem. _ /\ mem_agree_outside tnf.t_mem _ _ ==> _`
       (mp_tac o Q.SPECL [`i`,`mem`]) >>
     qpat_assum `w2n (dw + 32w) = _` (fn th => pure_rewrite_tac [th]) >>
     simp[AC arithmeticTheory.ADD_ASSOC arithmeticTheory.ADD_COMM]) >>
  qexistsl_tac [`t`,`Gf`,`tnf`] >>
  conj_tac >-
    (qpat_assum `gas_origin_ptr_path retaint _ (s,G,tn) [] _` mp_tac >>
     qpat_assum `gas_origin_ptr_path retaint _ (s1,G1,tn1) [] _` mp_tac >>
     qpat_assum `gas_origin_ptr_path retaint _ (s2,G2,tn2) [] _` mp_tac >>
     qpat_assum `gas_origin_ptr_path retaint _ (s3,G3,tn3) [] _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     metis_tac[gas_origin_ptr_path_append, listTheory.APPEND]) >>
  conj_tac >- (first_x_assum irule >> simp[mem_agree_outside_def]) >>
  conj_tac >-
    (`typed_copy_state_frame sa (w2n dw) (cap * type_memory_size dst_tv + 32) s1 s2` by
       metis_tac[typed_copy_state_frame_mono] >>
     `typed_copy_state_frame sa (w2n dw) (cap * type_memory_size dst_tv + 32) s2 s3` by
       (irule typed_copy_state_frame_subinterval >>
        qexistsl_tac [`w2n dw`,`32`] >> simp[] >>
        metis_tac[typed_copy_state_frame_mono]) >>
     `typed_copy_state_frame sa (w2n dw) (cap * type_memory_size dst_tv + 32) s3 t` by
       (irule typed_copy_state_frame_subinterval >>
        qexistsl_tac [`w2n (dw + 32w)`,`LENGTH l * type_memory_size dst_tv`] >>
        simp[] >>
        qpat_assum `typed_copy_state_frame b _ _ s3 t` mp_tac >>
        qpat_assum `w2n (dw + 32w) = _` (fn th => pure_rewrite_tac[th]) >>
        metis_tac[typed_copy_state_frame_mono]) >>
     metis_tac[typed_copy_state_frame_trans]) >>
  simp[] >> rpt strip_tac >>
  `not_fresh_at loaded p /\ not_fresh_at check4 p /\ not_fresh_at b p` by
    metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh] >>
  metis_tac[])
QED

Finalise typed_copy_origin_ptr_dynarray_entry
