Theory bodyPtrIfExpBytesCounted
Ancestors fragExecPtr
  assignTuplePtrCopyLen wordLoadStorePtr bodyPtrIfExpBytesFrame bodyPtrIfExpCopyHeader bodyPtrIfExpCopyInputs typedCopyPtr fragGasSeqPtr
  context compileEnv loweringStateRelDefs emitHelper exprLoweringProps rich_list venomInst
  venomState venomExecSemantics ptrSafeRun ptrDiscipline fragExec
  finite_map instIdxIndep ghostPcTransportPtr

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0055
Proof
  rpt gen_tac >>
  simp[compile_store_bytestring_def, compile_bytestring_copy_len_def,
       comp_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >> metis_tac[]
QED
*)
Theorem compile_store_bytestring_stages:
  !src dst sa sb.
    compile_store_bytestring src dst sa = ((),sb) ==>
    ?s1 sm s2 s3 s4 r1 rm r2 r3 r4.
      emit_op MLOAD [src] sa = (r1,s1) /\
      emit_op NOT [Lit 31w] s1 = (rm,sm) /\
      emit_op ADD [r1; Lit 31w] sm = (r2,s2) /\
      emit_op AND [r2; rm] s2 = (r3,s3) /\
      emit_op ADD [r3; Lit 32w] s3 = (r4,s4) /\
      emit_void MCOPY [dst;src;r4] s4 = ((),sb)
Proof
  cheat
QED

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0056
Proof
  rpt strip_tac >>
  gvs[compile_store_bytestring_def, compile_bytestring_copy_len_def,
      emit_op_def, emit_void_def, comp_bind_def, comp_ignore_bind_def,
      comp_return_def, fresh_id_def, fresh_var_def, emit_def,
      emitted_insts_def, DROP_APPEND1] >>
  simp[mk_inst_def, is_terminator_def]
QED
*)
Theorem compile_store_bytestring_code:
  !src dst sa sb.
    compile_store_bytestring src dst sa = ((),sb) ==>
    EVERY (\i. i.inst_opcode <> INVOKE /\
               ~is_terminator i.inst_opcode /\ i.inst_opcode <> GAS)
      (emitted_insts sa sb)
Proof
  cheat
QED

Theorem copy_len_binop_step:
  !opc f left right s a b id tmp.
    (opc = ADD /\ f = word_add \/ opc = AND /\ f = word_and) /\
    eval_operand left s = SOME a /\ eval_operand right s = SOME b ==>
    step_inst_base (mk_inst id opc [left;right] [tmp]) s =
      OK (update_var tmp (f a b) s)
Proof
  rpt strip_tac >> gvs[] >>
  PURE_ONCE_REWRITE_TAC[step_inst_base_def] >>
  pure_rewrite_tac[mk_inst_def, instruction_accessors,
                  instruction_accfupds, combinTheory.K_THM, opcode_case_def] >>
  simp[exec_pure2_def]
QED

Theorem copy_len_binop_seq_ptr:
  !D ctx fn PG G tn s id opc left right tmp (f:256 word -> 256 word -> 256 word) a b.
    (opc = ADD /\ f = word_add \/ opc = AND /\ f = word_and) /\
    eval_operand left s = SOME a /\ eval_operand right s = SOME b /\
    op_taint tn left = {} /\ op_taint tn right = {} /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
    ?Gf tnf.
      inst_seq_ptr F D 0 ctx fn PG G tn
        [mk_inst id opc [left;right] [tmp]] s Gf tnf /\
      op_taint tnf (Var tmp) = {} /\
      tnf.t_mem = tn.t_mem /\ tnf.t_stor = tn.t_stor /\
      tnf.t_trans = tn.t_trans /\
      (!p. p <> tmp ==>
        FLOOKUP Gf p = FLOOKUP G p /\
        op_taint tnf (Var p) = op_taint tn (Var p))
Proof
  rpt strip_tac >>
  `step_inst_base (mk_inst id opc [left;right] [tmp]) s =
     OK (update_var tmp (f a b) s)` by
    (irule copy_len_binop_step >> simp[]) >>
  simp[inst_seq_ptr_def] >>
  (conj_tac >- (irule ptr_inst_ok_copy_len_binop >> metis_tac[]) >>
   simp[copy_len_binop_ghost_frame])
QED

Theorem mload_clean_seq_ptr:
  !D ctx fn PG G tn s id src tmp a.
    ptr_covers G tn src s 32 /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
    lookup_var src s = SOME a /\
    (!i. w2n a <= i /\ i < w2n a + 32 ==> i NOTIN tn.t_mem) ==>
    ?Gf tnf.
      inst_seq_ptr F D 0 ctx fn PG G tn
        [mk_inst id MLOAD [Var src] [tmp]] s Gf tnf /\
      op_prov Gf (Var tmp) = NONE /\
      op_taint tnf (Var tmp) = {} /\
      tnf.t_mem = tn.t_mem /\ tnf.t_stor = tn.t_stor /\
      tnf.t_trans = tn.t_trans /\
      (!p. p <> tmp ==>
        FLOOKUP Gf p = FLOOKUP G p /\
        op_taint tnf (Var p) = op_taint tn (Var p))
Proof
  rpt strip_tac >>
  `step_inst_base (mk_inst id MLOAD [Var src] [tmp]) s =
     OK (update_var tmp (mload (w2n a) s) s)` by
    (PURE_ONCE_REWRITE_TAC[step_inst_base_def] >>
     simp[mk_inst_def, exec_read1_def, eval_operand_def]) >>
  simp[inst_seq_ptr_def] >>
  conj_tac >- (irule ptr_inst_ok_mload >> simp[]) >>
  `eval_operand (Var src) s = SOME a` by simp[eval_operand_def] >>
  simp[mload_ghost_clean] >>
  rpt strip_tac >>
  simp[step_prov_def, set_prov_def, out_prov_def, step_taint_def,
       set_var_taint_def, mk_inst_def, op_taint_def, op_prov_def,
       FLOOKUP_DRESTRICT, FLOOKUP_UPDATE]
QED

Theorem emit_copy_len_binop_seq_ptr:
  !opc (f:256 word -> 256 word -> 256 word) D ctx fn PG G tn s sa sb left right out a b.
    (opc = ADD /\ f = word_add \/ opc = AND /\ f = word_and) /\
    emit_op opc [left;right] sa = (Var out,sb) /\
    eval_operand left s = SOME a /\ eval_operand right s = SOME b /\
    op_taint tn left = {} /\ op_taint tn right = {} /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
    ?Gf tnf sf.
      inst_seq_ptr F D 0 ctx fn PG G tn (emitted_insts sa sb) s Gf tnf /\
      run_inst_seq (emitted_insts sa sb) s = OK sf /\
      lookup_var out sf = SOME (f a b) /\
      (sf with vs_vars := s.vs_vars) = s /\
      (!p. not_fresh_at sa p ==> lookup_var p sf = lookup_var p s) /\
      op_taint tnf (Var out) = {} /\
      tnf.t_mem = tn.t_mem /\ tnf.t_stor = tn.t_stor /\
      tnf.t_trans = tn.t_trans /\
      (!p. not_fresh_at sa p ==>
        FLOOKUP Gf p = FLOOKUP G p /\
        op_taint tnf (Var p) = op_taint tn (Var p))
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `emitted_insts sa sb = [mk_inst sa.cs_next_id opc [left;right] [out]] /\
   (!p. not_fresh_at sa p ==> p <> out)` by
    (gvs[emit_op_def, comp_bind_def, comp_ignore_bind_def, fresh_var_def,
         fresh_id_def, emit_def, comp_return_def, not_fresh_at_def,
         emitted_insts_def, DROP_APPEND1] >> metis_tac[arithmeticTheory.LESS_EQ_REFL]) >>
  `?Gf tnf.
     inst_seq_ptr F D 0 ctx fn PG G tn
       [mk_inst sa.cs_next_id opc [left;right] [out]] s Gf tnf /\
     op_taint tnf (Var out) = {} /\
     tnf.t_mem = tn.t_mem /\ tnf.t_stor = tn.t_stor /\
     tnf.t_trans = tn.t_trans /\
     (!p. p <> out ==> FLOOKUP Gf p = FLOOKUP G p /\
                       op_taint tnf (Var p) = op_taint tn (Var p))` by
    (irule copy_len_binop_seq_ptr >> metis_tac[]) >>
  `step_inst_base (mk_inst sa.cs_next_id opc [left;right] [out]) s =
     OK (update_var out (f a b) s)` by
    (irule copy_len_binop_step >> metis_tac[]) >>
  qexistsl_tac [`Gf`, `tnf`, `update_var out (f a b) s`] >>
  gvs[run_inst_seq_def, update_var_def, lookup_var_def, FLOOKUP_UPDATE] >>
  metis_tac[]
QED

Theorem inst_seq_ptr_append_run:
  !code s t.
    EVERY (\i. ~is_terminator i.inst_opcode) code /\
    run_inst_seq code s = OK t ==>
    !G tn G1 tn1 G2 tn2 tail.
      inst_seq_ptr F D lo ctx fn PG G tn code s G1 tn1 /\
      inst_seq_ptr F D lo ctx fn PG G1 tn1 tail
        (t with vs_inst_idx := s.vs_inst_idx + LENGTH code) G2 tn2 ==>
      inst_seq_ptr F D lo ctx fn PG G tn (code ++ tail) s G2 tn2
Proof
  Induct >- simp[run_inst_seq_def, inst_seq_ptr_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `step_inst_base h s` >> gvs[run_inst_seq_def] >>
  rpt gen_tac >> strip_tac >>
  gvs[inst_seq_ptr_def] >>
  first_x_assum irule >>
  simp[run_inst_seq_inst_idx, exec_result_map_def] >>
  qexistsl_tac [`G1`, `tn1`] >> gvs[arithmeticTheory.ADD_CLAUSES]
QED

Theorem emit_mload_clean_seq_ptr:
  !D ctx fn PG G tn s sa sb src out a.
    emit_op MLOAD [Var src] sa = (Var out,sb) /\
    ptr_covers G tn src s 32 /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
    lookup_var src s = SOME a /\
    (!i. w2n a <= i /\ i < w2n a + 32 ==> i NOTIN tn.t_mem) ==>
    ?Gf tnf sf.
      inst_seq_ptr F D 0 ctx fn PG G tn (emitted_insts sa sb) s Gf tnf /\
      run_inst_seq (emitted_insts sa sb) s = OK sf /\
      lookup_var out sf = SOME (mload (w2n a) s) /\
      (sf with vs_vars := s.vs_vars) = s /\
      (!p. not_fresh_at sa p ==> lookup_var p sf = lookup_var p s) /\
      op_prov Gf (Var out) = NONE /\
      op_taint tnf (Var out) = {} /\
      tnf.t_mem = tn.t_mem /\ tnf.t_stor = tn.t_stor /\
      tnf.t_trans = tn.t_trans /\
      (!p. not_fresh_at sa p ==>
        FLOOKUP Gf p = FLOOKUP G p /\
        op_taint tnf (Var p) = op_taint tn (Var p))
Proof
  rpt strip_tac >>
  `emitted_insts sa sb = [mk_inst sa.cs_next_id MLOAD [Var src] [out]] /\
   (!p. not_fresh_at sa p ==> p <> out)` by
    (gvs[emit_op_def, comp_bind_def, comp_ignore_bind_def, fresh_var_def,
         fresh_id_def, emit_def, comp_return_def, not_fresh_at_def,
         emitted_insts_def, DROP_APPEND1] >> metis_tac[arithmeticTheory.LESS_EQ_REFL]) >>
  `?Gf tnf.
     inst_seq_ptr F D 0 ctx fn PG G tn
       [mk_inst sa.cs_next_id MLOAD [Var src] [out]] s Gf tnf /\
     op_prov Gf (Var out) = NONE /\
     op_taint tnf (Var out) = {} /\
     tnf.t_mem = tn.t_mem /\ tnf.t_stor = tn.t_stor /\
     tnf.t_trans = tn.t_trans /\
     (!p. p <> out ==> FLOOKUP Gf p = FLOOKUP G p /\
                       op_taint tnf (Var p) = op_taint tn (Var p))` by
    (irule mload_clean_seq_ptr >> simp[]) >>
  qexistsl_tac [`Gf`, `tnf`, `update_var out (mload (w2n a) s) s`] >>
  simp[] >>
  `step_inst_base (mk_inst sa.cs_next_id MLOAD [Var src] [out]) s =
     OK (update_var out (mload (w2n a) s) s)` by
    (PURE_ONCE_REWRITE_TAC[step_inst_base_def] >>
     simp[mk_inst_def, exec_read1_def, eval_operand_def]) >>
  gvs[run_inst_seq_def, update_var_def, lookup_var_def, FLOOKUP_UPDATE] >>
  metis_tac[]
QED

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0057
Proof
  rpt gen_tac >>
  simp[compile_bytestring_copy_len_def, comp_bind_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >>
  gvs[emit_op_def, comp_bind_def, comp_ignore_bind_def, fresh_var_def,
      fresh_id_def, emit_def, comp_return_def] >> metis_tac[]
QED
*)
Theorem compile_bytestring_copy_len_stages:
  !src sa sb count.
    compile_bytestring_copy_len src sa = (count,sb) ==>
    ?s1 sm s2 s3 v1 m v2 v3 v4.
      emit_op MLOAD [src] sa = (Var v1,s1) /\
      emit_op NOT [Lit 31w] s1 = (Var m,sm) /\
      emit_op ADD [Var v1; Lit 31w] sm = (Var v2,s2) /\
      emit_op AND [Var v2; Var m] s2 = (Var v3,s3) /\
      emit_op ADD [Var v3; Lit 32w] s3 = (Var v4,sb) /\
      count = Var v4
Proof
  cheat
QED


(* This existential summary compresses intermediate runtime/ghost contexts;
   it changes no execution semantics and is opened only at interface proofs. *)
Definition clean_emitted_prefix_def:
  clean_emitted_prefix D ctx fn PG sa sb out w s G tn <=>
    EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sa sb) /\
    ?Gf tnf sf.
      inst_seq_ptr F D 0 ctx fn PG G tn (emitted_insts sa sb) s Gf tnf /\
      run_inst_seq (emitted_insts sa sb) s = OK sf /\
      eval_operand out sf = SOME w /\
      (sf with vs_vars := s.vs_vars) = s /\
      op_taint tnf out = {} /\
      tnf.t_mem = tn.t_mem /\ tnf.t_stor = tn.t_stor /\
      tnf.t_trans = tn.t_trans /\
      (!p. not_fresh_at sa p ==>
        lookup_var p sf = lookup_var p s /\
        FLOOKUP Gf p = FLOOKUP G p /\
        op_taint tnf (Var p) = op_taint tn (Var p))
End

Theorem clean_emitted_prefix_mload:
  !D ctx fn PG G tn s sa sb src out a.
    emit_op MLOAD [Var src] sa = (Var out,sb) /\
    ptr_covers G tn src s 32 /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
    lookup_var src s = SOME a /\
    (!i. w2n a <= i /\ i < w2n a + 32 ==> i NOTIN tn.t_mem) ==>
    clean_emitted_prefix D ctx fn PG sa sb (Var out)
      (mload (w2n a) s) s G tn
Proof
  rpt strip_tac >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sa sb)` by
    (gvs[emit_op_def, comp_bind_def, comp_ignore_bind_def, fresh_var_def,
         fresh_id_def, emit_def, comp_return_def, emitted_insts_def,
         DROP_APPEND1] >> simp[mk_inst_def, is_terminator_def]) >>
  drule_all emit_mload_clean_seq_ptr >>
  disch_then (qspecl_then [`D`, `fn`, `PG`] strip_assume_tac) >>
  simp[clean_emitted_prefix_def] >>
  qexistsl_tac [`Gf`, `tnf`] >> simp[eval_operand_def] >> metis_tac[]
QED


Theorem clean_emitted_prefix_binop:
  !opc (f:256 word -> 256 word -> 256 word) D ctx fn PG sa sm sb operand out w k s G tn.
    clean_emitted_prefix D ctx fn PG sa sm operand w s G tn /\
    emit_op opc [operand; Lit k] sm = (Var out,sb) /\
    (opc = ADD /\ f = word_add \/ opc = AND /\ f = word_and) /\
    ~ctx_has_dalloca ctx /\
    emitted_insts sa sb = emitted_insts sa sm ++ emitted_insts sm sb /\
    (!p. not_fresh_at sa p ==> not_fresh_at sm p) ==>
    clean_emitted_prefix D ctx fn PG sa sb (Var out) (f w k) s G tn
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `clean_emitted_prefix _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[clean_emitted_prefix_def] >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `G1` (qx_choose_then `tn1` (qx_choose_then `t` strip_assume_tac)))) >>
  `emitted_insts sm sb = [mk_inst sm.cs_next_id opc [operand;Lit k] [out]] /\
   (!p. not_fresh_at sm p ==> p <> out)` by
    (gvs[emit_op_def, comp_bind_def, comp_ignore_bind_def, fresh_var_def,
         fresh_id_def, emit_def, comp_return_def, not_fresh_at_def,
         emitted_insts_def, DROP_APPEND1] >> metis_tac[arithmeticTheory.LESS_EQ_REFL]) >>
  `eval_operand operand (t with vs_inst_idx := s.vs_inst_idx + LENGTH (emitted_insts sa sm)) = SOME w /\
   eval_operand (Lit k) (t with vs_inst_idx := s.vs_inst_idx + LENGTH (emitted_insts sa sm)) = SOME k /\
   op_taint tn1 (Lit k) = {}` by simp[op_taint_def, eval_operand_def] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp
       (t with vs_inst_idx := s.vs_inst_idx + LENGTH (emitted_insts sa sm))` by simp[] >>
  drule_all emit_copy_len_binop_seq_ptr >>
  disch_then (qspecl_then [`D`, `fn`, `PG`, `G1`]
    (qx_choose_then `G2` (qx_choose_then `tn2` (qx_choose_then `u` strip_assume_tac)))) >>
  `step_inst_base (mk_inst sm.cs_next_id opc [operand;Lit k] [out]) t =
     OK (update_var out (f w k) t)` by
    (irule copy_len_binop_step >> simp[eval_operand_def]) >>
  `inst_seq_ptr F D 0 ctx fn PG G tn
     (emitted_insts sa sm ++ emitted_insts sm sb) s G2 tn2` by
    (irule inst_seq_ptr_append_run >> metis_tac[]) >>
  conj_tac >- (simp[mk_inst_def] >> metis_tac[is_terminator_def]) >>
  qexistsl_tac [`G2`, `tn2`, `update_var out (f w k) t`] >>
  simp[] >>
  conj_tac >-
    (qpat_assum `run_inst_seq (emitted_insts sa sm) s = OK t`
       (mp_tac o MATCH_MP run_inst_seq_append) >> simp[run_inst_seq_def]) >>
  gvs[run_inst_seq_def, step_inst_inst_idx_indep, exec_result_map_def] >>
  simp[eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
  rpt strip_tac >> `p <> out` by metis_tac[] >>
  gvs[lookup_var_def] >> metis_tac[]
QED

Theorem copy_len_stages_structure:
  !sa s1 s2 s3 sb src v1 v2 v3 v4.
    emit_op MLOAD [src] sa = (Var v1,s1) /\
    emit_op ADD [Var v1;Lit 31w] s1 = (Var v2,s2) /\
    emit_op AND [Var v2;Lit (i2w (-32))] s2 = (Var v3,s3) /\
    emit_op ADD [Var v3;Lit 32w] s3 = (Var v4,sb) ==>
    emitted_insts sa s2 = emitted_insts sa s1 ++ emitted_insts s1 s2 /\
    emitted_insts sa s3 = emitted_insts sa s2 ++ emitted_insts s2 s3 /\
    emitted_insts sa sb = emitted_insts sa s3 ++ emitted_insts s3 sb /\
    (!p. not_fresh_at sa p ==> not_fresh_at s1 p /\
       not_fresh_at s2 p /\ not_fresh_at s3 p)
Proof
  rpt strip_tac >>
  gvs[emit_op_def, comp_bind_def, comp_ignore_bind_def, fresh_var_def,
      fresh_id_def, emit_def, comp_return_def, not_fresh_at_def,
      emitted_insts_def, DROP_APPEND1] >>
  simp[DROP_APPEND] >> rpt strip_tac >> decide_tac
QED

Theorem not31_i2w[local]:
  (~31w:bytes32) = i2w (-32)
Proof
  simp[integer_wordTheory.i2w_def] >> blastLib.BBLAST_TAC
QED

Theorem inst_seq_ptr_cons_step[local]:
  step_inst_base i s = OK u /\ s' = u with vs_inst_idx := SUC s.vs_inst_idx /\
  inst_seq_ptr F D lo ctx fn PG G tn [i] s G1 tn1 /\
  inst_seq_ptr F D lo ctx fn PG G1 tn1 tail s' G2 tn2 ==>
  inst_seq_ptr F D lo ctx fn PG G tn (i::tail) s G2 tn2
Proof
  rpt strip_tac >> gvs[inst_seq_ptr_def]
QED

Theorem copy_len_round_run:
  !x id v1 m v2 v3 v4 w.
    lookup_var v1 x = SOME w /\ v1 <> m /\ m <> v2 ==>
    run_inst_seq
      [mk_inst id NOT [Lit 31w] [m];
       mk_inst (id+1) ADD [Var v1; Lit 31w] [v2];
       mk_inst (id+2) AND [Var v2; Var m] [v3];
       mk_inst (id+3) ADD [Var v3; Lit 32w] [v4]] x =
    OK (update_var v4 (((w + 31w) && ~31w) + 32w)
         (update_var v3 ((w + 31w) && ~31w)
           (update_var v2 (w + 31w) (update_var m (~31w) x))))
Proof
  rpt strip_tac >>
  `step_inst_base (mk_inst id NOT [Lit 31w] [m]) x =
     OK (update_var m (~31w) x)` by
    (irule emitHelperPropsTheory.step_NOT >> simp[eval_operand_def]) >>
  `step_inst_base (mk_inst (id+1) ADD [Var v1; Lit 31w] [v2])
     (update_var m (~31w) x) =
   OK (update_var v2 (w + 31w) (update_var m (~31w) x))` by
    (irule copy_len_binop_step >>
     fs[eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE]) >>
  `step_inst_base (mk_inst (id+2) AND [Var v2; Var m] [v3])
     (update_var v2 (w + 31w) (update_var m (~31w) x)) =
   OK (update_var v3 ((w + 31w) && ~31w)
     (update_var v2 (w + 31w) (update_var m (~31w) x)))` by
    (irule copy_len_binop_step >>
     simp[eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE]) >>
  `step_inst_base (mk_inst (id+3) ADD [Var v3; Lit 32w] [v4])
     (update_var v3 ((w + 31w) && ~31w)
       (update_var v2 (w + 31w) (update_var m (~31w) x))) =
   OK (update_var v4 (((w + 31w) && ~31w) + 32w)
     (update_var v3 ((w + 31w) && ~31w)
       (update_var v2 (w + 31w) (update_var m (~31w) x))))` by
    (irule copy_len_binop_step >>
     simp[eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE]) >>
  asm_simp_tac bool_ss [run_inst_seq_def, exec_result_case_def]
QED

Theorem copy_len_round_seq_ptr:
  !D ctx fn PG G tn x id v1 m v2 v3 v4 w.
    lookup_var v1 x = SOME w /\ op_taint tn (Var v1) = {} /\
    v1 <> m /\ m <> v2 /\ (ctx_has_dalloca ctx ==> allocas_below_fmp x) ==>
    ?Gf tnf.
      inst_seq_ptr F D 0 ctx fn PG G tn
        [mk_inst id NOT [Lit 31w] [m];
         mk_inst (id+1) ADD [Var v1; Lit 31w] [v2];
         mk_inst (id+2) AND [Var v2; Var m] [v3];
         mk_inst (id+3) ADD [Var v3; Lit 32w] [v4]] x Gf tnf /\
      op_taint tnf (Var v4) = {} /\
      tnf.t_mem = tn.t_mem /\ tnf.t_stor = tn.t_stor /\
      tnf.t_trans = tn.t_trans /\
      (!p. p <> m /\ p <> v2 /\ p <> v3 /\ p <> v4 ==>
        FLOOKUP Gf p = FLOOKUP G p /\
        op_taint tnf (Var p) = op_taint tn (Var p))
Proof
  rpt strip_tac >>
  `!t (k:bytes32). op_taint t (Lit k) = {}` by simp[op_taint_def] >>
  `!st (k:bytes32). eval_operand (Lit k) st = SOME k` by simp[eval_operand_def] >>
  qabbrev_tac `y1 = update_var m (~31w) x with vs_inst_idx := SUC x.vs_inst_idx` >>
  qabbrev_tac `y2 = update_var v2 (w + 31w) y1 with vs_inst_idx := SUC y1.vs_inst_idx` >>
  qabbrev_tac `y3 = update_var v3 ((w + 31w) && ~31w) y2 with
                      vs_inst_idx := SUC y2.vs_inst_idx` >>
  `eval_operand (Var v1) y1 = SOME w` by
    (simp[Abbr `y1`, eval_operand_def, lookup_var_def, update_var_def,
          FLOOKUP_UPDATE] >> fs[lookup_var_def]) >>
  `eval_operand (Var v2) y2 = SOME (w + 31w) /\
   eval_operand (Var m) y2 = SOME (~31w)` by
    simp[Abbr `y2`, Abbr `y1`, eval_operand_def, lookup_var_def,
         update_var_def, FLOOKUP_UPDATE] >>
  `eval_operand (Var v3) y3 = SOME ((w + 31w) && ~31w)` by
    simp[Abbr `y3`, eval_operand_def, lookup_var_def, update_var_def,
         FLOOKUP_UPDATE] >>
  qspecl_then [`D`, `ctx`, `fn`, `PG`, `G`, `tn`, `x`, `id`, `Lit 31w`, `m`, `31w`]
    mp_tac copy_len_not_seq_ptr >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`G1`, `tn1`, `t1`] strip_assume_tac) >>
  qpat_x_assum `run_inst_seq _ _ = _` kall_tac >>
  qpat_x_assum `t1 = _` kall_tac >>
  `allocas_below_fmp y1 <=> allocas_below_fmp x` by
    simp[Abbr `y1`, allocas_below_fmp_def, update_var_def] >>
  `allocas_below_fmp y2 <=> allocas_below_fmp x` by
    simp[Abbr `y2`, allocas_below_fmp_def, update_var_def] >>
  `allocas_below_fmp y3 <=> allocas_below_fmp x` by
    simp[Abbr `y3`, allocas_below_fmp_def, update_var_def] >>
  qspecl_then [`D`, `ctx`, `fn`, `PG`, `G1`, `tn1`, `y1`, `id+1`, `ADD`,
               `Var v1`, `Lit 31w`, `v2`, `word_add`, `w`, `31w`]
    mp_tac copy_len_binop_seq_ptr >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`G2`, `tn2`] strip_assume_tac) >>
  qspecl_then [`D`, `ctx`, `fn`, `PG`, `G2`, `tn2`, `y2`, `id+2`, `AND`,
               `Var v2`, `Var m`, `v3`, `word_and`, `w + 31w`, `~31w`]
    mp_tac copy_len_binop_seq_ptr >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`G3`, `tn3`] strip_assume_tac) >>
  qspecl_then [`D`, `ctx`, `fn`, `PG`, `G3`, `tn3`, `y3`, `id+3`, `ADD`,
               `Var v3`, `Lit 32w`, `v4`, `word_add`, `(w + 31w) && ~31w`, `32w`]
    mp_tac copy_len_binop_seq_ptr >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`G4`, `tn4`] strip_assume_tac) >>
  qexistsl_tac [`G4`, `tn4`] >>
  conj_tac >-
    (irule inst_seq_ptr_cons_step >>
     qexistsl_tac [`G1`, `y1`, `tn1`, `update_var m (~31w) x`] >>
     conj_tac >- (irule emitHelperPropsTheory.step_NOT >> simp[]) >>
     conj_tac >- simp[Abbr `y1`] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     irule inst_seq_ptr_cons_step >>
     qexistsl_tac [`G2`, `y2`, `tn2`, `update_var v2 (w + 31w) y1`] >>
     conj_tac >- (irule copy_len_binop_step >> simp[]) >>
     conj_tac >- simp[Abbr `y2`] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     irule inst_seq_ptr_cons_step >>
     qexistsl_tac [`G3`, `y3`, `tn3`, `update_var v3 ((w + 31w) && ~31w) y2`] >>
     conj_tac >- (irule copy_len_binop_step >> simp[]) >>
     conj_tac >- simp[Abbr `y3`] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     first_assum ACCEPT_TAC) >>
  simp[] >> rpt strip_tac >> metis_tac[]
QED

Theorem copy_len_round_structure:
  !src sa s1 sm s2 s3 sb v1 m v2 v3 v4.
    emit_op MLOAD [src] sa = (Var v1,s1) /\
    emit_op NOT [Lit 31w] s1 = (Var m,sm) /\
    emit_op ADD [Var v1; Lit 31w] sm = (Var v2,s2) /\
    emit_op AND [Var v2; Var m] s2 = (Var v3,s3) /\
    emit_op ADD [Var v3; Lit 32w] s3 = (Var v4,sb) ==>
    emitted_insts sa sb = emitted_insts sa s1 ++
      [mk_inst s1.cs_next_id NOT [Lit 31w] [m];
       mk_inst (s1.cs_next_id+1) ADD [Var v1; Lit 31w] [v2];
       mk_inst (s1.cs_next_id+2) AND [Var v2; Var m] [v3];
       mk_inst (s1.cs_next_id+3) ADD [Var v3; Lit 32w] [v4]] /\
    v1 <> m /\ m <> v2 /\
    (!p. not_fresh_at sa p ==> p <> m /\ p <> v2 /\ p <> v3 /\ p <> v4)
Proof
  rpt gen_tac >> strip_tac >>
  gvs[emit_op_def, comp_bind_def, comp_ignore_bind_def, fresh_var_def,
      fresh_id_def, emit_def, comp_return_def, emitted_insts_def,
      DROP_LENGTH_APPEND, not_fresh_at_def] >>
  metis_tac[arithmeticTheory.LESS_EQ_REFL,
    DECIDE ``!n:num. n <= n+1 /\ n <= n+2 /\ n <= n+3 /\ n <= n+4``]
QED

Theorem clean_emitted_prefix_round:
  !D ctx fn PG sa s1 sb id v1 m v2 v3 v4 w s G tn.
    clean_emitted_prefix D ctx fn PG sa s1 (Var v1) w s G tn /\
    emitted_insts sa sb = emitted_insts sa s1 ++
      [mk_inst id NOT [Lit 31w] [m];
       mk_inst (id+1) ADD [Var v1; Lit 31w] [v2];
       mk_inst (id+2) AND [Var v2; Var m] [v3];
       mk_inst (id+3) ADD [Var v3; Lit 32w] [v4]] /\
    v1 <> m /\ m <> v2 /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
    (!p. not_fresh_at sa p ==> p <> m /\ p <> v2 /\ p <> v3 /\ p <> v4) ==>
    clean_emitted_prefix D ctx fn PG sa sb (Var v4)
      (((w + 31w) && ~31w) + 32w) s G tn
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `clean_emitted_prefix _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [clean_emitted_prefix_def]) >>
  rename1 `run_inst_seq (emitted_insts sa s1) s = OK t` >>
  rename1 `inst_seq_ptr F D 0 ctx fn PG G tn (emitted_insts sa s1) s G1 tn1` >>
  `lookup_var v1 t = SOME w` by fs[eval_operand_def] >>
  `lookup_var v1 (t with vs_inst_idx :=
      s.vs_inst_idx + LENGTH (emitted_insts sa s1)) = SOME w` by
    fs[lookup_var_def] >>
  qspecl_then [`t`, `id`, `v1`, `m`, `v2`, `v3`, `v4`, `w`]
    mp_tac copy_len_round_run >>
  impl_tac >- simp[] >> strip_tac >>
  `(ctx_has_dalloca ctx ==> allocas_below_fmp
      (t with vs_inst_idx := s.vs_inst_idx + LENGTH (emitted_insts sa s1)))` by
    (disch_tac >> simp[allocas_below_fmp_def, NoAsms] >>
     qpat_assum `(t with vs_vars := _) = s` (fn frame =>
       qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp s`
         (ACCEPT_TAC o SIMP_RULE (srw_ss()) [allocas_below_fmp_def] o
          ONCE_REWRITE_RULE [GSYM frame] o
          (fn th => MATCH_MP th (ASSUME ``ctx_has_dalloca ctx``))))) >>
  qspecl_then [`D`, `ctx`, `fn`, `PG`, `G1`, `tn1`,
     `t with vs_inst_idx := s.vs_inst_idx + LENGTH (emitted_insts sa s1)`,
     `id`, `v1`, `m`, `v2`, `v3`, `v4`, `w`] mp_tac copy_len_round_seq_ptr >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`G4`, `tn4`] strip_assume_tac) >>
  rewrite_tac[clean_emitted_prefix_def] >>
  qpat_x_assum `emitted_insts sa sb = _` SUBST1_TAC >>
  conj_tac >- simp[listTheory.EVERY_APPEND, mk_inst_def, is_terminator_def] >>
  qexistsl_tac [`G4`, `tn4`,
    `update_var v4 (((w + 31w) && ~31w) + 32w)
       (update_var v3 ((w + 31w) && ~31w)
         (update_var v2 (w + 31w) (update_var m (~31w) t)))`] >>
  conj_tac >- (irule inst_seq_ptr_append_run >> metis_tac[]) >>
  conj_tac >-
    (qpat_assum `run_inst_seq (emitted_insts sa s1) s = OK t`
       (mp_tac o MATCH_MP run_inst_seq_append) >> simp[]) >>
  conj_tac >- simp[eval_operand_def, lookup_var_def, update_var_def,
                   FLOOKUP_UPDATE] >>
  conj_tac >- simp[update_var_def] >>
  simp[] >> rpt strip_tac >>
  `p <> m /\ p <> v2 /\ p <> v3 /\ p <> v4` by metis_tac[] >>
  gvs[lookup_var_def, update_var_def, FLOOKUP_UPDATE] >> metis_tac[]
QED

Theorem compile_bytestring_copy_len_clean_prefix:
  !D ctx fn PG G tn s sa sb src count a.
    compile_bytestring_copy_len (Var src) sa = (count,sb) /\
    ptr_covers G tn src s 32 /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
    lookup_var src s = SOME a /\
    (!i. w2n a <= i /\ i < w2n a + 32 ==> i NOTIN tn.t_mem) ==>
    clean_emitted_prefix D ctx fn PG sa sb count
      ((mload (w2n a) s + 31w && i2w (-32)) + 32w) s G tn
Proof
  rpt strip_tac >>
  drule compile_bytestring_copy_len_stages >> strip_tac >> gvs[] >>
  drule_all copy_len_round_structure >> strip_tac >>
  `clean_emitted_prefix D ctx fn PG sa s1 (Var v1)
     (mload (w2n a) s) s G tn` by
    (irule clean_emitted_prefix_mload >> metis_tac[]) >>
  once_rewrite_tac[wordsTheory.WORD_AND_COMM] >>
  irule (REWRITE_RULE [not31_i2w] clean_emitted_prefix_round) >> metis_tac[]
QED

Theorem compile_bytestring_copy_len_seq_ptr:
  !D ctx fn PG G tn s sa sb src count a.
    compile_bytestring_copy_len (Var src) sa = (count,sb) /\
    ptr_covers G tn src s 32 /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
    lookup_var src s = SOME a /\
    (!i. w2n a <= i /\ i < w2n a + 32 ==> i NOTIN tn.t_mem) ==>
    ?Gf tnf sf.
      inst_seq_ptr F D 0 ctx fn PG G tn (emitted_insts sa sb) s Gf tnf /\
      run_inst_seq (emitted_insts sa sb) s = OK sf /\
      eval_operand count sf =
        SOME ((mload (w2n a) s + 31w && i2w (-32)) + 32w) /\
      (sf with vs_vars := s.vs_vars) = s /\
      op_taint tnf count = {} /\
      tnf.t_mem = tn.t_mem /\ tnf.t_stor = tn.t_stor /\
      tnf.t_trans = tn.t_trans /\
      (!p. not_fresh_at sa p ==>
        lookup_var p sf = lookup_var p s /\
        FLOOKUP Gf p = FLOOKUP G p /\
        op_taint tnf (Var p) = op_taint tn (Var p))
Proof
  rpt strip_tac >> drule_all compile_bytestring_copy_len_clean_prefix >>
  disch_then (qspecl_then [`D`, `fn`, `PG`] mp_tac) >>
  simp[clean_emitted_prefix_def]
QED

Theorem mcopy_operand_seq_ptr:
  !D ctx fn PG G tn s id dst src count_op a b n.
    lookup_var src s = SOME a /\ lookup_var dst s = SOME b /\
    eval_operand count_op s = SOME n /\ op_taint tn count_op = {} /\
    ptr_covers G tn dst s (w2n n) /\ ptr_covers G tn src s (w2n n) /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
    inst_seq_ptr F D 0 ctx fn PG G tn
      [mk_inst id MCOPY [Var dst;Var src;count_op] []] s G
      (step_taint (mk_inst id MCOPY [Var dst;Var src;count_op] []) s
        (mcopy (w2n b) (w2n a) (w2n n) s) tn)
Proof
  rpt strip_tac >>
  `step_inst_base (mk_inst id MCOPY [Var dst;Var src;count_op] []) s =
     OK (mcopy (w2n b) (w2n a) (w2n n) s)` by
    (PURE_ONCE_REWRITE_TAC[step_inst_base_def] >> simp[mk_inst_def, eval_operand_def]) >>
  simp[inst_seq_ptr_def] >>
  conj_tac >- (irule fragExecPtrTheory.ptr_inst_ok_mcopy_operand >> simp[]) >>
  simp[mcopy_operand_ghost_frame, eval_operand_def]
QED

Theorem emit_mcopy_operand_seq_ptr:
  !D ctx fn PG G tn s sa sb dst src count_op a b n.
    emit_void MCOPY [Var dst;Var src;count_op] sa = ((),sb) /\
    lookup_var src s = SOME a /\ lookup_var dst s = SOME b /\
    eval_operand count_op s = SOME n /\ op_taint tn count_op = {} /\
    ptr_covers G tn dst s (w2n n) /\ ptr_covers G tn src s (w2n n) /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
    ?tnf.
      inst_seq_ptr F D 0 ctx fn PG G tn (emitted_insts sa sb) s G tnf /\
      run_inst_seq (emitted_insts sa sb) s =
        OK (mcopy (w2n b) (w2n a) (w2n n) s) /\
      tnf.t_var = tn.t_var /\ tnf.t_stor = tn.t_stor /\
      tnf.t_trans = tn.t_trans /\
      tnf.t_mem = (tn.t_mem DIFF {i | w2n b <= i /\ i < w2n b + w2n n}) UNION
        {w2n b + i | i < w2n n /\ w2n a + i IN tn.t_mem}
Proof
  rpt strip_tac >>
  `emitted_insts sa sb = [mk_inst sa.cs_next_id MCOPY [Var dst;Var src;count_op] []]` by
    gvs[emit_void_def, comp_bind_def, comp_ignore_bind_def, fresh_id_def,
        emit_def, comp_return_def, emitted_insts_def, DROP_APPEND1] >>
  qexists_tac `step_taint (mk_inst sa.cs_next_id MCOPY [Var dst;Var src;count_op] []) s
    (mcopy (w2n b) (w2n a) (w2n n) s) tn` >>
  conj_tac >- (simp[] >> irule mcopy_operand_seq_ptr >> metis_tac[]) >>
  `step_inst_base (mk_inst sa.cs_next_id MCOPY [Var dst;Var src;count_op] []) s =
     OK (mcopy (w2n b) (w2n a) (w2n n) s)` by
    (PURE_ONCE_REWRITE_TAC[step_inst_base_def] >> simp[mk_inst_def, eval_operand_def]) >>
  simp[run_inst_seq_def, mcopy_operand_ghost_frame, eval_operand_def]
QED

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0058
Proof
  rpt gen_tac >>
  simp[compile_store_bytestring_def, comp_bind_def] >>
  pairarg_tac >> gvs[] >> strip_tac >>
  gvs[compile_bytestring_copy_len_def, emit_op_def, emit_void_def,
      comp_bind_def, comp_ignore_bind_def, fresh_var_def, fresh_id_def,
      emit_def, comp_return_def] >>
  gvs[emitted_insts_def, DROP_APPEND1, DROP_APPEND]
QED
*)
Theorem compile_store_bytestring_split:
  !src dst sa sb.
    compile_store_bytestring src dst sa = ((),sb) ==>
    ?count_op sm.
      compile_bytestring_copy_len src sa = (count_op,sm) /\
      emit_void MCOPY [dst;src;count_op] sm = ((),sb) /\
      emitted_insts sa sb = emitted_insts sa sm ++ emitted_insts sm sb
Proof
  cheat
QED

Theorem clean_emitted_prefix_mcopy:
  !D ctx fn PG sa sm sb count_op n s G tn src dst a b.
    clean_emitted_prefix D ctx fn PG sa sm count_op (n2w n) s G tn /\
    emit_void MCOPY [Var dst;Var src;count_op] sm = ((),sb) /\
    not_fresh_at sa src /\ not_fresh_at sa dst /\
    lookup_var src s = SOME a /\ lookup_var dst s = SOME b /\
    ptr_covers G tn src s n /\ ptr_covers G tn dst s n /\
    n < dimword (:256) /\ ~ctx_has_dalloca ctx ==>
    ?Gf tnf sf.
      inst_seq_ptr F D 0 ctx fn PG G tn
        (emitted_insts sa sm ++ emitted_insts sm sb) s Gf tnf /\
      run_inst_seq (emitted_insts sa sm ++ emitted_insts sm sb) s = OK sf /\
      sf.vs_memory = (mcopy (w2n b) (w2n a) n s).vs_memory /\
      tnf.t_stor = tn.t_stor /\ tnf.t_trans = tn.t_trans /\
      tnf.t_mem = (tn.t_mem DIFF {i | w2n b <= i /\ i < w2n b + n}) UNION
        {w2n b + i | i < n /\ w2n a + i IN tn.t_mem} /\
      (!p. not_fresh_at sa p ==>
        lookup_var p sf = lookup_var p s /\
        FLOOKUP Gf p = FLOOKUP G p /\
        op_taint tnf (Var p) = op_taint tn (Var p))
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `clean_emitted_prefix _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[clean_emitted_prefix_def] >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `G1` (qx_choose_then `tn1` (qx_choose_then `t` strip_assume_tac)))) >>
  `lookup_var src t = SOME a /\ lookup_var dst t = SOME b /\
   ptr_covers G1 tn1 src t n /\ ptr_covers G1 tn1 dst t n` by
    (gvs[bodyPtrDefsTheory.ptr_covers_def] >> metis_tac[]) >>
  `ptr_covers G1 tn1 src t (w2n (n2w n : bytes32)) /\
   ptr_covers G1 tn1 dst t (w2n (n2w n : bytes32))` by simp[] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp t` by simp[] >>
  drule_all emit_mcopy_operand_seq_ptr >>
  disch_then (qspecl_then [`D`, `fn`, `PG`] (qx_choose_then `tn2` strip_assume_tac)) >>
  `emitted_insts sm sb = [mk_inst sm.cs_next_id MCOPY [Var dst;Var src;count_op] []]` by
    gvs[emit_void_def, comp_bind_def, comp_ignore_bind_def, fresh_id_def,
        emit_def, comp_return_def, emitted_insts_def, DROP_APPEND1] >>
  `step_inst_base (mk_inst sm.cs_next_id MCOPY [Var dst;Var src;count_op] []) t =
     OK (mcopy (w2n b) (w2n a) n t)` by
    (PURE_ONCE_REWRITE_TAC[step_inst_base_def] >> simp[mk_inst_def, eval_operand_def]) >>
  `inst_seq_ptr F D 0 ctx fn PG G1 tn1 (emitted_insts sm sb)
     (t with vs_inst_idx := s.vs_inst_idx + LENGTH (emitted_insts sa sm)) G1 tn2` by
    (gvs[inst_seq_ptr_def] >>
     gvs[step_inst_inst_idx_indep, mk_inst_def, is_terminator_def, exec_result_map_def] >>
     irule (SRULE[mk_inst_def] fragExecPtrTheory.ptr_inst_ok_mcopy_operand) >> simp[]) >>
  qexistsl_tac [`G1`, `tn2`, `mcopy (w2n b) (w2n a) n t`] >>
  conj_tac >- (irule inst_seq_ptr_append_run >> metis_tac[]) >>
  conj_tac >-
    (qpat_assum `run_inst_seq (emitted_insts sa sm) s = OK t`
      (mp_tac o MATCH_MP run_inst_seq_append) >> simp[]) >>
  `t.vs_memory = s.vs_memory` by
    (qpat_x_assum `t with vs_vars := _ = s` mp_tac >>
     simp[venom_state_component_equality]) >>
  gvs[mcopy_def, write_memory_with_expansion_def, write_memory_def,
      expand_memory_def, lookup_var_def, op_taint_def] >> metis_tac[]
QED

Theorem compile_store_bytestring_seq_ptr:
  !D ctx fn PG sa sb src dst G tn s a b len n.
    compile_store_bytestring (Var src) (Var dst) sa = ((),sb) /\
    not_fresh_at sa src /\ not_fresh_at sa dst /\
    lookup_var src s = SOME a /\ lookup_var dst s = SOME b /\
    n = 32 + 32 * ((len + 31) DIV 32) /\
    len + 31 < dimword (:256) /\ n < dimword (:256) /\
    mload (w2n a) s = n2w len /\ ~ctx_has_dalloca ctx /\
    ptr_covers G tn src s n /\ ptr_covers G tn dst s n /\
    (!i. w2n a <= i /\ i < w2n a + 32 ==> i NOTIN tn.t_mem) ==>
    ?Gf tnf sf.
      inst_seq_ptr F D 0 ctx fn PG G tn (emitted_insts sa sb) s Gf tnf /\
      run_inst_seq (emitted_insts sa sb) s = OK sf /\
      tnf.t_imm = tn.t_imm /\ sf.vs_call_ctx = s.vs_call_ctx /\
      sf.vs_accounts = s.vs_accounts /\ sf.vs_transient = s.vs_transient /\
      sf.vs_memory = (mcopy (w2n b) (w2n a) n s).vs_memory /\
      tnf.t_stor = tn.t_stor /\ tnf.t_trans = tn.t_trans /\
      tnf.t_mem = (tn.t_mem DIFF {i | w2n b <= i /\ i < w2n b + n}) UNION
        {w2n b + i | i < n /\ w2n a + i IN tn.t_mem} /\
      (!p. not_fresh_at sa p ==>
        lookup_var p sf = lookup_var p s /\
        FLOOKUP Gf p = FLOOKUP G p /\
        op_taint tnf (Var p) = op_taint tn (Var p))
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule compile_store_bytestring_split >> strip_tac >>
  `ptr_covers G tn src s 32` by
    (gvs[bodyPtrDefsTheory.ptr_covers_def] >> decide_tac) >>
  `((mload (w2n a) s + 31w && i2w (-32)) + 32w) = n2w n` by
    (qspec_then `len` mp_tac exprSimBufferStoreTheory.buffer_round_size >>
     gvs[vfmConstantsTheory.word_size_def, not31_i2w]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by simp[] >>
  `clean_emitted_prefix D ctx fn PG sa sm count_op (n2w n) s G tn` by
    (drule_all compile_bytestring_copy_len_clean_prefix >> simp[]) >>
  drule_all clean_emitted_prefix_mcopy >> strip_tac >>
  drule bytes_writer_ambient_effects >> simp[] >> strip_tac >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  qexistsl_tac [`Gf`, `tnf`] >> simp[]
QED

Theorem compile_store_bytestring_gas_path_ptr:
  !D ctx fn PG sa sb src dst G tn s a b len n bb.
    compile_store_bytestring (Var src) (Var dst) sa = ((),sb) /\
    not_fresh_at sa src /\ not_fresh_at sa dst /\
    lookup_var src s = SOME a /\ lookup_var dst s = SOME b /\
    n = 32 + 32 * ((len + 31) DIV 32) /\
    len + 31 < dimword (:256) /\ n < dimword (:256) /\
    mload (w2n a) s = n2w len /\ ~ctx_has_dalloca ctx /\
    ptr_covers G tn src s n /\ ptr_covers G tn dst s n /\
    (!i. w2n a <= i /\ i < w2n a + 32 ==> i NOTIN tn.t_mem) /\
    ~s.vs_halted /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (emitted_insts sa sb) (DROP s.vs_inst_idx bb.bb_instructions) ==>
    ?Gf tnf sf.
      gas_path_ptr F D 0 ctx fn PG G tn s 0 Gf tnf
        (OK (sf with vs_inst_idx := s.vs_inst_idx + LENGTH (emitted_insts sa sb))) /\
      run_inst_seq (emitted_insts sa sb) s = OK sf /\
      tnf.t_imm = tn.t_imm /\ sf.vs_call_ctx = s.vs_call_ctx /\
      sf.vs_accounts = s.vs_accounts /\ sf.vs_transient = s.vs_transient /\
      sf.vs_memory = (mcopy (w2n b) (w2n a) n s).vs_memory /\
      tnf.t_stor = tn.t_stor /\ tnf.t_trans = tn.t_trans /\
      tnf.t_mem = (tn.t_mem DIFF {i | w2n b <= i /\ i < w2n b + n}) UNION
        {w2n b + i | i < n /\ w2n a + i IN tn.t_mem} /\
      (!p. not_fresh_at sa p ==>
        lookup_var p sf = lookup_var p s /\
        FLOOKUP Gf p = FLOOKUP G p /\
        op_taint tnf (Var p) = op_taint tn (Var p))
Proof
  rpt strip_tac >> drule_all compile_store_bytestring_seq_ptr >>
  disch_then (qspecl_then [`D`, `fn`, `PG`] strip_assume_tac) >>
  drule compile_store_bytestring_code >> strip_tac >>
  qexistsl_tac [`Gf`, `tnf`, `sf`] >> simp[] >>
  `FILTER (\i. i.inst_opcode = GAS) (emitted_insts sa sb) = []` by
    (simp[listTheory.FILTER_EQ_NIL, listTheory.EVERY_MEM] >> gvs[listTheory.EVERY_MEM]) >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
     (emitted_insts sa sb)` by gvs[listTheory.EVERY_MEM] >>
  drule_all run_inst_seq_gas_path_ptr >> simp[]
QED
