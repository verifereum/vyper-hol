(* A positioned LocCode element copy, with a robust destination value
   and the same ghost witnesses for every horizon. *)
Theory bodyFullForArrayCodeCopy
Ancestors
  whitelistForIterImmCopy bodyFullUnwrapCodeCtorRun bodyFullUnwrapCodeRuntimeRun
  fragGasOriginPtrDead bodySavedImmutableRead typedMemoryCopy exprSimProps
  exprSimCopy exprSimStorageCopy bodyPtrDefs loweringStateRelDefs loweringPosts
  context compileEnv stmtLowering emitHelper venomState valueEncoding
  valueEncodingDefs valueEncodingProps ptrDiscipline words arithmetic finite_map pred_set
  immutableCopyExecution logStoreDataOriginPtr immutableConstructorRelation

Theorem for_nonslot_code_copy_as_words[local]:
  compile_iter_elem_copy c src dst (32*n) LocCode F ty ty sa = ((),sb) /\ 0 < n ==>
  compile_imm_copy_to_memory c.ce_is_ctor c.ce_imm_alloca src dst n 0 sa = ((),sb)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `n = SUC 0` >-
    (gvs[] >> qpat_x_assum `compile_iter_elem_copy _ _ _ _ _ _ _ _ _ = _` mp_tac >>
     pure_once_rewrite_tac [numLib.num_CONV ``1:num``] >>
     simp[immutable_iter_small_copy,compile_imm_copy_to_memory_def,
          compile_lit_byte_offset_def,comp_bind_def,comp_return_def,comp_ignore_bind_def] >>
     rpt (pairarg_tac >> gvs[])) >>
  `32 < 32*n` by decide_tac >>
  `(32*n+31) DIV 32 = n` by simp[Once MULT_COMM,ADD_DIV_ADD_DIV] >>
  drule immutable_iter_large_copy >> simp[] >> disch_then (fn th => fs[th])
QED

Theorem for_nonslot_array_code_copy_counted:
  compile_iter_elem_copy c src (Var root) (32*n) LocCode F ty ty sa = ((),sb) /\ 0 < n /\
  copy_old_operand sa src /\ not_fresh_at sa root /\
  eval_operand src s = SOME a /\ lookup_var root s = SOME b /\ op_taint tn src = {} /\
  ptr_covers G tn root s capacity /\ 32*n <= capacity /\
  w2n b + capacity < dimword(:256) /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  w2n b + 32*n <= s.vs_alloca_next /\
  (c.ce_is_ctor ==>
    op_prov G src = NONE /\ w2n a + 32*n <= lo /\ lo <= w2n b /\
    w2n a + 32*n <= s.vs_alloca_next /\
    !region. c.ce_imm_alloca = SOME region ==>
      eval_operand region s = SOME 0w /\ copy_old_operand sa region /\
      op_taint tn region = {} /\ op_prov G region = NONE) /\
  (~c.ce_is_ctor ==>
    w2n a + 32*n <= LENGTH s.vs_data_section /\ w2n a + 32*n < dimword(:256)) /\
  fn_has_code sa sb func /\ ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?J u z.
    copy_runtime_frame sa s sb z /\
    (!D. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (z with vs_inst_idx := LENGTH sb.cs_current_insts),J,u)) /\
    z.vs_current_bb = sb.cs_current_bb /\ ~z.vs_halted /\
    (!i. i IN u.t_mem <=>
      if w2n b <= i /\ i < w2n b + 32*n then
        c.ce_is_ctor /\ w2n a + (i-w2n b) IN tn.t_mem
      else i IN tn.t_mem) /\
    u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
    (!p. not_fresh_at sa p ==> FLOOKUP J p = FLOOKUP G p /\
      op_taint u (Var p) = op_taint tn (Var p))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all for_nonslot_code_copy_as_words >> strip_tac >>
  Cases_on `c.ce_is_ctor` >> fs[]
  >- (drule (code_copy_ctor_range_origin_ptr |> Q.INST [`off` |-> `0`] |> SRULE []) >>
      disch_then (drule_at (Pat `ptr_covers _ _ _ _ _`)) >>
      disch_then (drule_at (Pat `fn_has_code _ _ _`)) >>
      disch_then (drule_at (Pat `allocas_from _ _`)) >>
      disch_then (drule_at (Pat `lookup_var _ _ = SOME _`)) >>
      disch_then (drule_at (Pat `eval_operand src s = SOME _`)) >>
      disch_then (qspecl_then [`explicit`,`ctx`,`a`,`PG`,
        `<|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>`] mp_tac) >>
      impl_tac >- (gvs []) >>
      disch_then (qx_choosel_then [`J`,`u`,`z`] strip_assume_tac) >>
      qexistsl [`J`,`u`,`z`] >> simp[] >> gen_tac >>
      irule gas_origin_ptr_path_from_no_dead >> first_assum ACCEPT_TAC) >>
  drule (runtime_code_copy_range_origin |> Q.INST [`off` |-> `0`] |> SRULE []) >>
  disch_then (drule_at (Pat `ptr_covers _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `fn_has_code _ _ _`)) >>
  disch_then (drule_at (Pat `allocas_from _ _`)) >>
  disch_then (drule_at (Pat `lookup_var _ _ = SOME _`)) >>
  disch_then (drule_at (Pat `eval_operand src s = SOME _`)) >>
  disch_then (qspecl_then [`explicit`,`ctx`,`PG`,
    `<|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>`] mp_tac) >>
  impl_tac >- gvs[] >>
  disch_then (qx_choosel_then [`J`,`u`,`z`] strip_assume_tac) >>
  qexistsl [`J`,`u`,`z`] >> simp[IN_DIFF] >> conj_tac >-
    (gen_tac >> irule gas_origin_ptr_path_from_no_dead >> first_assum ACCEPT_TAC) >>
  simp[CONJ_COMM]
QED
