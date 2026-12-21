Theory bodyPtrSignedConvertHeaderLoad
Ancestors
  bodyPtrSignedConvertLoad bodyPtrSignedConvertBytesRead exprSimPtrProps
  bodyPtrDefs ptrDiscipline venomState venomInst finite_map

Theorem mload_counted_ghost_frame:
  ~s.vs_halted /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME (mk_inst id MLOAD [Var src] [out]) /\
  ptr_covers G tn src s 32 /\ lookup_var src s = SOME a /\ src <> out /\
  (!i. w2n a <= i /\ i < w2n a + 32 ==> i NOTIN tn.t_mem) /\
  ghost_inv H d cenv cx es G tn s /\ local_ptrs_reserved cenv sa /\
  (!p sz. cenv.ce_return_buf = SOME (PtrVar (Var p) sz) ==> not_fresh_at sa p) /\
  (!p sz. cenv.ce_return_pc = SOME (PtrVar (Var p) sz) ==> not_fresh_at sa p) /\
  (!p. not_fresh_at sa p ==> p <> out) ==>
  ?HG th t.
    gas_path_ptr F D 0 ctx fn PG G tn s 0 HG th (OK t) /\
    op_prov HG (Var out) = NONE /\ op_taint th (Var out) = {} /\
    lookup_var out t = SOME (mload (w2n a) s) /\
    t.vs_inst_idx = SUC s.vs_inst_idx /\
    t = s with <|vs_vars := t.vs_vars; vs_inst_idx := t.vs_inst_idx|> /\
    ghost_inv H d cenv cx es HG th t /\ ghost_kept cenv es sa G tn s HG th /\
    ptr_covers HG th src t 32 /\
    (!p n. p <> out /\ ptr_covers G tn p s n ==> ptr_covers HG th p t n) /\
    (!p. p <> out ==> lookup_var p t = lookup_var p s /\
      FLOOKUP HG p = FLOOKUP G p /\ op_taint th (Var p) = op_taint tn (Var p)) /\
    th.t_mem = tn.t_mem /\ th.t_stor = tn.t_stor /\
    th.t_trans = tn.t_trans /\ th.t_imm = tn.t_imm /\
    t = (update_var out (mload (w2n a) s) s) with
      vs_inst_idx := SUC s.vs_inst_idx
Proof
  strip_tac >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by simp[] >>
  drule_all mload_counted_clean_ambient >>
  disch_then (qspecl_then [`D`,`PG`] strip_assume_tac) >>
  qexistsl_tac [`G'`,`tn'`,`t`] >> simp[] >> conj_tac
  >- (irule ghost_inv_fresh_frame >>
      qexistsl_tac [`G`,`es`,`s`,`sa`,`tn`] >>
      simp[update_var_def, lookup_var_def, FLOOKUP_UPDATE] >> metis_tac[]) >>
  conj_tac >- (simp[ghost_kept_def] >> metis_tac[]) >>
  rpt strip_tac >> gvs[ptr_covers_def, update_var_def, lookup_var_def,
    FLOOKUP_UPDATE] >> metis_tac[]
QED

Theorem ptr_buf_ok_covers:
  ptr_buf_ok cenv e (Var src) G s /\ op_taint tn (Var src) = {} /\
  lookup_var src s = SOME a /\ 0 < n /\
  n <= type_memory_bytes cenv (lowered_value_type cenv e) ==>
  ptr_covers G tn src s n
Proof
  strip_tac >>
  `type_memory_bytes cenv (lowered_value_type cenv e) <> 0` by decide_tac >>
  qpat_x_assum `ptr_buf_ok _ _ _ _ _` mp_tac >>
  simp[ptr_buf_ok_def, eval_operand_def] >> strip_tac >>
  simp[ptr_covers_def] >> goal_assum (drule_at Any) >> decide_tac
QED
