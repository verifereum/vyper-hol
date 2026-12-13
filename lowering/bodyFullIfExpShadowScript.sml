(* The code layout of a ternary, for its compilation and its gas shadow's
   compilation together: the selected arm's and the condition's code on
   both sides, at shadow-related compiler states. *)
Theory bodyFullIfExpShadow
Ancestors
  gasShadow gasShadowState exprSimIfExp exprLoweringProps exprLowering
  emitHelperProps fragExec compileEnv loweringPosts vyperAST loweringStateRelDefs
  gasShadowCompilePure gasShadowCompileBase

Theorem gas_shadow_call[local]:
  gas_shadow_compiles f g /\ gas_shadow_state s ss /\
  f s = (v,u) /\ g ss = (w,su) ==>
  w = v /\ gas_shadow_state u su
Proof
  simp[gas_shadow_compiles_def] >> metis_tac[pairTheory.FST, pairTheory.SND]
QED

(* compile_expr_ifexp_states with the fresh names of its labels and result
   variable. *)
Theorem compile_expr_ifexp_layout[local]:
  !cenv ty t c a b st vv st'.
    compile_expr cenv ty (IfExp t c a b) st = (vv, st') /\
    (!sa sb op. lower_value compile_expr cenv (BaseT BoolT) c sa = (op, sb) ==>
       cs_extends sa sb /\ sa.cs_next_var <= sb.cs_next_var /\
       sa.cs_next_id <= sb.cs_next_id) /\
    (!e sa sb op. (e = a \/ e = b) /\
       lower_value compile_expr cenv ty e sa = (op, sb) ==>
       cs_extends sa sb /\ sa.cs_next_var <= sb.cs_next_var /\
       sa.cs_next_id <= sb.cs_next_id) ==>
    ?cond_op s1 rv tl el xl s5 s6 x6 s7 av s7a aop s8 s9 tx s9a s10 x10 s11 bv
     s11a bop s12 s13 trefs erefs n vs s13a s14 s14a x14 s2 s3 s4.
      fresh_var s1 = (rv,s2) /\
      fresh_label "then" s2 = (tl,s3) /\
      fresh_label "else" s3 = (el,s4) /\
      fresh_label "exit" s4 = (xl,s5) /\
      lower_value compile_expr cenv (BaseT BoolT) c st = (cond_op, s1) /\
      emit_inst JNZ [cond_op; Label tl; Label el] [] s5 = ((), s6) /\
      new_block tl s6 = (x6, s7) /\
      compile_expr cenv ty a s7 = (av, s7a) /\
      compile_ifexp_arm cenv t (lowered_value_type cenv a) av s7a = (aop, s8) /\
      emit_inst ASSIGN [aop] [rv] s8 = ((), s9) /\
      (if is_word_type t then tx = xl /\ s9a = s9
       else fresh_label "then_merge" s9 = (tx, s9a)) /\
      emit_inst JMP [Label tx] [] s9a = ((), s10) /\
      new_block el s10 = (x10, s11) /\
      compile_expr cenv ty b s11 = (bv, s11a) /\
      compile_ifexp_arm cenv t (lowered_value_type cenv b) bv s11a = (bop, s12) /\
      emit_inst ASSIGN [bop] [rv] s12 = ((), s13) /\
      trefs = ifexp_arm_refs cenv t (lowered_value_type cenv a) av /\
      erefs = ifexp_arm_refs cenv t (lowered_value_type cenv b) bv /\
      n = MAX (LENGTH trefs) (LENGTH erefs) /\
      merge_else_edge (pad_refs (Lit 0w) n trefs) (pad_refs (Lit 0w) n erefs) s13 =
        (vs, s13a) /\
      emit_inst JMP [Label xl] [] s13a = ((), s14) /\
      (if is_word_type t then s14a = s14
       else ?x14a s14b s14c.
              new_block tx s14 = (x14a, s14b) /\
              merge_then_edge vs (pad_refs (Lit 0w) n trefs) s14b = ((), s14c) /\
              emit_inst JMP [Label xl] [] s14c = ((), s14a)) /\
      new_block xl s14a = (x14, st') /\
      vv = (if is_word_type t then StackValue t (Var rv)
            else LocatedValue t ((mk_ptr (Var rv) LocMemory) with
                   ptr_refs := merged_refs (pad_refs (Lit 0w) n trefs) vs)) /\
      s5.cs_current_bb = s1.cs_current_bb /\
      s5.cs_current_insts = s1.cs_current_insts /\
      s7.cs_current_bb = tl /\ s11.cs_current_bb = el /\
      st'.cs_current_bb = xl /\ s7.cs_current_insts = [] /\
      s11.cs_current_insts = [] /\ st'.cs_current_insts = [] /\
      s9a.cs_current_bb = s9.cs_current_bb /\
      s9a.cs_current_insts = s9.cs_current_insts /\
      cs_extends s9 s9a /\ cs_extends s13 s13a /\ cs_extends s14 s14a /\
      cs_extends st s1 /\ cs_extends s1 s5 /\ cs_extends s7 s8 /\
      cs_extends s7 s11 /\ cs_extends s11 s12 /\ cs_extends s11 st' /\
      cs_extends s1 st' /\
      st.cs_next_var <= s1.cs_next_var /\ st.cs_next_id <= s1.cs_next_id /\
      s1.cs_next_var <= s7.cs_next_var /\ s1.cs_next_id <= s7.cs_next_id /\
      s1.cs_next_var <= s11.cs_next_var /\ s1.cs_next_id <= s11.cs_next_id /\
      s8.cs_next_id <= st'.cs_next_id /\ s12.cs_next_id <= st'.cs_next_id /\
      !x. not_fresh_at st x ==> x <> rv
Proof
  rpt gen_tac >> strip_tac >>
  drule_all compile_expr_ifexp_layout_full >> strip_tac >>
  qexistsl_tac [`cond_op`, `s1`, `rv`, `tl`, `el`, `xl`, `s5`, `s6`, `x6`,
                `s7`, `av`, `s7a`, `aop`, `s8`, `s9`, `tx`, `s9a`, `s10`,
                `x10`, `s11`, `bv`, `s11a`, `bop`, `s12`, `s13`, `trefs`,
                `erefs`, `n`, `vs`, `s13a`, `s14`, `s14a`, `x14`, `s2`, `s3`, `s4`] >>
  simp[] >>
  qpat_assum `!x. not_fresh_at st x ==> x <> rv`
    (ACCEPT_TAC o SIMP_RULE bool_ss [] o Q.SPEC `rv`)
QED

(* The spine premises pair the condition, arm expression and conversion
   at the real and shadow compiler environments. *)
Theorem ifexp_shadow_code_layout:
  compile_expr cenv ty (IfExp t c a b) st = (vv,st') /\
  compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr (IfExp t c a b)) shadow_st =
    (vv,shadow_st') /\
  gas_shadow_state st shadow_st /\
  fn_has_code st st' func /\ fn_has_code shadow_st shadow_st' shadow_func /\
  local_ptrs_reserved cenv st /\
  (!ty' e. gas_shadow_compiles (compile_expr cenv ty' e)
             (compile_expr (gas_shadow_env T cenv) ty' (gas_shadow_expr e))) /\
  (!ty' e. gas_shadow_compiles (lower_value compile_expr cenv ty' e)
             (lower_value compile_expr (gas_shadow_env T cenv) ty' (gas_shadow_expr e))) /\
  (!rt at av. gas_shadow_compiles (compile_ifexp_arm cenv rt at av)
                (compile_ifexp_arm (gas_shadow_env T cenv) rt at av)) ==>
  ?cop sc shadow_sc sj sn tl el xl rv se shadow_se av sea shadow_sea aop
   sx sy sz sjmp tx s13 s13a s14 trefs erefs n vs.
    lower_value compile_expr cenv (BaseT BoolT) c st = (cop,sc) /\
    lower_value compile_expr (gas_shadow_env T cenv) (BaseT BoolT) (gas_shadow_expr c)
      shadow_st = (cop,shadow_sc) /\
    gas_shadow_state sc shadow_sc /\
    emit_inst JNZ [cop; Label tl; Label el] [] sj = ((),sn) /\
    sj.cs_current_bb = sc.cs_current_bb /\
    sj.cs_current_insts = sc.cs_current_insts /\
    compile_expr cenv ty (if sel then a else b) se = (av,sea) /\
    compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr (if sel then a else b)) shadow_se =
      (av,shadow_sea) /\
    gas_shadow_state se shadow_se /\ gas_shadow_state sea shadow_sea /\
    compile_ifexp_arm cenv t (lowered_value_type cenv (if sel then a else b))
      av sea = (aop,sx) /\
    emit_inst ASSIGN [aop] [rv] sx = ((),sy) /\
    (if sel then
       (if is_word_type t then sjmp = sy else fresh_label "then_merge" sy = (tx,sjmp))
     else sy = s13 /\ sjmp = s13a /\ sz = s14) /\
    (if sel then trefs else erefs) =
      ifexp_arm_refs cenv t (lowered_value_type cenv (if sel then a else b)) av /\
    n = MAX (LENGTH trefs) (LENGTH erefs) /\
    merge_else_edge (pad_refs (Lit 0w) n trefs) (pad_refs (Lit 0w) n erefs) s13 =
      (vs,s13a) /\
    emit_inst JMP [Label (if sel then tx else xl)] [] sjmp = ((),sz) /\
    (if is_word_type t then tx = xl
     else ?old sm sm' sm''.
       new_block tx s14 = (old,sm) /\
       sm.cs_current_bb = tx /\ sm.cs_current_insts = [] /\
       merge_then_edge vs (pad_refs (Lit 0w) n trefs) sm = ((),sm') /\
       emit_inst JMP [Label xl] [] sm' = ((),sm'') /\
       fn_has_code sm sm' func /\ fn_has_code sm' sm'' func) /\
    sy.cs_next_var <= s13.cs_next_var /\ not_fresh_at sx rv /\
    se.cs_current_bb = (if sel then tl else el) /\ se.cs_current_insts = [] /\
    st'.cs_current_bb = xl /\ st'.cs_current_insts = [] /\
    vv = (if is_word_type t then StackValue t (Var rv)
          else LocatedValue t ((mk_ptr (Var rv) LocMemory) with
                 ptr_refs := merged_refs (pad_refs (Lit 0w) n trefs) vs)) /\
    fn_has_code st sc func /\ fn_has_code shadow_st shadow_sc shadow_func /\
    fn_has_code sj sn func /\
    fn_has_code se sea func /\ fn_has_code shadow_se shadow_sea shadow_func /\
    fn_has_code sea sx func /\
    fn_has_code sx sy func /\ fn_has_code sy sz func /\
    fn_has_code sy sjmp func /\ fn_has_code sjmp sz func /\
    local_ptrs_reserved cenv se /\ cs_extends sc st' /\ cs_extends se sx /\
    st.cs_next_var <= sc.cs_next_var /\ st.cs_next_id <= sc.cs_next_id /\
    sc.cs_next_var <= se.cs_next_var /\ sc.cs_next_id <= se.cs_next_id /\
    se.cs_next_var <= sea.cs_next_var /\ se.cs_next_id <= sea.cs_next_id /\
    sx.cs_next_id <= st'.cs_next_id /\ (!x. not_fresh_at st x ==> x <> rv)
Proof
  strip_tac >>
  qpat_assum `compile_expr _ _ (IfExp _ _ _ _) st = _`
    (mp_then (Pos hd) mp_tac compile_expr_ifexp_layout) >>
  (impl_tac >- metis_tac[CONJUNCT2 compile_expr_grows]) >> strip_tac >>
  qpat_assum `compile_expr _ _ (gas_shadow_expr _) _ = _`
  (fn th => mp_then Any (qx_choosel_then
    [`hc`,`h1`,`hr`,`h2`,`ht`,`h3`,`he`,`h4`,`hx`,`h5`,`h6`,`hu6`,
     `h7`,`hv`,`h7a`,`hop`,`h8`,`h9`,`htx`,`h9a`,`h10`,`hu10`,`h11`,`hw`,
     `h11a`,`hbp`,`h12`,`h13`,`htrefs`,`herefs`,`hn`,`hvs`,`h13a`,`h14`,`h14a`,
     `hu14`] strip_assume_tac) compile_expr_ifexp
      (SRULE[gas_shadow_expr_def] th)) >>
  `hc = cond_op /\ gas_shadow_state s1 h1` by metis_tac[gas_shadow_call] >>
  `hr = rv /\ gas_shadow_state s2 h2` by
    metis_tac[gas_shadow_call, gas_shadow_compiles_fresh_var] >>
  `ht = tl /\ gas_shadow_state s3 h3` by
    metis_tac[gas_shadow_call, gas_shadow_compiles_fresh_label] >>
  `he = el /\ gas_shadow_state s4 h4` by
    metis_tac[gas_shadow_call, gas_shadow_compiles_fresh_label] >>
  `hx = xl /\ gas_shadow_state s5 h5` by
    metis_tac[gas_shadow_call, gas_shadow_compiles_fresh_label] >>
  `gas_shadow_state s6 h6` by
    metis_tac[gas_shadow_call, gas_shadow_compiles_emit_inst] >>
  `gas_shadow_state s7 h7` by
    metis_tac[gas_shadow_call, gas_shadow_compiles_new_block] >>
  `hv = av /\ gas_shadow_state s7a h7a` by metis_tac[gas_shadow_call] >>
  qpat_x_assum `compile_ifexp_arm (gas_shadow_env T cenv) t _ hv h7a = _`
    (assume_tac o SIMP_RULE (srw_ss()) [gas_shadow_lowered_value_type]) >>
  qpat_x_assum `compile_ifexp_arm (gas_shadow_env T cenv) t _ hw h11a = _`
    (assume_tac o SIMP_RULE (srw_ss()) [gas_shadow_lowered_value_type]) >>
  `hop = aop /\ gas_shadow_state s8 h8` by
    (qpat_assum `!rt at v. gas_shadow_compiles (compile_ifexp_arm cenv rt at v) _`
       (qspecl_then [`t`, `lowered_value_type cenv a`, `av`] (assume_tac o SRULE[])) >>
     metis_tac[gas_shadow_call]) >>
  `gas_shadow_state s9 h9` by
    metis_tac[gas_shadow_call, gas_shadow_compiles_emit_inst] >>
  `htx = tx /\ gas_shadow_state s9a h9a` by
    (Cases_on `is_word_type t` >> fs[] >>
     metis_tac[gas_shadow_call, gas_shadow_compiles_fresh_label]) >>
  `gas_shadow_state s10 h10` by
    metis_tac[gas_shadow_call, gas_shadow_compiles_emit_inst] >>
  `gas_shadow_state s11 h11` by
    metis_tac[gas_shadow_call, gas_shadow_compiles_new_block] >>
  `hw = bv /\ gas_shadow_state s11a h11a` by metis_tac[gas_shadow_call] >>
  mp_tac ifexp_layout_code_edges >> (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  imp_res_tac (CONJUNCT1 compile_expr_grows) >>
  `ci_mono s7a s8 /\ ci_mono s11a s12 /\ ci_mono h7a h8 /\ ci_mono h11a h12` by
    metis_tac[ci_mono_compile_ifexp_arm, pairTheory.SND] >>
  `fn_has_code s7 s7a func /\ fn_has_code s7a s8 func /\
   fn_has_code s11 s11a func /\ fn_has_code s11a s12 func` by
    (fs[ci_mono_def] >> metis_tac[fn_has_code_split]) >>
  `local_ptrs_reserved cenv s7 /\ local_ptrs_reserved cenv s11` by
    metis_tac[local_ptrs_reserved_next_var, arithmeticTheory.LESS_EQ_TRANS] >>
  `rv = STRING #"%" (toString s1.cs_next_var) /\
   s2.cs_next_var = s1.cs_next_var + 1 /\
   s2.cs_current_bb = s1.cs_current_bb /\ s2.cs_current_insts = s1.cs_current_insts` by
    (qpat_x_assum `fresh_var s1 = (rv,s2)` mp_tac >> simp[fresh_var_def] >> strip_tac >> gvs[]) >>
  imp_res_tac fresh_label_props >> imp_res_tac emit_inst_extends >>
  imp_res_tac new_block_props >>
  `s9a.cs_next_var = s9.cs_next_var` by
    (Cases_on `is_word_type t` >> fs[] >> metis_tac[fresh_label_props]) >>
  `s9.cs_next_var <= s13.cs_next_var` by (fs[ci_mono_def] >> decide_tac) >>
  `not_fresh_at s8 rv /\ not_fresh_at s12 rv` by
    (simp[not_fresh_at_def, ASCIInumbersTheory.toString_11] >> fs[ci_mono_def] >> decide_tac) >>
  `ci_mono h9 h9a` by
    (Cases_on `is_word_type t` >> fs[ci_mono_refl] >>
     metis_tac[ci_mono_fresh_label, pairTheory.SND]) >>
  `ci_mono h13 h13a` by metis_tac[ci_mono_merge_else_edge, pairTheory.SND] >>
  `ci_mono h14 h14a` by
    (Cases_on `is_word_type t` >- fs[ci_mono_refl] >>
     qpat_x_assum `(if is_word_type t then h14a = h14 else _)` mp_tac >>
     simp[] >> strip_tac >>
     `ci_mono h14 s14b /\ ci_mono s14b s14c /\ ci_mono s14c h14a` by
        metis_tac[ci_mono_new_block, ci_mono_merge_then_edge, ci_mono_emit_inst,
                  pairTheory.SND] >> metis_tac[ci_mono_trans]) >>
  `cs_extends h1 h2 /\ cs_extends h2 h3 /\ cs_extends h3 h4 /\ cs_extends h4 h5` by
    metis_tac[cs_extends_fresh_var, cs_extends_fresh_label] >>
  `cs_extends h5 h6 /\ cs_extends h8 h9 /\ cs_extends h9a h10 /\
   cs_extends h12 h13 /\ cs_extends h13a h14` by metis_tac[cs_extends_emit_inst] >>
  `cs_extends h6 h7 /\ cs_extends h10 h11 /\ cs_extends h14a shadow_st'` by
    metis_tac[cs_extends_new_block] >>
  `cs_extends shadow_st h1` by metis_tac[CONJUNCT2 compile_expr_grows] >>
  imp_res_tac (fst (EQ_IMP_RULE (SPEC_ALL ci_mono_def))) >>
  `cs_extends h11a shadow_st' /\ cs_extends h11 shadow_st'` by
    metis_tac[cs_extends_trans] >>
  `cs_extends h7a h11 /\ cs_extends h7 h11` by metis_tac[cs_extends_trans] >>
  `cs_extends h7a shadow_st' /\ cs_extends h1 shadow_st'` by
    metis_tac[cs_extends_trans] >>
  `cs_extends shadow_st h7 /\ cs_extends shadow_st h11` by
    metis_tac[cs_extends_trans] >>
  `fn_has_code shadow_st h1 shadow_func /\
   fn_has_code h7 h7a shadow_func /\ fn_has_code h11 h11a shadow_func` by
    (rpt conj_tac >>
     match_mp_tac (Q.INST [`st0` |-> `shadow_st`, `st'` |-> `shadow_st'`]
       (SPEC_ALL fn_has_code_mid)) >> simp[cs_extends_refl]) >>
  `~not_fresh_at st rv` by
    (qpat_assum `!x. not_fresh_at st x ==> x <> rv`
       (ACCEPT_TAC o SIMP_RULE bool_ss [] o Q.SPEC `rv`)) >>
  qpat_x_assum `vv = (if is_word_type t then _
    else LocatedValue t (_ with ptr_refs := merged_refs _ hvs))` kall_tac >>
  Cases_on `sel`
  >- (qexistsl_tac [`cond_op`, `s1`, `h1`, `s5`, `s6`, `tl`, `el`, `xl`, `rv`,
                   `s7`, `h7`, `av`, `s7a`, `h7a`, `aop`, `s8`, `s9`, `s10`,
                   `s9a`, `tx`, `s13`, `s13a`, `s14`, `trefs`, `erefs`, `n`, `vs`] >>
      simp[] >> Cases_on `is_word_type t` >> fs[]) >>
  qexistsl_tac [`cond_op`, `s1`, `h1`, `s5`, `s6`, `tl`, `el`, `xl`, `rv`,
               `s11`, `h11`, `bv`, `s11a`, `h11a`, `bop`, `s12`, `s13`, `s14`,
               `s13a`, `tx`, `s13`, `s13a`, `s14`, `trefs`, `erefs`, `n`, `vs`] >> simp[]
QED
