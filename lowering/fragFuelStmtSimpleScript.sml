(*
 * Fuel bounds for the statements that contain no other statement: every
 * compile_stmt case except If and For.
 *
 * TOP-LEVEL:
 *   fuel_ok_compile_stmt_simple
 *)

Theory fragFuelStmtSimple
Ancestors
  fragFuel fragFuelContextBase fragFuelContext fragFuelStmtBase
  fragFuelStmtHelpers fragFuelExpr fragFuelExprCfn fragFuelExprHelpers
  fragFuelAbi stmtLowering exprLowering compileEnv emitHelper context
  venomInst
Libs
  fragFuelLib

Theorem fuel_ok_stmt_annassign[local]:
  !cenv lctx ty id vtyp e Wv E.
    cenv_ptrs_in Wv cenv ==>
    fuel_ok Wv {} E (compile_stmt cenv lctx ty (AnnAssign id vtyp e))
Proof
  rpt gen_tac >> strip_tac >> simp_tac std_ss [compile_stmt_def] >>
  Cases_on `FLOOKUP cenv.ce_vars id` >>
  TRY (rename1 `SOME x` >> Cases_on `x`) >>
  simp_tac (srw_ss()) [] >>
  fuel_auto [fuel_ok_emit_local_alloca, fuel_ok_compile_expr_cb,
             fuel_ok_unwrap_value, fuel_ok_emit_void_any,
             fuel_ok_compile_assign_value] >>
  simp[is_terminator_def]
QED

(* Cutting the jumps is sufficient to recover the compile-state invariants. *)
Theorem stmt_slot_loop_structure[local]:
  !prefix cnt (action:string -> unit compiler) st r fin.
    (!ctr. fuel_ok {} {} {} (action ctr)) /\
    (do lp <- begin_slot_loop prefix cnt;
        action (FST lp); end_slot_loop lp od) st = (r,fin) ==>
    cs_extends st fin /\ st.cs_next_var <= fin.cs_next_var /\
    (cs_no_phi st ==> cs_no_phi fin)
Proof
  rpt gen_tac >> strip_tac >>
  `!ctr. fuel_ok UNIV {} UNIV (action ctr)` by
    (gen_tac >> irule fuel_ok_mono >> qexistsl_tac [`{}`, `{}`, `{}`] >> simp[]) >>
  `fuel_ok UNIV {} UNIV
    (do lp <- begin_slot_loop prefix cnt;
        action (FST lp); end_slot_loop lp od)` suffices_by metis_tac[fuel_ok_def] >>
  simp_tac bool_ss [begin_slot_loop_def, LET_THM, comp_ignore_bind_def,
    comp_bind_assoc, comp_bind_return, pairTheory.UNCURRY, end_slot_loop_def] >>
  fuel_auto [fuel_ok_emit_op, fuel_ok_emit_inst_jmp, fuel_ok_emit_inst_jnz,
             fuel_ok_emit_inst] >>
  simp[pred_setTheory.INSERT_UNIV, is_terminator_def]
QED

(* Name the body boundaries without opening the body action. *)
Theorem stmt_slot_loop_cuts[local]:
  !prefix cnt (action:string -> unit compiler) st r fin.
    (do lp <- begin_slot_loop prefix cnt;
        action (FST lp); end_slot_loop lp od) st = (r,fin) ==>
    ?hdr bl exit ctr lt done tmp a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
      b0 b1 a12 a13 a14.
      fresh_label (prefix ++ "_cond") st = (hdr,a1) /\
      fresh_label (prefix ++ "_body") a1 = (bl,a2) /\
      fresh_label (prefix ++ "_exit") a2 = (exit,a3) /\
      fresh_var a3 = (ctr,a4) /\
      emit_inst ASSIGN [Lit 0w] [ctr] a4 = ((),a5) /\
      emit_inst JMP [Label hdr] [] a5 = ((),a6) /\
      new_block hdr a6 = (a6.cs_current_bb,a7) /\
      emit_op LT [Var ctr; cnt] a7 = (Var lt,a8) /\
      emit_op ISZERO [Var lt] a8 = (Var done,a9) /\
      emit_inst JNZ [Var done; Label exit; Label bl] [] a9 = ((),a10) /\
      new_block bl a10 = (a10.cs_current_bb,b0) /\
      action ctr b0 = ((),b1) /\
      emit_op ADD [Var ctr; Lit 1w] b1 = (Var tmp,a12) /\
      emit_inst ASSIGN [Var tmp] [ctr] a12 = ((),a13) /\
      emit_inst JMP [Label hdr] [] a13 = ((),a14) /\
      new_block exit a14 = (a14.cs_current_bb,fin) /\
      a4.cs_blocks = st.cs_blocks /\ a4.cs_current_bb = st.cs_current_bb /\
      a4.cs_current_insts = st.cs_current_insts /\
      ctr = STRING #"%" (toString st.cs_next_var) /\
      lt = STRING #"%" (toString a7.cs_next_var) /\
      done = STRING #"%" (toString a8.cs_next_var) /\
      tmp = STRING #"%" (toString b1.cs_next_var) /\
      a7.cs_next_var = st.cs_next_var + 1 /\
      a8.cs_next_var = st.cs_next_var + 2 /\
      b0.cs_next_var = st.cs_next_var + 3
Proof
  rpt gen_tac >>
  simp_tac bool_ss [begin_slot_loop_def, LET_THM, comp_ignore_bind_def,
    comp_bind_assoc, comp_bind_return, pairTheory.UNCURRY, end_slot_loop_def] >>
  simp[comp_bind_def, comp_return_def, LET_THM] >>
  rpt (pairarg_tac >> gvs[]) >>
  gvs[new_block_def, emit_op_def, emit_inst_def, comp_bind_def,
      comp_ignore_bind_def, comp_return_def, fresh_id_def, fresh_var_def,
      fresh_label_def, emit_def]
QED

(* The entry and latch code flank an opaque, closed body fragment. *)
Theorem stmt_slot_loop_layout[local]:
  !prefix cnt (action:string -> unit compiler) st r fin.
    (!ctr. fuel_ok {} {} {} (action ctr)) /\
    (do lp <- begin_slot_loop prefix cnt;
        action (FST lp); end_slot_loop lp od) st = (r,fin) ==>
    cs_extends st fin /\ st.cs_next_var <= fin.cs_next_var /\
    (cs_no_phi st ==> cs_no_phi fin) /\
    ?b0 b1 K ctr hdr bl exit lt done tmp.
      frag_fuel {} {} {} b0 b1 K /\
      b0.cs_current_bb = bl /\ b0.cs_current_insts = [] /\
      var_below b0.cs_next_var ctr /\ ctr <> lt /\ ctr <> done /\
      (!N. N <= st.cs_next_var ==>
           N <= b0.cs_next_var /\ ~var_below N ctr /\ ~var_below N lt /\
           ~var_below N done /\ ~var_below N tmp) /\
      (!t. at_point fin t <=> t.vs_current_bb = exit /\ t.vs_inst_idx = 0) /\
      (!fn. fn_has_code st fin fn ==>
        ?id0 idJ id1 id2 id3 id4 id5 id6 cb.
          lookup_block hdr fn.fn_blocks = SOME cb /\
          cb.bb_instructions =
            [mk_inst id1 LT [Var ctr; cnt] [lt];
             mk_inst id2 ISZERO [Var lt] [done];
             mk_inst id3 JNZ [Var done; Label exit; Label bl] []] /\
          fn_has_code b0 b1 fn /\
          (!s. at_point st s ==>
            ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
              get_instruction bb s.vs_inst_idx =
                SOME (mk_inst id0 ASSIGN [Lit 0w] [ctr]) /\
              get_instruction bb (SUC s.vs_inst_idx) =
                SOME (mk_inst idJ JMP [Label hdr] [])) /\
          (!s. at_point b1 s ==>
            ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
              get_instruction bb s.vs_inst_idx =
                SOME (mk_inst id4 ADD [Var ctr; Lit 1w] [tmp]) /\
              get_instruction bb (SUC s.vs_inst_idx) =
                SOME (mk_inst id5 ASSIGN [Var tmp] [ctr]) /\
              get_instruction bb (SUC (SUC s.vs_inst_idx)) =
                SOME (mk_inst id6 JMP [Label hdr] [])))
Proof
  rpt gen_tac >> strip_tac >>
  drule_all stmt_slot_loop_structure >> strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  drule stmt_slot_loop_cuts >> strip_tac >>
  qpat_x_assum `!x. fuel_ok {} {} {} (action x)` (qspec_then `ctr` mp_tac) >>
  pure_rewrite_tac[fuel_ok_def] >>
  disch_then (qspecl_then [`b0`,`()`,`b1`] mp_tac) >> impl_tac >- simp[] >>
  strip_tac >>
  `cs_extends st a4` by (irule cs_extends_same_block >> simp[]) >>
  `cs_extends a4 a5` by metis_tac[fragExecTheory.cs_extends_emit_inst] >>
  `cs_extends st a5` by metis_tac[cs_extends_trans] >>
  `b0.cs_current_bb = bl /\ b0.cs_current_insts = []` by
    (qpat_x_assum `new_block _ _ = (_,b0)` mp_tac >> simp[new_block_def] >>
     disch_then (SUBST1_TAC o SYM) >> simp[]) >>
  `!t. at_point fin t <=> t.vs_current_bb = exit /\ t.vs_inst_idx = 0` by
    (qpat_x_assum `new_block _ _ = (_,fin)` mp_tac >> simp[new_block_def] >>
     disch_then (SUBST1_TAC o SYM) >> simp[at_point_def]) >>
  qexistsl_tac [`b0`,`b1`,`Kb`,`ctr`,`hdr`,`bl`,`exit`,`lt`,`done`,`tmp`] >>
  simp[var_below_def, ASCIInumbersTheory.toString_inj] >>
  rpt strip_tac >>
  drule_all fragFuelLoopDynarrayTheory.dynarray_loop_intervals >> strip_tac >>
  `cs_extends a5 a6` by metis_tac[fragExecTheory.cs_extends_emit_inst] >>
  `cs_extends a4 a6` by metis_tac[cs_extends_trans] >>
  `fn_has_code a4 a6 fn` by
    (qspecl_then [`st`,`a4`,`a6`,`fn`] mp_tac fragExecTheory.fn_has_code_split >> simp[]) >>
  drule_all fragFuelLoopDynarrayTheory.dynarray_condition_code >> strip_tac >>
  qmatch_asmsub_abbrev_tac `lookup_block hdr fn.fn_blocks = SOME cb` >>
  qexistsl_tac [`a4.cs_next_id`,`a5.cs_next_id`,`a7.cs_next_id`,
    `a8.cs_next_id`,`a9.cs_next_id`,`b1.cs_next_id`,`a12.cs_next_id`,
    `a13.cs_next_id`,`cb`] >>
  simp[Abbr `cb`] >> conj_tac
  >- (rpt strip_tac >>
      `at_point a4 s` by fs[at_point_def] >>
      drule_all fragFuelLoopDynarrayTheory.dynarray_init_code >> simp[]) >>
  rpt strip_tac >>
  drule_all fragFuelLoopDynarrayTheory.dynarray_increment_code >> simp[]
QED

(* A failed header comparison has the same result at every fuel. *)
Theorem stmt_slot_loop_missing_count[local]:
  !G ctx fn s bb id ctr cnt lt Q.
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME (mk_inst id LT [Var ctr; cnt] [lt]) /\
    eval_operand cnt s = NONE ==>
    fuel_outcome G ctx fn s 0 Q
Proof
  rpt strip_tac >>
  `!f. run_from f ctx fn s = Error "undefined operand"` suffices_by
    simp[fuel_outcome_def] >>
  `~is_terminator (mk_inst id LT [Var ctr; cnt] [lt]).inst_opcode` by
    simp[mk_inst_def, is_terminator_def] >>
  `!f. step_inst f ctx (mk_inst id LT [Var ctr; cnt] [lt]) s =
       Error "undefined operand"` by
    (gen_tac >>
     (* LT is the twelfth opcode equation. *)
     simp[venomExecSemanticsTheory.step_inst_non_invoke,
          el 12 (CONJUNCTS venomExecSemanticsTheory.step_inst_base_opcode_eqs),
          venomExecSemanticsTheory.exec_pure2_def, mk_inst_def] >>
     Cases_on `eval_operand (Var ctr) s` >> simp[]) >>
  drule_all run_from_nonterm >> simp[]
QED

(* Compose the initialization and the counted rounds, framing the caller at
   its cutoff and preserving the count and counter at the body cutoff. *)
Theorem stmt_slot_loop_runtime[local]:
  !cnt st fin b0 b1 kb ctr hdr bl exit lt done tmp.
    frag_fuel {} {} {} b0 b1 kb /\
    b0.cs_current_bb = bl /\ b0.cs_current_insts = [] /\
    var_below b0.cs_next_var ctr /\ ctr <> lt /\ ctr <> done /\
    (!N. N <= st.cs_next_var ==>
         N <= b0.cs_next_var /\ ~var_below N ctr /\ ~var_below N lt /\
         ~var_below N done /\ ~var_below N tmp) /\
    (!t. at_point fin t <=> t.vs_current_bb = exit /\ t.vs_inst_idx = 0) /\
    (!fn. fn_has_code st fin fn ==>
      ?id0 idJ id1 id2 id3 id4 id5 id6 cb.
        lookup_block hdr fn.fn_blocks = SOME cb /\
        cb.bb_instructions =
          [mk_inst id1 LT [Var ctr; cnt] [lt];
           mk_inst id2 ISZERO [Var lt] [done];
           mk_inst id3 JNZ [Var done; Label exit; Label bl] []] /\
        fn_has_code b0 b1 fn /\
        (!s. at_point st s ==>
          ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
            get_instruction bb s.vs_inst_idx =
              SOME (mk_inst id0 ASSIGN [Lit 0w] [ctr]) /\
            get_instruction bb (SUC s.vs_inst_idx) =
              SOME (mk_inst idJ JMP [Label hdr] [])) /\
        (!s. at_point b1 s ==>
          ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
            get_instruction bb s.vs_inst_idx =
              SOME (mk_inst id4 ADD [Var ctr; Lit 1w] [tmp]) /\
            get_instruction bb (SUC s.vs_inst_idx) =
              SOME (mk_inst id5 ASSIGN [Var tmp] [ctr]) /\
            get_instruction bb (SUC (SUC s.vs_inst_idx)) =
              SOME (mk_inst id6 JMP [Label hdr] []))) /\
    (!x. cnt = Var x ==> var_below st.cs_next_var x) /\ (!l. cnt <> Label l) ==>
    !Wv E. frag_fuel Wv {} E st fin (1 + dimword(:256) * (kb + 2))
Proof
  rpt gen_tac >> strip_tac >> simp[frag_fuel_def] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!fn. fn_has_code st fin fn ==> _` drule >> strip_tac >>
  qpat_x_assum `!s. at_point st s ==> _` drule >> strip_tac >>
  qpat_assum `!N. N <= st.cs_next_var ==> _`
    (qspec_then `st.cs_next_var` (strip_assume_tac o SIMP_RULE (srw_ss()) [])) >>
  qpat_x_assum `!N. N <= st.cs_next_var ==> _` drule >> strip_tac >>
  `!x. cnt = Var x ==> var_below b0.cs_next_var x /\
     x <> lt /\ x <> done /\ x <> ctr /\ x <> tmp` by
    (rpt strip_tac >>
     `var_below st.cs_next_var x` by metis_tac[] >>
     fs[var_below_def] >> metis_tac[arithmeticTheory.LESS_LESS_EQ_TRANS]) >>
  qabbrev_tac `H = \w i t. t.vs_current_bb = hdr /\ t.vs_inst_idx = 0 /\
      lookup_var ctr t = SOME (n2w i) /\
      eval_operand cnt t = w /\ vars_kept N Wv s t` >>
  qabbrev_tac `Q = \t. t.vs_current_bb = exit /\ t.vs_inst_idx = 0 /\
      vars_kept N Wv s t` >>
  `fuel_outcome G ctx fn s 1 (H (eval_operand cnt s) 0)` by
    (qunabbrev_tac `H` >> BETA_TAC >>
     irule fragFuelLoopDynarrayTheory.dynarray_initialize_outcome >>
     simp[] >> metis_tac[]) >>
  drule fuel_outcome_compose >>
  disch_then (qspecl_then [`Q`, `dimword(:256) * (kb + 2)`] mp_tac) >>
  impl_tac
  >- (qx_gen_tac `t` >> strip_tac >> Cases_on `eval_operand cnt s`
      >- (qexists_tac `0` >> simp[] >> fs[Abbr `H`] >>
          irule stmt_slot_loop_missing_count >>
          simp[get_instruction_def] >> qexistsl_tac [`cnt`,`ctr`,`id1`,`lt`] >> simp[]) >>
      rename1 `H (SOME w) 0 t` >>
      qabbrev_tac `n = w2n w` >>
      `n < dimword(:256) /\ n2w n = w` by simp[Abbr `n`, wordsTheory.w2n_lt] >>
      `!i u. i <= n /\ H (SOME w) i u ==>
         ?j. j <= kb + 2 /\
             fuel_outcome G ctx fn u j (\v. Q v \/ (i < n /\ H (SOME w) (i + 1) v))` by
        (rpt gen_tac >> strip_tac >>
         qunabbrev_tac `Q` >> qunabbrev_tac `H` >> BETA_TAC >>
         qpat_x_assum `n2w n = w` (SUBST_ALL_TAC o SYM) >>
         irule fragFuelLoopDynarrayTheory.dynarray_round_outcome >> fs[] >>
         qexistsl_tac [`done`,`id1`,`id2`,`id3`,`id4`,`id5`,`id6`,
           `lt`,`b0`,`b1`,`tmp`] >> simp[]) >>
      irule fragFuelLoopDynarrayTheory.dynarray_counted_iteration >>
      qexistsl_tac [`H (SOME w)`,`ctr`,`n`] >> simp[] >>
      conj_tac >- simp[Abbr `H`] >> qexists_tac `0` >> simp[]) >>
  strip_tac >> qexists_tac `j` >> simp[] >>
  irule fuel_outcome_weaken >> goal_assum (drule_at Any) >> simp[Abbr `Q`]
QED

Theorem fuel_okS_stmt_slot_loop[local]:
  !prefix cnt (body:string -> unit compiler).
    (!ctr. fuel_ok {} {} {} (body ctr)) ==>
    !Wv E. fuel_okS (\st. (!x. cnt = Var x ==> var_below st.cs_next_var x) /\
                         (!l. cnt <> Label l)) Wv {} E
      (do lp <- begin_slot_loop prefix cnt;
          body (FST lp);
          end_slot_loop lp od)
Proof
  rpt gen_tac >> strip_tac >> pure_rewrite_tac[fuel_okS_def] >> BETA_TAC >>
  rpt gen_tac >> strip_tac >> drule_all stmt_slot_loop_layout >> strip_tac >>
  simp[] >> drule_all stmt_slot_loop_runtime >> metis_tac[]
QED

Theorem assign_clear_slot_words_fuel[local]:
  !n slot off store_op Wv E. (store_op = SSTORE \/ store_op = TSTORE) ==>
    fuel_ok Wv {} E (clear_slot_words store_op slot off n)
Proof
  Induct >> rpt gen_tac >> strip_tac >> simp[clear_slot_words_def, fuel_ok_return] >>
  fuel_auto [fuel_ok_emit_op, fuel_ok_emit_void] >>
  simp[is_terminator_def]
QED

Theorem assign_clear_slots_fuel_from_loop[local]:
  (!prefix (count:256 word) (body:string -> unit compiler).
     (!ctr. fuel_ok {} {} {} (body ctr)) ==>
     !Wv E. fuel_ok Wv {} E
       (do lp <- begin_slot_loop prefix (Lit count);
           body (FST lp);
           end_slot_loop lp od)) ==>
  ((!cenv slot ty store_op Wv E.
      (store_op = SSTORE \/ store_op = TSTORE) ==>
      fuel_ok Wv {} E (compile_store_empty_slots cenv slot ty store_op)) /\
   (!cenv slot tys off store_op Wv E.
      (store_op = SSTORE \/ store_op = TSTORE) ==>
      fuel_ok Wv {} E (compile_clear_slot_members cenv slot tys off store_op)))
Proof
  disch_tac >> ho_match_mp_tac compile_store_empty_slots_ind >> rpt conj_tac >>
  rpt (gen_tac ORELSE disch_tac) >>
  simp[Once compile_store_empty_slots_def, LET_THM, fuel_ok_return]
  >- (`!dst Wv E. fuel_ok Wv {} E (emit_void store_op [dst; Lit 0w])` by
        (rpt gen_tac >> irule fuel_ok_emit_void >> gvs[is_terminator_def]) >>
      IF_CASES_TAC >- simp[] >>
      IF_CASES_TAC
      >- (IF_CASES_TAC >- (irule assign_clear_slot_words_fuel >> first_assum ACCEPT_TAC) >>
          qpat_assum `!prefix count body. _`
            (qspecl_then [`"clear_words"`, `n2w (type_memory_bytes cenv ty DIV 32)`,
              `\ctr. do dst <- emit_op ADD [slot; Var ctr];
                        emit_void store_op [dst; Lit 0w] od`] mp_tac) >>
          impl_tac >- (fuel_auto [fuel_ok_emit_op] >> simp[is_terminator_def]) >>
          disch_then (qspecl_then [`Wv`, `E`] mp_tac) >>
          simp[comp_ignore_bind_def, comp_bind_assoc]) >>
      IF_CASES_TAC >- simp[fuel_ok_emit_void_any] >>
      (* Specialize the induction hypotheses without splitting the store opcode. *)
      qpat_x_assum `store_op = SSTORE \/ _` mp_tac >>
      Cases_on `ty` >> gvs[fuel_ok_emit_void_any] >>
      TRY (rename1 `ArrayT _ bd` >> Cases_on `bd` >> gvs[fuel_ok_emit_void_any]) >>
      disch_tac >>
      TRY (rename1 `fuel_ok _ {} _ (compile_clear_slot_members _ _ _ _ _)` >>
           first_assum irule >> first_assum ACCEPT_TAC) >>
      rename1 `is_abi_dynamic cenv.ce_struct_fields (ArrayT elem (Fixed n))` >>
      `!dst. fuel_ok {} {} {} (compile_store_empty_slots cenv dst elem store_op)` by
        (gen_tac >> first_assum irule >> first_assum ACCEPT_TAC) >>
      qpat_assum `!prefix count body. _`
        (qspecl_then [`"clear_elements"`, `n2w n`,
          `\ctr. do off <- emit_op MUL [Var ctr; Lit (n2w (type_memory_bytes cenv elem DIV 32))];
                    dst <- emit_op ADD [slot; off];
                    compile_store_empty_slots cenv dst elem store_op od`] mp_tac) >>
      impl_tac >- (fuel_auto [fuel_ok_emit_op] >> simp[is_terminator_def]) >>
      disch_then (qspecl_then [`Wv`, `E`] mp_tac) >>
      simp[comp_ignore_bind_def, comp_bind_assoc]) >>
  qpat_x_assum `(∀slot Wv E. _) ∧ _` strip_assume_tac >>
  fuel_auto [fuel_ok_emit_op] >> simp[is_terminator_def] >>
  first_assum irule >> first_assum ACCEPT_TAC
QED

Theorem assign_slot_loop_fuel[local]:
  !prefix (count_w:256 word) (body:string -> unit compiler).
    (!ctr. fuel_ok {} {} {} (body ctr)) ==>
    !Wv E. fuel_ok Wv {} E
      (do lp <- begin_slot_loop prefix (Lit count_w);
          body (FST lp);
          end_slot_loop lp od)
Proof
  qx_genl_tac [`pfx`, `w`, `action`] >> strip_tac >>
  mp_tac (Q.SPECL [`pfx`, `Lit w`, `action`] fuel_okS_stmt_slot_loop) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  simp[fuel_ok_def, fuel_okS_def] >> metis_tac[]
QED

Theorem assign_clear_slots_fuel[local]:
  !cenv slot ty store_op Wv E. (store_op = SSTORE \/ store_op = TSTORE) ==>
    fuel_ok Wv {} E (compile_store_empty_slots cenv slot ty store_op)
Proof
  mp_tac assign_clear_slots_fuel_from_loop >> simp[assign_slot_loop_fuel] >>
  disch_then (ACCEPT_TAC o CONJUNCT1)
QED

Theorem fuel_ok_stmt_assign_base[local]:
  !cenv lctx ty bt e Wv E.
    fuel_ok Wv {} E (compile_stmt cenv lctx ty (Assign (BaseTarget bt) e))
Proof
  rpt gen_tac >> simp_tac std_ss [compile_stmt_def] >>
  match_mp_tac fuel_ok_if >> conj_tac
  >- (disch_tac >> match_mp_tac fuel_ok_bind0 >> conj_tac
      >- MATCH_ACCEPT_TAC fuel_ok_compile_get_target_ptr_ce >>
      qx_gen_tac `tgt` >> PairCases_on `tgt` >>
      simp[LET_THM] >>
      fuel_auto [fuel_ok_compile_store_at_loc, assign_clear_slots_fuel] >>
      IF_CASES_TAC >> simp[]) >>
  disch_tac >>
  simp_tac (srw_ss()) [LET_THM, comp_bind_return] >>
  fuel_auto [fuel_ok_compile_expr_cb, fuel_ok_compile_snapshot_vv,
             fuel_ok_compile_get_target_ptr_ce, fuel_ok_unwrap_value] >>
  BasicProvers.TOP_CASE_TAC
  >- (irule fuel_ok_emit_void_any >> simp[]) >>
  fuel_auto [fuel_ok_compile_assign_value]
QED

Theorem fuel_ok_stmt_assign_tuple[local]:
  !cenv lctx ty ts e Wv E.
    fuel_ok Wv {} E (compile_stmt cenv lctx ty (Assign (TupleTarget ts) e))
Proof
  rpt gen_tac >> simp_tac std_ss [compile_stmt_def] >>
  fuel_auto [fuel_ok_compile_expr_cb, fuel_ok_unwrap_value,
             fuel_ok_compile_tuple_unpack]
QED

Theorem fuel_ok_stmt_augassign[local]:
  !cenv lctx ty tty bt bop e Wv E.
    fuel_ok Wv {} E (compile_stmt cenv lctx ty (AugAssign tty bt bop e))
Proof
  rpt gen_tac >> simp_tac std_ss [compile_stmt_def] >>
  fuel_auto [fuel_ok_compile_get_target_ptr_ce] >>
  BasicProvers.TOP_CASE_TAC
  >- (irule fuel_ok_emit_void_any >> simp[]) >>
  BasicProvers.TOP_CASE_TAC >> simp_tac (srw_ss()) [comp_bind_return] >>
  fuel_auto [fuel_ok_emit_op, fuel_ok_emit_void_any,
             fuel_ok_compile_ptr_load, fuel_ok_compile_ptr_store,
             fuel_ok_lower_value_compile_expr, fuel_ok_compile_binop] >>
  simp[is_terminator_def]
QED

Theorem fuel_ok_compile_revert_with_custom_error[local]:
  !cenv err Wv E.
    fuel_ok Wv {} E (compile_revert_with_custom_error cenv err)
Proof
  rpt gen_tac >> Cases_on `err` >> rename1 `CustomError id pos kw` >>
  simp_tac std_ss [compile_revert_with_custom_error_def, LET_THM] >>
  Cases_on `cenv.ce_error_info (nsid_to_string id)` >>
  simp_tac (srw_ss()) []
  >- (irule fuel_ok_emit_inst_any >> simp[]) >>
  fuel_auto [fuel_ok_emit_inst_any, fuel_ok_emit_op, fuel_ok_emit_void_any,
             fuel_ok_compile_alloc_buffer,
             fuel_ok_compile_ext_call_args, fuel_ok_compile_expr_cb,
             fuel_ok_compile_abi_encode_values_to_buf] >>
  simp[is_terminator_def]
QED

Theorem fuel_ok_stmt_assert[local]:
  !cenv lctx ty c r Wv E.
    fuel_ok Wv {} E (compile_stmt cenv lctx ty (Assert c r))
Proof
  rpt gen_tac >> Cases_on `r` >> simp_tac std_ss [compile_stmt_def] >>
  fuel_auto [fuel_ok_lower_value_compile_expr, fuel_ok_emit_inst_jnz,
             fuel_ok_emit_inst_any, fuel_ok_compile_empty_revert,
             fuel_ok_compile_reason_message,
             fuel_ok_compile_revert_with_reason,
             fuel_ok_compile_revert_with_custom_error] >>
  simp[is_terminator_def]
QED

Theorem fuel_ok_stmt_raise[local]:
  !cenv lctx ty r Wv E.
    fuel_ok Wv {} E (compile_stmt cenv lctx ty (Raise r))
Proof
  rpt gen_tac >> Cases_on `r` >> simp_tac std_ss [compile_stmt_def] >>
  fuel_auto [fuel_ok_emit_inst_any, fuel_ok_compile_empty_revert,
             fuel_ok_compile_reason_message,
             fuel_ok_compile_revert_with_reason,
             fuel_ok_compile_revert_with_custom_error] >>
  simp[is_terminator_def]
QED

Theorem fuel_ok_stmt_log[local]:
  !cenv lctx ty ev args Wv E.
    fuel_ok Wv {} E (compile_stmt cenv lctx ty (Log ev args))
Proof
  rpt gen_tac >> simp_tac std_ss [compile_stmt_def, LET_THM] >>
  Cases_on `cenv.ce_event_info (nsid_to_string ev)`
  >- (simp_tac (srw_ss()) [] >> irule fuel_ok_emit_inst_any >> simp[]) >>
  rename1 `SOME x` >> PairCases_on `x` >> simp_tac (srw_ss()) [] >>
  fuel_auto [fuel_ok_emit_inst_any, fuel_ok_emit_op,
             fuel_ok_compile_ext_call_args, fuel_ok_compile_expr_cb,
             fuel_ok_compile_log_saved_topics, fuel_ok_compile_alloc_buffer,
             fuel_ok_compile_abi_encode_values_to_buf] >>
  simp[is_terminator_def]
QED

Theorem fuel_ok_stmt_return_none[local]:
  !cenv lctx ty Wv E.
    stmt_exits_in E cenv lctx ==>
    fuel_ok Wv {} E (compile_stmt cenv lctx ty (Return NONE))
Proof
  rpt gen_tac >> strip_tac >> simp_tac std_ss [compile_stmt_def] >>
  Cases_on `cenv.ce_nonreentrant` >> rename1 `(a, rest)` >>
  PairCases_on `rest` >>
  PURE_REWRITE_TAC [LET_THM] >> CONV_TAC (DEPTH_CONV pairLib.GEN_BETA_CONV) >>
  Cases_on `cenv.ce_ctor_exit_label` >>
  Cases_on `cenv.ce_return_pc` >>
  simp_tac (srw_ss()) [] >>
  TRY BasicProvers.TOP_CASE_TAC >> simp_tac (srw_ss()) [] >>
  FIRST [irule fuel_ok_emit_inst_jmp >> fs[stmt_exits_in_def],
         fuel_auto [fuel_ok_compile_return_unlock, fuel_ok_emit_op,
                    fuel_ok_context_storage, fuel_ok_emit_inst_any] >>
         simp[is_terminator_def]]
QED

Theorem fuel_ok_stmt_return_some[local]:
  !cenv lctx ty e Wv E.
    fuel_ok Wv {} E (compile_stmt cenv lctx ty (Return (SOME e)))
Proof
  rpt gen_tac >> simp_tac std_ss [compile_stmt_def] >>
  match_mp_tac fuel_ok_bind0 >> conj_tac
  >- simp[fuel_ok_lower_value_compile_expr] >>
  gen_tac >> BETA_TAC >>
  Cases_on `cenv.ce_nonreentrant` >> rename1 `(nr,rest)` >>
  PairCases_on `rest` >>
  Cases_on `cenv.ce_return_pc` >> simp_tac (srw_ss()) [] >>
  TRY BasicProvers.TOP_CASE_TAC >> simp_tac (srw_ss()) [] >>
  simp_tac std_ss
    [SIMP_RULE (srw_ss()) [compile_bytestring_rounded_len_def, comp_bind_assoc,
                          comp_bind_return] compile_external_inf_return_def] >>
  fuel_auto [fuel_ok_emit_op, fuel_ok_compile_internal_return_from_env,
             fuel_ok_compile_alloc_buffer, fuel_ok_compile_return_unlock,
             CONJUNCT1 fuel_ok_arith_basic, fuel_ok_compile_alloc_dynamic,
             fuel_ok_compile_abi_encode_to_buf, fuel_ok_emit_void_any, fuel_ok_emit_inst_any,
             CONJUNCT1 fuel_ok_typed_memory_family,
             fuel_ok_context_storage, fuel_ok_compile_external_return] >>
  simp[fuel_ok_compile_external_return, is_terminator_def]
QED

Theorem fuel_ok_append_target_reference[local]:
  !cenv tgt Wv E.
    fuel_ok Wv {} E (compile_target_reference compile_expr cenv tgt)
Proof
  pure_rewrite_tac [fuel_ok_def] >> rpt gen_tac >> disch_tac >>
  `compile_get_target_ptr compile_expr cenv tgt st = (FST x,st')` by
    simp[compile_get_target_ptr_def, comp_bind_def, comp_return_def] >>
  mp_tac (Q.SPECL [`cenv`, `tgt`, `Wv`, `E`] fuel_ok_compile_get_target_ptr_ce) >>
  pure_rewrite_tac [fuel_ok_def] >> disch_then (drule_then ACCEPT_TAC)
QED

Theorem fuel_ok_append_recheck_target[local]:
  !cenv ancestors Wv E.
    fuel_ok Wv {} E (compile_recheck_target cenv ancestors)
Proof
  Induct_on `ancestors` >> rpt gen_tac
  >- simp[compile_recheck_target_def, fuel_ok_return] >>
  PairCases_on `h` >> simp_tac std_ss [compile_recheck_target_def] >>
  first_x_assum (fn ih =>
    fuel_auto [ih, fuel_ok_compile_ptr_load, fuel_ok_emit_op, fuel_ok_emit_void]) >>
  simp[is_terminator_def]
QED

Theorem fuel_ok_stmt_append[local]:
  !cenv lctx ty tgt e Wv E.
    fuel_ok Wv {} E (compile_stmt cenv lctx ty (Append tgt e))
Proof
  rpt gen_tac >> simp_tac std_ss [compile_stmt_def] >>
  match_mp_tac fuel_ok_bind0 >> conj_tac
  >- simp[fuel_ok_append_target_reference] >>
  qx_gen_tac `r` >> BETA_TAC >> Cases_on `r` >>
  simp_tac std_ss [LET_THM, pairTheory.UNCURRY, comp_bind_return] >>
  fuel_auto [fuel_ok_compile_expr_cb, fuel_ok_unwrap_value, fuel_ok_append_recheck_target,
             fuel_ok_compile_alloc_buffer, fuel_ok_compile_store_memory,
             fuel_ok_compile_dynarray_append]
QED

(* Later actions can extend the state without changing the count's allocation. *)
Theorem stmt_count_next_stable[local]:
  !cnt. next_stable (\st. (!x. cnt = Var x ==> var_below st.cs_next_var x) /\
                         (!l. cnt <> Label l))
Proof
  rw[next_stable_def] >> metis_tac[var_below_le]
QED

Theorem fuel_ok_emit_count_bind[local]:
  !opc ops k Wv E.
    ~is_terminator opc /\ opc <> PHI /\
    (!cnt. fuel_okS (\st. (!x. cnt = Var x ==> var_below st.cs_next_var x) /\
                         (!l. cnt <> Label l)) Wv {} E (k cnt)) ==>
    fuel_ok Wv {} E (comp_bind (emit_op opc ops) k)
Proof
  rpt gen_tac >> strip_tac >> irule fuel_ok_of_okS >> qexists_tac `\st. T` >>
  simp[] >> irule fuel_okS_bind_dep >> reverse conj_tac
  >- simp[fuel_okS_of_ok, fuel_ok_emit_op] >>
  qexists_tac `\cnt st. (!x. cnt = Var x ==> var_below st.cs_next_var x) /\
                       (!l. cnt <> Label l)` >>
  simp[] >> metis_tac[emit_op_var, emit_op_not_label]
QED

Theorem stmt_count_bind_keep[local]:
  !cnt m k Wv E.
    fuel_ok Wv {} E m /\
    (!a. fuel_okS (\st. (!x. cnt = Var x ==> var_below st.cs_next_var x) /\
                         (!l. cnt <> Label l)) Wv {} E (k a)) ==>
    fuel_okS (\st. (!x. cnt = Var x ==> var_below st.cs_next_var x) /\
                   (!l. cnt <> Label l)) Wv {} E (comp_bind m k)
Proof
  rpt strip_tac >> irule fuel_okS_bind_keep >>
  simp[stmt_count_next_stable, fuel_okS_of_ok]
QED

Theorem stmt_count_ignore_bind_keep[local]:
  !cnt m k Wv E.
    fuel_ok Wv {} E m /\
    fuel_okS (\st. (!x. cnt = Var x ==> var_below st.cs_next_var x) /\
                   (!l. cnt <> Label l)) Wv {} E k ==>
    fuel_okS (\st. (!x. cnt = Var x ==> var_below st.cs_next_var x) /\
                   (!l. cnt <> Label l)) Wv {} E (comp_ignore_bind m k)
Proof
  rpt strip_tac >> irule fuel_okS_ignore_bind_keep >>
  simp[stmt_count_next_stable, fuel_okS_of_ok]
QED

Theorem fuel_ok_stage_extend_source[local]:
  !cenv src src_ty elem_ty Wv E.
    fuel_ok Wv {} E (stage_extend_source cenv src src_ty elem_ty)
Proof
  rpt gen_tac >> simp_tac std_ss [stage_extend_source_def, LET_THM] >>
  ntac 4 (match_mp_tac fuel_ok_bind0 >> conj_tac
    >- simp[fuel_ok_emit_op, fuel_ok_compile_alloc_dynamic, is_terminator_def] >>
    gen_tac >> BETA_TAC) >>
  match_mp_tac fuel_ok_ignore_bind0 >> reverse conj_tac >- simp[fuel_ok_return] >>
  Cases_on `src_ty = elem_ty` >- simp[fuel_ok_context_storage] >>
  simp[] >> irule fuel_ok_emit_count_bind >>
  simp[is_terminator_def] >> qx_gen_tac `cnt` >> BETA_TAC >>
  match_mp_tac stmt_count_ignore_bind_keep >> conj_tac
  >- simp[fuel_ok_emit_void, is_terminator_def] >>
  map_every (fn v => match_mp_tac stmt_count_bind_keep >> conj_tac
    >- simp[fuel_ok_emit_op, is_terminator_def] >> qx_gen_tac v >> BETA_TAC)
    [`src_data`, `dst_data`] >>
  mp_tac (Q.SPECL [`"typed_elem_copy"`, `cnt`,
    `\ctr. do src_off <- emit_op MUL [Var ctr; Lit (n2w (type_memory_bytes cenv src_ty))];
              dst_off <- emit_op MUL [Var ctr; Lit (n2w (type_memory_bytes cenv elem_ty))];
              src_elem <- emit_op ADD [src_data; src_off];
              dst_elem <- emit_op ADD [dst_data; dst_off];
              compile_store_memory_typed cenv dst_elem elem_ty src_elem src_ty od`]
    fuel_okS_stmt_slot_loop) >>
  impl_tac
  >- (fuel_auto [fuel_ok_emit_op, CONJUNCT1 fuel_ok_typed_memory_family] >>
      simp[is_terminator_def]) >>
  simp[comp_ignore_bind_def, comp_bind_assoc]
QED

Theorem fuel_okS_extend_copy_elements_to_slots[local]:
  !cenv src dst elem cnt tr Wv E.
    fuel_okS (\st. (!x. cnt = Var x ==> var_below st.cs_next_var x) /\
                   (!l. cnt <> Label l)) Wv {} E
      (compile_copy_elements_to_slots cenv src dst elem cnt tr)
Proof
  rpt gen_tac >> simp_tac std_ss [Once compile_store_slots_def, LET_THM] >>
  mp_tac (Q.SPECL [`"dyn"`, `cnt`,
    `\ctr. do src_off <- emit_op MUL [Var ctr; Lit (n2w (type_memory_bytes cenv elem))];
              src_elem <- emit_op ADD [src; src_off];
              slot_off <- emit_op MUL [Var ctr; Lit (n2w (type_memory_bytes cenv elem DIV 32))];
              slot_elem <- emit_op ADD [dst; slot_off];
              compile_store_slots cenv src_elem slot_elem elem tr od`]
    fuel_okS_stmt_slot_loop) >>
  impl_tac
  >- (fuel_auto [fuel_ok_emit_op, fragFuelLoopDynStorageTheory.fuel_ok_compile_store_slots] >>
      simp[is_terminator_def]) >>
  simp[comp_ignore_bind_def, comp_bind_assoc]
QED

Theorem fuel_okS_extend_copy[local]:
  !cenv loc src dst elem elem_size cnt ctor imm Wv E.
    fuel_okS (\st. (!x. cnt = Var x ==> var_below st.cs_next_var x) /\
                   (!l. cnt <> Label l)) Wv {} E
      (case loc of
         LocStorage => compile_copy_elements_to_slots cenv src dst elem cnt F
       | LocTransient => compile_copy_elements_to_slots cenv src dst elem cnt T
       | LocMemory => do bytes <- emit_op MUL [cnt; Lit (n2w elem_size)];
                         compile_copy_memory_dynamic dst src bytes od
       | LocCode => do
           words <- emit_op MUL [cnt; Lit (n2w (elem_size DIV 32))];
           compile_word_copy_loop_base src dst words LocMemory LocCode ctor imm;
           return () od
       | LocCalldata => emit_void INVALID [])
Proof
  rpt gen_tac >> Cases_on `loc` >>
  simp[fuel_okS_extend_copy_elements_to_slots, fuel_okS_of_ok, fuel_ok_emit_void_any] >>
  irule fuel_okS_of_ok
  >~ [`compile_copy_memory_dynamic _ _ _`]
  >- (fuel_auto [fuel_ok_emit_op, fuel_ok_context_storage] >> simp[is_terminator_def]) >>
  irule fuel_ok_emit_count_bind >> simp[is_terminator_def] >> gen_tac >> BETA_TAC >>
  match_mp_tac fuel_okS_ignore_bind_keep >>
  simp[stmt_count_next_stable, fuel_okS_of_ok, fuel_ok_return] >>
  irule fuel_okS_mono >>
  irule_at Any fragFuelLoopWcopyTheory.fuel_okS_compile_word_copy_loop_base >> simp[] >>
  qexistsl_tac [`Wv`, `E`] >> simp[]
QED

Theorem fuel_ok_compile_extend_array[local]:
  !cenv dst loc elem cap src_ty src_vv Wv E.
    fuel_ok Wv {} E (compile_extend_array cenv dst loc elem cap src_ty src_vv)
Proof
  rpt gen_tac >> simp_tac std_ss [compile_extend_array_def, LET_THM] >>
  ntac 3 (match_mp_tac fuel_ok_bind0 >> conj_tac
    >- simp[fuel_ok_unwrap_value, fuel_ok_stage_extend_source, fuel_ok_compile_ptr_load] >>
    gen_tac >> BETA_TAC) >>
  irule fuel_ok_emit_count_bind >> simp[is_terminator_def] >> gen_tac >> BETA_TAC >>
  ntac 2 (match_mp_tac stmt_count_bind_keep >> conj_tac
    >- simp[fuel_ok_emit_op, is_terminator_def] >> gen_tac >> BETA_TAC) >>
  match_mp_tac stmt_count_ignore_bind_keep >> conj_tac
  >- simp[fuel_ok_emit_void, is_terminator_def] >>
  ntac 4 (match_mp_tac stmt_count_bind_keep >> conj_tac
    >- simp[fuel_ok_emit_op, is_terminator_def] >> gen_tac >> BETA_TAC) >>
  match_mp_tac fuel_okS_ignore_bind_keep >>
  simp[stmt_count_next_stable, fuel_okS_extend_copy] >>
  match_mp_tac stmt_count_ignore_bind_keep >>
  simp[fuel_ok_compile_ptr_store, fuel_okS_of_ok, fuel_ok_emit_void_any,
       is_terminator_def]
QED

Theorem fuel_ok_stmt_extend[local]:
  !cenv lctx ty tgt e Wv E.
    fuel_ok Wv {} E (compile_stmt cenv lctx ty (Extend tgt e))
Proof
  rpt gen_tac >> simp_tac std_ss [compile_stmt_def] >>
  match_mp_tac fuel_ok_bind0 >> conj_tac >- simp[fuel_ok_append_target_reference] >>
  qx_gen_tac `r` >> BETA_TAC >> PairCases_on `r` >>
  simp_tac std_ss [LET_THM, pairTheory.UNCURRY] >>
  rename1 `loc : data_location option` >> Cases_on `loc` >> simp[fuel_ok_emit_void_any] >>
  Cases_on `lowered_value_type cenv e` >> simp[fuel_ok_emit_void_any] >>
  rename1 `pt : place_ty option` >> Cases_on `pt` >> simp[fuel_ok_emit_void_any] >>
  rename1 `p : place_ty` >> Cases_on `p` >> simp[fuel_ok_emit_void_any] >>
  rename1 `dst_ty : type` >> Cases_on `dst_ty` >> simp[fuel_ok_emit_void_any] >>
  rename1 `bd : bound` >> Cases_on `bd` >> simp[fuel_ok_emit_void_any] >>
  fuel_auto [fuel_ok_compile_expr_cb, fuel_ok_append_recheck_target,
             fuel_ok_compile_extend_array]
QED

Theorem fuel_ok_compile_stmt_simple:
  !cenv lctx ty s Wv E.
    (!c tb eb. s <> If c tb eb) /\
    (!id fty it bound body. s <> For id fty it bound body) /\
    cenv_ptrs_in Wv cenv /\ stmt_exits_in E cenv lctx ==>
    fuel_ok Wv {} E (compile_stmt cenv lctx ty s)
Proof
  rpt gen_tac >> strip_tac >> Cases_on `s`
  >- simp[compile_stmt_def, fuel_ok_return]
  >- (Cases_on `lctx` >> fs[stmt_exits_in_def]
      >- (simp[compile_stmt_def] >> fuel_auto [fuel_ok_emit_inst_any] >>
          simp[is_terminator_def])
      >- (simp[compile_stmt_def] >> irule fuel_ok_emit_inst_jmp >> simp[]))
  >- (Cases_on `lctx` >> fs[stmt_exits_in_def]
      >- (simp[compile_stmt_def] >> fuel_auto [fuel_ok_emit_inst_any] >>
          simp[is_terminator_def])
      >- (simp[compile_stmt_def] >> irule fuel_ok_emit_inst_jmp >> simp[]))
  >- (simp[compile_stmt_def] >> fuel_auto [fuel_ok_compile_expr_cb])
  >- fs[]
  >- fs[]
  >- simp[fuel_ok_stmt_assert]
  >- simp[fuel_ok_stmt_log]
  >- simp[fuel_ok_stmt_raise]
  >- (Cases_on `o'` >> simp[fuel_ok_stmt_return_none, fuel_ok_stmt_return_some])
  >- (Cases_on `a` >> simp[fuel_ok_stmt_assign_base, fuel_ok_stmt_assign_tuple])
  >- simp[fuel_ok_stmt_augassign]
  >- simp[fuel_ok_stmt_append]
  >- simp[fuel_ok_stmt_extend] >>
  simp[fuel_ok_stmt_annassign]
QED
