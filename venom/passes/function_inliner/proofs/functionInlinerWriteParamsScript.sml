(*
 * The write-reaching parameter positions of functionInlinerPtrCheck reach
 * their fixed point after one round per function when calls fall along a
 * rank, at any map pm of parameter positions.  Every Theorem whose proof is
 * `cheat` is a statement only, not a result.
 *)
Theory functionInlinerWriteParams
Ancestors
  functionInlinerPtrCheck ptrOkCheck fcgDefs venomWf venomInst list

(* The rank of a name counted among the names of C: how many rank below it.
   A callee outside C is left out, the count need not fall there. *)
Theorem call_rank_bounded:
  !C (rank : string -> num).
    (!caller callee. fn_directly_calls C caller callee ==>
                     rank callee < rank caller) ==>
    ?r : string -> num.
      (!caller callee. fn_directly_calls C caller callee /\
                       MEM callee (ctx_fn_names C) ==> r callee < r caller) /\
      (!nm. MEM nm (ctx_fn_names C) ==> r nm < LENGTH C.ctx_functions)
Proof
  rpt gen_tac >> strip_tac >>
  qexists_tac `\nm. CARD (set (FILTER (\x. rank x < rank nm) (ctx_fn_names C)))` >>
  BETA_TAC >> conj_tac
  >- (rpt strip_tac >> irule pred_setTheory.CARD_PSUBSET >>
      simp[pred_setTheory.PSUBSET_MEMBER, pred_setTheory.SUBSET_DEF, MEM_FILTER] >>
      conj_tac >- metis_tac[arithmeticTheory.LESS_TRANS] >>
      qexists_tac `callee` >> fs[] >>
      metis_tac[]) >>
  rpt strip_tac >>
  `CARD (set (FILTER (\x. rank x < rank nm) (ctx_fn_names C))) <
   CARD (set (ctx_fn_names C))` by
    (irule pred_setTheory.CARD_PSUBSET >>
     simp[pred_setTheory.PSUBSET_MEMBER, pred_setTheory.SUBSET_DEF, MEM_FILTER] >>
     qexists_tac `nm` >> simp[]) >>
  `CARD (set (ctx_fn_names C)) <= LENGTH C.ctx_functions` by
    (`LENGTH (ctx_fn_names C) = LENGTH C.ctx_functions` by simp[ctx_fn_names_def] >>
     metis_tac[CARD_LIST_TO_SET]) >>
  decide_tac
QED

(* One more round changes no lookup.  From call_rank_bounded: after n rounds
   the names of count below n are settled. *)
Theorem write_params_rounds_stable:
  !pm C (rank : string -> num) nm.
    (!caller callee. fn_directly_calls C caller callee ==>
                     rank callee < rank caller) ==>
    ALOOKUP (write_params_step pm C
              (FUNPOW (write_params_step pm C) (LENGTH C.ctx_functions) [])) nm =
    ALOOKUP (FUNPOW (write_params_step pm C) (LENGTH C.ctx_functions) []) nm
Proof
  cheat
QED

(* The write clauses of inline_ptr_ok_def, at the map pm and the positions
   its rounds reach. *)
Theorem ctx_write_params_with_closed:
  !pm C (rank : string -> num) fn inst.
    ctx_distinct_fn_names C /\
    (!caller callee. fn_directly_calls C caller callee ==>
                     rank callee < rank caller) /\
    MEM fn C.ctx_functions /\ MEM inst (fn_insts fn) ==>
    (!ops. mem_write_ops inst = SOME ops ==>
       inline_param_reach_ok (\nm. set (pm nm))
         (\nm. set (ctx_write_params_with pm C nm)) fn ops.iao_ofst) /\
    !nm args k.
      inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (nm,args) /\
      k < LENGTH args /\ MEM k (ctx_write_params_with pm C nm) ==>
      inline_param_reach_ok (\nm. set (pm nm))
        (\nm. set (ctx_write_params_with pm C nm)) fn (EL k args)
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `L = FUNPOW (write_params_step pm C) (LENGTH C.ctx_functions) []` >>
  `(\nm. case ALOOKUP L nm of NONE => [] | SOME ws => ws) =
     ctx_write_params_with pm C` by
    simp[FUN_EQ_THM, ctx_write_params_with_def, Abbr `L`] >>
  `ALOOKUP (write_params_step pm C L) fn.fn_name =
     SOME (write_reach_params (pm fn.fn_name) (ctx_write_params_with pm C) fn)` by
    (qpat_x_assum `_ = ctx_write_params_with pm C` (SUBST1_TAC o SYM) >>
     simp[write_params_step_def] >> irule alistTheory.ALOOKUP_ALL_DISTINCT_MEM >>
     fs[MAP_MAP_o, combinTheory.o_DEF, ctx_distinct_fn_names_def, ctx_fn_names_def] >>
     simp[MEM_MAP] >> qexists_tac `fn` >> simp[]) >>
  `ALOOKUP (write_params_step pm C L) fn.fn_name = ALOOKUP L fn.fn_name` by
    (simp[Abbr `L`] >> metis_tac[write_params_rounds_stable]) >>
  `ctx_write_params_with pm C fn.fn_name =
    write_reach_params (pm fn.fn_name) (ctx_write_params_with pm C) fn` by
    fs[ctx_write_params_with_def, Abbr `L`] >>
  `!v. ((?ops. mem_write_ops inst = SOME ops /\ ops.iao_ofst = Var v) \/
         (?nm args k. inst.inst_opcode = INVOKE /\
           decode_invoke inst = SOME (nm,args) /\ k < LENGTH args /\
           MEM k (ctx_write_params_with pm C nm) /\ EL k args = Var v)) ==>
       inline_param_reach_ok (\nm. set (pm nm))
         (\nm. set (ctx_write_params_with pm C nm)) fn (Var v)` by
    (gen_tac >> disch_tac >> simp[inline_param_reach_ok_def] >>
     rpt strip_tac >>
     `MEM (w2n idx,x) (param_root_idx_list (pm fn.fn_name) fn)` by
       (simp[inline_param_idx_roots] >> metis_tac[]) >>
     qpat_x_assum `ctx_write_params_with pm C fn.fn_name = _` SUBST1_TAC >>
     simp[write_reach_params_def, MEM_MAP, MEM_FILTER, pairTheory.EXISTS_PROD] >>
     qexists_tac `x` >> simp[] >>
     Cases_on `pv_closure fn [x]` >> simp[] >>
     rename1 `pv_closure fn [x] = SOME vs` >>
     `MEM v vs` by (drule pv_closure_set >> simp[] >> metis_tac[]) >>
     simp[EXISTS_MEM] >> qexists_tac `inst` >> simp[] >>
     qpat_x_assum `(?ops. _) \/ (?nm args k. _)` strip_assume_tac
     >- simp[] >>
     simp[EXISTS_MEM, indexedListsTheory.MEM_MAPi] >>
     disj2_tac >> qexists_tac `k` >> simp[]) >>
  conj_tac
  >- (rpt strip_tac >> Cases_on `ops.iao_ofst` >>
      fs[inline_param_reach_ok_def] >> metis_tac[]) >>
  rpt strip_tac >> Cases_on `EL k args` >>
  fs[inline_param_reach_ok_def] >> metis_tac[]
QED
