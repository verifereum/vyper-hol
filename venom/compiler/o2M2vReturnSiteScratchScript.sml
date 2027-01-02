Theory o2M2vReturnSiteScratch
Ancestors
  o2M2vStoreLineScratch o2M2vStoreTrialScratch o2PreWalkSingleWriters
  o2ForwardingStageMap readonlyInvokeCopyFwdLabels readonlyInvokeCopyFwdPlan
  icfOutputsSingle venomFnInstsProofs venomInst venomWf list

Definition m2v_return_site_fact_def:
  m2v_return_site_fact fn <=>
    !inst v rest.
      MEM inst (fn_insts fn) /\ inst.inst_opcode = RETURN /\
      inst.inst_operands = Var v :: rest ==>
      ?d. MEM d (fn_insts fn) /\ MEM v d.inst_outputs /\
          (!i. MEM i (fn_insts fn) /\ MEM v i.inst_outputs ==> i = d) /\
          ((d.inst_opcode = ALLOCA /\
            (d.inst_operands = [Lit 32w] ==> ?n. rest = [Lit n] /\ w2n n <= 32)) \/
           (d.inst_opcode = ADD /\
            ?b c e. d.inst_operands = [Var b; Lit c] /\ c <> 0w /\
              MEM e (fn_insts fn) /\ e.inst_opcode = ALLOCA /\ MEM b e.inst_outputs /\
              (!i. MEM i (fn_insts fn) /\ MEM b i.inst_outputs ==> i = e)) \/
           (d.inst_opcode = DALLOCA))
End

Theorem m2v_return_site_size_line:
  !k fn. m2v_return_site_fact fn ==> m2v_return_size_line k fn
Proof
  simp[m2v_return_site_fact_def, o2M2vStoreLineScratchTheory.m2v_return_size_line_def] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `~is_sccp_foldable ALLOCA` by simp[sccpDefsTheory.is_sccp_foldable_def] >>
  `!e u off.
      e.inst_opcode = ALLOCA /\
      (!i. MEM i (fn_insts fn) /\ MEM u i.inst_outputs ==> i = e) /\
      m2v_addr_at k fn ao u off ==>
      u = ao /\ off = 0w` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `m2v_addr_at _ _ _ _ _` mp_tac >>
     simp[Once o2M2vStoreLineScratchTheory.m2v_addr_at_cases] >> strip_tac >> gvs[] >>
     rename1 `writer.inst_outputs = [u]` >>
     qpat_x_assum `!i. MEM i (fn_insts fn) /\ MEM u i.inst_outputs ==> i = e`
       (qspec_then `writer` mp_tac) >>
     simp[] >> disch_then SUBST_ALL_TAC >> gvs[]) >>
  qpat_x_assum `!inst v rest. _`
    (qspecl_then [`inst`, `v`, `rest`] mp_tac) >>
  simp[] >> disch_then (qx_choose_then `d` strip_assume_tac)
  >- (`v = ao` by metis_tac[] >>
      `a = d` by
        (qpat_x_assum `!i. MEM i (fn_insts fn) /\ MEM v i.inst_outputs ==> i = d`
           (qspec_then `a` mp_tac) >> simp[]) >>
      gvs[]) >>
  `v <> ao` by
    (strip_tac >>
     qpat_x_assum `!i. MEM i (fn_insts fn) /\ MEM v i.inst_outputs ==> i = d`
       (qspec_then `a` mp_tac) >>
     simp[] >> disch_then SUBST_ALL_TAC >> gvs[])
  >~ [`_ = DALLOCA`]
  >- (qpat_x_assum `m2v_addr_at _ _ _ v 0w` mp_tac >>
      simp[Once o2M2vStoreLineScratchTheory.m2v_addr_at_cases] >> strip_tac >> gvs[] >>
      rename1 `writer.inst_outputs = [v]` >>
      qpat_x_assum `!i. MEM i (fn_insts fn) /\ MEM v i.inst_outputs ==> i = d`
        (qspec_then `writer` mp_tac) >>
      simp[] >> disch_then SUBST_ALL_TAC >> gvs[sccpDefsTheory.is_sccp_foldable_def]) >>
  rename1 `d.inst_operands = [Var b; Lit c]` >>
  `?p. m2v_addr_at k fn ao b p /\ p + c = 0w` by
    (qpat_x_assum `!e u off. _ ==> u = ao /\ off = 0w` kall_tac >>
     qpat_x_assum `!i. MEM i (fn_insts fn) /\ MEM b i.inst_outputs ==> i = e` kall_tac >>
     qpat_x_assum `m2v_addr_at _ _ _ v 0w` mp_tac >>
     CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [o2M2vStoreLineScratchTheory.m2v_addr_at_cases])) >>
     strip_tac >>
     rename1 `writer.inst_outputs = [v]` >>
     `writer = d` by
       (qpat_x_assum `!i. MEM i (fn_insts fn) /\ MEM v i.inst_outputs ==> i = d`
          (qspec_then `writer` mp_tac) >> simp[]) >>
     gvs[] >> metis_tac[]) >>
  `p = 0w` by
    (qpat_x_assum `!e u off. _ ==> u = ao /\ off = 0w`
       (qspecl_then [`e`, `b`, `p`] mp_tac) >> simp[]) >>
  fs[]
QED

Theorem m2v_return_site_ircf_carry:
  !meta fns rma fn.
    wf_function fn /\ m2v_return_site_fact fn /\ fn_nonassign_outputs_single_def fn ==>
    m2v_return_site_fact (ircf_transform_function meta fns rma fn) /\
    fn_nonassign_outputs_single_def (ircf_transform_function meta fns rma fn)
Proof
  rpt gen_tac >> strip_tac >> reverse conj_tac
  >- (irule ircf_nonassign_writers >> simp[]) >>
  qabbrev_tac `uniq = \f. !i v j.
    MEM i (fn_insts f) /\ i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs /\
    MEM j (fn_insts f) /\ MEM v j.inst_outputs ==> j = i` >>
  qabbrev_tac `ok = \f. m2v_return_site_fact f /\ fn_inst_ids_distinct f /\ uniq f` >>
  `ok fn` by
    (simp[Abbr `ok`, Abbr `uniq`] >>
     fs[venomWfTheory.wf_function_def, firstRepeatNonassignOutputsTheory.fn_nonassign_outputs_single_def_filter] >>
     rpt gen_tac >> strip_tac >>
     `MEM j (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn))` by simp[listTheory.MEM_FILTER] >>
     metis_tac[listTheory.MEM]) >>
  qabbrev_tac `sub = \aliases src op.
    case op of Var v => if v IN aliases then Var src else op | _ => op` >>
  qabbrev_tac `edit = \aliases src i j. j.inst_id = i.inst_id /\
    ((i.inst_opcode = MCOPY /\ j.inst_opcode = NOP /\ j.inst_outputs = []) \/
     (j.inst_opcode = i.inst_opcode /\ j.inst_outputs = i.inst_outputs /\
      (j.inst_operands = i.inst_operands \/
       j.inst_operands = MAP (sub aliases src) i.inst_operands)))` >>
  `!old new aliases dst src di si sz.
      ok old /\
      LIST_REL (edit aliases src) (fn_insts old) (fn_insts new) /\
      aliases = {v | internalReturnCopyFwdPlan$ircf_alias old dst v} /\
      MEM di (fn_insts old) /\ di.inst_opcode = ALLOCA /\ MEM dst di.inst_outputs /\
      di.inst_operands = [Lit sz] /\
      MEM si (fn_insts old) /\ si.inst_opcode = ALLOCA /\ MEM src si.inst_outputs /\
      si.inst_operands = [Lit sz] ==> ok new` by
    (rpt gen_tac >> strip_tac >>
     `!i. MEM i (fn_insts old) ==> ?j. MEM j (fn_insts new) /\ edit aliases src i j` by
       metis_tac[listTheory.LIST_REL_MEM_IMP] >>
     `!j. MEM j (fn_insts new) ==> ?i. MEM i (fn_insts old) /\ edit aliases src i j` by
       metis_tac[listTheory.LIST_REL_MEM_IMP_R] >>
     `fn_inst_ids_distinct new` by
       (`MAP (\i. i.inst_id) (fn_insts new) = MAP (\i. i.inst_id) (fn_insts old)` by
          (fs[listTheory.LIST_REL_EL_EQN, Abbr `edit`] >>
           simp[listTheory.LIST_EQ_REWRITE, listTheory.EL_MAP] >> metis_tac[]) >>
        fs[Abbr `ok`, venomWfTheory.fn_inst_ids_distinct_def,
           venomInstTheory.fn_insts_def, venomInstIdsPropsTheory.fn_insts_blocks_map_id]) >>
     `uniq new` by
       (fs[Abbr `uniq`, Abbr `ok`] >> rpt gen_tac >> strip_tac >>
        `?i0. MEM i0 (fn_insts old) /\ edit aliases src i0 i` by metis_tac[] >>
        `?j0. MEM j0 (fn_insts old) /\ edit aliases src j0 j` by metis_tac[] >>
        qpat_x_assum `edit aliases src i0 i` mp_tac >>
        qpat_x_assum `edit aliases src j0 j` mp_tac >>
        simp[Abbr `edit`] >> strip_tac >> strip_tac >> fs[] >>
        `j0 = i0` by
          (qpat_x_assum `!i v j. MEM i (fn_insts old) /\ _ ==> _`
             (qspecl_then [`i0`, `v`, `j0`] mp_tac) >> simp[]) >>
        irule venomInstIdsPropsTheory.fn_inst_ids_distinct_inj >> metis_tac[]) >>
     fs[Abbr `ok`] >>
     `!i v. MEM i (fn_insts old) /\ i.inst_opcode <> ASSIGN /\
             MEM v i.inst_outputs /\ v IN aliases ==> v = dst` by
       (fs[Abbr `uniq`] >> rpt gen_tac >> strip_tac >>
        qpat_x_assum `internalReturnCopyFwdPlan$ircf_alias _ _ _` mp_tac >>
        PURE_ONCE_REWRITE_TAC [internalReturnCopyFwdPlanTheory.ircf_alias_cases] >>
        strip_tac >> gvs[] >>
        rename1 `a.inst_opcode = ASSIGN` >>
        qpat_x_assum `!i v j. MEM i (fn_insts old) /\ _ ==> _`
          (qspecl_then [`i`, `v`, `a`] mp_tac) >> simp[] >>
        disch_then SUBST_ALL_TAC >> fs[]) >>
     `!i. MEM i (fn_insts old) /\ i.inst_opcode <> MCOPY ==>
          ?j. MEM j (fn_insts new) /\ j.inst_opcode = i.inst_opcode /\
              j.inst_outputs = i.inst_outputs /\
              (j.inst_operands = i.inst_operands \/
               j.inst_operands = MAP (sub aliases src) i.inst_operands)` by
       (rpt strip_tac >>
        qpat_x_assum `!i. MEM i (fn_insts old) ==> _` (qspec_then `i` mp_tac) >>
        simp[] >> disch_then (qx_choose_then `j` mp_tac) >>
        simp[Abbr `edit`] >> metis_tac[]) >>
     `?sr. MEM sr (fn_insts new) /\ sr.inst_opcode = ALLOCA /\
           MEM src sr.inst_outputs /\ sr.inst_operands = [Lit sz]` by
       (qpat_x_assum `!i. MEM i (fn_insts old) /\ i.inst_opcode <> MCOPY ==> _`
          (qspec_then `si` mp_tac) >> simp[Abbr `sub`] >> metis_tac[]) >>
     `!i. MEM i (fn_insts new) /\ MEM src i.inst_outputs ==> i = sr` by
       (rpt strip_tac >>
        qpat_x_assum `uniq new` mp_tac >> simp[Abbr `uniq`] >>
        disch_then (qspecl_then [`sr`, `src`, `i`] mp_tac) >> simp[]) >>
     `!xs ys. (ys = xs \/ ys = MAP (sub aliases src) xs) ==>
         ((ys = [Lit 32w] <=> xs = [Lit 32w]) /\
          (!n. xs = [Lit n] ==> ys = [Lit n]) /\
          (!v rest. ys = Var v :: rest ==> ?v0 rest0.
             xs = Var v0 :: rest0 /\ (v = v0 \/ v0 IN aliases /\ v = src) /\
             (rest = rest0 \/ rest = MAP (sub aliases src) rest0)) /\
          (!b c. xs = [Var b; Lit c] ==> ?b'.
             ys = [Var b'; Lit c] /\ (b' = b \/ b IN aliases /\ b' = src)))` by
       (rpt gen_tac >> strip_tac >> simp[] >>
        Cases_on `xs` >> simp[] >> Cases_on `h` >>
        simp[Abbr `sub`, listTheory.MAP_EQ_CONS, CONJ_COMM] >> IF_CASES_TAC >> simp[]) >>
     fs[Abbr `uniq`] >>
     simp[m2v_return_site_fact_def] >>
     qpat_x_assum `m2v_return_site_fact old` (strip_assume_tac o REWRITE_RULE [m2v_return_site_fact_def]) >>
     rpt gen_tac >> strip_tac >>
     qpat_x_assum `!j. MEM j (fn_insts new) ==> _` (qspec_then `inst` mp_tac) >>
     simp[] >> disch_then (qx_choose_then `old_ret` strip_assume_tac) >>
     qpat_x_assum `edit _ src old_ret inst` mp_tac >>
     simp[Abbr `edit`] >> disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) >>
     SUBGOAL_THEN
       (Term `?v0 rest0. old_ret.inst_operands = Var v0 :: rest0 /\
          (v = v0 \/ v0 IN aliases /\ v = src) /\
          (rest = rest0 \/ rest = MAP (sub aliases src) rest0)`)
       (qx_choose_then `v0` (qx_choose_then `rest0`
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))
     >-
       (qpat_x_assum `!xs ys. _ ==> _`
          (qspecl_then [`old_ret.inst_operands`, `inst.inst_operands`] mp_tac) >>
        simp[] >> metis_tac[]) >>
     qpat_x_assum `!inst v rest. MEM inst (fn_insts old) /\ _ ==> _`
       (qspecl_then [`old_ret`, `v0`, `rest0`]
          (fn th => SUBGOAL_THEN (lhand (concl th)) (mp_tac o MP th)))
     >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qx_choose_then `d`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) >>
     `d.inst_opcode <> MCOPY /\ d.inst_opcode <> ASSIGN` by (qpat_x_assum `(_ /\ _) \/ (_ /\ _) \/ _` strip_assume_tac >> simp[]) >>
     qpat_assum `!i. MEM i (fn_insts old) /\ i.inst_opcode <> MCOPY ==> _`
       (qspec_then `d` (fn th => SUBGOAL_THEN (lhand (concl th)) (ASSUME_TAC o MP th)))
     >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     first_x_assum (qx_choose_then `d'`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) >>
     qpat_x_assum `LIST_REL _ _ _` kall_tac >>
     qpat_x_assum `!i. MEM i (fn_insts old) ==> _` kall_tac >>
     qpat_x_assum `(Var v :: rest = old_ret.inst_operands) \/ _` kall_tac >>
     qpat_x_assum `old_ret.inst_operands = _` kall_tac >>
     Cases_on `v = v0`
     >- (qpat_x_assum `v = v0` (SUBST_ALL_TAC o SYM) >>
         `!i. MEM i (fn_insts new) /\ MEM v i.inst_outputs ==> i = d'` by
           (rpt strip_tac >>
            qpat_x_assum `!i v j. MEM i (fn_insts new) /\ _ ==> _`
              (qspecl_then [`d'`, `v`, `i`] mp_tac) >> simp[]) >>
         qexists_tac `d'` >> rpt conj_tac
         >- first_assum ACCEPT_TAC
         >- (qpat_assum `d'.inst_outputs = _` (fn th => rewrite_tac[th]) >>
             first_assum ACCEPT_TAC)
         >- first_assum ACCEPT_TAC >>
         qpat_x_assum `(_ /\ _) \/ (_ /\ _) \/ _` strip_assume_tac
         >- (disj1_tac >> conj_tac
             >- (qpat_assum `d'.inst_opcode = _` (fn th => rewrite_tac[th]) >>
                 first_assum ACCEPT_TAC) >>
             strip_tac >>
             `d.inst_operands = [Lit 32w]` by
               (qpat_x_assum `!xs ys. _ ==> _`
                  (qspecl_then [`d.inst_operands`, `d'.inst_operands`]
                     (fn th => SUBGOAL_THEN (lhand (concl th)) (mp_tac o CONJUNCT1 o MP th)))
                >- first_assum ACCEPT_TAC >>
                disch_then (fn th => first_assum (ACCEPT_TAC o EQ_MP th))) >>
             `?n. rest0 = [Lit n] /\ w2n n <= 32` by
               (qpat_x_assum `d.inst_operands = [_] ==> _` (MATCH_MP_TAC) >> first_assum ACCEPT_TAC) >>
             qexists_tac `n` >> conj_tac >- (
               qpat_x_assum `!xs ys. _ ==> _`
                 (qspecl_then [`rest0`, `rest`]
                    (fn th => SUBGOAL_THEN (lhand (concl th))
                      (mp_tac o Q.SPEC `n` o CONJUNCT1 o CONJUNCT2 o MP th)))
               >- first_assum ACCEPT_TAC >>
               disch_then MATCH_MP_TAC >> first_assum ACCEPT_TAC) >>
             first_assum ACCEPT_TAC)
         >~ [`c <> 0w`]
         >- (disj2_tac >> disj1_tac >> conj_tac
         >- (qpat_assum `d'.inst_opcode = _` (fn th => rewrite_tac[th]) >>
             first_assum ACCEPT_TAC) >>
         SUBGOAL_THEN
           (Term `?b'. d'.inst_operands = [Var b'; Lit c] /\ (b' = b \/ b IN aliases /\ b' = src)`)
           (qx_choose_then `b'` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))
         >-
           (qpat_x_assum `!xs ys. _ ==> _`
              (qspecl_then [`d.inst_operands`, `d'.inst_operands`]
                 (fn th => SUBGOAL_THEN (lhand (concl th)) (mp_tac o MP th)))
            >- metis_tac[] >>
            disch_then (mp_tac o Q.SPECL [`b`, `c`] o List.last o CONJUNCTS) >>
            disch_then irule >> first_assum ACCEPT_TAC) >>
         qexists_tac `b'` >> qexists_tac `c` >>
         Cases_on `b' = b`
         >- (qpat_x_assum `!i. MEM i (fn_insts old) /\ i.inst_opcode <> MCOPY ==> _`
               (qspec_then `e` (fn th => SUBGOAL_THEN (lhand (concl th)) (mp_tac o MP th)))
             >- (conj_tac >- first_assum ACCEPT_TAC >>
                 qpat_assum `e.inst_opcode = _` (fn th => simp_tac (srw_ss()) [th])) >>
             disch_then (qx_choose_then `ea` strip_assume_tac) >> qexists_tac `ea` >>
             qpat_x_assum `b' = b` SUBST_ALL_TAC >>
             rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC
             >- first_assum ACCEPT_TAC
             >- (qpat_assum `ea.inst_opcode = _` (fn th => rewrite_tac[th]) >> first_assum ACCEPT_TAC)
             >- (qpat_assum `ea.inst_outputs = _` (fn th => rewrite_tac[th]) >> first_assum ACCEPT_TAC) >>
             rpt strip_tac >>
             qpat_x_assum `!i v j. MEM i (fn_insts new) /\ _ ==> _`
               (qspecl_then [`ea`, `b`, `i`] mp_tac) >>
             POP_ASSUM_LIST (MAP_EVERY ASSUME_TAC o List.filter (not o is_forall o concl)) >> simp[]) >>
         qexists_tac `sr` >>
         `b' = src` by metis_tac[] >> qpat_x_assum `b' = src` SUBST_ALL_TAC >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
         ntac 2 disj2_tac >> qpat_assum `d'.inst_opcode = _` (fn th => rewrite_tac[th]) >>
         first_assum ACCEPT_TAC) >>
     qpat_x_assum `v = v0 \/ _` strip_assume_tac >>
     `v0 = dst` by
       (qpat_x_assum `!i v. MEM i (fn_insts old) /\ _ ==> _`
          (qspecl_then [`d`, `v0`] MATCH_MP_TAC) >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
     qpat_x_assum `v0 = dst` SUBST_ALL_TAC >>
     `d = di` by
       (qpat_x_assum `!i. MEM i (fn_insts old) /\ MEM dst i.inst_outputs ==> i = d`
          (qspec_then `di` mp_tac) >> simp[]) >>
     qpat_x_assum `v = src` SUBST_ALL_TAC >>
     qexists_tac `sr` >> rpt conj_tac
     >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >>
     disj1_tac >> conj_tac >- first_assum ACCEPT_TAC >>
     strip_tac >>
     qpat_x_assum `d = di` SUBST_ALL_TAC >>
     qpat_x_assum `(_ /\ _) \/ (_ /\ _) \/ _` strip_assume_tac
     >- (`?n. rest0 = [Lit n] /\ w2n n <= 32` by fs[] >>
         qexists_tac `n` >> conj_tac
         >- (qpat_x_assum `!xs ys. _ ==> _`
               (qspecl_then [`rest0`, `rest`]
                  (fn th => SUBGOAL_THEN (lhand (concl th))
                    (mp_tac o Q.SPEC `n` o CONJUNCT1 o CONJUNCT2 o MP th)))
             >- first_assum ACCEPT_TAC >>
             disch_then MATCH_MP_TAC >> first_assum ACCEPT_TAC) >>
         first_assum ACCEPT_TAC) >>
     fs[]) >>
  `!pre bb post ctx k ins.
      ok (fn with fn_blocks := pre ++ [bb] ++ post) /\
      ctx.icf_dfg = dfg_build_function (fn with fn_blocks := pre ++ [bb] ++ post) /\
      ircf_try_forward ctx bb k = SOME ins ==>
      ok (fn with fn_blocks := pre ++ [bb with bb_instructions := ins] ++ post)` by
    (rpt gen_tac >> strip_tac >>
     qabbrev_tac `old = fn with fn_blocks := pre ++ [bb] ++ post` >>
     qabbrev_tac `new = fn with fn_blocks := pre ++ [bb with bb_instructions := ins] ++ post` >>
     drule internalReturnCopyFwdDefsTheory.ircf_try_forward_prefix_and_copy >> strip_tac >>
     drule internalReturnCopyFwdDefsTheory.ircf_try_forward_checks >> strip_tac >>
     drule internalReturnCopyFwdDefsTheory.ircf_try_forward_update >> strip_tac >>
     fs[] >>
     `MEM dst_root di.inst_outputs /\ MEM di (fn_insts old)` by
       metis_tac[dfgAnalysisPropsTheory.dfg_build_function_correct] >>
     `MEM src_root si.inst_outputs /\ MEM si (fn_insts old)` by
       metis_tac[dfgAnalysisPropsTheory.dfg_build_function_correct] >>
     `dst_aliases = {v | internalReturnCopyFwdPlan$ircf_alias old dst_root v}` by
       metis_tac[internalReturnCopyFwdPlanTheory.icf_collect_aliases_ircf_alias] >>
     `LIST_REL (edit dst_aliases src_root) bb.bb_instructions ins` by
       (gvs[] >> simp[listTheory.LIST_REL_EL_EQN] >> rpt strip_tac >>
        simp[indexedListsTheory.EL_MAPi, Abbr `edit`, Abbr `sub`] >>
        rpt IF_CASES_TAC >> fs[passSharedDefsTheory.mk_nop_inst_def]) >>
     `!xs. LIST_REL (edit dst_aliases src_root) xs xs` by
       simp[listTheory.LIST_REL_EL_EQN, Abbr `edit`] >>
     `LIST_REL (edit dst_aliases src_root) (fn_insts old) (fn_insts new)` by
       (qpat_x_assum `LIST_REL _ bb.bb_instructions ins` mp_tac >>
        qpat_x_assum `!xs. LIST_REL _ xs xs` mp_tac >>
        qpat_assum `uses = FILTER _ _` (fn use_eq =>
          qpat_assum `ins = MAPi _ _` (fn edit_eq =>
            POP_ASSUM_LIST (MAP_EVERY ASSUME_TAC o List.filter (markerSyntax.is_abbrev o concl)) >>
            ASSUME_TAC edit_eq >> ASSUME_TAC use_eq)) >>
        simp[Abbr `old`, Abbr `new`, venomInstTheory.fn_insts_def,
             venomFnInstsProofsTheory.fn_insts_blocks_flat] >>
        simp_tac bool_ss [GSYM listTheory.APPEND_ASSOC] >> rpt strip_tac >>
        irule listTheory.LIST_REL_APPEND_suff >> conj_tac >- (first_x_assum irule) >>
        irule listTheory.LIST_REL_APPEND_suff >> metis_tac[]) >>
     qpat_x_assum `!old new dst src di si sz. ok old /\ _ ==> ok new`
       (qspecl_then [`old`, `new`, `dst_root`, `src_root`, `di`, `si`, `sz`] mp_tac) >>
     gvs[invokeCopyFwdCommonDefsTheory.icf_is_alloca_def] >>
     qpat_x_assum `icf_matches_alloca_size di sz` mp_tac >>
     qpat_x_assum `icf_matches_alloca_size si sz` mp_tac >>
     simp[invokeCopyFwdCommonDefsTheory.icf_matches_alloca_size_def] >>
     rpt (CASE_TAC >> fs[])) >>
  `!pre post bb ctx.
      ok (fn with fn_blocks := pre ++ [bb] ++ post) /\
      ctx.icf_dfg = dfg_build_function (fn with fn_blocks := pre ++ [bb] ++ post) ==>
      let (_, ctx', bb') = ircf_transform_block ctx fn pre post bb in
      ok (fn with fn_blocks := pre ++ [bb'] ++ post) /\
      ctx'.icf_dfg = dfg_build_function (fn with fn_blocks := pre ++ [bb'] ++ post)` by
    (rpt gen_tac >> strip_tac >>
     simp[internalReturnCopyFwdProofsTheory.ircf_transform_block_eq_foldl, pairTheory.UNCURRY, LET_THM] >>
     qmatch_goalsub_abbrev_tac `FOLDL advance _ _` >>
     qabbrev_tac `keeps_site = \(changed:bool, live_ctx, cur_bb).
       ok (fn with fn_blocks := pre ++ [cur_bb] ++ post) /\
       live_ctx.icf_dfg = dfg_build_function (fn with fn_blocks := pre ++ [cur_bb] ++ post)` >>
     `!indices acc. keeps_site acc ==> keeps_site (FOLDL advance acc indices)` by
       (Induct >> simp[] >> rpt strip_tac >> first_x_assum irule >>
        PairCases_on `acc` >> fs[Abbr `keeps_site`, Abbr `advance`, internalReturnCopyFwdProofsTheory.ircf_block_step_def] >>
        rpt IF_CASES_TAC >> simp[] >>
        Cases_on `ircf_try_forward acc1 acc2 h` >> simp[] >> metis_tac[]) >>
     first_x_assum (qspecl_then [`COUNT_LIST (LENGTH bb.bb_instructions)`, `(F,ctx,bb)`] mp_tac) >>
     simp[Abbr `keeps_site`, pairTheory.UNCURRY]) >>
  simp[internalReturnCopyFwdDefsTheory.ircf_transform_function_def, pairTheory.UNCURRY, LET_THM] >>
  qmatch_goalsub_abbrev_tac `FOLDL advance init _` >>
  `!n. n <= LENGTH fn.fn_blocks ==>
    let (_,ctx,pre) = FOLDL advance init (COUNT_LIST n) in
    ok (fn with fn_blocks := pre ++ DROP n fn.fn_blocks) /\
    ctx.icf_dfg = dfg_build_function (fn with fn_blocks := pre ++ DROP n fn.fn_blocks)` by
    (Induct >- simp[rich_listTheory.COUNT_LIST_SNOC, Abbr `init`, invokeCopyFwdCommonDefsTheory.icf_build_ctx_def] >>
     rpt strip_tac >>
     qpat_x_assum `n <= LENGTH fn.fn_blocks ==> _` mp_tac >>
     simp[rich_listTheory.COUNT_LIST_SNOC, listTheory.FOLDL_SNOC] >>
     Cases_on `FOLDL advance init (COUNT_LIST n)` >> PairCases_on `r` >> simp[] >>
     `DROP n fn.fn_blocks = EL n fn.fn_blocks :: DROP (SUC n) fn.fn_blocks` by
       (simp[arithmeticTheory.ADD1] >> irule rich_listTheory.DROP_EL_CONS >> decide_tac) >>
     pop_assum SUBST1_TAC >>
     simp[Abbr `advance`, pairTheory.UNCURRY, LET_THM, GSYM arithmeticTheory.ADD1] >>
     simp_tac bool_ss [GSYM listTheory.APPEND_ASSOC] >>
     qpat_x_assum `!pre post bb ctx. _`
       (qspecl_then [`r1`, `DROP (SUC n) fn.fn_blocks`, `EL n fn.fn_blocks`, `r0`] mp_tac) >>
     Cases_on `ircf_transform_block r0 fn r1 (DROP (SUC n) fn.fn_blocks) (EL n fn.fn_blocks)` >>
     PairCases_on `r` >> simp[] >> simp_tac bool_ss [GSYM listTheory.APPEND_ASSOC, listTheory.APPEND]) >>
  first_x_assum (qspec_then `LENGTH fn.fn_blocks` mp_tac) >>
  simp[Abbr `ok`, pairTheory.UNCURRY, LET_THM, rich_listTheory.DROP_LENGTH_NIL]
QED

Triviality ricf_return_site_edit:
  m2v_return_site_fact old /\ ricf_function_edit old new /\
  LIST_REL ricf_outputs_edit (fn_insts old) (fn_insts new) ==>
  m2v_return_site_fact new
Proof
  strip_tac >>
  drule readonlyInvokeCopyFwdPlanTheory.ricf_function_edit_insts >> strip_tac >>
  `LIST_REL (\i j. ricf_inst_edit i j /\ ricf_outputs_edit i j)
      (fn_insts old) (fn_insts new)` by fs[listTheory.LIST_REL_EL_EQN] >>
  `!j. MEM j (fn_insts new) ==>
      ?i. MEM i (fn_insts old) /\ ricf_inst_edit i j /\ ricf_outputs_edit i j` by
    (rpt strip_tac >>
     mp_tac (BETA_RULE (Q.ISPECL [`fn_insts old`, `fn_insts new`,
       `\i j. ricf_inst_edit i j /\ ricf_outputs_edit i j`, `j:instruction`]
       listTheory.LIST_REL_MEM_IMP_R)) >> simp[]) >>
  `!i j. ricf_inst_edit i j /\
      (i.inst_opcode = ALLOCA \/ i.inst_opcode = ADD \/ i.inst_opcode = DALLOCA \/
       j.inst_opcode = RETURN) ==>
      j = i` by
    (simp[readonlyInvokeCopyFwdPlanTheory.ricf_inst_edit_def] >> rpt strip_tac >> gvs[]) >>
  `!d v. MEM d (fn_insts old) /\
      (d.inst_opcode = ALLOCA \/ d.inst_opcode = ADD \/ d.inst_opcode = DALLOCA) /\
      (!i. MEM i (fn_insts old) /\ MEM v i.inst_outputs ==> i = d) ==>
      MEM d (fn_insts new) /\
      (!j. MEM j (fn_insts new) /\ MEM v j.inst_outputs ==> j = d)` by
    (rpt gen_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >> conj_tac
     >- (drule_all listTheory.LIST_REL_MEM_IMP >> strip_tac >> metis_tac[]) >>
     rpt strip_tac >>
     qpat_x_assum `!j. MEM j (fn_insts new) ==> _`
       (qspec_then `j` mp_tac) >> simp[] >> strip_tac >>
     `MEM v i.inst_outputs` by
       (qpat_x_assum `ricf_outputs_edit i j` mp_tac >>
        simp[readonlyInvokeCopyFwdPlanTheory.ricf_outputs_edit_def] >> strip_tac >> fs[]) >>
     `i = d` by metis_tac[] >> metis_tac[]) >>
  rewrite_tac[m2v_return_site_fact_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!j. MEM j (fn_insts new) ==> _`
    (qspec_then `inst` (fn th =>
      qpat_assum `MEM inst (fn_insts new)` (strip_assume_tac o MATCH_MP th))) >>
  `inst = i` by metis_tac[] >>
  qpat_x_assum `inst = i` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `m2v_return_site_fact old` mp_tac >>
  rewrite_tac[m2v_return_site_fact_def] >>
  disch_then (qspecl_then [`inst`, `v`, `rest`] (fn th =>
    qpat_assum `MEM inst (fn_insts old)` (fn mem_th =>
    qpat_assum `inst.inst_opcode = RETURN` (fn op_th =>
    qpat_assum `inst.inst_operands = Var v :: rest` (fn arg_th =>
      qx_choose_then `d` strip_assume_tac (MP th (CONJ mem_th (CONJ op_th arg_th)))))))) >>
  `MEM d (fn_insts new) /\
    (!j. MEM j (fn_insts new) /\ MEM v j.inst_outputs ==> j = d)` by
    (qpat_assum `!d v. MEM d (fn_insts old) /\ _ ==> _`
      (qspecl_then [`d`, `v`] MATCH_MP_TAC) >>
     rpt conj_tac >- first_assum ACCEPT_TAC >- metis_tac[] >>
     first_assum ACCEPT_TAC) >>
  qexists_tac `d` >>
  (rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC)
  >- (disj1_tac >> conj_tac >> first_assum ACCEPT_TAC)
  >~ [`c <> 0w`]
  >- (disj2_tac >> disj1_tac >> conj_tac >- first_assum ACCEPT_TAC >>
  `MEM e (fn_insts new) /\
    (!j. MEM j (fn_insts new) /\ MEM b j.inst_outputs ==> j = e)` by
    (qpat_assum `!d v. MEM d (fn_insts old) /\ _ ==> _`
      (qspecl_then [`e`, `b`] MATCH_MP_TAC) >>
     rpt conj_tac >- first_assum ACCEPT_TAC >- metis_tac[] >>
     first_assum ACCEPT_TAC) >>
  qexists_tac `b` >> qexists_tac `c` >> qexists_tac `e` >>
  rpt conj_tac >> first_assum ACCEPT_TAC) >>
  ntac 2 disj2_tac >> first_assum ACCEPT_TAC
QED

Triviality ricf_return_site_clear_nops:
  m2v_return_site_fact fn ==>
  m2v_return_site_fact (clear_nops_function fn)
Proof
  simp[m2v_return_site_fact_def, icfOutputsSingleTheory.fn_insts_clear_nops_filter,
       listTheory.MEM_FILTER] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`inst`, `v`, `rest`] mp_tac) >>
  simp[] >> disch_then (qx_choose_then `d` strip_assume_tac) >>
  qexists_tac `d` >> simp[] >>
  qexists_tac `e` >> simp[]
QED

Theorem m2v_return_site_ricf_carry:
  !rule meta fns rma fn fn'.
    wf_function fn /\ (m2v_return_site_fact fn /\ fn_nonassign_outputs_single_def fn) /\
    ricf_transform_function rule meta fns rma fn = SOME fn' ==>
    m2v_return_site_fact fn' /\ fn_nonassign_outputs_single_def fn'
Proof
  rpt gen_tac >> strip_tac >>
  `fn_inst_ids_distinct fn` by fs[venomWfTheory.wf_function_def] >>
  reverse conj_tac >- metis_tac[o2PreWalkSingleWritersTheory.ricf_nonassign_writers] >>
  `!f. fn_inst_ids_distinct f <=> ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts f))` by
    simp[venomWfTheory.fn_inst_ids_distinct_def, venomInstTheory.fn_insts_def,
         venomFnInstsProofsTheory.fn_insts_blocks_map_id] >>
  MATCH_MP_TAC (BETA_RULE (Q.INST [`keep` |-> `\cur.
    fn_inst_ids_distinct cur /\ m2v_return_site_fact cur`,
    `out_ok` |-> `m2v_return_site_fact`, `fn` |-> `fn`, `fn'` |-> `fn'`,
    `rule` |-> `rule`, `fn_meta` |-> `meta`, `ctx_fns` |-> `fns`, `rma` |-> `rma`]
    readonlyInvokeCopyFwdLabelsTheory.ricf_transform_invariant)) >>
  rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC
  >- (rpt strip_tac >>
      drule_all readonlyInvokeCopyFwdLabelsTheory.ricf_step_edits >> strip_tac >>
      metis_tac[readonlyInvokeCopyFwdPlanTheory.ricf_function_edit_ids, ricf_return_site_edit])
  >- (rpt strip_tac >> metis_tac[ricf_return_site_clear_nops]) >>
  first_assum ACCEPT_TAC
QED
