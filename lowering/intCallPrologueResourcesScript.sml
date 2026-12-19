Theory intCallPrologueResources
Ancestors
  intCallCallee fragExecMem memoryValueEncoding
  loweringStateRelDefs bodyPtrDefs ptrDiscipline venomMemDefs venomState
  vyperState finite_map list localPtrsProps

Theorem internal_prologue_local_memloc[local]:
  !cenv params env idx s name entry.
    internal_args_rel cenv params env idx s.vs_params s.vs_alloca_next s.vs_memory /\
    lookup_scopes name [env] = SOME entry ==>
    ?off sz. FLOOKUP cenv.ce_vars name = SOME (MemLoc off sz)
Proof
  rpt gen_tac >> simp[internal_args_rel_def, lookup_scopes_def] >>
  strip_tac >> gvs[AllCaseEqs()] >>
  `name IN FDOM env` by fs[FLOOKUP_DEF] >>
  `MEM name (MAP FST params)` by gvs[] >>
  gvs[MEM_EL, EL_MAP] >>
  qpat_x_assum `!i. i < LENGTH params ==> _` drule >>
  metis_tac[]
QED

Theorem internal_args_prologue_resources:
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
       internal_args_rel ce params env idx s.vs_params s.vs_alloca_next m) /\
  s.vs_allocas = FEMPTY /\ fresh_vars_wrt st s /\
  LENGTH s.vs_params <= LENGTH PG /\
  (!i off sz. i < LENGTH params /\ ~SND (EL i params) /\
    FLOOKUP ce.ce_vars (FST (EL i params)) = SOME (MemLoc off sz) ==>
    ?b cap. EL (idx + i) PG = SOME (b,cap) /\
            b <= w2n (EL (idx + i) s.vs_params) /\
            w2n (EL (idx + i) s.vs_params) + sz <= b + cap) ==>
  ALL_DISTINCT (MAP FST params) /\
  idx + LENGTH params <= LENGTH s.vs_params /\
  LENGTH s.vs_params < dimword (:256) /\
  ?mr. mat_inv func ce env st s s.vs_alloca_next mr /\
    (!n b sz. mr n = SOME (b,sz) <=>
      ?i off. i < LENGTH params /\ ~SND (EL i params) /\
        FST (EL i params) = n /\
        FLOOKUP ce.ce_vars n = SOME (MemLoc off sz) /\
        b = w2n (EL (idx + i) s.vs_params)) /\
    (!n1 n2 b1 sz1 b2 sz2.
      n1 <> n2 /\ mr n1 = SOME (b1,sz1) /\ mr n2 = SOME (b2,sz2) ==>
      regions_disjoint b1 sz1 b2 sz2) /\
    (!i. i < LENGTH params ==> ?off sz entry.
      FLOOKUP ce.ce_vars (FST (EL i params)) = SOME (MemLoc off sz) /\
      FLOOKUP env (FST (EL i params)) = SOME entry /\
      type_memory_size entry.type <= sz /\ val_wf entry.type entry.value /\
      if SND (EL i params) then
        32 <= sz /\ !b m. mem_word_at b m = EL (idx + i) s.vs_params ==>
          memory_value_rel entry.type entry.value b m
      else
        mr (FST (EL i params)) = SOME (w2n (EL (idx + i) s.vs_params),sz) /\
        w2n (EL (idx + i) s.vs_params) + sz <= s.vs_alloca_next /\
        idx + i < LENGTH PG /\
        (?b cap. EL (idx + i) PG = SOME (b,cap) /\
                 b <= w2n (EL (idx + i) s.vs_params) /\
                 w2n (EL (idx + i) s.vs_params) + sz <= b + cap) /\
        !m. mem_agree_outside tn.t_mem s.vs_memory m ==>
          memory_value_rel entry.type entry.value (w2n (EL (idx + i) s.vs_params)) m)
Proof
  strip_tac >>
  `internal_args_rel ce params env idx s.vs_params s.vs_alloca_next s.vs_memory` by
    (first_x_assum irule >> simp[mem_agree_outside_def]) >>
  `?mr.
      (!n b sz. mr n = SOME (b,sz) <=>
        ?i off. i < LENGTH params /\ ~SND (EL i params) /\
          FST (EL i params) = n /\
          FLOOKUP ce.ce_vars n = SOME (MemLoc off sz) /\
          b = w2n (EL (idx + i) s.vs_params)) /\
      (!i off sz. i < LENGTH params /\ ~SND (EL i params) /\
         FLOOKUP ce.ce_vars (FST (EL i params)) = SOME (MemLoc off sz) ==>
         mr (FST (EL i params)) = SOME (w2n (EL (idx + i) s.vs_params), sz)) /\
      (!n1 n2 b1 sz1 b2 sz2.
         n1 <> n2 /\ mr n1 = SOME (b1, sz1) /\ mr n2 = SOME (b2, sz2) ==>
         regions_disjoint b1 sz1 b2 sz2)` by
    (`ALL_DISTINCT (MAP FST params)` by fs[internal_args_rel_def] >>
     `!i j. i < LENGTH params /\ j < LENGTH params /\
        FST (EL i params) = FST (EL j params) ==> i = j` by
       (fs[EL_ALL_DISTINCT_EL_EQ, EL_MAP] >> metis_tac[]) >>
     `?mr. !n b sz. mr n = SOME (b,sz) <=>
         ?i off. i < LENGTH params /\ ~SND (EL i params) /\
           FST (EL i params) = n /\
           FLOOKUP ce.ce_vars n = SOME (MemLoc off sz) /\
           b = w2n (EL (idx + i) s.vs_params)` by
       (simp[GSYM SKOLEM_THM] >> gen_tac >>
        Cases_on `?i off sz. i < LENGTH params /\ ~SND (EL i params) /\
           FST (EL i params) = n /\
           FLOOKUP ce.ce_vars n = SOME (MemLoc off sz)`
        >- (pop_assum strip_assume_tac >>
            qexists_tac `SOME (w2n (EL (idx + i) s.vs_params),sz)` >>
            rpt gen_tac >> eq_tac
            >- (strip_tac >> gvs[] >> metis_tac[]) >>
            strip_tac >> `i = i'` by metis_tac[] >> gvs[]) >>
        qexists_tac `NONE` >> simp[] >> metis_tac[]) >>
     qexists_tac `mr` >> conj_tac
     >- (first_assum ACCEPT_TAC) >>
     conj_tac
     >- (rpt strip_tac >> simp[] >> metis_tac[]) >>
     rpt strip_tac >>
     gvs[] >> fs[internal_args_rel_def] >>
     `i <> i'` by (strip_tac >> gvs[]) >>
     qpat_x_assum `!i j offi szi offj szj. _` drule_all >>
     simp[arithmeticTheory.ADD_COMM]) >>
  pop_assum strip_assume_tac >>
  `local_ptrs_rel func ce [env] s /\
    (!name b sz. ~local_region ce [env] s name b sz)` by
    (fs[local_ptrs_rel_def, local_region_def] >> rpt strip_tac >>
     drule_all internal_prologue_local_memloc >> strip_tac >> gvs[]) >>
  `mat_inv func ce env st s s.vs_alloca_next mr` by
    simp[mat_inv_def, alloca_inv_def, allocas_non_overlapping_def, alloca_next_valid_def] >>
  qpat_assum `internal_args_rel _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [internal_args_rel_def]) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >> qexists_tac `mr` >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  gen_tac >> disch_tac >>
  qpat_assum `!j. j < LENGTH params ==> ?off sz entry. _` drule >>
  disch_then (qx_choosel_then [`off`,`sz`,`e`] strip_assume_tac) >>
  qexistsl_tac [`off`,`sz`,`e`] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  Cases_on `SND (EL i params)` >- fs[] >>
  `mr (FST (EL i params)) = SOME (w2n (EL (idx + i) s.vs_params),sz)` by
    (qpat_assum `!j ofs z. _ ==> mr _ = _`
        (qspecl_then [`i`,`off`,`sz`] irule) >> simp[]) >>
  `idx + i < LENGTH PG` by decide_tac >>
  `?b cap. EL (idx + i) PG = SOME (b,cap) /\
     b <= w2n (EL (idx + i) s.vs_params) /\
     w2n (EL (idx + i) s.vs_params) + sz <= b + cap` by
    (qpat_assum `!j ofs z. _ ==> ?b cap. _`
        (qspecl_then [`i`,`off`,`sz`] irule) >> simp[]) >>
  qpat_x_assum `!n b z. mr n = SOME (b,z) <=> _` kall_tac >> fs[] >>
  gen_tac >> disch_tac >>
  qpat_assum `!m. mem_agree_outside _ _ m ==> internal_args_rel _ _ _ _ _ _ m`
    (drule_then (mp_tac o cj 5 o REWRITE_RULE [internal_args_rel_def])) >>
  disch_then (qspec_then `i` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choosel_then [`off'`,`sz'`,`e'`] strip_assume_tac) >>
  `e' = e` by
    (qpat_assum `FLOOKUP env _ = SOME e'` mp_tac >>
     qpat_assum `FLOOKUP env _ = SOME e` (once_rewrite_tac o single) >>
     simp[NoAsms]) >>
  gvs[arithmeticTheory.ADD_COMM]
QED
