Theory concretizePtrStructuralTrace
Ancestors
  concretizePtrEventEmbedding concretizePtrSourceOwnership
  concretizePtrActivationBirths concretizePtrActivationChronology
  concretizePtrOwnerPath concretizePtrChronologicalHistory
  venomExecSemantics venomInst opcodeClass
  finite_map list rich_list arithmetic

(* done records the source indices of departed target observations. *)
Inductive ptr_structural_trace:
[~root:]
  (!R vs0 C Ct a at.
    ptr_chrono_history vs0 C [a] a /\ a.po_stack = [] /\
    ptr_chrono_history vs0 Ct [at] at /\ at.po_stack = [] /\
    R a.po_fn at.po_fn ==>
    ptr_structural_trace R vs0 C Ct [a] a [at] at [] [0]
      (FEMPTY |+ (0,a.po_fn)) (ptr_birth_lift 0 a.po_state.vs_allocas)
      [] FEMPTY [] (FEMPTY |+ (0,0)))
[~pair:]
  (!R vs0 C Ct h a ht at done tokens registry births PT TG saved entries
      b bt PT' TG' saved'.
    ptr_structural_trace R vs0 C Ct h a ht at done tokens registry births PT TG saved entries /\
    ptr_tagged_chrono_step C (HD tokens) a b PT TG saved PT' TG' saved' /\
    ptr_chrono_step Ct at bt /\
    a.po_inst.inst_id = at.po_inst.inst_id /\
    ((LENGTH b.po_stack = LENGTH a.po_stack /\ LENGTH bt.po_stack = LENGTH at.po_stack) \/
     (LENGTH b.po_stack = SUC (LENGTH a.po_stack) /\
      LENGTH bt.po_stack = SUC (LENGTH at.po_stack) /\ R b.po_fn bt.po_fn) \/
     (LENGTH a.po_stack = SUC (LENGTH b.po_stack) /\
      LENGTH at.po_stack = SUC (LENGTH bt.po_stack))) ==>
    ptr_structural_trace R vs0 C Ct (h ++ [b]) b (ht ++ [bt]) bt
      (done ++ [LENGTH h - 1])
      (ptr_activation_tokens h a b tokens) (ptr_activation_registry h a b registry)
      (ptr_birth_overlay (HD (ptr_activation_tokens h a b tokens)) b.po_state.vs_allocas births)
      PT' TG' saved'
      (if LENGTH b.po_stack = SUC (LENGTH a.po_stack)
       then entries |+ (LENGTH h,LENGTH ht) else entries))
End

Theorem ptr_structural_trace_source:
  !R vs0 C Ct h a ht at done tokens registry births PT TG saved entries.
  ptr_structural_trace R vs0 C Ct h a ht at done tokens registry births PT TG saved entries ==>
  ptr_chrono_history vs0 C h a
Proof
  ho_match_mp_tac ptr_structural_trace_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  metis_tac[ptr_tagged_chrono_step_projection, ptr_chrono_history_rules]
QED

Theorem ptr_structural_trace_target:
  !R vs0 C Ct h a ht at done tokens registry births PT TG saved entries.
  ptr_structural_trace R vs0 C Ct h a ht at done tokens registry births PT TG saved entries ==>
  ptr_chrono_history vs0 Ct ht at
Proof
  ho_match_mp_tac ptr_structural_trace_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  metis_tac[ptr_chrono_history_rules]
QED

Theorem ptr_structural_trace_ownership:
  !R vs0 C Ct h a ht at done tokens registry births PT TG saved entries.
  ptr_structural_trace R vs0 C Ct h a ht at done tokens registry births PT TG saved entries ==>
  ptr_source_ownership vs0 C h a tokens registry births PT TG saved
Proof
  ho_match_mp_tac ptr_structural_trace_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  metis_tac[ptr_source_ownership_rules]
QED

Theorem ptr_structural_trace_samples[local]:
  !R vs0 C Ct h a ht at done tokens registry births PT TG saved entries.
  ptr_structural_trace R vs0 C Ct h a ht at done tokens registry births PT TG saved entries ==>
  0 < LENGTH h /\ LENGTH done + 1 = LENGTH ht /\
  EVERY (\i. i < LENGTH h - 1) done /\
  (!i j. i < j /\ j < LENGTH done ==> EL i done < EL j done)
Proof
  ho_match_mp_tac ptr_structural_trace_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- simp[] >>
  (simp[EVERY_APPEND] >> conj_tac
   >- (gvs[EVERY_MEM] >> rpt strip_tac >> qpat_x_assum `!i. MEM i done ==> _` drule >> decide_tac) >>
   rpt strip_tac >> Cases_on `j < LENGTH done`
   >- (simp[EL_APPEND_EQN] >> first_x_assum irule >> simp[]) >>
   `j = LENGTH done` by decide_tac >> gvs[EL_APPEND_EQN, EVERY_EL] >>
   first_x_assum irule >> decide_tac)
QED

Theorem ptr_structural_trace_embedding:
  ptr_structural_trace R vs0 C Ct h a ht at done tokens registry births PT TG saved entries ==>
  LENGTH done + 1 = LENGTH ht /\ ptr_event_embedding h ht (done ++ [LENGTH h - 1])
Proof
  strip_tac >> drule ptr_structural_trace_samples >> strip_tac >>
  simp[ptr_event_embedding_def, EVERY_APPEND] >> conj_tac
  >- (gvs[EVERY_MEM] >> rpt strip_tac >> qpat_x_assum `!i. MEM i done ==> _` drule >> decide_tac) >>
  rpt strip_tac >> Cases_on `j < LENGTH done`
  >- (simp[EL_APPEND_EQN] >> first_x_assum irule >> simp[]) >>
  `j = LENGTH done` by decide_tac >> gvs[EL_APPEND_EQN, EVERY_EL] >>
  first_x_assum irule >> decide_tac
QED

Theorem ptr_paired_owner_step[local]:
  ptr_chrono_step C a b /\ ptr_chrono_step Ct at bt /\
  LENGTH a.po_stack = LENGTH at.po_stack /\
  (!d. d <= LENGTH a.po_stack ==>
    R (ptr_owner_view d a).cf_fn (ptr_owner_view d at).cf_fn) /\
  ((LENGTH b.po_stack = LENGTH a.po_stack /\ LENGTH bt.po_stack = LENGTH at.po_stack) \/
   (LENGTH b.po_stack = SUC (LENGTH a.po_stack) /\
    LENGTH bt.po_stack = SUC (LENGTH at.po_stack) /\ R b.po_fn bt.po_fn) \/
   (LENGTH a.po_stack = SUC (LENGTH b.po_stack) /\
    LENGTH at.po_stack = SUC (LENGTH bt.po_stack))) ==>
  !d. d <= LENGTH b.po_stack ==>
    R (ptr_owner_view d b).cf_fn (ptr_owner_view d bt).cf_fn
Proof
  strip_tac >> rpt strip_tac
  >- metis_tac[ptr_owner_view_step_function]
  >- (Cases_on `d = LENGTH b.po_stack`
      >- simp[ptr_owner_view_def] >>
      `d <= LENGTH a.po_stack /\ d <= LENGTH at.po_stack /\ d <= LENGTH bt.po_stack`
        by decide_tac >> metis_tac[ptr_owner_view_step_function]) >>
  `d <= LENGTH a.po_stack /\ d <= LENGTH at.po_stack /\ d <= LENGTH bt.po_stack`
    by decide_tac >> metis_tac[ptr_owner_view_step_function]
QED

Theorem ptr_structural_trace_owner_alignment:
  !R vs0 C Ct h a ht at done tokens registry births PT TG saved entries.
  ptr_structural_trace R vs0 C Ct h a ht at done tokens registry births PT TG saved entries ==>
  LENGTH a.po_stack = LENGTH at.po_stack /\
  (!d. d <= LENGTH a.po_stack ==>
    R (ptr_owner_view d a).cf_fn (ptr_owner_view d at).cf_fn)
Proof
  ho_match_mp_tac ptr_structural_trace_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- simp[ptr_owner_view_def] >>
  (conj_tac >- decide_tac >> rpt strip_tac >> irule ptr_paired_owner_step >>
   metis_tac[ptr_tagged_chrono_step_projection])
QED

Theorem ptr_structural_trace_entry_domain:
  !R vs0 C Ct h a ht at done tokens registry births PT TG saved entries.
  ptr_structural_trace R vs0 C Ct h a ht at done tokens registry births PT TG saved entries ==>
  FDOM entries = FDOM registry
Proof
  ho_match_mp_tac ptr_structural_trace_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- simp[] >>
  simp[ptr_activation_registry_def]
QED

Theorem ptr_structural_trace_entry_sound:
  !R vs0 C Ct h a ht at done tokens registry births PT TG saved entries.
  ptr_structural_trace R vs0 C Ct h a ht at done tokens registry births PT TG saved entries ==>
  !t j. FLOOKUP entries t = SOME j ==>
    t < LENGTH h /\ j < LENGTH ht /\
    ?fn. FLOOKUP registry t = SOME fn /\ R fn (EL j ht).po_fn
Proof
  ho_match_mp_tac ptr_structural_trace_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- simp[FLOOKUP_UPDATE] >>
  (simp[ptr_activation_registry_def, FLOOKUP_UPDATE] >> rpt gen_tac >> strip_tac >>
   gvs[AllCaseEqs()] >> simp[EL_APPEND_EQN] >>
   qpat_x_assum `!t j. _` (qspecl_then [`t`,`j`] mp_tac) >>
   simp[] >> strip_tac >> simp[] >> decide_tac)
QED

Theorem ptr_structural_trace_root_entry:
  !R vs0 C Ct h a ht at done tokens registry births PT TG saved entries.
  ptr_structural_trace R vs0 C Ct h a ht at done tokens registry births PT TG saved entries ==>
  0 < LENGTH h /\ FLOOKUP entries 0 = SOME 0
Proof
  ho_match_mp_tac ptr_structural_trace_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  simp[FLOOKUP_UPDATE] >> Cases_on `h` >> gvs[]
QED

Theorem ptr_structural_trace_entry_retained:
  ptr_structural_trace R vs0 C Ct h a ht at done tokens registry births PT TG saved entries /\
  FLOOKUP entries t = SOME j ==>
  FLOOKUP (if LENGTH b.po_stack = SUC (LENGTH a.po_stack)
           then entries |+ (LENGTH h,LENGTH ht) else entries) t = SOME j
Proof
  strip_tac >> drule_all ptr_structural_trace_entry_sound >> strip_tac >>
  `t <> LENGTH h` by decide_tac >>
  Cases_on `LENGTH b.po_stack = SUC (LENGTH a.po_stack)` >> simp[FLOOKUP_UPDATE]
QED

Theorem ptr_chrono_history_prefix:
  !vs0 C h a. ptr_chrono_history vs0 C h a ==>
  !n. n < LENGTH h ==>
    ptr_chrono_history vs0 C (TAKE (SUC n) h) (EL n h)
Proof
  ho_match_mp_tac ptr_chrono_history_strongind >> conj_tac
  >- (rpt strip_tac >> `n = 0` by gvs[] >>
      gvs[] >> metis_tac[ptr_chrono_history_rules]) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `n < LENGTH h`
  >- (`SUC n - LENGTH h = 0` by decide_tac >>
      simp[TAKE_APPEND, EL_APPEND_EQN] >> first_x_assum irule >> simp[]) >>
  `n = LENGTH h` by gvs[] >> gvs[TAKE_LENGTH_TOO_LONG, EL_APPEND_EQN] >>
  metis_tac[ptr_chrono_history_rules]
QED

Theorem ptr_structural_trace_sample_ownership:
  ptr_structural_trace R vs0 C Ct h a ht at done tokens registry births PT TG saved entries /\
  j < LENGTH ht ==>
  ?tokensj registryj birthsj PTj TGj savedj.
    ptr_source_ownership vs0 C
      (TAKE (SUC (EL j (done ++ [LENGTH h - 1]))) h)
      (EL (EL j (done ++ [LENGTH h - 1])) h)
      tokensj registryj birthsj PTj TGj savedj
Proof
  strip_tac >> drule ptr_structural_trace_embedding >> strip_tac >>
  `EL j (done ++ [LENGTH h - 1]) < LENGTH h` by
    (gvs[ptr_event_embedding_def, EVERY_EL] >> Cases_on `j < LENGTH done`
     >- (simp[EL_APPEND_EQN] >> first_x_assum irule >> simp[]) >>
     `j = LENGTH done` by decide_tac >> simp[EL_APPEND_EQN]) >>
  drule ptr_structural_trace_source >> strip_tac >>
  drule_all ptr_chrono_history_prefix >> strip_tac >>
  metis_tac[ptr_source_activations_total, ptr_source_birth_caches_total,
    ptr_source_ownership_total]
QED

Theorem ptr_structural_trace_depth:
  ptr_structural_trace R vs0 C Ct h a ht at done tokens registry births PT TG saved entries ==>
  LENGTH tokens = SUC (LENGTH a.po_stack) /\
  LENGTH a.po_stack = LENGTH at.po_stack
Proof
  strip_tac >> drule ptr_structural_trace_owner_alignment >> strip_tac >> simp[] >>
  drule ptr_structural_trace_ownership >> strip_tac >>
  drule ptr_source_ownership_caches >> strip_tac >>
  drule ptr_source_birth_caches_activations >> strip_tac >>
  drule ptr_source_activations_length >> simp[]
QED

Theorem ptr_structural_trace_departures:
  !R vs0 C Ct h a ht at done tokens registry births PT TG saved entries.
  ptr_structural_trace R vs0 C Ct h a ht at done tokens registry births PT TG saved entries ==>
  done = COUNT_LIST (LENGTH h - 1)
Proof
  ho_match_mp_tac ptr_structural_trace_strongind >> simp[COUNT_LIST_def] >> rpt strip_tac >>
  drule ptr_structural_trace_samples >> strip_tac >>
  `LENGTH h = SUC (LENGTH h - 1)` by decide_tac >>
  pop_assum (fn th => ONCE_REWRITE_TAC [th]) >>
  simp[COUNT_LIST_SNOC, SNOC_APPEND]
QED

Theorem ptr_structural_trace_departure_successor:
  !R vs0 C Ct h a ht at done tokens registry births PT TG saved entries.
  ptr_structural_trace R vs0 C Ct h a ht at done tokens registry births PT TG saved entries ==>
  !q. q < LENGTH done ==>
    EL (SUC q) (done ++ [LENGTH h - 1]) = SUC (EL q done) /\
    SUC (EL q done) < LENGTH h
Proof
  rpt gen_tac >> strip_tac >> drule ptr_structural_trace_departures >> strip_tac >>
  qpat_x_assum `done = COUNT_LIST _` SUBST_ALL_TAC >>
  simp[LENGTH_COUNT_LIST] >> rpt strip_tac >>
  `SUC q < LENGTH h /\ LENGTH h = SUC (LENGTH h - 1)` by decide_tac >>
  `COUNT_LIST (LENGTH h - 1) ++ [LENGTH h - 1] = COUNT_LIST (LENGTH h)` by
    (qpat_assum `LENGTH h = SUC _` (fn th => CONV_TAC (RAND_CONV (RAND_CONV (REWR_CONV th)))) >>
     simp[COUNT_LIST_SNOC, SNOC_APPEND]) >>
  fs[EL_COUNT_LIST] >> decide_tac
QED

Theorem ptr_chrono_history_while[local]:
  !vs C h a. ptr_chrono_history vs C h a ==>
  EVERY (\x. Q x.po_prov x.po_taint x.po_fn x.po_inst x.po_state) (FRONT h) ==>
  frame_reachable_while F Q
    vs C a.po_stack a.po_params a.po_prov a.po_taint a.po_fn a.po_inst a.po_state
Proof
  ho_match_mp_tac ptr_chrono_history_strongind >> conj_tac
  >- (simp[ptr_observe_def] >> metis_tac[ptrDisciplineTheory.frame_reachable_while_rules]) >>
  rpt gen_tac >> strip_tac >>
  drule ptr_chrono_history_end >> strip_tac >>
  simp[FRONT_APPEND] >> strip_tac >>
  `EVERY (\x. Q x.po_prov x.po_taint x.po_fn x.po_inst x.po_state) (FRONT h) /\
   Q a.po_prov a.po_taint a.po_fn a.po_inst a.po_state` by
    (qpat_assum `h <> []` (mp_tac o MATCH_MP APPEND_FRONT_LAST) >>
     disch_then (fn th =>
       qpat_assum `EVERY _ h` (mp_tac o PURE_ONCE_REWRITE_RULE [GSYM th])) >>
     simp[EVERY_APPEND]) >>
  `frame_reachable_while F Q
    vs C a.po_stack a.po_params a.po_prov a.po_taint a.po_fn a.po_inst a.po_state` by
    metis_tac[] >>
  qpat_x_assum `ptr_chrono_step C a b` mp_tac >>
  simp[Once ptr_chrono_step_cases, ptr_observe_def] >>
  strip_tac >> gvs[] >>
  metis_tac[SIMP_RULE (srw_ss()) []
    (Q.SPEC `F` ptrDisciplineTheory.frame_reachable_while_rules)]
QED

Theorem ptr_structural_trace_source_while:
  ptr_structural_trace R vs C Ct h a ht at done tokens registry births PT TG saved entries /\
  EVERY (\x. ~decode_stop x.po_prov x.po_taint x.po_fn x.po_state) (FRONT h) /\
  n < LENGTH h ==>
  frame_reachable_while F (\G tn f inst s. ~decode_stop G tn f s)
    vs C (EL n h).po_stack (EL n h).po_params (EL n h).po_prov (EL n h).po_taint
    (EL n h).po_fn (EL n h).po_inst (EL n h).po_state
Proof
  strip_tac >>
  drule ptr_structural_trace_source >> strip_tac >>
  drule_all ptr_chrono_history_prefix >> strip_tac >>
  irule ptr_chrono_history_while >>
  qexists_tac `TAKE (SUC n) h` >> simp[] >>
  `LENGTH (TAKE (SUC n) h) = SUC n` by simp[] >>
  `TAKE (SUC n) h <> []` by (Cases_on `h` >> gvs[]) >>
  simp[FRONT_BY_TAKE, TAKE_TAKE_T, EVERY_EL, EL_TAKE] >>
  qx_gen_tac `m` >> strip_tac >>
  `m < n /\ m < LENGTH h - 1` by decide_tac >>
  `~NULL h` by (Cases_on `h` >> gvs[]) >>
  qpat_assum `EVERY _ (FRONT h)`
    (qspec_then `m` mp_tac o REWRITE_RULE [EVERY_EL]) >>
  simp[listTheory.LENGTH_FRONT, rich_listTheory.EL_FRONT]
QED

Theorem ptr_structural_trace_source_access_ok:
  ptr_structural_trace R vs C Ct h a ht at done tokens registry births PT TG saved entries /\
  ptr_discipline F lo C vs /\
  EVERY (\x. ~decode_stop x.po_prov x.po_taint x.po_fn x.po_state) (FRONT h) /\
  ~decode_stop a.po_prov a.po_taint a.po_fn a.po_state ==>
  !obs. MEM obs h ==> access_ok lo obs.po_prov obs.po_fn obs.po_inst obs.po_state
Proof
  strip_tac >>
  simp[MEM_EL, PULL_EXISTS] >> qx_gen_tac `i` >> strip_tac >>
  drule_all ptr_structural_trace_source_while >> strip_tac >>
  `~decode_stop (EL i h).po_prov (EL i h).po_taint (EL i h).po_fn (EL i h).po_state` by
    (Cases_on `i = LENGTH h - 1`
     >- (drule ptr_structural_trace_source >> strip_tac >>
         drule ptr_chrono_history_end >> strip_tac >>
         `EL i h = a` by metis_tac[LAST_EL, PRE_SUB1] >> simp[]) >>
     `i < LENGTH h - 1 /\ LENGTH h - 1 <= LENGTH h` by decide_tac >>
     `~NULL h` by (Cases_on `h` >> gvs[]) >>
     qpat_assum `EVERY _ (FRONT h)`
       (qspec_then `i` mp_tac o REWRITE_RULE [EVERY_EL]) >>
     simp[listTheory.LENGTH_FRONT, rich_listTheory.EL_FRONT]) >>
  metis_tac[ptrDisciplineTheory.ptr_discipline_def, ptrDisciplineTheory.ptr_state_ok_def]
QED

Theorem ptr_structural_trace_done_while:
  ptr_structural_trace R vs C Ct h a ht at done tokens registry births PT TG saved entries /\
  EVERY (\x. ~decode_stop x.po_prov x.po_taint x.po_fn x.po_state) (FRONT h) /\
  q < LENGTH done ==>
  frame_reachable_while F (\G tn f inst s. ~decode_stop G tn f s)
    vs C (EL (EL q done) h).po_stack (EL (EL q done) h).po_params
    (EL (EL q done) h).po_prov (EL (EL q done) h).po_taint
    (EL (EL q done) h).po_fn (EL (EL q done) h).po_inst (EL (EL q done) h).po_state /\
  ~decode_stop (EL (EL q done) h).po_prov (EL (EL q done) h).po_taint
    (EL (EL q done) h).po_fn (EL (EL q done) h).po_state
Proof
  strip_tac >> conj_tac
  >- (drule ptr_structural_trace_embedding >> strip_tac >>
      `EL q done < LENGTH h` by fs[ptr_event_embedding_def, EVERY_EL, EL_APPEND_EQN] >>
      drule_all ptr_structural_trace_source_while >> simp[]) >>
  drule ptr_structural_trace_embedding >> strip_tac >>
  `EL q (done ++ [LENGTH h - 1]) < EL (LENGTH done) (done ++ [LENGTH h - 1])` by
    (fs[ptr_event_embedding_def] >>
     qpat_assum `!i j. i < j /\ _ ==> EL i (done ++ _) < EL j _`
       (MATCH_MP_TAC o Q.SPECL [`q`, `LENGTH done`]) >> simp[]) >>
  `EL q done < LENGTH h - 1` by fs[EL_APPEND_EQN, EL_CONS] >>
  `~NULL h` by (Cases_on `h` >> gvs[]) >>
  qpat_assum `EVERY _ (FRONT h)`
    (qspec_then `EL q done` mp_tac o REWRITE_RULE [EVERY_EL]) >>
  simp[listTheory.LENGTH_FRONT, rich_listTheory.EL_FRONT]
QED
