Theory concretizePtrDallocaHistoricalDemand
Ancestors
  concretizePtrStructuralTranscript
  concretizePtrStructuralTrace concretizePtrEventEmbedding
  concretizePtrChronologicalHistory list rich_list arithmetic

Theorem ptr_dalloca_transcript_departure_cut:
  !R vs C C' h endpoint ht at done tokens registry births PT TG saved entries H.
  ptr_structural_transcript R vs C C' h endpoint ht at done tokens registry births
    PT TG saved entries H ==>
  !q ts rw bw PTw TGw sw ew.
    q < LENGTH done /\
    EL (EL q done) H = (ts,rw,bw,PTw,TGw,sw,ew) ==>
    ptr_structural_transcript R vs C C'
      (TAKE (SUC (EL q done)) h) (EL (EL q done) h) (TAKE (SUC q) ht) (EL q ht)
      (TAKE q done) ts rw bw PTw TGw sw ew (TAKE (SUC (EL q done)) H)
Proof
  ho_match_mp_tac ptr_structural_transcript_strongind >> rpt conj_tac
  >- simp[]
  >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >> rpt gen_tac >> strip_tac >>
      drule ptr_structural_transcript_endpoint >> strip_tac >>
      drule ptr_structural_transcript_erasure >> strip_tac >>
      drule ptr_structural_trace_embedding >> strip_tac >>
      `EL q done < LENGTH h` by
        (gvs[ptr_event_embedding_def, EVERY_EL] >>
         first_x_assum drule >> simp[EL_APPEND_EQN]) >>
      `SUC (EL q done) - LENGTH h = 0` by decide_tac >>
      simp[TAKE_APPEND, EL_APPEND_EQN] >> fs[EL_APPEND_EQN] >> first_x_assum irule >> simp[]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >> rpt gen_tac >> strip_tac >>
  drule ptr_structural_transcript_endpoint >> strip_tac >>
  drule ptr_structural_transcript_erasure >> strip_tac >>
  drule ptr_structural_trace_embedding >> strip_tac >>
  Cases_on `q < LENGTH done`
  >- (`EL q done < LENGTH h` by
        (gvs[ptr_event_embedding_def, EVERY_EL] >>
         first_x_assum drule >> simp[EL_APPEND_EQN]) >>
      `SUC (EL q done) - LENGTH h = 0 /\ SUC q - LENGTH ht = 0 /\ q - LENGTH done = 0`
        by decide_tac >> simp[TAKE_APPEND, EL_APPEND_EQN] >> fs[EL_APPEND_EQN] >>
      first_x_assum irule >> simp[]) >>
  `q = LENGTH done` by gvs[] >>
  drule ptr_structural_trace_source >> strip_tac >>
  drule ptr_chrono_history_end >> strip_tac >>
  drule ptr_structural_trace_target >> strip_tac >>
  drule ptr_chrono_history_end >> strip_tac >>
  `H <> []` by (Cases_on `H` >> gvs[]) >>
  `SUC (LENGTH h - 1) = LENGTH h /\
   LENGTH h - 1 = PRE (LENGTH h) /\ LENGTH done = PRE (LENGTH ht) /\
   SUC (LENGTH done) - LENGTH ht = 0` by decide_tac >>
  `SUC (PRE (LENGTH ht)) - LENGTH ht = 0` by decide_tac >>
  simp[TAKE_APPEND, TAKE_LENGTH_TOO_LONG, EL_APPEND_EQN] >>
  qpat_x_assum `LENGTH h - 1 = PRE (LENGTH h)` kall_tac >>
  qpat_x_assum `LENGTH done = PRE (LENGTH ht)` kall_tac >>
  gvs[EL_APPEND_EQN, LAST_EL, PRE_SUB1]
QED
