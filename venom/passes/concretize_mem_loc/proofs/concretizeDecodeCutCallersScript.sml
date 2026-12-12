Theory concretizeDecodeCutCallers
Ancestors
  concretizePtrPairedPrefix concretizePtrPairedFields concretizePtrChronologicalHistory
  concretizePtrStructuralTrace concretizePtrStructuralTranscript concretizePtrEventEmbedding
  concretizePtrSourceOwnership venomInst list rich_list arithmetic

Theorem ptr_chrono_stack_action[local]:
  !C a b. ptr_chrono_step C a b ==>
    b.po_stack = a.po_stack \/
    (?fr. b.po_stack = fr::a.po_stack /\ ptr_paired_frame fr a /\
          a.po_inst.inst_opcode = INVOKE) \/
    (?fr. a.po_stack = fr::b.po_stack)
Proof
  ho_match_mp_tac ptr_chrono_step_ind >> simp[ptr_observe_def, ptr_paired_frame_def]
QED

Theorem ptr_tagged_stack_action[local]:
  !C token a b PT TG saved PT' TG' saved'.
  ptr_tagged_chrono_step C token a b PT TG saved PT' TG' saved' ==>
    (b.po_stack = a.po_stack /\ saved' = saved) \/
    (?fr. b.po_stack = fr::a.po_stack /\ ptr_paired_frame fr a /\
          a.po_inst.inst_opcode = INVOKE /\ saved' = (PT,TG)::saved) \/
    (?fr tags. a.po_stack = fr::b.po_stack /\ saved = tags::saved')
Proof
  ho_match_mp_tac ptr_tagged_chrono_step_ind >>
  simp[ptr_observe_def, ptr_paired_frame_def] >> metis_tac[]
QED

Theorem ptr_callers_push[local]:
  ptr_paired_callers h ht done H a at saved calls /\
  LENGTH H = LENGTH h /\ h <> [] /\ LENGTH ht = SUC (LENGTH done) /\
  LAST H = (tokens,registry,births,PT,TG,saved,entries) /\
  LAST h = a /\ LAST ht = at /\
  EVERY (\n. n < LENGTH h) done /\
  b.po_stack = fr::a.po_stack /\ bt.po_stack = frt::at.po_stack /\
  ptr_paired_frame fr a /\ ptr_paired_frame frt at /\
  a.po_inst.inst_opcode = INVOKE /\ at.po_inst.inst_opcode = INVOKE ==>
  ptr_paired_callers (h ++ [b]) (ht ++ [bt]) (done ++ [LENGTH h - 1])
    (H ++ [snap]) b bt ((PT,TG)::saved) ((LENGTH h - 1,LENGTH done)::calls)
Proof
  strip_tac >>
  `ptr_paired_callers (h ++ [b]) (ht ++ [bt]) (done ++ [LENGTH h - 1])
     (H ++ [snap]) a at saved calls` by
    (irule ptr_paired_callers_retained >> simp[] >> qexistsl_tac [`a`,`at`] >> simp[]) >>
  fs[ptr_paired_callers_def] >>
  qx_gen_tac `k` >> Cases_on `k` >> simp[] >- (
    `LENGTH ht - 1 = LENGTH done /\ H <> [] /\ ht <> []` by
      (Cases_on `H` >> Cases_on `ht` >> gvs[]) >>
    `EL (LENGTH h - 1) h = a /\ EL (LENGTH done) ht = at /\
     EL (LENGTH h - 1) H = (tokens,registry,births,PT,TG,saved,entries)` by
      (qpat_x_assum `LAST h = a` mp_tac >>
       qpat_x_assum `LAST ht = at` mp_tac >>
       qpat_x_assum `LAST H = _` mp_tac >> simp[LAST_EL, PRE_SUB1]) >>
    `LENGTH h - 1 < LENGTH h /\ LENGTH h - 1 < LENGTH H /\
     LENGTH done < LENGTH ht` by (Cases_on `h` >> gvs[] >> decide_tac) >>
    simp[ptr_paired_call_def, ptr_paired_saved_tags_def, EL_APPEND_EQN]) >>
  simp[]
QED

Theorem ptr_callers_pop[local]:
  ptr_paired_callers h ht done H a at (tags::saved) (call::calls) /\
  LENGTH H = LENGTH h /\ LENGTH done < LENGTH ht /\
  EVERY (\n. n < LENGTH h) done /\
  a.po_stack = fr::b.po_stack /\ at.po_stack = frt::bt.po_stack ==>
  ptr_paired_callers (h ++ [b]) (ht ++ [bt]) (done ++ [LENGTH h - 1])
    (H ++ [snap]) b bt saved calls
Proof
  strip_tac >>
  `ptr_paired_callers (h ++ [b]) (ht ++ [bt]) (done ++ [LENGTH h - 1])
     (H ++ [snap]) a at (tags::saved) (call::calls)` by
    (irule ptr_paired_callers_retained >> simp[] >> qexistsl_tac [`a`,`at`] >> simp[]) >>
  fs[ptr_paired_callers_def] >> rpt strip_tac >>
  first_x_assum (qspec_then `SUC k` mp_tac) >> simp[]
QED

Theorem ptr_structural_transcript_callers:
  !R vs C Ct h a ht at done tokens registry births PT TG saved entries H.
  ptr_structural_transcript R vs C Ct h a ht at done
    tokens registry births PT TG saved entries H ==>
  ?calls. ptr_paired_callers h ht done H a at saved calls
Proof
  ho_match_mp_tac ptr_structural_transcript_strongind >> rpt conj_tac
  >- (rpt strip_tac >> qexists_tac `[]` >> simp[ptr_paired_callers_def]) >>
  rpt gen_tac >> disch_then (map_every strip_assume_tac o CONJUNCTS) >>
  drule ptr_structural_transcript_endpoint >> strip_tac >>
  drule ptr_structural_transcript_erasure >> strip_tac >>
  drule ptr_structural_trace_source >> strip_tac >>
  drule ptr_structural_trace_target >> strip_tac >>
  drule ptr_structural_trace_embedding >> strip_tac >>
  fs[ptr_event_embedding_def, EVERY_APPEND] >>
  `LENGTH done < LENGTH ht` by decide_tac
  >~ [`a.po_inst.inst_opcode = NOP`] >-
    (rename1 `ptr_tagged_chrono_step _ _ _ b _ _ _ _ _ _` >>
     `b.po_stack = a.po_stack /\ saved' = saved` by
       (qpat_x_assum `ptr_tagged_chrono_step _ _ _ _ _ _ _ _ _ _` mp_tac >>
        simp[Once ptr_tagged_chrono_step_cases] >> strip_tac >>
        gvs[ptr_observe_def, is_terminator_def, venomExecSemanticsTheory.step_inst_non_invoke,
            venomExecSemanticsTheory.step_inst_base_def]) >>
     qexists_tac `calls` >>
     irule (SIMP_RULE (srw_ss()) []
       (Q.INST [`ts` |-> `[]:ptr_observation list`, `ds` |-> `[]:num list`]
         ptr_paired_callers_retained)) >>
     simp[] >> qexistsl_tac [`a`,`at`] >> simp[]) >>
  rename1 `ptr_tagged_chrono_step _ _ _ b _ _ _ _ _ _` >>
  rename1 `ptr_chrono_step Ct at bt` >>
  drule ptr_tagged_stack_action >> strip_tac >>
  drule ptr_chrono_stack_action >> strip_tac >> gvs[]
  >~ [`b.po_stack = a.po_stack`] >-
    (rename1 `ptr_paired_callers h ht done H src dst _ calls` >>
     qexists_tac `calls` >> irule ptr_paired_callers_retained >> simp[] >>
     qexistsl_tac [`src`,`dst`] >> simp[])
  >~ [`ptr_paired_frame _ _`] >-
    (rename1 `ptr_paired_callers h ht done H src dst _ calls` >>
     `h <> [] /\ LAST h = src /\ LAST ht = dst` by
       metis_tac[ptr_chrono_history_end] >>
     qexists_tac `(LENGTH h - 1,LENGTH done)::calls` >>
     irule ptr_callers_push >> rpt (goal_assum (drule_at Any)) >> simp[]) >>
  Cases_on `calls` >- fs[ptr_paired_callers_def] >>
  rename1 `ptr_paired_callers h ht done H src dst (tags::saved') (call::calls)` >>
  rename1 `src.po_stack = fr::b.po_stack` >>
  rename1 `dst.po_stack = frt::bt.po_stack` >>
  qexists_tac `calls` >> irule ptr_callers_pop >> simp[] >>
  qexistsl_tac [`src`,`dst`,`call`,`fr`,`frt`,`tags`] >> simp[]
QED
