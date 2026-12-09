Theory decodeFirstStopTrial
Ancestors
  ptrDiscipline decodeReachabilityTrial contextCodegenRel
  venomExecSemantics venomState venomInst relation pair arithmetic

Overload before_stop[local] =
  ``frame_reachable_while (\G tn fn (inst:instruction) s.
      ~decode_stop G tn fn s)``

Overload decode_next[local] =
  ``\fn PG (G,tn,inst,s) (G',tn',inst',t).
      active_inst fn inst s /\ ~is_terminator inst.inst_opcode /\
      inst.inst_opcode <> INVOKE /\
      ?s'. step_inst_base inst s = OK s' /\
           t = (s' with vs_inst_idx := SUC s.vs_inst_idx) /\
           active_inst fn inst' t /\
           G' = step_prov PG G inst s' /\ tn' = step_taint inst s s' tn``

Overload after_stop[local] =
  ``\vs ctx stk PG G tn fn inst s.
      unique_decode_prefix fn s /\
      ?G0 tn0 inst0 s0.
        before_stop vs ctx stk PG G0 tn0 fn inst0 s0 /\
        decode_stop G0 tn0 fn s0 /\
        s0.vs_current_bb = s.vs_current_bb /\ s0.vs_inst_idx < s.vs_inst_idx /\
        TC (decode_next fn PG) (G0,tn0,inst0,s0) (G,tn,inst,s)``

Triviality after_stop_next:
  active_inst fn inst s /\ ~is_terminator inst.inst_opcode /\
  inst.inst_opcode <> INVOKE /\ step_inst fuel ctx inst s = OK s' /\
  active_inst fn inst' (s' with vs_inst_idx := SUC s.vs_inst_idx) /\
  (before_stop vs ctx stk PG G tn fn inst s /\ decode_stop G tn fn s \/
   after_stop vs ctx stk PG G tn fn inst s) ==>
  after_stop vs ctx stk PG (step_prov PG G inst s')
    (step_taint inst s s' tn) fn inst' (s' with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `unique_decode_prefix fn s` by metis_tac[decode_stop_unique_prefix] >>
  drule_all decode_prefix_control >> strip_tac >>
  `s'.vs_current_bb = s.vs_current_bb /\
   unique_decode_prefix fn (s' with vs_inst_idx := SUC s.vs_inst_idx)` by
    metis_tac[] >>
  qabbrev_tac `R = decode_next fn PG` >>
  qmatch_goalsub_abbrev_tac `TC R _ dest` >>
  `TC R (G,tn,inst,s) dest` by
    (irule (CONJUNCT1 (SPEC_ALL TC_RULES)) >>
     simp[Abbr`R`, Abbr`dest`] >>
     qexists_tac `s'` >> simp[] >>
     qpat_x_assum `step_inst fuel ctx inst s = OK s'` mp_tac >>
     simp[step_inst_non_invoke]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `(_ /\ decode_stop G tn fn s) \/ _`
    (DISJ_CASES_THEN strip_assume_tac)
  >- (qexistsl_tac [`G`,`tn`,`inst`,`s`] >> simp[]) >>
  rename1 `TC R (G0,tn0,inst0,s0) (G,tn,inst,s)` >>
  qexistsl_tac [`G0`,`tn0`,`inst0`,`s0`] >>
  simp[LESS_LESS_SUC] >>
  irule (CONJUNCT2 (SPEC_ALL TC_RULES)) >>
  qexists_tac `(G,tn,inst,s)` >> simp[]
QED

val [while_entry, while_next, while_block, while_call, while_ret] =
  map (BETA_RULE o Q.SPEC `\G tn fn (inst:instruction) s. ~decode_stop G tn fn s`)
    (CONJUNCTS frame_reachable_while_rules);

Theorem frame_reachable_first_decode_stop:
  !vs ctx stk PG G tn fn inst s.
    frame_reachable vs ctx stk PG G tn fn inst s ==>
    before_stop vs ctx stk PG G tn fn inst s \/
    after_stop vs ctx stk PG G tn fn inst s
Proof
  ho_match_mp_tac frame_reachable_strongind >> rpt conj_tac
  >- metis_tac[while_entry]
  >- (rpt gen_tac >> strip_tac >>
      Cases_on `decode_stop G tn fn s` >>
      metis_tac[while_next, after_stop_next])
  >- metis_tac[while_block, decode_prefix_control, decode_stop_unique_prefix]
  >- metis_tac[while_call, decode_prefix_control, decode_stop_unique_prefix]
  >> metis_tac[while_ret, decode_prefix_control, decode_stop_unique_prefix]
QED

Theorem ptr_discipline_first_decode_stop:
  ptr_discipline lo ctx vs /\
  frame_reachable vs ctx stk PG G tn fn inst s /\
  ~decode_stop G tn fn s ==>
  ptr_state_ok lo G tn fn inst s \/ after_stop vs ctx stk PG G tn fn inst s
Proof
  strip_tac >>
  drule frame_reachable_first_decode_stop >> disch_then DISJ_CASES_TAC
  >- (disj1_tac >>
      qpat_x_assum `ptr_discipline lo ctx vs`
        (strip_assume_tac o REWRITE_RULE [ptr_discipline_def]) >>
      first_x_assum (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`inst`,`s`] mp_tac) >>
      simp[]) >>
  disj2_tac >> first_assum ACCEPT_TAC
QED
