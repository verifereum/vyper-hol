Theory decodeWindowStutter
Ancestors
  decodeWindowRun decodeAbortDefs venomExecSemantics venomInst venomState
  list arithmetic

Definition decode_window_step_def:
  decode_window_step step_ok i s u <=>
    step_ok i s u \/
    (i.inst_opcode = NOP /\ i.inst_operands = [] /\ i.inst_outputs = [] /\
     step_inst_base i s = OK u)
End

Theorem decode_window_stutter_transport:
  (!xs ys s t. R xs ys s t /\ decode_window_run (decode_window_step step_ok) xs s ==>
     (?j jt. ys = j::jt /\ decode_fault_at j t) \/
     (?j jt. ys = j::jt /\ (?v. decode_window_step step_ok j t v) /\
        !v. decode_window_step step_ok j t v ==>
            R xs jt s (v with vs_inst_idx := SUC t.vs_inst_idx)) \/
     (?i is. xs = i::is /\ ~decode_fault_at i s /\
        ((?u. decode_window_step step_ok i s u /\
              R is ys (u with vs_inst_idx := SUC s.vs_inst_idx) t) \/
         ?j jt. ys = j::jt /\ (?v. decode_window_step step_ok j t v) /\
           !v. decode_window_step step_ok j t v ==>
               ?u. decode_window_step step_ok i s u /\
                   R is jt (u with vs_inst_idx := SUC s.vs_inst_idx)
                     (v with vs_inst_idx := SUC t.vs_inst_idx)))) ==>
  !xs ys s t. R xs ys s t /\ decode_window_run (decode_window_step step_ok) xs s ==>
    decode_window_run (decode_window_step step_ok) ys t
Proof
  disch_tac >>
  `!n xs ys s t. LENGTH xs + LENGTH ys = n ==>
    R xs ys s t /\ decode_window_run (decode_window_step step_ok) xs s ==>
    decode_window_run (decode_window_step step_ok) ys t`
    suffices_by metis_tac[] >>
  completeInduct_on `n` >> rpt gen_tac >>
  disch_then (SUBST_ALL_TAC o SYM) >> strip_tac >>
  `!src dst x y. LENGTH src + LENGTH dst < LENGTH xs + LENGTH ys /\
      R src dst x y /\ decode_window_run (decode_window_step step_ok) src x ==>
      decode_window_run (decode_window_step step_ok) dst y` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `!m. m < _ ==> _` (qspec_then `LENGTH src + LENGTH dst` mp_tac) >>
     simp[] >> disch_then (qspecl_then [`src`, `dst`, `x`, `y`] mp_tac) >>
     simp[]) >>
  qpat_x_assum `!xs ys s t. R xs ys s t /\ _ ==> _` (qspecl_then [`xs`, `ys`, `s`, `t`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (DISJ_CASES_THEN2
    (qx_choosel_then [`j`, `jt`] (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))
    (DISJ_CASES_THEN2
      (qx_choosel_then [`j`, `jt`]
        (CONJUNCTS_THEN2 SUBST_ALL_TAC (map_every ASSUME_TAC o CONJUNCTS)))
      (qx_choosel_then [`i`, `rest`]
        (CONJUNCTS_THEN2 SUBST_ALL_TAC (map_every ASSUME_TAC o CONJUNCTS)))))
  >- simp[Once decode_window_run_def]
  >- (once_rewrite_tac[decode_window_run_def] >> disj2_tac >>
      conj_tac >- first_assum ACCEPT_TAC >> rpt strip_tac >>
      rename1 `decode_window_run _ jt (v with vs_inst_idx := SUC t.vs_inst_idx)` >>
      qpat_x_assum `!src dst x y. LENGTH src + LENGTH dst < _ /\ _ ==> _`
        (qspecl_then [`xs`, `jt`, `s`,
                      `v with vs_inst_idx := SUC t.vs_inst_idx`] mp_tac) >>
      impl_tac
      >- (conj_tac >- (simp[] >> decide_tac) >>
          conj_tac >- (qpat_x_assum `!v. decode_window_step _ j t v ==> _` drule >> simp[]) >>
          first_assum ACCEPT_TAC) >>
      simp[]) >>
  `!u. decode_window_step step_ok i s u ==>
       decode_window_run (decode_window_step step_ok) rest
         (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (qpat_x_assum `decode_window_run _ (i::rest) s` mp_tac >>
     simp[Once decode_window_run_def]) >>
  qpat_x_assum `(?u. decode_window_step _ i s u /\ _) \/ _` (DISJ_CASES_THEN2
    (qx_choose_then `u` (CONJUNCTS_THEN ASSUME_TAC))
    (qx_choosel_then [`j`, `jt`]
      (CONJUNCTS_THEN2 SUBST_ALL_TAC (map_every ASSUME_TAC o CONJUNCTS))))
  >- (qpat_x_assum `!u. decode_window_step _ i s u ==> _`
        (qspec_then `u` mp_tac) >> simp[] >> disch_tac >>
      qpat_x_assum `!src dst x y. LENGTH src + LENGTH dst < _ /\ _ ==> _`
        (qspecl_then [`rest`, `ys`, `u with vs_inst_idx := SUC s.vs_inst_idx`, `t`] mp_tac) >>
      simp[] >> decide_tac) >>
  once_rewrite_tac[decode_window_run_def] >> disj2_tac >>
  conj_tac >- first_assum ACCEPT_TAC >> rpt strip_tac >>
  rename1 `decode_window_run _ jt (v with vs_inst_idx := SUC t.vs_inst_idx)` >>
  qpat_x_assum `!v. decode_window_step _ j t v ==> _`
    (qspec_then `v` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choose_then `u` (CONJUNCTS_THEN ASSUME_TAC)) >>
  qpat_x_assum `!u. decode_window_step _ i s u ==> _`
    (qspec_then `u` mp_tac) >> simp[] >> disch_tac >>
  qpat_x_assum `!src dst x y. LENGTH src + LENGTH dst < _ /\ _ ==> _`
    (qspecl_then [`rest`, `jt`, `u with vs_inst_idx := SUC s.vs_inst_idx`,
                  `v with vs_inst_idx := SUC t.vs_inst_idx`] mp_tac) >>
  simp[] >> decide_tac
QED

Theorem pure_decode_run_instance:
  !xs s. pure_decode_run xs s <=>
    decode_window_run
      (decode_window_step
        (\i t u. (pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT) /\
                  step_inst_base i t = OK u)) xs s
Proof
  Induct >> simp[pure_decode_run_def, decode_window_run_def, decode_window_step_def] >>
  metis_tac[exec_result_11]
QED

Theorem decode_window_stutter_identity_premise:
  !step_ok xs s.
    decode_window_run (decode_window_step step_ok) xs s ==>
    (?i is. xs = i::is /\ decode_fault_at i s) \/
    (?i is. xs = i::is /\ ~decode_fault_at i s /\
      (?v. decode_window_step step_ok i s v) /\
      !v. decode_window_step step_ok i s v ==>
        ?u. decode_window_step step_ok i s u /\ u = v)
Proof
  gen_tac >> Cases >> simp[decode_window_run_def] >> metis_tac[]
QED

Theorem decode_window_stutter_identity_application:
  !step_ok xs ys s t.
    xs = ys /\ s = t /\
    decode_window_run (decode_window_step step_ok) xs s ==>
    decode_window_run (decode_window_step step_ok) ys t
Proof
  gen_tac >>
  mp_tac (BETA_RULE (Q.INST [`R` |-> `\xs ys s t. xs = ys /\ s = t`]
    decode_window_stutter_transport)) >>
  impl_tac
  >- (rpt gen_tac >> strip_tac >> gvs[] >>
      drule decode_window_stutter_identity_premise >>
      disch_then (DISJ_CASES_THEN2
        (qx_choosel_then [`i`, `rest`] strip_assume_tac)
        (qx_choosel_then [`i`, `rest`] (map_every ASSUME_TAC o CONJUNCTS)))
      >- (disj1_tac >> qexistsl_tac [`i`, `rest`] >> simp[]) >>
      disj2_tac >> disj2_tac >>
      qexistsl_tac [`i`, `rest`] >>
      conj_tac >- simp[] >> conj_tac >- simp[] >>
      disj2_tac >> qexistsl_tac [`i`, `rest`] >>
      simp[] >> metis_tac[]) >>
  disch_then (ACCEPT_TAC o REWRITE_RULE [GSYM CONJ_ASSOC])
QED
