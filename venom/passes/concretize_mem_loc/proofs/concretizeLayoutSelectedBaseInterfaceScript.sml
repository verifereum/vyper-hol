Theory concretizeLayoutSelectedBaseInterface
Ancestors concretizeLayoutCutSafe frameSelectedSimulation concretizeLayoutAlignedControl
  concretizeLayoutPhaseExternal concretizeLayoutPhaseCorridor
  frameFiniteJointDecoration frameSelectedDecoration concretizeLayoutEntryFlags
  concretizeLayoutScopedPhase concretizeLayoutPhaseOrigin frameControlAgreement
  venomExecSemantics venomInst list arithmetic

(* Source-only lookahead.  The semantic endpoint remains at n; this edge is
   consumed by the enclosing block, not by the base-step simulation. *)
Definition layout_base_lookahead_def:
  layout_base_lookahead C q0 path q n i s <=>
    !p. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
      step_inst_base i s = OK p ==>
      ?fuel qn. selected_segment C q0 path n q
        [(SOME (OriginOrdinary fuel p),qn)] qn
End

Definition layout_base_witness_def:
  (layout_base_witness D lo vs0 C C' q0 es qs qend q n i s j t (INL a) <=>
    ~a.lop_pending /\ a.lop_config = q /\ a.lop_cursor = n /\
    layout_aligned_entry D lo vs0 C C' q0 es qs qend a s t /\
    get_instruction a.lop_origin.lbo_source s.vs_inst_idx = SOME i /\
    get_instruction a.lop_origin.lbo_target t.vs_inst_idx = SOME j) /\
  (layout_base_witness D lo vs0 C C' q0 es qs qend q n i s j t (INR a) <=>
    ~a.ltp_pending /\ layout_corridor_entry C a s t /\
    get_instruction a.ltp_origin.lbo_source s.vs_inst_idx = SOME i /\
    get_instruction a.ltp_origin.lbo_target t.vs_inst_idx = SOME j)
End

Theorem layout_base_lookahead_term:
  is_terminator i.inst_opcode ==>
  layout_base_lookahead C q0 path q n i s
Proof
  simp[layout_base_lookahead_def]
QED

Theorem layout_base_lookahead_exit:
  decorated_step C i s r q n w qe d /\ (!p. r <> OK p) ==>
  layout_base_lookahead C q0 path q n i s
Proof
  simp[layout_base_lookahead_def] >> rpt strip_tac >>
  qpat_x_assum `decorated_step _ _ _ _ _ _ _ _ _` mp_tac >>
  once_rewrite_tac[decorated_step_cases] >> simp[] >> metis_tac[]
QED

Theorem layout_base_lookahead_next:
  decorated_step C i s (OK post) q n ws qm ds /\
  decoration_consumes C i q post qm ev qn /\
  selected_segment C q0 path n q (ws ++ [(ev,qn)] ++ wb) qe ==>
  layout_base_lookahead C q0 path q n i s
Proof
  simp[layout_base_lookahead_def] >> rpt strip_tac >>
  `ws = [] /\ qm = q /\ post = p` by
    (qpat_x_assum `decorated_step _ _ _ _ _ _ _ _ _` mp_tac >>
     once_rewrite_tac[decorated_step_cases] >> simp[] >> metis_tac[]) >>
  gvs[decoration_consumes_def] >>
  `joint_segment C q [(SOME (OriginOrdinary fuel p),qn)] qn /\
   joint_segment C qn wb qe` by
    (qpat_x_assum `selected_segment _ _ _ _ _ _ _` mp_tac >>
     simp[selected_segment_def, joint_segment_def] >> metis_tac[]) >>
  qexistsl [`fuel`, `qn`] >>
  irule (cj 1 selected_segment_parts) >>
  conj_tac >- simp[] >> qexistsl [`qe`, `wb`] >> simp[]
QED

Theorem layout_base_lookahead_edge:
  layout_base_lookahead C q0 path q n i s /\
  i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
  step_inst_base i s = OK post ==>
  ?fuel qn. n < LENGTH path /\
    EL n (MAP FST path) = SOME (OriginOrdinary fuel post) /\
    EL n (q0::MAP SND path) = q /\
    EL (SUC n) (q0::MAP SND path) = qn /\
    joint_transition C q (SOME (OriginOrdinary fuel post)) qn
Proof
  simp[layout_base_lookahead_def] >> rpt strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  drule selected_segment_indices >> strip_tac >>
  drule selected_singleton_event >> strip_tac >>
  qexists `fuel` >> simp[] >>
  fs[selected_segment_def, joint_segment_def, EL_APPEND_EQN]
QED

(* Pending payloads are indexed by the unconsumed endpoint. *)
Definition layout_base_pending_def:
  (layout_base_pending D lo vs0 C C' q0 es qs qend n (INL a) s t <=>
    a.lop_pending /\ a.lop_cursor = SUC n /\
    layout_aligned_entry D lo vs0 C C' q0 es qs qend a s t) /\
  (layout_base_pending D lo vs0 C C' q0 es qs qend n (INR a) s t <=>
    a.ltp_pending /\ layout_corridor_entry C a s t)
End

Definition layout_base_success_def:
  layout_base_success D lo vs0 C C' q0 es qs qend n a s t <=>
    ?b. layout_phase_origin b = layout_phase_origin a /\
      layout_base_pending D lo vs0 C C' q0 es qs qend n b s t /\
      s.vs_halted = t.vs_halted
End

Definition layout_selected_base_entry_def:
  layout_selected_base_entry D lo vs0 C C' q0 path es qs qend q n i s j t <=>
    layout_base_lookahead C q0 path q n i s /\
    (?a. layout_base_witness D lo vs0 C C' q0 es qs qend q n i s j t a)
End

(* A single deterministic target base result serves every compatible origin.
   No target execution or outcome payload occurs in the entry relation. *)
Theorem layout_base_witness_repackage:
  (?a. Witness a) /\
  (!a. Witness a ==> ?r'. step_inst_base j t = r' /\ Payload a r') ==>
  ?r'. step_inst_base j t = r' /\ (!a. Witness a ==> Payload a r')
Proof
  metis_tac[]
QED

Theorem layout_base_corridor_assign:
  layout_base_witness D lo vs0 C C' q0 es qs qend q n i s j t (INR a) /\
  a.ltp_remaining = SUC remaining /\ step_inst_base i s = OK post ==>
  ?tpost. step_inst_base j t = OK tpost /\
    layout_base_success D lo vs0 C C' q0 es qs qend n (INR a) post tpost
Proof
  simp[layout_base_witness_def] >> strip_tac >>
  drule_all layout_corridor_assign >> strip_tac >> gvs[] >>
  simp[layout_base_success_def] >>
  qexists `INR (a with <|ltp_pending := T; ltp_remaining := remaining|>)` >>
  simp[layout_base_pending_def, layout_phase_origin_def] >>
  fs[layout_corridor_entry_def]
QED

Theorem layout_base_corridor_revert:
  layout_base_witness D lo vs0 C C' q0 es qs qend q n i s j t (INR a) /\
  a.ltp_remaining = 0 /\ step_inst_base i s = Abort k post ==>
  ?tpost. step_inst_base j t = Abort k tpost /\
    dead_result_rel D (Abort k post) (Abort k tpost)
Proof
  simp[layout_base_witness_def] >> strip_tac >>
  drule_all layout_corridor_revert >> strip_tac >> gvs[] >> metis_tac[]
QED

Theorem layout_base_corridor_normalize:
  layout_base_pending D lo vs0 C C' q0 es qs qend n (INR a) s t ==>
  layout_corridor_entry C (a with ltp_pending := F)
    (s with vs_inst_idx := SUC s.vs_inst_idx)
    (t with vs_inst_idx := SUC t.vs_inst_idx) /\
  (a with ltp_pending := F).ltp_origin = a.ltp_origin
Proof
  simp[layout_base_pending_def] >> strip_tac >>
  drule layout_corridor_administrative >> simp[]
QED

val _ = export_theory();
