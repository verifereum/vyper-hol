(* Replay a bounded protected read tree from a related installed cursor. *)
Theory asmOwnProtectedReplay
Ancestors
  asmOwnProtectedTrace asmOwnInstalledChunk asmOwnDecodeReadReify asmOwnDecodeReadValue
  asmSymWithin asmRunBounded asmSymSemWithin asmSpliceOwn
  asmSymForwardOwn asmSymBridge asmSymOwnCode asmSymSem asmWf asmSem
  asmIR stackOpSim list words pred_set arithmetic

Definition asm_protected_replay_at_def:
  asm_protected_replay_at q b req n out <=>
    asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b =
      AsmRevert out /\
    out.as_requests = req /\ out.as_returndata = []
End

Triviality asm_protected_replay_prepend:
  asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q k b = AsmOK mid /\
  asm_protected_replay_at q mid req n out ==>
  asm_protected_replay_at q b req (k + n) out
Proof
  simp[asm_protected_replay_at_def, asm_steps_add]
QED

Triviality asm_own_protected_exit_replay:
  asm_static_wf q /\ asm_own_protected_exit q env own rq ss ==>
  ?n. !b.
    asm_sym_rel_own (SND (compute_label_offsets q)) q env own b ss ==>
    ?out. asm_protected_replay_at q b rq n out
Proof
  simp[asm_own_protected_exit_def] >> strip_tac >>
  rename1 `sym_steps_own q env own n ss = SymRevert _` >>
  qexists_tac `n` >> rpt strip_tac >>
  drule_all asm_own_installed_chunk_reify >>
  disch_then (qspec_then `n` mp_tac) >>
  simp[] >> disch_then (qx_choose_then `concrete_exit` strip_assume_tac) >>
  qexists_tac `concrete_exit` >> simp[asm_protected_replay_at_def]
QED

Triviality word_branches_have_uniform_bound:
  (!w:bytes32. ?n:num. R w n) ==>
  ?k. !w. ?n. n <= k /\ R w n
Proof
  REWRITE_TAC[SKOLEM_THM] >> strip_tac >>
  qabbrev_tac `bounds = IMAGE f (UNIV:bytes32 set)` >>
  `FINITE bounds` by simp[Abbr `bounds`] >>
  qexists_tac `MAX_SET bounds` >> gen_tac >> qexists_tac `f w` >> simp[] >>
  `f w IN bounds` by simp[Abbr `bounds`] >> metis_tac[MAX_SET_PROPERTY]
QED

Triviality asm_own_protected_exit_replay_within:
  asm_static_wf q /\ asm_own_protected_exit q env own rq ss ==>
  ?k. !b.
    asm_sym_rel_own (SND (compute_label_offsets q)) q env own b ss ==>
    ?n out. n <= k /\ asm_protected_replay_at q b rq n out
Proof
  strip_tac >> drule_all asm_own_protected_exit_replay >>
  disch_then (qx_choose_then `exit_steps` assume_tac) >>
  qexists_tac `exit_steps` >> rpt strip_tac >> first_x_assum drule >>
  strip_tac >> qexistsl_tac [`exit_steps`, `out`] >> simp[]
QED

Theorem asm_own_protected_trace_replay_within:
  !h ss. asm_static_wf q /\ asm_own_protected_trace q env own rq h ss ==>
  ?k. !b.
    asm_sym_rel_own (SND (compute_label_offsets q)) q env own b ss ==>
    ?n out. n <= k /\ asm_protected_replay_at q b rq n out
Proof
  Induct >- simp[asm_own_protected_trace_def, asm_own_protected_exit_replay_within] >>
  simp[asm_own_protected_trace_def] >> rpt gen_tac >> strip_tac
  >- metis_tac[asm_own_protected_exit_replay_within] >>
  rename1 `sym_steps_own q env own j ss = SymOK a` >>
  rename1 `a.sym_stack = MAP Val (own_decode_read_args read_off read_size) ++ _` >>
  `?bound. !w. ?m. m <= bound /\ !b.
    asm_sym_rel_own (SND (compute_label_offsets q)) q env own b
      (own_decode_read_result read_off read_size w a) ==>
    ?n out. n <= m /\ asm_protected_replay_at q b rq n out` by
    (irule (BETA_RULE (Q.INST [`R` |-> `\w m. !b.
       asm_sym_rel_own (SND (compute_label_offsets q)) q env own b
         (own_decode_read_result read_off read_size w a) ==>
       ?n out. n <= m /\ asm_protected_replay_at q b rq n out`]
       word_branches_have_uniform_bound)) >> metis_tac[]) >>
  qexists_tac `j + 1 + bound` >> rpt strip_tac >>
  drule_all asm_own_installed_chunk_reify >>
  disch_then (qspec_then `j` mp_tac) >>
  simp[] >> disch_then (qx_choose_then `fetch` strip_assume_tac) >>
  `a.sym_base.as_pc = fetch.as_pc` by metis_tac[asm_sym_rel_own_pc] >>
  `LIST_REL (\sv w. sval_conc (SND (compute_label_offsets q)) sv = SOME w)
     a.sym_stack fetch.as_stack` by fs[asm_sym_rel_own_def] >>
  `?rest. fetch.as_stack = own_decode_read_args read_off read_size ++ rest` by
    (Cases_on `read_size` >> gvs[own_decode_read_args_def, LIST_REL_CONS1, sval_conc_def]) >>
  pop_assum strip_assume_tac >>
  `fetch.as_pc < LENGTH q /\ EL fetch.as_pc q = own_decode_read_opcode read_size` by fs[] >>
  drule_all own_decode_read_result_reify >>
  disch_then (qx_choosel_then [`loaded_bits`, `loaded`] strip_assume_tac) >>
  qpat_x_assum `!w. ?m:num. _` (qspec_then `loaded_bits` strip_assume_tac) >>
  first_x_assum (qspec_then `loaded` mp_tac) >> simp[] >>
  disch_then (qx_choosel_then [`n`, `out`] strip_assume_tac) >>
  `asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q)
     q (j + 1) b = AsmOK loaded` by simp[asm_steps_add] >>
  qexistsl_tac [`j + 1 + n`, `out`] >> conj_tac >- decide_tac >>
  irule asm_protected_replay_prepend >> goal_assum drule >> simp[]
QED

Theorem own_decode_read_run_bounded:
  asm_static_wf q /\ code_labels_agree q lo /\
  asm_sym_rel_own lo q env own fetch ss /\
  fetch.as_pc < LENGTH q /\ EL fetch.as_pc q = AsmOp "MLOAD" /\
  fetch.as_stack = off :: rest /\
  (!w. sym_run_within_for (sym_step_own q env own)
    (sym_gas_ok (2 * dimword (:256))) (\i. F) q k
    (own_decode_read_value off w ss)) ==>
  asm_run_bounded lo (build_offset_to_pc q) q (2 * dimword (:256)) (SUC k) fetch
Proof
  strip_tac >> drule_all own_decode_read_value_reify >> simp[] >>
  disch_then (qx_choose_then `loaded` strip_assume_tac) >>
  `asm_run_bounded lo (build_offset_to_pc q) q (2 * dimword (:256)) k loaded` by
    (mp_tac (Q.INST [`allow_own` |-> `T`, `p` |-> `q`,
                `H` |-> `2 * dimword (:256)`] sym_within_asm_run_bounded_mode) >>
     disch_then (qspecl_then [`k`, `loaded`,
       `own_decode_read_value off (HD loaded.as_stack) ss`] mp_tac) >>
     simp[] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]) >>
  `asm_step lo (build_offset_to_pc q) (AsmOp "MLOAD") fetch = AsmOK loaded` by
    (qpat_assum `asm_steps _ _ _ 1 _ = _` mp_tac >>
     once_rewrite_tac[arithmeticTheory.ONE] >> simp[asm_steps_def] >>
     Cases_on `asm_step lo (build_offset_to_pc q) (AsmOp "MLOAD") fetch` >> simp[]) >>
  simp[Once asm_run_bounded_def, asm_inst_gas_ok_def, asm_mem_ranges_bounded]
QED

Theorem asm_own_protected_trace_run_bounded:
  asm_static_wf q /\ asm_own_protected_trace q env own rq h ss ==>
  ?k. !b.
    asm_sym_rel_own (SND (compute_label_offsets q)) q env own b ss /\
    create_safe_prefix (SND (compute_label_offsets q)) (build_offset_to_pc q) q k b ==>
    asm_run_bounded (SND (compute_label_offsets q)) (build_offset_to_pc q)
      q (2 * dimword (:256)) (SUC k) b
Proof
  strip_tac >> drule_all asm_own_protected_trace_replay_within >>
  disch_then (qx_choose_then `k` assume_tac) >>
  qexists_tac `k` >> rpt strip_tac >> first_x_assum drule >> strip_tac >>
  `create_safe_prefix (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b`
    by metis_tac[create_safe_prefix_mono] >>
  `asm_run_bounded (SND (compute_label_offsets q)) (build_offset_to_pc q)
     q (2 * dimword (:256)) (SUC n) b` by
    (irule create_safe_prefix_run_bounded >> simp[] >>
     qexists_tac `out` >> fs[asm_protected_replay_at_def]) >>
  irule asm_run_bounded_mono >> qexists_tac `SUC n` >> simp[]
QED
