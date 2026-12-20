Theory asmOwnReadTraceReplay
Ancestors
  asmOwnReadTrace asmOwnInstalledChunk asmOwnDecodeReadReify asmOwnDecodeReadValue
  asmSpliceOwn asmSymForwardOwn asmSymBridge asmSymSem asmWf asmSem asmIR
  stackOpSim list words pred_set arithmetic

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

Theorem asm_own_read_trace_replay_within:
  !h ss. asm_static_wf q /\
    (!n ss b. Exit q (sym_steps_own q env own n ss) /\
       asm_sym_rel_own (SND (compute_label_offsets q)) q env own b ss ==>
       CExit (asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b)) /\
    asm_own_read_trace Exit Cond q env own h ss ==>
    ?k. !b.
      asm_sym_rel_own (SND (compute_label_offsets q)) q env own b ss ==>
      ?n. n <= k /\
          CExit (asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b)
Proof
  Induct >> simp[asm_own_read_trace_def] >> rpt gen_tac >> strip_tac
  >- (rename1 `Exit q (sym_steps_own q env own n ss)` >>
      qexists_tac `n` >> gen_tac >> strip_tac >> qexists_tac `n` >> simp[] >>
      first_x_assum irule >> qexists_tac `ss` >> simp[])
  >- (rename1 `Exit q (sym_steps_own q env own n ss)` >>
      qexists_tac `n` >> gen_tac >> strip_tac >> qexists_tac `n` >> simp[] >>
      first_x_assum irule >> qexists_tac `ss` >> simp[]) >>
  rename1 `sym_steps_own q env own j ss = SymOK a` >>
  rename1 `a.sym_stack = MAP Val (own_decode_read_args read_off read_size) ++ _` >>
  `?bound. !w. ?m. m <= bound /\ !b.
    asm_sym_rel_own (SND (compute_label_offsets q)) q env own b
      (own_decode_read_result read_off read_size w a) ==>
    ?n. n <= m /\
        CExit (asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b)` by
    (irule (BETA_RULE (Q.INST [`R` |-> `\w m. !b.
       asm_sym_rel_own (SND (compute_label_offsets q)) q env own b
         (own_decode_read_result read_off read_size w a) ==>
       ?n. n <= m /\
           CExit (asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b)`]
       word_branches_have_uniform_bound)) >>
     qx_gen_tac `w` >>
     qpat_assum `!ss. _ ==> ?k. _`
       (qspec_then `own_decode_read_result read_off read_size w a` mp_tac) >>
     simp[] >> asm_rewrite_tac[]) >>
  qexists_tac `j + 1 + bound` >> rpt strip_tac >>
  drule_all asm_own_installed_chunk_reify >>
  disch_then (qspec_then `j` mp_tac) >>
  simp[] >> disch_then (qx_choose_then `fetch` strip_assume_tac) >>
  `a.sym_base.as_pc = fetch.as_pc` by metis_tac[asm_sym_rel_own_pc] >>
  `?rest. fetch.as_stack = own_decode_read_args read_off read_size ++ rest` by
    (irule own_decode_read_concrete_stack >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `fetch.as_pc < LENGTH q /\ EL fetch.as_pc q = own_decode_read_opcode read_size` by fs[] >>
  drule_all own_decode_read_result_reify >>
  disch_then (qx_choosel_then [`loaded_bits`, `loaded`] strip_assume_tac) >>
  qpat_x_assum `!w. ?m:num. _` (qspec_then `loaded_bits` strip_assume_tac) >>
  first_x_assum (qspec_then `loaded` mp_tac) >> simp[] >>
  disch_then (qx_choose_then `n` strip_assume_tac) >>
  qexists_tac `j + 1 + n` >> conj_tac >- decide_tac >>
  simp[asm_steps_add]
QED
