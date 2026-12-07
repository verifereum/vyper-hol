(* Replay a bounded protected read tree from a related installed cursor. *)
Theory asmOwnProtectedReplay
Ancestors
  asmOwnProtectedTrace asmOwnInstalledChunk asmOwnDecodeReadReify
  asmSymForwardOwn asmSymBridge asmSymOwnCode asmSymSem asmWf asmSem
  asmIR stackOpSim list words

Definition asm_protected_replay_at_def:
  asm_protected_replay_at q b req n out <=>
    out.as_requests = req /\
    ((asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b = AsmRevert out /\
      out.as_returndata = []) \/
     (asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b = AsmOK out /\
      out.as_pc < LENGTH q /\
      ((EL out.as_pc q = AsmOp "MLOAD" /\
        ?w stk. out.as_stack = w :: stk /\ 2 ** 254 <= w2n w) \/
       (EL out.as_pc q = AsmOp "MCOPY" /\
        ?d w z stk. out.as_stack = d :: w :: z :: stk /\
                    z <> 0w /\ 2 ** 254 <= w2n w))))
End

Triviality asm_protected_replay_prepend:
  asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q k b = AsmOK mid /\
  asm_protected_replay_at q mid req n out ==>
  asm_protected_replay_at q b req (k + n) out
Proof
  simp[asm_protected_replay_at_def, asm_steps_add]
QED

Triviality asm_own_protected_exit_replay:
  asm_static_wf q /\
  asm_sym_rel_own (SND (compute_label_offsets q)) q env own b ss /\
  asm_own_protected_exit q env own rq ss ==>
  ?n out. asm_protected_replay_at q b rq n out
Proof
  simp[asm_own_protected_exit_def] >> strip_tac
  >- (rename1 `sym_steps_own q env own n ss = SymRevert _` >>
      drule_all asm_own_installed_chunk_reify >>
      disch_then (qspec_then `n` mp_tac) >>
      simp[] >> disch_then (qx_choose_then `concrete_exit` strip_assume_tac) >>
      qexistsl [`n`, `concrete_exit`] >> simp[asm_protected_replay_at_def]) >>
  rename1 `sym_steps_own q env own n ss = SymOK a` >>
  drule_all asm_own_installed_chunk_reify >>
  disch_then (qspec_then `n` mp_tac) >>
  simp[] >> disch_then (qx_choose_then `out` strip_assume_tac) >>
  drule asm_sym_rel_own_pc >> strip_tac >>
  `LIST_REL (\sv w. sval_conc (SND (compute_label_offsets q)) sv = SOME w)
     a.sym_stack out.as_stack` by fs[asm_sym_rel_own_def] >>
  qexistsl [`n`, `out`] >>
  (* The destination cell need only have a concretization; it may be a label. *)
  gvs[asm_protected_replay_at_def, LIST_REL_CONS1, sval_conc_def]
QED

Theorem asm_own_protected_trace_replay_if_chunks:
  !h b ss. asm_static_wf q /\
    asm_sym_rel_own (SND (compute_label_offsets q)) q env own b ss /\
    asm_own_protected_trace q env own rq h ss ==>
    ?n out. asm_protected_replay_at q b rq n out
Proof
  Induct >- (simp[asm_own_protected_trace_def] >>
             metis_tac[asm_own_protected_exit_replay]) >>
  simp[asm_own_protected_trace_def] >> rpt gen_tac >> strip_tac
  >- (irule asm_own_protected_exit_replay >> simp[] >>
      qexistsl [`env`, `own`, `ss`] >> simp[]) >>
  rename1 `sym_steps_own q env own k ss = SymOK a` >>
  rename1 `a.sym_stack = Val read_off :: _` >>
  drule_all asm_own_installed_chunk_reify >>
  disch_then (qspec_then `k` mp_tac) >>
  simp[] >> disch_then (qx_choose_then `fetch` strip_assume_tac) >>
  `a.sym_base.as_pc = fetch.as_pc` by metis_tac[asm_sym_rel_own_pc] >>
  `LIST_REL (\sv w. sval_conc (SND (compute_label_offsets q)) sv = SOME w)
     a.sym_stack fetch.as_stack` by fs[asm_sym_rel_own_def] >>
  Q.SUBGOAL_THEN `?rest. fetch.as_stack = read_off :: rest`
    (qx_choose_then `rest` assume_tac)
  >- gvs[LIST_REL_CONS1, sval_conc_def] >>
  `fetch.as_pc < LENGTH q /\ EL fetch.as_pc q = AsmOp "MLOAD"` by fs[] >>
  drule_all own_decode_read_value_reify >> simp[] >>
  disch_then (qx_choose_then `loaded` strip_assume_tac) >>
  qmatch_asmsub_abbrev_tac `asm_sym_rel_own _ _ _ _ loaded after_read` >>
  qpat_x_assum `!b ss. _ ==> _` (qspecl_then [`loaded`, `after_read`] mp_tac) >>
  simp[Abbr `after_read`] >>
  disch_then (qx_choose_then `n` (qx_choose_then `out` strip_assume_tac)) >>
  `asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q)
     q (k + 1) b = AsmOK loaded` by simp[asm_steps_add] >>
  qexistsl [`k + 1 + n`, `out`] >>
  irule asm_protected_replay_prepend >> goal_assum drule >> simp[]
QED
