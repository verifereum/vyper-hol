Theory asmOwnInstalledChunkFault
Ancestors
  staticAbortProtectedActualPrefix asmSymBridge asmSymSem asmSpliceOwn
  asmSymOwnCode asmWf asmSem symbolResolve

Theorem asm_own_installed_chunk_reify_fault:
  asm_static_wf q /\
  asm_sym_rel_own (SND (compute_label_offsets q)) q env own b ss /\
  sym_steps_own q env own n ss = SymFault out ==>
  ?b'. asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q)
          q n b = AsmFault b' /\
       b'.as_requests = out.sym_base.as_requests
Proof
  strip_tac >>
  `sym_result_rel (sym_steps_own q env own n ss)
     (asm_result_sym (asm_steps (SND (compute_label_offsets q))
                        (build_offset_to_pc q) q n b))` by
    (irule installed_symbolic_terminal >> simp[sym_terminal_def]) >>
  qpat_x_assum `sym_result_rel _ _` mp_tac >>
  Cases_on `asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b` >>
  simp[asm_result_sym_def, sym_result_rel_def] >>
  disch_then (mp_tac o MATCH_MP sym_obs_requests_returndata) >>
  simp[sym_init_def]
QED
