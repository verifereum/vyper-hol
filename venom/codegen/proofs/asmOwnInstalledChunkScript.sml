(* Reify an ordinary own-code segment starting at a related installed cursor. *)
Theory asmOwnInstalledChunk
Ancestors
  asmSymModeOwn staticAbortProtectedActualPrefix codegenSymRel
  asmSymBridge asmSymSem asmSymOwnCode asmSpliceOwn asmWf asmSem
  fnPlanPlaceRevertPostamble

Theorem asm_own_installed_chunk_reify:
  asm_static_wf q /\
  asm_sym_rel_own (SND (compute_label_offsets q)) q env own b ss ==>
  case sym_steps_own q env own n ss of
    SymOK ss' =>
      ?b'. asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q)
              q n b = AsmOK b' /\
           asm_sym_rel_own (SND (compute_label_offsets q)) q env own b' ss' /\
           b'.as_requests = ss'.sym_base.as_requests
  | SymRevert out =>
      ?b'. asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q)
              q n b = AsmRevert b' /\
           b'.as_requests = out.sym_base.as_requests /\
           b'.as_returndata = out.sym_base.as_returndata
  | _ => T
Proof
  strip_tac >>
  `code_labels_agree q (SND (compute_label_offsets q))` by simp[] >>
  Cases_on `sym_steps_own q env own n ss` >> simp[]
  >- (drule_all (Q.INST [`allow_own` |-> `T`] asm_sym_steps_mode_sim
                  |> PURE_REWRITE_RULE [sym_steps_mode_def, COND_CLAUSES]) >>
      disch_then (qx_choose_then `mid` strip_assume_tac) >>
      qexists_tac `mid` >> simp[] >>
      drule (Q.INST [`allow_own` |-> `T`] protected_cut_relation_context
             |> PURE_REWRITE_RULE [COND_CLAUSES]) >> simp[]) >>
  `sym_terminal (sym_steps_own q env own n ss)` by simp[sym_terminal_def] >>
  `sym_result_rel (sym_steps_own q env own n ss)
     (asm_result_sym (asm_steps (SND (compute_label_offsets q))
                        (build_offset_to_pc q) q n b))` by
    (irule installed_symbolic_terminal >> simp[]) >>
  qpat_x_assum `sym_result_rel _ _` mp_tac >>
  Cases_on `asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b` >>
  simp[asm_result_sym_def, sym_result_rel_def] >>
  disch_then (fn eq =>
    conj_tac
    >- (mp_tac (AP_TERM ``asm_state_as_requests`` eq) >> simp[sym_obs_def, sym_init_def]) >>
    mp_tac (AP_TERM ``asm_state_as_returndata`` eq) >> simp[sym_obs_def, sym_init_def])
QED
