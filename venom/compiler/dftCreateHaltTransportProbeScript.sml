Theory dftCreateHaltTransportProbe
Ancestors
  dftCreateHaltBlockCore dftCreateHaltBlockFacts dftCreateHaltBlockProbe
  dftRunRel dftDefs o1PassContract unitMemInv
  contextCodegenRel venomState venomInst venomExecSemantics decodeAbortDefs
  finite_map list words

val source = ``probe_fn probe_d``;
val target = ``dft_fn ^source``;
val plain = ``EL 1 probe_d``;
val word = ``EL 4 probe_d``;
val initial = ``probe_initial F``;
val source_plain = ``^initial with vs_inst_idx := 1``;
val source_word = ``probe_d_word_state 0w with vs_inst_idx := 4``;
val window_word = ``probe_d_word_state 1w``;
val reference_word = ``^initial with vs_inst_idx := 3``;

val () = computeLib.del_consts
  [``decode_abort_prefix_at``, ``read_window_anchored``, ``pure_decode_run``];

val decode_cut_tac =
  rewrite_tac[probe_schedules, decode_read_at_def] >>
  EVAL_TAC >> simp[] >>
  rewrite_tac[decode_abort_prefix_at_def] >> EVAL_TAC;

Triviality source_plain_decode:
  decode_read_at ^source ^plain ^source_plain = F
Proof
  decode_cut_tac >>
  rpt strip_tac >>
  Cases_on `m = 3`
  >- (gvs[] >> qpat_x_assum `!v. _` (qspec_then `0w` mp_tac) >>
      EVAL_TAC >> simp[pure_decode_run_def] >> EVAL_TAC >> simp[WORD_OR_CLAUSES, eval_operand_def, lookup_var_def, FLOOKUP_UPDATE]) >>
  qpat_x_assum `read_window_anchored _ _ _` mp_tac >>
  rewrite_tac[read_window_anchored_def] >> EVAL_TAC >>
  disch_then strip_assume_tac >>
  sg `m = 0 \/ m = 1 \/ m = 2 \/ m = 4 \/
      m = 5 \/ m = 6 \/ m = 7 \/ m = 8` >- decide_tac >>
  gvs[] >> rpt (pop_assum mp_tac) >> EVAL_TAC >> simp[] >> strip_tac >>
  qexists_tac `4` >> EVAL_TAC
QED

fun word_window_tac (read, alu, fault) =
  conj_tac
  >- (rewrite_tac[read_window_anchored_def] >> EVAL_TAC >>
      rpt strip_tac >>
      sg `p = ^alu \/ p = ^fault` >- decide_tac >>
      gvs[] >> EVAL_TAC >> rw[] >> DISJ1_TAC >>
      FIRST [qexists_tac `^read` >> EVAL_TAC >> NO_TAC,
             qexists_tac `^alu` >> EVAL_TAC]) >>
  simp_tac std_ss [Once pure_decode_run_def] >> EVAL_TAC >>
  simp[WORD_MULT_CLAUSES] >> EVAL_TAC >>
  simp_tac std_ss [Once pure_decode_run_def] >> EVAL_TAC >>
  simp[eval_operand_def, lookup_var_def, FLOOKUP_UPDATE];

Triviality source_word_decode:
  decode_read_at ^source ^word ^source_word
Proof
  decode_cut_tac >> qexists_tac `6` >> simp[] >>
  word_window_tac (``4:num``, ``5:num``, ``6:num``)
QED

Triviality reference_word_decode:
  decode_read_at ^target ^word ^reference_word
Proof
  decode_cut_tac >> qexists_tac `5` >> simp[] >>
  word_window_tac (``3:num``, ``4:num``, ``5:num``)
QED

val range_tac =
  simp[in_revert_forward_def, revert_forward_at_def, revert_forward_pair_def,
       probe_schedules] >> EVAL_TAC >> rw[dimword_def] >> EVAL_TAC >> simp[];

val relation_tac =
  irule probe_dft_fn_rel >> EVAL_TAC;

Theorem probe_d_paired_plain:
  o1_ctx_shape (probe_ctx ^source) /\
  MEM ^source (probe_ctx ^source).ctx_functions /\
  dft_fn_rel ^source ^target /\
  active_inst ^source ^plain ^source_plain /\
  active_inst ^target ^plain ^initial /\
  (^source_plain).vs_current_bb = (^initial).vs_current_bb /\
  (^source_plain).vs_initial_fmp = (^initial).vs_initial_fmp /\
  inst_mem_ranges ^plain ^source_plain = inst_mem_ranges ^plain ^initial /\
  (decode_read_at ^source ^plain ^source_plain ==> decode_read_at ^target ^plain ^initial) /\
  lowered_mem_fact 0 (probe_ctx ^source) ^source ^plain ^source_plain = F
Proof
  rewrite_tac[source_plain_decode, lowered_mem_fact_def, lowered_mem_ok_def] >>
  rpt conj_tac
  >- simp[probe_shapes]
  >- EVAL_TAC
  >- relation_tac
  >- (simp[active_inst_def] >> EVAL_TAC >> simp[])
  >- (simp[active_inst_def, probe_schedules] >> EVAL_TAC >> simp[])
  >- EVAL_TAC
  >- EVAL_TAC
  >- EVAL_TAC >>
  range_tac
QED

Theorem probe_d_paired_word:
  o1_ctx_shape (probe_ctx ^source) /\
  MEM ^source (probe_ctx ^source).ctx_functions /\
  dft_fn_rel ^source ^target /\
  active_inst ^source ^word ^source_word /\
  active_inst ^target ^word (probe_d_word_state 0w) /\
  (^source_word).vs_current_bb = (probe_d_word_state 0w).vs_current_bb /\
  (^source_word).vs_initial_fmp = (probe_d_word_state 0w).vs_initial_fmp /\
  inst_mem_ranges ^word ^source_word = inst_mem_ranges ^word (probe_d_word_state 0w) /\
  (decode_read_at ^source ^word ^source_word ==>
   decode_read_at ^target ^word (probe_d_word_state 0w)) /\
  lowered_mem_fact 0 (probe_ctx ^source) ^source ^word ^source_word /\
  lowered_mem_fact 0 (probe_ctx ^target) ^target ^word (probe_d_word_state 0w)
Proof
  rewrite_tac[lowered_mem_fact_def, lowered_mem_ok_def, source_word_decode,
              probe_d_decode_word_target] >>
  rpt conj_tac
  >- simp[probe_shapes]
  >- EVAL_TAC
  >- relation_tac
  >- (simp[active_inst_def] >> EVAL_TAC >> simp[])
  >- (simp[active_inst_def, probe_schedules] >> EVAL_TAC >> simp[])
  >- EVAL_TAC
  >- EVAL_TAC
  >- EVAL_TAC >>
  simp[]
QED

Theorem probe_d_window_plain:
  (^initial).vs_initial_fmp = (^initial).vs_initial_fmp /\
  (^initial).vs_current_bb = (^initial).vs_current_bb /\
  (^initial).vs_inst_idx = 0 /\
  (^initial).vs_call_entry_fmp = (^initial).vs_call_entry_fmp /\
  (!op. MEM op (^plain).inst_operands ==> eval_operand op ^initial = eval_operand op ^initial) /\
  (decode_read_at ^target ^plain (^initial with vs_inst_idx := 0) ==>
   decode_read_at ^target ^plain ^initial) /\
  lowered_mem_fact 0 (probe_ctx ^target) ^target ^plain (^initial with vs_inst_idx := 0) = F
Proof
  simp[probe_initial_def, init_venom_state_def, venom_state_fupdcanon] >>
  mp_tac (List.last (CONJUNCTS probe_d_premises)) >>
  simp[probe_initial_def, init_venom_state_def, venom_state_fupdcanon]
QED

Theorem probe_d_window_word:
  (^window_word).vs_initial_fmp = (^initial).vs_initial_fmp /\
  (^window_word).vs_current_bb = (^initial).vs_current_bb /\
  (^window_word).vs_inst_idx = 3 /\
  (^window_word).vs_call_entry_fmp = (^initial).vs_call_entry_fmp /\
  (!op. MEM op (^word).inst_operands ==> eval_operand op ^window_word = eval_operand op ^initial) /\
  (decode_read_at ^target ^word ^reference_word ==> decode_read_at ^target ^word ^window_word) /\
  lowered_mem_fact 0 (probe_ctx ^target) ^target ^word ^reference_word /\
  lowered_mem_fact 0 (probe_ctx ^target) ^target ^word ^window_word
Proof
  simp[lowered_mem_fact_def, lowered_mem_ok_def, reference_word_decode,
       probe_d_decode_word_target] >>
  EVAL_TAC >> simp[eval_operand_def]
QED
