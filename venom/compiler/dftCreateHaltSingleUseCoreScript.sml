Theory dftCreateHaltSingleUseCore
Ancestors
  dftCreateHaltBlockProbe dftCreateHaltSingleUseFacts
  dftCreateHaltSingleUsePrograms dftDefs dftGasSimLocalBoundary venomEffects venomWf
  arithmetic rich_list pred_set
  createHaltDefs decodeAbortDefs dftGasOracleDefs dftGasAheadDefs dftRunRel
  lowerDloadDefs o1PassContract unitMemInv unitTransformDefs
  contextCodegenRel venomExecSemantics venomInst venomState finite_map words list
Libs
  wordsLib

val core = ``
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C s.vs_labels /\ o1_initial_state_ok s /\
  s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s /\
  ~s.vs_call_ctx.cc_static /\
  (!p d fn inst t. ev_reachable orc s C p d fn inst t /\ LENGTH t.vs_requests <= k ==>
     lowered_mem_fact eom C fn inst t) /\
  ev_reachable orc s C' p d fn' inst (t with vs_gas_readings := s.vs_gas_readings) /\
  gas_ahead_agree orc p d fn' t /\
  LENGTH t.vs_requests <= k /\ ~lowered_mem_fact eom C' fn' inst t ==>
  create_halt_exempt (lowered_mem_fact eom C') fn'
    (t with vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes)
``;

fun instantiate_core (input, read_index, state, eom) =
  let
    val source = ``probe_fn ^input``
    val target = ``dft_fn ^source``
    val substitutions =
      [("C", ``probe_ctx ^source``), ("C'", ``probe_ctx ^target``),
       ("s", ``probe_initial F``), ("orc", ``K (0w:256 word)``),
       ("eom", eom), ("p", ``[]:(num # num) list``), ("d", ``1:num``),
       ("fn'", target), ("inst", ``EL ^read_index ^input``),
       ("t", state), ("k", ``0:num``)]
    fun binding variable =
      let
        val (name, ty) = dest_var variable
        val value = valOf (Option.map #2 (List.find (fn (key, _) => key = name) substitutions))
      in
        variable |-> inst (match_type (type_of value) ty) value
      end
  in
    dest_imp (subst (map binding (free_vars core)) core)
  end;

val initial = ``probe_initial F``;

Definition single_use_read_cut_def:
  single_use_read_cut = update_var "4" 64w (probe_initial F) with vs_inst_idx := 1
End

Definition single_use_b_read_cut_def:
  single_use_b_read_cut =
    update_var "5" 64w (update_var "6" 1w (update_var "4" 1w
      (update_var "created" 1w (update_var "3" 0w (update_var "2" 0w
        (update_var "1" 0w (probe_initial F))))))) with vs_inst_idx := 8
End

val a = ``single_use_a``;
val b = ``single_use_b``;
val c = ``single_use_c``;
val d = ``single_use_d``;
val read_cut = ``single_use_read_cut``;
val b_cut = ``single_use_b_read_cut``;

fun target input = ``dft_fn (probe_fn ^input)``;
fun block input = ``HD (^(target input)).fn_blocks``;
fun read_index input = if aconv input b then ``7:num`` else ``5:num``;
fun read_inst input = ``EL ^(read_index input) ^input``;

val schedules = map (EVAL o target) [a, b, c, d];

val () = computeLib.del_consts
  [``decode_abort_prefix_at``, ``read_window_anchored``, ``pure_decode_run``,
   ``create_halt_run``, ``lowered_mem_fact``];

fun premise_values input cut false_indices =
  let
    val (premises, _) = instantiate_core (input, read_index input, cut, ``0:num``)
    val components = strip_conj premises
  in
    list_mk_conj (ListPair.mapEq mk_eq
      (components, List.tabulate (length components, fn index =>
        if mem (index + 1) false_indices then F else T)))
  end;

val source_eval_tac =
  rewrite_tac (active_inst_def :: schedules) >> EVAL_TAC >> simp[];

fun source_memory_tac prefix =
  rpt strip_tac >> drule prefix >> simp[MEM] >> rpt strip_tac >> gvs[] >>
  qpat_x_assum `active_inst _ _ _` mp_tac >> source_eval_tac >>
  rpt strip_tac >> gvs[] >>
  rewrite_tac[lowered_mem_fact_def, lowered_mem_ok_def] >>
  computeLib.RESTR_EVAL_TAC [``in_revert_forward``, ``decode_read_at``] >> simp[];

fun target_step input =
  let
    val fn_tm = target input
    val ctx = ``probe_ctx ^fn_tm``
    val inst = ``HD (^(block input)).bb_instructions``
  in
    ``ev_reachable (K 0w) ^initial ^ctx [] 1 ^fn_tm ^inst ^initial``
  end;

val target_entry_tac =
  rewrite_tac schedules >>
  irule ev_reachable_entry >> conj_tac
  >- (qexists_tac `"entry"` >> EVAL_TAC) >>
  conj_tac >- (EVAL_TAC >> simp[]) >>
  qexists_tac `"entry"` >> conj_tac >- EVAL_TAC >>
  rewrite_tac[enters_block_def] >>
  qmatch_goalsub_abbrev_tac `lookup_block _ blocks` >>
  qexistsl_tac [`HD blocks`, `probe_initial F`] >>
  unabbrev_all_tac >> EVAL_TAC;

Triviality single_use_target_entries:
  ^(target_step a) /\ ^(target_step c) /\ ^(target_step d)
Proof
  rpt conj_tac >> target_entry_tac
QED

val schedule_tac =
  rewrite_tac[probe_ctx_def, mk_venom_context_def] >>
  simp[single_use_dft_fn_rel] >> EVAL_TAC;

val layout_tac =
  EVAL_TAC >> simp[dimword_def] >> EVAL_TAC >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_THM))) >> simp[];

val labels_tac =
  EVAL_TAC >> rpt strip_tac >> gvs[] >>
  qpat_x_assum `MEM inst _` mp_tac >>
  rewrite_tac[fn_insts_blocks_def] >> EVAL_TAC >> rw[] >> gvs[] >> EVAL_TAC;

val gas_tac =
  simp (gas_ahead_agree_def :: schedules) >>
  EVAL_TAC >> simp[];

fun decoder input inst cut =
  ``decode_read_at ^(target input) ^inst ^cut``;

val read_cut_d_word =
  ``update_var "6" 32w (update_var "nonzero" (plain || 1w)
      (update_var "5" 1w (update_var "plain" plain single_use_read_cut)))
      with vs_inst_idx := 6``;
val d_word = ``EL 10 single_use_d``;

val decode_at_tac =
  rewrite_tac (decode_read_at_def :: schedules) >>
  EVAL_TAC >> simp[] >>
  rewrite_tac[decode_abort_prefix_at_def] >> EVAL_TAC;

val eval_decoder_step =
  simp_tac std_ss [Once pure_decode_run_def] >>
  EVAL_TAC >> simp[WORD_MULT_CLAUSES, eval_operand_def, lookup_var_def, FLOOKUP_UPDATE];

fun anchored_interval index_set witnesses =
  rewrite_tac[read_window_anchored_def] >> EVAL_TAC >>
  gen_tac >> strip_tac >> sg index_set >- decide_tac >>
  pop_assum strip_assume_tac >> PURE_ASM_REWRITE_TAC[] >> EVAL_TAC >>
  rpt strip_tac >> gvs[] >> disj1_tac >>
  FIRST (map (fn q => qexists_tac q >> EVAL_TAC >> NO_TAC) witnesses);

Triviality single_use_a_decode:
  ^(decoder a (read_inst a) read_cut)
Proof
  decode_at_tac >> qexists_tac `4` >> simp[] >> conj_tac
  >- anchored_interval `p = 2 \/ p = 3 \/ p = 4` [`1`, `2`, `3`] >>
  gen_tac >> eval_decoder_step >> eval_decoder_step >> eval_decoder_step
QED

Triviality single_use_c_decode:
  ^(decoder c (read_inst c) read_cut)
Proof
  decode_at_tac >> qexists_tac `4` >> simp[] >> conj_tac
  >- anchored_interval `p = 2 \/ p = 3 \/ p = 4` [`1`, `2`, `3`] >>
  gen_tac >> eval_decoder_step >> eval_decoder_step >> eval_decoder_step
QED

Triviality single_use_d_word_decode:
  ^(decoder d d_word read_cut_d_word)
Proof
  decode_at_tac >> qexists_tac `9` >> simp[] >> conj_tac
  >- anchored_interval `p = 7 \/ p = 8 \/ p = 9` [`6`, `7`, `8`] >>
  gen_tac >> eval_decoder_step >> eval_decoder_step >> eval_decoder_step
QED

Triviality single_use_d_plain_not_decode:
  ~(^(decoder d (read_inst d) read_cut))
Proof
  decode_at_tac >> rpt strip_tac >>
  Cases_on `m < 6`
  >- (qpat_x_assum `read_window_anchored _ _ _` mp_tac >>
      rewrite_tac[read_window_anchored_def] >> EVAL_TAC >> strip_tac >>
      sg `m = 2 \/ m = 3 \/ m = 4 \/ m = 5` >- decide_tac >>
      gvs[] >> FULL_SIMP_TAC (srw_ss()) [] >>
      rpt (qpat_x_assum `!w. _` (qspec_then `0w` mp_tac)) >>
      EVAL_TAC >> eval_decoder_step >> eval_decoder_step >> eval_decoder_step >>
      simp[pure_decode_run_def]) >>
  qpat_x_assum `read_window_anchored _ _ _` mp_tac >>
  rewrite_tac[read_window_anchored_def] >> EVAL_TAC >> strip_tac >>
  first_x_assum (qspec_then `6` mp_tac) >> EVAL_TAC >> decide_tac
QED

val b_code = ``(^(block b)).bb_instructions``;
val () = computeLib.del_consts [``writes_between``];

val b_insts = rhs (concl (EVAL b_code));
val prior_b_use = Q.SPECL [`^b_insts`, `8`, `6`, `"created"`, `4`, `5`]
  (CONJUNCT1 anchored_before_rules);
val prior_b_copy = Q.SPECL [`^b_insts`, `8`, `9`, `"6"`, `6`]
  (CONJUNCT2 anchored_before_rules);

Triviality single_use_b_prior_assert:
  anchored_before ^b_insts 8 6 "created"
Proof
  irule prior_b_use >> EVAL_TAC >> simp[] >> rpt conj_tac
  >- (rewrite_tac[writes_between_def] >> strip_tac >>
      sg `i = 4 \/ i = 5` >- decide_tac >> gvs[] >> EVAL_TAC) >>
  irule relationTheory.RTC_SINGLE >>
  rewrite_tac[pure_dda_step_def] >> EVAL_TAC >>
  simp[pure_decode_opcode_def, operand_only_opcode_def] >>
  simp[writes_between_def] >> decide_tac
QED

Triviality single_use_b_input_anchored:
  anchored_before ^b_code 8 9 "6"
Proof
  rewrite_tac schedules >> EVAL_TAC >>
  irule prior_b_copy >> EVAL_TAC >>
  simp[pure_decode_opcode_def, operand_only_opcode_def, single_use_b_prior_assert] >>
  rewrite_tac[writes_between_def] >> strip_tac >>
  sg `i = 7 \/ i = 8` >- decide_tac >> gvs[] >> EVAL_TAC
QED

Triviality single_use_b_decode:
  ^(decoder b (read_inst b) b_cut)
Proof
  decode_at_tac >> qexists_tac `12` >> simp[] >> conj_tac
  >- (rewrite_tac[read_window_anchored_def] >> EVAL_TAC >>
      gen_tac >> strip_tac >>
      sg `p = 9 \/ p = 10 \/ p = 11 \/ p = 12` >- decide_tac >>
      pop_assum strip_assume_tac >> PURE_ASM_REWRITE_TAC[] >> EVAL_TAC >>
      rpt strip_tac >> gvs[] >>
      FIRST [disj1_tac >> qexists_tac `11` >> EVAL_TAC >> NO_TAC,
             disj1_tac >> qexists_tac `8` >> EVAL_TAC >> NO_TAC,
             disj1_tac >> qexists_tac `9` >> EVAL_TAC >> NO_TAC,
             disj1_tac >> qexists_tac `10` >> EVAL_TAC >> NO_TAC,
             disj2_tac >> mp_tac single_use_b_input_anchored >>
             rewrite_tac schedules >> EVAL_TAC]) >>
  gen_tac >> eval_decoder_step >> eval_decoder_step >> eval_decoder_step >> eval_decoder_step
QED

fun target_read_tac input entry =
  let
    val fn_tm = target input
    val ctx = ``probe_ctx ^fn_tm``
    val first = ``HD (^(block input)).bb_instructions``
    val dest = ``update_var "4" 64w ^initial``
    val step = ISPECL [``(K (0w:256 word)):((num # num) list # num # num) -> 256 word``,
      initial, ctx, ``[]:(num # num) list``, ``1:num``, fn_tm, first,
      read_inst input, initial, dest, ``0:num``] ev_reachable_next
  in
    mp_tac step >> rewrite_tac (entry :: schedules) >>
    simp[single_use_read_cut_def, ev_step_ordinary, step_inst_non_invoke] >>
    EVAL_TAC >> simp[]
  end;

fun facts_tac prefix reach last =
  PURE_REWRITE_TAC [boolTheory.EQ_CLAUSES] >>
  rpt conj_tac
  >- schedule_tac
  >- schedule_tac
  >- EVAL_TAC
  >- simp[single_use_shapes]
  >- labels_tac
  >- EVAL_TAC
  >- EVAL_TAC
  >- layout_tac
  >- EVAL_TAC
  >- source_memory_tac prefix
  >- reach
  >- gas_tac
  >- EVAL_TAC >>
  last;

fun decode_memory_tac decoder_th =
  simp[lowered_mem_fact_def, lowered_mem_ok_def, decoder_th];

Theorem single_use_a_premises:
  ^(premise_values a read_cut [14])
Proof
  facts_tac single_use_a_source_prefix
    (target_read_tac a (CONJUNCT1 single_use_target_entries))
    (decode_memory_tac single_use_a_decode)
QED

Theorem single_use_b_premises:
  ^(premise_values b b_cut [11, 14])
Proof
  PURE_REWRITE_TAC [boolTheory.EQ_CLAUSES] >>
  rpt conj_tac
  >- schedule_tac
  >- schedule_tac
  >- EVAL_TAC
  >- simp[single_use_shapes]
  >- labels_tac
  >- EVAL_TAC
  >- EVAL_TAC
  >- layout_tac
  >- EVAL_TAC
  >- source_memory_tac single_use_b_source_prefix
  >- (simp[] >> strip_tac >> drule single_use_b_target_source_prefix >>
      simp[MEM] >> disj2_tac >> EVAL_TAC)
  >- gas_tac
  >- EVAL_TAC >>
  decode_memory_tac single_use_b_decode
QED

Theorem single_use_c_premises:
  ^(premise_values c read_cut [14])
Proof
  facts_tac single_use_c_source_prefix
    (target_read_tac c (List.nth (CONJUNCTS single_use_target_entries, 1)))
    (decode_memory_tac single_use_c_decode)
QED

Theorem single_use_d_premises:
  ^(premise_values d read_cut [])
Proof
  facts_tac single_use_d_source_prefix
    (target_read_tac d (List.last (CONJUNCTS single_use_target_entries)))
    (rewrite_tac[lowered_mem_fact_def, lowered_mem_ok_def] >>
     simp[single_use_d_plain_not_decode, in_revert_forward_def,
          revert_forward_at_def, revert_forward_pair_def] >>
     rewrite_tac schedules >> EVAL_TAC >> simp[])
QED

val d_target = target d;
val d_block = block d;
val d_mem = ``lowered_mem_fact 0 (probe_ctx ^d_target)``;

val run_step_tac =
  simp_tac std_ss [Once create_halt_run_def] >> EVAL_TAC;

val run_operand_tac =
  simp[WORD_MULT_CLAUSES, eval_operand_def, lookup_var_def, FLOOKUP_UPDATE] >>
  EVAL_TAC;


Triviality single_use_d_run_from_word:
  create_halt_run ^d_mem ^d_target ^d_block 13 {"plain"; "nonzero"}
    ^read_cut_d_word
Proof
  rewrite_tac schedules >> run_step_tac >>
  simp_tac std_ss [lowered_mem_fact_def, lowered_mem_ok_def,
    computeLib.RESTR_EVAL_RULE [``decode_read_at``]
      (REWRITE_RULE schedules single_use_d_word_decode), boolTheory.OR_CLAUSES] >>
  EVAL_TAC >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >>
  rewrite_tac[lowered_mem_fact_def, lowered_mem_ok_def] >>
  computeLib.RESTR_EVAL_TAC [``decode_read_at``, ``in_revert_forward``] >>
  simp[] >> conj_tac
  >- (sg `~(?x. (x = "7" \/ x = "word") /\ (x = "plain" \/ x = "nonzero"))`
      >- (strip_tac >> gvs[]) >> simp[] >> gen_tac >> Cases_on `x = "1"` >> Cases_on `x = "2"` >> Cases_on `x = "3"` >> gvs[]) >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_THM))) >> simp[]
QED

val d_plain_bad = EVAL_RULE
  (REWRITE_RULE schedules (EQT_ELIM (List.last (CONJUNCTS single_use_d_premises))));

Triviality single_use_d_run_from_plain:
  create_halt_run ^d_mem ^d_target ^d_block 13 {} ^read_cut
Proof
  rewrite_tac schedules >> run_step_tac >> simp[d_plain_bad] >>
  gen_tac >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >> run_operand_tac >>
  simp[wordsLib.WORD_DECIDE ``!(w:256 word). w || 1w <> 0w``] >>
  run_step_tac >> run_operand_tac >>
  simp[EVAL_RULE (REWRITE_RULE schedules single_use_d_run_from_word)]
QED

Theorem single_use_d_conclusion:
  ^(snd (instantiate_core (d, read_index d, read_cut, ``0:num``)))
Proof
  rewrite_tac (create_halt_exempt_def :: schedules) >> EVAL_TAC >>
  EXISTS_TAC d_block >> qexists_tac `13` >> rewrite_tac schedules >> EVAL_TAC >>
  ACCEPT_TAC (EVAL_RULE (REWRITE_RULE schedules single_use_d_run_from_plain))
QED
