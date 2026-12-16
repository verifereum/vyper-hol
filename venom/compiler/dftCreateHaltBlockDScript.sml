Theory dftCreateHaltBlockD
Ancestors
  dftCreateHaltBlockProbe dftCreateHaltBlockFacts dftDefs
  createHaltDefs decodeAbortDefs dftGasOracleDefs dftGasAheadDefs dftRunRel
  lowerDloadDefs o1PassContract unitMemInv unitTransformDefs
  contextCodegenRel venomExecSemantics venomInst venomState finite_map words list
Libs
  numLib wordsLib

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

val (d_premises, d_conclusion) =
  instantiate_core (``probe_d``, ``1:num``, ``probe_initial F``, ``0:num``);

val d_source = ``probe_fn probe_d``;
val d_target = ``dft_fn ^d_source``;

Theorem probe_d_decode_word_source_unreachable:
  (?p d fn s. ev_reachable (K 0w) (probe_initial F) (probe_ctx ^d_source)
    p d fn (EL 4 probe_d) s) = F
Proof
  simp[] >> rpt strip_tac >>
  drule (MP (Q.SPECL [`probe_d`, `F`] probe_source_entry)
    (EQT_ELIM (EVAL ``MEM probe_d [probe_a; probe_b; probe_c; probe_d; probe_static]``))) >>
  simp[] >> EVAL_TAC
QED

Definition probe_d_word_state_def:
  probe_d_word_state plain =
    update_var "nonzero" (plain || 1w)
      (update_var "plain" plain (probe_initial F)) with vs_inst_idx := 3
End

Theorem probe_d_word_prefix:
  block_step (HD (^d_target).fn_blocks) (probe_initial F) =
    (OK (update_var "plain" 0w (probe_initial F) with vs_inst_idx := 1), F) /\
  block_step (HD (^d_target).fn_blocks)
    (update_var "plain" 0w (probe_initial F) with vs_inst_idx := 1) =
    (OK (update_var "nonzero" 1w
         (update_var "plain" 0w (probe_initial F)) with vs_inst_idx := 2), F) /\
  block_step (HD (^d_target).fn_blocks)
    (update_var "nonzero" 1w
      (update_var "plain" 0w (probe_initial F)) with vs_inst_idx := 2) =
    (OK (probe_d_word_state 0w), F)
Proof
  rewrite_tac[probe_schedules] >> EVAL_TAC
QED


val () = computeLib.del_consts
  [``decode_abort_prefix_at``, ``read_window_anchored``, ``pure_decode_run``,
   ``create_halt_run``, ``lowered_mem_fact``];

val decode_at_tac =
  rewrite_tac[probe_schedules, decode_read_at_def] >>
  EVAL_TAC >> simp[] >>
  rewrite_tac[decode_abort_prefix_at_def] >> EVAL_TAC;

val pure_decode_tac =
  simp_tac std_ss [Once pure_decode_run_def] >> EVAL_TAC >>
  simp[WORD_MULT_CLAUSES] >> EVAL_TAC >>
  simp_tac std_ss [Once pure_decode_run_def] >> EVAL_TAC >>
  simp[eval_operand_def, lookup_var_def, FLOOKUP_UPDATE];

Theorem probe_d_decode_word_target:
  decode_read_at ^d_target (EL 4 probe_d) (probe_d_word_state plain) = T
Proof
  decode_at_tac >>
  qexists_tac `5` >> simp[] >>
  conj_tac
  >- (rewrite_tac[read_window_anchored_def] >> EVAL_TAC >>
      rpt strip_tac >>
      sg `p = 4 \/ p = 5` >- decide_tac >>
      gvs[] >> EVAL_TAC >> rw[] >> DISJ1_TAC >>
      FIRST [qexists_tac `3` >> EVAL_TAC >> NO_TAC,
             qexists_tac `4` >> EVAL_TAC]) >>
  pure_decode_tac
QED

Theorem probe_d_decode_plain:
  decode_read_at ^d_target (EL 1 probe_d) (probe_initial F) = F
Proof
  decode_at_tac >>
  rpt strip_tac >>
  Cases_on `m = 2`
  >- (gvs[] >> qpat_x_assum `!v. _` (qspec_then `0w` mp_tac) >>
      EVAL_TAC >> simp[pure_decode_run_def] >> EVAL_TAC >> simp[] >> EVAL_TAC) >>
  qpat_x_assum `read_window_anchored _ _ _` mp_tac >>
  rewrite_tac[read_window_anchored_def] >> EVAL_TAC >>
  disch_then strip_assume_tac >>
  sg `m = 0 \/ m = 1 \/ m = 3 \/ m = 4 \/
      m = 5 \/ m = 6 \/ m = 7 \/ m = 8` >- decide_tac >>
  gvs[] >> rpt (pop_assum mp_tac) >> EVAL_TAC >> simp[] >> strip_tac >>
  qexists_tac `3` >> EVAL_TAC
QED

fun premise_values premises values =
  list_mk_conj (ListPair.mapEq mk_eq (strip_conj premises, values));

fun source_entry input =
  let
    val membership = EQT_ELIM (EVAL
      ``MEM ^input [probe_a; probe_b; probe_c; probe_d; probe_static]``)
  in
    MP (ISPECL [input, F] probe_source_entry) membership
  end;

fun source_memory_tac input =
  simp[] >> rpt strip_tac >> drule (source_entry input) >> rw[] >>
  rewrite_tac[lowered_mem_fact_def, lowered_mem_ok_def] >>
  DISJ2_TAC >> DISJ2_TAC >> EVAL_TAC;

val schedule_tac =
  rewrite_tac[probe_ctx_def, mk_venom_context_def] >>
  simp[probe_dft_fn_rel] >> EVAL_TAC;

val layout_tac =
  EVAL_TAC >> simp[dimword_def] >> EVAL_TAC >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_THM))) >> simp[];

val labels_tac =
  EVAL_TAC >> rpt strip_tac >> gvs[] >>
  qpat_x_assum `MEM inst _` mp_tac >>
  rewrite_tac[fn_insts_blocks_def] >> EVAL_TAC >> rw[] >> gvs[] >> EVAL_TAC;

val gas_tac =
  simp[gas_ahead_agree_def, probe_schedules] >>
  EVAL_TAC >> simp[];

val d_values = premise_values d_premises (List.tabulate (14, K T));

Theorem probe_d_premises:
  ^d_values
Proof
  rpt conj_tac
  >- schedule_tac
  >- schedule_tac
  >- EVAL_TAC
  >- simp[probe_shapes]
  >- labels_tac
  >- EVAL_TAC
  >- EVAL_TAC
  >- layout_tac
  >- EVAL_TAC
  >- source_memory_tac ``probe_d``
  >- (mp_tac (ISPECL [``probe_d``, F] probe_target_entry) >>
      EVAL_TAC >> simp[probe_schedules])
  >- gas_tac
  >- EVAL_TAC >>
  rewrite_tac[lowered_mem_fact_def, lowered_mem_ok_def, probe_d_decode_plain] >>
  simp[in_revert_forward_def, revert_forward_at_def, revert_forward_pair_def,
       probe_schedules] >> EVAL_TAC >> rw[] >> EVAL_TAC >> simp[]
QED

val d_bb = ``HD (^d_target).fn_blocks``;

Theorem probe_d_window_states[local]:
  (block_step ^d_bb (update_var "plain" plain (probe_initial F) with vs_inst_idx := 1),
   block_step ^d_bb (probe_d_word_state plain with vs_inst_idx := 2)) =
  ((OK (probe_d_word_state plain with vs_inst_idx := 2), F),
   (OK (probe_d_word_state plain), F))
Proof
  sg `(plain:256 word) || 1w <> 0w` >- wordsLib.WORD_DECIDE_TAC >>
  rewrite_tac[probe_schedules] >>
  EVAL_TAC >> simp[eval_operand_def, lookup_var_def, FLOOKUP_UPDATE] >>
  EVAL_TAC >> simp[]
QED

val d_mem = ``lowered_mem_fact 0 (probe_ctx ^d_target)``;

val d_word_decode_eval =
  computeLib.RESTR_EVAL_RULE [``decode_read_at``]
    (REWRITE_RULE [probe_schedules] probe_d_decode_word_target);

val run_step_tac =
  simp_tac std_ss [Once create_halt_run_def] >> EVAL_TAC;

val mem_range_tac =
  rewrite_tac[lowered_mem_fact_def, lowered_mem_ok_def] >>
  computeLib.RESTR_EVAL_TAC [``in_revert_forward``, ``decode_read_at``] >> simp[];

Triviality probe_d_run_from_word:
  create_halt_run ^d_mem ^d_target ^d_bb 6 {"plain"; "nonzero"}
    (probe_d_word_state plain) = T
Proof
  rewrite_tac[probe_schedules] >>
  run_step_tac >>
  simp_tac std_ss [lowered_mem_fact_def, lowered_mem_ok_def,
                   d_word_decode_eval, boolTheory.OR_CLAUSES] >>
  EVAL_TAC >>
  run_step_tac >>
  simp[WORD_MULT_CLAUSES, eval_operand_def, lookup_var_def, FLOOKUP_UPDATE] >>
  EVAL_TAC >>
  run_step_tac >>
  simp[WORD_MULT_CLAUSES, eval_operand_def, lookup_var_def, FLOOKUP_UPDATE] >>
  EVAL_TAC >>
  run_step_tac >>
  simp[] >> mem_range_tac >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_THM))) >> simp[]
QED

val d_plain_bad = List.last (CONJUNCTS probe_d_premises);
val d_plain_bad_eval = EVAL_RULE (REWRITE_RULE [probe_schedules] d_plain_bad);
val d_window_steps_eval =
  CONJUNCTS (REWRITE_RULE [pairTheory.PAIR_EQ] (computeLib.RESTR_EVAL_RULE [``block_step``]
    (REWRITE_RULE [probe_schedules] probe_d_window_states)));
val d_run_from_word_eval =
  EVAL_RULE (REWRITE_RULE [probe_schedules] probe_d_run_from_word);

Triviality probe_d_run_from_plain:
  create_halt_run ^d_mem ^d_target ^d_bb 6 {} (probe_initial F) = T
Proof
  rewrite_tac[probe_schedules] >> run_step_tac >>
  simp[d_plain_bad_eval] >>
  rpt gen_tac >>
  simp_tac std_ss [Once create_halt_run_def] >>
  computeLib.RESTR_EVAL_TAC [``block_step``] >>
  simp d_window_steps_eval >>
  simp_tac std_ss [Once create_halt_run_def] >>
  computeLib.RESTR_EVAL_TAC [``block_step``] >>
  simp d_window_steps_eval >> EVAL_TAC >> simp[d_run_from_word_eval]
QED

Theorem probe_d_conclusion:
  ^d_conclusion
Proof
  rewrite_tac[create_halt_exempt_def, probe_schedules] >> EVAL_TAC >>
  EXISTS_TAC d_bb >> qexists_tac `6` >>
  rewrite_tac[probe_schedules] >> EVAL_TAC >>
  ACCEPT_TAC (EVAL_RULE (REWRITE_RULE [probe_schedules] probe_d_run_from_plain))
QED

val premise_names =
  ["schedule", "schedule_relation", "entry", "shape", "labels", "initial_state",
   "fmp", "code_layout", "nonstatic", "source_memory", "target_reach",
   "gas_agree", "request_bound", "target_no_memory_fact"];

val _ = ListPair.appEq (fn (name, thm) =>
  ignore (save_thm ("probe_d_" ^ name, thm)))
  (premise_names, CONJUNCTS probe_d_premises);
