Theory dftCreateHaltWitnessProbe
Ancestors
  dftCreateHaltBlockProbe dftCreateHaltWindowWitnessTypes
  dftDefs dftGasAheadDefs dftGasOracleDefs dftRunRel decodeAbortDefs
  createHaltDefs o1PassContract unitMemInv contextCodegenRel
  venomState venomInst venomWf venomExecSemantics venomEffects finite_map pred_set list words
  dftGasInvFlexibleTrace dftGasSimLocalBoundary rich_list
Libs
  wordsLib

val program = ``
  [mk_inst 0 MLOAD [Lit 64w] ["k"];
   mk_inst 1 MUL [Var "k"; Lit 0w] ["k0"];
   mk_inst 2 ASSERT [Var "k0"] [];
   mk_inst 3 CREATE [Lit 0w; Lit 0w; Lit 0w] ["created"];
   mk_inst 4 MLOAD [Lit 32w] ["m"];
   mk_inst 5 OR [Var "m"; Lit 1w] ["nonzero"];
   mk_inst 6 ASSERT [Var "nonzero"] [];
   mk_inst 7 ADD [Var "m"; Var "k"] ["mixed"];
   mk_inst 8 ASSERT [Var "mixed"] [];
   mk_inst 9 STOP [] []]``;

val target = ``dft_fn (probe_fn ^program)``;
val bb = ``HD (^target).fn_blocks``;
val schedule = EVAL target;
val order = REWRITE_CONV [schedule] THENC EVAL;
val witness_probe_order = save_thm ("witness_probe_order",
  order ``MAP (\i. i.inst_id) (^bb).bb_instructions``);
val () = print (thm_to_string witness_probe_order ^ "\n");

val reference = ``probe_initial F``;
val window = ``^reference with vs_outcomes := TAKE 0 (^reference).vs_outcomes``;
val code = ``(^bb).bb_instructions``;
val kread = ``EL 0 ^code``;
val ws = ``TAKE 3 ^code``;
val create = ``EL 3 ^code``;
val ctx = ``probe_ctx ^target``;
val orc = ``(K (0w:256 word)):((num # num) list # num # num) -> 256 word``;
val kept = ``\i:instruction. ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE]``;
val read_result = ``update_var "k" 0w ^reference``;
val pre_create = ``update_var "k0" 0w ^read_result with vs_inst_idx := 2``;

val () = computeLib.del_consts
  [``decode_abort_prefix_at``, ``read_window_anchored``, ``pure_decode_run``,
   ``create_halt_run``, ``lowered_mem_fact``, ``inv_ev_ftrace``];

Triviality witness_probe_initial:
  ^window = ^reference
Proof
  EVAL_TAC
QED

Theorem witness_probe_clean_end:
  (read_window_anchored ^code 0 2 /\
   step_inst_base ^kread ^reference = OK ^read_result /\
   (^kread).inst_outputs = ["k"] /\
   (!w. pure_decode_run (TAKE 2 (DROP 1 ^code))
     (update_var "k" w ^read_result with vs_inst_idx := 1)) /\
   (!p v. 0 < p /\ p <= 2 /\ MEM (Var v) (EL p ^code).inst_operands /\
     ~(?q. 0 <= q /\ q < p /\ MEM v (EL q ^code).inst_outputs) ==>
     v NOTIN ({}:string set))) = T
Proof
  rewrite_tac[schedule, read_window_anchored_def] >>
  EVAL_TAC >> simp[] >> conj_tac
  >- (rpt strip_tac >>
      `p = 1 \/ p = 2` by decide_tac >>
      gvs[] >> EVAL_TAC >> simp[] >> rpt strip_tac >>
      disj1_tac >> FIRST [qexists_tac `0` >> EVAL_TAC >> NO_TAC,
                          qexists_tac `1` >> EVAL_TAC]) >>
  simp_tac std_ss [Once pure_decode_run_def] >> EVAL_TAC >>
  simp[WORD_MULT_CLAUSES] >> EVAL_TAC >>
  simp_tac std_ss [Once pure_decode_run_def] >> EVAL_TAC >>
  simp[eval_operand_def, lookup_var_def, FLOOKUP_UPDATE]
QED

Theorem witness_probe_decoder_states:
  (decode_read_at ^target ^kread ^reference,
   decode_read_at ^target ^kread ^window) = (T,T)
Proof
  PURE_REWRITE_TAC [witness_probe_initial, pairTheory.PAIR_EQ,
                    boolTheory.EQ_CLAUSES, boolTheory.AND_CLAUSES] >>
  `lookup_block (^reference).vs_current_bb (^target).fn_blocks = SOME ^bb /\
   get_instruction ^bb (^reference).vs_inst_idx = SOME ^kread` by
    (rewrite_tac[schedule] >> EVAL_TAC) >>
  drule_all_then (fn th => ONCE_REWRITE_TAC [th]) decode_read_at_window >>
  `(^reference).vs_inst_idx = 0 /\
   MEM (^kread).inst_opcode [MLOAD; ILOAD; SHA3]` by
    (rewrite_tac[schedule] >> EVAL_TAC) >>
  asm_rewrite_tac[] >> qexistsl_tac [`2`, `^read_result`, `"k"`] >>
  mp_tac witness_probe_clean_end >>
  simp[]
QED

Triviality witness_probe_locations:
  (^bb).bb_instructions = ^ws ++ ^create :: DROP 4 ^code /\
  lookup_block (^reference).vs_current_bb (^target).fn_blocks = SOME ^bb /\
  (^reference).vs_inst_idx = 0 /\
  LENGTH ^ws = 3
Proof
  rewrite_tac[schedule] >> EVAL_TAC
QED

Triviality witness_probe_reference_prefix:
  inv_ev_ftrace ^orc [] 1 ^ctx (FILTER ^kept ^ws) ^reference ^pre_create
Proof
  rewrite_tac[schedule] >> EVAL_TAC >>
  simp_tac std_ss [Once inv_ev_ftrace_def] >>
  qexistsl_tac [`0`, `^read_result`] >>
  simp[ev_step_ordinary, step_inst_non_invoke] >> EVAL_TAC >> simp[] >>
  simp_tac std_ss [Once inv_ev_ftrace_def] >>
  qexistsl_tac [`0`, `^pre_create with vs_inst_idx := 1`] >>
  simp[ev_step_ordinary, step_inst_non_invoke, inv_ev_ftrace_def] >>
  EVAL_TAC >> simp[dimword_def] >> EVAL_TAC
QED

val revised_window = ``
  !ws front s r tv n.
    (!i. kept i <=> ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
                 DISJOINT (set i.inst_outputs) dirty) /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    bb.bb_instructions = front ++ ws ++ c :: back /\
    s.vs_inst_idx = LENGTH front /\ j = LENGTH front + LENGTH ws /\
    tv SUBSET dirty /\
    (!v. v NOTIN dirty ==> lookup_var v s = lookup_var v r) /\
    s with <|vs_vars := r.vs_vars; vs_inst_idx := r.vs_inst_idx;
             vs_outcomes := r.vs_outcomes;
             vs_gas_readings := r.vs_gas_readings|> = r /\
    s.vs_outcomes = TAKE n r.vs_outcomes /\
    LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) ws) <= n /\
    gas_ahead_agree orc p d fn s /\
    EVERY (\i. inst_wf i /\ ~is_terminator i.inst_opcode /\ ~is_pseudo i.inst_opcode /\
               i.inst_opcode <> INVOKE /\
               Eff_MEMORY NOTIN write_effects i.inst_opcode) ws /\
    EVERY (\i. ~DISJOINT (set i.inst_outputs) dirty \/
               ~DISJOINT (set (inst_uses i)) dirty ==>
               set i.inst_outputs SUBSET dirty /\
               write_effects i.inst_opcode = empty_effects /\
               ~MEM i.inst_opcode [CREATE; CREATE2] /\
               ~is_alloca_op i.inst_opcode) ws /\
    (!a i b v. ws ++ [c] = a ++ i :: b /\ MEM v (inst_uses i) ==>
       v IN FDOM s.vs_vars \/ EXISTS (\x. MEM v x.inst_outputs) a) /\
    (!i l. MEM i (ws ++ [c]) /\ MEM (Label l) i.inst_operands ==>
           l IN FDOM s.vs_labels) /\
    (!a i b ra cut. ws = a ++ i :: b /\ kept i /\
       Eff_MEMORY IN read_effects i.inst_opcode /\
       inv_ev_ftrace orc p d C (FILTER kept a) r ra /\
       cut = (ra with vs_inst_idx := LENGTH front + LENGTH a) ==>
       in_revert_forward fn cut \/
       EVERY (\(off,len). len = 0 \/ off + len <= eom \/
                         w2n cut.vs_initial_fmp <= off) (inst_mem_ranges i cut) \/
       (MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\
        ?m u out. read_window_anchored bb.bb_instructions cut.vs_inst_idx m /\
          step_inst_base i cut = OK u /\ i.inst_outputs = [out] /\
          (!w. pure_decode_run
            (TAKE (m - cut.vs_inst_idx) (DROP (SUC cut.vs_inst_idx) bb.bb_instructions))
            (update_var out w u with vs_inst_idx := SUC cut.vs_inst_idx)) /\
          (!p v. cut.vs_inst_idx < p /\ p <= m /\
             MEM (Var v) (EL p bb.bb_instructions).inst_operands /\
             ~(?q. cut.vs_inst_idx <= q /\ q < p /\
                   MEM v (EL q bb.bb_instructions).inst_outputs) ==>
             v NOTIN dirty))) /\
    MEM c.inst_opcode [CREATE; CREATE2] /\ DISJOINT (set (inst_uses c)) dirty /\
    (?rc. inv_ev_ftrace orc p d C (FILTER kept ws) r rc /\
          lowered_mem_fact eom C' fn c (rc with vs_inst_idx := j) /\
          ?u. step_inst_base c
                (rc with vs_outcomes :=
                   TAKE (n - LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) ws))
                        rc.vs_outcomes) = Abort ExHalt_abort u) ==>
    create_halt_run (lowered_mem_fact eom C') fn bb j tv s
``;

val (variables, implication) = strip_forall revised_window;
val binding =
  [("ws", ws), ("front", ``[]:instruction list``), ("s", window), ("r", reference),
   ("tv", ``{}:string set``), ("n", ``0:num``), ("kept", kept),
   ("fn", target), ("bb", bb), ("c", create), ("back", ``DROP 4 ^code``),
   ("j", ``3:num``), ("dirty", ``{}:string set``), ("p", ``[]:(num # num) list``),
   ("d", ``1:num``), ("orc", orc), ("C", ctx), ("C'", ctx), ("eom", ``0:num``)];
fun bind var =
  let
    val (name, _) = dest_var var
    val (_, value) = valOf (List.find (fn (key, _) => key = name) binding)
  in
    var |-> value
  end;

val (premises, conclusion) = dest_imp (subst (map bind (free_vars implication)) implication);
val components = strip_conj premises;
val premises_true = list_mk_conj (map (fn tm => mk_eq (tm, T)) components);

val probe_eval_tac = rewrite_tac[schedule] >> EVAL_TAC >> simp[];

Triviality witness_probe_read_position:
  ^ws = a ++ i::b /\ Eff_MEMORY IN read_effects i.inst_opcode ==>
  a = [] /\ i = ^kread
Proof
  rewrite_tac[schedule] >> EVAL_TAC >>
  simp[APPEND_EQ_CONS] >> rpt strip_tac >> gvs[read_effects_def, empty_effects_def]
QED

Theorem witness_probe_premises:
  ^premises_true
Proof
  PURE_REWRITE_TAC [witness_probe_initial, boolTheory.EQ_CLAUSES] >>
  rpt conj_tac >|
  [simp[],
   probe_eval_tac, probe_eval_tac, probe_eval_tac, probe_eval_tac,
   simp[], simp[], probe_eval_tac, probe_eval_tac, probe_eval_tac,
   rewrite_tac[gas_ahead_agree_def] >> probe_eval_tac,
   rewrite_tac[inst_wf_def] >> probe_eval_tac,
   probe_eval_tac,
   rpt gen_tac >> rewrite_tac[schedule] >> EVAL_TAC >>
     simp[APPEND_EQ_CONS] >> rpt strip_tac >> gvs[operand_vars_def, operand_var_def],
   rpt gen_tac >> probe_eval_tac >> rpt strip_tac >> gvs[] >> EVAL_TAC,
   rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     drule_all witness_probe_read_position >> strip_tac >>
     gvs[inv_ev_ftrace_def, witness_probe_locations] >>
     disj2_tac >> disj2_tac >>
     conj_tac >- probe_eval_tac >>
     qexistsl_tac [`2`, `^read_result`, `"k"`] >>
     mp_tac witness_probe_clean_end >> simp[],
   probe_eval_tac, probe_eval_tac,
   qexists_tac `^pre_create` >> conj_tac
   >- ACCEPT_TAC witness_probe_reference_prefix >>
   rewrite_tac[schedule, lowered_mem_fact_def, lowered_mem_ok_def] >>
   computeLib.RESTR_EVAL_TAC [``decode_read_at``, ``in_revert_forward``] >>
   simp[dimword_def] >> EVAL_TAC >>
   CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_THM))) >> simp[]]
QED

val k_decode =
  computeLib.RESTR_EVAL_RULE [``decode_read_at``]
    (REWRITE_RULE [schedule] (CONJUNCT1 (REWRITE_RULE [pairTheory.PAIR_EQ]
      witness_probe_decoder_states)));

val run_step_tac =
  simp_tac std_ss [Once create_halt_run_def] >> EVAL_TAC;

Theorem witness_probe_conclusion:
  ^conclusion = T
Proof
  rewrite_tac[witness_probe_initial, schedule] >>
  run_step_tac >>
  simp_tac std_ss [lowered_mem_fact_def, lowered_mem_ok_def, k_decode,
                   boolTheory.OR_CLAUSES] >>
  EVAL_TAC >>
  run_step_tac >>
  simp[WORD_MULT_CLAUSES, eval_operand_def, lookup_var_def, FLOOKUP_UPDATE] >>
  EVAL_TAC >>
  run_step_tac >>
  simp[eval_operand_def, lookup_var_def, FLOOKUP_UPDATE] >>
  EVAL_TAC >>
  run_step_tac >>
  simp[] >>
  rewrite_tac[lowered_mem_fact_def, lowered_mem_ok_def] >>
  computeLib.RESTR_EVAL_TAC [``decode_read_at``, ``in_revert_forward``] >> simp[] >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_THM))) >> simp[]
QED
