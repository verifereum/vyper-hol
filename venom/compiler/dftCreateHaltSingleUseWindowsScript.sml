Theory dftCreateHaltSingleUseWindows
Ancestors
  dftCreateHaltSingleUsePrograms dftCreateHaltBlockProbe dftDefs
  dftGasAheadDefs dftGasOracleDefs dftRunRel decodeAbortDefs createHaltDefs
  o1PassContract unitMemInv contextCodegenRel venomState venomInst venomWf
  venomExecSemantics venomEffects finite_map pred_set list words
  dftGasInvFlexibleTrace dftGasSimLocalBoundary rich_list
Libs
  wordsLib

val frozen_window = ``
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

val window = ``single_use_window``;
val hoisted = ``single_use_hoisted``;
val reference = ``probe_initial F``;
val state = ``^reference with vs_outcomes := TAKE 0 (^reference).vs_outcomes``;
val orc = ``(K (0w:256 word)):((num # num) list # num # num) -> 256 word``;

fun first_create code = ``FST (THE (INDEX_FIND 0 (\i. i.inst_opcode = CREATE) ^code))``;

fun window_case input =
  let
    val target = ``dft_fn (probe_fn ^input)``
    val bb = ``HD (^target).fn_blocks``
    val code = ``(^bb).bb_instructions``
    val j = rhs (concl (EVAL (first_create code)))
    val ws = ``TAKE ^j ^code``
    val cpre = ``TAKE ^(first_create input) ^input``
    val dirty = ``set (FLAT (MAP (\i. i.inst_outputs) (FILTER (\i. ~MEM i ^cpre) ^ws)))``
  in
    (target, bb, code, j, ws, dirty)
  end;

fun instantiate input dirty =
  let
    val (target, bb, code, j, ws, _) = window_case input
    val ctx = ``probe_ctx ^target``
    val kept = ``\i:instruction. ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
                     DISJOINT (set i.inst_outputs) ^dirty``
    val bindings =
      [("ws", ws), ("front", ``[]:instruction list``), ("s", state), ("r", reference),
       ("tv", ``{}:string set``), ("n", ``0:num``), ("kept", kept),
       ("fn", target), ("bb", bb), ("c", ``EL ^j ^code``), ("back", ``DROP (SUC ^j) ^code``),
       ("j", j), ("dirty", dirty), ("p", ``[]:(num # num) list``),
       ("d", ``1:num``), ("orc", orc), ("C", ctx), ("C'", ctx), ("eom", ``0:num``)]
    val body = snd (strip_forall frozen_window)
    fun bind v = v |-> valOf (Option.map snd (List.find (fn (name, _) =>
      name = fst (dest_var v)) bindings))
  in
    dest_imp (subst (map bind (free_vars body)) body)
  end;

val window_formula = #6 (window_case window);
val hoisted_formula = #6 (window_case hoisted);
val window_old = ``{}:string set``;
val hoisted_old = ``{"m"; "nonzero"; "mixed"}``;
val hoisted_closed = ``{"m"; "nonzero"; "mixed"; "9"; "11"}``;

Theorem single_use_window_dirty:
  ^window_formula = {"k0"}
Proof
  EVAL_TAC >> simp[SUBSET_DEF]
QED

Theorem single_use_hoisted_dirty:
  ^hoisted_formula = {"k0"; "7"; "m"; "9"; "8"; "nonzero"; "10"; "11"; "mixed"}
Proof
  EVAL_TAC >> simp[SUBSET_DEF]
QED

val window_schedule = EVAL ``dft_fn (probe_fn ^window)``;
val hoisted_schedule = EVAL ``dft_fn (probe_fn ^hoisted)``;
val schedules = [window_schedule, hoisted_schedule];

val () = computeLib.del_consts
  [``decode_abort_prefix_at``, ``read_window_anchored``, ``pure_decode_run``,
   ``create_halt_run``, ``lowered_mem_fact``, ``inv_ev_ftrace``];

val eval_tac =
  rewrite_tac (single_use_window_dirty :: single_use_hoisted_dirty :: schedules) >>
  EVAL_TAC >> simp[DISJOINT_DEF, EXTENSION];

fun premise_value input dirty index value =
  mk_eq (List.nth (strip_conj (fst (instantiate input dirty)), index - 1), value);

val read_state = ``update_var "1" 64w ^reference with vs_inst_idx := 1``;
val after_read = ``update_var "k" (mload 64 ^read_state) ^read_state``;

fun decoder_witness input =
  let
    val (_, _, code, _, _, _) = window_case input
    val read_inst = ``EL 1 ^code``
  in
    ``read_window_anchored ^code 1 5 /\
      step_inst_base ^read_inst ^read_state = OK ^after_read /\
      (^read_inst).inst_outputs = ["k"] /\
      (!w. pure_decode_run (TAKE 4 (DROP 2 ^code))
        (update_var "k" w ^after_read with vs_inst_idx := 2)) /\
      (!p v. 1 < p /\ p <= 5 /\ MEM (Var v) (EL p ^code).inst_operands ==>
        ?q. 1 <= q /\ q < p /\ MEM v (EL q ^code).inst_outputs)``
  end;

val p_cases_tac =
  sg `p = 2 \/ p = 3 \/ p = 4 \/ p = 5` >- decide_tac >>
  pop_assum strip_assume_tac >> PURE_ASM_REWRITE_TAC[] >> EVAL_TAC;

val p_witness_tac =
  FIRST [qexists_tac `1` >> EVAL_TAC >> NO_TAC,
         qexists_tac `2` >> EVAL_TAC >> NO_TAC,
         qexists_tac `3` >> EVAL_TAC >> NO_TAC,
         qexists_tac `4` >> EVAL_TAC];

Triviality window_decoder_witness:
  ^(decoder_witness window)
Proof
  rewrite_tac (read_window_anchored_def :: schedules) >>
  EVAL_TAC >> simp[] >> rpt conj_tac
  >- (gen_tac >> strip_tac >> p_cases_tac >>
      rpt strip_tac >> gvs[] >> disj1_tac >> p_witness_tac)
  >- (gen_tac >>
      simp_tac std_ss [Once pure_decode_run_def] >>
      EVAL_TAC >> simp[WORD_MULT_CLAUSES, eval_operand_def, lookup_var_def, FLOOKUP_UPDATE] >>
      simp_tac std_ss [Once pure_decode_run_def] >>
      EVAL_TAC >> simp[WORD_MULT_CLAUSES, eval_operand_def, lookup_var_def, FLOOKUP_UPDATE] >>
      simp_tac std_ss [Once pure_decode_run_def] >>
      EVAL_TAC >> simp[WORD_MULT_CLAUSES, eval_operand_def, lookup_var_def, FLOOKUP_UPDATE] >>
      simp_tac std_ss [Once pure_decode_run_def] >>
      EVAL_TAC >> simp[WORD_MULT_CLAUSES, eval_operand_def, lookup_var_def, FLOOKUP_UPDATE]) >>
  rpt strip_tac >> p_cases_tac >> fs[] >> p_witness_tac
QED

Triviality hoisted_decoder_witness:
  ^(decoder_witness hoisted)
Proof
  rewrite_tac (read_window_anchored_def :: schedules) >>
  EVAL_TAC >> simp[] >> rpt conj_tac
  >- (gen_tac >> strip_tac >> p_cases_tac >>
      rpt strip_tac >> gvs[] >> disj1_tac >> p_witness_tac)
  >- (gen_tac >>
      simp_tac std_ss [Once pure_decode_run_def] >>
      EVAL_TAC >> simp[WORD_MULT_CLAUSES, eval_operand_def, lookup_var_def, FLOOKUP_UPDATE] >>
      simp_tac std_ss [Once pure_decode_run_def] >>
      EVAL_TAC >> simp[WORD_MULT_CLAUSES, eval_operand_def, lookup_var_def, FLOOKUP_UPDATE] >>
      simp_tac std_ss [Once pure_decode_run_def] >>
      EVAL_TAC >> simp[WORD_MULT_CLAUSES, eval_operand_def, lookup_var_def, FLOOKUP_UPDATE] >>
      simp_tac std_ss [Once pure_decode_run_def] >>
      EVAL_TAC >> simp[WORD_MULT_CLAUSES, eval_operand_def, lookup_var_def, FLOOKUP_UPDATE]) >>
  rpt strip_tac >> p_cases_tac >> fs[] >> p_witness_tac
QED

val trace_step_tac =
  simp_tac std_ss [Once inv_ev_ftrace_def] >> EVAL_TAC >>
  simp[ev_step_ordinary, step_inst_non_invoke] >> EVAL_TAC >>
  simp[WORD_MULT_CLAUSES, WORD_OR_CLAUSES, dimword_def] >> EVAL_TAC >> simp[];

fun read_position input dirty =
  let
    val (_, _, code, _, ws, _) = window_case input
  in
    ``^ws = a ++ i::b /\ Eff_MEMORY IN read_effects i.inst_opcode /\
      ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
      DISJOINT (set i.inst_outputs) ^dirty ==>
      a = [EL 0 ^code] /\ i = EL 1 ^code``
  end;

fun read_members input dirty =
  let
    val (_, _, code, _, ws, _) = window_case input
  in
    ``MEM i ^ws /\ Eff_MEMORY IN read_effects i.inst_opcode /\
      DISJOINT (set i.inst_outputs) ^dirty ==> i = EL 1 ^code``
  end;

val member_tac =
  eval_tac >> rpt strip_tac >> gvs[read_effects_def, empty_effects_def, DISJOINT_DEF, EXTENSION];

Triviality window_memory_member:
  ^(read_members window window_old)
Proof
  member_tac
QED

Triviality hoisted_memory_members:
  ^(read_members hoisted hoisted_old) /\
  ^(read_members hoisted hoisted_closed) /\
  ^(read_members hoisted hoisted_formula)
Proof
  rpt conj_tac >- member_tac >- member_tac >> member_tac
QED

fun read_position_tac input member =
  let
    val (_, _, _, _, ws, _) = window_case input
  in
    strip_tac >>
    `MEM i ^ws` by asm_rewrite_tac[MEM_APPEND, MEM] >>
    drule_all member >> strip_tac >>
    `ALL_DISTINCT ^ws /\ EL 1 ^ws = i /\ 1 < LENGTH ^ws /\ TAKE 1 ^ws = [EL 0 ^ws]` by
      (qpat_x_assum `^ws = a ++ i::b` kall_tac >> asm_rewrite_tac[] >> eval_tac) >>
    `EL (LENGTH a) ^ws = i /\ LENGTH a < LENGTH ^ws` by
      asm_simp_tac (srw_ss()) [EL_LENGTH_APPEND_0] >>
    `LENGTH a = 1` by metis_tac[ALL_DISTINCT_EL_IMP] >>
    `TAKE (LENGTH a) ^ws = a` by
      (qpat_assum `^ws = a ++ i::b` (fn th => simp_tac std_ss [th, TAKE_LENGTH_APPEND])) >>
    `EL 0 ^ws = EL 0 (HD (dft_fn (probe_fn ^input)).fn_blocks).bb_instructions` by eval_tac >>
    gvs[]
  end;

Triviality window_read_position:
  ^(read_position window window_old)
Proof
  read_position_tac window window_memory_member
QED

Triviality hoisted_read_position:
  ^(read_position hoisted hoisted_old) /\
  ^(read_position hoisted hoisted_closed) /\
  ^(read_position hoisted hoisted_formula)
Proof
  rpt conj_tac >|
  map (read_position_tac hoisted) (CONJUNCTS hoisted_memory_members)
QED

val no_external_operands_tac =
  rpt strip_tac >> Cases_on `1 < p` >> Cases_on `p <= 5` >>
  asm_rewrite_tac[] >> p_cases_tac >>
  qexists_tac `4` >> EVAL_TAC;

fun last_ref input ids =
  let
    val (_, _, _, _, ws, _) = window_case input
    val code = rhs (concl (EVAL
      ``FILTER (\i. MEM i.inst_id ^(listSyntax.mk_list (map numSyntax.term_of_int ids, numSyntax.num))) ^ws``))
  in
    ``FOLDL (\s i. case step_inst_base i s of
                OK u => u with vs_inst_idx := SUC s.vs_inst_idx
              | Halt _ => s | Abort _ _ => s | IntRet _ _ => s | Error _ => s)
            ^reference ^code``
  end;

val filter_eval = TOP_DEPTH_CONV
  (REWR_CONV (CONJUNCT1 FILTER) ORELSEC
   (REWR_CONV (CONJUNCT2 FILTER) THENC
    RATOR_CONV (RATOR_CONV (RAND_CONV
      (EVAL THENC SIMP_CONV (srw_ss()) [DISJOINT_EMPTY]))) THENC
    COND_CONV));

val eval_reference_tac =
  rewrite_tac (single_use_window_dirty :: single_use_hoisted_dirty :: schedules) >>
  computeLib.RESTR_EVAL_TAC [``FILTER``] >>
  CONV_TAC filter_eval;

fun last_create_tac rc steps =
  EXISTS_TAC rc >> conj_tac
  >- (eval_reference_tac >> NTAC steps trace_step_tac) >>
  rewrite_tac (lowered_mem_fact_def :: lowered_mem_ok_def :: schedules) >>
  computeLib.RESTR_EVAL_TAC [``decode_read_at``, ``in_revert_forward``] >>
  simp[WORD_MULT_CLAUSES, dimword_def] >> EVAL_TAC >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_THM))) >> simp[];

val window_ref = last_ref window [10, 0, 12, 11, 1, 13, 14, 15];
val window_formula_ref = last_ref window [10, 0, 12, 11, 13, 14, 15];
val hoisted_closed_ref = last_ref hoisted [11, 0, 13, 12, 1, 17, 18, 20, 14, 15, 16];
val hoisted_formula_ref = last_ref hoisted [11, 0, 13, 12, 14, 15, 16];

fun window_values input dirty false_indices =
  let
    val components = strip_conj (fst (instantiate input dirty))
  in
    list_mk_conj (ListPair.mapEq mk_eq
      (components, List.tabulate (length components, fn index =>
        if mem (index + 1) false_indices then F else T)))
  end;

Triviality window_input_domain:
  ^(premise_value window window_old 14 T)
Proof
  PURE_REWRITE_TAC [boolTheory.EQ_CLAUSES] >>
  rpt gen_tac >> eval_tac >> simp[APPEND_EQ_CONS] >>
  rpt strip_tac >> gvs[operand_vars_def, operand_var_def]
QED

Triviality hoisted_input_domain:
  ^(premise_value hoisted hoisted_old 14 T)
Proof
  PURE_REWRITE_TAC [boolTheory.EQ_CLAUSES] >>
  rpt gen_tac >> eval_tac >> simp[APPEND_EQ_CONS] >>
  rpt strip_tac >> gvs[operand_vars_def, operand_var_def]
QED

val label_domain_tac =
  rpt gen_tac >> eval_tac >> rpt strip_tac >> gvs[] >> EVAL_TAC;

val steps_tac =
  rewrite_tac[inst_wf_def] >> eval_tac;

Triviality single_use_window_old_reads:
  ^(premise_value window window_old 16 T)
Proof
  PURE_REWRITE_TAC [boolTheory.EQ_CLAUSES] >>
  BETA_TAC >> rpt gen_tac >> strip_tac >>
  drule_all window_read_position >> strip_tac >>
  gvs[] >>
  qpat_x_assum `inv_ev_ftrace _ _ _ _ _ _ _` mp_tac >>
  eval_tac >> trace_step_tac >> trace_step_tac >>
  strip_tac >> gvs[] >>
  rpt disj2_tac >>
  qexists_tac `5` >>
  mp_tac window_decoder_witness >> eval_tac >> strip_tac >> asm_rewrite_tac[] >>
  no_external_operands_tac
QED

Theorem single_use_window_old_premises:
  ^(window_values window window_old [])
Proof
  PURE_REWRITE_TAC [boolTheory.EQ_CLAUSES] >>
  rpt conj_tac >|
  [simp[], eval_tac, eval_tac, eval_tac, eval_tac,
   simp[], eval_tac, eval_tac, eval_tac, eval_tac,
   rewrite_tac[gas_ahead_agree_def] >> eval_tac,
   steps_tac, eval_tac, ACCEPT_TAC (EQT_ELIM window_input_domain), label_domain_tac,
   ACCEPT_TAC (EQT_ELIM single_use_window_old_reads),
   eval_tac, eval_tac, last_create_tac window_ref 9]
QED

Triviality window_formula_member:
  ^(read_members window window_formula)
Proof
  member_tac
QED

Triviality window_formula_position:
  ^(read_position window window_formula)
Proof
  read_position_tac window window_formula_member
QED

Triviality single_use_window_formula_reads:
  ^(premise_value window window_formula 16 T)
Proof
  PURE_REWRITE_TAC [boolTheory.EQ_CLAUSES] >>
  BETA_TAC >> rpt gen_tac >> strip_tac >>
  drule_all window_formula_position >> strip_tac >>
  gvs[] >>
  qpat_x_assum `inv_ev_ftrace _ _ _ _ _ _ _` mp_tac >>
  eval_tac >> trace_step_tac >> trace_step_tac >>
  strip_tac >> gvs[] >>
  rpt disj2_tac >>
  qexists_tac `5` >>
  mp_tac window_decoder_witness >> eval_tac >> strip_tac >> asm_rewrite_tac[] >>
  no_external_operands_tac
QED

Theorem single_use_window_formula_premises:
  ^(window_values window window_formula [])
Proof
  PURE_REWRITE_TAC [boolTheory.EQ_CLAUSES] >>
  rpt conj_tac >|
  [simp[], eval_tac, eval_tac, eval_tac, eval_tac,
   simp[], eval_tac, eval_tac, eval_tac, eval_tac,
   rewrite_tac[gas_ahead_agree_def] >> eval_tac,
   steps_tac, eval_tac, ACCEPT_TAC (EQT_ELIM window_input_domain), label_domain_tac,
   ACCEPT_TAC (EQT_ELIM single_use_window_formula_reads),
   eval_tac, eval_tac, last_create_tac window_formula_ref 8]
QED


Triviality single_use_hoisted_old_reads:
  ^(premise_value hoisted hoisted_old 16 T)
Proof
  PURE_REWRITE_TAC [boolTheory.EQ_CLAUSES] >>
  BETA_TAC >> rpt gen_tac >> strip_tac >>
  drule_all (CONJUNCT1 hoisted_read_position) >> strip_tac >>
  gvs[] >>
  qpat_x_assum `inv_ev_ftrace _ _ _ _ _ _ _` mp_tac >>
  eval_tac >> trace_step_tac >> trace_step_tac >>
  strip_tac >> gvs[] >>
  rpt disj2_tac >>
  qexists_tac `5` >>
  mp_tac hoisted_decoder_witness >> eval_tac >> strip_tac >> asm_rewrite_tac[] >>
  rpt strip_tac >>
  qpat_x_assum `!p v. _` (qspecl_then [`p`, `v`] mp_tac) >> gvs[]
QED

Triviality single_use_hoisted_old_reference:
  ^(premise_value hoisted hoisted_old 19 F)
Proof
  PURE_REWRITE_TAC [boolTheory.EQ_CLAUSES] >>
  rpt strip_tac >>
  qpat_x_assum `inv_ev_ftrace _ _ _ _ _ _ _` mp_tac >>
  POP_ASSUM_LIST (K ALL_TAC) >>
  rewrite_tac schedules >>
  computeLib.RESTR_EVAL_TAC [``FILTER``] >>
  CONV_TAC filter_eval >>
  trace_step_tac >> trace_step_tac >> trace_step_tac >>
  trace_step_tac >> trace_step_tac >> trace_step_tac >> trace_step_tac
QED

Theorem single_use_hoisted_old_premises:
  ^(window_values hoisted hoisted_old [13, 19])
Proof
  PURE_REWRITE_TAC [boolTheory.EQ_CLAUSES] >>
  rpt conj_tac >|
  [simp[], eval_tac, eval_tac, eval_tac, eval_tac,
   simp[], eval_tac, eval_tac, eval_tac, eval_tac,
   rewrite_tac[gas_ahead_agree_def] >> eval_tac,
   steps_tac, eval_tac, ACCEPT_TAC (EQT_ELIM hoisted_input_domain), label_domain_tac,
   ACCEPT_TAC (EQT_ELIM single_use_hoisted_old_reads),
   eval_tac, eval_tac, ACCEPT_TAC (EQF_ELIM single_use_hoisted_old_reference)]
QED

Triviality single_use_hoisted_closed_reads:
  ^(premise_value hoisted hoisted_closed 16 T)
Proof
  PURE_REWRITE_TAC [boolTheory.EQ_CLAUSES] >>
  BETA_TAC >> rpt gen_tac >> strip_tac >>
  drule_all (List.nth (CONJUNCTS hoisted_read_position, 1)) >> strip_tac >>
  gvs[] >>
  qpat_x_assum `inv_ev_ftrace _ _ _ _ _ _ _` mp_tac >>
  eval_tac >> trace_step_tac >> trace_step_tac >>
  strip_tac >> gvs[] >>
  rpt disj2_tac >>
  qexists_tac `5` >>
  mp_tac hoisted_decoder_witness >> eval_tac >> strip_tac >> asm_rewrite_tac[] >>
  rpt strip_tac >>
  qpat_x_assum `!p v. _` (qspecl_then [`p`, `v`] mp_tac) >> gvs[]
QED

Theorem single_use_hoisted_closed_premises:
  ^(window_values hoisted hoisted_closed [])
Proof
  PURE_REWRITE_TAC [boolTheory.EQ_CLAUSES] >>
  rpt conj_tac >|
  [simp[], eval_tac, eval_tac, eval_tac, eval_tac,
   simp[], eval_tac, eval_tac, eval_tac, eval_tac,
   rewrite_tac[gas_ahead_agree_def] >> eval_tac,
   steps_tac, eval_tac, ACCEPT_TAC (EQT_ELIM hoisted_input_domain), label_domain_tac,
   ACCEPT_TAC (EQT_ELIM single_use_hoisted_closed_reads),
   eval_tac, eval_tac, last_create_tac hoisted_closed_ref 12]
QED

Triviality single_use_hoisted_formula_reads:
  ^(premise_value hoisted hoisted_formula 16 T)
Proof
  PURE_REWRITE_TAC [boolTheory.EQ_CLAUSES] >>
  BETA_TAC >> rpt gen_tac >> strip_tac >>
  drule_all (List.last (CONJUNCTS hoisted_read_position)) >> strip_tac >>
  gvs[] >>
  qpat_x_assum `inv_ev_ftrace _ _ _ _ _ _ _` mp_tac >>
  eval_tac >> trace_step_tac >> trace_step_tac >>
  strip_tac >> gvs[] >>
  rpt disj2_tac >>
  qexists_tac `5` >>
  mp_tac hoisted_decoder_witness >> eval_tac >> strip_tac >> asm_rewrite_tac[] >>
  rpt strip_tac >>
  qpat_x_assum `!p v. _` (qspecl_then [`p`, `v`] mp_tac) >> gvs[]
QED

Theorem single_use_hoisted_formula_premises:
  ^(window_values hoisted hoisted_formula [])
Proof
  PURE_REWRITE_TAC [boolTheory.EQ_CLAUSES] >>
  rpt conj_tac >|
  [simp[], eval_tac, eval_tac, eval_tac, eval_tac,
   simp[], eval_tac, eval_tac, eval_tac, eval_tac,
   rewrite_tac[gas_ahead_agree_def] >> eval_tac,
   steps_tac, eval_tac, ACCEPT_TAC (EQT_ELIM hoisted_input_domain), label_domain_tac,
   ACCEPT_TAC (EQT_ELIM single_use_hoisted_formula_reads),
   eval_tac, eval_tac, last_create_tac hoisted_formula_ref 8]
QED


fun read_at_start input =
  let
    val (target, _, code, _, _, _) = window_case input
  in
    ``decode_read_at ^target (EL 1 ^code) ^read_state``
  end;

Triviality window_initial_decoder:
  ^(read_at_start window)
Proof
  rewrite_tac (decode_read_at_def :: schedules) >> EVAL_TAC >> simp[] >>
  rewrite_tac[decode_abort_prefix_at_def] >> EVAL_TAC >>
  qexists_tac `5` >> mp_tac window_decoder_witness >> eval_tac >> simp[]
QED

Triviality hoisted_initial_decoder:
  ^(read_at_start hoisted)
Proof
  rewrite_tac (decode_read_at_def :: schedules) >> EVAL_TAC >> simp[] >>
  rewrite_tac[decode_abort_prefix_at_def] >> EVAL_TAC >>
  qexists_tac `5` >> mp_tac hoisted_decoder_witness >> eval_tac >> simp[]
QED

Triviality zero_memory_byte:
  !p. set_byte p 0w (0w:256 word) T = 0w
Proof
  simp[byteTheory.set_byte_def, byteTheory.word_slice_alt_zero,
       w2w_0, WORD_OR_CLAUSES, ZERO_SHIFT]
QED

Triviality zero_memory_word:
  word_of_bytes T (0w:256 word) (REPLICATE 32 (0w:8 word)) = 0w
Proof
  EVAL_TAC >> simp[zero_memory_byte]
QED

val run_step_tac =
  simp_tac std_ss [Once create_halt_run_def] >> EVAL_TAC;

val run_operand_tac =
  simp[EVAL_RULE zero_memory_word, WORD_MULT_CLAUSES, WORD_OR_CLAUSES,
       RIGHT_AND_OVER_OR, EXISTS_OR_THM,
       eval_operand_def, lookup_var_def, FLOOKUP_UPDATE] >>
  EVAL_TAC;

val final_create_tac =
  rewrite_tac[lowered_mem_fact_def, lowered_mem_ok_def] >>
  computeLib.RESTR_EVAL_TAC [``decode_read_at``, ``in_revert_forward``] >>
  simp[RIGHT_AND_OVER_OR, EXISTS_OR_THM] >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_THM))) >> simp[];

fun run_initial_read_tac decoder =
  eval_tac >> run_step_tac >> run_step_tac >>
  simp_tac std_ss [lowered_mem_fact_def, lowered_mem_ok_def,
    computeLib.RESTR_EVAL_RULE [``decode_read_at``]
      (REWRITE_RULE schedules decoder), boolTheory.OR_CLAUSES] >>
  run_operand_tac;

Theorem single_use_window_conclusion:
  ^(snd (instantiate window window_formula))
Proof
  run_initial_read_tac window_initial_decoder >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >> final_create_tac
QED

val or_one = wordsLib.WORD_DECIDE ``!(w:256 word). w || 1w <> 0w``;

Theorem single_use_hoisted_conclusion:
  ^(snd (instantiate hoisted hoisted_formula))
Proof
  run_initial_read_tac hoisted_initial_decoder >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >>
  rewrite_tac[lowered_mem_fact_def, lowered_mem_ok_def] >>
  computeLib.RESTR_EVAL_TAC [``decode_read_at``, ``in_revert_forward``] >>
  IF_CASES_TAC >> POP_ASSUM_LIST (K ALL_TAC) >> rpt gen_tac >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >> simp[or_one] >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >>
  Cases_on `w = (0w:256 word)` >> fs[] >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >> run_operand_tac >>
  run_step_tac >>
  rewrite_tac[lowered_mem_fact_def, lowered_mem_ok_def] >>
  computeLib.RESTR_EVAL_TAC [``decode_read_at``, ``in_revert_forward``] >>
  simp[RIGHT_AND_OVER_OR, EXISTS_OR_THM] >>
  TRY (conj_tac >-
    (gen_tac >> Cases_on `x = "4"` >> Cases_on `x = "5"` >>
     Cases_on `x = "6"` >> gvs[])) >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_THM))) >> simp[]
QED
