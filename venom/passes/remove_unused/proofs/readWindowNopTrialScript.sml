Theory readWindowNopTrial
Ancestors
  arithmetic decodeAbortDefs finite_map list passSharedDefs ptrDiscipline
  venomExecSemantics venomInst venomState windowAnchorTransport words

Overload trial_read[local] = “mk_inst 0 MLOAD [Lit 0w] ["r"]”
Overload trial_sub[local] = “mk_inst 2 SUB [Var "r"; Var "r"] ["z"]”
Overload trial_assert[local] = “mk_inst 4 ASSERT [Var "z"] []”
Overload trial_source[local] =
  “[trial_read; mk_inst 1 NOP [] []; trial_sub;
    mk_inst 3 NOP [] []; trial_assert; mk_inst 5 STOP [] []]”
Overload trial_filtered[local] =
  “[trial_read; trial_sub; trial_assert; mk_inst 5 STOP [] []]”
Overload trial_fn[local] =
  “mk_raw_function "entry"
    [<| bb_label := "entry"; bb_instructions := trial_source |>]”

Triviality trial_source_anchored:
  read_window_anchored trial_source 0 4
Proof
  simp[read_window_anchored_def, mk_inst_def] >>
  rpt strip_tac >>
  ‘p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4’ by decide_tac >>
  gvs[pure_decode_opcode_def, operand_only_opcode_def] >>
  disj1_tac
  >- (qexists_tac ‘0’ >> simp[])
  >- (qexists_tac ‘2’ >> simp[])
QED

Triviality trial_filtered_anchored:
  read_window_anchored trial_filtered 0 2
Proof
  simp[read_window_anchored_def, mk_inst_def] >>
  rpt strip_tac >>
  ‘p = 1 ∨ p = 2’ by decide_tac >>
  gvs[pure_decode_opcode_def, operand_only_opcode_def] >>
  disj1_tac >> qexists_tac ‘1’ >> simp[]
QED

Triviality trial_runs:
  pure_decode_run
    [mk_inst 1 NOP [] []; trial_sub; mk_inst 3 NOP [] []; trial_assert]
    (update_var "r" value s) ∧
  pure_decode_run
    [trial_sub; trial_assert] (update_var "r" value s)
Proof
  simp[pure_decode_run_def, decode_fault_at_def, pure_decode_opcode_def,
       operand_only_opcode_def, mk_inst_def, step_inst_base_opcode_eqs,
       exec_pure2_def, eval_operand_def, lookup_var_def, update_var_def,
       FLOOKUP_UPDATE, WORD_SUB_REFL]
QED

Triviality trial_read_step:
  trial_read.inst_opcode = MLOAD ∧ trial_read.inst_outputs = ["r"] ∧
  step_inst_base trial_read t = OK (update_var "r" (mload 0 t) t)
Proof
  simp[mk_inst_def, step_inst_base_opcode_eqs, exec_read1_def,
       eval_operand_def]
QED

Triviality trial_filtered_run_at_cursor:
  pure_decode_run [trial_sub; trial_assert]
    (update_var "r" value s with vs_inst_idx := n)
Proof
  ‘(update_var "r" value s with vs_inst_idx := n) =
   update_var "r" value (s with vs_inst_idx := n)’ by simp[update_var_def] >>
  simp[trial_runs]
QED

Triviality trial_filter:
  (clear_nops_function trial_fn).fn_blocks =
    [<| bb_label := "entry"; bb_instructions := trial_filtered |>]
Proof
  simp[clear_nops_function_def, clear_nops_block_def, mk_raw_function_def,
       mk_inst_def]
QED

Triviality trial_indices:
  LENGTH (FILTER (λi. i.inst_opcode ≠ NOP) (TAKE 0 trial_source)) = 0 ∧
  LENGTH (FILTER (λi. i.inst_opcode ≠ NOP) (TAKE 4 trial_source)) = 2
Proof
  simp[mk_inst_def]
QED

Theorem remove_unused_two_nop_window:
  (HD (clear_nops_function trial_fn).fn_blocks).bb_instructions =
    trial_filtered ∧
  read_window_anchored trial_source 0 4 ∧
  read_window_anchored
    (HD (clear_nops_function trial_fn).fn_blocks).bb_instructions 0 2 ∧
  LENGTH (FILTER (λi. i.inst_opcode ≠ NOP) (TAKE 0 trial_source)) = 0 ∧
  LENGTH (FILTER (λi. i.inst_opcode ≠ NOP) (TAKE 4 trial_source)) = 2 ∧
  (∀s value. pure_decode_run
    (TAKE 4 (DROP 1 trial_source)) (update_var "r" value s)) ∧
  (∀s value. pure_decode_run
    (TAKE 2 (DROP 1
      (HD (clear_nops_function trial_fn).fn_blocks).bb_instructions))
    (update_var "r" value s)) ∧
  (∀G tn s. decode_prefix_reloc_ok G tn (clear_nops_function trial_fn)
    (s with <| vs_current_bb := "entry"; vs_inst_idx := 0 |>))
Proof
  simp[trial_filter, trial_source_anchored, trial_filtered_anchored,
       trial_indices, trial_runs, decode_prefix_reloc_ok_def, lookup_block_def,
       FIND_thm, trial_read_step] >>
  rpt strip_tac >>
  qexists_tac ‘2’ >>
  simp[trial_filtered_anchored, trial_filtered_run_at_cursor]
QED

Overload nop_rank[local] =
  “λxs i. LENGTH (FILTER (λinst. inst.inst_opcode ≠ NOP) (TAKE i xs))”

Triviality nop_rank_kept:
  ∀xs i. i < LENGTH xs ∧ (EL i xs).inst_opcode ≠ NOP ⇒
    nop_rank xs i < LENGTH (FILTER (λx. x.inst_opcode ≠ NOP) xs) ∧
    EL (nop_rank xs i) (FILTER (λx. x.inst_opcode ≠ NOP) xs) = EL i xs
Proof
  Induct >> simp[] >>
  qx_gen_tac ‘head’ >> Cases >> simp[TAKE_def] >>
  Cases_on ‘head.inst_opcode = NOP’ >> simp[TAKE_def]
QED

Triviality nop_rank_surj:
  ∀xs j. j < LENGTH (FILTER (λx. x.inst_opcode ≠ NOP) xs) ⇒
    ∃i. i < LENGTH xs ∧ (EL i xs).inst_opcode ≠ NOP ∧ nop_rank xs i = j
Proof
  Induct >> simp[] >>
  qx_gen_tac ‘head’ >> Cases_on ‘head.inst_opcode = NOP’ >> simp[TAKE_def]
  >- (rpt strip_tac >> first_x_assum drule >> strip_tac >>
      qexists_tac ‘SUC i’ >> simp[TAKE_def]) >>
  Cases >- (strip_tac >> qexists_tac ‘0’ >> simp[]) >>
  simp[] >> rpt strip_tac >> first_x_assum drule >> strip_tac >>
  qexists_tac ‘SUC i’ >> simp[TAKE_def]
QED

Triviality nop_rank_strict:
  ∀xs i j. i < j ∧ j < LENGTH xs ∧ (EL i xs).inst_opcode ≠ NOP ⇒
     nop_rank xs i < nop_rank xs j
Proof
  Induct >> simp[] >>
  qx_gen_tac ‘head’ >> Cases >> Cases >> simp[TAKE_def] >>
  Cases_on ‘head.inst_opcode = NOP’ >> simp[TAKE_def]
QED

Triviality nop_rank_suc:
  ∀xs i. i < LENGTH xs ∧ (EL i xs).inst_opcode ≠ NOP ⇒
    nop_rank xs (SUC i) = SUC (nop_rank xs i)
Proof
  Induct >> simp[] >> qx_gen_tac ‘head’ >> Cases >>
  Cases_on ‘head.inst_opcode = NOP’ >> simp[TAKE_def]
QED

Triviality nop_rank_le:
  ∀xs i j. i ≤ j ⇒ nop_rank xs i ≤ nop_rank xs j
Proof
  Induct >> simp[] >> qx_gen_tac ‘head’ >> Cases >> Cases >>
  Cases_on ‘head.inst_opcode = NOP’ >> simp[TAKE_def]
QED

Triviality nop_filter_no_writes:
  lo < LENGTH xs ∧ hi < LENGTH xs ∧ ¬writes_between xs v lo hi ⇒
  ¬writes_between (FILTER (λx. x.inst_opcode ≠ NOP) xs) v
    (nop_rank xs lo) (nop_rank xs hi)
Proof
  rewrite_tac[writes_between_def] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  spose_not_then strip_assume_tac >>
  rename1 ‘j < LENGTH (FILTER _ xs)’ >>
  drule nop_rank_surj >> strip_tac >>
  rename1 ‘nop_rank xs i = j’ >>
  drule_all nop_rank_kept >> strip_tac >>
  ‘lo ≤ i’ by
    (spose_not_then assume_tac >> ‘i < lo’ by decide_tac >>
     drule_all nop_rank_strict >> decide_tac) >>
  ‘i < hi’ by
    (spose_not_then assume_tac >> ‘hi ≤ i’ by decide_tac >>
     mp_tac (Q.SPECL [‘xs’, ‘hi’, ‘i’] nop_rank_le) >> decide_tac) >>
  metis_tac[]
QED

Triviality nop_filter_anchors:
  anchored_before xs k p v ∧ k < LENGTH xs ∧ p < LENGTH xs ∧
  (EL k xs).inst_opcode ≠ NOP ∧ (EL p xs).inst_opcode ≠ NOP ∧
  MEM (Var v) (EL p xs).inst_operands ⇒
  anchored_before (FILTER (λx. x.inst_opcode ≠ NOP) xs)
    (nop_rank xs k) (nop_rank xs p) v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [‘protected’ |-> ‘FLAT (MAP inst_uses xs)’,
    ‘ready’ |-> ‘λi. i < LENGTH xs ∧ (EL i xs).inst_opcode ≠ NOP’,
    ‘pos’ |-> ‘nop_rank xs’, ‘ys’ |-> ‘FILTER (λx. x.inst_opcode ≠ NOP) xs’]
    (Q.SPECL [‘xs’, ‘k’, ‘p’, ‘v’] map_window_anchors)) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac
  >- (rpt conj_tac
      >- metis_tac[nop_rank_strict]
      >- metis_tac[nop_rank_kept]
      >- (simp[pure_decode_opcode_def, operand_only_opcode_def] >>
          rpt strip_tac >> gvs[])
      >- (simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
          qexists_tac ‘EL i xs’ >> simp[EL_MEM, operand_var_in_inst_uses])
      >- (simp[] >> rpt strip_tac >>
          rename1 ‘¬writes_between xs _ (SUC d) hi’ >>
          ‘SUC d < LENGTH xs’ by decide_tac >>
          ‘nop_rank xs (SUC d) = SUC (nop_rank xs d)’ by metis_tac[nop_rank_suc] >>
          metis_tac[nop_filter_no_writes])
      >- (simp[] >> rpt strip_tac >>
          rename1 ‘¬writes_between xs _ (MIN lo hi) (MAX lo hi)’ >>
          Cases_on ‘lo < hi’ >> gvs[MIN_DEF, MAX_DEF]
          >- (‘nop_rank xs lo < nop_rank xs hi’ by metis_tac[nop_rank_strict] >>
              gvs[MIN_DEF, MAX_DEF] >> ‘lo < LENGTH xs’ by decide_tac >>
              metis_tac[nop_filter_no_writes])
          >> ‘nop_rank xs hi ≤ nop_rank xs lo’ by metis_tac[nop_rank_le, NOT_LESS] >>
          gvs[MIN_DEF, MAX_DEF, NOT_LESS] >> ‘hi < LENGTH xs’ by decide_tac >>
          metis_tac[nop_filter_no_writes])
      >> simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
      qexists_tac ‘EL p xs’ >> simp[EL_MEM, operand_var_in_inst_uses]) >>
  simp[]
QED

Theorem read_window_anchored_clear_nops:
  ∀bb k m k' m'.
    read_window_anchored bb.bb_instructions k m ∧
    k' = nop_rank bb.bb_instructions k ∧ m' = nop_rank bb.bb_instructions m ⇒
    read_window_anchored (clear_nops_block bb).bb_instructions k' m'
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  gvs[clear_nops_block_def] >>
  qabbrev_tac ‘xs = bb.bb_instructions’ >>
  qabbrev_tac ‘ys = FILTER (λx. x.inst_opcode ≠ NOP) xs’ >>
  qpat_assum ‘read_window_anchored xs k m’
    (strip_assume_tac o REWRITE_RULE [read_window_anchored_def]) >>
  ‘k < LENGTH xs’ by decide_tac >>
  ‘(EL k xs).inst_opcode ≠ NOP’ by gvs[MEM] >>
  ‘(EL m xs).inst_opcode ≠ NOP’ by simp[] >>
  ‘nop_rank xs k < nop_rank xs m’ by metis_tac[nop_rank_strict] >>
  ‘nop_rank xs m < LENGTH ys ∧
   EL (nop_rank xs k) ys = EL k xs ∧ EL (nop_rank xs m) ys = EL m xs’ by
    (unabbrev_all_tac >> metis_tac[nop_rank_kept]) >>
  asm_simp_tac std_ss [read_window_anchored_def] >>
  qx_gen_tac ‘q’ >> strip_tac >>
  ‘q < LENGTH ys’ by decide_tac >>
  ‘∃p. p < LENGTH xs ∧ (EL p xs).inst_opcode ≠ NOP ∧ nop_rank xs p = q’ by
    (unabbrev_all_tac >> metis_tac[nop_rank_surj]) >>
  pop_assum strip_assume_tac >>
  ‘k < p’ by metis_tac[nop_rank_le, NOT_LESS] >>
  ‘p ≤ m’ by metis_tac[nop_rank_strict, NOT_LESS, NOT_LESS_EQUAL] >>
  ‘EL q ys = EL p xs’ by (unabbrev_all_tac >> metis_tac[nop_rank_kept]) >>
  qpat_assum ‘∀p. k < p ∧ p ≤ m ⇒ _’ (qspec_then ‘p’ mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac >- metis_tac[] >>
  rpt strip_tac >>
  qpat_x_assum ‘∀v. MEM (Var v) (EL p xs).inst_operands ⇒ _’
    (qspec_then ‘v’ mp_tac) >>
  impl_tac >- metis_tac[] >>
  disch_then (DISJ_CASES_THEN strip_assume_tac)
  >- (disj1_tac >>
      rename1 ‘MEM v (EL i xs).inst_outputs’ >>
      ‘i < LENGTH xs ∧ i ≤ m’ by decide_tac >>
      ‘(EL i xs).inst_opcode ≠ NOP’ by
        (Cases_on ‘i = k’ >- gvs[] >>
         ‘k < i’ by decide_tac >>
         ‘(EL i xs).inst_outputs ≠ []’ by
           (strip_tac >> qpat_x_assum ‘MEM v (EL i xs).inst_outputs’ mp_tac >> simp[]) >>
         qpat_x_assum ‘∀p. k < p ∧ p ≤ m ⇒ _’ (qspec_then ‘i’ mp_tac) >>
         impl_tac >- asm_rewrite_tac[] >>
         Cases_on ‘(EL i xs).inst_opcode = NOP’ >>
         asm_simp_tac (srw_ss()) [pure_decode_opcode_def, operand_only_opcode_def]) >>
      qexists_tac ‘nop_rank xs i’ >>
      unabbrev_all_tac >> metis_tac[nop_rank_le, nop_rank_strict, nop_rank_kept]) >>
  disj2_tac >> unabbrev_all_tac >> metis_tac[nop_filter_anchors]
QED
