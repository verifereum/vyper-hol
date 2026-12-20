Theory o2GasEventsCausal
Ancestors gasEvents removeUnusedGasProofs gasCount gasOracleReplay stateEquiv
  venomState venomInst venomExecSemantics list rich_list arithmetic

Theorem causal_take_short[local]:
  TAKE n xs = TAKE n ys /\ LENGTH xs < n ==> xs = ys
Proof
  qid_spec_tac `ys` >> qid_spec_tac `xs` >> Induct_on `n` >> simp[] >>
  Cases_on `xs` >> Cases_on `ys` >> simp[] >> metis_tac[]
QED

Theorem causal_take_append[local]:
  TAKE n xs = TAKE n ys /\
  (LENGTH xs < n ==> TAKE (n - LENGTH xs) us = TAKE (n - LENGTH xs) vs) ==>
  TAKE n (xs ++ us) = TAKE n (ys ++ vs)
Proof
  strip_tac >> Cases_on `LENGTH xs < n`
  >- (`xs = ys` by metis_tac[causal_take_short] >> gvs[TAKE_APPEND2]) >>
  `n <= LENGTH ys` by
    (Cases_on `LENGTH ys < n` >-
      (`ys = xs` by metis_tac[causal_take_short] >> gvs[]) >>
     decide_tac) >>
  simp[TAKE_APPEND1]
QED

Theorem causal_step_ok[local]:
  gas_prefix (gas_count_step f C i s) rs =
      gas_prefix (gas_count_step f C i s) s.vs_gas_readings /\
  step_inst f C i s = OK post ==>
  step_inst f C i (s with vs_gas_readings := rs) =
      OK (post with vs_gas_readings := DROP (gas_count_step f C i s) rs) /\
  post.vs_gas_readings = DROP (gas_count_step f C i s) s.vs_gas_readings
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`f`,`C`,`i`,`s`,`f`,`rs`]
    remove_unused_step_successful_prefix_threshold) >>
  simp[] >>
  Cases_on `step_inst f C i (s with vs_gas_readings := rs)` >>
  simp[lift_result_def] >>
  mp_tac (Q.SPECL [`f`,`C`,`i`,`s`] (cj 1 gas_count_suffix)) >>
  simp[gas_count_suffix_def]
QED

Theorem causal_block_ok[local]:
  gas_prefix (gas_count_block f C bb s) rs =
      gas_prefix (gas_count_block f C bb s) s.vs_gas_readings /\
  exec_block f C bb s = OK post ==>
  exec_block f C bb (s with vs_gas_readings := rs) =
      OK (post with vs_gas_readings := DROP (gas_count_block f C bb s) rs) /\
  post.vs_gas_readings = DROP (gas_count_block f C bb s) s.vs_gas_readings
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`f`,`C`,`bb`,`s`,`f`,`rs`]
    remove_unused_block_successful_prefix_threshold) >>
  simp[] >>
  Cases_on `exec_block f C bb (s with vs_gas_readings := rs)` >>
  simp[lift_result_def] >>
  mp_tac (Q.SPECL [`f`,`C`,`bb`,`s`] (cj 2 gas_count_suffix)) >>
  simp[gas_count_suffix_def]
QED

Theorem causal_phis[local]:
  (!sp. eval_phis s xs = OK sp ==>
        eval_phis (s with vs_gas_readings := rs) xs =
          OK (sp with vs_gas_readings := rs)) /\
  ((!sp. eval_phis s xs <> OK sp) ==>
      !sp. eval_phis (s with vs_gas_readings := rs) xs <> OK sp)
Proof
  mp_tac (Q.SPECL [`xs`,`s`] gas_eval_phis) >>
  simp[gas_replay_at_def] >> disch_then (qspec_then `rs` mp_tac) >>
  Cases_on `eval_phis s xs` >>
  Cases_on `eval_phis (s with vs_gas_readings := rs) xs` >>
  simp[lift_result_def]
QED

Theorem gas_events_prefix_causal:
  (!fuel C owner inst s. !k rs.
    gas_prefix k rs = gas_prefix k s.vs_gas_readings ==>
    TAKE (SUC k) (gas_events_step fuel C owner inst (s with vs_gas_readings := rs)) =
    TAKE (SUC k) (gas_events_step fuel C owner inst s)) /\
  (!fuel C owner bb s. !k rs.
    gas_prefix k rs = gas_prefix k s.vs_gas_readings ==>
    TAKE (SUC k) (gas_events_block fuel C owner bb (s with vs_gas_readings := rs)) =
    TAKE (SUC k) (gas_events_block fuel C owner bb s)) /\
  (!fuel C fn s. !k rs.
    gas_prefix k rs = gas_prefix k s.vs_gas_readings ==>
    TAKE (SUC k) (gas_events_blocks fuel C fn (s with vs_gas_readings := rs)) =
    TAKE (SUC k) (gas_events_blocks fuel C fn s))
Proof
  ho_match_mp_tac gas_events_defs_ind >> rpt conj_tac
  >- suspend "step"
  >- suspend "block"
  >> suspend "blocks"
QED

Resume gas_events_prefix_causal[step]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  simp[Once gas_events_step_def] >> simp[Once gas_events_step_def] >>
  BasicProvers.every_case_tac >> gvs[gas_setup_callee] >>
  metis_tac[gas_setup_callee_readings]
QED

Resume gas_events_prefix_causal[block]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `get_instruction bb s.vs_inst_idx` >>
  ONCE_REWRITE_TAC [gas_events_block_def] >> simp[] >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  ONCE_REWRITE_TAC [EQ_SYM_EQ] >> irule causal_take_append >> conj_tac
  >- metis_tac[] >>
  strip_tac >>
  `gas_events_step fuel C owner i s =
   gas_events_step fuel C owner i (s with vs_gas_readings := rs)` by
    (irule causal_take_short >> qexists_tac `SUC k` >> metis_tac[]) >>
  `gas_count_step fuel C i s = gas_count_step fuel C i (s with vs_gas_readings := rs)` by
    metis_tac[gas_events_length] >>
  qabbrev_tac `n = gas_count_step fuel C i s` >>
  `n <= k` by
    (qpat_assum `LENGTH (gas_events_step _ _ _ _ _) < SUC k`
       (mp_tac o REWRITE_RULE [gas_events_length]) >>
     simp[Abbr `n`] >> metis_tac[]) >>
  `gas_prefix n rs = gas_prefix n s.vs_gas_readings` by
    metis_tac[remove_unused_gas_prefix_agree_mono] >>
  `SUC k - LENGTH (gas_events_step fuel C owner i s) = SUC (k - n)` by
    (simp[gas_events_length] >> decide_tac) >>
  `gas_prefix (k-n) (DROP n rs) =
      gas_prefix (k-n) (DROP n s.vs_gas_readings)` by
    (mp_tac (Q.SPECL [`n`,`k-n`,`rs`,`s.vs_gas_readings`]
       remove_unused_gas_prefix_split) >>
     simp[]) >>
  `!p. step_inst fuel C i s = OK p ==>
      step_inst fuel C i (s with vs_gas_readings := rs) =
        OK (p with vs_gas_readings := DROP n rs) /\
      p.vs_gas_readings = DROP n s.vs_gas_readings` by
    (rpt strip_tac >> fs[Abbr `n`] >> metis_tac[causal_step_ok]) >>
  `!p. step_inst fuel C i (s with vs_gas_readings := rs) = OK p ==>
      step_inst fuel C i s = OK (p with vs_gas_readings := DROP n s.vs_gas_readings)` by
    (rpt strip_tac >>
     mp_tac (Q.INST [`s` |-> `s with vs_gas_readings := rs`,
       `rs` |-> `s.vs_gas_readings`, `f` |-> `fuel`, `i` |-> `i`,
       `C` |-> `C`, `post` |-> `p`] causal_step_ok) >>
     simp[Abbr `n`] >> metis_tac[]) >>
  Cases_on `is_terminator i.inst_opcode`
  >- (Cases_on `step_inst fuel C i s` >>
      Cases_on `step_inst fuel C i (s with vs_gas_readings := rs)` >> simp[]) >>
  Cases_on `step_inst fuel C i s` >> simp[]
  >- (qpat_x_assum `!p. OK v = OK p ==> _`
        (qspec_then `v` mp_tac) >> simp[] >>
      strip_tac >> simp[] >>
      qpat_assum `!inst sp. _` (qspecl_then [`i`,`v`] mp_tac) >>
      impl_tac >- simp[] >>
      disch_then (qspecl_then [`k-n`,`DROP n rs`] mp_tac) >>
      simp[] >>
      `(v with <|vs_gas_readings := DROP n rs; vs_inst_idx := SUC s.vs_inst_idx|>) =
       (v with <|vs_inst_idx := SUC s.vs_inst_idx; vs_gas_readings := DROP n rs|>)` by
        simp[venom_state_component_equality] >>
      fs[] >> metis_tac[]) >>
  Cases_on `step_inst fuel C i (s with vs_gas_readings := rs)` >>
  fs[] >> metis_tac[]
QED

Resume gas_events_prefix_causal[blocks]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `fuel` >- (ONCE_REWRITE_TAC [gas_events_blocks_def] >> simp[]) >>
  rename1 `gas_events_blocks (SUC f) C fn s` >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >>
  ONCE_REWRITE_TAC [gas_events_blocks_def] >> simp[] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  mp_tac (Q.INST [`s` |-> `s`, `rs` |-> `rs`,
          `xs` |-> `bb.bb_instructions`] causal_phis) >>
  Cases_on `eval_phis s bb.bb_instructions` >> simp[]
  >- (strip_tac >> simp[] >>
      rename1 `eval_phis s bb.bb_instructions = OK sp` >>
      `sp.vs_gas_readings = s.vs_gas_readings` by metis_tac[gas_count_phis_ok] >>
      qabbrev_tac `u = sp with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
      `(sp with <|vs_gas_readings := rs; vs_inst_idx := phi_prefix_length bb.bb_instructions|>) =
         u with vs_gas_readings := rs /\
        (sp with <|vs_inst_idx := phi_prefix_length bb.bb_instructions; vs_gas_readings := rs|>) =
         u with vs_gas_readings := rs` by
        simp[Abbr `u`,venom_state_component_equality] >>
      `u.vs_gas_readings = s.vs_gas_readings` by simp[Abbr `u`] >>
      `u with vs_gas_readings := s.vs_gas_readings = u` by
        simp[venom_state_component_equality] >>
      `TAKE (SUC k) (gas_events_block f C fn.fn_name bb u) =
        TAKE (SUC k) (gas_events_block f C fn.fn_name bb (u with vs_gas_readings := rs))` by
        (qpat_assum `!f' bb' sp'. _` (qspecl_then [`f`,`bb`,`sp`] mp_tac) >>
         impl_tac >- simp[] >>
         disch_then (qspecl_then [`k`,`rs`] mp_tac) >>
         simp[] >> metis_tac[]) >>
      simp[] >>
      ONCE_REWRITE_TAC [EQ_SYM_EQ] >> irule causal_take_append >> conj_tac
      >- metis_tac[] >>
      strip_tac >>
      `gas_events_block f C fn.fn_name bb u =
       gas_events_block f C fn.fn_name bb (u with vs_gas_readings := rs)` by
        (irule causal_take_short >> qexists_tac `SUC k` >> metis_tac[]) >>
      `gas_count_block f C bb u = gas_count_block f C bb (u with vs_gas_readings := rs)` by
        metis_tac[gas_events_length] >>
      qabbrev_tac `n = gas_count_block f C bb u` >>
      `n <= k` by
        (qpat_assum `LENGTH (gas_events_block _ _ _ _ _) < SUC k`
         (mp_tac o REWRITE_RULE [gas_events_length]) >> simp[Abbr `n`]) >>
      `gas_prefix n rs = gas_prefix n u.vs_gas_readings` by
        metis_tac[remove_unused_gas_prefix_agree_mono] >>
      `SUC k - LENGTH (gas_events_block f C fn.fn_name bb u) = SUC (k - n)` by
        (simp[gas_events_length] >> decide_tac) >>
      `gas_prefix (k-n) (DROP n rs) =
        gas_prefix (k-n) (DROP n u.vs_gas_readings)` by
        (mp_tac (Q.SPECL [`n`,`k-n`,`rs`,`u.vs_gas_readings`]
           remove_unused_gas_prefix_split) >> simp[]) >>
      `!p. exec_block f C bb u = OK p ==>
          exec_block f C bb (u with vs_gas_readings := rs) =
            OK (p with vs_gas_readings := DROP n rs) /\
          p.vs_gas_readings = DROP n u.vs_gas_readings` by
        (rpt strip_tac >> fs[Abbr `n`] >> metis_tac[causal_block_ok]) >>
      `!p. exec_block f C bb (u with vs_gas_readings := rs) = OK p ==>
          exec_block f C bb u = OK (p with vs_gas_readings := DROP n u.vs_gas_readings)` by
        (rpt strip_tac >>
         mp_tac (Q.INST [`s` |-> `u with vs_gas_readings := rs`,
           `rs` |-> `u.vs_gas_readings`, `f` |-> `f`, `bb` |-> `bb`,
           `C` |-> `C`, `post` |-> `p`] causal_block_ok) >>
         simp[Abbr `n`] >> metis_tac[]) >>
      simp[] >>
      Cases_on `exec_block f C bb u` >> simp[]
      >- (qpat_x_assum `!p. OK v = OK p ==> _` (qspec_then `v` mp_tac) >>
          simp[] >> strip_tac >> simp[] >> Cases_on `v.vs_halted` >> simp[] >>
          qpat_assum `!f' bb' sp' p. _` (qspecl_then [`f`,`bb`,`sp`,`v`] mp_tac) >>
          impl_tac >- simp[] >>
          disch_then (qspecl_then [`k-n`,`DROP n rs`] mp_tac) >>
          fs[] >> metis_tac[]) >>
      Cases_on `exec_block f C bb (u with vs_gas_readings := rs)` >> fs[] >> metis_tac[])
  >> Cases_on `eval_phis (s with vs_gas_readings := rs) bb.bb_instructions` >> simp[]
QED
Finalise gas_events_prefix_causal

Theorem gas_prefix_take_cong[local]:
  TAKE k xs = TAKE k ys ==> gas_prefix k xs = gas_prefix k ys
Proof
  qid_spec_tac `ys` >> qid_spec_tac `xs` >> Induct_on `k` >> simp[] >>
  Cases_on `xs` >> Cases_on `ys` >> simp[gas_prefix_suc] >> metis_tac[]
QED

Theorem gas_events_readings_causal:
  TAKE k rs1 = TAKE k rs2 ==>
  !fuel. TAKE (SUC k) (gas_events_blocks fuel C fn (s with vs_gas_readings := rs1)) =
         TAKE (SUC k) (gas_events_blocks fuel C fn (s with vs_gas_readings := rs2))
Proof
  strip_tac >> gen_tac >>
  mp_tac (Q.SPECL [`fuel`,`C`,`fn`,`s with vs_gas_readings := rs2`,
                   `k`,`rs1`] (cj 3 gas_events_prefix_causal)) >>
  simp[] >> metis_tac[gas_prefix_take_cong]
QED
