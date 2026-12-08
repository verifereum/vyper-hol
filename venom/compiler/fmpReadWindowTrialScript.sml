Theory fmpReadWindowTrial
Ancestors
  dftFmpReclaimWindowTrial fmpStageRel fmpStageControl fmpStepReclaim fmpLowerDefs
  fmpStageControlWalk fmpLowerIndexedProps fmpStageFmpStepsLive fmpLowerProps fmpStepLayout
  decodeAbortDefs o1PassContract venomInst venomExecProofs venomFnScheduleRunner
  fmpWfDefs fmpReclaimDefs fmpStepSupply irSupply finite_map arithmetic pair list rich_list relation

Triviality fmp_lower_inst_old_output:
  fmp_lower_inst infos ctx runner s inst = SOME (out,s') /\
  MEM v s.irs_used_vars /\ v <> runner /\ MEM i out /\ MEM v i.inst_outputs ==>
  MEM v inst.inst_outputs
Proof
  Cases_on `inst.inst_opcode = DALLOCA`
  >- (rpt strip_tac >>
      gvs[fmp_lower_inst_def, fmp_lower_inst_shape_def, AllCaseEqs()] >>
      rpt (drule (cj 1 fresh_ir_var_contract) >> strip_tac >>
           dxrule (cj 2 fresh_ir_var_contract) >> strip_tac) >>
      gvs[mk_inst_def] >> metis_tac[]) >>
  rpt strip_tac >>
  gvs[fmp_lower_inst_def, fmp_lower_inst_shape_def, AllCaseEqs(),
      is_raw_fmp_opcode_def] >>
  Cases_on `info.fi_publishes_fmp` >> gvs[MEM_APPEND]
QED

Triviality fmp_restore_old_output:
  !bases s prefix s'.
  fmp_emit_restores runner s bases = (prefix,s') /\ v <> runner ==>
  !i. MEM i prefix ==> ~MEM v i.inst_outputs
Proof
  Induct >> simp[fmp_emit_restores_def, AllCaseEqs(), mk_inst_def] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Triviality fmp_stage_position_strict:
  i < j ==> fmp_stage_tidx plan root lbl xs i < fmp_stage_tidx plan root lbl xs j
Proof
  qid_spec_tac `i` >> Induct_on `j` >- simp[] >>
  `!n. fmp_stage_tidx plan root lbl xs n < fmp_stage_tidx plan root lbl xs (SUC n)` by
    (gen_tac >> simp[fmp_stage_tidx_def, GENLIST, SUM_SNOC] >>
     Cases_on `root` >- (rw[] >> decide_tac) >>
     rename1 `SOME entry` >> PairCases_on `entry` >>
     rw[] >> decide_tac) >>
  rpt strip_tac >> Cases_on `i = j` >- metis_tac[] >>
  `i < j` by decide_tac >> metis_tac[LESS_TRANS]
QED

Triviality fmp_stage_nonparam_past_root:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fmp_stage_root infos ctx fn = SOME (lbl,rp) /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  i < LENGTH bb.bb_instructions /\
  ~MEM (EL i bb.bb_instructions).inst_opcode [PARAM; RETPC_PARAM] ==>
  rp <= i
Proof
  simp[fmp_stage_root_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  drule split_fmp_entry_reconstruct >> strip_tac >>
  drule split_fmp_entry_users >> strip_tac >>
  Cases_on `retpc` >>
  (gvs[lookup_block_def, FIND_thm, callLayoutDefsTheory.OPTION_TO_LIST_def] >>
   imp_res_tac split_fmp_entry_retpc_opcode >>
   spose_not_then assume_tac >>
   Cases_on `i < LENGTH users`
   >- (gvs[EL_APPEND1, EVERY_EL] >>
       qpat_x_assum `!n. n < LENGTH users ==> _` drule >> simp[]) >>
   gvs[EL_APPEND_EQN] >>
   `i = LENGTH users` by decide_tac >> gvs[] >>
   gvs[fmp_stage_lowered_def, fmp_lower_function_with_info_def,
       fmp_make_root_layout_def, AllCaseEqs()])
QED

Triviality fmp_stage_width:
  (!rl rp. root = SOME (rl,rp) /\ lbl = rl ==> rp <= i) ==>
  fmp_stage_tidx plan root lbl xs (SUC i) =
  fmp_stage_tidx plan root lbl xs i +
    (if (lbl,i) IN FDOM plan then 1 else 0) +
    (if (EL i xs).inst_opcode = DALLOCA then 4 else 1)
Proof
  Cases_on `root` >- simp[fmp_stage_tidx_def, GENLIST, SUM_SNOC] >>
  rename1 `SOME entry` >> PairCases_on `entry` >>
  simp[fmp_stage_tidx_def, GENLIST, SUM_SNOC] >> rw[] >> decide_tac
QED

Triviality fmp_stage_point_old_output:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fn.fn_fmp_signature = NONE /\
  (?info. FLOOKUP infos fn.fn_name = SOME info /\
          (info.fi_needs_fmp \/ info.fi_publishes_fmp)) /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ lookup_block lbl fn'.fn_blocks = SOME bb' /\
  pos = fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
            lbl bb.bb_instructions /\
  i < LENGTH bb.bb_instructions /\
  (!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\ lbl = rl ==> rp <= i) /\
  MEM v (fn_ir_vars fn) /\ pos i <= p /\ p < pos (SUC i) /\ p < LENGTH bb'.bb_instructions /\
  MEM v (EL p bb'.bb_instructions).inst_outputs ==>
  MEM v (EL i bb.bb_instructions).inst_outputs
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by metis_tac[lookup_block_MEM, lookup_block_label] >>
  `i <= LENGTH bb.bb_instructions` by decide_tac >>
  mp_tac (Q.INST [`idx` |-> `i`] fmp_stage_tidx_code) >>
  impl_tac >- metis_tac[] >>
  disch_then (qx_choose_then `target` strip_assume_tac) >>
  `bb' = target` by metis_tac[optionTheory.SOME_11] >>
  `fmp_lower_indexed infos ctx runner lbl i sp restores
      (EL i bb.bb_instructions :: DROP (SUC i) bb.bb_instructions) = SOME (code,leftover,sp')` by
    metis_tac[DROP_CONS_EL] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fmp_lower_indexed_cons]) >>
  `!j b. MEM ((lbl,j),b) restores <=>
       i <= j /\ FLOOKUP (fmp_stage_plan infos ctx fn) (lbl,j) = SOME b` by metis_tac[] >>
  `LENGTH prefix = if (lbl,i) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0` by
    (drule_all fmp_control_select_plan >> strip_tac >> metis_tac[fmp_control_emit_length]) >>
  drule fmp_control_inst_length >> strip_tac >>
  `pos (SUC i) = pos i + LENGTH prefix + LENGTH head` by
    (mp_tac (Q.INST [`plan` |-> `fmp_stage_plan infos ctx fn`,
      `root` |-> `fmp_stage_root infos ctx fn`, `xs` |-> `bb.bb_instructions`]
      fmp_stage_width) >> asm_rewrite_tac[]) >>
  `p - pos i < LENGTH prefix + LENGTH head` by decide_tac >>
  `EL (p - pos i) code = EL p bb'.bb_instructions` by
    (`p - pos i + pos i = p` by decide_tac >>
     `DROP (pos i) bb'.bb_instructions = code` by metis_tac[] >>
     metis_tac[listTheory.EL_DROP]) >>
  `MEM (EL p bb'.bb_instructions) (prefix ++ head)` by
    (`p - pos i < LENGTH (prefix ++ head)` by
     (PURE_REWRITE_TAC [LENGTH_APPEND] >> first_assum ACCEPT_TAC) >>
     `code = (prefix ++ head) ++ tail` by metis_tac[APPEND_ASSOC] >>
     `EL (p - pos i) (prefix ++ head) = EL p bb'.bb_instructions` by metis_tac[EL_APPEND1] >>
     metis_tac[EL_MEM]) >>
  `v <> runner` by metis_tac[fmp_stage_runner_fresh] >>
  `MEM v sp.irs_used_vars` by fs[list_subset_def, EVERY_MEM] >>
  `MEM v s0.irs_used_vars` by metis_tac[fmp_control_emit_vars_mono] >>
  fs[MEM_APPEND] >> metis_tac[fmp_restore_old_output, fmp_lower_inst_old_output]
QED

Triviality increasing_positions_cover:
  (!i j. i < j ==> (pos i:num) < pos j) ==>
  !hi lo p. pos lo <= p /\ p < pos hi ==>
  ?i. lo <= i /\ i < hi /\ pos i <= p /\ p < pos (SUC i)
Proof
  strip_tac >> Induct
  >- (rpt strip_tac >> Cases_on `lo = 0` >- (gvs[] >> decide_tac) >>
      `0 < lo` by decide_tac >> `pos 0 < pos lo` by metis_tac[] >> `F` by decide_tac >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  Cases_on `p < pos hi`
  >- (first_x_assum (qspecl_then [`lo`, `p`] mp_tac) >> simp[] >>
      metis_tac[DECIDE ``!i h:num. i < h ==> i < SUC h``]) >>
  `lo <= hi` by
    (CCONTR_TAC >> `hi < lo` by decide_tac >>
     Cases_on `lo = SUC hi` >- (gvs[] >> decide_tac) >>
     `SUC hi < lo` by decide_tac >>
     `pos (SUC hi) < pos lo` by metis_tac[] >> decide_tac) >>
  qexists_tac `hi` >> simp[]
QED

Triviality fmp_stage_no_write_interval:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fn.fn_fmp_signature = NONE /\
  (?info. FLOOKUP infos fn.fn_name = SOME info /\
          (info.fi_needs_fmp \/ info.fi_publishes_fmp)) /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ lookup_block lbl fn'.fn_blocks = SOME bb' /\
  pos = fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
            lbl bb.bb_instructions /\
  hi <= LENGTH bb.bb_instructions /\
  (!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\ lbl = rl ==> rp <= lo) /\
  MEM v (fn_ir_vars fn) /\ ~writes_between bb.bb_instructions v lo hi ==>
  ~writes_between bb'.bb_instructions v (pos lo) (pos hi)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!i j. i < j ==> pos i < pos j` by metis_tac[fmp_stage_position_strict] >>
  PURE_REWRITE_TAC [writes_between_def] >> strip_tac >>
  rename1 `pos lo <= p` >> drule_all increasing_positions_cover >> strip_tac >>
  `i < LENGTH bb.bb_instructions` by decide_tac >>
  `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\ lbl = rl ==> rp <= i` by
    metis_tac[LESS_EQ_TRANS] >>
  drule_all fmp_stage_point_old_output >> strip_tac >>
  qpat_x_assum `~writes_between bb.bb_instructions v lo hi` mp_tac >>
  PURE_REWRITE_TAC [writes_between_def, NOT_CLAUSES] >>
  metis_tac[]
QED

Triviality map_pure_dda_step:
  (!i j. i < j ==> pos i < pos j) /\
  (!i. ready i ==> pos i < LENGTH ys /\ EL (pos i) ys = EL i xs) /\
  (!i. i < LENGTH xs /\ pure_decode_opcode (EL i xs).inst_opcode ==> ready i) /\
  (!i v. ready i /\ MEM (Var v) (EL i xs).inst_operands ==> MEM v protected) /\
  (!d p v. ready d /\ ready p /\ d < p /\ MEM v protected /\
           ~writes_between xs v (SUC d) p ==>
           ~writes_between ys v (SUC (pos d)) (pos p)) /\
  pure_dda_step xs p d /\ ready p ==>
  pure_dda_step ys (pos p) (pos d) /\ ready d
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `pure_dda_step xs p d` (strip_assume_tac o REWRITE_RULE [pure_dda_step_def]) >>
  `d < LENGTH xs` by decide_tac >> `ready d` by metis_tac[] >>
  conj_tac >- (PURE_REWRITE_TAC [pure_dda_step_def] >> metis_tac[]) >>
  first_assum ACCEPT_TAC
QED

Triviality map_pure_dda_path:
  (!p d. pure_dda_step xs p d /\ ready p ==>
         pure_dda_step ys (pos p) (pos d) /\ ready d) ==>
  !p d. RTC (pure_dda_step xs) p d ==> ready p ==>
    RTC (pure_dda_step ys) (pos p) (pos d) /\ ready d
Proof
  strip_tac >> ho_match_mp_tac RTC_INDUCT >> simp[] >>
  metis_tac[RTC_TRANS, RTC_SINGLE]
QED

Triviality map_window_anchors:
  !xs k p v. anchored_before xs k p v ==>
    (!i j. i < j ==> pos i < pos j) /\
    (!i. ready i ==> i < LENGTH xs /\ pos i < LENGTH ys /\ EL (pos i) ys = EL i xs) /\
    (!i. i < LENGTH xs /\
          (pure_decode_opcode (EL i xs).inst_opcode \/ (EL i xs).inst_opcode = ASSERT) ==>
          ready i) /\
    (!i v. ready i /\ MEM (Var v) (EL i xs).inst_operands ==> MEM v protected) /\
    (!d p v. ready d /\ ready p /\ d < p /\ MEM v protected /\
             ~writes_between xs v (SUC d) p ==>
             ~writes_between ys v (SUC (pos d)) (pos p)) /\
    (!u p v. ready u /\ ready p /\ MEM v protected /\
             ~writes_between xs v (MIN u p) (MAX u p) ==>
             ~writes_between ys v (MIN (pos u) (pos p)) (MAX (pos u) (pos p))) /\
    ready k /\ ready p /\ MEM v protected ==>
    anchored_before ys (pos k) (pos p) v
Proof
  ho_match_mp_tac anchored_before_ind >> rpt conj_tac
  >- (rpt gen_tac >>
      disch_then (map_every assume_tac o CONJUNCTS) >>
      disch_then (map_every assume_tac o CONJUNCTS) >>
      `k < LENGTH xs /\ j < LENGTH xs` by metis_tac[LESS_EQ_LESS_TRANS] >>
      `ready j` by metis_tac[] >>
      `!p d. pure_dda_step xs p d /\ ready p ==>
             pure_dda_step ys (pos p) (pos d) /\ ready d` by
        (rpt gen_tac >> strip_tac >> irule map_pure_dda_step >>
         asm_rewrite_tac[] >> qexistsl_tac [`protected`, `xs`] >> metis_tac[]) >>
      drule_all map_pure_dda_path >> strip_tac >>
      irule (CONJUNCT1 anchored_before_rules) >>
      qexistsl_tac [`pos j`, `pos u`] >>
      metis_tac[LESS_OR_EQ]) >>
  rpt strip_tac >> rename1 `d < MIN k p` >>
  `d < k /\ d < p` by (fs[MIN_DEF, AllCaseEqs()] >> decide_tac) >>
  `d < LENGTH xs` by metis_tac[LESS_TRANS] >>
  `ready d` by metis_tac[] >>
  `pos d < MIN (pos k) (pos p)` by (fs[MIN_DEF, AllCaseEqs()] >> metis_tac[]) >>
  irule (CONJUNCT2 anchored_before_rules) >> qexists_tac `pos d` >>
  metis_tac[]
QED

Triviality fmp_window_opcode:
  pure_decode_opcode inst.inst_opcode \/ MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT] ==>
  ~MEM inst.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM; PARAM] /\
  ~fmp_is_reclaim_point infos inst
Proof
  simp[pure_decode_opcode_def, operand_only_opcode_def] >> strip_tac >>
  simp[] >> strip_tac >> drule fmp_reclaim_point_opcodes >> simp[]
QED

Triviality fmp_ready_position:
  fmp_stage_lowered infos ctx runner fn fn' /\ pre_fmp_ops fn /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ lookup_block lbl fn'.fn_blocks = SOME bb' /\
  pos = fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
            lbl bb.bb_instructions /\
  i < LENGTH bb.bb_instructions /\
  (pure_decode_opcode (EL i bb.bb_instructions).inst_opcode \/
   MEM (EL i bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) ==>
  pos i < LENGTH bb'.bb_instructions /\ EL (pos i) bb'.bb_instructions = EL i bb.bb_instructions /\
  pos (SUC i) = SUC (pos i) /\
  (!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\ lbl = rl ==> rp <= i)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule fmp_window_opcode >> disch_then (qspec_then `infos` strip_assume_tac) >>
  `(lbl,i) NOTIN FDOM (fmp_stage_plan infos ctx fn)` by
    metis_tac[fmp_stage_plan_point] >>
  `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\ lbl = rl ==> rp <= i` by
    (rpt strip_tac >>
     mp_tac (INST [``lbl:string`` |-> ``rl:string``] fmp_stage_nonparam_past_root) >>
     fs[]) >>
  `pre_fmp_opcode (EL i bb.bb_instructions).inst_opcode` by
    gvs[pre_fmp_opcode_def, pure_decode_opcode_def, operand_only_opcode_def] >>
  `?target. lookup_block lbl fn'.fn_blocks = SOME target /\
            pos i < LENGTH target.bb_instructions /\
            EL (pos i) target.bb_instructions = EL i bb.bb_instructions` by
    (mp_tac (Q.INST [`idx` |-> `i`, `inst` |-> `EL i bb.bb_instructions`]
              fmp_stage_kept_inst) >>
     fs[] >> metis_tac[]) >>
  `target = bb'` by metis_tac[optionTheory.SOME_11] >>
  gvs[] >>
  mp_tac (Q.INST [`plan` |-> `fmp_stage_plan infos ctx fn`,
    `root` |-> `fmp_stage_root infos ctx fn`, `xs` |-> `bb.bb_instructions`]
    fmp_stage_width) >>
  fs[]
QED

Triviality fmp_stage_anchor_map:
  fmp_stage_lowered infos ctx runner fn fn' /\ pre_fmp_ops fn /\
  fn.fn_fmp_signature = NONE /\
  (?info. FLOOKUP infos fn.fn_name = SOME info /\
          (info.fi_needs_fmp \/ info.fi_publishes_fmp)) /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ lookup_block lbl fn'.fn_blocks = SOME bb' /\
  pos = fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
            lbl bb.bb_instructions /\
  (!i. ready i <=> i < LENGTH bb.bb_instructions /\
      (pure_decode_opcode (EL i bb.bb_instructions).inst_opcode \/
       MEM (EL i bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT])) ==>
  !k p v. ready k /\ ready p /\ MEM (Var v) (EL p bb.bb_instructions).inst_operands /\
          anchored_before bb.bb_instructions k p v ==>
          anchored_before bb'.bb_instructions (pos k) (pos p) v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!i j. i < j ==> pos i < pos j` by metis_tac[fmp_stage_position_strict] >>
  `!i. ready i ==> i < LENGTH bb.bb_instructions /\
      pos i < LENGTH bb'.bb_instructions /\
      EL (pos i) bb'.bb_instructions = EL i bb.bb_instructions /\
      pos (SUC i) = SUC (pos i) /\
      (!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\ lbl = rl ==> rp <= i)` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!i. ready i <=> _` (qspec_then `i` mp_tac) >>
     asm_rewrite_tac[] >> strip_tac >>
     mp_tac fmp_ready_position >> asm_rewrite_tac[] >> metis_tac[]) >>
  `!i. i < LENGTH bb.bb_instructions /\
        (pure_decode_opcode (EL i bb.bb_instructions).inst_opcode \/
         (EL i bb.bb_instructions).inst_opcode = ASSERT) ==> ready i` by
    (simp[] >> metis_tac[]) >>
  `!i v. ready i /\ MEM (Var v) (EL i bb.bb_instructions).inst_operands ==>
         MEM v (fn_ir_vars fn)` by
    (rpt strip_tac >>
     simp[fn_ir_vars_member] >> qexistsl_tac [`bb`, `EL i bb.bb_instructions`] >>
     simp[operand_var_in_inst_uses] >> metis_tac[lookup_block_MEM, EL_MEM]) >>
  `!lo hi v. ready lo /\ ready hi /\ MEM v (fn_ir_vars fn) /\
             ~writes_between bb.bb_instructions v lo hi ==>
             ~writes_between bb'.bb_instructions v (pos lo) (pos hi)` by
    (rpt gen_tac >> strip_tac >>
     mp_tac (Q.INST [`lo` |-> `lo`, `hi` |-> `hi`, `v` |-> `v`]
       fmp_stage_no_write_interval) >>
     asm_rewrite_tac[] >> metis_tac[LESS_IMP_LESS_OR_EQ]) >>
  `!d p v. ready d /\ ready p /\ d < p /\ MEM v (fn_ir_vars fn) /\
           ~writes_between bb.bb_instructions v (SUC d) p ==>
           ~writes_between bb'.bb_instructions v (SUC (pos d)) (pos p)` by
    (rpt gen_tac >> strip_tac >>
     mp_tac (Q.INST [`lo` |-> `SUC d`, `hi` |-> `p`, `v` |-> `v`]
       fmp_stage_no_write_interval) >>
     asm_rewrite_tac[] >> metis_tac[LESS_IMP_LESS_OR_EQ, LESS_EQ_TRANS, LESS_EQ_SUC_REFL]) >>
  `!u p v. ready u /\ ready p /\ MEM v (fn_ir_vars fn) /\
           ~writes_between bb.bb_instructions v (MIN u p) (MAX u p) ==>
           ~writes_between bb'.bb_instructions v (MIN (pos u) (pos p)) (MAX (pos u) (pos p))` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `~writes_between _ _ (MIN _ _) (MAX _ _)` mp_tac >>
     simp[MIN_DEF, MAX_DEF] >>
     Cases_on `u < p` >> Cases_on `p < u` >>
     asm_rewrite_tac[] >> metis_tac[LESS_OR_EQ, NOT_LESS]) >>
  rpt gen_tac >> strip_tac >>
  `MEM v (fn_ir_vars fn)` by metis_tac[] >>
  mp_tac (Q.INST [`protected` |-> `fn_ir_vars fn`, `ys` |-> `bb'.bb_instructions`]
    (Q.SPECL [`bb.bb_instructions`, `k`, `p`, `v`] map_window_anchors)) >>
  asm_rewrite_tac[] >> metis_tac[]
QED

Theorem fmp_lower_blocks_read_window_anchored:
  fmp_stage_lowered infos ctx runner fn fn' /\
  o1_fn_shape ctx fn /\ pre_fmp_ops fn /\
  fn.fn_fmp_signature = NONE /\
  (?info. FLOOKUP infos fn.fn_name = SOME info /\
          (info.fi_needs_fmp \/ info.fi_publishes_fmp)) /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  read_window_anchored bb.bb_instructions k m ==>
  ?bb'. lookup_block lbl fn'.fn_blocks = SOME bb' /\
    read_window_anchored bb'.bb_instructions
      (fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
        lbl bb.bb_instructions k)
      (fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
        lbl bb.bb_instructions m)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `read_window_anchored _ _ _`
    (strip_assume_tac o REWRITE_RULE [read_window_anchored_def]) >>
  qabbrev_tac `pos = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
    (fmp_stage_root infos ctx fn) lbl bb.bb_instructions` >>
  qabbrev_tac `ready = \i. i < LENGTH bb.bb_instructions /\
      (pure_decode_opcode (EL i bb.bb_instructions).inst_opcode \/
       MEM (EL i bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT])` >>
  `!i. k <= i /\ i <= m ==> ready i` by
    (rpt gen_tac >> strip_tac >>
     simp[Abbr `ready`] >>
     Cases_on `i = k` >> fs[] >>
     `k < i /\ i < LENGTH bb.bb_instructions` by decide_tac >> metis_tac[]) >>
  `(lbl,k) NOTIN FDOM (fmp_stage_plan infos ctx fn)` by
    (Cases_on `analyze_fmp_reclaims infos ctx fn` >> gvs[fmp_stage_plan_def] >>
     metis_tac[read_window_has_no_fmp_reclaim, FLOOKUP_DEF, optionTheory.NOT_SOME_NONE,
               LESS_EQ_REFL, LESS_IMP_LESS_OR_EQ]) >>
  `?bb'. lookup_block lbl fn'.fn_blocks = SOME bb'` by
    (mp_tac (Q.INST [`idx` |-> `k`, `inst` |-> `EL k bb.bb_instructions`]
              fmp_stage_kept_inst) >>
     `k < LENGTH bb.bb_instructions` by decide_tac >>
     asm_rewrite_tac[] >> fs[pre_fmp_opcode_def] >> metis_tac[]) >>
  `!i. ready i ==>
       pos i < LENGTH bb'.bb_instructions /\
       EL (pos i) bb'.bb_instructions = EL i bb.bb_instructions /\
       pos (SUC i) = SUC (pos i)` by
    (rpt gen_tac >> strip_tac >>
     mp_tac fmp_ready_position >>
     `i < LENGTH bb.bb_instructions /\
        (pure_decode_opcode (EL i bb.bb_instructions).inst_opcode \/
         MEM (EL i bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT])` by
       fs[Abbr `ready`] >>
     fs[Abbr `pos`]) >>
  `!i. k <= i /\ i <= m ==> pos i = pos k + (i - k)` by
    (Induct >- simp[] >> rpt strip_tac >>
     Cases_on `SUC i = k` >- gvs[] >>
     `k <= i /\ i <= m` by decide_tac >>
     `ready i` by metis_tac[] >>
     `pos (SUC i) = SUC (pos i) /\ pos i = pos k + (i - k)` by metis_tac[] >>
     decide_tac) >>
  `k <= m` by decide_tac >>
  `ready k /\ ready m` by metis_tac[LESS_EQ_REFL] >>
  qexists_tac `bb'` >> asm_rewrite_tac[] >>
  rewrite_tac[read_window_anchored_def] >>
  `pos k < pos m` by metis_tac[fmp_stage_position_strict, markerTheory.Abbrev_def] >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- metis_tac[]
  >- metis_tac[]
  >- metis_tac[] >>
  gen_tac >> strip_tac >>
  rename1 `pos k < p` >>
  qabbrev_tac `q = k + (p - pos k)` >>
  `pos m = pos k + (m - k)` by metis_tac[LESS_EQ_REFL] >>
  `k < q /\ q <= m` by
    (qpat_assum `Abbrev (q = _)` (mp_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     decide_tac) >>
  `pos q = p` by
    (`k <= q` by decide_tac >> `pos q = pos k + (q - k)` by metis_tac[] >>
     qpat_assum `Abbrev (q = _)` (mp_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     decide_tac) >>
  `ready q /\ EL p bb'.bb_instructions = EL q bb.bb_instructions` by
    metis_tac[LESS_IMP_LESS_OR_EQ] >>
  qpat_x_assum `!i. k < i /\ i <= m ==> _` (qspec_then `q` mp_tac) >>
  asm_rewrite_tac[] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac >- metis_tac[] >>
  rpt strip_tac >>
  qpat_x_assum `!v. MEM (Var v) (EL q _).inst_operands ==> _` (qspec_then `v` mp_tac) >>
  impl_tac >- metis_tac[] >>
  disch_then (DISJ_CASES_THEN strip_assume_tac)
  >- (disj1_tac >> qexists_tac `pos i` >>
      `i <= m` by decide_tac >>
      `!a b. a < b ==> pos a < pos b` by
        metis_tac[fmp_stage_position_strict, markerTheory.Abbrev_def] >>
      metis_tac[LESS_OR_EQ]) >>
  disj2_tac >>
  `pos = fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
            lbl bb.bb_instructions` by fs[markerTheory.Abbrev_def] >>
  `!i. ready i <=> i < LENGTH bb.bb_instructions /\
      (pure_decode_opcode (EL i bb.bb_instructions).inst_opcode \/
       MEM (EL i bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT])` by
    simp[Abbr `ready`] >>
  mp_tac fmp_stage_anchor_map >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`k`, `q`, `v`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `pos q = p` (fn th => PURE_REWRITE_TAC [th]) >> disch_then ACCEPT_TAC
QED
