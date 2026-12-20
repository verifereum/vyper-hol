Theory cfgNormCursorDecodeRead
Ancestors
  o1ContractCfgNormJointCursors o1ContractCfgNormCursors
  cfgNormReadWindow readWindowTransport cfgNormSupplySim cfgNormDefs decodeAbortDefs frameJointTransition
  venomExecProofs venomInst venomWf stateEquivProofs list rich_list pair

Theorem cfg_norm_cursors_decode_read[local]:
  !C rounds cells. cfg_norm_cursors C rounds cells ==>
    !s fn meta inst a pending.
      HD rounds = (s,fn,meta) /\ HD cells = ((inst,a),pending) /\
      decode_read_at fn inst a ==>
      ?t fn' v. LAST rounds = (t,fn',NONE) /\ LAST cells = ((inst,v),NONE) /\
                decode_read_at fn' inst v
Proof
  ho_match_mp_tac cfg_norm_cursors_strongind >> rpt conj_tac
  >- simp[]
  >- (rpt gen_tac >> strip_tac >> simp[] >> rpt strip_tac >> gvs[] >>
      qmatch_asmsub_abbrev_tac `decode_read_at fn inst a` >>
      qabbrev_tac `next = EL v.vs_inst_idx
        (supply_block_image pred target split repls bb).bb_instructions` >>
      drule cfg_norm_cursors_head >> strip_tac >>
      `wf_function fn /\ wf_function next_fn` by fs[supply_norm_inv_def] >>
      `lookup_block a.vs_current_bb fn.fn_blocks = SOME bb` by
        (qpat_assum `a.vs_current_bb = bb.bb_label` SUBST1_TAC >>
         irule wf_lookup_block >> simp[]) >>
      `lookup_block v.vs_current_bb next_fn.fn_blocks =
        SOME (supply_block_image pred target split repls bb)` by
        (`v.vs_current_bb = (supply_block_image pred target split repls bb).bb_label` by simp[] >>
         qpat_assum `v.vs_current_bb = (supply_block_image _ _ _ _ _).bb_label` SUBST1_TAC >>
         irule wf_lookup_block >> simp[]) >>
      drule_all cfg_norm_image_decode_read >> strip_tac >>
      `next = inst` by
        (qpat_assum `decode_read_at next_fn inst v` mp_tac >>
         qpat_assum `lookup_block v.vs_current_bb next_fn.fn_blocks = SOME _`
           (fn th => simp[NoAsms, decode_read_at_def, th, get_instruction_def, Abbr `next`]) >>
         metis_tac[]) >>
      gvs[] >> metis_tac[])
  >> rpt gen_tac >> strip_tac >> simp[] >> rpt strip_tac >> gvs[] >>
  metis_tac[decode_read_at_opcode, read_window_opcode, MEM]
QED

Theorem cfg_norm_joint_cursor_decode_read:
  cfg_norm_joint_cursors C8 C9 cur
    (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 h8)
    (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 h9) /\
  decode_read_at fn8 inst8 s8 ==>
  inst9 = inst8 /\ decode_read_at fn9 inst9 s9
Proof
  PairCases_on `cur` >> simp[cfg_norm_joint_cursors_def] >> strip_tac >>
  qpat_assum `EVERY _ cur0` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  disch_then drule >> simp[] >> strip_tac >>
  drule cfg_norm_cursors_decode_read >> disch_then drule_all >>
  simp[]
QED

Triviality cfg_norm_image_decode_read_back:
  MEM bb fn.fn_blocks /\
  lookup_block a.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block v.vs_current_bb fn'.fn_blocks =
    SOME (supply_block_image pred target split repls bb) /\
  a.vs_inst_idx = v.vs_inst_idx /\ supply_state_agree fn a v /\
  decode_read_at fn' inst v ==> decode_read_at fn inst a
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qmatch_asmsub_abbrev_tac `lookup_block v.vs_current_bb fn'.fn_blocks = SOME bb'` >>
  `get_instruction bb' v.vs_inst_idx = SOME inst` by
    (qpat_assum `decode_read_at fn' inst v` mp_tac >>
     qpat_assum `lookup_block v.vs_current_bb fn'.fn_blocks = SOME bb'`
       (fn th => simp[NoAsms, decode_read_at_def, th])) >>
  drule_all (Q.INST [`s` |-> `v`, `fn` |-> `fn'`, `bb` |-> `bb'`]
    decode_read_at_window) >>
  disch_then (fn th => qpat_assum `decode_read_at fn' inst v`
    (CONJUNCTS_THEN2 ASSUME_TAC (qx_choosel_then [`m`,`u`,`out`]
      (map_every assume_tac o CONJUNCTS)) o REWRITE_RULE [th])) >>
  `LENGTH bb'.bb_instructions = LENGTH bb.bb_instructions` by simp[Abbr `bb'`] >>
  `!i. i < LENGTH bb'.bb_instructions /\
    (pure_decode_opcode (EL i bb'.bb_instructions).inst_opcode \/
     MEM (EL i bb'.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) ==>
    EL i bb.bb_instructions = EL i bb'.bb_instructions` by
    (gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     `i < LENGTH bb.bb_instructions` by simp[] >>
     `(EL i bb'.bb_instructions).inst_opcode = (EL i bb.bb_instructions).inst_opcode` by
       simp[Abbr `bb'`, supply_block_image_index] >>
     drule read_window_opcode >> strip_tac >>
     `~is_terminator (EL i bb.bb_instructions).inst_opcode /\
      (EL i bb.bb_instructions).inst_opcode <> PHI` by metis_tac[] >>
     simp[Abbr `bb'`, supply_block_image_body_index]) >>
  `read_window_anchored bb.bb_instructions v.vs_inst_idx m` by
    (irule read_window_anchored_same_length >> qexists_tac `bb'.bb_instructions` >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
       simp[Abbr `bb'`, supply_block_image_index])) >>
  `v.vs_inst_idx < m /\ m < LENGTH bb'.bb_instructions` by
    fs[read_window_anchored_def] >>
  `!j. j <= m - v.vs_inst_idx ==>
    EL (v.vs_inst_idx + j) bb.bb_instructions =
    EL (v.vs_inst_idx + j) bb'.bb_instructions` by
    (rpt strip_tac >>
     first_x_assum irule >>
     mp_tac (Q.INST [`xs` |-> `bb'.bb_instructions`, `k` |-> `v.vs_inst_idx`,
       `m` |-> `m`, `i` |-> `v.vs_inst_idx + j`] read_window_opcodes) >>
     impl_tac >- (rpt (conj_tac >- first_assum ACCEPT_TAC) >> decide_tac) >>
     simp[]) >>
  `v.vs_inst_idx < LENGTH bb'.bb_instructions /\
    v.vs_inst_idx < LENGTH bb.bb_instructions` by decide_tac >>
  `EL v.vs_inst_idx bb.bb_instructions = inst` by
    (first_x_assum (qspec_then `0` mp_tac) >> fs[get_instruction_def]) >>
  `get_instruction bb a.vs_inst_idx = SOME inst` by simp[get_instruction_def] >>
  `TAKE (m - v.vs_inst_idx) (DROP (SUC v.vs_inst_idx) bb.bb_instructions) =
   TAKE (m - v.vs_inst_idx) (DROP (SUC v.vs_inst_idx) bb'.bb_instructions)` by
    (irule read_window_slice >> simp[] >> decide_tac) >>
  mp_tac (Q.INST [`s` |-> `v`, `t` |-> `a`, `s'` |-> `u`,
     `inst` |-> `inst`, `out` |-> `out`,
     `mask` |-> `COMPL (set (irSupply$fn_ir_vars fn))`,
     `code` |-> `TAKE (m - v.vs_inst_idx) (DROP (SUC v.vs_inst_idx) bb.bb_instructions)`]
    decode_read_prefix_at_transport_same_window) >>
  impl_tac
  >- (rpt (conj_tac >- first_assum ACCEPT_TAC) >>
      conj_tac
      >- metis_tac[supply_state_agree_execution_equiv, stateEquivProofsTheory.execution_equiv_sym] >>
      rpt (conj_tac >- first_assum ACCEPT_TAC) >>
      conj_tac
      >- (simp[] >> rpt strip_tac >> irule supply_operand_in_fn >>
          qexistsl [`bb`,`inst`] >> simp[] >> metis_tac[EL_MEM]) >>
      conj_tac
      >- (simp[] >> rpt strip_tac >> irule supply_operand_in_fn >>
          qexistsl [`bb`,`i`] >> simp[] >> metis_tac[MEM_TAKE, MEM_DROP_IMP]) >>
      asm_rewrite_tac[]) >>
  disch_then (qx_choose_then `a'` strip_assume_tac) >>
  mp_tac (Q.INST [`s` |-> `a`, `fn` |-> `fn`, `bb` |-> `bb`, `inst` |-> `inst`]
    decode_read_at_window) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (MATCH_MP_TAC o #2 o EQ_IMP_RULE) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl [`m`,`a'`,`out`] >> simp[] >>
  qpat_assum `TAKE _ (DROP _ bb.bb_instructions) = _` (fn slice =>
    qpat_assum `a.vs_inst_idx = v.vs_inst_idx` (fn index =>
      qpat_assum `!v'. pure_decode_run _ (update_var out v' a' with vs_inst_idx := _)`
        (ACCEPT_TAC o PURE_REWRITE_RULE [slice, index])))
QED

Triviality cfg_norm_cursors_decode_read_back:
  !C rounds cells. cfg_norm_cursors C rounds cells ==>
    !t fn' inst v.
      LAST rounds = (t,fn',NONE) /\ LAST cells = ((inst,v),NONE) /\
      decode_read_at fn' inst v ==>
      ?s fn meta a pending.
        HD rounds = (s,fn,meta) /\ HD cells = ((inst,a),pending) /\
        decode_read_at fn inst a
Proof
  ho_match_mp_tac cfg_norm_cursors_strongind >> rpt conj_tac
  >- simp[]
  >- (rpt gen_tac >> strip_tac >> simp[] >> rpt gen_tac >>
      disch_then (map_every assume_tac o CONJUNCTS) >> gvs[] >>
      qmatch_asmsub_abbrev_tac `decode_read_at next_fn inst v` >>
      drule cfg_norm_cursors_head >> strip_tac >>
      `wf_function fn /\ wf_function next_fn` by fs[supply_norm_inv_def] >>
      `lookup_block a.vs_current_bb fn.fn_blocks = SOME bb` by
        (qpat_assum `a.vs_current_bb = bb.bb_label` SUBST1_TAC >>
         irule wf_lookup_block >> simp[]) >>
      `lookup_block v.vs_current_bb next_fn.fn_blocks =
        SOME (supply_block_image pred target split repls bb)` by
        (`v.vs_current_bb = (supply_block_image pred target split repls bb).bb_label` by simp[] >>
         qpat_assum `v.vs_current_bb = (supply_block_image _ _ _ _ _).bb_label` SUBST1_TAC >>
         irule wf_lookup_block >> simp[]) >>
      drule_all cfg_norm_image_decode_read_back >> disch_tac >>
      `get_instruction bb a.vs_inst_idx = SOME inst` by
        (qpat_assum `decode_read_at fn inst a` mp_tac >>
         qpat_assum `lookup_block a.vs_current_bb fn.fn_blocks = SOME bb`
           (fn th => simp[NoAsms, decode_read_at_def, th])) >>
      fs[get_instruction_def] >> metis_tac[])
  >> rpt gen_tac >> strip_tac >> simp[] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >> gvs[] >>
  fs[supply_norm_inv_def] >>
  drule_all_then strip_assume_tac supply_split_index_shape >>
  fs[decode_read_at_def, MEM]
QED

Theorem cfg_norm_joint_cursor_decode_read_back:
  cfg_norm_joint_cursors C8 C9 cur
    (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 h8)
    (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 h9) /\
  decode_read_at fn9 inst9 s9 ==>
  inst8 = inst9 /\ decode_read_at fn8 inst8 s8
Proof
  PairCases_on `cur` >> simp[cfg_norm_joint_cursors_def] >> strip_tac >>
  qpat_assum `EVERY _ cur0` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  disch_then drule >> simp[] >> strip_tac >>
  drule cfg_norm_cursors_decode_read_back >> disch_then drule_all >>
  simp[]
QED
