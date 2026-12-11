Theory cfgNormCursorDecodeRead
Ancestors
  o1ContractCfgNormJointCursors o1ContractCfgNormCursors
  cfgNormReadWindow cfgNormSupplySim cfgNormDefs decodeAbortDefs frameJointTransition
  venomExecProofs venomInst venomWf list pair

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
  qpat_assum `decode_read_at _ _ _` mp_tac >>
  qpat_assum `is_terminator _` mp_tac >>
  POP_ASSUM_LIST (K all_tac) >>
  Cases_on `inst.inst_opcode` >> simp[decode_read_at_def, is_terminator_def]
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
