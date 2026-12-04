Theory functionInlinerPhiInvokeProjection
Ancestors
  functionInlinerDefs cfgTransform venomInst venomFnInstsProofs list rich_list

Theorem fix_inline_phis_filter_invoke:
  FILTER (\i. i.inst_opcode = INVOKE) (fn_insts (fix_inline_phis old new ret fn)) =
  FILTER (\i. i.inst_opcode = INVOKE) (fn_insts fn)
Proof
  simp[fix_inline_phis_def, fn_insts_def, fn_insts_blocks_flat,
       FILTER_FLAT, MAP_MAP_o, combinTheory.o_DEF] >>
  AP_TERM_TAC >> irule MAP_CONG >> simp[] >>
  qx_gen_tac `bb` >> strip_tac >>
  Cases_on `MEM bb.bb_label (bb_succs ret)` >> simp[] >>
  qabbrev_tac `g = \i. if i.inst_opcode <> PHI then i else subst_label_inst old new i` >>
  qabbrev_tac `p = \i. i.inst_opcode = INVOKE` >>
  `p o g = p` by
    (simp[FUN_EQ_THM, combinTheory.o_DEF, Abbr `p`, Abbr `g`] >>
     gen_tac >> IF_CASES_TAC >> simp[subst_label_inst_def]) >>
  simp[FILTER_MAP] >>
  `MAP g (FILTER p bb.bb_instructions) = MAP I (FILTER p bb.bb_instructions)`
    suffices_by simp[] >>
  irule MAP_CONG >> simp[MEM_FILTER, Abbr `p`, Abbr `g`]
QED
