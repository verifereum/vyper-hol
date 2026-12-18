Theory makeSsaOrderControl
Ancestors
  makeSsaDefs venomWf venomInst list rich_list

Theorem bb_succs_make_ssa_order_block:
  bb.bb_instructions <> [] /\ is_terminator (LAST bb.bb_instructions).inst_opcode ==>
  bb_succs (make_ssa_order_block bb) = bb_succs bb
Proof
  Cases_on `bb.bb_instructions` >> simp[] >>
  strip_tac >>
  `FILTER (\i. is_terminator i.inst_opcode) (h::t) =
   FILTER (\i. is_terminator i.inst_opcode) (FRONT (h::t)) ++ [LAST (h::t)]` by
    (`FRONT (h::t) ++ [LAST (h::t)] = h::t` by simp[APPEND_FRONT_LAST] >>
     pop_assum (fn th => CONV_TAC (LAND_CONV (RAND_CONV (REWR_CONV (GSYM th))))) >>
     simp[FILTER_APPEND_DISTRIB]) >>
  `!pre i. (case pre ++ [i] of [] => [] |
              xs => REVERSE (nub (get_successors (LAST xs)))) =
           REVERSE (nub (get_successors i))` by (Cases >> simp[LAST_DEF]) >>
  simp[make_ssa_order_block_def, bb_succs_def] >>
  rewrite_tac[GSYM APPEND_ASSOC] >>
  first_x_assum (fn th => rewrite_tac[th])
QED

Theorem bb_succs_make_ssa_order_block_mono:
  MEM dst (bb_succs bb) ==> MEM dst (bb_succs (make_ssa_order_block bb))
Proof
  Cases_on `bb.bb_instructions` >> simp[bb_succs_def] >>
  Cases_on `is_terminator (LAST (h::t)).inst_opcode`
  >- (qspec_then `bb` mp_tac (GEN_ALL bb_succs_make_ssa_order_block) >>
      simp[bb_succs_def]) >>
  gvs[get_successors_def]
QED
