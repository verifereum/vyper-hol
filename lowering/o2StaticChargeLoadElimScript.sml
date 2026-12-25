Theory o2StaticChargeLoadElim
Ancestors
  o2StaticChargeTransform loadElimRoundStructure loadElimOriginHelpers
  loadElimDefs passSharedDefs venomInst list rich_list arithmetic

Triviality le_static_inst_carry:
  o2_static_list_carry [i] [load_elim_inst ctx actions ll i]
Proof
  Cases_on `load_elim_inst ctx actions ll i = i` >> simp[] >>
  drule_at (Pat `transformed <> inst`) load_elim_inst_changed >>
  disch_then (qspecl_then [`ll`, `ctx`, `actions`] mp_tac) >>
  simp[] >> strip_tac >>
  gvs[o2_static_list_carry_def, mk_assign_inst_def, mk_nop_inst_def]
QED

Triviality le_static_tail_carry:
  !xs ys.
  LIST_REL (\i j. i = j \/ ?graph selected ll.
    j = load_elim_inst (ctx with lctx_dfg := graph) selected ll i) xs ys ==>
  o2_static_list_carry xs ys
Proof
  Induct >> Cases_on `ys` >> simp[] >>
  gen_tac >> rename1 `o2_static_list_carry (src::xs) (head::tail)` >>
  strip_tac >>
  `o2_static_list_carry [src] [head]` by metis_tac[
    le_static_inst_carry, o2_static_list_carry_refl] >>
  `o2_static_list_carry xs tail` by metis_tac[] >>
  mp_tac (Q.INST [`is` |-> `[src]`, `js` |-> `[head]`,
      `ks` |-> `xs`, `ls` |-> `tail`] o2_static_list_carry_append) >> simp[]
QED

Triviality le_static_phi_carry:
  o2_static_list_carry [] (phis_for_block actions label)
Proof
  `!i. MEM i (phis_for_block actions label) ==> i.inst_opcode = PHI` by
    (rpt strip_tac >> drule phis_for_block_member >> rw[] >> simp[]) >>
  `FILTER (\i. i.inst_opcode = ALLOCA) (phis_for_block actions label) = [] /\
   FILTER (\i. i.inst_opcode = DLOAD) (phis_for_block actions label) = []` by
    (simp[FILTER_EQ_NIL, EVERY_MEM] >> rpt strip_tac >> res_tac >> gvs[]) >>
  simp[o2_static_list_carry_def, EVERY_MEM] >> rpt strip_tac >> res_tac >> gvs[]
QED

Triviality le_static_blocks_carry:
  !bbs after. LIST_REL (\bb b. b.bb_label = bb.bb_label /\
    ?tail. b.bb_instructions = phis_for_block actions bb.bb_label ++ tail /\
      LIST_REL (\i j. i = j \/ ?graph selected ll.
        j = load_elim_inst (ctx with lctx_dfg := graph) selected ll i)
        bb.bb_instructions tail) bbs after ==>
  o2_static_list_carry (fn_insts_blocks bbs) (fn_insts_blocks after)
Proof
  Induct >> Cases_on `after` >> simp[fn_insts_blocks_def] >>
  rpt strip_tac >> irule o2_static_list_carry_append >>
  reverse conj_tac >- metis_tac[] >>
  rename1 `o2_static_list_carry src.bb_instructions dst.bb_instructions` >>
  mp_tac (Q.INST [`is` |-> `[]:instruction list`,
                 `js` |-> `phis_for_block actions src.bb_label`,
                 `ks` |-> `src.bb_instructions`, `ls` |-> `tail`]
    o2_static_list_carry_append) >>
  simp[le_static_phi_carry] >> metis_tac[le_static_tail_carry]
QED

Triviality load_elim_round_static_carry:
  o2_static_list_carry (fn_insts f)
    (fn_insts (FST (load_elim_one su ctx cfg result original f)))
Proof
  Cases_on `collect_phi_actions su (MAX (fn_max_inst_id f) (PRE su.irs_next_inst))
    ctx cfg result original f` >>
  PairCases_on `r` >> drule le_round_blocks >>
  simp[fn_insts_def] >> metis_tac[le_static_blocks_carry]
QED

Theorem load_elim_supplied_static_carry:
  o2_static_list_carry (fn_insts f)
    (fn_insts (FST (load_elim_function_supplied su f)))
Proof
  PURE_REWRITE_TAC[load_elim_function_supplied_def, LET_THM, pairTheory.UNCURRY] >>
  BETA_TAC >>
  metis_tac[load_elim_round_static_carry, o2_static_list_carry_trans]
QED
