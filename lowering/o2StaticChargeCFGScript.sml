Theory o2StaticChargeCFG
Ancestors
  o2StaticChargeTransform simplifyCfgInvariant simplifyCfgCorrectness
  simplifyCfgShape simplifyCfgDefs simplifyCfgStruct simplifyCfgBypassDataflow
  o1ContractSimplifyCfgSrcHeadroom cfgTransform passSimulationProofs
  venomWf venomInst vyperCompiler list sorting arithmetic rich_list
  rtaDefs rtaSupplyProofs rtaCorrectness

Overload literal_alloca[local] =
  ``\i. i.inst_opcode = ALLOCA ==> ?sz. i.inst_operands = [Lit sz]``

Triviality static_filtered_alloca_bound:
  ALL_DISTINCT src /\ ALL_DISTINCT dst /\
  (!i. MEM i dst /\ i.inst_opcode = ALLOCA ==> MEM i src) ==>
  SUM (MAP alloca_size (FILTER (\i. i.inst_opcode = ALLOCA) dst)) <=
  SUM (MAP alloca_size (FILTER (\i. i.inst_opcode = ALLOCA) src))
Proof
  strip_tac >> irule o2_static_distinct_subset_sum >>
  simp[FILTER_ALL_DISTINCT, MEM_FILTER] >> metis_tac[]
QED

Triviality simplify_cfg_literal_alloca_origin:
  EVERY literal_alloca (fn_insts f) ==>
  !i. MEM i (fn_insts (FST (simplify_cfg_fn_with_labels f))) /\
      i.inst_opcode = ALLOCA ==> MEM i (fn_insts f)
Proof
  strip_tac >>
  `EVERY (\i. i.inst_opcode = ALLOCA ==> MEM i (fn_insts f))
     (fn_insts (FST (simplify_cfg_fn_with_labels f)))` suffices_by
    (simp[EVERY_MEM] >> metis_tac[]) >>
  irule simplify_cfg_fn_with_labels_every >>
  simp[subst_label_inst_def, subst_block_labels_inst_def,
       is_block_label_opcode_def, is_terminator_def,
       update_phi_bypass_opcode] >>
  rpt conj_tac
  >- (rpt strip_tac >>
      `canon_jnz_inst i = i` by
        (irule canon_jnz_inst_not_jmp >> simp[]) >> gvs[])
  >- (rpt strip_tac >> fs[EVERY_MEM] >>
      `?sz. i.inst_operands = [Lit sz]` by metis_tac[] >>
      `(i with inst_operands := MAP (subst_label_op al bl) i.inst_operands) = i` by
        simp[Once instruction_component_equality, subst_label_op_def] >>
      asm_rewrite_tac [])
  >- (rpt strip_tac >> gvs[update_phi_bypass_non_phi])
  >- (rpt strip_tac >>
      `i.inst_opcode = ALLOCA` by
        metis_tac[SIMP_RULE (srw_ss()) []
          (Q.INST [`code` |-> `ALLOCA`] fix_phi_inst_opcode_source)] >>
      gvs[fix_phi_inst_non_phi])
  >- (rpt gen_tac >> IF_CASES_TAC >> gvs[subst_label_map_inst_def] >>
      rpt strip_tac >> gvs[is_terminator_def]) >>
  simp[EVERY_MEM]
QED

Theorem simplify_cfg_with_labels_static_carry:
  wf_function f ==>
  o2_static_list_carry (fn_insts f) (fn_insts (FST (simplify_cfg_fn_with_labels f)))
Proof
  simp[o2_static_list_carry_def, GSYM simplify_cfg_fn_def] >> rpt strip_tac >>
  drule simplify_cfg_literal_alloca_origin >>
  simp[GSYM simplify_cfg_fn_def] >> strip_tac
  >- (fs[EVERY_MEM] >> rpt strip_tac >> metis_tac[]) >>
  drule simplify_cfg_fn_dload_count_le >> strip_tac >>
  `ALL_DISTINCT (fn_insts f) /\ ALL_DISTINCT (fn_insts (simplify_cfg_fn f))` by
    metis_tac[o2_static_wf_fn_insts_distinct, simplify_cfg_preserves_wf_function] >>
  drule_all static_filtered_alloca_bound >> strip_tac >> decide_tac
QED

Triviality rta_static_inst_origin:
  rta_transform_inst_supply label supply i = (out,supply') /\
  MEM j out /\ (j.inst_opcode = ALLOCA \/ j.inst_opcode = DLOAD) ==> j = i
Proof
  simp[rta_transform_inst_supply_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[mk_iszero_inst_def, mk_assert_inst_def,
    mk_jmp_inst_def, mk_inst_def]
QED

Triviality rta_static_fn_origin:
  MEM j (fn_insts (FST (rta_transform_function_supply supply f))) /\
  (j.inst_opcode = ALLOCA \/ j.inst_opcode = DLOAD) ==>
  MEM j (fn_insts f)
Proof
  Cases_on `rta_transform_blocks_supply f supply f.fn_blocks` >>
  simp[rta_transform_function_supply_def, fn_insts_def,
       passSimulationProofsTheory.fn_insts_blocks_flat, MEM_FLAT, MEM_MAP,
       PULL_EXISTS] >>
  rpt strip_tac >>
  (mp_tac (BETA_RULE (Q.INST [`Q` |-> `\i. i = j`, `fn` |-> `f`,
      `s` |-> `supply`, `bbs` |-> `f.fn_blocks`, `bbs'` |-> `q`,
      `s'` |-> `r`] rta_transform_blocks_supply_property_origin)) >>
  impl_tac >- metis_tac[rta_static_inst_origin] >>
   strip_tac >> gvs[] >> qexists_tac `source` >> simp[])
QED

Theorem rta_static_carry:
  wf_function f /\ ir_supply_inst_ok supply /\ ir_supply_covers_fn supply f ==>
  o2_static_list_carry (fn_insts f)
    (fn_insts (FST (rta_transform_function_supply supply f)))
Proof
  strip_tac >> simp[o2_static_list_carry_def] >>
  qabbrev_tac `f' = FST (rta_transform_function_supply supply f)` >>
  `ALL_DISTINCT (fn_insts f) /\ ALL_DISTINCT (fn_insts f')` by
    metis_tac[o2_static_wf_fn_insts_distinct, rta_preserves_wf_function] >>
  `!j. MEM j (fn_insts f') /\ (j.inst_opcode = ALLOCA \/ j.inst_opcode = DLOAD) ==>
      MEM j (fn_insts f)` by (simp[Abbr `f'`] >> metis_tac[rta_static_fn_origin]) >>
  strip_tac >> conj_tac
  >- (fs[EVERY_MEM] >> metis_tac[]) >>
  `SUM (MAP alloca_size (FILTER (\i. i.inst_opcode = ALLOCA) (fn_insts f'))) <=
   SUM (MAP alloca_size (FILTER (\i. i.inst_opcode = ALLOCA) (fn_insts f)))` by
    (irule static_filtered_alloca_bound >> simp[]) >>
  qabbrev_tac `src = FILTER (\i. i.inst_opcode = DLOAD) (fn_insts f)` >>
  qabbrev_tac `dst = FILTER (\i. i.inst_opcode = DLOAD) (fn_insts f')` >>
  `set dst SUBSET set src` by
    (simp[Abbr `dst`, Abbr `src`, pred_setTheory.SUBSET_DEF, MEM_FILTER] >>
     metis_tac[]) >>
  `CARD (set dst) <= CARD (set src)` by
    (irule pred_setTheory.CARD_SUBSET >> simp[]) >>
  `ALL_DISTINCT dst /\ ALL_DISTINCT src` by
    simp[Abbr `dst`, Abbr `src`, FILTER_ALL_DISTINCT] >>
  fs[ALL_DISTINCT_CARD_LIST_TO_SET] >> decide_tac
QED
