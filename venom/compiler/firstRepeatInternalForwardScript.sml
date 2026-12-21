Theory firstRepeatInternalForward
Ancestors
  firstRepeatCarry firstRepeatCfg firstRepeatPhi firstRepeatIteratedPasses
  internalReturnCopyFwdDefs internalReturnCopyFwdProofs internalReturnCopyFwdSim
  invokeCopyFwdCommonDefs readonlyMemoryArgsProps dfgAnalysisProps
  passSharedDefs unitShapeDefs venomInst venomWf venomInstIdsProps list rich_list indexedLists

Triviality forward_update_keeps_phi:
  fn_inst_ids_distinct fn /\ MEM old fn.fn_blocks /\
  ctx.icf_dfg = dfg_build_function fn /\
  LIST_REL icf_inst_cfg_compat old.bb_instructions cur.bb_instructions /\
  ircf_try_forward ctx cur k = SOME insts /\
  i < LENGTH cur.bb_instructions /\ (EL i cur.bb_instructions).inst_opcode = PHI ==>
  EL i insts = EL i cur.bb_instructions
Proof
  strip_tac >>
  drule ircf_try_forward_prefix_and_copy >> strip_tac >>
  drule ircf_try_forward_checks >> strip_tac >>
  drule ircf_try_forward_update >> strip_tac >> gvs[] >>
  `i <> k` by (strip_tac >> gvs[]) >>
  simp[EL_MAPi] >>
  IF_CASES_TAC >> gvs[MEM_MAP, MEM_FILTER, pairTheory.EXISTS_PROD] >>
  rename1 `MEM (v,use_inst,pos) (icf_alias_use_positions _ _)` >>
  `MEM use_inst (fn_insts fn)` by
    (qpat_x_assum `MEM (v,use_inst,pos) _` mp_tac >>
     simp[icf_alias_use_positions_def, MEM_FLAT, MEM_MAP, PULL_EXISTS,
          icf_use_positions_mem, pairTheory.FORALL_PROD] >>
     metis_tac[dfg_build_function_uses_sound]) >>
  `i < LENGTH old.bb_instructions /\
   icf_inst_cfg_compat (EL i old.bb_instructions) (EL i cur.bb_instructions)` by
    metis_tac[LIST_REL_EL_EQN] >>
  `MEM (EL i old.bb_instructions) (fn_insts fn)` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[EL_MEM]) >>
  `use_inst = EL i old.bb_instructions` by
    (irule fn_inst_ids_distinct_inj >>
     fs[icf_inst_cfg_compat_def, icf_inst_compat_def] >> metis_tac[]) >>
  `use_inst.inst_opcode = PHI` by gvs[icf_inst_cfg_compat_def, icf_inst_compat_def] >>
  metis_tac[]
QED

Triviality forward_block_keeps_phi:
  fn_inst_ids_distinct fn /\ MEM old fn.fn_blocks /\
  ctx.icf_dfg = dfg_build_function fn /\
  MEM i (SND (ircf_transform_block ctx old)).bb_instructions /\ i.inst_opcode = PHI ==>
  MEM i old.bb_instructions
Proof
  strip_tac >>
  `!idxs changed cur.
      cur.bb_label = old.bb_label /\
      LIST_REL icf_inst_cfg_compat old.bb_instructions cur.bb_instructions /\
      (!j. MEM j cur.bb_instructions /\ j.inst_opcode = PHI ==> MEM j old.bb_instructions) ==>
      !j. MEM j (SND (FOLDL (ircf_block_step ctx) (changed,cur) idxs)).bb_instructions /\
          j.inst_opcode = PHI ==> MEM j old.bb_instructions` by
    (Induct >> simp[] >> rpt strip_tac >>
     Cases_on `ircf_block_step ctx (changed,cur) h` >>
     rename1 `ircf_block_step ctx (changed,cur) h = (changed',next)` >>
     drule_all ircf_block_step_cfg_compat >> strip_tac >>
     qpat_x_assum `!changed cur. _ ==> !j. _` (qspecl_then [`changed'`, `next`] mp_tac) >>
     simp[] >> disch_then irule >>
     qpat_x_assum `ircf_block_step _ _ _ = _` mp_tac >>
     simp[ircf_block_step_def] >>
     IF_CASES_TAC >> simp[] >>
     IF_CASES_TAC >> simp[] >>
     Cases_on `ircf_try_forward ctx cur h` >> simp[] >>
     strip_tac >> gvs[] >> rpt strip_tac >>
     rename1 `ircf_try_forward ctx cur h = SOME insts` >>
     drule ircf_try_forward_cfg_compat >> strip_tac >>
     qpat_x_assum `MEM _ insts` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     `n < LENGTH cur.bb_instructions /\
      icf_inst_cfg_compat (EL n cur.bb_instructions) (EL n insts)` by
       metis_tac[LIST_REL_EL_EQN] >>
     `(EL n cur.bb_instructions).inst_opcode = PHI` by
       fs[icf_inst_cfg_compat_def, icf_inst_compat_def] >>
     drule_all forward_update_keeps_phi >> metis_tac[EL_MEM]) >>
  gvs[ircf_transform_block_eq_foldl] >>
  first_x_assum irule >> simp[] >>
  qexistsl [`F`, `old`, `COUNT_LIST (LENGTH old.bb_instructions)`] >>
  simp[LIST_REL_refl]
QED

Theorem internal_return_forward_first_repeat_carry:
  wf_function fn /\
  fn_first_repeat_preds_bounded fn /\ fn_first_repeat_phis_non_degenerate fn ==>
  fn_first_repeat_preds_bounded (ircf_transform_function fn_meta fns rma fn) /\
  fn_first_repeat_phis_non_degenerate (ircf_transform_function fn_meta fns rma fn)
Proof
  strip_tac >>
  qabbrev_tac `ctx = icf_build_ctx fn_meta fns rma fn` >>
  qabbrev_tac `raw = fn with fn_blocks :=
      MAP (\bb. SND (ircf_transform_block ctx bb)) fn.fn_blocks` >>
  `wf_function raw` by
    simp[Abbr `raw`, ircf_transform_blocks_preserves_wf] >>
  `fn_inst_ids_distinct fn /\ ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  `!bb. bb_succs (SND (ircf_transform_block ctx bb)) = bb_succs bb` by
    (gen_tac >> Cases_on `ircf_transform_block ctx bb` >>
     drule ircf_transform_block_cfg_compat >> strip_tac >>
     drule_all LIST_REL_icf_inst_cfg_compat_bb_wf_succs >> simp[]) >>
  `fn_first_repeat_preds_bounded raw /\ fn_first_repeat_phis_non_degenerate raw` by
    (irule fn_first_repeat_carry >> qexists_tac `fn` >>
     simp[Abbr `raw`, fn_labels_def, MAP_MAP_o, combinTheory.o_DEF,
          fn_cfg_edge_def, MEM_MAP, PULL_EXISTS] >>
     `ctx.icf_dfg = dfg_build_function fn` by simp[Abbr `ctx`, icf_build_ctx_def] >>
     metis_tac[forward_block_keeps_phi]) >>
  qspecl_then [`fn_meta`, `fns`, `rma`, `fn`] strip_assume_tac
    ircf_transform_function_blocks >>
  rename1 `(ircf_transform_function fn_meta fns rma fn).fn_blocks = _` >>
  `?ch. ircf_transform_function fn_meta fns rma fn =
    if ch then clear_nops_function raw else raw` by
    (qexists_tac `ch` >> Cases_on `ch` >> fs[Abbr `raw`, Abbr `ctx`] >>
     simp[ircf_transform_function_def] >>
     pairarg_tac >> gvs[] >>
     Cases_on `changed` >>
     gvs[ircf_transform_function_def, clear_nops_function_def, ir_function_component_equality]) >>
  rename1 `ircf_transform_function _ _ _ _ = if did_clear then _ else _` >>
  Cases_on `did_clear` >> gvs[clear_nops_first_repeat_carry]
QED
