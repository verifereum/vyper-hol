Theory internalReturnCopyFwdAddOrder
Ancestors
  internalReturnCopyFwdDefs internalReturnCopyFwdProofs invokeCopyFwdCommonDefs
  passSharedDefs passSharedProps passSharedList icfOutputsSingle readonlyMemoryArgsProps
  venomInst venomWf venomFnInstsProofs venomInstIdsProps list rich_list indexedLists

Triviality ircf_try_forward_every:
  (!i. P i ==> P (mk_nop_inst i)) /\
  (!i r. P i ==>
    P (i with inst_operands := MAP (\op. case op of Var x => Var (r x) | _ => op)
      i.inst_operands)) /\
  ircf_try_forward ctx bb k = SOME insts /\ EVERY P bb.bb_instructions ==>
  EVERY P insts
Proof
  simp[ircf_try_forward_def] >> strip_tac >> gvs[AllCaseEqs()] >>
  fs[EVERY_EL, EL_MAPi] >> qx_gen_tac `idx` >> strip_tac >>
  `P (EL idx bb.bb_instructions)` by metis_tac[] >>
  rpt (IF_CASES_TAC >> simp[])
  >- (qpat_assum `!i r. P i ==> _` (qspecl_then [`EL idx bb.bb_instructions`,
        `\v. if v IN dst_aliases then src_root else v`] mp_tac) >>
      simp[] >>
      `((\op. case op of Var v => if v IN dst_aliases then Var src_root else op | _ => op) =
        (\op. case op of Var v => Var (if v IN dst_aliases then src_root else v) | _ => op))` by
        (simp[FUN_EQ_THM] >> Cases >> simp[] >> IF_CASES_TAC >> simp[]) >>
      simp[]) >>
  metis_tac[]
QED

Triviality ircf_block_fold_every:
  (!i. P i ==> P (mk_nop_inst i)) /\
  (!i r. P i ==>
    P (i with inst_operands := MAP (\op. case op of Var x => Var (r x) | _ => op)
      i.inst_operands)) ==>
  !is ctx acc. EVERY P (SND acc).bb_instructions ==>
  EVERY P (SND (FOLDL (ircf_block_step ctx) acc is)).bb_instructions
Proof
  strip_tac >> Induct >> simp[] >> rpt strip_tac >>
  first_x_assum irule >> PairCases_on `acc` >> fs[] >>
  simp[ircf_block_step_def] >> rpt (COND_CASES_TAC >> simp[]) >>
  Cases_on `ircf_try_forward ctx acc1 h` >> simp[] >>
  drule_all ircf_try_forward_every >> simp[]
QED

Theorem ircf_transform_function_every:
  (!i. P i ==> P (mk_nop_inst i)) /\
  (!i r. P i ==>
    P (i with inst_operands := MAP (\op. case op of Var x => Var (r x) | _ => op)
      i.inst_operands)) /\
  EVERY P (fn_insts fn) ==>
  EVERY P (fn_insts (ircf_transform_function metadata funcs rma fn))
Proof
  strip_tac >> simp[ircf_transform_function_def] >>
  qabbrev_tac `ctx = icf_build_ctx metadata funcs rma fn` >> gvs[] >>
  pairarg_tac >> simp[] >>
  `new_blocks = MAP (\bb. SND (ircf_transform_block ctx bb)) fn.fn_blocks` by
    (mp_tac (Q.ISPECL [`ircf_transform_block ctx`, `fn.fn_blocks`, `F`, `[]:basic_block list`]
       FOLDL_block_pass_SND) >> fs[pairTheory.UNCURRY]) >>
  `EVERY P (fn_insts (fn with fn_blocks := new_blocks))` by
    (fs[fn_insts_def, fn_insts_blocks_flat, EVERY_FLAT, EVERY_MAP] >>
     PURE_ONCE_REWRITE_TAC[EVERY_MEM] >> rpt strip_tac >>
     simp[ircf_transform_block_eq_foldl] >>
     irule ircf_block_fold_every >> simp[] >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  IF_CASES_TAC >> simp[] >>
  gvs[EVERY_MEM] >> metis_tac[clear_nops_fn_insts_subset]
QED

Theorem ircf_transform_function_add_label_first:
  EVERY (\i. i.inst_opcode = ADD ==>
    ~?op l. i.inst_operands = [op; Label l]) (fn_insts fn) ==>
  EVERY (\i. i.inst_opcode = ADD ==>
    ~?op l. i.inst_operands = [op; Label l])
    (fn_insts (ircf_transform_function metadata funcs rma fn))
Proof
  strip_tac >>
  irule (BETA_RULE (Q.INST [`P` |->
    `\i. i.inst_opcode = ADD ==> ~?op l. i.inst_operands = [op; Label l]`]
    ircf_transform_function_every)) >> simp[mk_nop_inst_def] >>
  rpt strip_tac >> fs[MAP_EQ_CONS] >>
  qpat_x_assum `Label _ = _` mp_tac >>
  rename1 `Label _ = operand_CASE last _ _ _` >>
  Cases_on `last` >> gvs[] >> metis_tac[]
QED

Theorem ircf_transform_function_single_writers:
  icf_outputs_single_def ops fn ==>
  icf_outputs_single_def ops (ircf_transform_function metadata funcs rma fn)
Proof
  strip_tac >> simp[ircf_transform_function_def] >>
  qabbrev_tac `ctx = icf_build_ctx metadata funcs rma fn` >> gvs[] >>
  pairarg_tac >> simp[] >>
  `new_blocks = MAP (\bb. SND (ircf_transform_block ctx bb)) fn.fn_blocks` by
    (mp_tac (Q.ISPECL [`ircf_transform_block ctx`, `fn.fn_blocks`, `F`, `[]:basic_block list`]
       FOLDL_block_pass_SND) >> fs[pairTheory.UNCURRY]) >>
  `icf_outputs_single_def ops (fn with fn_blocks := new_blocks)` by
    (irule icf_outputs_single_def_list_rel >> qexists_tac `fn` >>
     simp[fn_insts_def, fn_insts_blocks_flat] >> irule list_rel_flat >>
     simp[LIST_REL_MAP1, LIST_REL_MAP2] >>
     irule LIST_REL_refl >> gen_tac >>
     Cases_on `ircf_transform_block ctx x` >>
     drule ircf_transform_block_cfg_compat >> simp[] >> rpt strip_tac >>
     fs[LIST_REL_EL_EQN] >> rpt strip_tac >>
     first_x_assum (qspec_then `n` mp_tac) >> simp[] >>
     rw[icf_inst_cfg_compat_def, icf_inst_compat_def, mk_nop_inst_def] >> gvs[]) >>
  IF_CASES_TAC >> simp[icf_outputs_single_def_clear_nops]
QED

Theorem ircf_transform_function_inst_ids_distinct:
  fn_inst_ids_distinct fn ==>
  fn_inst_ids_distinct (ircf_transform_function metadata funcs rma fn)
Proof
  strip_tac >> simp[ircf_transform_function_def] >>
  qabbrev_tac `ctx = icf_build_ctx metadata funcs rma fn` >> gvs[] >>
  pairarg_tac >> simp[] >>
  `new_blocks = MAP (\bb. SND (ircf_transform_block ctx bb)) fn.fn_blocks` by
    (mp_tac (Q.ISPECL [`ircf_transform_block ctx`, `fn.fn_blocks`, `F`, `[]:basic_block list`]
       FOLDL_block_pass_SND) >> fs[pairTheory.UNCURRY]) >>
  `!bb. MAP (\i. i.inst_id) (SND (ircf_transform_block ctx bb)).bb_instructions =
        MAP (\i. i.inst_id) bb.bb_instructions` by
    (gen_tac >> Cases_on `ircf_transform_block ctx bb` >>
     drule ircf_transform_block_cfg_compat >> strip_tac >>
     drule_all LIST_REL_icf_inst_cfg_compat_bb_wf_succs >> simp[]) >>
  `MAP (\i. i.inst_id) (fn_insts (fn with fn_blocks := new_blocks)) =
    MAP (\i. i.inst_id) (fn_insts fn)` by
    simp[fn_insts_def, fn_insts_blocks_map_id, MAP_MAP_o, combinTheory.o_DEF] >>
  `!f. fn_inst_ids_distinct f <=> ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts f))` by
    simp[fn_inst_ids_distinct_def, fn_insts_def, fn_insts_blocks_map_id] >>
  IF_CASES_TAC >> fs[fn_insts_clear_nops_filter] >>
  metis_tac[rich_listTheory.sublist_ALL_DISTINCT, rich_listTheory.MAP_SUBLIST,
            rich_listTheory.FILTER_sublist]
QED
