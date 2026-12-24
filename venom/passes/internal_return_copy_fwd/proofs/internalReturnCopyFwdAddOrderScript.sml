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
      i.inst_operands)) /\
  EVERY P bb.bb_instructions ==>
  EVERY P (SND (SND (ircf_transform_block ctx fn pre post bb))).bb_instructions
Proof
  strip_tac >> simp[ircf_transform_block_eq_foldl] >>
  qmatch_goalsub_abbrev_tac `FOLDL advance _ _` >>
  `!indices acc. EVERY P (SND (SND acc)).bb_instructions ==>
    EVERY P (SND (SND (FOLDL advance acc indices))).bb_instructions` suffices_by simp[] >>
  Induct >> simp[] >> rpt strip_tac >>
  first_x_assum irule >> PairCases_on `acc` >> fs[Abbr `advance`] >>
  simp[ircf_block_step_def] >> rpt (COND_CASES_TAC >> simp[]) >>
  Cases_on `ircf_try_forward acc1 acc2 h` >> simp[] >>
  drule_all ircf_try_forward_every >> simp[]
QED

Triviality ircf_function_blocks_rel:
  (!ctx pre post bb. R bb (SND (SND (ircf_transform_block ctx fn pre post bb)))) ==>
  LIST_REL R fn.fn_blocks (ircf_transform_function metadata funcs rma fn).fn_blocks
Proof
  strip_tac >> simp[ircf_transform_function_def, pairTheory.UNCURRY, LET_THM] >>
  qmatch_goalsub_abbrev_tac `FOLDL advance _ _` >>
  `!indices changed ctx acc old. LIST_REL R old acc ==>
    LIST_REL R (old ++ MAP (\k. EL k fn.fn_blocks) indices)
      (SND (SND (FOLDL advance (changed,ctx,acc) indices)))` by
    (Induct >> simp[] >> rpt gen_tac >> strip_tac >>
     qabbrev_tac `result = ircf_transform_block ctx fn acc
       (DROP (h + 1) fn.fn_blocks) (EL h fn.fn_blocks)` >>
     first_x_assum (qspecl_then
       [`changed \/ FST result`, `FST (SND result)`, `acc ++ [SND (SND result)]`,
        `old ++ [EL h fn.fn_blocks]`] mp_tac) >>
     impl_tac >- (irule LIST_REL_APPEND_suff >> simp[Abbr `result`]) >>
     simp[Abbr `advance`, Abbr `result`] >> simp_tac bool_ss [GSYM APPEND_ASSOC, APPEND]) >>
  `MAP (\k. EL k fn.fn_blocks) (COUNT_LIST (LENGTH fn.fn_blocks)) = fn.fn_blocks` by
    simp[LIST_EQ_REWRITE, LENGTH_COUNT_LIST, EL_MAP, EL_COUNT_LIST] >>
  first_x_assum (qspecl_then [`COUNT_LIST (LENGTH fn.fn_blocks)`,`F`,
    `icf_build_ctx metadata funcs rma fn`,`[]`,`[]`] mp_tac) >> simp[]
QED

Theorem ircf_transform_function_every:
  (!i. P i ==> P (mk_nop_inst i)) /\
  (!i r. P i ==>
    P (i with inst_operands := MAP (\op. case op of Var x => Var (r x) | _ => op)
      i.inst_operands)) /\
  EVERY P (fn_insts fn) ==>
  EVERY P (fn_insts (ircf_transform_function metadata funcs rma fn))
Proof
  strip_tac >>
  mp_tac (Q.INST [`R` |-> `\bb bb'. EVERY P bb.bb_instructions ==>
                          EVERY P bb'.bb_instructions`] ircf_function_blocks_rel) >>
  impl_tac >- (BETA_TAC >> metis_tac[ircf_block_fold_every]) >>
  fs[fn_insts_def, fn_insts_blocks_flat, EVERY_FLAT, EVERY_MAP] >>
  fs[LIST_REL_EL_EQN, EVERY_EL] >> metis_tac[]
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

Triviality ircf_function_insts_compatible:
  LIST_REL icf_inst_cfg_compat (fn_insts fn)
    (fn_insts (ircf_transform_function metadata funcs rma fn))
Proof
  simp[fn_insts_def, fn_insts_blocks_flat] >> irule list_rel_flat >>
  simp[LIST_REL_MAP1, LIST_REL_MAP2] >>
  irule (BETA_RULE (Q.INST [`R` |-> `\bb bb'. LIST_REL icf_inst_cfg_compat
    bb.bb_instructions bb'.bb_instructions`] ircf_function_blocks_rel)) >>
  rpt gen_tac >> Cases_on `ircf_transform_block ctx fn pre post bb` >>
  PairCases_on `r` >> simp[] >> metis_tac[ircf_transform_block_cfg_compat]
QED

Theorem ircf_transform_function_single_writers:
  icf_outputs_single_def ops fn ==>
  icf_outputs_single_def ops (ircf_transform_function metadata funcs rma fn)
Proof
  strip_tac >> irule icf_outputs_single_def_list_rel >> qexists_tac `fn` >> simp[] >>
  mp_tac ircf_function_insts_compatible >>
  simp[LIST_REL_EL_EQN] >> rpt strip_tac >>
  first_x_assum (qspec_then `n` mp_tac) >> simp[] >>
  rw[icf_inst_cfg_compat_def, icf_inst_compat_def, mk_nop_inst_def] >> gvs[]
QED

Theorem ircf_transform_function_inst_ids_distinct:
  fn_inst_ids_distinct fn ==>
  fn_inst_ids_distinct (ircf_transform_function metadata funcs rma fn)
Proof
  `MAP (\i. i.inst_id) (fn_insts (ircf_transform_function metadata funcs rma fn)) =
    MAP (\i. i.inst_id) (fn_insts fn)` by
    (mp_tac ircf_function_insts_compatible >> simp[LIST_REL_EL_EQN] >>
     strip_tac >> irule LIST_EQ >> simp[EL_MAP] >> strip_tac >> fs[] >>
     first_x_assum (qspec_then `x` mp_tac) >>
     fs[icf_inst_cfg_compat_def, icf_inst_compat_def]) >>
  fs[fn_inst_ids_distinct_def, fn_insts_def, fn_insts_blocks_map_id]
QED
