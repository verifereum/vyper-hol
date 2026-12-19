Theory copyFwdLabels
Ancestors
  internalReturnCopyFwdDefs readonlyInvokeCopyFwdDefs invokeCopyFwdCommonDefs
  readonlyInvokeCopyFwdPlan
  fcgDefs irSupply passSharedDefs venomInst indexedLists While
  list rich_list pair option pred_set

Triviality invoke_labels_mapi:
  !insts change.
    (!i. i < LENGTH insts ==>
      MAP FST (get_invoke_targets [change i (EL i insts)]) =
      MAP FST (get_invoke_targets [EL i insts])) ==>
    MAP FST (get_invoke_targets (MAPi change insts)) =
    MAP FST (get_invoke_targets insts)
Proof
  Induct >- simp[] >>
  rpt strip_tac >>
  `MAP FST (get_invoke_targets [change 0 h]) =
   MAP FST (get_invoke_targets [h])` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `MAP FST (get_invoke_targets (MAPi (change o SUC) insts)) =
   MAP FST (get_invoke_targets insts)` by
    (first_x_assum irule >> rw[combinTheory.o_DEF] >>
     first_x_assum (qspec_then `SUC i` mp_tac) >> simp[]) >>
  simp[indexedListsTheory.MAPi_def] >>
  PURE_ONCE_REWRITE_TAC[cfg_invoke_labels_cons] >> simp[]
QED

Triviality operand_labels_mapi:
  (!i l. i < LENGTH insts /\ MEM (Label l) (change i (EL i insts)).inst_operands ==>
    l IN set (FLAT (MAP inst_ir_labels insts))) ==>
  set (FLAT (MAP inst_ir_labels (MAPi change insts))) SUBSET
  set (FLAT (MAP inst_ir_labels insts))
Proof
  simp[SUBSET_DEF, MEM_FLAT, MEM_MAP, PULL_EXISTS, indexedListsTheory.MEM_MAPi,
       inst_ir_labels_def, MEM_operand_ir_labels] >>
  metis_tac[]
QED

Triviality block_fold_labels:
  (!state i.
    MAP FST (get_invoke_targets (SND (SND (advance state i))).bb_instructions) =
    MAP FST (get_invoke_targets (SND (SND state)).bb_instructions) /\
    set (FLAT (MAP inst_ir_labels (SND (SND (advance state i))).bb_instructions)) SUBSET
    set (FLAT (MAP inst_ir_labels (SND (SND state)).bb_instructions))) ==>
  MAP FST (get_invoke_targets (SND (SND (FOLDL advance start indices))).bb_instructions) =
  MAP FST (get_invoke_targets (SND (SND start)).bb_instructions) /\
  set (FLAT (MAP inst_ir_labels (SND (SND (FOLDL advance start indices))).bb_instructions))
    SUBSET set (FLAT (MAP inst_ir_labels (SND (SND start)).bb_instructions))
Proof
  strip_tac >> qid_spec_tac `start` >> qid_spec_tac `indices` >>
  Induct >> simp[] >> metis_tac[SUBSET_TRANS]
QED

Triviality fn_insts_blocks_append:
  fn_insts_blocks (bs ++ cs) = fn_insts_blocks bs ++ fn_insts_blocks cs
Proof
  Induct_on `bs` >> simp[fn_insts_blocks_def, APPEND_ASSOC]
QED

Triviality fold_blocks_labels:
  !rewrite block indices changed ctx acc out.
    (!ctx acc k.
      MAP FST (get_invoke_targets (SND (SND (rewrite ctx acc k))).bb_instructions) =
      MAP FST (get_invoke_targets (block k).bb_instructions) /\
      set (FLAT (MAP inst_ir_labels
        (SND (SND (rewrite ctx acc k))).bb_instructions)) SUBSET
      set (FLAT (MAP inst_ir_labels (block k).bb_instructions))) ==>
    out = SND (SND (FOLDL (\(c, ctx, acc) k.
      let (c', ctx', bb') = rewrite ctx acc k in (c \/ c', ctx', acc ++ [bb']))
      (changed, ctx, acc) indices)) ==>
    MAP FST (get_invoke_targets (fn_insts_blocks out)) =
      MAP FST (get_invoke_targets (fn_insts_blocks (acc ++ MAP block indices))) /\
    set (FLAT (MAP inst_ir_labels (fn_insts_blocks out))) SUBSET
      set (FLAT (MAP inst_ir_labels (fn_insts_blocks (acc ++ MAP block indices))))
Proof
  rpt gen_tac >> disch_tac >> disch_then SUBST1_TAC >>
  qid_spec_tac `acc` >> qid_spec_tac `ctx` >> qid_spec_tac `changed` >>
  qid_spec_tac `indices` >> Induct >> simp[] >> rpt gen_tac >>
  qabbrev_tac `result = rewrite ctx acc h` >> PairCases_on `result` >>
  first_x_assum (qspecl_then [`changed \/ result0`, `result1`, `acc ++ [result2]`] mp_tac) >>
  qpat_x_assum `!ctx acc k. _` (qspecl_then [`ctx`, `acc`, `h`] mp_tac) >>
  simp[fn_insts_blocks_append, fn_insts_blocks_def, cfg_invoke_labels_append,
       MAP_APPEND] >>
  gvs[SUBSET_DEF] >> metis_tac[]
QED

Triviality block_indices:
  MAP (\k. EL k bs) (COUNT_LIST (LENGTH bs)) = bs
Proof
  simp[LIST_EQ_REWRITE, LENGTH_COUNT_LIST, EL_MAP, EL_COUNT_LIST]
QED

Triviality ircf_try_forward_labels:
  ircf_try_forward ctx bb index = SOME insts ==>
  MAP FST (get_invoke_targets insts) =
  MAP FST (get_invoke_targets bb.bb_instructions) /\
  set (FLAT (MAP inst_ir_labels insts)) SUBSET
  set (FLAT (MAP inst_ir_labels bb.bb_instructions))
Proof
  strip_tac >> drule ircf_try_forward_update >> strip_tac >>
  drule ircf_try_forward_prefix_and_copy >> strip_tac >> gvs[] >>
  conj_tac
  >- (irule invoke_labels_mapi >> simp[] >> rpt strip_tac >>
      IF_CASES_TAC >- gvs[get_invoke_targets_def, mk_nop_inst_def] >>
      IF_CASES_TAC >> simp[] >>
      Cases_on `(EL i bb.bb_instructions).inst_operands` >>
      simp[get_invoke_targets_def] >> Cases_on `h` >>
      simp[] >> rpt IF_CASES_TAC >> gvs[]) >>
  irule (SIMP_RULE (srw_ss()) [] operand_labels_mapi) >> simp[] >> rpt strip_tac >>
  simp[MEM_FLAT, MEM_MAP, PULL_EXISTS, inst_ir_labels_def, MEM_operand_ir_labels] >>
  qexists_tac `EL i bb.bb_instructions` >> simp[EL_MEM] >>
  qpat_x_assum `MEM (Label _) _` mp_tac >>
  IF_CASES_TAC >- simp[mk_nop_inst_def] >>
  IF_CASES_TAC >> simp[] >> simp[MEM_MAP] >> rpt strip_tac >>
  Cases_on `op` >> gvs[] >> rpt IF_CASES_TAC >> gvs[]
QED

Triviality ircf_block_labels:
  MAP FST (get_invoke_targets
    (SND (SND (ircf_transform_block ctx fn pre post bb))).bb_instructions) =
  MAP FST (get_invoke_targets bb.bb_instructions) /\
  set (FLAT (MAP inst_ir_labels
    (SND (SND (ircf_transform_block ctx fn pre post bb))).bb_instructions))
    SUBSET set (FLAT (MAP inst_ir_labels bb.bb_instructions))
Proof
  PURE_REWRITE_TAC[ircf_transform_block_def, LET_THM] >> BETA_TAC >>
  irule (block_fold_labels
         |> INST_TYPE [alpha |-> ``:bool``, beta |-> ``:icf_ctx``, gamma |-> ``:num``]
         |> Q.INST [`start` |-> `(F, ctx : icf_ctx, bb : basic_block)`]
         |> SIMP_RULE (srw_ss()) []) >>
  rpt gen_tac >> PairCases_on `state` >> simp[] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  drule ircf_try_forward_labels >> simp[]
QED

Theorem ircf_preserves_labels:
  MAP FST (fcg_scan_function (ircf_transform_function meta fns rma fn)) =
  MAP FST (fcg_scan_function fn) /\
  set (FLAT (MAP inst_ir_labels (fn_insts (ircf_transform_function meta fns rma fn))))
    SUBSET set (FLAT (MAP inst_ir_labels (fn_insts fn)))
Proof
  simp[ircf_transform_function_def] >> pairarg_tac >> simp[] >>
  mp_tac (Q.SPECL [
    `\ctx pre k. ircf_transform_block ctx fn pre
      (DROP (k + 1) fn.fn_blocks) (EL k fn.fn_blocks)`,
    `\k. EL k fn.fn_blocks`, `COUNT_LIST (LENGTH fn.fn_blocks)`,
    `F`, `icf_build_ctx meta fns rma fn`, `[] : basic_block list`]
    (INST_TYPE [alpha |-> ``:icf_ctx``, beta |-> ``:num``] fold_blocks_labels)) >>
  simp[ircf_block_labels, block_indices, fcg_scan_function_def, fn_insts_def]
QED

Triviality ricf_event_labels:
  ricf_event_ok edit bb ==>
  MAP FST (get_invoke_targets (ricf_event_apply edit bb).bb_instructions) =
  MAP FST (get_invoke_targets bb.bb_instructions) /\
  set (FLAT (MAP inst_ir_labels (ricf_event_apply edit bb).bb_instructions)) SUBSET
  set (FLAT (MAP inst_ir_labels bb.bb_instructions))
Proof
  strip_tac >> drule ricf_event_copy_shape >> strip_tac >>
  `!id. ~MEM 0 (MAP SND (FILTER (\(inst, pos). inst.inst_id = id) edit.rfe_sites))` by
    (simp[MEM_MAP, MEM_FILTER, pairTheory.EXISTS_PROD] >> rpt strip_tac >>
     imp_res_tac ricf_event_sites_readonly >>
     rename1 `MEM (site,0) edit.rfe_sites` >>
     Cases_on `icf_invoke_layout edit.rfe_ctx.icf_functions site` >>
     fs[icf_is_readonly_user_op_def] >> PairCases_on `x` >> fs[]) >>
  `!l. ricf_event_source edit bb = Label l ==>
       MEM l (FLAT (MAP inst_ir_labels bb.bb_instructions))` by
    (simp[ricf_event_source_def, ricf_event_copy_def] >>
     Cases_on `edit.rfe_source` >> gvs[ricf_event_copy_def] >>
     rpt strip_tac >> simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
     qexists_tac `EL edit.rfe_index bb.bb_instructions` >>
     simp[EL_MEM, inst_ir_labels_def, MEM_operand_ir_labels]) >>
  simp[ricf_event_apply_def, ricf_apply_forward_def] >> conj_tac
  >- (irule invoke_labels_mapi >> simp[] >> rpt strip_tac >>
      IF_CASES_TAC >- gvs[get_invoke_targets_def, mk_nop_inst_def, ricf_event_copy_def] >>
      IF_CASES_TAC >> simp[] >>
      Cases_on `(EL i bb.bb_instructions).inst_operands` >>
      simp[get_invoke_targets_def, indexedListsTheory.MAPi_def] >>
      Cases_on `h` >> simp[] >> IF_CASES_TAC >> simp[]) >>
  irule (SIMP_RULE (srw_ss()) [] operand_labels_mapi) >> simp[] >> rpt strip_tac >>
  `MEM (Label l) (EL i bb.bb_instructions).inst_operands \/
   ricf_event_source edit bb = Label l` by
    (qpat_x_assum `MEM (Label _) _` mp_tac >>
     IF_CASES_TAC >- simp[mk_nop_inst_def] >>
     IF_CASES_TAC >> simp[] >>
     simp[indexedListsTheory.MEM_MAPi] >> rpt strip_tac >>
     gvs[AllCaseEqs()] >> metis_tac[EL_MEM]) >>
  Cases_on `ricf_event_source edit bb = Label l` >- simp[] >>
  gvs[] >> simp[MEM_FLAT, MEM_MAP, PULL_EXISTS, inst_ir_labels_def, MEM_operand_ir_labels] >>
  qexists_tac `EL i bb.bb_instructions` >> simp[EL_MEM]
QED

Triviality ricf_block_labels:
  MAP FST (get_invoke_targets
    (SND (SND (ricf_pass_block rule ctx fn pre post bb))).bb_instructions) =
  MAP FST (get_invoke_targets bb.bb_instructions) /\
  set (FLAT (MAP inst_ir_labels
    (SND (SND (ricf_pass_block rule ctx fn pre post bb))).bb_instructions))
    SUBSET set (FLAT (MAP inst_ir_labels bb.bb_instructions))
Proof
  PURE_REWRITE_TAC[ricf_pass_block_def, LET_THM] >> BETA_TAC >>
  irule (block_fold_labels
         |> INST_TYPE [alpha |-> ``:bool``, beta |-> ``:icf_ctx``, gamma |-> ``:num``]
         |> Q.INST [`start` |-> `(F, ctx : icf_ctx, bb : basic_block)`]
         |> SIMP_RULE (srw_ss()) []) >>
  rpt gen_tac >> PairCases_on `state` >> simp[] >>
  IF_CASES_TAC >- simp[] >> IF_CASES_TAC >- simp[] >>
  Cases_on `ricf_try_forward rule state1
    (fn with fn_blocks := pre ++ [state2] ++ post) state2 i` >> simp[] >>
  PairCases_on `x` >> simp[] >>
  mp_tac (ricf_event_labels |> Q.INST [`bb` |-> `state2`, `edit` |->
    `<| rfe_ctx := state1; rfe_rule := rule;
        rfe_live_fn := fn with fn_blocks := pre ++ [state2] ++ post;
        rfe_index := i; rfe_source := x0; rfe_sites := x1 |>`]) >>
  simp[ricf_event_ok_def, ricf_event_apply_def, ricf_event_source_def]
QED

Triviality ricf_step_labels:
  MAP FST (fcg_scan_function (SND (SND (ricf_function_step rule ctx fn)))) =
  MAP FST (fcg_scan_function fn) /\
  set (FLAT (MAP inst_ir_labels
    (fn_insts (SND (SND (ricf_function_step rule ctx fn))))))
    SUBSET set (FLAT (MAP inst_ir_labels (fn_insts fn)))
Proof
  simp[ricf_function_step_def] >> pairarg_tac >> simp[] >>
  mp_tac (Q.SPECL [
    `\ctx pre k. ricf_pass_block rule ctx fn pre
      (DROP (k + 1) fn.fn_blocks) (EL k fn.fn_blocks)`,
    `\k. EL k fn.fn_blocks`, `COUNT_LIST (LENGTH fn.fn_blocks)`,
    `F`, `ctx : icf_ctx`, `[] : basic_block list`]
    (INST_TYPE [alpha |-> ``:icf_ctx``, beta |-> ``:num``] fold_blocks_labels)) >>
  simp[ricf_block_labels, block_indices, fcg_scan_function_def, fn_insts_def]
QED

Theorem ricf_preserves_labels:
  MAP FST (fcg_scan_function (ricf_transform_function rule meta fns rma fn)) =
  MAP FST (fcg_scan_function fn) /\
  set (FLAT (MAP inst_ir_labels (fn_insts (ricf_transform_function rule meta fns rma fn))))
    SUBSET set (FLAT (MAP inst_ir_labels (fn_insts fn)))
Proof
  simp[ricf_transform_function_def] >>
  qmatch_goalsub_abbrev_tac `OWHILE G step_fn (T, ctx0, fn)` >>
  Cases_on `OWHILE G step_fn (T, ctx0, fn)` >> simp[] >>
  PairCases_on `x` >> simp[] >>
  mp_tac (WhileTheory.OWHILE_INV_IND
    |> INST_TYPE [alpha |-> ``:bool # icf_ctx # ir_function``]
    |> Q.INST [`P` |-> `\(changed, ctx, cur).
      MAP FST (fcg_scan_function cur) = MAP FST (fcg_scan_function fn) /\
      set (FLAT (MAP inst_ir_labels (fn_insts cur))) SUBSET
      set (FLAT (MAP inst_ir_labels (fn_insts fn)))`]
    |> Q.SPECL [`G`, `step_fn`, `(T, ctx0, fn)`]) >>
  impl_tac
  >- (simp[] >> rpt strip_tac >> PairCases_on `x` >>
      fs[Abbr `step_fn`, pairTheory.UNCURRY] >>
      qmatch_goalsub_rename_tac `ricf_function_step rule step_ctx step_input` >>
      mp_tac (Q.INST [`ctx` |-> `step_ctx`, `fn` |-> `step_input`] ricf_step_labels) >>
      simp[] >> rw[] >> metis_tac[SUBSET_TRANS]) >>
  disch_then (qspec_then `(x0, x1, x2)` mp_tac) >> simp[] >> strip_tac >>
  simp[]
QED

Theorem ircf_transform_function_with_blocks:
  ircf_transform_function fn_meta ctx_fns rma fn =
    fn with fn_blocks :=
      (ircf_transform_function fn_meta ctx_fns rma fn).fn_blocks
Proof
  simp[ircf_transform_function_def] >> pairarg_tac >>
  simp[]
QED

Theorem ricf_transform_function_with_blocks:
  ricf_transform_function rule fn_meta ctx_fns rma fn =
    fn with fn_blocks :=
      (ricf_transform_function rule fn_meta ctx_fns rma fn).fn_blocks
Proof
  simp[ricf_transform_function_def] >>
  qmatch_goalsub_abbrev_tac `OWHILE G step_fn (T, ctx0, fn)` >>
  Cases_on `OWHILE G step_fn (T, ctx0, fn)` >>
  simp[venomInstTheory.ir_function_component_equality] >>
  PairCases_on `x` >>
  mp_tac (WhileTheory.OWHILE_INV_IND
            |> INST_TYPE [alpha |-> ``:bool # icf_ctx # ir_function``]
            |> Q.INST [`P` |-> `\(c, ctx, cur_fn).
                                   ?bs. cur_fn = fn with fn_blocks := bs`]
            |> Q.SPECL [`G`, `step_fn`, `(T, ctx0, fn)`]) >>
  impl_tac
  >- (simp[venomInstTheory.ir_function_component_equality] >>
      rpt strip_tac >> PairCases_on `x` >>
      fs[Abbr `step_fn`, ricf_function_step_def, pairTheory.UNCURRY] >>
      rw[] >> simp[venomInstTheory.ir_function_component_equality]) >>
  disch_then (qspec_then `(x0, x1, x2)` mp_tac) >>
  rw[] >> simp[venomInstTheory.ir_function_accfupds]
QED
