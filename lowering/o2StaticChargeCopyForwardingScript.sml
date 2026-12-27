Theory o2StaticChargeCopyForwarding
Ancestors
  o2StaticChargeTransform internalReturnCopyFwdDefs readonlyInvokeCopyFwdDefs
  invokeCopyFwdCommonDefs readonlyInvokeCopyFwdPlan
  venomInst vyperCompiler passSharedDefs
  indexedLists list rich_list arithmetic pair While

Triviality ircf_try_forward_static_carry:
  ircf_try_forward ctx bb k = SOME insts ==>
  o2_static_list_carry bb.bb_instructions insts
Proof
  strip_tac >> drule ircf_try_forward_update >> strip_tac >>
  simp[] >> irule o2_static_list_carry_mapi >> rpt strip_tac >> BETA_TAC >>
  IF_CASES_TAC >- simp[o2_static_list_carry_def, mk_nop_inst_def] >>
  IF_CASES_TAC >> simp[] >>
  rw[o2_static_list_carry_def] >> gvs[alloca_size_def]
QED

Triviality block_fold_static_carry:
  !indices start.
  (!state i.
    o2_static_list_carry (SND (SND state)).bb_instructions
      (SND (SND (advance state i))).bb_instructions) ==>
    o2_static_list_carry (SND (SND start)).bb_instructions
      (SND (SND (FOLDL advance start indices))).bb_instructions
Proof
  Induct >> simp[] >>
  metis_tac[o2_static_list_carry_trans]
QED

Triviality ircf_block_static_carry:
  o2_static_list_carry bb.bb_instructions
    (SND (SND (ircf_transform_block ctx fn pre post bb))).bb_instructions
Proof
  pure_rewrite_tac[ircf_transform_block_def, LET_THM] >> BETA_TAC >>
  irule (block_fold_static_carry
         |> Q.ISPECL [`COUNT_LIST (LENGTH bb.bb_instructions)`, `(F,ctx:icf_ctx,bb:basic_block)`]
         |> SIMP_RULE (srw_ss()) []) >>
  rpt gen_tac >> PairCases_on `state` >> simp[] >>
  IF_CASES_TAC >> simp[] >> IF_CASES_TAC >> simp[] >>
  Cases_on `ircf_try_forward state1 state2 i` >>
  simp[] >> metis_tac[ircf_try_forward_static_carry]
QED

Triviality fold_blocks_static_carry:
  !indices changed ctx acc.
    (!ctx acc k. MEM k indices ==>
      o2_static_list_carry (block_at k).bb_instructions
        (SND (SND (rewrite ctx acc k))).bb_instructions) ==>
    o2_static_list_carry (fn_insts_blocks (acc ++ MAP block_at indices))
      (fn_insts_blocks (SND (SND (FOLDL (\(c, ctx, acc) k.
        (\(c', ctx', bb'). (c \/ c', ctx', acc ++ [bb'])) (rewrite ctx acc k))
        (changed, ctx, acc) indices))))
Proof
  Induct >> simp[] >> rpt strip_tac >>
  Cases_on `rewrite ctx acc h` >> PairCases_on `r` >> simp[] >>
  irule o2_static_list_carry_trans >>
  qexists_tac `fn_insts_blocks ((acc ++ [r1]) ++ MAP block_at indices)` >>
  reverse conj_tac
  >- (first_x_assum irule >> metis_tac[]) >>
  simp[passSimulationProofsTheory.fn_insts_blocks_flat, MAP_APPEND, FLAT_APPEND] >>
  irule o2_static_list_carry_append >> simp[] >>
  irule o2_static_list_carry_append >> simp[] >>
  first_x_assum (qspecl_then [`ctx`, `acc`, `h`] mp_tac) >> simp[]
QED

Theorem ircf_transform_static_carry:
  o2_static_list_carry (fn_insts fn) (fn_insts (ircf_transform_function meta fns rma fn))
Proof
  simp[ircf_transform_function_def] >> pairarg_tac >> simp[fn_insts_def] >>
  mp_tac (Q.ISPECL [`COUNT_LIST (LENGTH fn.fn_blocks)`, `F`,
    `icf_build_ctx meta fns rma fn`, `[]:basic_block list`]
    fold_blocks_static_carry
    |> Q.INST [`block_at` |-> `\k. EL k fn.fn_blocks`, `rewrite` |->
       `\ctx pre k. ircf_transform_block ctx fn pre (DROP (k+1) fn.fn_blocks)
          (EL k fn.fn_blocks)`]) >>
  `MAP (\k. EL k fn.fn_blocks) (COUNT_LIST (LENGTH fn.fn_blocks)) = fn.fn_blocks` by
    simp[LIST_EQ_REWRITE, LENGTH_COUNT_LIST, EL_MAP, EL_COUNT_LIST] >>
  simp[ircf_block_static_carry]
QED

Triviality ricf_inst_edit_static_carry:
  !is js. LIST_REL ricf_inst_edit is js ==> o2_static_list_carry is js
Proof
  Induct >> Cases_on `js` >> simp[] >> rpt strip_tac >>
  rename1 `ricf_inst_edit i j` >>
  mp_tac (Q.INST [`head` |-> `[j]`, `i` |-> `i`, `rest` |-> `is`, `tail` |-> `t`]
    o2_static_list_carry_cons) >> simp[] >> disch_then irule >> simp[] >>
  gvs[ricf_inst_edit_def, o2_static_list_carry_def]
QED

Triviality ricf_live_event_static_carry:
  ricf_event_ok ev bb /\ MEM bb live.fn_blocks /\
  ev.rfe_ctx.icf_dfg = dfg_build_function live /\
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts live)) ==>
  o2_static_list_carry bb.bb_instructions (ricf_event_apply ev bb).bb_instructions
Proof
  strip_tac >>
  `ricf_block_edit bb (ricf_event_apply ev bb)` by
    (irule ricf_event_block_edit >> simp[] >> rpt strip_tac >>
     drule_all ricf_event_sites_function >> strip_tac >>
     `MEM (EL i bb.bb_instructions) (fn_insts live)` by
       (simp[fn_insts_def] >> irule fmp_fn_insts_blocks_intro >>
        qexists_tac `bb` >> simp[EL_MEM]) >>
     `ri = EL i bb.bb_instructions` by
       (gvs[MEM_EL] >> gvs[EL_ALL_DISTINCT_EL_EQ, EL_MAP] >> metis_tac[]) >>
     gvs[]) >>
  fs[ricf_block_edit_def] >> metis_tac[ricf_inst_edit_static_carry]
QED

Triviality ricf_block_static_carry:
  ctx.icf_dfg = dfg_build_function (fn with fn_blocks := pre ++ [bb] ++ post) /\
  ALL_DISTINCT (MAP (\i. i.inst_id)
    (fn_insts (fn with fn_blocks := pre ++ [bb] ++ post))) /\
  ricf_pass_block rule ctx fn pre post bb = SOME (changed,ctx',bb') ==>
  ctx'.icf_dfg =
    dfg_build_function (fn with fn_blocks := pre ++ [bb'] ++ post) /\
  MAP (\i. i.inst_id) bb'.bb_instructions = MAP (\i. i.inst_id) bb.bb_instructions /\
  o2_static_list_carry bb.bb_instructions bb'.bb_instructions
Proof
  strip_tac >>
  qpat_x_assum `ricf_pass_block _ _ _ _ _ _ = _` mp_tac >>
  pure_rewrite_tac[ricf_pass_block_def, LET_THM] >> BETA_TAC >>
  qmatch_goalsub_abbrev_tac `FOLDL advance start indices` >>
  qabbrev_tac `ok = OPTION_ALL (\(_ : bool,c,b).
    c.icf_dfg = dfg_build_function (fn with fn_blocks := pre ++ [b] ++ post) /\
    MAP (\i. i.inst_id) b.bb_instructions = MAP (\i. i.inst_id) bb.bb_instructions /\
    o2_static_list_carry bb.bb_instructions b.bb_instructions)` >>
  qsuff_tac `ok (FOLDL advance start indices)` >- (strip_tac >> strip_tac >> fs[Abbr `ok`]) >>
  qspecl_then [`ok`, `advance`, `advance`, `indices`, `start`]
    mp_tac FOLDL_CONG_invariant >>
  impl_tac >-
    (simp[Abbr `ok`, Abbr `start`, Abbr `advance`, optionTheory.FORALL_OPTION, FORALL_PROD] >>
      rpt strip_tac >>
      qmatch_goalsub_rename_tac `ricf_try_forward rule state1 _ state2 idx` >>
      IF_CASES_TAC >- simp[] >> IF_CASES_TAC >- simp[] >>
      Cases_on `ricf_try_forward rule state1
        (fn with fn_blocks := pre ++ [state2] ++ post) state2 idx` >> simp[] >>
      rename1 `ricf_try_forward _ _ _ _ _ = SOME attempt` >>
      Cases_on `attempt` >> simp[] >>
      rename1 `ricf_try_forward _ _ _ _ _ = SOME (SOME x)` >>
      PairCases_on `x` >> simp[] >>
      qabbrev_tac `edit = <| rfe_rule := rule; rfe_ctx := state1;
        rfe_live_fn := fn with fn_blocks := pre ++ [state2] ++ post;
        rfe_index := idx; rfe_source := x0; rfe_sites := x1 |>` >>
      `ricf_event_ok edit state2` by simp[Abbr `edit`, ricf_event_ok_def] >>
      `MEM state2 (fn with fn_blocks := pre ++ [state2] ++ post).fn_blocks` by simp[] >>
      `edit.rfe_ctx.icf_dfg = dfg_build_function (fn with fn_blocks :=
        pre ++ [state2] ++ post)` by simp[Abbr `edit`] >>
      `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts
         (fn with fn_blocks := pre ++ [state2] ++ post)))` by
        fs[fn_insts_def, passSimulationProofsTheory.fn_insts_blocks_flat,
           MAP_APPEND, FLAT_APPEND] >>
      drule_all ricf_live_event_static_carry >> strip_tac >>
      mp_tac (Q.INST [`e` |-> `edit`, `bb` |-> `state2`] ricf_event_ids) >>
      fs[Abbr `edit`, ricf_event_apply_def, ricf_event_source_def] >>
      metis_tac[o2_static_list_carry_trans]) >>
  simp[]
QED

Overload ricf_advance[local] =
  ``\rule fn acc k. OPTION_BIND acc (\(changed,ctx,bbs).
      OPTION_MAP (\(c,ctx',bb'). (changed \/ c,ctx',bbs ++ [bb']))
        (ricf_pass_block rule ctx fn bbs (DROP (k+1) fn.fn_blocks)
          (EL k fn.fn_blocks)))``

Triviality ricf_step_fold_static_carry:
  !n k acc ctx changed changed' ctx' bbs'.
    k + n = LENGTH fn.fn_blocks /\
    ctx.icf_dfg = dfg_build_function (fn with fn_blocks := acc ++ DROP k fn.fn_blocks) /\
    ALL_DISTINCT (MAP (\i. i.inst_id)
      (fn_insts (fn with fn_blocks := acc ++ DROP k fn.fn_blocks))) /\
    FOLDL (ricf_advance rule fn) (SOME (changed,ctx,acc))
      (GENLIST (\j. k+j) n) = SOME (changed',ctx',bbs') ==>
    ctx'.icf_dfg = dfg_build_function (fn with fn_blocks := bbs') /\
    MAP (\i. i.inst_id) (fn_insts_blocks bbs') =
      MAP (\i. i.inst_id) (fn_insts_blocks (acc ++ DROP k fn.fn_blocks)) /\
    o2_static_list_carry (fn_insts_blocks (acc ++ DROP k fn.fn_blocks))
      (fn_insts_blocks bbs')
Proof
  `!is. FOLDL (ricf_advance rule fn) NONE is = NONE` by (Induct >> simp[]) >>
  Induct >- simp[] >>
  rpt gen_tac >> strip_tac >>
  `GENLIST (\j. k + j) (SUC n) =
     k :: GENLIST (\j. SUC k + j) n` by
    (simp[GENLIST_CONS, combinTheory.o_DEF, ADD_CLAUSES] >>
     simp[LIST_EQ_REWRITE, EL_GENLIST] >> decide_tac) >>
  `DROP k fn.fn_blocks = EL k fn.fn_blocks :: DROP (SUC k) fn.fn_blocks` by
    (irule DROP_CONS_EL >> decide_tac) >>
  Cases_on `ricf_pass_block rule ctx fn acc (DROP (k+1) fn.fn_blocks) (EL k fn.fn_blocks)` >>
  gvs[] >>
  rename1 `ricf_pass_block _ _ _ _ _ _ = SOME result` >>
  PairCases_on `result` >>
  rename1 `ricf_pass_block _ _ _ _ _ _ = SOME (bc,next_ctx,new_bb)` >>
  mp_tac (Q.INST [`bb` |-> `EL k fn.fn_blocks`, `pre` |-> `acc`,
    `post` |-> `DROP (k+1) fn.fn_blocks`, `ctx'` |-> `next_ctx`,
    `changed` |-> `bc`, `bb'` |-> `new_bb`] ricf_block_static_carry) >>
  simp[GSYM ADD1] >> impl_tac >- (pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> gvs[]) >> strip_tac >>
  `MAP (\i. i.inst_id) (fn_insts_blocks ((acc ++ [new_bb]) ++ DROP (SUC k) fn.fn_blocks)) =
     MAP (\i. i.inst_id) (fn_insts_blocks (acc ++ DROP k fn.fn_blocks))` by
    simp[passSimulationProofsTheory.fn_insts_blocks_flat, MAP_APPEND, FLAT_APPEND] >>
  `o2_static_list_carry (fn_insts_blocks (acc ++ DROP k fn.fn_blocks))
     (fn_insts_blocks ((acc ++ [new_bb]) ++ DROP (SUC k) fn.fn_blocks))` by
    (simp[passSimulationProofsTheory.fn_insts_blocks_flat, MAP_APPEND, FLAT_APPEND] >>
     irule o2_static_list_carry_append >> simp[] >>
     irule o2_static_list_carry_append >> simp[]) >>
  first_x_assum (qspecl_then
    [`SUC k`, `acc ++ [new_bb]`, `next_ctx`, `changed \/ bc`, `changed'`,
     `ctx'`, `bbs'`] mp_tac) >>
  impl_tac
  >- (fs[fn_insts_def] >> pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> rpt conj_tac >> gvs[] >> decide_tac) >>
  strip_tac >> simp[] >> irule o2_static_list_carry_trans >>
  qexists_tac `fn_insts_blocks ((acc ++ [new_bb]) ++ DROP (SUC k) fn.fn_blocks)` >>
  qpat_x_assum `o2_static_list_carry (fn_insts_blocks (acc ++ DROP k fn.fn_blocks)) _`
    mp_tac >> simp[]
QED

Triviality ricf_function_step_static_carry:
  ctx.icf_dfg = dfg_build_function fn /\
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn)) /\
  ricf_function_step rule ctx fn = SOME (changed,next_ctx,out) ==>
  next_ctx.icf_dfg = dfg_build_function out /\
  MAP (\i. i.inst_id) (fn_insts out) = MAP (\i. i.inst_id) (fn_insts fn) /\
  o2_static_list_carry (fn_insts fn) (fn_insts out)
Proof
  simp[ricf_function_step_def, optionTheory.OPTION_MAP_EQ_SOME, FORALL_PROD] >>
  strip_tac >>
  rename1 `FOLDL _ _ _ = SOME result` >> PairCases_on `result` >> gvs[] >>
  rename1 `FOLDL _ _ _ = SOME (changed,next_ctx,new_blocks)` >>
  `GENLIST (\j. 0 + j) (LENGTH fn.fn_blocks) = COUNT_LIST (LENGTH fn.fn_blocks)` by
    simp[COUNT_LIST_GENLIST, LIST_EQ_REWRITE, EL_GENLIST, combinTheory.I_THM] >>
  mp_tac (Q.SPECL [`LENGTH fn.fn_blocks`, `0`, `[]:basic_block list`,
    `ctx:icf_ctx`, `F`, `changed`, `next_ctx`, `new_blocks`]
    ricf_step_fold_static_carry) >>
  gvs[fn_insts_def]
QED

Theorem ricf_transform_static_carry:
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn)) /\
  ricf_transform_function rule meta fns rma fn = SOME fn' ==>
  o2_static_list_carry (fn_insts fn) (fn_insts fn')
Proof
  strip_tac >>
  qpat_x_assum `ricf_transform_function _ _ _ _ _ = _` mp_tac >>
  simp[ricf_transform_function_def] >>
  qmatch_goalsub_abbrev_tac `OWHILE G step_fn start` >>
  Cases_on `OWHILE G step_fn start` >> simp[] >>
  rename1 `OWHILE G step_fn start = SOME result` >>
  Cases_on `result` >> simp[] >>
  rename1 `OWHILE G step_fn start = SOME (SOME final)` >>
  PairCases_on `final` >> simp[] >>
  mp_tac (WhileTheory.OWHILE_INV_IND
    |> INST_TYPE [alpha |-> ``:(bool # icf_ctx # ir_function) option``]
    |> Q.INST [`P` |-> `OPTION_ALL (\(changed, ctx, cur).
      ctx.icf_dfg = dfg_build_function cur /\
      MAP (\i. i.inst_id) (fn_insts cur) = MAP (\i. i.inst_id) (fn_insts fn) /\
      o2_static_list_carry (fn_insts fn) (fn_insts cur))`]
    |> Q.SPECL [`G`, `step_fn`, `start`]) >>
  impl_tac
  >- (simp[Abbr `start`, icf_build_ctx_def, Abbr `step_fn`,
           optionTheory.FORALL_OPTION, FORALL_PROD] >> rpt strip_tac >>
      qmatch_goalsub_rename_tac `ricf_function_step rule cur_ctx cur` >>
      `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts cur))` by simp[] >>
      Cases_on `ricf_function_step rule cur_ctx cur` >> simp[] >>
      rename1 `ricf_function_step _ _ _ = SOME next` >>
      PairCases_on `next` >> simp[] >>
      drule_all ricf_function_step_static_carry >> simp[] >>
      metis_tac[o2_static_list_carry_trans]) >>
  disch_then (qspec_then `SOME (final0,final1,final2)` mp_tac) >> simp[]
QED
