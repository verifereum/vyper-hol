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

Triviality ricf_block_fold_static_carry:
  !indices start.
    (!state idx.
      P (SND state) ==>
      P (SND (advance state idx)) /\
      MAP (\i. i.inst_id) (SND (SND (advance state idx))).bb_instructions =
        MAP (\i. i.inst_id) (SND (SND state)).bb_instructions /\
      o2_static_list_carry (SND (SND state)).bb_instructions
        (SND (SND (advance state idx))).bb_instructions) /\
    P (SND start) ==>
    P (SND (FOLDL advance start indices)) /\
    MAP (\i. i.inst_id) (SND (SND (FOLDL advance start indices))).bb_instructions =
      MAP (\i. i.inst_id) (SND (SND start)).bb_instructions /\
    o2_static_list_carry (SND (SND start)).bb_instructions
      (SND (SND (FOLDL advance start indices))).bb_instructions
Proof
  Induct >- simp[] >> pure_rewrite_tac[FOLDL] >> rpt gen_tac >> strip_tac >>
  qpat_assum `!st idx. P (SND st) ==> _`
    (qspecl_then [`start`, `h`] (fn th =>
      qpat_assum `P (SND start)` (strip_assume_tac o MATCH_MP th))) >>
  qpat_x_assum `!st. _ ==> P (SND (FOLDL advance st indices)) /\ _`
    (qspec_then `advance start h` mp_tac) >>
  impl_tac >- simp[] >>
  strip_tac >> simp[] >> irule o2_static_list_carry_trans >>
  goal_assum (drule_at Any) >> simp[]
QED

Triviality ricf_block_static_carry:
  ctx.icf_dfg = dfg_build_function (fn with fn_blocks := pre ++ [bb] ++ post) /\
  ALL_DISTINCT (MAP (\i. i.inst_id)
    (fn_insts (fn with fn_blocks := pre ++ [bb] ++ post))) ==>
  (FST (SND (ricf_pass_block rule ctx fn pre post bb))).icf_dfg =
      dfg_build_function (fn with fn_blocks :=
        pre ++ [SND (SND (ricf_pass_block rule ctx fn pre post bb))] ++ post) /\
  MAP (\i. i.inst_id) (SND (SND (ricf_pass_block rule ctx fn pre post bb))).bb_instructions =
    MAP (\i. i.inst_id) bb.bb_instructions /\
  o2_static_list_carry bb.bb_instructions
    (SND (SND (ricf_pass_block rule ctx fn pre post bb))).bb_instructions
Proof
  simp[] >>
  strip_tac >>
  pure_rewrite_tac[ricf_pass_block_def, LET_THM] >> BETA_TAC >>
  qmatch_goalsub_abbrev_tac `FOLDL advance _ _` >>
  mp_tac (ricf_block_fold_static_carry
    |> Q.ISPECL [`COUNT_LIST (LENGTH bb.bb_instructions)`, `(F,ctx:icf_ctx,bb:basic_block)`]
    |> Q.INST [`advance` |-> `advance`, `P` |-> `\(c,b).
      c.icf_dfg = dfg_build_function (fn with fn_blocks := pre ++ [b] ++ post) /\
      ALL_DISTINCT (MAP (\i. i.inst_id)
        (fn_insts (fn with fn_blocks := pre ++ [b] ++ post)))`]) >>
  simp[] >> impl_tac
  >- (rpt gen_tac >> PairCases_on `state` >> simp[Abbr `advance`] >>
      IF_CASES_TAC >> simp[] >> IF_CASES_TAC >> simp[] >>
      Cases_on `ricf_try_forward rule state1
        (fn with fn_blocks := pre ++ [state2] ++ post) state2 idx` >> simp[] >>
      PairCases_on `x` >> simp[] >> strip_tac >>
      qabbrev_tac `edit = <| rfe_rule := rule; rfe_ctx := state1;
        rfe_live_fn := fn with fn_blocks := pre ++ [state2] ++ post;
        rfe_index := idx; rfe_source := x0; rfe_sites := x1 |>` >>
      `ricf_event_ok edit state2` by simp[Abbr `edit`, ricf_event_ok_def] >>
      `MEM state2 (fn with fn_blocks := pre ++ [state2] ++ post).fn_blocks` by simp[] >>
      `edit.rfe_ctx.icf_dfg = dfg_build_function (fn with fn_blocks :=
        pre ++ [state2] ++ post)` by simp[Abbr `edit`] >>
      drule_all ricf_live_event_static_carry >> strip_tac >>
      mp_tac (Q.INST [`e` |-> `edit`, `bb` |-> `state2`] ricf_event_ids) >>
      strip_tac >>
      `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts
         (fn with fn_blocks := pre ++ [ricf_event_apply edit state2] ++ post)))` by
        fs[fn_insts_def, passSimulationProofsTheory.fn_insts_blocks_flat,
           MAP_APPEND, FLAT_APPEND] >>
      fs[Abbr `edit`, ricf_event_apply_def, ricf_event_source_def]) >>
  qabbrev_tac `result = FOLDL advance (F,ctx,bb) (COUNT_LIST (LENGTH bb.bb_instructions))` >>
  PairCases_on `result` >>
  simp[]
QED

Overload ricf_advance[local] =
  ``\rule fn (changed,ctx,acc) k.
    let (c,ctx',bb') = ricf_pass_block rule ctx fn acc (DROP (k+1) fn.fn_blocks)
      (EL k fn.fn_blocks) in
    (changed \/ c,ctx',acc ++ [bb'])``

Triviality ricf_step_fold_static_carry:
  !n k acc ctx changed result.
    k + n = LENGTH fn.fn_blocks /\
    ctx.icf_dfg = dfg_build_function (fn with fn_blocks := acc ++ DROP k fn.fn_blocks) /\
    ALL_DISTINCT (MAP (\i. i.inst_id)
      (fn_insts (fn with fn_blocks := acc ++ DROP k fn.fn_blocks))) /\
    FOLDL (ricf_advance rule fn) (changed,ctx,acc)
      (GENLIST (\j. k+j) n) = result ==>
    (FST (SND result)).icf_dfg =
      dfg_build_function (fn with fn_blocks := SND (SND result)) /\
    MAP (\i. i.inst_id) (fn_insts_blocks (SND (SND result))) =
      MAP (\i. i.inst_id) (fn_insts_blocks (acc ++ DROP k fn.fn_blocks)) /\
    o2_static_list_carry (fn_insts_blocks (acc ++ DROP k fn.fn_blocks))
      (fn_insts_blocks (SND (SND result)))
Proof
  Induct >- simp[] >>
  rpt gen_tac >> strip_tac >>
  `DROP k fn.fn_blocks = EL k fn.fn_blocks :: DROP (SUC k) fn.fn_blocks` by
    (irule DROP_CONS_EL >> decide_tac) >>
  Cases_on `ricf_pass_block rule ctx fn acc (DROP (k+1) fn.fn_blocks) (EL k fn.fn_blocks)` >>
  PairCases_on `r` >>
  rename1 `ricf_pass_block _ _ _ _ _ _ = (bc,next_ctx,new_bb)` >>
  mp_tac (Q.INST [`bb` |-> `EL k fn.fn_blocks`, `pre` |-> `acc`,
    `post` |-> `DROP (k+1) fn.fn_blocks`] ricf_block_static_carry) >>
  simp[GSYM ADD1] >> impl_tac >- (pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> gvs[]) >> strip_tac >>
  `MAP (\i. i.inst_id) (fn_insts_blocks ((acc ++ [new_bb]) ++ DROP (SUC k) fn.fn_blocks)) =
     MAP (\i. i.inst_id) (fn_insts_blocks (acc ++ DROP k fn.fn_blocks))` by
    simp[passSimulationProofsTheory.fn_insts_blocks_flat, MAP_APPEND, FLAT_APPEND] >>
  `o2_static_list_carry (fn_insts_blocks (acc ++ DROP k fn.fn_blocks))
     (fn_insts_blocks ((acc ++ [new_bb]) ++ DROP (SUC k) fn.fn_blocks))` by
    (simp[passSimulationProofsTheory.fn_insts_blocks_flat, MAP_APPEND, FLAT_APPEND] >>
     irule o2_static_list_carry_append >> simp[] >>
     irule o2_static_list_carry_append >> simp[]) >>
  `GENLIST (\j. k + j) (SUC n) =
     k :: GENLIST (\j. SUC k + j) n` by
    (simp[GENLIST_CONS, combinTheory.o_DEF, ADD_CLAUSES] >>
     simp[LIST_EQ_REWRITE, EL_GENLIST] >> decide_tac) >>
  qpat_x_assum `FOLDL _ _ _ = result` mp_tac >> simp[] >>
  strip_tac >>
  first_x_assum (qspecl_then
    [`SUC k`, `acc ++ [new_bb]`, `next_ctx`, `changed \/ bc`, `result`] mp_tac) >>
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
  ricf_function_step rule ctx fn = (changed,next_ctx,out) ==>
  next_ctx.icf_dfg = dfg_build_function out /\
  MAP (\i. i.inst_id) (fn_insts out) = MAP (\i. i.inst_id) (fn_insts fn) /\
  o2_static_list_carry (fn_insts fn) (fn_insts out)
Proof
  simp[ricf_function_step_def, LET_THM] >> pairarg_tac >> simp[] >>
  strip_tac >>
  `GENLIST (\j. 0 + j) (LENGTH fn.fn_blocks) = COUNT_LIST (LENGTH fn.fn_blocks)` by
    simp[COUNT_LIST_GENLIST, LIST_EQ_REWRITE, EL_GENLIST, combinTheory.I_THM] >>
  mp_tac (Q.SPECL [`LENGTH fn.fn_blocks`, `0`, `[]:basic_block list`,
    `ctx:icf_ctx`, `F`, `(changed',ctx',new_blocks)`] ricf_step_fold_static_carry) >>
  gvs[fn_insts_def]
QED

Theorem ricf_transform_static_carry:
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn)) ==>
  o2_static_list_carry (fn_insts fn) (fn_insts (ricf_transform_function rule meta fns rma fn))
Proof
  strip_tac >> simp[ricf_transform_function_def] >>
  qmatch_goalsub_abbrev_tac `OWHILE G step_fn (T, ctx0, fn)` >>
  Cases_on `OWHILE G step_fn (T, ctx0, fn)` >> simp[] >>
  PairCases_on `x` >> simp[] >>
  mp_tac (WhileTheory.OWHILE_INV_IND
    |> INST_TYPE [alpha |-> ``:bool # icf_ctx # ir_function``]
    |> Q.INST [`P` |-> `\(changed, ctx, cur).
      ctx.icf_dfg = dfg_build_function cur /\
      MAP (\i. i.inst_id) (fn_insts cur) = MAP (\i. i.inst_id) (fn_insts fn) /\
      o2_static_list_carry (fn_insts fn) (fn_insts cur)`]
    |> Q.SPECL [`G`, `step_fn`, `(T,ctx0,fn)`]) >>
  impl_tac
  >- (simp[Abbr `ctx0`, icf_build_ctx_def] >> rpt strip_tac >>
      PairCases_on `x` >> fs[Abbr `step_fn`] >>
      rename1 `cur_ctx.icf_dfg = dfg_build_function cur` >>
      `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts cur))` by simp[] >>
      Cases_on `ricf_function_step rule cur_ctx cur` >> PairCases_on `r` >>
      simp[] >> drule_all ricf_function_step_static_carry >>
      simp[] >> metis_tac[o2_static_list_carry_trans]) >>
  disch_then (qspec_then `(x0,x1,x2)` mp_tac) >> simp[]
QED
