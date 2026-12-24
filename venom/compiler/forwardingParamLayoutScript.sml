Theory forwardingParamLayout
Ancestors
  paramLayout callLayoutDefs venomInst passSharedDefs internalReturnCopyFwdDefs
  readonlyInvokeCopyFwdDefs readonlyInvokeCopyFwdPlan invokeCopyFwdCommonDefs
  list rich_list indexedLists pair While

val param_filter = ``FILTER (\i. is_param_opcode i.inst_opcode)``;
val before_barrier = ``\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA``;
val param_lits = ``\xs. EVERY (\i. is_param_opcode i.inst_opcode ==>
  ?w. i.inst_operands = [Lit w]) xs``;
val inst_carry = ``\i j.
  (is_param_opcode i.inst_opcode <=> is_param_opcode j.inst_opcode) /\
  (is_param_opcode i.inst_opcode ==> j = i) /\
  (^before_barrier i <=> ^before_barrier j)``;
val list_carry = ``\xs ys. ^param_filter ys = ^param_filter xs /\
  (no_param_insts (dropWhile ^before_barrier xs) ==>
   no_param_insts (dropWhile ^before_barrier ys))``;
val block_carry = ``\bb bb'. ^param_lits bb.bb_instructions ==>
  ^list_carry bb.bb_instructions bb'.bb_instructions``;

Theorem param_insts_literals[local]:
  !xs k i. param_insts_from k xs /\ MEM i xs ==>
    ?w. i.inst_operands = [Lit w]
Proof
  Induct >> simp[param_insts_from_def, param_inst_at_def] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem canonical_filter_literals[local]:
  canonical_entry_params_from k (^param_filter xs) ==> ^param_lits xs
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`k`, `^param_filter xs`] canonical_entry_params_from_sound) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choosel_then [`users`, `fmp_params`, `retpc_params`, `suffix`]
    (map_every assume_tac o CONJUNCTS)) >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  `MEM i (^param_filter xs)` by simp[MEM_FILTER] >>
  `~MEM i suffix` by (fs[no_param_insts_def, EVERY_MEM] >> metis_tac[]) >>
  `MEM i (users ++ fmp_params ++ retpc_params)` by
    (qpat_x_assum `MEM i (FILTER _ _)` mp_tac >> simp[MEM_APPEND]) >>
  metis_tac[param_insts_literals]
QED

Theorem list_rel_carry:
  !xs ys. LIST_REL ^inst_carry xs ys ==> ^list_carry xs ys
Proof
  BETA_TAC >> Induct_on `xs` >> Cases_on `ys` >> simp[] >> rpt gen_tac >>
  strip_tac >> qpat_x_assum `!ys. LIST_REL _ _ ys ==> _` (qspec_then `t` mp_tac) >> simp[] >> strip_tac >>
  Cases_on `is_param_opcode h.inst_opcode` >> gvs[] >>
  fs[dropWhile_def, no_param_insts_def] >> rw[] >> fs[GSYM FILTER_EQ_NIL] >>
  metis_tac[]
QED

Theorem carry_literals[local]:
  ^param_lits xs /\ ^list_carry xs ys ==> ^param_lits ys
Proof
  simp[EVERY_MEM] >> strip_tac >> rpt strip_tac >>
  `MEM i (^param_filter ys)` by simp[MEM_FILTER] >>
  `MEM i (^param_filter xs)` by metis_tac[] >>
  fs[MEM_FILTER] >> metis_tac[]
QED

Theorem ircf_try_param_inst[local]:
  ircf_try_forward ctx bb k = SOME ys /\ i < LENGTH bb.bb_instructions /\ i <> k /\
  (EL i bb.bb_instructions).inst_operands = [Lit w] ==>
  EL i ys = EL i bb.bb_instructions
Proof
  strip_tac >> drule ircf_try_forward_update >> strip_tac >>
  gvs[EL_MAPi] >> rw[] >>
  simp[instruction_component_equality]
QED

Theorem ircf_try_carry[local]:
  ^param_lits bb.bb_instructions /\ ircf_try_forward ctx bb k = SOME ys ==>
  ^list_carry bb.bb_instructions ys
Proof
  BETA_TAC >> strip_tac >> irule (BETA_RULE list_rel_carry) >>
  drule ircf_try_forward_prefix_and_copy >> strip_tac >>
  drule ircf_try_forward_inst_fields >> strip_tac >>
  simp[LIST_REL_EL_EQN] >> gen_tac >> disch_tac >>
  Cases_on `n = k`
  >- gvs[mk_nop_inst_def, is_param_opcode_def] >>
  `(EL n ys).inst_opcode = (EL n bb.bb_instructions).inst_opcode` by metis_tac[] >>
  simp[] >> strip_tac >>
  `?w. (EL n bb.bb_instructions).inst_operands = [Lit w]` by
    (fs[EVERY_EL, is_param_opcode_def] >> metis_tac[]) >>
  metis_tac[ircf_try_param_inst]
QED

Theorem ricf_try_sites_nonzero[local]:
  ricf_try_forward rule ctx fn bb k = SOME (sv,sites) ==>
  !p. MEM p sites ==> SND p <> 0
Proof
  strip_tac >> PairCases >>
  mp_tac (Q.INST [`e` |-> `<|rfe_ctx := ctx; rfe_index := k;
      rfe_rule := rule; rfe_live_fn := fn; rfe_source := sv; rfe_sites := sites|>`,
      `ri` |-> `p0`, `p` |-> `p1`] ricf_event_sites_readonly) >>
  simp[ricf_event_ok_def, icf_is_readonly_user_op_def] >>
  Cases_on `icf_invoke_layout ctx.icf_functions p0` >> simp[] >>
  PairCases_on `x` >> simp[]
QED

Theorem ricf_apply_carry[local]:
  ^param_lits xs /\ k < LENGTH xs /\ (EL k xs).inst_opcode = MCOPY /\
  (!p. MEM p sites ==> SND p <> 0) ==>
  ^list_carry xs (ricf_apply_forward xs k src sites)
Proof
  BETA_TAC >> strip_tac >> irule (BETA_RULE list_rel_carry) >>
  simp[LIST_REL_EL_EQN, ricf_apply_forward_def, EL_MAPi] >>
  gen_tac >> disch_tac >> Cases_on `n = k`
  >- gvs[mk_nop_inst_def, is_param_opcode_def] >>
  Cases_on `FILTER (\(ri,pos). ri.inst_id = (EL n xs).inst_id) sites = []` >>
  simp[NULL_EQ] >> strip_tac >>
  `?w. (EL n xs).inst_operands = [Lit w]` by
    (fs[EVERY_EL] >> metis_tac[]) >>
  `~MEM 0 (MAP SND (FILTER (\(ri,pos). ri.inst_id = (EL n xs).inst_id) sites))` by
    (simp[MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
  simp[instruction_component_equality]
QED

Theorem forwarding_block_fold_carry[local]:
  (!acc : bool # icf_ctx # basic_block. !k : num.
    ^block_carry (SND (SND acc)) (SND (SND (advance_block acc k)))) ==>
  !ks acc. ^block_carry (SND (SND acc)) (SND (SND (FOLDL advance_block acc ks)))
Proof
  strip_tac >> Induct >> simp[] >>
  rpt gen_tac >> strip_tac >>
  `^list_carry (SND (SND acc)).bb_instructions
    (SND (SND (advance_block acc h))).bb_instructions` by metis_tac[] >>
  `^param_lits (SND (SND (advance_block acc h))).bb_instructions` by
    metis_tac[BETA_RULE carry_literals] >>
  first_x_assum (qspec_then `advance_block acc h` mp_tac) >> simp[] >> metis_tac[]
QED

Theorem ircf_block_carry[local]:
  ^block_carry bb (SND (SND (ircf_transform_block ctx fn pre post bb)))
Proof
  PURE_REWRITE_TAC[ircf_transform_block_def, LET_THM] >> BETA_TAC >>
  qmatch_goalsub_abbrev_tac `FOLDL advance (F,ctx,bb) ks` >>
  mp_tac (Q.INST [`advance_block` |-> `advance`] forwarding_block_fold_carry) >>
  impl_tac
  >- (rpt gen_tac >> PairCases_on `acc` >> simp[Abbr `advance`] >> strip_tac >>
      IF_CASES_TAC >- simp[] >> IF_CASES_TAC >- simp[] >>
      Cases_on `ircf_try_forward acc1 acc2 k` >> simp[] >>
      metis_tac[BETA_RULE ircf_try_carry]) >>
  disch_then (qspecl_then [`ks`, `(F,ctx,bb)`] mp_tac) >> simp[]
QED

Theorem ricf_block_carry[local]:
  ^block_carry bb (SND (SND (ricf_pass_block rule ctx fn pre post bb)))
Proof
  PURE_REWRITE_TAC[ricf_pass_block_def, LET_THM] >> BETA_TAC >>
  qmatch_goalsub_abbrev_tac `FOLDL advance (F,ctx,bb) ks` >>
  mp_tac (Q.INST [`advance_block` |-> `advance`] forwarding_block_fold_carry) >>
  impl_tac
  >- (rpt gen_tac >> PairCases_on `acc` >> simp[Abbr `advance`] >> strip_tac >>
      IF_CASES_TAC >- simp[] >> IF_CASES_TAC >- simp[] >>
      Cases_on `ricf_try_forward rule acc1
        (fn with fn_blocks := pre ++ [acc2] ++ post) acc2 k` >> simp[] >>
      PairCases_on `x` >> simp[] >> irule (BETA_RULE ricf_apply_carry) >>
      simp[] >> metis_tac[ricf_try_sites_nonzero]) >>
  disch_then (qspecl_then [`ks`, `(F,ctx,bb)`] mp_tac) >> simp[]
QED

Theorem layout_map_blocks:
  (!bb. MEM bb f.fn_blocks /\ ^param_lits bb.bb_instructions ==>
      ^list_carry bb.bb_instructions (edit bb).bb_instructions) /\
  param_layout_ok f ==>
  param_layout_ok (f with fn_blocks := MAP edit f.fn_blocks)
Proof
  Cases_on `f.fn_blocks` >> simp[param_layout_ok_def] >> strip_tac >>
  `^param_lits h.bb_instructions` by metis_tac[BETA_RULE canonical_filter_literals] >>
  `^list_carry h.bb_instructions (edit h).bb_instructions` by metis_tac[] >>
  simp[] >> fs[] >>
  fs[EVERY_MAP] >>
  fs[EVERY_MEM, no_param_insts_def, FILTER_EQ_NIL] >>
  simp[MEM_MAP, PULL_EXISTS] >> rpt gen_tac >> strip_tac >>
  rename1 `MEM bb t` >>
  `!i. MEM i bb.bb_instructions ==> ~is_param_opcode i.inst_opcode` by
    (qpat_assum `!bb. MEM bb t ==> _` drule >> simp[]) >>
  `^param_lits bb.bb_instructions` by simp[EVERY_MEM] >>
  `^param_filter (edit bb).bb_instructions = ^param_filter bb.bb_instructions` by
    (qpat_assum `!bb. _ /\ _ ==> _` (qspec_then `bb` mp_tac) >>
     fs[EVERY_MEM]) >>
  rpt strip_tac >>
  `MEM inst (^param_filter (edit bb).bb_instructions)` by simp[MEM_FILTER] >>
  `MEM inst (^param_filter bb.bb_instructions)` by metis_tac[] >>
  fs[MEM_FILTER] >> metis_tac[]
QED

Theorem no_params_carry[local]:
  ^block_carry bb bb' /\ no_param_insts bb.bb_instructions ==>
  no_param_insts bb'.bb_instructions
Proof
  BETA_TAC >> simp[no_param_insts_def, EVERY_MEM, GSYM FILTER_EQ_NIL] >>
  rpt strip_tac >>
  `^param_lits bb.bb_instructions` by
    fs[EVERY_MEM, FILTER_EQ_NIL] >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem layout_related_blocks[local]:
  param_layout_ok fn /\ LIST_REL ^block_carry fn.fn_blocks blocks ==>
  param_layout_ok (fn with fn_blocks := blocks)
Proof
  Cases_on `fn.fn_blocks` >> Cases_on `blocks` >> simp[param_layout_ok_def] >>
  rpt strip_tac >> fs[]
  >- metis_tac[BETA_RULE canonical_filter_literals]
  >- metis_tac[BETA_RULE canonical_filter_literals] >>
  simp[EVERY_EL] >> rpt strip_tac >>
  irule (BETA_RULE no_params_carry) >> qexists_tac `EL n t` >>
  qpat_x_assum `EVERY _ t` (mp_tac o REWRITE_RULE [EVERY_EL]) >>
  fs[LIST_REL_EL_EQN] >> simp[]
QED

val layout_carry = ``\src dst. param_layout_ok dst /\
  ^param_filter (fn_entry_insts dst) = ^param_filter (fn_entry_insts src)``

Triviality layout_related_blocks_with_params:
  param_layout_ok fn /\ LIST_REL ^block_carry fn.fn_blocks blocks ==>
  ^layout_carry fn (fn with fn_blocks := blocks)
Proof
  BETA_TAC >> strip_tac >> conj_tac >- metis_tac[layout_related_blocks] >>
  Cases_on `fn.fn_blocks` >> Cases_on `blocks` >>
  gvs[param_layout_ok_def, fn_entry_insts_def, entry_block_def] >>
  metis_tac[BETA_RULE canonical_filter_literals]
QED

Theorem forwarding_function_fold_carry[local]:
  !rewrite orig_block indices changed ctx old acc.
    (!ctx acc i. ^block_carry (orig_block i) (SND (SND (rewrite ctx acc i)))) ==>
    LIST_REL ^block_carry old acc ==>
    LIST_REL ^block_carry (old ++ MAP orig_block indices)
      (SND (SND (FOLDL (\(changed,ctx,acc) i.
        (\(changed',ctx',bb'). (changed \/ changed',ctx',acc ++ [bb']))
          (rewrite ctx acc i)) (changed,ctx,acc) indices)))
Proof
  rpt gen_tac >> disch_tac >>
  qid_spec_tac `acc` >> qid_spec_tac `old` >> qid_spec_tac `ctx` >>
  qid_spec_tac `changed` >> qid_spec_tac `indices` >>
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `result = rewrite ctx acc h` >> PairCases_on `result` >> simp[] >>
  `^block_carry (orig_block h) result2` by
    (qpat_assum `!ctx acc i. _` (qspecl_then [`ctx`, `acc`, `h`] mp_tac) >>
     qpat_assum `Abbrev _` (SUBST1_TAC o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     simp[]) >>
  first_x_assum
    (qspecl_then [`changed \/ result0`, `result1`, `old ++ [orig_block h]`, `acc ++ [result2]`] mp_tac) >>
  fs[APPEND_ASSOC_CONS]
QED

Theorem ircf_transform_entry_params:
  param_layout_ok fn ==> ^layout_carry fn (ircf_transform_function fn_meta fns rma fn)
Proof
  BETA_TAC >> strip_tac >> simp[ircf_transform_function_def] >> pairarg_tac >> simp[] >>
  irule (BETA_RULE layout_related_blocks_with_params) >> simp[] >>
  `MAP (\k. EL k fn.fn_blocks) (COUNT_LIST (LENGTH fn.fn_blocks)) = fn.fn_blocks` by
    (simp[MAP_COUNT_LIST] >> irule GENLIST_EL >> simp[]) >>
  mp_tac (Q.SPECL [
    `\ctx pre k. ircf_transform_block ctx fn pre
      (DROP (k + 1) fn.fn_blocks) (EL k fn.fn_blocks)`,
    `\k. EL k fn.fn_blocks`, `COUNT_LIST (LENGTH fn.fn_blocks)`,
    `F`, `icf_build_ctx fn_meta fns rma fn`, `[] : basic_block list`, `[] : basic_block list`]
    (INST_TYPE [alpha |-> ``:icf_ctx``, beta |-> ``:num``] forwarding_function_fold_carry)) >>
  simp[] >> impl_tac >- simp[BETA_RULE ircf_block_carry] >> simp[]
QED

Theorem ircf_transform_param_layout:
  param_layout_ok fn ==> param_layout_ok (ircf_transform_function fn_meta fns rma fn)
Proof
  metis_tac[BETA_RULE ircf_transform_entry_params]
QED

Triviality ricf_step_entry_params:
  param_layout_ok fn ==> ^layout_carry fn (SND (SND (ricf_function_step rule ctx fn)))
Proof
  BETA_TAC >> strip_tac >> simp[ricf_function_step_def] >> pairarg_tac >> simp[] >>
  irule (BETA_RULE layout_related_blocks_with_params) >> simp[] >>
  `MAP (\k. EL k fn.fn_blocks) (COUNT_LIST (LENGTH fn.fn_blocks)) = fn.fn_blocks` by
    (simp[MAP_COUNT_LIST] >> irule GENLIST_EL >> simp[]) >>
  mp_tac (Q.SPECL [
    `\ctx pre k. ricf_pass_block rule ctx fn pre
      (DROP (k + 1) fn.fn_blocks) (EL k fn.fn_blocks)`,
    `\k. EL k fn.fn_blocks`, `COUNT_LIST (LENGTH fn.fn_blocks)`,
    `F`, `ctx : icf_ctx`, `[] : basic_block list`, `[] : basic_block list`]
    (INST_TYPE [alpha |-> ``:icf_ctx``, beta |-> ``:num``] forwarding_function_fold_carry)) >>
  simp[] >> impl_tac >- simp[BETA_RULE ricf_block_carry] >> simp[]
QED

Theorem ricf_transform_entry_params:
  param_layout_ok fn ==> ^layout_carry fn (ricf_transform_function rule fn_meta fns rma fn)
Proof
  BETA_TAC >> strip_tac >> simp[ricf_transform_function_def] >>
  qmatch_goalsub_abbrev_tac `OWHILE G step_fn (T,ctx0,fn)` >>
  Cases_on `OWHILE G step_fn (T,ctx0,fn)` >> simp[] >>
  PairCases_on `x` >> simp[] >>
  mp_tac (OWHILE_INV_IND
    |> INST_TYPE [alpha |-> ``:bool # icf_ctx # ir_function``]
    |> Q.INST [`P` |-> `\(c,ctx,cur_fn). ^layout_carry fn cur_fn`]
    |> Q.SPECL [`G`, `step_fn`, `(T,ctx0,fn)`]) >>
  impl_tac
  >- (simp[] >> rpt strip_tac >> PairCases_on `x` >>
      fs[Abbr `step_fn`, pairTheory.UNCURRY] >>
      drule (BETA_RULE ricf_step_entry_params) >> strip_tac >> simp[]) >>
  disch_then (qspec_then `(x0,x1,x2)` mp_tac) >> simp[]
QED

Theorem ricf_transform_param_layout:
  param_layout_ok fn ==> param_layout_ok (ricf_transform_function rule fn_meta fns rma fn)
Proof
  metis_tac[BETA_RULE ricf_transform_entry_params]
QED
