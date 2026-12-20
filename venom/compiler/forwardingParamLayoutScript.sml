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

Theorem list_rel_carry[local]:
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
  simp[ircf_try_forward_def] >> strip_tac >>
  gvs[AllCaseEqs()] >> simp[EL_MAPi] >> rw[] >>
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
  ricf_try_forward ctx bb k = SOME (sv,sites) ==>
  !p. MEM p sites ==> SND p <> 0
Proof
  strip_tac >> PairCases >>
  mp_tac (Q.INST [`e` |-> `<|rfe_ctx := ctx; rfe_index := k;
      rfe_source := sv; rfe_sites := sites|>`, `ri` |-> `p0`, `p` |-> `p1`] ricf_event_sites_readonly) >>
  simp[ricf_event_ok_def, icf_is_readonly_op_def]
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
  (!acc k. ^param_lits (SND acc).bb_instructions ==>
     ^list_carry (SND acc).bb_instructions (SND (advance_block acc k)).bb_instructions) ==>
  !ks acc. ^param_lits (SND acc).bb_instructions ==>
    ^list_carry (SND acc).bb_instructions
      (SND (FOLDL advance_block acc ks)).bb_instructions
Proof
  strip_tac >> Induct >> simp[] >>
  rpt gen_tac >> strip_tac >>
  `^list_carry (SND acc).bb_instructions (SND (advance_block acc h)).bb_instructions` by metis_tac[] >>
  `^param_lits (SND (advance_block acc h)).bb_instructions` by
    metis_tac[BETA_RULE carry_literals] >>
  first_x_assum drule >> simp[] >> metis_tac[]
QED

Theorem ircf_block_carry[local]:
  ^param_lits bb.bb_instructions ==>
  ^list_carry bb.bb_instructions (SND (ircf_transform_block ctx bb)).bb_instructions
Proof
  strip_tac >> simp[ircf_transform_block_def] >>
  qmatch_goalsub_abbrev_tac `FOLDL advance_block (F,bb) ks` >>
  mp_tac (forwarding_block_fold_carry |> INST_TYPE [alpha |-> ``:bool``, beta |-> ``:num``]
      |> Q.INST [`advance_block` |-> `advance_block`]) >>
  impl_tac
  >- (PairCases >> simp[Abbr `advance_block`] >> rpt strip_tac >>
      rpt (CASE_TAC >> simp[]) >> metis_tac[BETA_RULE ircf_try_carry]) >>
  disch_then (qspecl_then [`ks`, `(F,bb)`] mp_tac) >> fs[]
QED

Theorem ricf_block_carry[local]:
  ^param_lits bb.bb_instructions ==>
  ^list_carry bb.bb_instructions (SND (ricf_pass_block ctx bb)).bb_instructions
Proof
  strip_tac >> simp[ricf_pass_block_def] >>
  qmatch_goalsub_abbrev_tac `FOLDL advance_block (F,bb) ks` >>
  mp_tac (forwarding_block_fold_carry |> INST_TYPE [alpha |-> ``:bool``, beta |-> ``:num``]
      |> Q.INST [`advance_block` |-> `advance_block`]) >>
  impl_tac
  >- (PairCases >> simp[Abbr `advance_block`] >> rpt gen_tac >> strip_tac >>
      rpt (CASE_TAC >> simp[]) >>
      irule (BETA_RULE ricf_apply_carry) >> simp[] >> metis_tac[ricf_try_sites_nonzero]) >>
  disch_then (qspecl_then [`ks`, `(F,bb)`] mp_tac) >> fs[]
QED

Theorem layout_map_blocks[local]:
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

Theorem clear_nops_carry[local]:
  !xs. ^list_carry xs (FILTER (\i. i.inst_opcode <> NOP) xs)
Proof
  BETA_TAC >> Induct >> simp[dropWhile_def, no_param_insts_def] >>
  gen_tac >> Cases_on `h.inst_opcode = NOP` >> gvs[is_param_opcode_def] >>
  rw[] >> fs[EVERY_FILTER, no_param_insts_def, EVERY_MEM] >> metis_tac[]
QED

Theorem clear_nops_layout[local]:
  param_layout_ok f ==> param_layout_ok (clear_nops_function f)
Proof
  simp[clear_nops_function_def] >> strip_tac >>
  irule layout_map_blocks >> simp[clear_nops_block_def, BETA_RULE clear_nops_carry]
QED

Theorem ircf_transform_param_layout:
  param_layout_ok fn ==> param_layout_ok (ircf_transform_function fn_meta fns rma fn)
Proof
  strip_tac >> simp[ircf_transform_function_def] >>
  qmatch_goalsub_abbrev_tac `FOLDL g (F,[]) fn.fn_blocks` >>
  Cases_on `FOLDL g (F,[]) fn.fn_blocks` >> simp[] >>
  `r = MAP (\bb. SND (ircf_transform_block
      (icf_build_ctx fn_meta fns rma fn) bb)) fn.fn_blocks` by
    (qspecl_then [`ircf_transform_block (icf_build_ctx fn_meta fns rma fn)`,
      `fn.fn_blocks`, `F`, `[]`] mp_tac FOLDL_block_pass_SND >>
     fs[Abbr `g`, pairTheory.UNCURRY]) >>
  `param_layout_ok (fn with fn_blocks := r)` by
    (simp[] >> irule layout_map_blocks >> simp[BETA_RULE ircf_block_carry]) >>
  rw[clear_nops_layout]
QED

Theorem ricf_step_param_layout[local]:
  param_layout_ok fn ==> param_layout_ok (SND (ricf_function_step ctx fn))
Proof
  strip_tac >> simp[ricf_function_step_def] >>
  qmatch_goalsub_abbrev_tac `FOLDL g (F,[]) fn.fn_blocks` >>
  Cases_on `FOLDL g (F,[]) fn.fn_blocks` >> simp[] >>
  `r = MAP (\bb. SND (ricf_pass_block ctx bb)) fn.fn_blocks` by
    (qspecl_then [`ricf_pass_block ctx`, `fn.fn_blocks`, `F`, `[]`]
       mp_tac FOLDL_block_pass_SND >> fs[Abbr `g`, pairTheory.UNCURRY]) >>
  simp[] >> irule layout_map_blocks >> simp[BETA_RULE ricf_block_carry]
QED

Theorem ricf_transform_param_layout:
  param_layout_ok fn ==> param_layout_ok (ricf_transform_function fn_meta fns rma fn)
Proof
  strip_tac >> simp[ricf_transform_function_def] >>
  qmatch_goalsub_abbrev_tac `OWHILE G step_fn (T,ctx0,fn)` >>
  Cases_on `OWHILE G step_fn (T,ctx0,fn)` >> simp[] >>
  PairCases_on `x` >> simp[] >>
  mp_tac (OWHILE_INV_IND
    |> INST_TYPE [alpha |-> ``:bool # icf_ctx # ir_function``]
    |> Q.INST [`P` |-> `\(c,ctx,cur_fn). param_layout_ok cur_fn`]
    |> Q.SPECL [`G`, `step_fn`, `(T,ctx0,fn)`]) >>
  impl_tac
  >- (simp[] >> rpt strip_tac >> PairCases_on `x` >>
      rename1 `G (changed,current_ctx,current_fn)` >>
      simp[Abbr `step_fn`] >> Cases_on `ricf_function_step current_ctx current_fn` >>
      `param_layout_ok (SND (ricf_function_step current_ctx current_fn))` by
        (fs[] >> metis_tac[ricf_step_param_layout, SND]) >> gvs[] >> rw[] >> gvs[]) >>
  disch_then (qspec_then `(x0,x1,x2)` mp_tac) >>
  simp[] >> metis_tac[clear_nops_layout]
QED
