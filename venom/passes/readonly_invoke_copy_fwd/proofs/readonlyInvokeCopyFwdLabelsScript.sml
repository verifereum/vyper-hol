Theory readonlyInvokeCopyFwdLabels
Ancestors
  readonlyInvokeCopyFwdDefs readonlyInvokeCopyFwdPlan invokeCopyFwdCommonDefs icfOutputsSingle
  venomInst venomWf venomFnInstsProofs passSharedDefs passSharedProps
  indexedLists While list rich_list pair combin

Theorem ricf_inst_edit_terminator:
  ricf_inst_edit inst target ==>
  (is_terminator target.inst_opcode <=> is_terminator inst.inst_opcode)
Proof
  rw[ricf_inst_edit_def] >> gvs[is_terminator_def]
QED

Theorem ricf_inst_edit_phi[local]:
  ricf_inst_edit inst target ==>
  (target.inst_opcode = PHI <=> inst.inst_opcode = PHI)
Proof
  rw[ricf_inst_edit_def] >> gvs[]
QED

Theorem ricf_block_edit_well_formed:
  ricf_block_edit bb tb /\ bb_well_formed bb ==> bb_well_formed tb
Proof
  strip_tac >> drule ricf_block_edit_EL >> strip_tac >>
  `!i. i < LENGTH bb.bb_instructions ==>
    (is_terminator (EL i tb.bb_instructions).inst_opcode <=>
      is_terminator (EL i bb.bb_instructions).inst_opcode) /\
    ((EL i tb.bb_instructions).inst_opcode = PHI <=>
      (EL i bb.bb_instructions).inst_opcode = PHI)` by
    metis_tac[ricf_inst_edit_terminator, ricf_inst_edit_phi] >>
  `tb.bb_instructions <> [] /\ bb.bb_instructions <> []` by
    (fs[bb_well_formed_def] >> metis_tac[LENGTH_NIL]) >>
  `PRE (LENGTH bb.bb_instructions) < LENGTH bb.bb_instructions` by
    (Cases_on `bb.bb_instructions` >> gvs[]) >>
  gvs[bb_well_formed_def, LAST_EL] >> metis_tac[]
QED

Triviality ricf_transform_invariant:
  keep fn /\
  (!ctx cur. ctx.icf_dfg = dfg_build_function cur /\ keep cur ==>
     keep (SND (ricf_function_step ctx cur))) /\
  (!cur. keep cur ==> out_ok cur /\ out_ok (clear_nops_function cur)) ==>
  out_ok (ricf_transform_function fn_meta ctx_fns rma fn)
Proof
  strip_tac >> simp[ricf_transform_function_def] >>
  qmatch_goalsub_abbrev_tac `OWHILE guard advance (T,ctx0,fn)` >>
  Cases_on `OWHILE guard advance (T,ctx0,fn)` >> simp[] >>
  rename1 `OWHILE guard advance _ = SOME result` >> PairCases_on `result` >>
  `keep result2` by
    (mp_tac (OWHILE_INV_IND
      |> INST_TYPE [alpha |-> ``:bool # icf_ctx # ir_function``]
      |> Q.INST [`P` |-> `\(changed,ctx,cur).
           ctx.icf_dfg = dfg_build_function cur /\ keep cur`]
      |> Q.SPECL [`guard`, `advance`, `(T,ctx0,fn)`]) >>
     impl_tac
     >- (simp[Abbr `ctx0`, icf_build_ctx_def] >> gen_tac >> PairCases_on `x` >>
         simp[Abbr `guard`, Abbr `advance`] >>
         Cases_on `ricf_function_step x1 x2` >> rename1 `_ = (changed,next)` >>
         Cases_on `changed` >> simp[] >> metis_tac[SND]) >>
     disch_then (qspec_then `(result0,result1,result2)` mp_tac) >> simp[]) >>
  simp[pairTheory.UNCURRY] >> rw[] >> metis_tac[]
QED

Triviality ricf_round_preserves_labels:
  fn_labels (SND (ricf_function_step ctx fn)) = fn_labels fn
Proof
  simp[fn_labels_def] >>
  metis_tac[ricf_function_step_certificate, ricf_round_certificate_structure]
QED

Theorem ricf_transform_fn_labels:
  fn_labels (ricf_transform_function fn_meta ctx_fns rma fn) = fn_labels fn
Proof
  irule (BETA_RULE (Q.INST [`keep` |-> `\cur. fn_labels cur = fn_labels fn`,
                           `out_ok` |-> `\cur. fn_labels cur = fn_labels fn`]
    ricf_transform_invariant)) >>
  simp[ricf_round_preserves_labels] >>
  simp[fn_labels_def, clear_nops_function_def, MAP_MAP_o, o_DEF, clear_nops_block_def]
QED

val cfg_blocks = ``\fn. MAP (\bb. (bb.bb_label,bb_succs bb)) fn.fn_blocks``

Triviality ricf_block_edit_succs:
  ricf_block_edit bb tb /\ bb_well_formed bb ==> bb_succs tb = bb_succs bb
Proof
  strip_tac >> drule ricf_block_edit_EL >> strip_tac >>
  `bb.bb_instructions <> [] /\ is_terminator (LAST bb.bb_instructions).inst_opcode` by
    fs[bb_well_formed_def] >>
  `tb.bb_instructions <> []` by metis_tac[LENGTH_NIL] >>
  `PRE (LENGTH bb.bb_instructions) < LENGTH bb.bb_instructions` by
    (Cases_on `bb.bb_instructions` >> gvs[]) >>
  `ricf_inst_edit (LAST bb.bb_instructions) (LAST tb.bb_instructions)` by
    (asm_simp_tac bool_ss [LAST_EL] >> metis_tac[]) >>
  `LAST tb.bb_instructions = LAST bb.bb_instructions` by
    (fs[ricf_inst_edit_def] >>
     Cases_on `(LAST bb.bb_instructions).inst_opcode` >> gvs[is_terminator_def]) >>
  Cases_on `bb.bb_instructions` >> Cases_on `tb.bb_instructions` >> gvs[bb_succs_def]
QED

Triviality ricf_function_edit_cfg:
  ricf_function_edit old cur /\ wf_function old ==>
  wf_function cur /\ ^cfg_blocks cur = ^cfg_blocks old
Proof
  strip_tac >>
  drule ricf_function_edit_ids >> strip_tac >>
  `LENGTH cur.fn_blocks = LENGTH old.fn_blocks /\
   !k. k < LENGTH old.fn_blocks ==>
     ricf_block_edit (EL k old.fn_blocks) (EL k cur.fn_blocks)` by
    fs[ricf_function_edit_def, LIST_REL_EL_EQN] >>
  `!k. k < LENGTH old.fn_blocks ==> bb_well_formed (EL k old.fn_blocks)` by
    (fs[wf_function_def] >> simp[EL_MEM]) >>
  `^cfg_blocks cur = ^cfg_blocks old` by
    (simp[LIST_EQ_REWRITE, EL_MAP] >> rpt strip_tac >>
     first_x_assum drule >> strip_tac >>
     metis_tac[ricf_block_edit_def, ricf_block_edit_succs]) >>
  `fn_labels cur = fn_labels old` by
    (simp[fn_labels_def, LIST_EQ_REWRITE, EL_MAP] >>
     metis_tac[ricf_block_edit_def]) >>
  fs[wf_function_def] >>
  rpt conj_tac
  >- (fs[fn_has_entry_def] >> metis_tac[LENGTH_NIL])
  >- (simp[MEM_EL] >> metis_tac[ricf_block_edit_well_formed])
  >- (fs[fn_succs_closed_def] >> rpt strip_tac >>
      qpat_x_assum `MEM bb cur.fn_blocks` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
      qpat_x_assum `!bb succ. _ ==> _` irule >>
      qexists_tac `EL n old.fn_blocks` >>
      simp[EL_MEM] >> metis_tac[ricf_block_edit_succs])
  >- fs[fn_inst_ids_distinct_def, fn_insts_def, fn_insts_blocks_map_id]
QED

Theorem ricf_transform_function_cfg:
  wf_function fn ==>
  wf_function (ricf_transform_function meta fns rma fn) /\
  ^cfg_blocks (ricf_transform_function meta fns rma fn) = ^cfg_blocks fn
Proof
  BETA_TAC >> strip_tac >>
  irule (BETA_RULE (Q.INST
    [`keep` |-> `\cur. wf_function cur /\ ^cfg_blocks cur = ^cfg_blocks fn`,
     `out_ok` |-> `\cur. wf_function cur /\ ^cfg_blocks cur = ^cfg_blocks fn`]
    ricf_transform_invariant)) >>
  asm_simp_tac bool_ss [] >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts cur))` by
        fs[wf_function_def, fn_inst_ids_distinct_def, fn_insts_def, fn_insts_blocks_map_id] >>
      `ricf_function_edit cur (SND (ricf_function_step ctx cur))` by
        metis_tac[ricf_round_certificate_edit, ricf_function_step_certificate] >>
      drule_all (BETA_RULE ricf_function_edit_cfg) >> simp[]) >>
  rpt gen_tac >> strip_tac >> conj_tac
  >- metis_tac[clear_nops_function_preserves_wf] >>
  simp[clear_nops_function_def, MAP_MAP_o, combinTheory.o_DEF] >>
  qpat_x_assum `MAP _ cur.fn_blocks = MAP _ fn.fn_blocks` (SUBST1_TAC o SYM) >>
  irule MAP_CONG >> simp[] >> qx_gen_tac `bb` >> strip_tac >>
  simp[clear_nops_block_def] >>
  `bb_well_formed bb` by metis_tac[wf_function_def] >>
  drule clear_nops_succs >> simp[clear_nops_block_def]
QED

Triviality ricf_edit_every:
  ricf_function_edit old cur /\
  (!i j. ricf_inst_edit i j /\ P i ==> P j) /\ EVERY P (fn_insts old) ==>
  EVERY P (fn_insts cur)
Proof
  strip_tac >> drule ricf_function_edit_insts >>
  fs[LIST_REL_EL_EQN, EVERY_EL] >>
  rpt strip_tac >>
  `n < LENGTH (fn_insts old)` by metis_tac[] >>
  metis_tac[]
QED

Theorem ricf_transform_function_every:
  fn_inst_ids_distinct fn /\
  (!i j. ricf_inst_edit i j /\ P i ==> P j) /\ EVERY P (fn_insts fn) ==>
  EVERY P (fn_insts (ricf_transform_function fn_meta ctx_fns rma fn))
Proof
  `!f. fn_inst_ids_distinct f <=> ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts f))` by
    simp[fn_inst_ids_distinct_def, fn_insts_def, fn_insts_blocks_map_id] >>
  strip_tac >> simp[] >>
  irule (BETA_RULE (Q.INST [`keep` |-> `\cur.
      fn_inst_ids_distinct cur /\ EVERY P (fn_insts cur)`,
    `out_ok` |-> `\cur. EVERY P (fn_insts cur)`] ricf_transform_invariant)) >>
  fs[] >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `ricf_function_edit cur (SND (ricf_function_step ctx cur))` by
        metis_tac[ricf_round_certificate_edit, ricf_function_step_certificate] >>
      conj_tac
      >- (drule ricf_function_edit_ids >> simp[]) >>
      drule_all ricf_edit_every >> simp[]) >>
  fs[EVERY_MEM] >> metis_tac[clear_nops_fn_insts_subset]
QED

Theorem ricf_transform_function_add_label_first:
  fn_inst_ids_distinct fn /\
  EVERY (\i. i.inst_opcode = ADD ==> ~?op l. i.inst_operands = [op; Label l])
    (fn_insts fn) ==>
  EVERY (\i. i.inst_opcode = ADD ==> ~?op l. i.inst_operands = [op; Label l])
    (fn_insts (ricf_transform_function fn_meta ctx_fns rma fn))
Proof
  strip_tac >>
  irule (BETA_RULE (Q.INST [`P` |->
    `\i. i.inst_opcode = ADD ==> ~?op l. i.inst_operands = [op; Label l]`]
    ricf_transform_function_every)) >>
  simp[ricf_inst_edit_def] >> rpt strip_tac >> gvs[]
QED

Triviality ricf_certificate_single_writers:
  ricf_round_certificate ctx old cur /\ ricf_function_edit old cur /\
  NOP NOTIN ops /\ icf_outputs_single_def ops old ==>
  icf_outputs_single_def ops cur
Proof
  strip_tac >> irule icf_outputs_single_def_list_rel >> qexists_tac `old` >> simp[] >>
  drule ricf_round_certificate_outputs >>
  drule ricf_function_edit_insts >>
  simp[LIST_REL_EL_EQN] >> rpt strip_tac >>
  res_tac >> fs[ricf_inst_edit_def, ricf_outputs_edit_def] >> metis_tac[]
QED

Theorem ricf_transform_function_single_writers_and_ids:
  fn_inst_ids_distinct fn /\ NOP NOTIN ops /\ icf_outputs_single_def ops fn ==>
  icf_outputs_single_def ops (ricf_transform_function fn_meta ctx_fns rma fn) /\
  fn_inst_ids_distinct (ricf_transform_function fn_meta ctx_fns rma fn)
Proof
  `!f. fn_inst_ids_distinct f <=> ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts f))` by
    simp[fn_inst_ids_distinct_def, fn_insts_def, fn_insts_blocks_map_id] >>
  strip_tac >>
  irule (BETA_RULE (Q.INST [`keep` |-> `\cur.
      fn_inst_ids_distinct cur /\ icf_outputs_single_def ops cur`,
    `out_ok` |-> `\cur. icf_outputs_single_def ops cur /\ fn_inst_ids_distinct cur`]
      ricf_transform_invariant)) >>
  simp[icf_outputs_single_def_clear_nops] >>
  reverse conj_tac
  >- (simp[fn_insts_clear_nops_filter] >>
      metis_tac[sublist_ALL_DISTINCT, MAP_SUBLIST, FILTER_sublist]) >>
  rpt strip_tac >>
  `ricf_round_certificate ctx cur (SND (ricf_function_step ctx cur))` by
    metis_tac[ricf_function_step_certificate] >>
  `ricf_function_edit cur (SND (ricf_function_step ctx cur))` by
    metis_tac[ricf_round_certificate_edit] >>
  metis_tac[ricf_function_edit_ids, ricf_certificate_single_writers]
QED

Theorem ricf_transform_function_single_writers:
  fn_inst_ids_distinct fn /\ NOP NOTIN ops /\ icf_outputs_single_def ops fn ==>
  icf_outputs_single_def ops (ricf_transform_function fn_meta ctx_fns rma fn)
Proof
  metis_tac[ricf_transform_function_single_writers_and_ids]
QED

Triviality ricf_apply_forward_arg_every:
  P src /\ EVERY (\i. Q i.inst_opcode ==> EVERY P (DROP 1 i.inst_operands)) insts ==>
  EVERY (\i. Q i.inst_opcode ==> EVERY P (DROP 1 i.inst_operands))
    (ricf_apply_forward insts index src sites)
Proof
  simp[EVERY_MEM, ricf_apply_forward_def, MEM_MAPi, PULL_EXISTS] >>
  rpt strip_tac >>
  rename1 `i < LENGTH insts` >>
  Cases_on `i = index` >> gvs[mk_nop_inst_def] >>
  qmatch_asmsub_abbrev_tac `NULL positions` >>
  Cases_on `NULL positions` >> fs[] >>
  qpat_x_assum `!x. MEM x insts ==> _` (qspec_then `EL i insts` mp_tac) >>
  simp[EL_MEM] >> strip_tac >>
  Cases_on `(EL i insts).inst_operands` >>
  gvs[MAPi_def, combinTheory.o_DEF, MEM_MAPi, PULL_EXISTS, AllCaseEqs()] >>
  metis_tac[EL_MEM]
QED

Triviality ricf_block_trace_arg_every:
  !bb events out. ricf_block_trace bb events out ==>
  Q MCOPY /\ (!v. P (Var v)) /\
  EVERY (\i. Q i.inst_opcode ==> EVERY P (DROP 1 i.inst_operands))
    bb.bb_instructions ==>
  EVERY (\i. Q i.inst_opcode ==> EVERY P (DROP 1 i.inst_operands))
    out.bb_instructions
Proof
  ho_match_mp_tac ricf_block_trace_ind >> rpt strip_tac >>
  first_x_assum irule >> simp[] >>
  simp[ricf_event_apply_def] >>
  irule ricf_apply_forward_arg_every >> simp[] >>
  drule ricf_event_copy_shape >> simp[ricf_event_copy_def] >> rpt strip_tac >>
  qpat_x_assum `EVERY _ bb.bb_instructions`
    (qspec_then `EL e.rfe_index bb.bb_instructions` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  Cases_on `e.rfe_source` >> simp[EL_MEM, ricf_event_source_def]
QED

Theorem ricf_transform_function_arg_every:
  Q MCOPY /\ (!v. P (Var v)) /\
  EVERY (\i. Q i.inst_opcode ==> EVERY P (DROP 1 i.inst_operands)) (fn_insts fn) ==>
  EVERY (\i. Q i.inst_opcode ==> EVERY P (DROP 1 i.inst_operands))
    (fn_insts (ricf_transform_function fn_meta ctx_fns rma fn))
Proof
  strip_tac >>
  irule (BETA_RULE (Q.INST
    [`keep` |-> `\cur. EVERY (\i. Q i.inst_opcode ==>
       EVERY P (DROP 1 i.inst_operands)) (fn_insts cur)`,
     `out_ok` |-> `\cur. EVERY (\i. Q i.inst_opcode ==>
       EVERY P (DROP 1 i.inst_operands)) (fn_insts cur)`]
    ricf_transform_invariant)) >>
  fs[] >> conj_tac
  >- (rpt strip_tac >> mp_tac (Q.SPECL [`ctx`, `cur`] ricf_function_step_certificate) >>
      simp[ricf_round_certificate_def] >> strip_tac >>
      gvs[fn_insts_def, fn_insts_blocks_flat, EVERY_FLAT, EVERY_MAP, LIST_REL_EL_EQN] >>
      ONCE_REWRITE_TAC[EVERY_EL] >> rpt strip_tac >>
      qpat_x_assum `!n. n < LENGTH bbs ==> _` drule >> strip_tac >>
      BETA_TAC >> drule ricf_block_trace_arg_every >>
      disch_then (qspecl_then [`Q`, `P`] irule) >> simp[] >>
      qpat_x_assum `EVERY _ cur.fn_blocks`
        (qspec_then `n` mp_tac o REWRITE_RULE [Once EVERY_EL]) >> simp[]) >>
  fs[EVERY_MEM] >> metis_tac[clear_nops_fn_insts_subset]
QED

Theorem ricf_transform_function_noninvoke_origin:
  fn_inst_ids_distinct fn /\
  MEM i (fn_insts (ricf_transform_function fn_meta ctx_fns rma fn)) /\
  i.inst_opcode <> INVOKE ==>
  MEM i (fn_insts fn)
Proof
  strip_tac >>
  Cases_on `i.inst_opcode = NOP`
  >- (qpat_x_assum `MEM i _` mp_tac >>
      simp[ricf_transform_function_def] >>
      qmatch_goalsub_abbrev_tac `OWHILE guard advance (T,ctx0,fn)` >>
      Cases_on `OWHILE guard advance (T,ctx0,fn)` >> simp[] >>
      rename1 `OWHILE guard advance _ = SOME result` >>
      PairCases_on `result` >> rw[] >>
      fs[fn_insts_clear_nops_filter, MEM_FILTER] >> fs[fn_insts_def]) >>
  mp_tac (BETA_RULE (Q.INST [`P` |->
    `\j. j.inst_opcode <> INVOKE /\ j.inst_opcode <> NOP ==> MEM j (fn_insts fn)`]
    ricf_transform_function_every)) >>
  simp[EVERY_MEM, ricf_inst_edit_def] >>
  impl_tac >- (rpt strip_tac >> gvs[] >> metis_tac[]) >>
  disch_then (qspec_then `i` mp_tac) >> simp[]
QED
