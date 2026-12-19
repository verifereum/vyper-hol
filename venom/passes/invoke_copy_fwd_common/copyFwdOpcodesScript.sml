Theory copyFwdOpcodes
Ancestors
  internalReturnCopyFwdDefs readonlyInvokeCopyFwdDefs invokeCopyFwdCommonDefs
  passSharedDefs passSharedProps makeSsaCurrentProps ctxLookupAgreeHelpers
  venomInst indexedLists While list pair

Overload opcodes_satisfy[local] = ``\P insts. EVERY (\i. P i.inst_opcode) insts``

Triviality ircf_try_forward_opcodes:
  ircf_try_forward ctx bb index = SOME insts /\ P NOP /\
  opcodes_satisfy P bb.bb_instructions ==>
  opcodes_satisfy P insts
Proof
  strip_tac >>
  drule ircf_try_forward_prefix_and_copy >> strip_tac >>
  drule ircf_try_forward_inst_fields >> strip_tac >>
  fs[EVERY_EL] >> rpt strip_tac >>
  rename1 `P (EL i insts).inst_opcode` >>
  Cases_on `i = index` >- gvs[mk_nop_inst_def] >>
  metis_tac[]
QED

Triviality ricf_apply_forward_opcodes:
  P NOP /\ opcodes_satisfy P insts ==>
  opcodes_satisfy P (ricf_apply_forward insts index src sites)
Proof
  simp[ricf_apply_forward_def, EVERY_EL, indexedListsTheory.EL_MAPi, mk_nop_inst_def] >>
  rpt strip_tac >> rpt IF_CASES_TAC >> gvs[]
QED

Triviality forwarding_fold_opcodes:
  (!changed cur i. opcodes_satisfy P cur.bb_instructions ==>
    opcodes_satisfy P (SND (rewrite_inst (changed,cur) i)).bb_instructions) /\
  opcodes_satisfy P bb.bb_instructions ==>
  opcodes_satisfy P (SND (FOLDL rewrite_inst (F,bb) indices)).bb_instructions
Proof
  strip_tac >>
  qabbrev_tac `ok = \(state : bool # basic_block).
    opcodes_satisfy P (SND state).bb_instructions` >>
  `ok (FOLDL rewrite_inst (F,bb) indices)` suffices_by simp[Abbr `ok`] >>
  irule FOLDL_preserves >> simp[Abbr `ok`, pairTheory.FORALL_PROD]
QED

Triviality ircf_block_opcodes:
  P NOP /\ opcodes_satisfy P bb.bb_instructions ==>
  opcodes_satisfy P (SND (ircf_transform_block ctx bb)).bb_instructions
Proof
  simp[ircf_transform_block_def] >> strip_tac >>
  irule forwarding_fold_opcodes >> simp[] >> rpt gen_tac >> strip_tac >>
  IF_CASES_TAC >- simp[] >> IF_CASES_TAC >- simp[] >>
  Cases_on `ircf_try_forward ctx cur i` >> gvs[] >>
  metis_tac[ircf_try_forward_opcodes]
QED

Triviality ricf_block_opcodes:
  P NOP /\ opcodes_satisfy P bb.bb_instructions ==>
  opcodes_satisfy P (SND (ricf_pass_block ctx bb)).bb_instructions
Proof
  simp[ricf_pass_block_def] >> strip_tac >>
  irule forwarding_fold_opcodes >> simp[] >> rpt gen_tac >> strip_tac >>
  IF_CASES_TAC >- simp[] >> IF_CASES_TAC >- simp[] >>
  Cases_on `ricf_try_forward ctx cur i` >> simp[] >>
  PairCases_on `x` >> simp[] >>
  metis_tac[ricf_apply_forward_opcodes]
QED

Triviality forwarding_block_map_opcodes:
  (!bb. opcodes_satisfy P bb.bb_instructions ==>
    opcodes_satisfy P (SND (rewrite bb)).bb_instructions) /\
  opcodes_satisfy P (fn_insts fn) ==>
  opcodes_satisfy P
    (fn_insts (fn with fn_blocks := MAP (\bb. SND (rewrite bb)) fn.fn_blocks))
Proof
  PURE_REWRITE_TAC[fn_insts_def, fn_insts_EVERY_block] >>
  simp[EVERY_MAP] >> simp[EVERY_MEM] >> metis_tac[]
QED

Triviality clear_nops_opcodes:
  opcodes_satisfy P (fn_insts fn) ==>
  opcodes_satisfy P (fn_insts (clear_nops_function fn))
Proof
  simp[EVERY_MEM] >> metis_tac[clear_nops_fn_insts_subset]
QED

Triviality ircf_preserves_opcode_predicate:
  P NOP /\ opcodes_satisfy P (fn_insts fn) ==>
  opcodes_satisfy P (fn_insts (ircf_transform_function meta fns rma fn))
Proof
  strip_tac >> simp[ircf_transform_function_def] >> pairarg_tac >> simp[] >>
  rename1 `FOLDL _ _ fn.fn_blocks = (changed, blocks)` >>
  qabbrev_tac `rewrite_bb = ircf_transform_block (icf_build_ctx meta fns rma fn)` >>
  `blocks = MAP (\bb. SND (rewrite_bb bb)) fn.fn_blocks` by
    (qspecl_then [`rewrite_bb`, `fn.fn_blocks`, `F`, `[]`] mp_tac FOLDL_block_pass_SND >>
     fs[pairTheory.UNCURRY]) >>
  `opcodes_satisfy P (fn_insts (fn with fn_blocks := blocks))` by
    (simp[] >> irule forwarding_block_map_opcodes >>
     simp[Abbr `rewrite_bb`, ircf_block_opcodes]) >>
  Cases_on `changed` >> gvs[clear_nops_opcodes]
QED

Triviality ricf_step_opcodes:
  P NOP /\ opcodes_satisfy P (fn_insts fn) ==>
  opcodes_satisfy P (fn_insts (SND (ricf_function_step ctx fn)))
Proof
  strip_tac >> simp[ricf_function_step_def] >> pairarg_tac >> simp[] >>
  rename1 `FOLDL _ _ fn.fn_blocks = (changed, blocks)` >>
  `blocks = MAP (\bb. SND (ricf_pass_block ctx bb)) fn.fn_blocks` by
    (qspecl_then [`ricf_pass_block ctx`, `fn.fn_blocks`, `F`, `[]`] mp_tac
       FOLDL_block_pass_SND >> fs[pairTheory.UNCURRY]) >>
  simp[] >> irule forwarding_block_map_opcodes >> simp[ricf_block_opcodes]
QED

Triviality ricf_preserves_opcode_predicate:
  opcode_ok NOP /\ opcodes_satisfy opcode_ok (fn_insts fn) ==>
  opcodes_satisfy opcode_ok (fn_insts (ricf_transform_function meta fns rma fn))
Proof
  strip_tac >> simp[ricf_transform_function_def] >>
  qmatch_goalsub_abbrev_tac `OWHILE G step_fn (T,ctx0,fn)` >>
  Cases_on `OWHILE G step_fn (T,ctx0,fn)` >> simp[] >>
  PairCases_on `x` >> simp[] >>
  mp_tac (WhileTheory.OWHILE_INV_IND
    |> INST_TYPE [alpha |-> ``:bool # icf_ctx # ir_function``]
    |> Q.INST [`P` |-> `\(changed,ctx,cur). opcodes_satisfy opcode_ok (fn_insts cur)`]
    |> Q.SPECL [`G`, `step_fn`, `(T,ctx0,fn)`]) >>
  impl_tac
  >- (simp[] >> rpt strip_tac >> PairCases_on `x` >>
      fs[Abbr `step_fn`, pairTheory.UNCURRY] >>
      qmatch_goalsub_rename_tac `ricf_function_step step_ctx step_input` >>
      mp_tac (Q.INST [`ctx` |-> `step_ctx`, `fn` |-> `step_input`,
                       `P` |-> `opcode_ok`] ricf_step_opcodes) >>
      simp[] >> rw[] >> metis_tac[]) >>
  disch_then (qspec_then `(x0,x1,x2)` mp_tac) >> simp[] >>
  rw[] >> metis_tac[clear_nops_opcodes]
QED

Theorem ircf_opcode_origin:
  MEM inst (fn_insts (ircf_transform_function meta fns rma fn)) ==>
  inst.inst_opcode = NOP \/
  ?src. MEM src (fn_insts fn) /\ inst.inst_opcode = src.inst_opcode
Proof
  strip_tac >>
  mp_tac (Q.INST [`P` |-> `\op. op = NOP \/
    ?src. MEM src (fn_insts fn) /\ op = src.inst_opcode`] ircf_preserves_opcode_predicate) >>
  simp[EVERY_MEM] >> impl_tac >- metis_tac[] >>
  disch_then (qspec_then `inst` mp_tac) >> simp[]
QED

Theorem ricf_opcode_origin:
  MEM inst (fn_insts (ricf_transform_function meta fns rma fn)) ==>
  inst.inst_opcode = NOP \/
  ?src. MEM src (fn_insts fn) /\ inst.inst_opcode = src.inst_opcode
Proof
  strip_tac >>
  mp_tac (Q.INST [`opcode_ok` |-> `\op. op = NOP \/
    ?src. MEM src (fn_insts fn) /\ op = src.inst_opcode`] ricf_preserves_opcode_predicate) >>
  simp[EVERY_MEM] >> impl_tac >- metis_tac[] >>
  disch_then (qspec_then `inst` mp_tac) >> simp[]
QED
