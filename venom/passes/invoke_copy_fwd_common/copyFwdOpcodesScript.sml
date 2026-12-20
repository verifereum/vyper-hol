Theory copyFwdOpcodes
Ancestors
  internalReturnCopyFwdDefs readonlyInvokeCopyFwdDefs invokeCopyFwdCommonDefs
  passSharedDefs makeSsaCurrentProps venomFnInstsProofs
  venomInst indexedLists While list rich_list pair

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
  (!state i. opcodes_satisfy P (SND (SND state)).bb_instructions ==>
    opcodes_satisfy P (SND (SND (rewrite_inst state i))).bb_instructions) /\
  opcodes_satisfy P bb.bb_instructions ==>
  opcodes_satisfy P (SND (SND (FOLDL rewrite_inst (F,(ctx : icf_ctx),bb) indices))).bb_instructions
Proof
  strip_tac >>
  qabbrev_tac `ok = \(state : bool # icf_ctx # basic_block). opcodes_satisfy P (SND (SND state)).bb_instructions` >>
  `ok (FOLDL rewrite_inst (F,ctx,bb) indices)` suffices_by simp[Abbr `ok`] >>
  irule FOLDL_preserves >> simp[Abbr `ok`]
QED

Triviality ircf_block_opcodes:
  P NOP /\ opcodes_satisfy P bb.bb_instructions ==>
  opcodes_satisfy P (SND (SND (ircf_transform_block ctx fn pre post bb))).bb_instructions
Proof
  PURE_REWRITE_TAC[ircf_transform_block_def, LET_THM] >> BETA_TAC >> strip_tac >>
  irule forwarding_fold_opcodes >> simp[] >> rpt gen_tac >>
  PairCases_on `state` >> simp[] >> strip_tac >>
  IF_CASES_TAC >- simp[] >> IF_CASES_TAC >- simp[] >>
  Cases_on `ircf_try_forward state1 state2 i` >> gvs[] >>
  metis_tac[ircf_try_forward_opcodes]
QED

Triviality ricf_block_opcodes:
  P NOP /\ opcodes_satisfy P bb.bb_instructions ==>
  opcodes_satisfy P (SND (SND (ricf_pass_block rule ctx fn pre post bb))).bb_instructions
Proof
  PURE_REWRITE_TAC[ricf_pass_block_def, LET_THM] >> BETA_TAC >> strip_tac >>
  irule forwarding_fold_opcodes >> simp[] >> rpt gen_tac >>
  PairCases_on `state` >> simp[] >> strip_tac >>
  IF_CASES_TAC >- simp[] >> IF_CASES_TAC >- simp[] >>
  Cases_on `ricf_try_forward rule state1
    (fn with fn_blocks := pre ++ [state2] ++ post) state2 i` >> simp[] >>
  PairCases_on `x` >> simp[] >>
  metis_tac[ricf_apply_forward_opcodes]
QED

Triviality forwarding_block_map_opcodes:
  !rewrite block indices changed ctx acc.
    (!ctx acc i. opcodes_satisfy P (block i).bb_instructions ==>
      opcodes_satisfy P (SND (SND (rewrite ctx acc i))).bb_instructions) ==>
    EVERY (\bb. opcodes_satisfy P bb.bb_instructions) (acc ++ MAP block indices) ==>
    EVERY (\bb. opcodes_satisfy P bb.bb_instructions)
      (SND (SND (FOLDL (\(changed, ctx, acc) i.
        (\(changed', ctx', bb'). (changed \/ changed', ctx', acc ++ [bb']))
          (rewrite ctx acc i)) (changed, ctx, acc) indices)))
Proof
  rpt gen_tac >> disch_tac >>
  qid_spec_tac `acc` >> qid_spec_tac `ctx` >> qid_spec_tac `changed` >>
  qid_spec_tac `indices` >> Induct >> simp[] >> rpt gen_tac >>
  qabbrev_tac `result = rewrite ctx acc h` >> PairCases_on `result` >>
  first_x_assum (qspecl_then [`changed \/ result0`, `result1`, `acc ++ [result2]`] mp_tac) >>
  qpat_x_assum `!ctx acc i. _` (qspecl_then [`ctx`, `acc`, `h`] mp_tac) >>
  simp[EVERY_APPEND]
QED

Triviality ircf_preserves_opcode_predicate:
  P NOP /\ opcodes_satisfy P (fn_insts fn) ==>
  opcodes_satisfy P (fn_insts (ircf_transform_function meta fns rma fn))
Proof
  strip_tac >> simp[ircf_transform_function_def] >> pairarg_tac >> simp[] >>
  mp_tac (Q.SPECL [
    `\ctx pre k. ircf_transform_block ctx fn pre
      (DROP (k + 1) fn.fn_blocks) (EL k fn.fn_blocks)`,
    `\k. EL k fn.fn_blocks`, `COUNT_LIST (LENGTH fn.fn_blocks)`,
    `F`, `icf_build_ctx meta fns rma fn`, `[] : basic_block list`]
    (INST_TYPE [alpha |-> ``:icf_ctx``, beta |-> ``:num``] forwarding_block_map_opcodes)) >>
  impl_tac >- (simp[] >> metis_tac[ircf_block_opcodes]) >>
  simp[EVERY_MAP, EVERY_MEM, MEM_COUNT_LIST] >>
  impl_tac
  >- (rpt strip_tac >>
      qpat_x_assum `opcodes_satisfy P (fn_insts fn)` mp_tac >>
      simp[EVERY_MEM] >> disch_then irule >>
      irule venomFnInstsProofsTheory.MEM_fn_insts >>
      qexists_tac `EL k fn.fn_blocks` >> simp[EL_MEM]) >>
  simp[fn_insts_def, EVERY_MEM] >> rpt strip_tac >>
  drule venomFnInstsProofsTheory.mem_fn_insts_blocks_rev >> metis_tac[]
QED

Triviality ricf_step_opcodes:
  P NOP /\ opcodes_satisfy P (fn_insts fn) ==>
  opcodes_satisfy P (fn_insts (SND (SND (ricf_function_step rule ctx fn))))
Proof
  strip_tac >> simp[ricf_function_step_def] >> pairarg_tac >> simp[] >>
  mp_tac (Q.SPECL [
    `\ctx pre k. ricf_pass_block rule ctx fn pre
      (DROP (k + 1) fn.fn_blocks) (EL k fn.fn_blocks)`,
    `\k. EL k fn.fn_blocks`, `COUNT_LIST (LENGTH fn.fn_blocks)`,
    `F`, `ctx : icf_ctx`, `[] : basic_block list`]
    (INST_TYPE [alpha |-> ``:icf_ctx``, beta |-> ``:num``] forwarding_block_map_opcodes)) >>
  impl_tac >- (simp[] >> metis_tac[ricf_block_opcodes]) >>
  simp[EVERY_MAP, EVERY_MEM, MEM_COUNT_LIST] >>
  impl_tac
  >- (rpt strip_tac >>
      qpat_x_assum `opcodes_satisfy P (fn_insts fn)` mp_tac >>
      simp[EVERY_MEM] >> disch_then irule >>
      irule venomFnInstsProofsTheory.MEM_fn_insts >>
      qexists_tac `EL k fn.fn_blocks` >> simp[EL_MEM]) >>
  simp[fn_insts_def, EVERY_MEM] >> rpt strip_tac >>
  drule venomFnInstsProofsTheory.mem_fn_insts_blocks_rev >> metis_tac[]
QED

Triviality ricf_preserves_opcode_predicate:
  opcode_ok NOP /\ opcodes_satisfy opcode_ok (fn_insts fn) ==>
  opcodes_satisfy opcode_ok (fn_insts (ricf_transform_function rule meta fns rma fn))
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
      qmatch_goalsub_rename_tac `ricf_function_step rule step_ctx step_input` >>
      mp_tac (Q.INST [`ctx` |-> `step_ctx`, `fn` |-> `step_input`,
                       `P` |-> `opcode_ok`] ricf_step_opcodes) >>
      simp[] >> rw[] >> metis_tac[]) >>
  disch_then (qspec_then `(x0,x1,x2)` mp_tac) >> simp[]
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
  MEM inst (fn_insts (ricf_transform_function rule meta fns rma fn)) ==>
  inst.inst_opcode = NOP \/
  ?src. MEM src (fn_insts fn) /\ inst.inst_opcode = src.inst_opcode
Proof
  strip_tac >>
  mp_tac (Q.INST [`opcode_ok` |-> `\op. op = NOP \/
    ?src. MEM src (fn_insts fn) /\ op = src.inst_opcode`] ricf_preserves_opcode_predicate) >>
  simp[EVERY_MEM] >> impl_tac >- metis_tac[] >>
  disch_then (qspec_then `inst` mp_tac) >> simp[]
QED
