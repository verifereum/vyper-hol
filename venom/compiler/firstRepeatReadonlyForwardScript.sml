Theory firstRepeatReadonlyForward
Ancestors
  firstRepeatCarry firstRepeatCfg firstRepeatPhi firstRepeatIteratedPasses
  o1MakeSsaCfg readonlyInvokeCopyFwdDefs readonlyInvokeCopyFwdPlan
  readonlyInvokeCopyFwdExecutionAssembly invokeCopyFwdCommonDefs
  venomInst venomWf venomInstIdsProps list rich_list While

Triviality block_edit_successors:
  ricf_block_edit bb bb' ==> bb_succs bb' = bb_succs bb
Proof
  strip_tac >>
  drule ricf_block_edit_EL >> strip_tac >>
  Cases_on `bb.bb_instructions = []`
  >- gvs[bb_succs_def] >>
  `bb'.bb_instructions <> []` by metis_tac[LENGTH_NIL] >>
  `PRE (LENGTH bb.bb_instructions) < LENGTH bb.bb_instructions` by
    (Cases_on `bb'.bb_instructions` >> gvs[]) >>
  `ricf_inst_edit (LAST bb.bb_instructions) (LAST bb'.bb_instructions)` by
    (simp[LAST_EL] >> metis_tac[]) >>
  `get_successors (LAST bb'.bb_instructions) =
    get_successors (LAST bb.bb_instructions)` by
    (qpat_x_assum `ricf_inst_edit _ _` mp_tac >>
     simp[ricf_inst_edit_def] >> strip_tac >>
     Cases_on `(LAST bb.bb_instructions).inst_opcode = MCOPY \/
               (LAST bb.bb_instructions).inst_opcode = INVOKE` >>
     gvs[get_successors_def, is_terminator_def]) >>
  Cases_on `bb.bb_instructions` >> Cases_on `bb'.bb_instructions` >>
  gvs[bb_succs_def]
QED

Triviality block_edit_phi_origin:
  ricf_block_edit bb bb' /\ MEM i bb'.bb_instructions /\ i.inst_opcode = PHI ==>
  MEM i bb.bb_instructions
Proof
  fs[ricf_block_edit_def] >> rpt strip_tac >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >>
  gvs[ricf_inst_edit_def]
QED

Triviality edit_carry:
  wf_function fn /\ ricf_function_edit fn fn' /\
  fn_first_repeat_preds_bounded fn /\ fn_first_repeat_phis_non_degenerate fn ==>
  wf_function fn' /\ fn_first_repeat_preds_bounded fn' /\
    fn_first_repeat_phis_non_degenerate fn'
Proof
  strip_tac >>
  drule ricf_function_edit_ids >> strip_tac >>
  `LIST_REL ricf_block_edit fn.fn_blocks fn'.fn_blocks` by
    fs[ricf_function_edit_def] >>
  `!bb'. MEM bb' fn'.fn_blocks ==> ?bb. MEM bb fn.fn_blocks /\ ricf_block_edit bb bb'` by
    metis_tac[LIST_REL_MEM_IMP_R] >>
  `fn_labels fn' = fn_labels fn` by
    (fs[fn_labels_def, LIST_REL_EL_EQN] >>
     irule LIST_EQ >> simp[EL_MAP] >> metis_tac[ricf_block_edit_def]) >>
  `fn_cfg_edge fn' = fn_cfg_edge fn` by
    (irule cfg_blocks_edges >> fs[LIST_REL_EL_EQN] >>
     irule LIST_EQ >> simp[EL_MAP] >>
     metis_tac[ricf_block_edit_def, block_edit_successors]) >>
  conj_tac
  >- (fs[wf_function_def, EVERY_MEM] >>
      rpt conj_tac
      >- (fs[fn_has_entry_def] >>
          Cases_on `fn'.fn_blocks` >> gvs[LIST_REL_EL_EQN])
      >- metis_tac[ricf_block_edit_well_formed]
      >- (fs[fn_succs_closed_def] >> metis_tac[ricf_block_edit_def, block_edit_successors]) >>
      fs[fn_inst_ids_distinct_def, fn_insts_def, fn_insts_blocks_map_id]) >>
  irule fn_first_repeat_carry >> qexists_tac `fn` >>
  fs[wf_function_def] >> metis_tac[block_edit_phi_origin, ricf_block_edit_def]
QED

Theorem readonly_invoke_forward_first_repeat_carry:
  wf_function fn /\
  fn_first_repeat_preds_bounded fn /\ fn_first_repeat_phis_non_degenerate fn ==>
  fn_first_repeat_preds_bounded (ricf_transform_function fn_meta fns rma fn) /\
  fn_first_repeat_phis_non_degenerate (ricf_transform_function fn_meta fns rma fn)
Proof
  strip_tac >>
  simp[ricf_transform_function_def] >>
  qmatch_goalsub_abbrev_tac `OWHILE keep_going advance (T,ctx0,fn)` >>
  Cases_on `OWHILE keep_going advance (T,ctx0,fn)` >> simp[] >>
  PairCases_on `x` >> simp[] >>
  rename1 `OWHILE _ _ _ = SOME (changed,ctx',mid)` >>
  `ricf_function_edit fn mid` by
    (mp_tac (OWHILE_INV_IND
       |> INST_TYPE [alpha |-> ``:bool # icf_ctx # ir_function``]
       |> Q.INST [`P` |-> `\(c,ctx,cur). ricf_function_edit fn cur /\
                                    ctx.icf_dfg = dfg_build_function cur`]
       |> Q.SPECL [`keep_going`, `advance`, `(T,ctx0,fn)`]) >>
     impl_tac
     >- (simp[Abbr `ctx0`, icf_build_ctx_def] >> rpt strip_tac >>
         PairCases_on `x` >> gvs[Abbr `advance`] >>
         Cases_on `ricf_function_step x1 x2` >> gvs[] >>
         rename1 `ricf_function_step cur_ctx cur = (did_change,next)` >>
         Cases_on `did_change` >> simp[] >>
         `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts cur))` by
           (drule ricf_function_edit_ids >> strip_tac >>
            fs[wf_function_def, fn_inst_ids_distinct_def, fn_insts_def, fn_insts_blocks_map_id]) >>
         qspecl_then [`cur_ctx`, `cur`] mp_tac ricf_function_step_certificate >>
         simp[] >> strip_tac >>
         metis_tac[ricf_round_certificate_edit, ricf_function_edit_trans]) >>
     disch_then (qspec_then `(changed,ctx',mid)` mp_tac) >> simp[]) >>
  drule_all edit_carry >> strip_tac >>
  Cases_on `mid.fn_blocks <> fn.fn_blocks` >>
  simp[clear_nops_first_repeat_carry]
QED
