Theory o2RemoveUnusedKeepOrder
Ancestors
  o2RemoveUnusedKeepShape removeUnusedCorrectnessProofs removeUnusedStructProofs removeUnusedProofs removeUnusedDefs
  o2RunKeepBoundary venomWf venomWfProps venomInst venomFnInstsProofs
  venomExecProofs venomExecProps venomInstructionPositionProps
  unitShapeDefs o1PassContract o2PassContract o2UnitShapeDefs
  ptrDiscipline algebraicOptSupplyProofs lowerDloadDefs passSharedProps makeSsaOrderDecodeWindow list rich_list While

Theorem ru_lookup_block_filter:
  fn' = remove_unused_function_with remove_unused_keep_alloca_op fn /\
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ lookup_block l fn.fn_blocks = SOME bb ==>
  ?bb'. lookup_block l fn'.fn_blocks = SOME bb' /\
        bb'.bb_instructions = FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  drule_all ru_function_block_filter >> strip_tac >>
  qexists_tac `bb'` >> simp[] >>
  `bb'.bb_label = l` by
    (qpat_assum `bb' = _` (mp_tac o Q.AP_TERM `\b. b.bb_label`) >> simp[] >> metis_tac[lookup_block_label]) >>
  irule venomExecPropsTheory.MEM_lookup_block >> metis_tac[ru_function_wf,wf_function_def,fn_labels_def]
QED


Theorem ru_function_labels:
  fn_labels (remove_unused_function_with preserve fn) = fn_labels fn
Proof
  simp[remove_unused_function_with_def] >>
  Cases_on `remove_unused_iterate_with preserve fn` >> simp[] >>
  fs[remove_unused_iterate_with_def] >>
  pop_assum mp_tac >> MAP_EVERY qid_spec_tac [`x`,`fn`] >>
  ho_match_mp_tac OWHILE_IND >> rpt strip_tac >>
  gvs[rusp_preserves_labels]
QED

Theorem ru_function_cfg:
  wf_function fn ==>
  fn_cfg_edge (remove_unused_function_with preserve fn) = fn_cfg_edge fn
Proof
  simp[remove_unused_function_with_def] >>
  Cases_on `remove_unused_iterate_with preserve fn` >> simp[] >>
  fs[remove_unused_iterate_with_def] >>
  pop_assum mp_tac >> MAP_EVERY qid_spec_tac [`x`,`fn`] >>
  ho_match_mp_tac OWHILE_IND >> rpt strip_tac >>
  metis_tac[rusp_cfg_edge_eq,rusp_preserves_wf_function]
QED

Theorem ru_function_reachable:
  wf_function fn ==>
  fn_reachable (remove_unused_function_with preserve fn) = fn_reachable fn
Proof
  simp[FUN_EQ_THM,fn_reachable_def,ru_function_entry_label,ru_function_cfg]
QED

Theorem ru_function_insts_sublist:
  sublist (fn_insts (remove_unused_function_with preserve fn)) (fn_insts fn)
Proof
  mp_tac (Q.INST [`fn'` |-> `remove_unused_function_with preserve fn`] ru_function_blocks) >>
  simp[fn_insts_def] >>
  `!xs ys. LIST_REL
    (\bb bb'. bb' = bb with bb_instructions := bb'.bb_instructions /\
       sublist bb'.bb_instructions bb.bb_instructions /\
       (!i. MEM i bb.bb_instructions /\ i.inst_opcode <> NOP /\
          (preserve i.inst_opcode \/ ~is_removable i) ==> MEM i bb'.bb_instructions))
      xs ys ==> sublist (fn_insts_blocks ys) (fn_insts_blocks xs)` suffices_by metis_tac[] >>
  Induct >> Cases_on `ys` >> simp[fn_insts_blocks_def,sublist_refl] >>
  rpt strip_tac >> irule sublist_append_pair >> simp[]
QED

Theorem ru_filter_count:
  !xs ys. sublist xs ys ==>
      LENGTH (FILTER P xs) <= LENGTH (FILTER P ys)
Proof
  ho_match_mp_tac sublist_induct >> simp[] >> rpt strip_tac >>
  Cases_on `P h` >> simp[]
QED

Theorem ru_retpc_var_back:
  fn' = remove_unused_function_with preserve fn /\ retpc_var fn' x ==> retpc_var fn x
Proof
  simp[retpc_var_def] >> metis_tac[copy_phi_var_mono,ru_function_inst_members]
QED

Theorem ru_filter_position:
  ALL_DISTINCT xs /\ ys = FILTER P xs /\ k < LENGTH xs /\ j < LENGTH ys /\
  EL k xs = EL j ys ==>
  P (EL k xs) /\ j = LENGTH (FILTER P (TAKE k xs)) /\
  TAKE j ys = FILTER P (TAKE k xs) /\ DROP j ys = FILTER P (DROP k xs)
Proof
  strip_tac >>
  `MEM (EL j ys) ys` by simp[EL_MEM] >>
  `P (EL k xs)` by metis_tac[MEM_FILTER] >>
  `LENGTH (FILTER P (TAKE k xs)) < LENGTH ys /\
    EL (LENGTH (FILTER P (TAKE k xs))) ys = EL j ys` by
    metis_tac[filter_take_lt,filter_take_el] >>
  `ALL_DISTINCT ys` by metis_tac[sublist_ALL_DISTINCT,FILTER_sublist] >>
  `j = LENGTH (FILTER P (TAKE k xs))` by metis_tac[ALL_DISTINCT_EL_IMP] >>
  `ys = FILTER P (TAKE k xs) ++ FILTER P (DROP k xs)` by
    metis_tac[FILTER_APPEND_DISTRIB,TAKE_DROP] >>
  qpat_x_assum `ys = FILTER P xs` kall_tac >>
  qpat_x_assum `ys = FILTER P (TAKE k xs) ++ _` SUBST_ALL_TAC >>
  simp[TAKE_LENGTH_APPEND,DROP_LENGTH_APPEND]
QED

Theorem ru_kept_position:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  fn' = remove_unused_function_with remove_unused_keep_alloca_op fn /\
  lookup_block l fn.fn_blocks = SOME bb /\ lookup_block l fn'.fn_blocks = SOME bb' /\
  k < LENGTH bb.bb_instructions /\ j < LENGTH bb'.bb_instructions /\
  (EL k bb.bb_instructions).inst_id = (EL j bb'.bb_instructions).inst_id ==>
  bb'.bb_instructions = FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions /\
  EL k bb.bb_instructions = EL j bb'.bb_instructions /\
  j = LENGTH (FILTER (\i. MEM i (fn_insts fn')) (TAKE k bb.bb_instructions)) /\
  TAKE j bb'.bb_instructions = FILTER (\i. MEM i (fn_insts fn')) (TAKE k bb.bb_instructions) /\
  DROP j bb'.bb_instructions = FILTER (\i. MEM i (fn_insts fn')) (DROP k bb.bb_instructions)
Proof
  strip_tac >>
  drule_all ru_lookup_block_filter >> strip_tac >>
  `bb'.bb_instructions = FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions` by metis_tac[optionTheory.SOME_11] >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `MEM (EL j bb'.bb_instructions) bb.bb_instructions` by
    (`MEM (EL j bb'.bb_instructions) bb'.bb_instructions` by simp[EL_MEM] >>
     metis_tac[MEM_FILTER]) >>
  `MEM (EL k bb.bb_instructions) (fn_insts fn) /\ MEM (EL j bb'.bb_instructions) (fn_insts fn)` by
    metis_tac[MEM_fn_insts,EL_MEM] >>
  `EL k bb.bb_instructions = EL j bb'.bb_instructions` by
    metis_tac[ao_fn_inst_id_injective,wf_function_def] >>
  `ALL_DISTINCT bb.bb_instructions` by
    metis_tac[fn_inst_ids_block_distinct,ALL_DISTINCT_MAP,wf_function_def] >>
  metis_tac[ru_filter_position]
QED

Theorem ru_dload_count:
  ctx_dload_count (remove_unused_context_with preserve C) <= ctx_dload_count C
Proof
  simp[ctx_dload_count_def,remove_unused_context_with_def,MAP_MAP_o,combinTheory.o_DEF] >>
  qspec_tac (`C.ctx_functions`,`fs`) >> Induct >> simp[] >> gen_tac >>
  `LENGTH (FILTER (\i. i.inst_opcode = DLOAD)
       (fn_insts (remove_unused_function_with preserve h))) <=
     LENGTH (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts h))` by
    (irule ru_filter_count >> simp[ru_function_insts_sublist]) >>
  decide_tac
QED

Theorem ru_no_new_dalloca:
  ctx_has_dalloca (remove_unused_context_with preserve C) ==> ctx_has_dalloca C
Proof
  simp[ctx_has_dalloca_def,remove_unused_context_with_def,EXISTS_MEM,MEM_MAP,PULL_EXISTS] >>
  metis_tac[ru_function_inst_members]
QED
