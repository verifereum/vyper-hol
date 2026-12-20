Theory o2RemoveUnusedKeepShape
Ancestors removeUnusedProofs removeUnusedStructProofs removeUnusedFnProofs
  removeUnusedCorrectnessProofs passSharedDefs passTransform indexedLists
  irSupply venomInst venomState venomWf venomWfProps venomFnInstsProofs
  venomInstIdsProps makeSsaCurrentCfg unitShapeDefs o1ContractMakeSsaPtrOk list rich_list While

val block_rel = ``\bb bb'.
  bb' = bb with bb_instructions := bb'.bb_instructions /\
  sublist bb'.bb_instructions bb.bb_instructions /\
  (!i. MEM i bb.bb_instructions /\ i.inst_opcode <> NOP /\
       (preserve i.inst_opcode \/ ~is_removable i) ==>
       MEM i bb'.bb_instructions)``;

Theorem ru_one_block_kept[local]:
  MEM i bb.bb_instructions /\ i.inst_opcode <> NOP /\
  (preserve i.inst_opcode \/ ~is_removable i) ==>
  MEM i (clear_nops_block (remove_unused_block_with preserve lr bb)).bb_instructions
Proof
  simp[clear_nops_block_def,remove_unused_block_with_def,LET_THM,MEM_FILTER,MEM_MAPi] >>
  rpt strip_tac >> fs[MEM_EL] >>
  qexists_tac `n` >> simp[remove_unused_inst_with_def] >> metis_tac[]
QED

Theorem ru_single_pass_blocks:
  (remove_unused_single_pass_with preserve fn) =
     fn with fn_blocks := (remove_unused_single_pass_with preserve fn).fn_blocks /\
  LIST_REL ^block_rel fn.fn_blocks (remove_unused_single_pass_with preserve fn).fn_blocks
Proof
  simp[remove_unused_single_pass_with_def,LET_THM,clear_nops_function_def,
       function_map_transform_def,MAP_MAP_o,LIST_REL_MAP2,combinTheory.o_DEF,
       LIST_REL_EL_EQN] >>
  rpt strip_tac >>
  simp[EL_MAP,rusp_block_insts_sublist,ru_one_block_kept] >>
  simp[clear_nops_block_def,remove_unused_block_with_def,LET_THM]
QED

Theorem ru_iterate_blocks[local]:
  !fn fn'. OWHILE (\g. remove_unused_single_pass_with preserve g <> g)
     (remove_unused_single_pass_with preserve) fn = SOME fn' ==>
  fn' = fn with fn_blocks := fn'.fn_blocks /\
  LIST_REL ^block_rel fn.fn_blocks fn'.fn_blocks
Proof
  ho_match_mp_tac OWHILE_IND >> simp_tac std_ss [BETA_THM] >>
  conj_tac >- (rpt strip_tac >> simp[LIST_REL_EL_EQN,sublist_refl]) >>
  rpt strip_tac
  >- (mp_tac (Q.INST [`fn` |-> `fn`] (cj 1 ru_single_pass_blocks)) >>
      strip_tac >> qpat_assum `fn' = _` (fn th => CONV_TAC (LHS_CONV (REWR_CONV th))) >> qpat_assum `remove_unused_single_pass_with preserve fn = _`
        (fn th => ONCE_REWRITE_TAC [th]) >> simp[]) >>
  irule LIST_REL_trans >>
  qexists_tac `(remove_unused_single_pass_with preserve fn).fn_blocks` >>
  simp[ru_single_pass_blocks] >>
  rpt strip_tac >> gvs[]
  >- (qpat_assum `EL n fn'.fn_blocks = _` (fn th => CONV_TAC (LHS_CONV (REWR_CONV th))) >>
      qpat_assum `EL n (remove_unused_single_pass_with preserve fn).fn_blocks = _`
        (fn th => ONCE_REWRITE_TAC [th]) >> simp[]) >>
  metis_tac[sublist_trans]
QED

Theorem ru_function_blocks:
  fn' = remove_unused_function_with preserve fn ==>
  fn' = fn with fn_blocks := fn'.fn_blocks /\
  LIST_REL ^block_rel fn.fn_blocks fn'.fn_blocks
Proof
  strip_tac >> gvs[remove_unused_function_with_def,remove_unused_iterate_with_def] >>
  BasicProvers.every_case_tac
  >- simp[LIST_REL_EL_EQN,sublist_refl] >>
  metis_tac[ru_iterate_blocks]
QED

Theorem ru_function_inst_members:
  fn' = remove_unused_function_with preserve fn ==>
  (!i. MEM i (fn_insts fn') ==> MEM i (fn_insts fn)) /\
  (!i. MEM i (fn_insts fn) /\ i.inst_opcode <> NOP /\
       (preserve i.inst_opcode \/ ~is_removable i) ==> MEM i (fn_insts fn'))
Proof
  strip_tac >> drule ru_function_blocks >> strip_tac >> conj_tac
  >- (rpt strip_tac >> fs[fn_insts_def, MEM_fn_insts_blocks_iff] >>
      drule_all LIST_REL_MEM_IMP_R >> strip_tac >>
      metis_tac[sublist_mem]) >>
  rpt strip_tac >> fs[fn_insts_def,MEM_fn_insts_blocks_iff] >>
  drule_all LIST_REL_MEM_IMP >> disch_then (strip_assume_tac o BETA_RULE) >> metis_tac[]
QED

Theorem ru_function_wf:
  fn' = remove_unused_function_with preserve fn /\ wf_function fn /\
  fn_inst_wf fn /\ wf_ssa fn ==>
  wf_function fn' /\ fn_inst_wf fn' /\ wf_ssa fn'
Proof
  strip_tac >>
  simp[remove_unused_function_with_def] >>
  Cases_on `remove_unused_iterate_with preserve fn` >>
  gvs[remove_unused_iterate_with_def] >>
  metis_tac[owhile_preserves_bundle,wf_ssa_def,fn_inst_wf_nop_outputs_empty]
QED

Theorem ru_function_operand_defs:
  fn' = remove_unused_function_with preserve fn /\
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  MEM i (fn_insts fn') /\ MEM (Var v) i.inst_operands /\
  MEM d (fn_insts fn) /\ MEM v d.inst_outputs ==>
  MEM d (fn_insts fn')
Proof
  strip_tac >>
  `wf_ssa fn'` by metis_tac[ru_function_wf] >>
  drule_all mssa_operand_has_definition >> strip_tac >>
  `MEM di (fn_insts fn)` by metis_tac[ru_function_inst_members] >>
  `di = d` by
    (irule ssa_form_output_unique >>
     fs[wf_ssa_def,fn_insts_def,MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  gvs[]
QED

Theorem sublist_filter_members[local]:
  !xs ys. sublist xs ys ==> ALL_DISTINCT ys ==> FILTER (\x. MEM x xs) ys = xs
Proof
  ho_match_mp_tac sublist_induct >> rpt conj_tac
  >- simp[]
  >- (rpt strip_tac >> fs[] >>
      `FILTER (\x. x = h \/ MEM x xs) ys = FILTER (\x. MEM x xs) ys` by
        (simp[FILTER_EQ] >> metis_tac[]) >>
      simp[]) >>
  rpt strip_tac >> fs[] >>
  `~MEM h xs` by metis_tac[sublist_mem] >> simp[]
QED

Theorem ru_function_block_filter:
  fn' = remove_unused_function_with preserve fn /\ wf_function fn /\
  fn_inst_wf fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks ==>
  ?bb'. MEM bb' fn'.fn_blocks /\
        bb' = bb with bb_instructions := FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions /\
        (!i. MEM i bb.bb_instructions /\ i.inst_opcode <> NOP /\
             (preserve i.inst_opcode \/ ~is_removable i) ==> MEM i bb'.bb_instructions)
Proof
  strip_tac >> drule ru_function_blocks >> strip_tac >>
  drule_all LIST_REL_MEM_IMP >> disch_then (strip_assume_tac o BETA_RULE) >>
  qexists_tac `y` >> simp[] >>
  `ALL_DISTINCT bb.bb_instructions` by
    (fs[wf_function_def] >> metis_tac[fn_inst_ids_block_distinct,ALL_DISTINCT_MAP]) >>
  `fn_inst_ids_distinct fn'` by metis_tac[ru_function_wf,wf_function_def] >>
  `!i. MEM i bb.bb_instructions ==>
       (MEM i (fn_insts fn') <=> MEM i y.bb_instructions)` by
    (rpt strip_tac >> EQ_TAC >> strip_tac
      >- (qpat_assum `MEM i (fn_insts fn')`
            (qx_choose_then `b` strip_assume_tac o REWRITE_RULE [fn_insts_def,MEM_fn_insts_blocks_iff]) >>
          qspecl_then [`fn.fn_blocks`,`fn'.fn_blocks`,`^block_rel`,`b`]
            mp_tac LIST_REL_MEM_IMP_R >>
          impl_tac >- simp[] >> disch_then (qx_choose_then `a` (strip_assume_tac o BETA_RULE)) >>
          `MEM i a.bb_instructions` by metis_tac[sublist_mem] >>
          `a = bb` by metis_tac[inst_in_unique_block,wf_function_def] >>
          `b.bb_label = y.bb_label` by
            (qpat_assum `b = _ with bb_instructions := _`
               (mp_tac o Q.AP_TERM `\b. b.bb_label`) >>
             qpat_assum `y = _ with bb_instructions := _`
               (mp_tac o Q.AP_TERM `\b. b.bb_label`) >>
             simp[] >> metis_tac[]) >>
          `b = y` by
            (imp_res_tac ru_function_wf >>
             metis_tac[distinct_labels_same_block,wf_function_def]) >>
          gvs[]) >>
      fs[fn_insts_def,MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  `FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions =
   FILTER (\i. MEM i y.bb_instructions) bb.bb_instructions` by
    (simp[FILTER_EQ]) >>
  `FILTER (\i. MEM i y.bb_instructions) bb.bb_instructions = y.bb_instructions` by
    metis_tac[sublist_filter_members] >>
  metis_tac[]
QED

Theorem ru_deleted_outputs:
  fn' = remove_unused_function_with preserve fn /\
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  MEM i (fn_insts fn) /\ ~MEM i (fn_insts fn') /\ MEM v i.inst_outputs ==>
  ~MEM v (fn_ir_vars fn')
Proof
  strip_tac >> CCONTR_TAC >> fs[fn_ir_vars_member] >>
  `MEM inst (fn_insts fn')` by metis_tac[MEM_fn_insts] >>
  `MEM inst (fn_insts fn)` by metis_tac[ru_function_inst_members] >>
  Cases_on `MEM v inst.inst_outputs`
  >- (`inst = i` by
       (irule ssa_form_output_unique >>
        fs[wf_ssa_def,fn_insts_def,MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
      gvs[]) >>
  `MEM (Var v) inst.inst_operands` by fs[inst_uses_def,MEM_operand_vars_eq_Var] >>
  metis_tac[ru_function_operand_defs]
QED

Theorem ru_deleted_opcode:
  preserve ALLOCA /\ preserve DALLOCA /\ preserve SETFMP /\
  fn' = remove_unused_function_with preserve fn /\
  MEM i (fn_insts fn) /\ ~MEM i (fn_insts fn') ==>
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  i.inst_opcode <> PARAM /\ i.inst_opcode <> FMP_PARAM /\
  (is_effect_free_op i.inst_opcode \/ i.inst_opcode = GAS)
Proof
  strip_tac >> Cases_on `i.inst_opcode = NOP` >>
  simp[is_terminator_def,is_effect_free_op_def] >>
  `~preserve i.inst_opcode /\ is_removable i` by
    metis_tac[ru_function_inst_members] >>
  drule_all removable_not_preserved_effect_free >>
  fs[is_removable_def,is_volatile_def] >>
  Cases_on `i.inst_opcode` >> fs[is_volatile_def,is_terminator_def,is_effect_free_op_def]
QED
