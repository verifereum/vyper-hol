Theory acReachability
Ancestors
  cfgReachability acSupplyProofs assertCombinerDefs mmWfProofs
  makeSsaCurrentCfg cfgWf venomWf venomInst list pred_set
  ssaBlockTransport ssaAvailablePred acRuntimeStepProofs acRuntimeInvariantDefs
  acChainProofs dfgAnalysisProps irSupply alist rich_list

Triviality ac_list_rel_successors:
  !xs ys.
    LIST_REL (\bb bb'. ?s1 s2. ac_transform_block dfg s1 bb = (bb',s2)) xs ys /\
    EVERY (\bb. bb_well_formed bb /\
      ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)) xs ==>
    block_succs_map ys = block_succs_map xs
Proof
  Induct >> simp[] >> Cases_on `ys` >> simp[] >> rpt strip_tac >>
  metis_tac[ac_transform_block_label, ac_transform_block_shape]
QED

Triviality ac_function_cfg:
  wf_function fn ==>
  fn_entry_label (FST (ac_transform_function su fn)) = fn_entry_label fn /\
  fn_cfg_edge (FST (ac_transform_function su fn)) = fn_cfg_edge fn /\
  fn_labels (FST (ac_transform_function su fn)) = fn_labels fn
Proof
  strip_tac >> simp[ac_transform_function_def] >>
  Cases_on `ac_transform_blocks (dfg_build_function fn) su fn.fn_blocks` >>
  rename1 `_ = (bbs,su')` >> simp[] >>
  qabbrev_tac `fn' = fn with fn_blocks := bbs` >>
  `block_succs_map fn'.fn_blocks = block_succs_map fn.fn_blocks` by
    (simp[Abbr `fn'`] >> irule ac_list_rel_successors >>
     simp[EVERY_MEM] >> conj_tac
     >- metis_tac[wf_function_def, fn_inst_ids_distinct_block] >>
     qexists_tac `dfg_build_function fn` >>
     metis_tac[ac_transform_blocks_rel]) >>
  drule succs_map_cfg_edge >> strip_tac >>
  `fn_labels fn' = fn_labels fn` by
    metis_tac[block_succs_map_labels, fn_labels_def] >>
  simp[]
QED

Theorem ac_preserves_all_reachable:
  wf_function fn /\ all_reachable fn ==>
  all_reachable (FST (ac_transform_function su fn))
Proof
  strip_tac >> drule ac_function_cfg >> strip_tac >>
  irule cfg_preserves_all_reachable >> qexists_tac `fn` >> simp[]
QED

Triviality ac_chunk_outputs_phis:
  ac_merge_inst cs mp su i = (mp',out,su') /\
  (!mc. MEM mc cs /\ (mc.mc_first_id = i.inst_id \/ mc.mc_second_id = i.inst_id)
    ==> i.inst_opcode = ASSERT) /\ inst_wf i ==>
  set i.inst_outputs SUBSET set (FLAT (MAP (\j. j.inst_outputs) out)) /\
  (!j. MEM j out /\ j.inst_opcode = PHI ==> j = i)
Proof
  strip_tac >> drule_all ac_merge_inst_shape >> strip_tac >> gvs[] >>
  gvs[inst_wf_def, EVERY_MEM] >> metis_tac[]
QED

Triviality ac_chunk_order:
  ac_merge_inst cs mp su i = (mp',out,su') /\
  (!v. i.inst_opcode <> PHI /\ MEM (Var v) i.inst_operands ==> P v) /\
  (!mc v. MEM mc cs /\ mc.mc_second_id = i.inst_id /\
           (mc.mc_first_pred = Var v \/ mc.mc_second_pred = Var v) ==> P v) /\
  (!k v. MEM (k,Var v) mp ==> P v) ==>
  (!n v. n < LENGTH out /\ (EL n out).inst_opcode <> PHI /\
    MEM (Var v) (EL n out).inst_operands ==>
    P v \/ ?j. j < n /\ MEM v (EL j out).inst_outputs) /\
  (!k v. MEM (k,Var v) mp' ==>
     P v \/ MEM v (FLAT (MAP (\j. j.inst_outputs) out)))
Proof
  strip_tac >>
  qpat_x_assum `ac_merge_inst _ _ _ _ = _` mp_tac >>
  simp[ac_merge_inst_def, mk_inst_def] >>
  Cases_on `FIND (\mc. mc.mc_second_id = i.inst_id) cs` >> simp[]
  >- (rw[] >> gvs[] >> metis_tac[]) >>
  rename1 `FIND _ cs = SOME mc` >>
  `MEM mc cs /\ mc.mc_second_id = i.inst_id` by
    (imp_res_tac FIND_MEM >> imp_res_tac FIND_P >> fs[]) >>
  `!v. Var v = mc.mc_first_pred ==> P v` by
    (rpt strip_tac >> qpat_assum `!mc v. MEM mc cs /\ _ ==> P v`
      (qspecl_then [`mc`,`v`] mp_tac) >> simp[]) >>
  `!v. Var v = mc.mc_second_pred ==> P v` by
    (rpt strip_tac >> qpat_assum `!mc v. MEM mc cs /\ _ ==> P v`
      (qspecl_then [`mc`,`v`] mp_tac) >> simp[]) >>
  qpat_x_assum `!mc v. MEM mc cs /\ _ ==> P v` kall_tac >>
  Cases_on `ALOOKUP mp mc.mc_first_id` >> simp[] >>
  BasicProvers.every_case_tac >> gvs[] >> rpt strip_tac >> gvs[] >>
  TRY (drule ALOOKUP_MEM >> strip_tac) >>
  gvs[DECIDE ``!n:num. n < 2 <=> n = 0 \/ n = 1``,
      DECIDE ``!n:num. n < 3 <=> n = 0 \/ n = 1 \/ n = 2``,
      PULL_EXISTS] >>
  res_tac >> gvs[] >>
  disj2_tac >> qexists_tac `1` >> simp[]
QED

Triviality ac_query_var_before:
  wf_function fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
  a < LENGTH bb.bb_instructions /\ (EL a bb.bb_instructions).inst_opcode <> PHI /\
  MEM op (EL a bb.bb_instructions).inst_operands /\
  ac_get_iszero_operand (dfg_build_function fn) visited op = SOME (Var v) ==>
  ?di. MEM v di.inst_outputs /\ ac_def_before fn bb a di
Proof
  strip_tac >> drule_all ac_query_predicate_before >> strip_tac >>
  `?db j. MEM db fn.fn_blocks /\ j < LENGTH db.bb_instructions /\
          EL j db.bb_instructions = di` by
    (fs[ac_def_before_def] >> metis_tac[MEM_EL]) >>
  `def_available_at fn db (SOME (EL j db.bb_instructions)) v` by
    (`MEM di db.bb_instructions` by metis_tac[EL_MEM] >>
     fs[wf_ssa_def, def_dominates_uses_def] >>
     qpat_x_assum `!bb inst. MEM bb fn.fn_blocks /\ _ ==> _`
       (qspecl_then [`db`,`di`] mp_tac) >> simp[]) >>
  drule_all ac_available_before_cursor >> strip_tac >>
  qexists_tac `inst` >> simp[] >>
  irule ac_def_before_trans >> simp[] >> qexistsl [`db`,`j`] >> simp[]
QED

Triviality ac_def_before_pred:
  ac_def_before fn bb n di /\ MEM v di.inst_outputs /\ boundary_pred fn bb n P ==>
  P v
Proof
  rw[ac_def_before_def, boundary_pred_def, dom_pred_def, prefix_pred_def] >>
  metis_tac[]
QED

Triviality ac_candidate_available:
  wf_function fn /\ wf_ssa fn /\ MEM bb fn.fn_blocks /\
  n < LENGTH bb.bb_instructions /\ boundary_pred fn bb n P /\
  MEM mc (ac_scan_block (dfg_build_function fn) bb.bb_instructions NONE) /\
  mc.mc_second_id = (EL n bb.bb_instructions).inst_id /\
  (mc.mc_first_pred = Var v \/ mc.mc_second_pred = Var v) ==> P v
Proof
  strip_tac >> drule ac_scan_indexed_edge >> strip_tac >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
    metis_tac[wf_function_def, fn_inst_ids_distinct_block] >>
  `j = n` by
    (qpat_x_assum `ALL_DISTINCT _` (mp_tac o REWRITE_RULE [EL_ALL_DISTINCT_EL_EQ]) >>
     disch_then (qspecl_then [`j`,`n`] mp_tac) >> simp[EL_MAP]) >>
  gvs[] >> rename1 `i < n`
  >- (`?di. MEM v di.inst_outputs /\ ac_def_before fn bb i di` by
        (irule ac_query_var_before >> simp[] >> qexists_tac `{}` >> simp[]) >>
      `ac_def_before fn bb n di` by
        (irule ac_def_before_mono >> qexists_tac `i` >> simp[]) >>
      metis_tac[ac_def_before_pred]) >>
  `?di. MEM v di.inst_outputs /\ ac_def_before fn bb n di` by
    (irule ac_query_var_before >> simp[] >> qexists_tac `{}` >> simp[]) >>
  metis_tac[ac_def_before_pred]
QED

Triviality ac_order_append:
  (!n v. n < LENGTH xs /\ (EL n xs).inst_opcode <> PHI /\
    MEM (Var v) (EL n xs).inst_operands ==>
    P v \/ ?j. j < n /\ MEM v (EL j xs).inst_outputs) /\
  (!n v. n < LENGTH ys /\ (EL n ys).inst_opcode <> PHI /\
    MEM (Var v) (EL n ys).inst_operands ==>
    (P v \/ MEM v (FLAT (MAP (\i. i.inst_outputs) xs))) \/
      ?j. j < n /\ MEM v (EL j ys).inst_outputs) ==>
  !n v. n < LENGTH (xs ++ ys) /\ (EL n (xs ++ ys)).inst_opcode <> PHI /\
    MEM (Var v) (EL n (xs ++ ys)).inst_operands ==>
    P v \/ ?j. j < n /\ MEM v (EL j (xs ++ ys)).inst_outputs
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `n < LENGTH xs` >> gvs[EL_APPEND_EQN]
  >- (qpat_x_assum `!n v. _ ==> P v \/ _` (qspecl_then [`n`,`v`] mp_tac) >>
      simp[] >> strip_tac >> simp[] >> disj2_tac >>
      qexists_tac `j` >> simp[]) >>
  qpat_x_assum `!n v. _ ==> (P v \/ _) \/ _`
    (qspecl_then [`n - LENGTH (xs:instruction list)`,`v`] mp_tac) >>
  simp[] >> strip_tac >> simp[]
  >- (disj2_tac >>
      qpat_x_assum `MEM v (FLAT _)` mp_tac >> simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
      rpt strip_tac >> qpat_x_assum `MEM i xs` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
      rename1 `k < LENGTH xs` >> qexists_tac `k` >> gvs[]) >>
  disj2_tac >> qexists_tac `LENGTH (xs:instruction list) + j` >> simp[]
QED

Triviality ac_merge_suffix_order:
  !xs n P mp su out su'.
    wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ MEM bb fn.fn_blocks /\
    DROP n bb.bb_instructions = xs /\ n <= LENGTH bb.bb_instructions /\
    boundary_pred fn bb n P /\ (!k v. MEM (k,Var v) mp ==> P v) /\
    ac_merge_insts (ac_scan_block (dfg_build_function fn) bb.bb_instructions NONE)
      mp su xs = (out,su') ==>
    set (FLAT (MAP (\i. i.inst_outputs) xs)) SUBSET
      set (FLAT (MAP (\i. i.inst_outputs) out)) /\
    (!i. MEM i out /\ i.inst_opcode = PHI ==> MEM i xs) /\
    (!n v. n < LENGTH out /\ (EL n out).inst_opcode <> PHI /\
      MEM (Var v) (EL n out).inst_operands ==>
      P v \/ ?j. j < n /\ MEM v (EL j out).inst_outputs)
Proof
  Induct
  >- simp[ac_merge_insts_def] >>
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `cs = ac_scan_block (dfg_build_function fn) bb.bb_instructions NONE` >>
  `n < LENGTH bb.bb_instructions` by
    (Cases_on `n = LENGTH bb.bb_instructions` >> gvs[] >> decide_tac) >>
  `h = EL n bb.bb_instructions /\ DROP (SUC n) bb.bb_instructions = xs` by
    (qpat_assum `DROP n bb.bb_instructions = h::xs` mp_tac >>
     qpat_x_assum `DROP n bb.bb_instructions = h::xs` kall_tac >>
     simp[Once DROP_CONS_EL] >> metis_tac[]) >>
  `inst_wf h` by
    metis_tac[fn_inst_wf_def, EL_MEM] >>
  `!mc. MEM mc cs /\ (mc.mc_first_id = h.inst_id \/ mc.mc_second_id = h.inst_id)
     ==> h.inst_opcode = ASSERT` by
    (simp[Abbr `cs`] >> rpt strip_tac >> irule ac_scan_names_asserts >>
     metis_tac[wf_function_def, fn_inst_ids_distinct_block, EL_MEM]) >>
  `!v. h.inst_opcode <> PHI /\ MEM (Var v) h.inst_operands ==> P v` by
    (rpt strip_tac >> irule boundary_pred_operand >>
     qexistsl [`bb`,`fn`,`n`] >> gvs[]) >>
  `!mc v. MEM mc cs /\ mc.mc_second_id = h.inst_id /\
    (mc.mc_first_pred = Var v \/ mc.mc_second_pred = Var v) ==> P v` by
    (rpt strip_tac >> irule ac_candidate_available >> simp[Abbr `cs`] >>
     metis_tac[]) >>
  qpat_x_assum `ac_merge_insts _ _ _ _ = _` mp_tac >>
  simp[ac_merge_insts_def] >>
  Cases_on `ac_merge_inst cs mp su h` >>
  rename1 `_ = (mp',t)` >> Cases_on `t` >> rename1 `_ = (mp',chunk,su1)` >>
  simp[] >>
  Cases_on `ac_merge_insts cs mp' su1 xs` >> rename1 `_ = (tail,su2)` >>
  simp[] >> strip_tac >> gvs[] >>
  drule_all ac_chunk_outputs_phis >> strip_tac >>
  drule_all ac_chunk_order >> strip_tac >>
  qabbrev_tac `Q = \v. P v \/ MEM v (FLAT (MAP (\i. i.inst_outputs) chunk))` >>
  `boundary_pred fn bb (SUC n) Q` by
    (`boundary_pred fn bb n Q` by
       (irule boundary_pred_mono >> qexists_tac `P` >> simp[Abbr `Q`]) >>
     fs[boundary_pred_def] >> irule prefix_pred_suc >>
     simp[Abbr `Q`] >> fs[SUBSET_DEF]) >>
  qpat_x_assum `!n P mp su out su'. _`
    (qspecl_then [`SUC n`,`Q`,`mp'`,`su1`,`tail`,`su'`] mp_tac) >>
  impl_tac
  >- (gvs[Abbr `Q`, Abbr `cs`] >> first_assum ACCEPT_TAC) >>
  strip_tac >> gvs[FLAT_APPEND, MAP_APPEND, MEM_APPEND, SUBSET_DEF] >>
  rpt conj_tac
  >- metis_tac[]
  >- (mp_tac (Q.INST [`xs` |-> `chunk`, `ys` |-> `tail`] ac_order_append) >>
      impl_tac >- (fs[Abbr `Q`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      simp[])
QED

Triviality ac_block_transport:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ MEM bb fn.fn_blocks /\
  ac_transform_block (dfg_build_function fn) su bb = (bb',su') ==>
  bb'.bb_label = bb.bb_label /\
  (!i v. MEM i bb.bb_instructions /\ MEM v i.inst_outputs ==>
    ?j. MEM j bb'.bb_instructions /\ MEM v j.inst_outputs) /\
  (!i. MEM i bb'.bb_instructions /\ i.inst_opcode = PHI ==>
    MEM i bb.bb_instructions) /\
  (!n v. n < LENGTH bb'.bb_instructions /\
    (EL n bb'.bb_instructions).inst_opcode <> PHI /\
    MEM (Var v) (EL n bb'.bb_instructions).inst_operands ==>
    (?db di. MEM db fn.fn_blocks /\ MEM di db.bb_instructions /\
      MEM v di.inst_outputs /\ db.bb_label <> bb.bb_label /\
      fn_dominates fn db.bb_label bb.bb_label) \/
    (?j. j < n /\ MEM v (EL j bb'.bb_instructions).inst_outputs))
Proof
  strip_tac >>
  qpat_x_assum `ac_transform_block _ _ _ = _` mp_tac >>
  simp[ac_transform_block_def] >>
  Cases_on `ac_merge_insts (ac_scan_block (dfg_build_function fn) bb.bb_instructions NONE)
    [] su bb.bb_instructions` >> rename1 `_ = (out,su1)` >> simp[] >>
  strip_tac >> gvs[] >>
  mp_tac (Q.SPECL [`bb.bb_instructions`,`0`,
    `\v. ?db di. MEM db fn.fn_blocks /\ MEM di db.bb_instructions /\
      MEM v di.inst_outputs /\ db.bb_label <> bb.bb_label /\
      fn_dominates fn db.bb_label bb.bb_label`,`[]`,`su`,`out`,`su'`]
    ac_merge_suffix_order) >>
  impl_tac >- (simp[boundary_pred_def, dom_pred_def] >> metis_tac[]) >>
  strip_tac >> simp[] >> rpt strip_tac >>
  qpat_x_assum `_ SUBSET _` mp_tac >>
  simp[SUBSET_DEF, MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac[]
QED

Theorem ac_preserves_wf_ssa:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ all_reachable fn /\
  ir_supply_covers_fn su fn ==>
  wf_ssa (FST (ac_transform_function su fn))
Proof
  strip_tac >>
  mp_tac (Q.INST [`su` |-> `su`] ac_function_cfg) >> simp[] >> strip_tac >>
  `ssa_form fn /\ def_dominates_uses fn` by fs[wf_ssa_def] >>
  simp[wf_ssa_def, ac_transform_function_ssa_form] >>
  irule block_transport_def_dominates_uses >> qexists_tac `fn` >> simp[] >>
  simp[ac_transform_function_def] >>
  Cases_on `ac_transform_blocks (dfg_build_function fn) su fn.fn_blocks` >>
  rename1 `_ = (bbs,su')` >> simp[] >>
  drule ac_transform_blocks_rel >> simp[LIST_REL_EL_EQN] >> strip_tac >>
  simp[LIST_REL_EL_EQN] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!n. n < LENGTH fn.fn_blocks ==> _` (qspec_then `n` mp_tac) >>
  simp[] >> strip_tac >>
  `MEM (EL n fn.fn_blocks) fn.fn_blocks` by simp[EL_MEM] >>
  drule_all ac_block_transport >> simp[]
QED
