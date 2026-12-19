(* Scratch: carries of the Mem2Var store line across the first two walk
   passes, SimplifyCFG (position 1, row 0 to 1) and MakeSSA (position 2,
   row 1 to 2).  Statements only. *)
Theory o2M2vStoreLineCarryScratch
Ancestors
  o2M2vStoreLineScratch simplifyCfgDefs simplifyCfgReachuses makeSsaDefs
  o1PassContract unitShapeDefs cfgWf irSupply venomFnScheduleRunner
  algebraicOptDefs phiTransform affineFoldingDefs assignElimDefs
  venomWeakSsaDefs o1ContractMakeSsaPtrOk makeSsaCurrentLockstepShape
  makeSsaOrder simplifyCfgStruct venomInst venomWf list rich_list
  makeSsaCurrentWfSsa makeSsaCurrentHistoryOwner makeSsaCurrentCertificate
  makeSsaCurrentSingleNonphiDef makeSsaCurrentAllocation makeSsaRfAllocation
  makeSsaCurrentOccurrence venomInstructionPositionProps
  makeSsaCurrentTreeTrace makeSsaCurrentTokens venomExecProps alist
  makeSsaCurrentSourceCuts makeSsaCurrentRenameTrace makeSsaCurrentCarrierOwner
  makeSsaCurrentFinalBlock livenessTransferProofs makeSsaPresortNamedCertificate
  venomFnInstsProofs

(* Hypotheses as simplify_cfg_o2_first_step's, plus the line at row 0. *)
Theorem m2v_store_line_simplify_cfg_carry:
  !fn.
    wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
    scfg_jnz_condition_ok fn /\ fn_defs_reach_uses fn /\
    EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn) /\
    m2v_store_line 0 fn ==>
    m2v_store_line 1 (simplify_cfg_fn fn)
Proof
  cheat (* statement only *)
QED

Theorem m2v_mssa_lit_mem[local]:
  MEM (Lit w) ops ==>
  MEM (Lit w) (MAP (\op. case op of Var u => Var (orig u) | _ => op) ops)
Proof
  simp[MEM_MAP] >> strip_tac >> qexists_tac `Lit w` >> simp[]
QED

Theorem m2v_mssa_addr_back[local]:
  (!i. MEM i (fn_insts fn') ==> mssa_inst_origin orig fn i) /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) ==>
  !v. m2v_addr_member k fn' ao v ==>
      m2v_addr_member k fn (orig ao) (orig v)
Proof
  strip_tac >> ho_match_mp_tac m2v_addr_member_ind >>
  rpt conj_tac >> rpt strip_tac
  >- simp[m2v_addr_member_rules]
  >- (qpat_x_assum `!i. MEM i (fn_insts fn') ==> _` drule >>
      simp[mssa_inst_origin_def] >> strip_tac >> gvs[EVERY_MEM] >>
      metis_tac[m2v_addr_member_rules])
  >- (qpat_x_assum `!i. MEM i (fn_insts fn') ==> _` drule >>
      simp[mssa_inst_origin_def] >> strip_tac >> gvs[EVERY_MEM] >>
      metis_tac[])
  >> qpat_x_assum `!i. MEM i (fn_insts fn') ==> _` drule >>
  simp[mssa_inst_origin_def] >> strip_tac >>
  gvs[sccpDefsTheory.is_sccp_foldable_def] >>
  metis_tac[m2v_addr_member_rules, mssa_map_var_mem, m2v_mssa_lit_mem]
QED

Theorem m2v_mssa_no_leading_phi[local]:
  !bbs. EVERY (\i. i.inst_opcode <> PHI) (fn_insts_blocks bbs) ==>
    ~blocks_have_leading_phi bbs
Proof
  Induct >> simp[fn_insts_blocks_def, blocks_have_leading_phi_def] >>
  Cases_on `h.bb_instructions` >> gvs[]
QED

Theorem m2v_mssa_partition[local]:
  bb_well_formed bb ==>
  FILTER (\i. ~is_pseudo i.inst_opcode /\ ~is_terminator i.inst_opcode)
    bb.bb_instructions ++
  FILTER (\i. is_terminator i.inst_opcode) bb.bb_instructions =
  FILTER (\i. ~is_pseudo i.inst_opcode) bb.bb_instructions
Proof
  strip_tac >>
  drule bb_well_formed_front_nonterminators >> strip_tac >>
  fs[bb_well_formed_def] >>
  `!op. is_terminator op ==> ~is_pseudo op` by
    (Cases >> simp[is_terminator_def, is_pseudo_def]) >>
  `FILTER (\i. is_terminator i.inst_opcode) (FRONT bb.bb_instructions) = []` by
    fs[FILTER_EQ_NIL, EVERY_MEM] >>
  qspec_then `bb.bb_instructions` mp_tac APPEND_FRONT_LAST >>
  simp[] >> disch_then (fn th => CONV_TAC
    (ONCE_DEPTH_CONV (REWR_CONV (SYM th)))) >>
  simp[FILTER_APPEND_DISTRIB, FILTER_EQ] >> fs[EVERY_MEM]
QED

Theorem m2v_mssa_block_ids[local]:
  wf_function fn /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
  make_ssa_current_fn s fn = (fn',s') /\
  lookup_block l fn.fn_blocks = SOME bb ==>
  ?bb'. lookup_block l fn'.fn_blocks = SOME bb' /\
    MAP (\i. i.inst_id)
      (FILTER (\i. ~is_pseudo i.inst_opcode) bb'.bb_instructions) =
    MAP (\i. i.inst_id)
      (FILTER (\i. ~is_pseudo i.inst_opcode) bb.bb_instructions)
Proof
  strip_tac >>
  `~blocks_have_leading_phi fn.fn_blocks` by
    (irule m2v_mssa_no_leading_phi >> fs[fn_insts_def]) >>
  `bb_well_formed bb` by metis_tac[wf_function_def, venomExecPropsTheory.lookup_block_MEM] >>
  qpat_x_assum `make_ssa_current_fn _ _ = _` mp_tac >>
  simp[make_ssa_current_fn_def, simplify_current_phis_if_def] >>
  Cases_on `fn_entry_label fn` >> simp[] >-
    (strip_tac >> gvs[] >> metis_tac[]) >>
  pairarg_tac >> simp[] >> pairarg_tac >> simp[] >>
  strip_tac >> gvs[] >>
  drule_all add_phi_nodes_supply_prefix >> strip_tac >>
  `ALL_DISTINCT (MAP basic_block_bb_label bbs1)` by
    metis_tac[makeSsaCurrentPropsTheory.add_phi_nodes_supply_labels,
              wf_function_def, fn_labels_def] >>
  drule_all rename_current_blocks_lookup_signatures >> strip_tac >>
  rename1 `lookup_block l bbs2 = SOME renamed` >>
  `lookup_block l (MAP make_ssa_order_block bbs2) =
    SOME (make_ssa_order_block renamed)` by
    (irule lookup_block_map_relation >> simp[make_ssa_order_block_label]) >>
  qexists_tac `make_ssa_order_block renamed` >> simp[] >>
  `!op. is_terminator op ==> ~is_pseudo op` by
    (Cases >> simp[is_terminator_def, is_pseudo_def]) >>
  `FILTER (\i. ~is_pseudo i.inst_opcode /\ ~is_terminator i.inst_opcode) pre = [] /\
   FILTER (\i. is_terminator i.inst_opcode) pre = []` by
    fs[FILTER_EQ_NIL, EVERY_MEM, is_pseudo_def, is_terminator_def] >>
  qpat_x_assum `MAP _ renamed.bb_instructions = _`
    (mp_tac o Q.AP_TERM `\xs. MAP (FST o SND)
      (FILTER (\p. ~is_pseudo (FST p) /\ ~is_terminator (FST p)) xs ++
       FILTER (\p. is_terminator (FST p)) xs)`) >>
  simp[FILTER_MAP, combinTheory.o_DEF, MAP_MAP_o,
       FILTER_APPEND_DISTRIB] >>
  rewrite_tac[GSYM MAP_APPEND] >>
  simp[m2v_mssa_partition] >> strip_tac >>
  `(\i. ~is_pseudo i.inst_opcode /\ ~is_pseudo i.inst_opcode /\
      ~is_terminator i.inst_opcode) =
    (\i. ~is_pseudo i.inst_opcode /\ ~is_terminator i.inst_opcode) /\
   (\i. ~is_pseudo i.inst_opcode /\ is_terminator i.inst_opcode) =
    (\i. is_terminator i.inst_opcode)` by
    (simp[FUN_EQ_THM] >> metis_tac[]) >>
  drule m2v_mssa_partition >>
  disch_then (assume_tac o Q.AP_TERM `MAP (\i. i.inst_id)`) >>
  simp[make_ssa_order_block_def, FILTER_APPEND_DISTRIB, FILTER_FILTER,
       FILTER_EQ_NIL] >> fs[MAP_APPEND]
QED

Theorem m2v_mssa_history_original[local]:
  current_wf_precleanup_certificate s fn renamed s' A H events /\
  MEM (t,v,n) H /\ (!l. ~current_actual_inserted fn v l) ==>
  ?l i j. t = CurrentOriginal l i j
Proof
  strip_tac >>
  `?visited. current_wf_history_provenance A visited H` by
    (qpat_assum `current_wf_precleanup_certificate _ _ _ _ _ _ _`
      (strip_assume_tac o REWRITE_RULE [current_wf_precleanup_certificate_def]) >>
     drule (cj 1 current_wf_tree_history_provenance) >>
     simp[current_wf_history_provenance_def] >> metis_tac[]) >>
  `?l. MEM (t,v) (FLAT (A l))` by metis_tac[current_wf_history_provenance_def] >>
  drule_all current_wf_precleanup_annotation_lookup >> strip_tac >>
  drule_all current_wf_precleanup_insertion_lookup >> strip_tac >>
  `old.bb_label = l` by metis_tac[lookup_block_label] >>
  `!i. MEM i pre ==> ~MEM v i.inst_outputs` by metis_tac[] >>
  qpat_x_assum `MEM (t,v) (FLAT (A l))` mp_tac >>
  simp[current_block_annotations_def, FLAT_APPEND, MEM_APPEND] >> strip_tac
  >- (gvs[current_inserted_annotations_def, MEM_FLAT, MEM_MAP] >>
      metis_tac[]) >>
  `MEM t (MAP FST (FLAT (current_original_annotations l 0 old.bb_instructions)))` by
    (simp[MEM_MAP] >> qexists_tac `(t,v)` >> simp[]) >>
  drule current_original_annotations_key >> metis_tac[]
QED

Theorem m2v_mssa_single_owner[local]:
  MEM db fn.fn_blocks /\ MEM di db.bb_instructions /\
  di.inst_outputs = [v] /\
  LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)) = 1 /\
  current_wf_token_owner fn (CurrentOriginal l ix ox) v ==>
  l = db.bb_label /\ ix < LENGTH db.bb_instructions /\
  EL ix db.bb_instructions = di /\ ox = 0
Proof
  strip_tac >> fs[current_wf_token_owner_def] >>
  rename1 `lookup_block l fn.fn_blocks = SOME old` >>
  `MEM old fn.fn_blocks /\ MEM (EL ix old.bb_instructions) old.bb_instructions /\
    MEM v (EL ix old.bb_instructions).inst_outputs` by
    metis_tac[lookup_block_MEM, EL_MEM] >>
  `old = db /\ EL ix old.bb_instructions = di` by
    (mp_tac (Q.INST [`a` |-> `old`, `b` |-> `db`,
          `i` |-> `EL ix old.bb_instructions`, `j` |-> `di`] current_single_def_occurrence) >>
     simp[]) >>
  gvs[] >> metis_tac[lookup_block_label]
QED

Theorem m2v_mssa_history_single[local]:
  current_wf_phi_context s fn renamed s' A H events /\
  entry_block fn = SOME eb /\ current_history_valid V H /\
  MEM di (fn_insts fn) /\ di.inst_opcode <> PHI /\ di.inst_outputs = [v] /\
  LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)) = 1 /\
  MEM (t,v,n) H /\ MEM (t',v,n') H ==> n = n'
Proof
  strip_tac >>
  `current_wf_precleanup_certificate s fn renamed s' A H events /\
    wf_function fn /\ fn_inst_wf fn /\ fn_defs_reach_uses fn /\
    all_reachable fn /\ first_block_no_preds fn` by fs[current_wf_phi_context_def] >>
  `?db. MEM db fn.fn_blocks /\ MEM di db.bb_instructions` by metis_tac[mssa_mem_fn_insts] >>
  `!l. ~current_actual_inserted fn v l` by
    (match_mp_tac (Q.INST [`db` |-> `db`, `di` |-> `di`, `entry` |-> `eb`]
        current_single_nonphi_def_not_inserted) >> simp[]) >>
  `(?l i j. t = CurrentOriginal l i j) /\
   (?l i j. t' = CurrentOriginal l i j)` by metis_tac[m2v_mssa_history_original] >>
  `current_wf_token_owner fn t v /\ current_wf_token_owner fn t' v` by
    metis_tac[current_history_precleanup_token_owner] >>
  `t = t'` by
    (gvs[] >>
     `!l i j. current_wf_token_owner fn (CurrentOriginal l i j) v ==>
      l = db.bb_label /\ i < LENGTH db.bb_instructions /\
      EL i db.bb_instructions = di /\ j = 0` by
       (rpt gen_tac >> strip_tac >> irule m2v_mssa_single_owner >> metis_tac[]) >>
     res_tac >> gvs[] >>
     metis_tac[fn_inst_ids_distinct_position_unique, wf_function_def]) >>
  metis_tac[current_history_entry_name, optionTheory.SOME_11]
QED

Theorem m2v_mssa_ordinary_site[local]:
  current_wf_phi_context s fn renamed s' A H events /\
  entry_block fn = SOME eb /\ MEM bb renamed /\
  MEM inst' bb.bb_instructions /\ inst'.inst_opcode <> PHI ==>
  ?ev old pre i rs E.
    MEM ev events /\ lookup_block (current_event_label ev) fn.fn_blocks = SOME old /\
    A (current_event_label ev) = current_block_annotations old pre /\
    i < LENGTH old.bb_instructions /\ (EL i old.bb_instructions).inst_opcode <> PHI /\
    current_source_cut A ev (LENGTH pre + i) rs E /\
    EL (LENGTH pre + i) (current_event_renamed_block ev).bb_instructions = inst' /\
    inst'.inst_id = (EL i old.bb_instructions).inst_id /\
    inst'.inst_opcode = (EL i old.bb_instructions).inst_opcode /\
    inst'.inst_operands = rename_current_operands rs (EL i old.bb_instructions).inst_operands
Proof
  strip_tac >>
  `current_wf_precleanup_certificate s fn renamed s' A H events /\
    wf_function fn /\ all_reachable fn` by fs[current_wf_phi_context_def] >>
  drule_all current_wf_precleanup_block_shape >> strip_tac >>
  drule_all current_wf_phi_context_lookup >> strip_tac >>
  `lookup_block (current_event_label ev) fn.fn_blocks = SOME old` by simp[] >>
  drule current_wf_precleanup_structural >> strip_tac >>
  drule_all current_wf_certificate_actual_prefix >> strip_tac >>
  drule_all current_wf_edge_shape_ordinary_member >> strip_tac >>
  `(EL n (current_event_renamed_block ev).bb_instructions).inst_opcode <> PHI` by simp[] >>
  drule_all current_wf_event_ordinary_source_index >> strip_tac >>
  drule_all current_wf_edge_shape_ordinary_index >> strip_tac >>
  `?rs E. current_source_cut A ev (LENGTH pre + i) rs E` by
    metis_tac[current_wf_event_source_cut_exists, arithmeticTheory.LESS_IMP_LESS_OR_EQ] >>
  drule_all current_wf_event_source_cut_step >> strip_tac >>
  qexistsl_tac [`ev`, `old`, `pre`, `i`, `rs`, `E`] >>
  gvs[current_inst_trace_def]
QED

Theorem m2v_mssa_site_operands[local]:
  current_wf_phi_context s fn renamed s' A H events /\
  entry_block fn = SOME eb /\ MEM ev events /\
  lookup_block (current_event_label ev) fn.fn_blocks = SOME old /\
  A (current_event_label ev) = current_block_annotations old pre /\
  i < LENGTH old.bb_instructions /\ (EL i old.bb_instructions).inst_opcode <> PHI /\
  current_source_cut A ev (LENGTH pre + i) rs E /\
  MEM (Var v) (EL i old.bb_instructions).inst_operands ==>
  ?t. MEM (t,v,latest_current_name rs v) H
Proof
  strip_tac >>
  `current_wf_precleanup_certificate s fn renamed s' A H events /\
    wf_function fn /\ all_reachable fn /\ ir_supply_covers_fn s fn /\
    ir_supply_inst_ok s` by fs[current_wf_phi_context_def] >>
  drule_all current_wf_ordinary_demand >> strip_tac >>
  drule_all current_wf_precleanup_cut_name >> strip_tac >>
  `LENGTH (collect_phis old.bb_instructions) <= i` by
    metis_tac[current_wf_nonphi_after_collect] >>
  `i <= LENGTH old.bb_instructions` by decide_tac >>
  metis_tac[current_carrier_cut_token_owned_name]
QED

Theorem m2v_mssa_site_single_output[local]:
  current_wf_phi_context s fn renamed s' A H events /\
  entry_block fn = SOME eb /\ MEM ev events /\
  lookup_block (current_event_label ev) fn.fn_blocks = SOME old /\
  A (current_event_label ev) = current_block_annotations old pre /\
  i < LENGTH old.bb_instructions /\ (EL i old.bb_instructions).inst_outputs = [v] /\
  EL (LENGTH pre + i) (current_event_renamed_block ev).bb_instructions = inst' ==>
  ?t n. inst'.inst_outputs = [n] /\ MEM (t,v,n) H
Proof
  strip_tac >>
  `current_wf_precleanup_certificate s fn renamed s' A H events /\
    wf_function fn /\ all_reachable fn /\ ir_supply_covers_fn s fn /\
    ir_supply_inst_ok s` by fs[current_wf_phi_context_def] >>
  drule_all current_wf_precleanup_names >> strip_tac >>
  `current_event_trace A H ev /\ current_event_valid A (FLAT (MAP block_ir_vars ins)) ev` by
    fs[EVERY_MEM] >>
  drule_all current_wf_event_output_relation >> strip_tac >>
  `old.bb_label = current_event_label ev` by metis_tac[lookup_block_label] >>
  `LENGTH pre + i < LENGTH (A (current_event_label ev)) /\
   0 < LENGTH (EL (LENGTH pre + i) (A (current_event_label ev))) /\
   EL 0 (EL (LENGTH pre + i) (A (current_event_label ev))) =
     (CurrentOriginal (current_event_label ev) i 0,v)` by
    (mp_tac (Q.INST [`k` |-> `i`, `j` |-> `0`] current_wf_original_annotation_index) >>
     simp[]) >>
  `MAP SND (EL (LENGTH pre + i) (A (current_event_label ev))) = [v]` by
    (mp_tac (Q.INST [`new` |-> `old with bb_instructions := pre ++ old.bb_instructions`]
       current_block_annotations_owners) >>
     simp[LIST_REL_EL_EQN] >> strip_tac >>
     first_x_assum (qspec_then `LENGTH pre + i` mp_tac) >>
     simp[EL_APPEND_EQN]) >>
  `LIST_REL (\(t,v) n. current_token_name H t = SOME n)
     (EL (LENGTH pre + i) (A (current_event_label ev))) inst'.inst_outputs` by
    (`LENGTH (A (current_event_label ev)) =
       LENGTH (current_event_renamed_block ev).bb_instructions` by
       metis_tac[LIST_REL_LENGTH, LENGTH_MAP] >>
     `LENGTH pre + i < LENGTH (current_event_renamed_block ev).bb_instructions` by simp[] >>
     qpat_x_assum `LIST_REL _ _ _` (strip_assume_tac o ONCE_REWRITE_RULE [LIST_REL_EL_EQN]) >>
     first_x_assum (qspec_then `LENGTH pre + i` mp_tac) >>
     asm_simp_tac bool_ss [EL_MAP]) >>
  `?n. inst'.inst_outputs = [n] /\
       current_token_name H (CurrentOriginal (current_event_label ev) i 0) = SOME n` by
    (Cases_on `EL (LENGTH pre + i) (A (current_event_label ev))` >> gvs[]) >>
  `?w. MEM (CurrentOriginal (current_event_label ev) i 0,w,n) H` by
    (irule current_token_name_allocated >> simp[]) >>
  `current_wf_token_owner fn (CurrentOriginal (current_event_label ev) i 0) v` by
    simp[current_wf_token_owner_def] >>
  metis_tac[current_history_precleanup_token_owner, current_wf_token_owner_functional]
QED

Theorem m2v_mssa_no_phi_input[local]:
  all_reachable fn /\ fn_defs_reach_uses fn /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) ==> make_ssa_input_ok fn
Proof
  simp[make_ssa_input_ok_def, fn_phi_operands_single_def_def,
    fn_phis_cover_preds_def, fn_phi_outputs_single_def_def,
    fn_phis_non_degenerate_def, EVERY_MEM] >>
  metis_tac[mssa_mem_fn_insts]
QED

Theorem m2v_mssa_context[local]:
  make_ssa_input_ok fn /\ wf_function fn /\ fn_inst_wf fn /\
  first_block_no_preds fn /\ first_block_no_phi fn /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (fn',s') ==>
  ?eb renamed A H events V.
    entry_block fn = SOME eb /\ current_history_valid V H /\
    current_wf_phi_context s fn renamed s' A H events /\
    fn'.fn_blocks = MAP make_ssa_order_block renamed
Proof
  strip_tac >>
  `?eb. entry_block fn = SOME eb` by
    (Cases_on `fn.fn_blocks` >> gvs[wf_function_def, fn_has_entry_def, entry_block_def]) >>
  `all_reachable fn` by fs[make_ssa_input_ok_def] >>
  drule_all make_ssa_presort_named_certificate >> strip_tac >>
  qpat_assum `current_structural_certificate _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [current_wf_precleanup_certificate_stages]) >>
  `~blocks_have_leading_phi fn.fn_blocks` by
    (irule m2v_mssa_no_leading_phi >> fs[fn_insts_def]) >>
  qexistsl_tac [`eb`,`renamed`,`A`,`H`,`events`,`V`] >>
  gvs[simplify_current_phis_if_def, current_wf_phi_context_def, make_ssa_input_ok_def] >>
  metis_tac[]
QED

Theorem m2v_mssa_history_site[local]:
  current_wf_phi_context s fn renamed s' A H events /\
  entry_block fn = SOME eb /\ fn'.fn_blocks = MAP make_ssa_order_block renamed /\
  MEM src (fn_insts fn) /\ MEM dst (fn_insts fn') /\
  dst.inst_opcode <> PHI /\ dst.inst_id = src.inst_id ==>
  ?rs. dst.inst_opcode = src.inst_opcode /\
    dst.inst_operands = rename_current_operands rs src.inst_operands /\
    (!v. MEM (Var v) src.inst_operands ==> ?t. MEM (t,v,latest_current_name rs v) H) /\
    (!v. src.inst_outputs = [v] ==> ?t n. dst.inst_outputs = [n] /\ MEM (t,v,n) H)
Proof
  strip_tac >>
  `MEM dst (fn_insts_blocks renamed)` by
    (qpat_assum `MEM dst (fn_insts fn')` mp_tac >>
     rewrite_tac[fn_insts_def] >>
     qpat_assum `fn'.fn_blocks = _` (fn th => rewrite_tac[th]) >>
     rewrite_tac[make_ssa_order_blocks_insts_mem]) >>
  `?bb. MEM bb renamed /\ MEM dst bb.bb_instructions` by
    metis_tac[MEM_fn_insts_blocks_iff] >>
  drule_all m2v_mssa_ordinary_site >> strip_tac >>
  `MEM (EL i old.bb_instructions) (fn_insts fn)` by
    metis_tac[lookup_block_MEM, EL_MEM, mssa_mem_fn_insts] >>
  `fn_inst_ids_distinct fn` by fs[current_wf_phi_context_def, wf_function_def] >>
  `EL i old.bb_instructions = src` by metis_tac[fn_insts_id_unique] >>
  qexists_tac `rs` >> simp[] >> conj_tac >> rpt strip_tac
  >- (irule m2v_mssa_site_operands >> metis_tac[]) >>
  irule m2v_mssa_site_single_output >> metis_tac[]
QED

Theorem m2v_filter_rank[local]:
  !xs i. i < LENGTH xs /\ P (EL i xs) ==>
    LENGTH (FILTER P (TAKE i xs)) < LENGTH (FILTER P xs) /\
    EL (LENGTH (FILTER P (TAKE i xs))) (FILTER P xs) = EL i xs
Proof
  Induct >> simp[] >> Cases_on `i` >> rw[] >> gvs[]
QED

Theorem m2v_filter_rank_lt[local]:
  !xs i j. i < j /\ j < LENGTH xs /\ P (EL i xs) ==>
    LENGTH (FILTER P (TAKE i xs)) < LENGTH (FILTER P (TAKE j xs))
Proof
  Induct >> simp[] >> rpt gen_tac >> Cases_on `i` >> Cases_on `j` >>
  rw[] >> gvs[] >> res_tac >> simp[]
QED

Theorem m2v_mssa_order[local]:
  ALL_DISTINCT (MAP instruction_inst_id (FILTER (\i. ~is_pseudo i.inst_opcode) xs)) /\
  MAP instruction_inst_id (FILTER (\i. ~is_pseudo i.inst_opcode) xs) =
    MAP instruction_inst_id (FILTER (\i. ~is_pseudo i.inst_opcode) ys) /\
  i < LENGTH xs /\ j < LENGTH xs /\ p < LENGTH ys /\ q < LENGTH ys /\
  ~is_pseudo (EL i xs).inst_opcode /\ ~is_pseudo (EL j xs).inst_opcode /\
  ~is_pseudo (EL p ys).inst_opcode /\ ~is_pseudo (EL q ys).inst_opcode /\
  (EL i xs).inst_id = (EL p ys).inst_id /\
  (EL j xs).inst_id = (EL q ys).inst_id /\ i < j ==> p < q
Proof
  strip_tac >>
  qabbrev_tac `P = \i:instruction. ~is_pseudo i.inst_opcode` >>
  `!ls k. k < LENGTH ls /\ P (EL k ls) ==>
     LENGTH (FILTER P (TAKE k ls)) < LENGTH (MAP instruction_inst_id (FILTER P ls)) /\
     EL (LENGTH (FILTER P (TAKE k ls))) (MAP instruction_inst_id (FILTER P ls)) =
     (EL k ls).inst_id` by
    (rpt strip_tac >> drule_all m2v_filter_rank >> simp[EL_MAP]) >>
  `P (EL i xs) /\ P (EL j xs) /\ P (EL p ys) /\ P (EL q ys)` by simp[Abbr `P`] >>
  res_tac >>
  `LENGTH (FILTER P (TAKE i xs)) = LENGTH (FILTER P (TAKE p ys)) /\
    LENGTH (FILTER P (TAKE j xs)) = LENGTH (FILTER P (TAKE q ys))` by
    metis_tac[ALL_DISTINCT_EL_IMP] >>
  `LENGTH (FILTER P (TAKE i xs)) < LENGTH (FILTER P (TAKE j xs))` by
    metis_tac[m2v_filter_rank_lt] >>
  CCONTR_TAC >>
  `q < p \/ q = p` by decide_tac >>
  fs[] >>
  `LENGTH (FILTER P (TAKE q ys)) < LENGTH (FILTER P (TAKE p ys))` by
    metis_tac[m2v_filter_rank_lt] >>
  decide_tac
QED

Theorem m2v_filtered_distinct[local]:
  !xs. ALL_DISTINCT (MAP f xs) ==> ALL_DISTINCT (MAP f (FILTER P xs))
Proof
  Induct >> rw[MEM_MAP, MEM_FILTER] >> metis_tac[]
QED

Theorem m2v_same_ids_member[local]:
  MAP instruction_inst_id (FILTER (\i. ~is_pseudo i.inst_opcode) xs) =
    MAP instruction_inst_id (FILTER (\i. ~is_pseudo i.inst_opcode) ys) /\
  MEM inst xs /\ ~is_pseudo inst.inst_opcode ==>
  ?inst'. MEM inst' ys /\ ~is_pseudo inst'.inst_opcode /\ inst'.inst_id = inst.inst_id
Proof
  strip_tac >>
  `MEM inst.inst_id (MAP instruction_inst_id (FILTER (\i. ~is_pseudo i.inst_opcode) xs))` by
    (simp[MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
  qpat_x_assum `MEM inst.inst_id (MAP _ _)` mp_tac >>
  qpat_assum `MAP _ _ = MAP _ _` (fn th => rewrite_tac[th]) >>
  simp[MEM_MAP, MEM_FILTER] >> metis_tac[]
QED

Theorem m2v_mssa_path_before[local]:
  fn_inst_ids_distinct f /\ ALL_DISTINCT (fn_labels f) /\ ALL_DISTINCT (fn_labels g) /\
  (!bb. MEM bb f.fn_blocks ==> ?bb'.
    MEM bb' g.fn_blocks /\ bb'.bb_label = bb.bb_label /\
    MAP instruction_inst_id (FILTER (\i. ~is_pseudo i.inst_opcode) bb'.bb_instructions) =
    MAP instruction_inst_id (FILTER (\i. ~is_pseudo i.inst_opcode) bb.bb_instructions)) /\
  MEM br f.fn_blocks /\ MEM br' g.fn_blocks /\ br.bb_label = br'.bb_label /\
  j < LENGTH br.bb_instructions /\ j' < LENGTH br'.bb_instructions /\
  ~is_pseudo (EL j br.bb_instructions).inst_opcode /\
  ~is_pseudo (EL j' br'.bb_instructions).inst_opcode /\
  (EL j br.bb_instructions).inst_id = (EL j' br'.bb_instructions).inst_id /\
  path <> [] /\ LAST path = br.bb_label /\
  fn_path_inst_before f path j (k,i) inst /\ ~is_pseudo inst.inst_opcode ==>
  ?i' inst'. fn_path_inst_before g path j' (k,i') inst' /\
    inst'.inst_id = inst.inst_id /\ ~is_pseudo inst'.inst_opcode
Proof
  strip_tac >> fs[fn_path_inst_before_def] >>
  rename1 `EL i bb.bb_instructions = inst` >>
  qpat_x_assum `!bb. MEM bb f.fn_blocks ==> _` drule >>
  strip_tac >>
  `MEM inst bb.bb_instructions` by metis_tac[EL_MEM] >>
  `?inst'. MEM inst' bb'.bb_instructions /\ ~is_pseudo inst'.inst_opcode /\
     inst'.inst_id = inst.inst_id` by metis_tac[m2v_same_ids_member] >>
  qpat_x_assum `MEM inst' bb'.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `inst' = EL i' bb'.bb_instructions` >>
  qexistsl_tac [`i'`,`inst'`] >> simp[] >>
  conj_tac >-
    (strip_tac >>
     `bb.bb_label = br.bb_label` by
       (qpat_assum `path <> []` (mp_tac o MATCH_MP LAST_EL) >>
        simp[arithmeticTheory.PRE_SUB1] >> metis_tac[]) >>
     `bb' = br'` by metis_tac[makeSsaCurrentCfgTheory.distinct_labels_same_block] >>
     `bb = br` by metis_tac[makeSsaCurrentCfgTheory.distinct_labels_same_block] >>
     irule m2v_mssa_order >>
     qexistsl_tac [`i`,`j`,`bb.bb_instructions`,`br'.bb_instructions`] >>
     simp[] >>
     metis_tac[m2v_filtered_distinct, fn_inst_ids_block_distinct]) >>
  metis_tac[]
QED

Theorem m2v_mssa_matching_blocks[local]:
  wf_function fn /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
  make_ssa_current_fn s fn = (fn',s') ==>
  (!bb. MEM bb fn.fn_blocks ==> ?bb'.
    MEM bb' fn'.fn_blocks /\ bb'.bb_label = bb.bb_label /\
    MAP instruction_inst_id (FILTER (\i. ~is_pseudo i.inst_opcode) bb'.bb_instructions) =
    MAP instruction_inst_id (FILTER (\i. ~is_pseudo i.inst_opcode) bb.bb_instructions)) /\
  (!bb'. MEM bb' fn'.fn_blocks ==> ?bb.
    MEM bb fn.fn_blocks /\ bb.bb_label = bb'.bb_label /\
    MAP instruction_inst_id (FILTER (\i. ~is_pseudo i.inst_opcode) bb.bb_instructions) =
    MAP instruction_inst_id (FILTER (\i. ~is_pseudo i.inst_opcode) bb'.bb_instructions))
Proof
  strip_tac >> drule makeSsaCurrentPropsTheory.make_ssa_current_fn_labels >> strip_tac >>
  conj_tac >> rpt strip_tac
  >- (`lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
        metis_tac[venomExecProofsTheory.wf_lookup_block] >>
      drule_all m2v_mssa_block_ids >> strip_tac >>
      metis_tac[lookup_block_member_label]) >>
  `lookup_block bb'.bb_label fn'.fn_blocks = SOME bb'` by
    (irule venomExecProofsTheory.MEM_lookup_block >>
     fs[wf_function_def, fn_labels_def]) >>
  drule_all make_ssa_current_fn_lookup_block_rev >> strip_tac >>
  drule_all m2v_mssa_block_ids >> strip_tac >>
  metis_tac[lookup_block_member_label, optionTheory.SOME_11]
QED

Theorem m2v_mssa_matching_inst[local]:
  (!bb. MEM bb f.fn_blocks ==> ?bb'.
    MEM bb' g.fn_blocks /\ bb'.bb_label = bb.bb_label /\
    MAP instruction_inst_id (FILTER (\i. ~is_pseudo i.inst_opcode) bb'.bb_instructions) =
    MAP instruction_inst_id (FILTER (\i. ~is_pseudo i.inst_opcode) bb.bb_instructions)) /\
  MEM src (fn_insts f) /\ ~is_pseudo src.inst_opcode ==>
  ?dst. MEM dst (fn_insts g) /\ ~is_pseudo dst.inst_opcode /\ dst.inst_id = src.inst_id
Proof
  strip_tac >>
  `?bb. MEM bb f.fn_blocks /\ MEM src bb.bb_instructions` by metis_tac[mssa_mem_fn_insts] >>
  first_x_assum drule >> strip_tac >>
  metis_tac[m2v_same_ids_member, mssa_mem_fn_insts]
QED

Theorem m2v_ssa_one_def[local]:
  wf_ssa fn /\ MEM d (fn_insts fn) /\ MEM v d.inst_outputs ==>
  LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)) = 1
Proof
  strip_tac >>
  `MEM d (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn))` by simp[MEM_FILTER] >>
  `LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)) <= 1` by
    (irule makeSsaCurrentCfgTheory.ssa_outputs_single_def >> fs[wf_ssa_def,ssa_form_def]) >>
  Cases_on `FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)` >> fs[] >> Cases_on `t` >> fs[]
QED

Theorem m2v_mssa_write_forward[local]:
  current_wf_phi_context s fn renamed s' A H events /\
  entry_block fn = SOME eb /\ current_history_valid V H /\
  fn'.fn_blocks = MAP make_ssa_order_block renamed /\ wf_ssa fn' /\
  (!d. MEM d (fn_insts fn) /\ ~is_pseudo d.inst_opcode ==>
          ?d'. MEM d' (fn_insts fn') /\ ~is_pseudo d'.inst_opcode /\ d'.inst_id = d.inst_id) /\
  MEM a (fn_insts fn) /\ a.inst_outputs = [ao] /\ a.inst_opcode = ALLOCA /\
  MEM a' (fn_insts fn') /\ a'.inst_outputs = [ao'] /\ MEM (ta,ao,ao') H ==>
  !v. m2v_write_member 1 fn ao v ==> !t n. MEM (t,v,n) H ==>
          m2v_write_member 2 fn' ao' n
Proof
  strip_tac >>
  ho_match_mp_tac m2v_write_member_ind >>
  rpt conj_tac >> rpt strip_tac
  >- (`a.inst_opcode <> PHI` by simp[] >>
      `n = ao'` by metis_tac[m2v_mssa_history_single] >>
      gvs[] >> irule (cj 1 m2v_write_member_rules) >>
      irule m2v_ssa_one_def >> metis_tac[MEM]) >>
  `?d'. MEM d' (fn_insts fn') /\ ~is_pseudo d'.inst_opcode /\ d'.inst_id = i.inst_id` by
    metis_tac[is_pseudo_def] >>
  `d'.inst_opcode <> PHI` by metis_tac[is_pseudo_def] >>
  drule_all m2v_mssa_history_site >> strip_tac >>
  rename1 `!tok name. MEM (tok,srcv,name) H ==> m2v_write_member 2 fn' ao' name` >>
  rename1 `i.inst_outputs = [dstv]` >>
  `MEM (Var srcv) i.inst_operands` by fs[] >>
  `?tok. MEM (tok,srcv,latest_current_name rs srcv) H` by metis_tac[] >>
  `?tok nn. d'.inst_outputs = [nn] /\ MEM (tok,dstv,nn) H` by metis_tac[] >>
  `n = nn` by
    (irule (Q.INST [`di` |-> `i`, `v` |-> `dstv`] m2v_mssa_history_single) >>
     simp[] >> metis_tac[]) >>
  `m2v_write_member 2 fn' ao' (latest_current_name rs srcv)` by metis_tac[] >>
  `LENGTH (FILTER (\d. MEM n d.inst_outputs) (fn_insts fn')) = 1` by
    (irule m2v_ssa_one_def >> metis_tac[MEM]) >>
  gvs[rename_current_operands_def] >>
  Cases_on `d'.inst_opcode = ASSIGN` >> gvs[]
  >- (irule (cj 2 m2v_write_member_rules) >> simp[] >>
      qexistsl_tac [`d'`, `latest_current_name rs srcv`] >> simp[]) >>
  irule (cj 3 m2v_write_member_rules) >> simp[] >>
  qexistsl_tac [`d'`, `latest_current_name rs srcv`] >> simp[]
QED

Theorem m2v_mem_write_not_pseudo[local]:
  mem_write_ops inst = SOME ops ==> ~is_pseudo inst.inst_opcode
Proof
  Cases_on `inst.inst_opcode` >> simp[memLocDefsTheory.mem_write_ops_def, is_pseudo_def]
QED

Theorem m2v_rename_operands_map[local]:
  !ops. rename_current_operands rs ops =
    MAP (\op. case op of Var u => Var (latest_current_name rs u) | _ => op) ops
Proof
  Induct >> simp[rename_current_operands_def] >>
  Cases_on `h` >> simp[rename_current_operands_def]
QED

Theorem m2v_mssa_history_write[local]:
  current_wf_phi_context s fn renamed s' A H events /\
  entry_block fn = SOME eb /\ fn'.fn_blocks = MAP make_ssa_order_block renamed /\
  MEM wi (fn_insts fn) /\ MEM wi' (fn_insts fn') /\
  ~is_pseudo wi'.inst_opcode /\ wi'.inst_id = wi.inst_id /\
  mem_write_ops wi = SOME ops /\ ops.iao_ofst = Var w ==>
  ?ops' t n. mem_write_ops wi' = SOME ops' /\
    ops'.iao_ofst = Var n /\ MEM (t,w,n) H
Proof
  strip_tac >>
  `wi'.inst_opcode <> PHI` by metis_tac[is_pseudo_def] >>
  drule_all m2v_mssa_history_site >> strip_tac >>
  qpat_assum `wi'.inst_operands = rename_current_operands _ _`
    (assume_tac o REWRITE_RULE [m2v_rename_operands_map]) >>
  mp_tac (Q.INST [`inst'` |-> `wi`, `inst` |-> `wi'`,
    `f` |-> `\op. case op of Var u => Var (latest_current_name rs u) | _ => op`] mssa_write_offset_map) >>
  simp[] >> Cases_on `mem_write_ops wi'` >> simp[] >> strip_tac >>
  `?t. MEM (t,w,latest_current_name rs w) H` by metis_tac[] >>
  metis_tac[]
QED

Theorem m2v_addr_member_row_down[local]:
  !v. m2v_addr_member 2 fn ao v ==> m2v_addr_member 1 fn ao v
Proof
  ho_match_mp_tac m2v_addr_member_ind >>
  rpt conj_tac >> rpt strip_tac
  >- simp[m2v_addr_member_rules]
  >- (irule (cj 2 m2v_addr_member_rules) >> metis_tac[])
  >- (irule (cj 3 m2v_addr_member_rules) >> metis_tac[]) >>
  irule (cj 4 m2v_addr_member_rules) >> simp[] >> metis_tac[]
QED

Theorem m2v_path_inst_member[local]:
  fn_path_inst_before fn path j p inst ==> MEM inst (fn_insts fn)
Proof
  Cases_on `p` >> simp[fn_path_inst_before_def] >> metis_tac[EL_MEM, mssa_mem_fn_insts]
QED

Theorem m2v_store_line_make_ssa_carry:
  !s fn fn' s'.
    wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
    first_block_no_phi fn /\ all_reachable fn /\ fn_defs_reach_uses fn /\
    EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn) /\
    ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
    make_ssa_current_fn s fn = (fn',s') /\
    m2v_store_line 1 fn ==>
    m2v_store_line 2 fn'
Proof
  rpt gen_tac >> strip_tac >>
  `make_ssa_input_ok fn` by metis_tac[m2v_mssa_no_phi_input] >>
  drule_all m2v_mssa_context >> strip_tac >>
  drule_all mssa_origin >> strip_tac >>
  `wf_ssa fn'` by metis_tac[mssa_wf_ssa] >>
  `fn_inst_ids_distinct fn'` by metis_tac[makeSsaPresortShapeTheory.make_ssa_sorted_wf_components] >>
  `fn_inst_ids_distinct fn /\ ALL_DISTINCT (fn_labels fn) /\ ALL_DISTINCT (fn_labels fn')` by
    (drule makeSsaCurrentPropsTheory.make_ssa_current_fn_labels >>
     fs[wf_function_def, fn_labels_def]) >>
  drule_all m2v_mssa_matching_blocks >> strip_tac >>
  drule_all makeSsaPresortShapeTheory.make_ssa_sorted_cfg >> strip_tac >>
  `!path. is_fn_path fn' path ==> is_fn_path fn path` by
    (mp_tac (Q.INST [`fn` |-> `fn'`, `fn'` |-> `fn`]
      simplifyCfgDataflowTheory.is_fn_path_edge_mono) >> simp[]) >>
  `!d. MEM d (fn_insts fn) /\ ~is_pseudo d.inst_opcode ==>
      ?d'. MEM d' (fn_insts fn') /\ ~is_pseudo d'.inst_opcode /\ d'.inst_id = d.inst_id` by
    (rpt strip_tac >> irule m2v_mssa_matching_inst >> metis_tac[]) >>
  `!ao v. m2v_addr_member 2 fn' ao v ==> m2v_addr_member 1 fn (orig ao) (orig v)` by
    metis_tac[m2v_mssa_addr_back, m2v_addr_member_row_down] >>
  rewrite_tac[m2v_store_line_def] >>
  rpt gen_tac >> strip_tac >>
  rename1 `a'.inst_outputs = [ao']` >>
  `mssa_inst_origin orig fn a'` by metis_tac[] >>
  `?a. MEM a (fn_insts fn) /\ a.inst_id = a'.inst_id /\
     a.inst_opcode = ALLOCA /\ a.inst_outputs = [orig ao'] /\
     a.inst_operands = [Lit 32w]` by
    (qpat_x_assum `mssa_inst_origin orig fn a'` (strip_assume_tac o REWRITE_RULE [mssa_inst_origin_def]) >>
     gvs[] >> metis_tac[]) >>
  `?ta. MEM (ta,orig ao',ao') H` by
    (`a'.inst_opcode <> PHI /\ a'.inst_id = a.inst_id` by simp[] >>
     drule_all (Q.INST [`src` |-> `a`, `dst` |-> `a'`] m2v_mssa_history_site) >>
     strip_tac >>
     qpat_x_assum `!v. a.inst_outputs = [v] ==> _` (qspec_then `orig ao'` mp_tac) >>
     simp[]) >>
  `?st v x. MEM st (fn_insts fn) /\ st.inst_opcode = MSTORE /\
    st.inst_operands = [Var v;x] /\ m2v_addr_member 1 fn (orig ao') v` by
    (rename1 `st'.inst_operands = [Var w';x']` >>
     `mssa_inst_origin orig fn st'` by metis_tac[] >>
     qpat_x_assum `mssa_inst_origin orig fn st'` (strip_assume_tac o REWRITE_RULE [mssa_inst_origin_def]) >>
     gvs[] >> metis_tac[]) >>
  `!bb j v rest path.
        MEM bb fn.fn_blocks /\ j < LENGTH bb.bb_instructions /\
        ((EL j bb.bb_instructions).inst_opcode = MLOAD \/
         (EL j bb.bb_instructions).inst_opcode = RETURN) /\
        (EL j bb.bb_instructions).inst_operands = Var v :: rest /\
        m2v_addr_member 1 fn (orig ao') v /\
        is_fn_path fn path /\ path <> [] /\
        (?entry. fn_entry_label fn = SOME entry /\ HD path = entry) /\
        LAST path = bb.bb_label /\
        (?p. fn_path_inst_before fn path j p a) ==>
        ?q w_inst ops w.
          fn_path_inst_before fn path j q w_inst /\
          mem_write_ops w_inst = SOME ops /\ ops.iao_ofst = Var w /\
          m2v_write_member 1 fn (orig ao') w` by
    (qpat_x_assum `m2v_store_line 1 fn` mp_tac >>
     rewrite_tac[m2v_store_line_def] >> disch_then (qspecl_then [`a`,`orig ao'`] mp_tac) >>
     simp[] >> impl_tac >- (qexistsl_tac [`st'`,`v'`,`x'`] >> simp[]) >>
     simp[]) >>
  rpt gen_tac >> strip_tac >>
  rename1 `MEM bb' fn'.fn_blocks` >>
  rename1 `j' < LENGTH bb'.bb_instructions` >>
  qabbrev_tac `rd' = EL j' bb'.bb_instructions` >>
  rename1 `rd'.inst_operands = Var readv :: rest` >>
  `MEM rd' (fn_insts fn')` by metis_tac[EL_MEM, mssa_mem_fn_insts] >>
  `mssa_inst_origin orig fn rd'` by metis_tac[] >>
  `?rd. MEM rd (fn_insts fn) /\ rd.inst_id = rd'.inst_id /\
    rd.inst_opcode = rd'.inst_opcode /\
    rd.inst_operands = MAP (\op. case op of Var u => Var (orig u) | _ => op) rd'.inst_operands` by
    (qpat_x_assum `mssa_inst_origin orig fn rd'` (strip_assume_tac o REWRITE_RULE [mssa_inst_origin_def]) >>
     gvs[] >> metis_tac[]) >>
  `~is_pseudo rd'.inst_opcode /\ ~is_pseudo rd.inst_opcode` by
    fs[is_pseudo_def] >>
  qpat_assum `!bb'. MEM bb' fn'.fn_blocks ==> _` drule >> strip_tac >>
  rename1 `MEM bb fn.fn_blocks` >>
  `?rl. MEM rl bb.bb_instructions /\ ~is_pseudo rl.inst_opcode /\ rl.inst_id = rd'.inst_id` by
    (`MEM rd' bb'.bb_instructions` by metis_tac[EL_MEM] >>
     metis_tac[m2v_same_ids_member]) >>
  `rl = rd` by metis_tac[mssa_mem_fn_insts, fn_insts_id_unique] >>
  `?j. j < LENGTH bb.bb_instructions /\ EL j bb.bb_instructions = rd` by metis_tac[MEM_EL] >>
  `?p. fn_path_inst_before fn path j p a` by
    (qpat_x_assum `fn_path_inst_before fn' path j' p a'` mp_tac >>
     Cases_on `p` >> strip_tac >>
     `~is_pseudo a'.inst_opcode` by simp[is_pseudo_def] >>
     mp_tac (Q.INST [`f` |-> `fn'`,`g` |-> `fn`,`br` |-> `bb'`,`br'` |-> `bb`,
                        `j` |-> `j'`,`j'` |-> `j`,`k` |-> `q`,`i` |-> `r`,
                        `inst` |-> `a'`,`path` |-> `path`] m2v_mssa_path_before) >>
     impl_tac >- (unabbrev_all_tac >> asm_rewrite_tac[] >> metis_tac[]) >>
     strip_tac >>
     qpat_assum `fn_path_inst_before fn path j _ inst'` (assume_tac o MATCH_MP m2v_path_inst_member) >>
     `inst' = a` by metis_tac[fn_insts_id_unique] >>
     metis_tac[]) >>
  `?q wi ops w.
          fn_path_inst_before fn path j q wi /\ mem_write_ops wi = SOME ops /\
          ops.iao_ofst = Var w /\ m2v_write_member 1 fn (orig ao') w` by
    (qpat_x_assum `!bb j v rest path. _` (qspecl_then [`bb`,`j`,`orig readv`,
      `MAP (\op. case op of Var u => Var (orig u) | _ => op) rest`,`path`] mp_tac) >>
     simp[] >> metis_tac[]) >>
  `~is_pseudo wi.inst_opcode` by metis_tac[m2v_mem_write_not_pseudo] >>
  Cases_on `q` >>
  rename1 `fn_path_inst_before fn path j (wk,ix) wi` >>
  (mp_tac (Q.INST [`f` |-> `fn`, `g` |-> `fn'`, `br` |-> `bb`, `br'` |-> `bb'`,
                   `j` |-> `j`, `j'` |-> `j'`, `k` |-> `wk`, `i` |-> `ix`,
                   `inst` |-> `wi`, `path` |-> `path`] m2v_mssa_path_before) >>
   impl_tac >- (unabbrev_all_tac >> asm_rewrite_tac[] >> metis_tac[]) >>
   strip_tac) >>
  `MEM wi (fn_insts fn)` by
    (irule m2v_path_inst_member >> qexistsl_tac [`j`,`(wk,ix)`,`path`] >> simp[]) >>
  `MEM inst' (fn_insts fn')` by
    (irule m2v_path_inst_member >> qexistsl_tac [`j'`,`(wk,i')`,`path`] >> simp[]) >>
  mp_tac (Q.INST [`wi` |-> `wi`, `wi'` |-> `inst'`, `ops` |-> `ops`, `w` |-> `w`,
     `s` |-> `s`, `s'` |-> `s'`, `fn` |-> `fn`, `fn'` |-> `fn'`,
     `renamed` |-> `renamed`, `A` |-> `A`, `H` |-> `H`, `events` |-> `events`,
     `eb` |-> `eb`] m2v_mssa_history_write) >>
  asm_rewrite_tac[] >> strip_tac >>
  rename1 `MEM (tw,w,n) H` >>
  `m2v_write_member 2 fn' ao' n` by
    (mp_tac (Q.INST [`a` |-> `a`, `a'` |-> `a'`, `ao` |-> `orig ao'`, `ao'` |-> `ao'`,
       `ta` |-> `ta`, `s` |-> `s`, `s'` |-> `s'`, `fn` |-> `fn`, `fn'` |-> `fn'`,
       `renamed` |-> `renamed`, `A` |-> `A`, `H` |-> `H`, `events` |-> `events`,
       `V` |-> `V`, `eb` |-> `eb`] m2v_mssa_write_forward) >>
     simp[] >> disch_then (qspec_then `w` mp_tac) >> simp[] >>
     disch_then (qspecl_then [`tw`,`n`] mp_tac) >> simp[]) >>
  qexistsl_tac [`(wk,i')`,`inst'`,`ops'`,`n`] >> simp[]
QED

(* AlgebraicOptimization, row 4 to 5: M loses the fold arm and W the
   zero-offset copies. *)
Theorem m2v_store_line_algebraic_opt_carry:
  !s fn fn' s'.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
    ao_transform_function_supply s fn = (fn',s') /\
    m2v_store_line 4 fn ==>
    m2v_store_line 5 fn'
Proof
  cheat (* statement only *)
QED

(* PhiElimination, row 2 to 3. *)
Theorem m2v_store_line_phi_elim_carry:
  !fn.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    m2v_store_line 2 fn ==>
    m2v_store_line 3 (phiTransform$transform_function fn)
Proof
  cheat (* statement only *)
QED

(* AffineFolding, row 3 to 4. *)
Theorem m2v_store_line_affine_folding_carry:
  !fn.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    m2v_store_line 3 fn ==>
    m2v_store_line 4 (af_transform_function fn)
Proof
  cheat (* statement only *)
QED

(* SCCP, row 5 to 6. *)
Theorem m2v_store_line_sccp_carry:
  !fn fn'.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    sccp_function fn = SOME fn' /\
    m2v_store_line 5 fn ==>
    m2v_store_line 6 fn'
Proof
  cheat (* statement only *)
QED

(* SimplifyCFG, row 6 to 7: the input is in weak SSA with PHIs. *)
Theorem m2v_store_line_simplify_cfg_phi_carry:
  !fn.
    wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
    first_block_no_phi fn /\ scfg_jnz_condition_ok fn /\ ssa_weak fn /\
    m2v_store_line 6 fn ==>
    m2v_store_line 7 (simplify_cfg_fn fn)
Proof
  cheat (* statement only *)
QED

(* AssignElimination, row 7 to 8. *)
Theorem m2v_store_line_assign_elim_carry:
  !fn.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    m2v_store_line 7 fn ==>
    m2v_store_line 8 (assign_elim_function fn)
Proof
  cheat (* statement only *)
QED
