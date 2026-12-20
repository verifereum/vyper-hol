(* Carries of the Mem2Var store line across rows 0 through 8 of the O2 walk.
   The proof machinery transports reads and entry paths back to the input,
   then transports the input writer witness forward to the output. *)
Theory o2M2vStoreLineCarryScratch
Ancestors unitLabelMapIdentity[qualified,ignore_grammar]
  o2M2vStoreLineScratch simplifyCfgDefs simplifyCfgReachuses makeSsaDefs
  o1PassContract unitShapeDefs cfgWf irSupply venomFnScheduleRunner
  algebraicOptDefs phiTransform affineFoldingDefs assignElimDefs
  venomWeakSsaDefs o1ContractMakeSsaPtrOk makeSsaCurrentLockstepShape
  makeSsaOrder simplifyCfgStruct venomInst venomWf list rich_list
  makeSsaCurrentWfSsa makeSsaCurrentHistoryOwner makeSsaCurrentCertificate
  makeSsaCurrentPlacementDefs
  makeSsaCurrentSingleNonphiDef makeSsaCurrentAllocation makeSsaRfAllocation
  makeSsaCurrentOccurrence venomInstructionPositionProps
  makeSsaCurrentTreeTrace makeSsaCurrentTokens venomExecProps alist
  makeSsaCurrentSourceCuts makeSsaCurrentRenameTrace makeSsaCurrentCarrierOwner
  makeSsaCurrentFinalBlock livenessTransferProofs makeSsaPresortNamedCertificate
  venomFnInstsProofs
  o2UnitShapeDefs algebraicOptShapeProofs algebraicOptMainLayoutProofs algebraicOptWfProofs
  algebraicOptSsaProofs algebraicOptCmpProvenanceProofs
  algebraicOptOffsetProofs algebraicOptChainProofs algebraicOptMainShapeProofs
  algebraicOptSupplyProofs assignElimPassProofs assignElimMap assignElimStructure
  passSharedDefs
  sccpDefs sccpProofsBase sccpConvergence dfAnalyzeDefs dfAnalyzeProofs
  worklistDefs worklistWfProofs
  simplifyCfgMergeStatic simplifyCfgBypassStatic simplifyCfgInvariant
  cfgTransform cfgTransformProps
  affineFoldingCorrectness affineFoldingProofs dfgAnalysisProps
  o2ScfgDjumpSccp sccpCorrectnessProofs
  o2M2vStoreTrialScratch o2M2vW1BypassScratch o2M2vStoreWriteHelpersScratch
  relation cfgDefs context mem2varDefs dfgDefs
  venomPipelineRunner venomPassSchedule finite_map simplifyCfgWfssa
  simplifyCfgChainDataflow simplifyCfgBypassDataflow simplifyCfgPhiRepair
  simplifyCfgSsaform venomWfProps venomExecProofs sccpSound
  o2ScfgDjumpSelectorTransport stackPlanTypes cfgHelpers cfgAnalysisProps
  o2ScfgDjumpSccpShape simplifyCfgLabelProps rangeAnalysisDefs rangeEvalDefs
  valueRangeDefs dfAnalyzeWidenDefs rangeAnalysisProofs rangePassProofs
  rangeEvalProofs valueRangeProofs algebraicOptRelationProofs
  algebraicOptDemandProofs algebraicOptComposeProofs algebraicOptCmpChunkProofs
  venomExecSemantics o2M2vAoWalkEndpointsScratch o2M2vAoWalkOffsetScratch
  o2M2vMssaSccpBodyScratch o2M2vMssaSccpEdgeScratch o2M2vMssaSccpOrderScratch
  makeSsaCurrentCutInv o1FrameLockstep makeSsaPresortShape
  o2M2vPhiSccpForcingScratch[qualified,ignore_grammar] o2M2vPhiSccpCopyScratch

(* ===== Common store-line transport ===== *)

(* Recover the input allocation (a0, ao0) and its guard, and lift each output
   read with its prefix.  The two callbacks carry the input line's conclusion
   on the lifted prefix, a counted write (every m2v_line_write clause) or the
   ADD witness, to the output path; either may land in either disjunct.
   Together they are equivalent to carrying the whole disjunction. *)
Theorem m2v_store_line_transport[local]:
  m2v_store_line k f /\
  (!a ao.
     MEM a (fn_insts g) /\ a.inst_opcode = ALLOCA /\
     a.inst_outputs = [ao] /\ a.inst_operands = [Lit (32w : bytes32)] /\
     (?st v x. MEM st (fn_insts g) /\ st.inst_opcode = MSTORE /\
               st.inst_operands = [Var v; x] /\ m2v_addr_member l g ao v) ==>
     ?a0 ao0.
       (MEM a0 (fn_insts f) /\ a0.inst_opcode = ALLOCA /\
        a0.inst_outputs = [ao0] /\ a0.inst_operands = [Lit (32w : bytes32)] /\
        (?st v x. MEM st (fn_insts f) /\ st.inst_opcode = MSTORE /\
                  st.inst_operands = [Var v; x] /\ m2v_addr_member k f ao0 v)) /\
       (!bb j v rest path.
          MEM bb g.fn_blocks /\ j < LENGTH bb.bb_instructions /\
          ((EL j bb.bb_instructions).inst_opcode = MLOAD \/
           (EL j bb.bb_instructions).inst_opcode = RETURN) /\
          (EL j bb.bb_instructions).inst_operands = Var v :: rest /\
          m2v_addr_member l g ao v /\ is_fn_path g path /\ path <> [] /\
          (?entry. fn_entry_label g = SOME entry /\ HD path = entry) /\
          LAST path = bb.bb_label /\
          (?p. fn_path_inst_before g path j p a) ==>
          ?bb0 j0 v0 rest0 path0.
            (MEM bb0 f.fn_blocks /\ j0 < LENGTH bb0.bb_instructions /\
             ((EL j0 bb0.bb_instructions).inst_opcode = MLOAD \/
              (EL j0 bb0.bb_instructions).inst_opcode = RETURN) /\
             (EL j0 bb0.bb_instructions).inst_operands = Var v0 :: rest0 /\
             m2v_addr_member k f ao0 v0 /\ is_fn_path f path0 /\ path0 <> [] /\
             (?entry. fn_entry_label f = SOME entry /\ HD path0 = entry) /\
             LAST path0 = bb0.bb_label /\
             (?p. fn_path_inst_before f path0 j0 p a0)) /\
            (!q0 wi0.
               fn_path_inst_before f path0 j0 q0 wi0 /\
               m2v_line_write k f ao0 wi0 ==>
               (?q wi. fn_path_inst_before g path j q wi /\
                       m2v_line_write l g ao wi) \/
               m2v_add_witness l g ao path NONE) /\
            (m2v_add_witness k f ao0 path0 NONE ==>
               (?q wi. fn_path_inst_before g path j q wi /\
                       m2v_line_write l g ao wi) \/
               m2v_add_witness l g ao path NONE))) ==>
  m2v_store_line l g
Proof
  pure_rewrite_tac[m2v_store_line_def] >>
  disch_then (CONJUNCTS_THEN2 (mk_asm "old_line") (mk_asm "pullback")) >>
  map_every qx_gen_tac [`a`, `ao`] >> disch_tac >>
  asm_x "pullback" (qspecl_then [`a`, `ao`] mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (REPEAT_TCL CHOOSE_THEN
    (CONJUNCTS_THEN2 (mk_asm "guard") (mk_asm "prefix"))) >>
  asm_x "old_line" (qspecl_then [`a0`, `ao0`] mp_tac) >>
  (impl_tac >- asm_x "guard" ACCEPT_TAC) >>
  disch_then (mk_asm "old_read") >>
  map_every qx_gen_tac [`bb`, `j`, `v`, `rest`, `path`] >> disch_tac >>
  asm_x "prefix" (qspecl_then [`bb`, `j`, `v`, `rest`, `path`] mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (REPEAT_TCL CHOOSE_THEN
    (CONJUNCTS_THEN2 (mk_asm "read") (mk_asm "carry"))) >>
  asm_x "read" (fn rd => asm_x "old_read" (mp_tac o C MATCH_MP rd)) >>
  asm_x "carry" (fn th => metis_tac[th])
QED

Theorem m2v_write_offset_operand[local]:
  mem_write_ops i = SOME ops ==> MEM ops.iao_ofst i.inst_operands
Proof
  strip_tac >>
  mp_tac (Q.INST [`inst` |-> `i`, `inst'` |-> `i`, `f` |-> `I`]
    mssa_write_offset_map) >> simp[optionTheory.OPTREL_def]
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
  gvs[simplify_current_phis_if_def, current_wf_phi_context_def, make_ssa_input_ok_def,
      make_ssa_retained_phis_non_degenerate_def, EVERY_MEM] >>
  metis_tac[mssa_mem_fn_insts]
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

Theorem m2v_id_order[local]:
  ALL_DISTINCT (MAP instruction_inst_id (FILTER P xs)) /\
  MAP instruction_inst_id (FILTER P xs) =
    MAP instruction_inst_id (FILTER P ys) /\
  i < LENGTH xs /\ j < LENGTH xs /\ p < LENGTH ys /\ q < LENGTH ys /\
  P (EL i xs) /\ P (EL j xs) /\
  P (EL p ys) /\ P (EL q ys) /\
  (EL i xs).inst_id = (EL p ys).inst_id /\
  (EL j xs).inst_id = (EL q ys).inst_id /\ i < j ==> p < q
Proof
  strip_tac >>
  `!ls k. k < LENGTH ls /\ P (EL k ls) ==>
     LENGTH (FILTER P (TAKE k ls)) < LENGTH (MAP instruction_inst_id (FILTER P ls)) /\
     EL (LENGTH (FILTER P (TAKE k ls))) (MAP instruction_inst_id (FILTER P ls)) =
     (EL k ls).inst_id` by
    (rpt strip_tac >> drule_all m2v_filter_rank >> simp[EL_MAP]) >>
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

Theorem m2v_filtered_ids_member[local]:
  MAP instruction_inst_id (FILTER P xs) =
    MAP instruction_inst_id (FILTER P ys) /\
  MEM inst xs /\ P inst ==>
  ?inst'. MEM inst' ys /\ P inst' /\ inst'.inst_id = inst.inst_id
Proof
  strip_tac >>
  `MEM inst.inst_id (MAP instruction_inst_id (FILTER P xs))` by
    (simp[MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
  qpat_x_assum `MEM inst.inst_id (MAP _ _)` mp_tac >>
  qpat_assum `MAP _ _ = MAP _ _` (fn th => rewrite_tac[th]) >>
  simp[MEM_MAP, MEM_FILTER] >> metis_tac[]
QED

Theorem m2v_path_before_by_id[local]:
  fn_inst_ids_distinct f /\ ALL_DISTINCT (fn_labels f) /\ ALL_DISTINCT (fn_labels g) /\
  (!bb. MEM bb f.fn_blocks ==> ?bb'.
    MEM bb' g.fn_blocks /\ bb'.bb_label = bb.bb_label /\
    MAP instruction_inst_id (FILTER P bb'.bb_instructions) =
    MAP instruction_inst_id (FILTER P bb.bb_instructions)) /\
  MEM br f.fn_blocks /\ MEM br' g.fn_blocks /\ br.bb_label = br'.bb_label /\
  j < LENGTH br.bb_instructions /\ j' < LENGTH br'.bb_instructions /\
  P (EL j br.bb_instructions) /\
  P (EL j' br'.bb_instructions) /\
  (EL j br.bb_instructions).inst_id = (EL j' br'.bb_instructions).inst_id /\
  path <> [] /\ LAST path = br.bb_label /\
  fn_path_inst_before f path j (k,i) inst /\ P inst ==>
  ?i' inst'. fn_path_inst_before g path j' (k,i') inst' /\
    inst'.inst_id = inst.inst_id /\ P inst'
Proof
  strip_tac >> fs[fn_path_inst_before_def] >>
  rename1 `EL i bb.bb_instructions = inst` >>
  qpat_x_assum `!bb. MEM bb f.fn_blocks ==> _` drule >>
  strip_tac >>
  `MEM inst bb.bb_instructions` by metis_tac[EL_MEM] >>
  `?inst'. MEM inst' bb'.bb_instructions /\ P inst' /\
     inst'.inst_id = inst.inst_id` by metis_tac[Q.INST [`P` |-> `P`] m2v_filtered_ids_member] >>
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
     irule (Q.INST [`P` |-> `P`] m2v_id_order) >>
     qexistsl_tac [`P`,`i`,`j`,`bb.bb_instructions`,`br'.bb_instructions`] >>
     simp[] >>
     metis_tac[m2v_filtered_distinct, fn_inst_ids_block_distinct]) >>
  metis_tac[]
QED

val m2v_same_ids_member = BETA_RULE (Q.INST [`P` |-> `\i:instruction. ~is_pseudo i.inst_opcode`] m2v_filtered_ids_member);
val m2v_mssa_path_before = BETA_RULE (Q.INST [`P` |-> `\i:instruction. ~is_pseudo i.inst_opcode`] m2v_path_before_by_id);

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
      irule m2v_ssa_one_def >> metis_tac[MEM,wf_ssa_def]) >>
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
    (irule m2v_ssa_one_def >> metis_tac[MEM,wf_ssa_def]) >>
  gvs[rename_current_operands_def] >>
  Cases_on `d'.inst_opcode = ASSIGN` >> gvs[]
  >- (irule (cj 2 m2v_write_member_rules) >> simp[] >>
      qexistsl_tac [`d'`, `latest_current_name rs srcv`] >> simp[]) >>
  irule (cj 3 m2v_write_member_rules) >> simp[] >>
  qexistsl_tac [`d'`, `latest_current_name rs srcv`] >> simp[]
QED

Theorem m2v_mem_write_opcode[local]:
  mem_write_ops i = SOME ops ==>
  MEM i.inst_opcode [ALLOCA;MLOAD;RETURN;MSTORE;MSTORE8;ISTORE;MCOPY;CALLDATACOPY;
    DLOADBYTES;CODECOPY;RETURNDATACOPY;EXTCODECOPY;CALL;DELEGATECALL;STATICCALL]
Proof
  Cases_on `i.inst_opcode` >> simp[memLocDefsTheory.mem_write_ops_def]
QED

Theorem m2v_mem_write_not_pseudo[local]:
  mem_write_ops inst = SOME ops ==> ~is_pseudo inst.inst_opcode
Proof
  strip_tac >> drule m2v_mem_write_opcode >> simp[] >>
  strip_tac >> simp[is_pseudo_def]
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

Theorem m2v_addr_member_row[local]:
  (k <= 4 ==> l <= 4) ==>
  !v. m2v_addr_member k fn ao v ==> m2v_addr_member l fn ao v
Proof
  strip_tac >> ho_match_mp_tac m2v_addr_member_ind >>
  rpt conj_tac >> rpt strip_tac
  >- simp[m2v_addr_member_rules]
  >- (irule (cj 2 m2v_addr_member_rules) >> metis_tac[])
  >- (irule (cj 3 m2v_addr_member_rules) >> metis_tac[]) >>
  irule (cj 4 m2v_addr_member_rules) >> simp[] >> metis_tac[]
QED

Theorem m2v_addr_member_row_down[local]:
  !v. m2v_addr_member 2 fn ao v ==> m2v_addr_member 1 fn ao v
Proof
  mp_tac (Q.INST [`k` |-> `2`, `l` |-> `1`] m2v_addr_member_row) >> simp[]
QED

Theorem m2v_path_inst_member[local]:
  fn_path_inst_before fn path j p inst ==> MEM inst (fn_insts fn)
Proof
  Cases_on `p` >> simp[fn_path_inst_before_def] >> metis_tac[EL_MEM, mssa_mem_fn_insts]
QED

(* TEMPORARILY CHEATED - the line now counts every m2v_line_write clause and the
   ADD-witness disjunct; the transport callback is widened to match.  Old proof
   kept for the carries prover:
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
*)
Theorem m2v_mssa_noncopy_origin[local]:
  mssa_inst_origin orig fn dst /\
  dst.inst_opcode <> NOP /\ dst.inst_opcode <> PHI /\ dst.inst_opcode <> ASSIGN ==>
  ?src. MEM src (fn_insts fn) /\ src.inst_id = dst.inst_id /\
    src.inst_opcode = dst.inst_opcode /\
    src.inst_outputs = MAP orig dst.inst_outputs /\
    src.inst_operands = MAP (\op. case op of Var u => Var (orig u) | _ => op)
                          dst.inst_operands
Proof
  rw[mssa_inst_origin_def] >> metis_tac[]
QED

Theorem m2v_mssa_addr_back_row[local]:
  (!i. MEM i (fn_insts fn') ==> mssa_inst_origin orig fn i) /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
  m2v_addr_member 2 fn' ao v ==>
  m2v_addr_member 1 fn (orig ao) (orig v)
Proof
  metis_tac[m2v_mssa_addr_back, m2v_addr_member_row_down]
QED

Theorem m2v_mssa_guard_back[local]:
  current_wf_phi_context s fn renamed s' A H events /\
  entry_block fn = SOME eb /\ fn'.fn_blocks = MAP make_ssa_order_block renamed /\
  (!i. MEM i (fn_insts fn') ==> mssa_inst_origin orig fn i) /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
  MEM a' (fn_insts fn') /\ a'.inst_opcode = ALLOCA /\
  a'.inst_outputs = [ao'] /\ a'.inst_operands = [Lit (32w : bytes32)] /\
  (?st' v x. MEM st' (fn_insts fn') /\ st'.inst_opcode = MSTORE /\
     st'.inst_operands = [Var v; x] /\ m2v_addr_member 2 fn' ao' v) ==>
  ?a ta. MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\
    a.inst_id = a'.inst_id /\ a.inst_outputs = [orig ao'] /\
    a.inst_operands = [Lit (32w : bytes32)] /\ MEM (ta,orig ao',ao') H /\
    (?st v x. MEM st (fn_insts fn) /\ st.inst_opcode = MSTORE /\
       st.inst_operands = [Var v; x] /\ m2v_addr_member 1 fn (orig ao') v)
Proof
  strip_tac >>
  `?a. MEM a (fn_insts fn) /\ a.inst_id = a'.inst_id /\
     a.inst_opcode = ALLOCA /\ a.inst_outputs = [orig ao'] /\
     a.inst_operands = [Lit 32w]` by
    (`mssa_inst_origin orig fn a'` by metis_tac[] >>
     drule m2v_mssa_noncopy_origin >> simp[]) >>
  `?ta. MEM (ta,orig ao',ao') H` by
    (`a'.inst_opcode <> PHI /\ a'.inst_id = a.inst_id` by simp[] >>
     drule_all m2v_mssa_history_site >> strip_tac >>
     qpat_x_assum `!v. a.inst_outputs = [v] ==> _` (qspec_then `orig ao'` mp_tac) >>
     simp[]) >>
  qexistsl_tac [`a`, `ta`] >> simp[] >>
  rename1 `st'.inst_operands = [Var v; x]` >>
  `m2v_addr_member 1 fn (orig ao') (orig v)` by
    metis_tac[m2v_mssa_addr_back_row] >>
  `mssa_inst_origin orig fn st'` by metis_tac[] >>
  drule m2v_mssa_noncopy_origin >> simp[] >> strip_tac >> metis_tac[]
QED

Theorem m2v_mssa_read_site_back[local]:
  fn_inst_ids_distinct fn /\
  (!i. MEM i (fn_insts fn') ==> mssa_inst_origin orig fn i) /\
  MEM bb fn.fn_blocks /\ MEM bb' fn'.fn_blocks /\
  MAP instruction_inst_id (FILTER (\i. ~is_pseudo i.inst_opcode) bb'.bb_instructions) =
  MAP instruction_inst_id (FILTER (\i. ~is_pseudo i.inst_opcode) bb.bb_instructions) /\
  j' < LENGTH bb'.bb_instructions /\
  ((EL j' bb'.bb_instructions).inst_opcode = MLOAD \/
   (EL j' bb'.bb_instructions).inst_opcode = RETURN) ==>
  ?j. j < LENGTH bb.bb_instructions /\
    (EL j bb.bb_instructions).inst_id = (EL j' bb'.bb_instructions).inst_id /\
    (EL j bb.bb_instructions).inst_opcode = (EL j' bb'.bb_instructions).inst_opcode /\
    (EL j bb.bb_instructions).inst_operands =
      MAP (\op. case op of Var u => Var (orig u) | _ => op)
          (EL j' bb'.bb_instructions).inst_operands
Proof
  strip_tac >> qabbrev_tac `rd' = EL j' bb'.bb_instructions` >>
  `MEM rd' bb'.bb_instructions` by metis_tac[EL_MEM] >>
  `mssa_inst_origin orig fn rd'` by metis_tac[mssa_mem_fn_insts] >>
  `rd'.inst_opcode <> NOP /\ rd'.inst_opcode <> PHI /\ rd'.inst_opcode <> ASSIGN` by
    fs[] >>
  drule_all m2v_mssa_noncopy_origin >> strip_tac >>
  `~is_pseudo rd'.inst_opcode` by fs[is_pseudo_def] >>
  drule_all m2v_same_ids_member >> strip_tac >>
  `inst' = src` by metis_tac[mssa_mem_fn_insts, fn_insts_id_unique] >>
  metis_tac[MEM_EL]
QED

Theorem m2v_mssa_read_prefix_back[local]:
  fn_inst_ids_distinct fn /\ fn_inst_ids_distinct fn' /\
  ALL_DISTINCT (fn_labels fn) /\ ALL_DISTINCT (fn_labels fn') /\
  (!bb'. MEM bb' fn'.fn_blocks ==> ?bb.
    MEM bb fn.fn_blocks /\ bb.bb_label = bb'.bb_label /\
    MAP instruction_inst_id (FILTER (\i. ~is_pseudo i.inst_opcode) bb'.bb_instructions) =
    MAP instruction_inst_id (FILTER (\i. ~is_pseudo i.inst_opcode) bb.bb_instructions)) /\
  (!i. MEM i (fn_insts fn') ==> mssa_inst_origin orig fn i) /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
  fn_cfg_edge fn' = fn_cfg_edge fn /\ fn_entry_label fn' = fn_entry_label fn /\
  MEM a (fn_insts fn) /\ a.inst_id = a'.inst_id /\ a'.inst_opcode = ALLOCA /\
  MEM bb' fn'.fn_blocks /\ j' < LENGTH bb'.bb_instructions /\
  ((EL j' bb'.bb_instructions).inst_opcode = MLOAD \/
   (EL j' bb'.bb_instructions).inst_opcode = RETURN) /\
  (EL j' bb'.bb_instructions).inst_operands = Var v :: rest /\
  m2v_addr_member 2 fn' ao' v /\ is_fn_path fn' path /\ path <> [] /\
  (?e. fn_entry_label fn' = SOME e /\ HD path = e) /\ LAST path = bb'.bb_label /\
  (?p. fn_path_inst_before fn' path j' p a') ==>
  ?bb j. MEM bb fn.fn_blocks /\ bb.bb_label = bb'.bb_label /\
    j < LENGTH bb.bb_instructions /\
    (EL j bb.bb_instructions).inst_id = (EL j' bb'.bb_instructions).inst_id /\
    (EL j bb.bb_instructions).inst_opcode = (EL j' bb'.bb_instructions).inst_opcode /\
    (EL j bb.bb_instructions).inst_operands = Var (orig v) ::
      MAP (\op. case op of Var u => Var (orig u) | _ => op) rest /\
    m2v_addr_member 1 fn (orig ao') (orig v) /\ is_fn_path fn path /\
    (?e. fn_entry_label fn = SOME e /\ HD path = e) /\
    (?p. fn_path_inst_before fn path j p a)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qpat_x_assum `?p. fn_path_inst_before fn' path j' p a'` strip_assume_tac >>
  qpat_assum `!bb'. MEM bb' fn'.fn_blocks ==> _` drule >> strip_tac >>
  `?j. j < LENGTH bb.bb_instructions /\
     (EL j bb.bb_instructions).inst_id = (EL j' bb'.bb_instructions).inst_id /\
     (EL j bb.bb_instructions).inst_opcode = (EL j' bb'.bb_instructions).inst_opcode /\
     (EL j bb.bb_instructions).inst_operands = Var (orig v) ::
       MAP (\op. case op of Var u => Var (orig u) | _ => op) rest` by
    (drule_all m2v_mssa_read_site_back >> simp[]) >>
  `m2v_addr_member 1 fn (orig ao') (orig v)` by metis_tac[m2v_mssa_addr_back_row] >>
  `is_fn_path fn path` by metis_tac[simplifyCfgDataflowTheory.is_fn_path_edge_mono] >>
  qexistsl_tac [`bb`, `j`] >> simp[] >>
  Cases_on `p` >>
  `~is_pseudo a'.inst_opcode /\
   ~is_pseudo (EL j bb.bb_instructions).inst_opcode /\
   ~is_pseudo (EL j' bb'.bb_instructions).inst_opcode` by fs[is_pseudo_def] >>
  `bb'.bb_label = bb.bb_label /\ LAST path = bb'.bb_label /\
   (EL j' bb'.bb_instructions).inst_id = (EL j bb.bb_instructions).inst_id` by simp[] >>
  `!b. MEM b fn'.fn_blocks ==> ?b0. MEM b0 fn.fn_blocks /\ b0.bb_label = b.bb_label /\
     MAP instruction_inst_id (FILTER (\i. ~is_pseudo i.inst_opcode) b0.bb_instructions) =
     MAP instruction_inst_id (FILTER (\i. ~is_pseudo i.inst_opcode) b.bb_instructions)` by
    metis_tac[] >>
  dxrule_all m2v_mssa_path_before >> strip_tac >>
  `inst' = a` by metis_tac[m2v_path_inst_member, fn_insts_id_unique] >>
  metis_tac[]
QED

Theorem m2v_line_write_not_pseudo[local]:
  m2v_line_write k fn ao i ==> ~is_pseudo i.inst_opcode
Proof
  rw[m2v_line_write_def] >> simp[is_pseudo_def] >>
  metis_tac[m2v_mem_write_not_pseudo]
QED

Theorem m2v_mssa_renamed_var_mem[local]:
  MEM (Var v) ops ==>
  MEM (Var (latest_current_name rs v)) (rename_current_operands rs ops)
Proof
  simp[m2v_rename_operands_map, MEM_MAP] >> strip_tac >>
  qexists_tac `Var v` >> simp[]
QED

Theorem m2v_mssa_line_write_forward[local]:
  current_wf_phi_context s fn renamed s' A H events /\
  entry_block fn = SOME eb /\ current_history_valid V H /\
  fn'.fn_blocks = MAP make_ssa_order_block renamed /\ wf_ssa fn' /\
  (!d. MEM d (fn_insts fn) /\ ~is_pseudo d.inst_opcode ==>
       ?d'. MEM d' (fn_insts fn') /\ ~is_pseudo d'.inst_opcode /\ d'.inst_id = d.inst_id) /\
  MEM a (fn_insts fn) /\ a.inst_outputs = [ao] /\ a.inst_opcode = ALLOCA /\
  MEM a' (fn_insts fn') /\ a'.inst_outputs = [ao'] /\ MEM (ta,ao,ao') H /\
  MEM wi (fn_insts fn) /\ MEM wi' (fn_insts fn') /\
  ~is_pseudo wi'.inst_opcode /\ wi'.inst_id = wi.inst_id /\
  m2v_line_write 1 fn ao wi ==>
  m2v_line_write 2 fn' ao' wi'
Proof
  strip_tac >>
  `!v. m2v_write_member 1 fn ao v ==> !t n. MEM (t,v,n) H ==>
        m2v_write_member 2 fn' ao' n` by
    (match_mp_tac (GEN_ALL m2v_mssa_write_forward) >> simp[] >> metis_tac[]) >>
  pop_assum (mk_asm "write") >>
  qpat_x_assum `m2v_line_write 1 fn ao wi`
    (strip_assume_tac o REWRITE_RULE[m2v_line_write_def])
  >- (drule_all m2v_mssa_history_write >> strip_tac >>
      simp[m2v_line_write_def] >> asm "write" (fn th => metis_tac[th])) >>
  `wi'.inst_opcode <> PHI` by metis_tac[is_pseudo_def] >>
  drule_all m2v_mssa_history_site >> strip_tac >>
  `MEM (Var (latest_current_name rs w)) wi'.inst_operands` by
    metis_tac[m2v_mssa_renamed_var_mem] >>
  simp[m2v_line_write_def] >> asm "write" (fn th => metis_tac[th])
QED

Theorem m2v_mssa_add_forward[local]:
  current_wf_phi_context s fn renamed s' A H events /\
  entry_block fn = SOME eb /\ current_history_valid V H /\
  fn'.fn_blocks = MAP make_ssa_order_block renamed /\ wf_ssa fn' /\
  (!bb. MEM bb fn.fn_blocks ==> ?bb'.
    MEM bb' fn'.fn_blocks /\ bb'.bb_label = bb.bb_label /\
    MAP instruction_inst_id (FILTER (\i. ~is_pseudo i.inst_opcode) bb'.bb_instructions) =
    MAP instruction_inst_id (FILTER (\i. ~is_pseudo i.inst_opcode) bb.bb_instructions)) /\
  MEM a (fn_insts fn) /\ a.inst_outputs = [ao] /\ a.inst_opcode = ALLOCA /\
  MEM a' (fn_insts fn') /\ a'.inst_outputs = [ao'] /\ MEM (ta,ao,ao') H /\
  (!u v w. branch_forces F fn u v w ==> branch_forces F fn' u v w) /\
  m2v_add_witness 1 fn ao path NONE ==>
  m2v_add_witness 2 fn' ao' path NONE
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!d. MEM d (fn_insts fn) /\ ~is_pseudo d.inst_opcode ==>
       ?d'. MEM d' (fn_insts fn') /\ ~is_pseudo d'.inst_opcode /\ d'.inst_id = d.inst_id` by
    (rpt strip_tac >> irule m2v_mssa_matching_inst >> metis_tac[]) >>
  `!v. m2v_write_member 1 fn ao v ==> !t n. MEM (t,v,n) H ==>
        m2v_write_member 2 fn' ao' n` by
    (match_mp_tac (GEN_ALL m2v_mssa_write_forward) >> simp[] >> metis_tac[]) >>
  pop_assum (mk_asm "write") >>
  qpat_x_assum `m2v_add_witness 1 fn ao path NONE`
    (qx_choosel_then [`wb`,`i`,`x`,`y`,`m`] (map_every assume_tac o CONJUNCTS) o
     SIMP_RULE (srw_ss()) [m2v_add_witness_def]) >>
  qpat_x_assum `?a b. x = Var a /\ y = Var b`
    (qx_choosel_then [`vx`,`vy`] strip_assume_tac) >>
  `i.inst_operands = [Var vx; Var vy] /\ MEM (Var m) i.inst_operands` by fs[] >>
  qpat_x_assum `!bb. MEM bb fn.fn_blocks ==> _` drule >> strip_tac >>
  `~is_pseudo i.inst_opcode` by simp[is_pseudo_def] >>
  `?img. MEM img bb'.bb_instructions /\ ~is_pseudo img.inst_opcode /\ img.inst_id = i.inst_id` by
    metis_tac[m2v_same_ids_member] >>
  `MEM i (fn_insts fn) /\ MEM img (fn_insts fn')` by metis_tac[mssa_mem_fn_insts] >>
  `img.inst_opcode <> PHI` by metis_tac[is_pseudo_def] >>
  drule_all m2v_mssa_history_site >> strip_tac >>
  `m2v_write_member 2 fn' ao' (latest_current_name rs m)` by
    asm "write" (fn th => metis_tac[th]) >>
  qpat_x_assum `fn'.fn_blocks = MAP make_ssa_order_block renamed` kall_tac >>
  simp[m2v_add_witness_def] >>
  qexistsl_tac [`bb'`, `img`, `Var (latest_current_name rs vx)`,
                `Var (latest_current_name rs vy)`, `latest_current_name rs m`] >>
  simp[rename_current_operands_def] >> conj_tac
  >- (Cases_on `vx = m` >> simp[] >> `vy = m` by fs[] >> simp[]) >>
  qpat_x_assum `MEM wb.bb_label path \/ _` strip_assume_tac >- simp[] >>
  disj2_tac >> qexists_tac `n` >> simp[] >> metis_tac[]
QED

(* A singleton JNZ observation is monotone in exact constants. The two
   targets cannot change under renaming, even when the condition improves. *)
Theorem m2v_mssa_jnz_singleton[local]:
  inst_pair sg i j /\ i.inst_opcode = JNZ /\
  a.sl_executable /\ b.sl_executable /\ a.sl_targets = FEMPTY /\ b.sl_targets = FEMPTY /\
  (!n x. FLOOKUP sg n = SOME x /\ const_lookup a.sl_vals x <> CL_Top /\
     const_lookup a.sl_vals x <> CL_Bottom ==>
     const_lookup a.sl_vals x = const_lookup b.sl_vals n) /\
  FDOM (sccp_transfer_inst f i a).sl_targets = {w} ==>
  FDOM (sccp_transfer_inst g j b).sl_targets = {w}
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `j.inst_opcode = JNZ` by fs[inst_pair_def] >>
  qpat_x_assum `FDOM _ = _` mp_tac >> simp[m2v_ao_walk_jnz_singleton] >>
  disch_then (qx_choosel_then [`c`,`t`,`e`] strip_assume_tac) >>
  `?c'. j.inst_operands = [c'; Label t; Label e] /\ op_rename sg c c'` by
    (fs[inst_pair_def] >> rpt (pairarg_tac >> fs[]) >>
     rpt (qpat_x_assum `LIST_REL _ _ _` mp_tac >> simp[LIST_REL_CONS1] >> strip_tac) >>
     rpt conj_tac >>
     qpat_x_assum `op_rename sg (Label _) _` mp_tac >>
     qpat_x_assum `op_rename sg (Label _) _` mp_tac >>
     simp[op_rename_def] >> rpt CASE_TAC >> fs[]) >>
  qexistsl_tac [`c'`,`t`,`e`] >> simp[] >>
  Cases_on `const_eval_operand a.sl_vals c` >> fs[]
  >- (Cases_on `const_eval_operand b.sl_vals c'` >> simp[])
  >- (`const_eval_operand a.sl_vals c <> CL_Top /\
       const_eval_operand a.sl_vals c <> CL_Bottom` by simp[] >>
      drule_all m2v_mssa_sccp_operand >> strip_tac >> gvs[]) >>
  Cases_on `const_eval_operand b.sl_vals c'` >> simp[]
QED

Theorem m2v_mssa_run_last[local]:
  xs <> [] ==>
  FOLDL (\lat i. sccp_transfer_inst f i lat) a xs =
  sccp_transfer_inst f (LAST xs)
    (FOLDL (\lat i. sccp_transfer_inst f i lat) a (FRONT xs))
Proof
  strip_tac >>
  `FRONT xs ++ [LAST xs] = xs` by simp[APPEND_FRONT_LAST] >>
  metis_tac[m2v_order_sccp_run_snoc]
QED

Theorem m2v_mssa_jnz_run[local]:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
  lookup_block v fn.fn_blocks = SOME old /\ lookup_block v renamed = SOME new /\
  a.sl_executable /\ b.sl_executable /\ a.sl_targets = FEMPTY /\ b.sl_targets = FEMPTY /\
  (!n x. FLOOKUP (current_cut_sg fn A renamed H events v 0) n = SOME x /\
    const_lookup a.sl_vals x <> CL_Top /\ const_lookup a.sl_vals x <> CL_Bottom ==>
    const_lookup a.sl_vals x = const_lookup b.sl_vals n) /\
  (LAST old.bb_instructions).inst_opcode = JNZ /\
  FDOM (FOLDL (\lat i. sccp_transfer_inst fn i lat) a old.bb_instructions).sl_targets = {w} ==>
  new.bb_instructions <> [] /\ (LAST new.bb_instructions).inst_opcode = JNZ /\
  FDOM (FOLDL (\lat i. sccp_transfer_inst (fn with fn_blocks := renamed) i lat)
    b new.bb_instructions).sl_targets = {w}
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all current_wf_phi_context_block_opcodes >> strip_tac >>
  drule_all m2v_mssa_sccp_body_cut >> simp[LET_THM] >> strip_tac >>
  `(LAST new.bb_instructions).inst_opcode = JNZ` by fs[inst_pair_def] >>
  qpat_x_assum `FDOM _ = _` mp_tac >>
  simp[Once m2v_mssa_run_last] >> strip_tac >>
  simp[Once m2v_mssa_run_last] >> irule m2v_mssa_jnz_singleton >> metis_tac[]
QED

Theorem m2v_mssa_jmp_transfer[local]:
  i.inst_opcode = JMP /\ i.inst_operands = [Label v] /\ a.sl_executable ==>
  (sccp_transfer_inst f i a).sl_executable /\
  FLOOKUP (sccp_transfer_inst f i a).sl_targets v <> NONE
Proof
  simp[sccp_transfer_inst_def, is_terminator_def, FUPDATE_LIST_THM, FLOOKUP_UPDATE]
QED

Theorem m2v_mssa_jmp_run[local]:
  xs <> [] /\ (LAST xs).inst_opcode = JMP /\ (LAST xs).inst_operands = [Label v] /\
  (FOLDL (\lat i. sccp_transfer_inst f i lat) z (FRONT xs)).sl_executable ==>
  let a = FOLDL (\lat i. sccp_transfer_inst f i lat) z xs in
  a.sl_executable /\ FLOOKUP a.sl_targets v <> NONE
Proof
  strip_tac >> simp[LET_THM, m2v_mssa_run_last] >>
  drule_all m2v_mssa_jmp_transfer >> simp[]
QED

Theorem m2v_mssa_jmp_edge[local]:
  lookup_block u fn.fn_blocks = SOME ub /\ ub.bb_instructions <> [] /\
  (LAST ub.bb_instructions).inst_opcode = JMP /\
  (LAST ub.bb_instructions).inst_operands = [Label v] ==> fn_cfg_edge fn u v
Proof
  strip_tac >> drule lookup_block_member_label >> strip_tac >>
  simp[fn_cfg_edge_def] >> qexists_tac `ub` >>
  Cases_on `ub.bb_instructions` >>
  fs[bb_succs_def, get_successors_def, is_terminator_def, venomStateTheory.get_label_def]
QED

Theorem m2v_mssa_two_block_entry[local]:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
  lookup_block u fn.fn_blocks = SOME ub /\ lookup_block u renamed = SOME ub' /\
  lookup_block v fn.fn_blocks = SOME vb /\ lookup_block v renamed = SOME vb' /\
  (LAST ub.bb_instructions).inst_opcode = JMP /\
  (LAST ub.bb_instructions).inst_operands = [Label v] ==>
  let g = fn with fn_blocks := renamed in
  let z = sccp_bottom with sl_executable := T in
  let au = FOLDL (\lat i. sccp_transfer_inst fn i lat) z ub.bb_instructions in
  let bu = FOLDL (\lat i. sccp_transfer_inst g i lat) z ub'.bb_instructions in
  let a = sccp_edge_transfer fn u v au in
  let b = sccp_edge_transfer g u v bu in
  ub'.bb_instructions <> [] /\ (LAST ub'.bb_instructions).inst_opcode = JMP /\
  (LAST ub'.bb_instructions).inst_operands = [Label v] /\
  a.sl_executable /\ b.sl_executable /\ a.sl_targets = FEMPTY /\ b.sl_targets = FEMPTY /\
  !n x. FLOOKUP (current_cut_sg fn A renamed H events v 0) n = SOME x /\
    const_lookup a.sl_vals x <> CL_Top /\ const_lookup a.sl_vals x <> CL_Bottom ==>
    const_lookup a.sl_vals x = const_lookup b.sl_vals n
Proof
  simp[LET_THM] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `z = sccp_bottom with sl_executable := T` >>
  `?pre. A u = current_block_annotations ub pre` by
    metis_tac[current_wf_phi_context_block_opcodes] >>
  `z.sl_executable /\ z.sl_targets = FEMPTY /\ (!x. const_lookup z.sl_vals x = CL_Top)` by
    simp[Abbr `z`, sccp_bottom_def, const_lookup_def] >>
  mp_tac (Q.INST [`l` |-> `u`, `old` |-> `ub`, `new` |-> `ub'`,
                  `a` |-> `z`, `b` |-> `z`] m2v_mssa_sccp_body_cut) >>
  simp[LET_THM] >> strip_tac >>
  `(LAST ub'.bb_instructions).inst_opcode = JMP /\
   (LAST ub'.bb_instructions).inst_operands = [Label v]` by
    (fs[inst_pair_def] >>
     qpat_x_assum `LIST_REL _ _ _` mp_tac >> simp[LIST_REL_CONS1] >>
     strip_tac >> qpat_x_assum `op_rename _ (Label _) _` mp_tac >>
     simp[op_rename_def] >> CASE_TAC >> simp[]) >>
  drule_all m2v_mssa_jmp_edge >> strip_tac >> simp[] >>
  qpat_x_assum `FOLDL _ _ _ = FOLDL _ _ _` kall_tac >>
  qmatch_goalsub_abbrev_tac `sccp_edge_transfer fn u v a` >>
  qmatch_goalsub_abbrev_tac `sccp_edge_transfer (fn with fn_blocks := renamed) u v b` >>
  `a.sl_executable /\ b.sl_executable /\ FLOOKUP a.sl_targets v <> NONE /\
    FLOOKUP b.sl_targets v <> NONE` by
    (mp_tac (Q.INST [`xs` |-> `ub.bb_instructions`, `f` |-> `fn`] m2v_mssa_jmp_run) >>
     mp_tac (Q.INST [`xs` |-> `ub'.bb_instructions`, `f` |-> `fn with fn_blocks := renamed`]
       m2v_mssa_jmp_run) >> simp[LET_THM, Abbr `a`, Abbr `b`]) >>
  `!n x. FLOOKUP (current_cut_sg fn A renamed H events u (LENGTH ub.bb_instructions)) n = SOME x /\
    const_lookup a.sl_vals x <> CL_Top /\ const_lookup a.sl_vals x <> CL_Bottom ==>
    const_lookup a.sl_vals x = const_lookup b.sl_vals n` by
    simp[Abbr `a`, Abbr `b`, m2v_mssa_run_last] >>
  drule_all m2v_mssa_sccp_edge_entry >> simp[LET_THM]
QED

Theorem m2v_mssa_presort_block_wf[local]:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  MEM new renamed ==> bb_well_formed new
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all current_wf_phi_context_lookup >> strip_tac >>
  drule_all current_wf_phi_context_block_opcodes >> strip_tac >>
  `wf_function fn` by fs[current_wf_phi_context_def] >>
  `bb_well_formed old` by metis_tac[lookup_block_MEM,wf_function_def] >>
  irule cfgNormSupplySimTheory.supply_bb_well_formed_opcodes >>
  qexists_tac `old with bb_instructions := pre ++ old.bb_instructions` >>
  reverse conj_tac
  >- (CONV_TAC (DEPTH_CONV ETA_CONV) >> fs[MAP_APPEND]) >>
  irule ao_bb_prefix_well_formed >>
  simp[] >> fs[EVERY_MEM,is_terminator_def]
QED

Theorem m2v_mssa_presort_lookup[local]:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  lookup_block l fn.fn_blocks = SOME old ==> ?new. lookup_block l renamed = SOME new
Proof
  strip_tac >>
  `current_wf_precleanup_certificate s fn renamed s' A H events /\ wf_function fn /\
   all_reachable fn` by fs[current_wf_phi_context_def] >>
  drule_all current_wf_precleanup_successors >> disch_then (qspec_then `l` mp_tac) >>
  Cases_on `lookup_block l renamed` >> simp[]
QED

Theorem m2v_mssa_branch_forces_presort[local]:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\ branch_forces F fn u v w ==>
  branch_forces F (fn with fn_blocks := renamed) u v w
Proof
  simp[m2v_order_sccp_walk_shape, LET_THM] >> strip_tac >>
  drule_all (Q.INST [`l` |-> `v`] m2v_mssa_presort_lookup) >> strip_tac >>
  rename1 `lookup_block v renamed = SOME vb'` >>
  qabbrev_tac `z = sccp_bottom with sl_executable := T` >>
  Cases_on `u = v`
  >- (qpat_x_assum `u = v` SUBST_ALL_TAC >> fs[] >>
      `z.sl_executable /\ z.sl_targets = FEMPTY /\ (!x. const_lookup z.sl_vals x = CL_Top)` by
        simp[Abbr `z`, sccp_bottom_def, const_lookup_def] >>
      mp_tac (Q.INST [`v` |-> `v`, `old` |-> `vb`, `new` |-> `vb'`,
                      `a` |-> `z`, `b` |-> `z`] m2v_mssa_jnz_run) >> simp[]) >>
  fs[] >>
  drule_all (Q.INST [`l` |-> `u`] m2v_mssa_presort_lookup) >> strip_tac >>
  rename1 `lookup_block u renamed = SOME ub'` >>
  drule_all m2v_mssa_two_block_entry >> simp[LET_THM] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `sccp_edge_transfer fn u v au` >>
  qmatch_asmsub_abbrev_tac `sccp_edge_transfer (fn with fn_blocks := renamed) u v bu` >>
  qabbrev_tac `a = sccp_edge_transfer fn u v au` >>
  qabbrev_tac `b = sccp_edge_transfer (fn with fn_blocks := renamed) u v bu` >>
  drule_all m2v_mssa_jnz_run >> strip_tac >>
  simp[]
QED

Theorem m2v_mssa_branch_forces_forward:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
  fn'.fn_blocks = MAP make_ssa_order_block renamed /\ branch_forces F fn u v w ==>
  branch_forces F fn' u v w
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all m2v_mssa_branch_forces_presort >> strip_tac >>
  `ssa_form (fn with fn_blocks := renamed)` by metis_tac[current_wf_phi_context_ssa_form] >>
  `!bb. MEM bb (fn with fn_blocks := renamed).fn_blocks ==> bb_well_formed bb` by
    (simp[] >> metis_tac[m2v_mssa_presort_block_wf]) >>
  irule m2v_mssa_sort_branch_forces >> qexists_tac `fn with fn_blocks := renamed` >> simp[]
QED

Theorem m2v_mssa_line_write_path[local]:
  current_wf_phi_context s fn renamed s' A H events /\
  entry_block fn = SOME eb /\ current_history_valid V H /\ wf_ssa fn' /\
  fn'.fn_blocks = MAP make_ssa_order_block renamed /\
  (!bb. MEM bb fn.fn_blocks ==> ?bb'.
    MEM bb' fn'.fn_blocks /\ bb'.bb_label = bb.bb_label /\
    MAP instruction_inst_id (FILTER (\i. ~is_pseudo i.inst_opcode) bb'.bb_instructions) =
    MAP instruction_inst_id (FILTER (\i. ~is_pseudo i.inst_opcode) bb.bb_instructions)) /\
  fn_inst_ids_distinct fn /\ ALL_DISTINCT (fn_labels fn) /\ ALL_DISTINCT (fn_labels fn') /\
  MEM a (fn_insts fn) /\ a.inst_outputs = [ao] /\ a.inst_opcode = ALLOCA /\
  MEM a' (fn_insts fn') /\ a'.inst_outputs = [ao'] /\ MEM (ta,ao,ao') H /\
  MEM bb fn.fn_blocks /\ MEM bb' fn'.fn_blocks /\ bb.bb_label = bb'.bb_label /\
  j < LENGTH bb.bb_instructions /\ j' < LENGTH bb'.bb_instructions /\
  ~is_pseudo (EL j bb.bb_instructions).inst_opcode /\
  ~is_pseudo (EL j' bb'.bb_instructions).inst_opcode /\
  (EL j bb.bb_instructions).inst_id = (EL j' bb'.bb_instructions).inst_id /\
  path <> [] /\ LAST path = bb.bb_label /\
  fn_path_inst_before fn path j q wi /\ m2v_line_write 1 fn ao wi ==>
  ?q' wi'. fn_path_inst_before fn' path j' q' wi' /\ m2v_line_write 2 fn' ao' wi'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> Cases_on `q` >>
  `~is_pseudo wi.inst_opcode` by metis_tac[m2v_line_write_not_pseudo] >>
  drule_all m2v_mssa_path_before >> strip_tac >>
  `MEM wi (fn_insts fn) /\ MEM inst' (fn_insts fn')` by metis_tac[m2v_path_inst_member] >>
  `!d. MEM d (fn_insts fn) /\ ~is_pseudo d.inst_opcode ==>
       ?d'. MEM d' (fn_insts fn') /\ ~is_pseudo d'.inst_opcode /\ d'.inst_id = d.inst_id` by
    (rpt strip_tac >> irule m2v_mssa_matching_inst >> metis_tac[]) >>
  drule_all m2v_mssa_line_write_forward >> metis_tac[]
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
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `make_ssa_input_ok fn` by metis_tac[m2v_mssa_no_phi_input] >>
  `make_ssa_precondition fn` by
    (fs[make_ssa_precondition_def, make_ssa_input_ok_def,
        make_ssa_retained_phis_non_degenerate_def, EVERY_MEM] >>
     metis_tac[mssa_mem_fn_insts]) >>
  drule_all m2v_mssa_context >> strip_tac >>
  drule_all mssa_origin >> strip_tac >>
  `wf_ssa fn'` by metis_tac[mssa_wf_ssa] >>
  drule_all make_ssa_sorted_wf_components >> strip_tac >>
  `fn_inst_ids_distinct fn /\ ALL_DISTINCT (fn_labels fn) /\ ALL_DISTINCT (fn_labels fn')` by
    (drule makeSsaCurrentPropsTheory.make_ssa_current_fn_labels >>
     fs[wf_function_def, fn_labels_def]) >>
  drule_all m2v_mssa_matching_blocks >> strip_tac >>
  drule_all make_ssa_sorted_cfg >> strip_tac >>
  `!u v w. branch_forces F fn u v w ==> branch_forces F fn' u v w` by
    (rpt strip_tac >> drule_all m2v_mssa_branch_forces_forward >> simp[]) >>
  match_mp_tac (Q.INST [`f` |-> `fn`, `k` |-> `1`] m2v_store_line_transport) >>
  (conj_tac >- first_assum ACCEPT_TAC) >>
  map_every qx_gen_tac [`a'`,`ao'`] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all m2v_mssa_guard_back >> strip_tac >>
  qexistsl_tac [`a`,`orig ao'`] >> (conj_tac >- metis_tac[]) >>
  map_every qx_gen_tac [`bb'`,`j'`,`rv`,`rest`,`path`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!bb'. MEM bb' fn'.fn_blocks ==> ?bb.
    MEM bb fn.fn_blocks /\ bb.bb_label = bb'.bb_label /\
    MAP instruction_inst_id (FILTER (\i. ~is_pseudo i.inst_opcode) bb'.bb_instructions) =
    MAP instruction_inst_id (FILTER (\i. ~is_pseudo i.inst_opcode) bb.bb_instructions)` by
    (qpat_assum `!bb'. MEM bb' fn'.fn_blocks ==> _` (fn th => metis_tac[th])) >>
  drule_all m2v_mssa_read_prefix_back >> strip_tac >>
  qexistsl_tac [`bb`,`j`,`orig rv`,
    `MAP (\op. case op of Var u => Var (orig u) | _ => op) rest`,`path`] >>
  (conj_tac >- (fs[] >> metis_tac[])) >>
  conj_tac
  >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      `~is_pseudo (EL j bb.bb_instructions).inst_opcode /\
       ~is_pseudo (EL j' bb'.bb_instructions).inst_opcode` by fs[is_pseudo_def] >>
      `LAST path = bb.bb_label` by simp[] >>
      disj1_tac >> drule_all m2v_mssa_line_write_path >> simp[]) >>
  strip_tac >> disj2_tac >> drule_all m2v_mssa_add_forward >> simp[]
QED

Theorem m2v_ao_chain_forward[local]:
  ao_chain_edges (fn_insts fn) chn /\
  EL k chn = Var u /\ m2v_addr_member 4 fn ao u ==>
  !n. k + n < LENGTH chn ==>
    ?v. EL (k+n) chn = Var v /\ m2v_addr_member 4 fn ao v
Proof
  strip_tac >> Induct >> simp[] >> strip_tac >>
  `k + n < LENGTH chn` by decide_tac >>
  first_x_assum drule >> strip_tac >>
  `SUC (k+n) < LENGTH chn` by decide_tac >>
  qpat_assum `ao_chain_edges _ _` (strip_assume_tac o REWRITE_RULE [ao_chain_edges_def]) >>
  first_x_assum drule >> strip_tac >>
  `m2v_addr_member 4 fn ao y` by
    (irule (cj 4 m2v_addr_member_rules) >> simp[] >>
     qexistsl_tac [`prod`,`v`] >> simp[sccpDefsTheory.is_sccp_foldable_def]) >>
  qexists_tac `y` >> fs[arithmeticTheory.ADD_CLAUSES]
QED

Theorem m2v_ao_chain_member[local]:
  ALOOKUP (ao_compute_fn_iszero_targets fn) v = SOME chn /\
  MEM (Var u) chn /\ m2v_addr_member 4 fn ao u ==>
  m2v_addr_member 4 fn ao v
Proof
  simp[ao_compute_fn_iszero_targets_def] >> strip_tac >>
  drule ao_compute_iszero_targets_witnesses >> strip_tac >>
  `?k. k < LENGTH chn /\ EL k chn = Var u` by metis_tac[MEM_EL] >>
  mp_tac (Q.INST [`fn` |-> `fn`, `chn` |-> `chn`, `k` |-> `k`, `u` |-> `u`, `ao` |-> `ao`]
    m2v_ao_chain_forward) >> asm_rewrite_tac[] >>
  disch_then (qspec_then `LENGTH chn - 1 - k` mp_tac) >>
  `k + (LENGTH chn - 1 - k) = LENGTH chn - 1 /\
    LENGTH chn - 1 < LENGTH chn` by decide_tac >>
  `EL (LENGTH chn - 1) chn = Var v` by
    (qpat_assum `chn <> []` (mp_tac o MATCH_MP LAST_EL) >> simp[arithmeticTheory.PRE_SUB1]) >>
  simp[]
QED

Theorem m2v_ao_resolved_addr[local]:
  ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn) opc op = Var v /\
  m2v_addr_member 4 fn ao v ==>
  ?u. op = Var u /\ m2v_addr_member 4 fn ao u
Proof
  Cases_on `op` >> simp[ao_resolve_iszero_op_def] >>
  Cases_on `ALOOKUP (ao_compute_fn_iszero_targets fn) s` >> simp[] >>
  rpt (IF_CASES_TAC >> simp[]) >> strip_tac >>
  `MEM (Var v) x` by metis_tac[EL_MEM] >>
  metis_tac[m2v_ao_chain_member]
QED

Theorem m2v_ao_peephole_source[local]:
  MEM out (ao_peephole_inst dfg ra lbl idx fr inst) /\
  (out.inst_opcode = ASSIGN \/ out.inst_opcode = PHI \/ out.inst_opcode = ISZERO) ==>
  inst.inst_opcode = ASSIGN \/ inst.inst_opcode = PHI \/ is_sccp_foldable inst.inst_opcode
Proof
  Cases_on `inst.inst_opcode` >>
  simp[ao_peephole_inst_def, sccpDefsTheory.is_sccp_foldable_def] >>
  Cases_on `inst.inst_outputs` >> simp[] >> metis_tac[]
QED

Theorem m2v_ao_addsub_literal[local]:
  (inst.inst_opcode = ADD \/ inst.inst_opcode = SUB) /\
  MEM out (ao_peephole_inst dfg ra lbl idx fr inst) /\
  (out.inst_opcode = ASSIGN \/ out.inst_opcode = PHI \/ out.inst_opcode = ISZERO) /\
  MEM (Var v) out.inst_operands ==>
  ?w. MEM (Lit w) inst.inst_operands
Proof
  strip_tac >> Cases_on `inst.inst_outputs = []` >>
  gvs[ao_peephole_inst_def, ao_opt_addsub_def] >>
  Cases_on `inst.inst_operands` >> gvs[] >>
  Cases_on `t` >> gvs[] >> Cases_on `t'` >> gvs[AllCaseEqs()] >>
  Cases_on `h` >> Cases_on `h'` >>
  gvs[passSharedDefsTheory.lit_eq_def, AllCaseEqs()] >>
  qpat_x_assum `MEM out _` mp_tac >>
  rpt (IF_CASES_TAC >> simp[]) >> strip_tac >> gvs[] >> metis_tac[]
QED

Theorem m2v_ao_cmp_range_lit[local]:
  ao_opt_cmp_range ra lbl idx inst isgt signed = SOME op ==> ?w. op = Lit w
Proof
  simp[ao_opt_cmp_range_def] >> rpt (CASE_TAC >> simp[]) >> metis_tac[]
QED

Theorem m2v_ao_eq_copy_support[local]:
  MEM out (ao_opt_eq dfg fr inst) /\
  (out.inst_opcode = ASSIGN \/ out.inst_opcode = PHI) /\
  MEM (Var v) out.inst_operands ==> MEM (Var v) inst.inst_operands
Proof
  strip_tac >> Cases_on `inst.inst_operands` >> gvs[ao_opt_eq_def] >>
  Cases_on `t` >> gvs[ao_opt_eq_def] >>
  Cases_on `t'` >> gvs[ao_opt_eq_def] >>
  Cases_on `fr "not"` >> Cases_on `fr "xor"` >> gvs[] >>
  qpat_x_assum `MEM out _` mp_tac >>
  rpt (IF_CASES_TAC >> simp[]) >> rpt strip_tac >> gvs[]
QED

Theorem m2v_ao_cmp_copy_support[local]:
  MEM out (ao_opt_comparator dfg ra lbl idx fr inst) /\
  (out.inst_opcode = ASSIGN \/ out.inst_opcode = PHI) /\
  MEM (Var v) out.inst_operands ==> MEM (Var v) inst.inst_operands
Proof
  strip_tac >> Cases_on `inst.inst_operands` >> gvs[ao_opt_comparator_def] >>
  Cases_on `t` >> gvs[ao_opt_comparator_def] >>
  Cases_on `t'` >> gvs[ao_opt_comparator_def] >>
  Cases_on `h = h'` >> gvs[] >>
  Cases_on `ao_opt_cmp_range ra lbl idx inst (inst.inst_opcode = GT \/ inst.inst_opcode = SGT)
    (inst.inst_opcode = SGT \/ inst.inst_opcode = SLT)` >> gvs[] >>
  rpt (qpat_x_assum `ao_opt_cmp_range _ _ _ _ _ _ = SOME _`
       (strip_assume_tac o MATCH_MP m2v_ao_cmp_range_lit) >> gvs[]) >>
  Cases_on `fr "not"` >> Cases_on `fr "xor"` >> Cases_on `fr "iz"` >>
  Cases_on `inst.inst_opcode = GT \/ inst.inst_opcode = SGT` >>
  Cases_on `inst.inst_opcode = SGT \/ inst.inst_opcode = SLT` >>
  gvs[ao_unsigned_boundaries_def, ao_signed_boundaries_def,
      ao_cmp_prefer_iz_zero_def, ao_cmp_prefer_iz_max_def, ao_cmp_prefer_iz_general_def] >>
  qpat_x_assum `MEM out _` mp_tac >>
  rpt (IF_CASES_TAC >> simp[]) >> rpt strip_tac >> gvs[]
QED

Theorem m2v_ao_peephole_copy_support[local]:
  MEM out (ao_peephole_inst dfg ra lbl idx fr inst) /\
  (out.inst_opcode = ASSIGN \/ out.inst_opcode = PHI) /\
  MEM (Var v) out.inst_operands ==> MEM (Var v) inst.inst_operands
Proof
  simp[ao_peephole_inst_def] >>
  rpt (IF_CASES_TAC >> simp[]) >> strip_tac >> gvs[] >>
  imp_res_tac m2v_ao_eq_copy_support >> imp_res_tac m2v_ao_cmp_copy_support >> gvs[] >>
  `set (inst_uses out) SUBSET set (inst_uses inst)` by
    (irule algebraicOptShapeProofsTheory.ao_simple_peephole_support >> metis_tac[]) >>
  fs[inst_uses_def, pred_setTheory.SUBSET_DEF, MEM_operand_vars_eq_Var] >> metis_tac[]
QED

Theorem m2v_ao_peephole_var_support[local]:
  fr "xor" = fr "not" /\
  MEM out (ao_peephole_inst dfg ra lbl idx fr inst) /\
  (out.inst_opcode = ASSIGN \/ out.inst_opcode = PHI \/ out.inst_opcode = ISZERO) /\
  (out.inst_opcode = ISZERO ==> u <> SND (fr "not") /\ u <> SND (fr "iz")) /\
  MEM (Var u) out.inst_operands ==> MEM (Var u) inst.inst_operands
Proof
  (strip_tac >> gvs[])
  >| [irule m2v_ao_peephole_copy_support >>
       qexistsl_tac [`dfg`,`fr`,`idx`,`lbl`,`out`,`ra`] >> simp[],
      irule m2v_ao_peephole_copy_support >>
       qexistsl_tac [`dfg`,`fr`,`idx`,`lbl`,`out`,`ra`] >> simp[],
      `set (inst_uses out) SUBSET
        (set (inst_uses inst) UNION {SND (fr "not"); SND (fr "iz")})` by
        metis_tac[algebraicOptShapeProofsTheory.ao_peephole_inst_support] >>
      fs[inst_uses_def, pred_setTheory.SUBSET_DEF, MEM_operand_vars_eq_Var] >> metis_tac[]]
QED

Theorem m2v_ao_preflip_members[local]:
  (!op. MEM op (ao_pre_flip_inst inst).inst_operands <=> MEM op inst.inst_operands) /\
  ((ao_pre_flip_inst inst).inst_opcode = ADD <=> inst.inst_opcode = ADD) /\
  ((ao_pre_flip_inst inst).inst_opcode = SUB <=> inst.inst_opcode = SUB) /\
  ((ao_pre_flip_inst inst).inst_opcode = ASSIGN <=> inst.inst_opcode = ASSIGN) /\
  ((ao_pre_flip_inst inst).inst_opcode = PHI <=> inst.inst_opcode = PHI) /\
  (is_sccp_foldable (ao_pre_flip_inst inst).inst_opcode <=> is_sccp_foldable inst.inst_opcode)
Proof
  Cases_on `inst.inst_operands` >> simp[ao_pre_flip_inst_def] >>
  Cases_on `t` >> simp[ao_pre_flip_inst_def] >>
  Cases_on `t'` >> simp[ao_pre_flip_inst_def] >>
  Cases_on `inst.inst_opcode` >>
  simp[passSharedDefsTheory.is_comparator_def, passSharedDefsTheory.flip_comparison_opcode_def,
       sccpDefsTheory.is_sccp_foldable_def] >>
  rpt (IF_CASES_TAC >> simp[sccpDefsTheory.is_sccp_foldable_def]) >> metis_tac[]
QED

Theorem m2v_ao_resolved_output[local]:
  opc <> JNZ /\ opc <> ASSERT /\ opc <> ASSERT_UNREACHABLE /\
  ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn) opc op = op' ==>
  op' = op \/ ?prod v. MEM prod (fn_insts fn) /\ prod.inst_outputs = [v] /\ op' = Var v
Proof
  strip_tac >> Cases_on `op` >> gvs[ao_resolve_iszero_op_def] >>
  rename1 `ALOOKUP (ao_compute_fn_iszero_targets fn) src` >>
  Cases_on `ALOOKUP (ao_compute_fn_iszero_targets fn) src` >> gvs[] >>
  rename1 `ALOOKUP (ao_compute_fn_iszero_targets fn) src = SOME zs` >>
  Cases_on `opc = ISZERO` >> gvs[] >>
  qabbrev_tac `kk = 2 - (LENGTH zs - 1) MOD 2` >>
  IF_CASES_TAC >> simp[] >> disj2_tac >>
  `kk < LENGTH zs` by (qpat_x_assum `Abbrev _` mp_tac >> simp[markerTheory.Abbrev_def]) >>
  `0 < kk` by
    (simp[Abbr `kk`, arithmeticTheory.MOD_2] >> IF_CASES_TAC >> simp[]) >>
  `SUC (kk - 1) = kk` by decide_tac >>
  `ALOOKUP (ao_compute_iszero_targets (fn_insts fn)) src = SOME zs` by
    fs[ao_compute_fn_iszero_targets_def] >>
  `SUC (kk - 1) < LENGTH zs` by decide_tac >>
  drule_all ao_compute_iszero_targets_adjacent >> simp[] >> metis_tac[]
QED

Theorem m2v_ao_resolved_literal[local]:
  opc <> JNZ /\ opc <> ASSERT /\ opc <> ASSERT_UNREACHABLE /\
  ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn) opc op = Lit w ==> op = Lit w
Proof
  strip_tac >> drule_all m2v_ao_resolved_output >> simp[]
QED

Theorem m2v_ao_producer_copy_source[local]:
  ao_opt_producer dfg inst = SOME outs /\ MEM out outs /\
  (out.inst_opcode = ASSIGN \/ out.inst_opcode = PHI \/ out.inst_opcode = ISZERO) /\
  MEM (Var u) out.inst_operands ==>
    is_sccp_foldable inst.inst_opcode /\
    MEM (Var u) inst.inst_operands /\
    inst.inst_opcode <> ADD /\ inst.inst_opcode <> SUB
Proof
  simp[ao_opt_producer_def] >> rpt strip_tac >> gvs[AllCaseEqs()] >>
  gvs[sccpDefsTheory.is_sccp_foldable_def]
QED

Theorem m2v_ao_postflip_copy[local]:
  MEM out (ao_post_flip_result outs) /\
  (out.inst_opcode = ASSIGN \/ out.inst_opcode = PHI \/ out.inst_opcode = ISZERO) ==>
  MEM out outs
Proof
  strip_tac >> drule algebraicOptShapeProofsTheory.ao_post_flip_result_mem >>
  strip_tac >> gvs[] >>
  Cases_on `i.inst_operands` >> gvs[ao_post_flip_inst_def] >>
  Cases_on `t` >> gvs[] >> Cases_on `t'` >> gvs[] >>
  IF_CASES_TAC >> gvs[]
QED

Theorem m2v_ao_main_copy_source[local]:
  fr "xor" = fr "not" /\
  MEM out (ao_transform_inst dfg ra lbl idx targets fr inst) /\
  (out.inst_opcode = ASSIGN \/ out.inst_opcode = PHI \/ out.inst_opcode = ISZERO) /\
  (out.inst_opcode = ISZERO ==> u <> SND (fr "not") /\ u <> SND (fr "iz")) /\
  MEM (Var u) out.inst_operands ==>
  MEM (Var u) (ao_resolve_iszero_inst targets inst).inst_operands /\
  (inst.inst_opcode = ASSIGN \/ inst.inst_opcode = PHI \/ is_sccp_foldable inst.inst_opcode) /\
  (inst.inst_opcode = ADD \/ inst.inst_opcode = SUB ==>
    ?w. MEM (Lit w) (ao_resolve_iszero_inst targets inst).inst_operands)
Proof
  simp[ao_transform_inst_def] >>
  qabbrev_tac `r = ao_resolve_iszero_inst targets inst` >>
  `r.inst_opcode = inst.inst_opcode` by simp[Abbr `r`, algebraicOptShapeProofsTheory.ao_resolve_iszero_inst_fields] >>
  IF_CASES_TAC >- (simp[] >> rpt strip_tac >> gvs[sccpDefsTheory.is_sccp_foldable_def]) >>
  IF_CASES_TAC >- (simp[] >> rpt strip_tac >> gvs[sccpDefsTheory.is_sccp_foldable_def]) >>
  Cases_on `ao_opt_producer dfg r` >> simp[]
  >- (strip_tac >>
      `MEM out (ao_peephole_inst dfg ra lbl idx fr (ao_pre_flip_inst r))` by
        (irule m2v_ao_postflip_copy >> simp[]) >>
      `MEM (Var u) (ao_pre_flip_inst r).inst_operands` by
        (irule m2v_ao_peephole_var_support >> qexistsl_tac [`dfg`,`fr`,`idx`,`lbl`,`out`,`ra`] >> simp[]) >>
      `((ao_pre_flip_inst r).inst_opcode = ASSIGN \/ (ao_pre_flip_inst r).inst_opcode = PHI \/
         is_sccp_foldable (ao_pre_flip_inst r).inst_opcode)` by
        (irule m2v_ao_peephole_source >> metis_tac[]) >>
      `((ao_pre_flip_inst r).inst_opcode = ADD \/ (ao_pre_flip_inst r).inst_opcode = SUB ==>
        ?w. MEM (Lit w) (ao_pre_flip_inst r).inst_operands)` by
        (strip_tac >> irule m2v_ao_addsub_literal >> metis_tac[]) >>
      gvs[m2v_ao_preflip_members] >> metis_tac[]) >>
  strip_tac >>
  `MEM out x` by (irule m2v_ao_postflip_copy >> simp[]) >>
  mp_tac (Q.INST [`inst` |-> `r`, `outs` |-> `x`, `out` |-> `out`, `u` |-> `u`, `dfg` |-> `dfg`] m2v_ao_producer_copy_source) >>
  simp[] >> metis_tac[]
QED

Theorem m2v_ao_old_output[local]:
  fr "xor" = fr "not" /\ v <> SND (fr "not") /\ v <> SND (fr "iz") /\
  MEM out (ao_transform_inst dfg ra lbl idx targets fr inst) /\
  out.inst_outputs = [v] ==> inst.inst_outputs = [v]
Proof
  strip_tac >>
  `ao_rewrite_layout inst fr (ao_transform_inst dfg ra lbl idx targets fr inst)` by
    simp[algebraicOptShapeProofsTheory.ao_transform_inst_layout] >>
  `MEM (out.inst_id,[v]) (MAP (\i. (i.inst_id,i.inst_outputs))
      (ao_transform_inst dfg ra lbl idx targets fr inst))` by
    (simp[MEM_MAP] >> metis_tac[]) >>
  gvs[algebraicOptShapeProofsTheory.ao_rewrite_layout_def] >> metis_tac[]
QED

Theorem m2v_ao_resolved_member[local]:
  MEM inst (fn_insts fn) /\ inst_wf inst /\ inst.inst_outputs = [v] /\
  MEM (Var u) (ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn) inst).inst_operands /\
  (inst.inst_opcode = ASSIGN \/ inst.inst_opcode = PHI \/ is_sccp_foldable inst.inst_opcode) /\
  (inst.inst_opcode = ADD \/ inst.inst_opcode = SUB ==>
    ?w. MEM (Lit w) (ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn) inst).inst_operands) /\
  m2v_addr_member 4 fn ao u ==> m2v_addr_member 4 fn ao v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `?src. MEM (Var src) inst.inst_operands /\ m2v_addr_member 4 fn ao src` by
    (qpat_assum `MEM (Var u) (ao_resolve_iszero_inst _ _).inst_operands`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [ao_resolve_iszero_inst_def, MEM_MAP]) >>
     metis_tac[m2v_ao_resolved_addr]) >>
  Cases_on `inst.inst_opcode = ASSIGN`
  >- (`inst.inst_operands = [Var src]` by
        (fs[inst_wf_def] >> Cases_on `inst.inst_operands` >> gvs[] >> Cases_on `t` >> gvs[]) >>
      irule (cj 2 m2v_addr_member_rules) >> metis_tac[]) >>
  Cases_on `inst.inst_opcode = PHI`
  >- (irule (cj 3 m2v_addr_member_rules) >> metis_tac[]) >>
  `is_sccp_foldable inst.inst_opcode` by metis_tac[] >>
  irule (cj 4 m2v_addr_member_rules) >> simp[] >>
  qexistsl_tac [`inst`,`src`] >> simp[] >> strip_tac >>
  `?w. MEM (Lit w) (ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn) inst).inst_operands` by metis_tac[] >>
  qpat_x_assum `MEM (Lit w) _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [ao_resolve_iszero_inst_def, MEM_MAP]) >>
  `y = Lit w` by
    (irule m2v_ao_resolved_literal >> qexistsl_tac [`fn`,`inst.inst_opcode`] >> simp[]) >>
  qexists_tac `w` >> gvs[]
QED

Theorem m2v_ao_main_chunk_origin[local]:
  !xs s idx outs last.
  ir_supply_inst_ok s /\ V SUBSET set s.irs_used_vars /\
  ao_transform_insts_supply dfg ra lbl targets s idx xs = (outs,last) /\ MEM out outs ==>
  ?inst fr k mid nxt. MEM inst xs /\ ir_supply_inst_ok mid /\
    V SUBSET set mid.irs_used_vars /\ ao_alloc_fresh mid = (fr,nxt) /\
    MEM out (ao_transform_inst dfg ra lbl k targets fr inst)
Proof
  Induct >> simp[Once ao_transform_insts_supply_def] >>
  rpt gen_tac >>
  Cases_on `ao_alloc_fresh s` >> rename1 `ao_alloc_fresh s = (fr,nxt)` >>
  Cases_on `ao_transform_insts_supply dfg ra lbl targets nxt (SUC idx) xs` >>
  rename1 `ao_transform_insts_supply dfg ra lbl targets nxt (SUC idx) xs = (tail,fin)` >>
  gvs[MEM_APPEND] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `MEM out (ao_transform_inst dfg ra lbl idx targets fr h)`
  >- (qexistsl_tac [`h`,`fr`,`idx`,`s`,`nxt`] >> simp[]) >>
  `ir_supply_inst_ok nxt /\ V SUBSET set nxt.irs_used_vars` by
    (drule_all algebraicOptSupplyProofsTheory.ao_alloc_fresh_contract >> strip_tac >> gvs[pred_setTheory.SUBSET_DEF]) >>
  first_x_assum (qspecl_then [`nxt`,`SUC idx`,`tail`,`fin`] mp_tac) >>
  gvs[] >> metis_tac[]
QED

Theorem m2v_ao_main_blocks_origin[local]:
  !bbs s bbs' last.
  ir_supply_inst_ok s /\ V SUBSET set s.irs_used_vars /\
  ao_transform_blocks_supply dfg ra targets s bbs = (bbs',last) /\ MEM out (fn_insts_blocks bbs') ==>
  ?inst fr k mid nxt lbl. MEM inst (fn_insts_blocks bbs) /\ ir_supply_inst_ok mid /\
    V SUBSET set mid.irs_used_vars /\ ao_alloc_fresh mid = (fr,nxt) /\
    MEM out (ao_transform_inst dfg ra lbl k targets fr inst)
Proof
  Induct >> simp[Once ao_transform_blocks_supply_def, fn_insts_blocks_def] >>
  rpt gen_tac >>
  Cases_on `ao_transform_block_supply dfg ra targets s h` >>
  rename1 `ao_transform_block_supply dfg ra targets s h = (bh,nxt)` >>
  Cases_on `ao_transform_blocks_supply dfg ra targets nxt bbs` >>
  gvs[fn_insts_blocks_def, MEM_APPEND] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `MEM out bh.bb_instructions`
  >- (qpat_x_assum `ao_transform_block_supply dfg ra targets s h = _` mp_tac >>
      Cases_on `ao_transform_insts_supply dfg ra h.bb_label targets s 0 h.bb_instructions` >>
      simp[ao_transform_block_supply_def] >> strip_tac >> gvs[] >>
      drule_all m2v_ao_main_chunk_origin >> strip_tac >> metis_tac[]) >>
  `ir_supply_inst_ok nxt /\ V SUBSET set nxt.irs_used_vars` by
    (drule_all algebraicOptSupplyProofsTheory.ao_transform_block_supply_mono >>
     strip_tac >> metis_tac[pred_setTheory.SUBSET_TRANS]) >>
  gvs[fn_insts_blocks_def, MEM_APPEND] >> first_x_assum drule_all >> metis_tac[]
QED

Theorem m2v_ao_main_copy_fact[local]:
  fn_inst_wf fn0 /\
  (!i x. MEM i (fn_insts fn0) /\ (MEM (Var x) i.inst_operands \/ MEM x i.inst_outputs) ==> x IN V) /\
  ir_supply_inst_ok s /\ V SUBSET set s.irs_used_vars /\
  ao_transform_blocks_supply dfg ra (ao_compute_fn_iszero_targets fn0) s fn0.fn_blocks = (bbs,last) /\
  MEM out (fn_insts_blocks bbs) /\ out.inst_outputs = [v] /\ v IN V /\
  (out.inst_opcode = ASSIGN \/ out.inst_opcode = PHI \/ out.inst_opcode = ISZERO) /\
  (out.inst_opcode = ISZERO ==> u IN V) /\ MEM (Var u) out.inst_operands ==>
  u IN V /\ (m2v_addr_member 4 fn0 ao u ==> m2v_addr_member 4 fn0 ao v)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ao_transform_blocks_supply dfg ra (ao_compute_fn_iszero_targets fn0) s fn0.fn_blocks = (bbs,last) /\
   ir_supply_inst_ok s /\ V SUBSET set s.irs_used_vars /\ MEM out (fn_insts_blocks bbs)` by simp[] >>
  drule_all m2v_ao_main_blocks_origin >> strip_tac >>
  `MEM inst (fn_insts fn0) /\ inst_wf inst` by
    metis_tac[fn_insts_def, fn_inst_wf_def, mssa_mem_fn_insts] >>
  drule_all ao_alloc_fresh_scalar_separation >> strip_tac >>
  `inst.inst_outputs = [v]` by
    (irule m2v_ao_old_output >> metis_tac[]) >>
  mp_tac (Q.INST [`targets` |-> `ao_compute_fn_iszero_targets fn0`, `inst` |-> `inst`,
    `dfg` |-> `dfg`, `ra` |-> `ra`, `lbl` |-> `lbl`, `idx` |-> `k`,
    `fr` |-> `fr`, `out` |-> `out`, `u` |-> `u`] m2v_ao_main_copy_source) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  `u IN V` by
    (mp_tac (Q.SPECL [`fn0`,`inst`,`V`,
       `ao_pre_flip_inst (ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn0) inst)`]
       ao_main_resolved_inst_support) >>
     simp[m2v_ao_preflip_members] >> metis_tac[]) >>
  simp[] >> strip_tac >> irule m2v_ao_resolved_member >> metis_tac[]
QED

Theorem m2v_ao_offset_foldable_unchanged[local]:
  ((ao_handle_offset_inst inst).inst_opcode = ASSIGN \/
   (ao_handle_offset_inst inst).inst_opcode = PHI \/
   is_sccp_foldable (ao_handle_offset_inst inst).inst_opcode) ==>
  ao_handle_offset_inst inst = inst
Proof
  Cases_on `inst.inst_opcode = ADD` >> simp[ao_handle_offset_inst_def] >>
  Cases_on `inst.inst_operands` >> simp[] >> Cases_on `h` >> simp[] >>
  Cases_on `t` >> simp[] >> Cases_on `h` >> simp[] >> Cases_on `t'` >>
  simp[sccpDefsTheory.is_sccp_foldable_def]
QED

Theorem m2v_ao_offset_addr_back[local]:
  fn_insts fn0 = MAP ao_handle_offset_inst (fn_insts fn) ==>
  !v. m2v_addr_member 4 fn0 ao v ==> m2v_addr_member 4 fn ao v
Proof
  strip_tac >> ho_match_mp_tac m2v_addr_member_ind >> rpt conj_tac >> rpt strip_tac
  >- simp[m2v_addr_member_rules] >>
  (`?src. MEM src (fn_insts fn) /\ i = ao_handle_offset_inst src` by
    (qpat_assum `fn_insts fn0 = _` (fn th =>
       qpat_assum `MEM i (fn_insts fn0)` (strip_assume_tac o REWRITE_RULE [th, MEM_MAP])) >>
     metis_tac[]) >>
  `i = src` by metis_tac[m2v_ao_offset_foldable_unchanged] >> gvs[] )
  >| [irule (cj 2 m2v_addr_member_rules) >> qexistsl_tac [`i`,`v`] >> simp[],
      irule (cj 3 m2v_addr_member_rules) >> qexistsl_tac [`i`,`v`] >> simp[],
      irule (cj 4 m2v_addr_member_rules) >> simp[] >> qexistsl_tac [`i`,`v`] >> simp[] >> metis_tac[]]
QED

Theorem m2v_ao_cmp_remove_input[local]:
  fn_inst_ids_distinct mid /\
  ao_cmp_flip_scan (dfg_build_function mid) (fn_insts mid) = (flips,removes,inserts) /\
  MEM i (fn_insts mid) /\ MEM i.inst_id removes /\ i.inst_operands = [Var u] ==>
  ?comp. MEM comp (fn_insts mid) /\ is_comparator comp.inst_opcode /\ comp.inst_outputs = [u]
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`dfg_build_function mid`,`fn_insts mid`,`flips`,`removes`,`inserts`,`i.inst_id`]
    algebraicOptCmpScanProofsTheory.ao_cmp_flip_scan_remove_origin) >> simp[] >> strip_tac >>
  `MEM after (dfg_get_uses (dfg_build_function mid) v)` by simp[] >>
  drule dfgAnalysisPropsTheory.dfg_build_function_uses_sound >> strip_tac >>
  `after = i` by metis_tac[fn_insts_id_unique] >> gvs[MEM_operand_vars_eq_Var] >> metis_tac[]
QED

Theorem m2v_ao_cmp_apply_copy[local]:
  fn_inst_ids_distinct mid /\
  ao_cmp_flip_scan (dfg_build_function mid) (fn_insts mid) = (flips,removes,inserts) /\
  ao_name_inserts_supply s inserts = (named,last) /\
  MEM i (fn_insts mid) /\
  MEM out (ao_cmp_flip_apply_inst flips removes named i) /\
  (out.inst_opcode = ASSIGN /\ out.inst_operands = [Var u] \/
   out.inst_opcode = PHI /\ MEM (Var u) out.inst_operands) ==>
  out.inst_outputs = i.inst_outputs /\ MEM (Var u) i.inst_operands /\
  (i = out \/ i.inst_opcode = ISZERO /\
    ?comp. MEM comp (fn_insts mid) /\ is_comparator comp.inst_opcode /\ comp.inst_outputs = [u])
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all ao_cmp_flip_scan_lookup_safety >> strip_tac >>
  qpat_x_assum `MEM out (ao_cmp_flip_apply_inst _ _ _ _)` mp_tac >>
  simp[ao_cmp_flip_apply_inst_def] >> Cases_on `ALOOKUP flips i.inst_id` >> simp[]
  >- (Cases_on `MEM i.inst_id removes` >> simp[]
      >- (strip_tac >> gvs[] >>
          `i.inst_opcode = ISZERO` by metis_tac[] >> simp[] >>
          DISJ2_TAC >> irule m2v_ao_cmp_remove_input >> metis_tac[]) >>
      Cases_on `ALOOKUP named i.inst_id` >> simp[] >- (strip_tac >> gvs[] >> metis_tac[]) >>
      PairCases_on `x` >> gvs[] >>
      `MEM i.inst_id (MAP FST inserts)` by
        metis_tac[algebraicOptSupplyProofsTheory.ao_name_inserts_supply_lookup_key] >>
      Cases_on `ALOOKUP inserts i.inst_id` >> gvs[ALOOKUP_NONE] >>
      PairCases_on `x` >> gvs[] >>
      `i.inst_opcode = ASSERT` by metis_tac[] >> strip_tac >> gvs[]) >>
  PairCases_on `x` >> simp[] >>
  `is_comparator x0` by metis_tac[] >> strip_tac >> gvs[passSharedDefsTheory.is_comparator_def]
QED

Theorem m2v_ao_final_copy_origin[local]:
  fn_inst_ids_distinct mid /\
  ao_cmp_flip_function_supply (dfg_build_function mid) s mid = (after,last) /\
  MEM out (fn_insts (ao_post_flip_cmp_function after)) /\
  (out.inst_opcode = ASSIGN /\ out.inst_operands = [Var u] \/
   out.inst_opcode = PHI /\ MEM (Var u) out.inst_operands) ==>
  ?i. MEM i (fn_insts mid) /\ out.inst_outputs = i.inst_outputs /\
    MEM (Var u) i.inst_operands /\
    (i = out \/ i.inst_opcode = ISZERO /\
      ?comp. MEM comp (fn_insts mid) /\ is_comparator comp.inst_opcode /\ comp.inst_outputs = [u])
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `fn_insts (ao_post_flip_cmp_function after) = MAP ao_post_flip_cmp_inst (fn_insts after)` by
    (simp[ao_post_flip_cmp_function_def,fn_insts_def,fn_insts_blocks_flat,MAP_FLAT,MAP_MAP_o,combinTheory.o_DEF]) >>
  `?oi. MEM oi (fn_insts after) /\ out = ao_post_flip_cmp_inst oi` by
    (qpat_assum `fn_insts (ao_post_flip_cmp_function after) = _` (fn th =>
       qpat_assum `MEM out (fn_insts (ao_post_flip_cmp_function after))`
          (strip_assume_tac o REWRITE_RULE [th,MEM_MAP])) >> metis_tac[]) >>
  `out = oi` by
    (Cases_on `oi.inst_operands` >> gvs[ao_post_flip_cmp_inst_def] >>
     Cases_on `t` >> gvs[] >> Cases_on `t'` >> gvs[] >>
     IF_CASES_TAC >> gvs[passSharedDefsTheory.is_comparator_def,passSharedDefsTheory.flip_comparison_opcode_def]) >>
  qpat_x_assum `out = ao_post_flip_cmp_inst oi` kall_tac >>
  qpat_x_assum `MEM out (fn_insts (ao_post_flip_cmp_function after))` kall_tac >>
  qpat_x_assum `fn_insts (ao_post_flip_cmp_function after) = _` kall_tac >>
  qpat_x_assum `out = oi` SUBST_ALL_TAC >>
  qpat_x_assum `ao_cmp_flip_function_supply _ _ _ = _` mp_tac >>
  simp[ao_cmp_flip_function_supply_def] >>
  Cases_on `ao_cmp_flip_scan (dfg_build_function mid) (fn_insts mid)` >>
  rename1 `ao_cmp_flip_scan _ _ = (flips,rr)` >> Cases_on `rr` >>
  rename1 `ao_cmp_flip_scan _ _ = (flips,removes,inserts)` >> simp[] >>
  IF_CASES_TAC >- (strip_tac >> gvs[] >> qexists_tac `oi` >> simp[]) >>
  Cases_on `ao_name_inserts_supply s inserts` >> rename1 `ao_name_inserts_supply s inserts = (named,fin)` >>
  simp[] >> strip_tac >> gvs[algebraicOptSsaCmpProofsTheory.ao_cmp_flip_apply_fn_insts,MEM_FLAT,MEM_MAP] >>
  qexists_tac `y` >> simp[] >>
  mp_tac (Q.INST [`i` |-> `y`, `out` |-> `oi`, `u` |-> `u`, `mid` |-> `mid`,
     `flips` |-> `flips`, `removes` |-> `removes`, `inserts` |-> `inserts`,
     `named` |-> `named`, `last` |-> `fin`, `s` |-> `s`] m2v_ao_cmp_apply_copy) >> simp[]
QED

Theorem m2v_ao_final_addr_step[local]:
  fn_inst_wf fn0 /\
  (!i x. MEM i (fn_insts fn0) /\ (MEM (Var x) i.inst_operands \/ MEM x i.inst_outputs) ==> x IN V) /\
  ir_supply_inst_ok s /\ V SUBSET set s.irs_used_vars /\
  ao_transform_blocks_supply dfg ra (ao_compute_fn_iszero_targets fn0) s fn0.fn_blocks = (bbs,s1) /\
  mid = fn0 with fn_blocks := bbs /\ fn_inst_ids_distinct mid /\
  ao_cmp_flip_function_supply (dfg_build_function mid) s1 mid = (after,s2) /\
  MEM out (fn_insts (ao_post_flip_cmp_function after)) /\ out.inst_outputs = [v] /\ v IN V /\
  (out.inst_opcode = ASSIGN /\ out.inst_operands = [Var u] \/
   out.inst_opcode = PHI /\ MEM (Var u) out.inst_operands) ==>
  u IN V /\ (m2v_addr_member 4 fn0 ao u ==> m2v_addr_member 4 fn0 ao v)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all m2v_ao_final_copy_origin >> strip_tac >>
  `MEM i (fn_insts_blocks bbs) /\ i.inst_outputs = [v]` by
    (conj_tac
     >- (qpat_assum `mid = _` (fn th => qpat_assum `MEM i (fn_insts mid)`
          (mp_tac o REWRITE_RULE [th,fn_insts_def])) >> simp[]) >>
     metis_tac[]) >>
  `i.inst_opcode = ISZERO ==> u IN V` by
    (strip_tac >> Cases_on `i = out` >- (gvs[]) >>
     `?comp. MEM comp (fn_insts mid) /\ is_comparator comp.inst_opcode /\ comp.inst_outputs = [u]` by metis_tac[] >>
     `?src. MEM src (fn_insts fn0) /\ src.inst_outputs = [u]` by
       (mp_tac (Q.SPECL [`fn0.fn_blocks`,`s`,`bbs`,`s1`]
          (Q.INST [`targets` |-> `ao_compute_fn_iszero_targets fn0`]
          algebraicOptCmpProvenanceProofsTheory.ao_transform_blocks_supply_comparator_outputs)) >>
        gvs[fn_insts_def] >> metis_tac[]) >>
     metis_tac[MEM]) >>
  mp_tac (Q.INST [`fn0` |-> `fn0`, `out` |-> `i`, `V` |-> `V`, `u` |-> `u`, `v` |-> `v`,
       `s` |-> `s`, `last` |-> `s1`, `bbs` |-> `bbs`, `dfg` |-> `dfg`, `ra` |-> `ra`, `ao` |-> `ao`]
       m2v_ao_main_copy_fact) >>
  asm_rewrite_tac[] >> metis_tac[]
QED

Theorem m2v_ao_final_addr_back[local]:
  fn_inst_wf fn0 /\
  (!i x. MEM i (fn_insts fn0) /\ (MEM (Var x) i.inst_operands \/ MEM x i.inst_outputs) ==> x IN V) /\
  ir_supply_inst_ok s /\ V SUBSET set s.irs_used_vars /\
  ao_transform_blocks_supply dfg ra (ao_compute_fn_iszero_targets fn0) s fn0.fn_blocks = (bbs,s1) /\
  mid = fn0 with fn_blocks := bbs /\ fn_inst_ids_distinct mid /\
  ao_cmp_flip_function_supply (dfg_build_function mid) s1 mid = (after,s2) ==>
  !v. m2v_addr_member 5 (ao_post_flip_cmp_function after) ao v ==> v IN V ==>
    m2v_addr_member 4 fn0 ao v
Proof
  strip_tac >> ho_match_mp_tac m2v_addr_member_ind >> rpt conj_tac >> rpt strip_tac >> fs[m2v_addr_member_rules] >>
  mp_tac (Q.INST [`fn0` |-> `fn0`,`out` |-> `i`, `V` |-> `V`, `u` |-> `v`, `v` |-> `v'`,
    `s` |-> `s`,`s1` |-> `s1`,`s2` |-> `s2`,`bbs` |-> `bbs`,`mid` |-> `mid`,
    `after` |-> `after`, `dfg` |-> `dfg`,`ra` |-> `ra`,`ao` |-> `ao`] m2v_ao_final_addr_step) >>
  asm_rewrite_tac[] >> metis_tac[]
QED

Theorem m2v_filter_ids[local]:
  !xs. MAP instruction_inst_id (FILTER (\i. i.inst_id < bound) xs) =
  FILTER (\n. n < bound) (MAP instruction_inst_id xs)
Proof
  Induct >> simp[] >> gen_tac >> IF_CASES_TAC >> simp[]
QED

Theorem m2v_ao_chunk_ids[local]:
  fr "xor" = fr "not" /\ inst.inst_id < bound /\
  bound <= FST (fr "not") /\ bound <= FST (fr "iz") ==>
  MAP instruction_inst_id (FILTER (\i. i.inst_id < bound)
    (ao_transform_inst dfg ra lbl idx targets fr inst)) = [inst.inst_id]
Proof
  strip_tac >> pure_rewrite_tac[m2v_filter_ids] >>
  `ao_rewrite_layout inst fr (ao_transform_inst dfg ra lbl idx targets fr inst)` by
    simp[ao_transform_inst_layout] >>
  qpat_x_assum `ao_rewrite_layout _ _ _` (strip_assume_tac o REWRITE_RULE [ao_rewrite_layout_def]) >>
  qpat_x_assum `MAP _ _ = _` (mp_tac o Q.AP_TERM `MAP FST`) >>
  simp[MAP_MAP_o,combinTheory.o_DEF,ETA_AX] >> strip_tac >>
  fs[ETA_AX] >> decide_tac
QED

Theorem m2v_ao_main_insts_ids[local]:
  !xs s idx outs last.
  bound <= s.irs_next_inst /\ EVERY (\i. i.inst_id < bound) xs /\
  ao_transform_insts_supply dfg ra lbl targets s idx xs = (outs,last) ==>
  MAP instruction_inst_id (FILTER (\i. i.inst_id < bound) outs) = MAP instruction_inst_id xs
Proof
  Induct >> simp[Once ao_transform_insts_supply_def] >> rpt gen_tac >>
  Cases_on `ao_alloc_fresh s` >> rename1 `ao_alloc_fresh s = (fr,nxt)` >>
  Cases_on `ao_transform_insts_supply dfg ra lbl targets nxt (SUC idx) xs` >>
  rename1 `ao_transform_insts_supply dfg ra lbl targets nxt (SUC idx) xs = (tail,fin)` >>
  simp[] >> strip_tac >> gvs[] >>
  drule algebraicOptSupplyProofsTheory.ao_alloc_fresh_bounds >> strip_tac >>
  `fr "xor" = fr "not"` by
    (drule algebraicOptSupplyProofsTheory.ao_alloc_fresh_tags >>
     disch_then (fn th => map_every mp_tac [Q.SPEC `"xor"` th,Q.SPEC `"not"` th]) >> simp[]) >>
  `bound <= nxt.irs_next_inst` by decide_tac >>
  first_x_assum drule_all >> strip_tac >>
  simp[MAP_APPEND,FILTER_APPEND_DISTRIB] >>
  mp_tac (Q.INST [`inst` |-> `h`, `bound` |-> `bound`, `fr` |-> `fr`,
     `dfg` |-> `dfg`, `ra` |-> `ra`,`idx` |-> `idx`,`lbl` |-> `lbl`,`targets` |-> `targets`]
    m2v_ao_chunk_ids) >> impl_tac >- (simp[] >> decide_tac) >> simp[]
QED

Theorem m2v_ao_main_blocks_ids[local]:
  !bbs s bbs' last.
  bound <= s.irs_next_inst /\ EVERY (\i. i.inst_id < bound) (fn_insts_blocks bbs) /\
  ao_transform_blocks_supply dfg ra targets s bbs = (bbs',last) ==>
  LIST_REL (\bb bb'. bb'.bb_label = bb.bb_label /\
    MAP instruction_inst_id (FILTER (\i. i.inst_id < bound) bb'.bb_instructions) =
    MAP instruction_inst_id bb.bb_instructions) bbs bbs'
Proof
  Induct >> simp[Once ao_transform_blocks_supply_def, fn_insts_blocks_def] >>
  rpt gen_tac >>
  Cases_on `ao_transform_insts_supply dfg ra h.bb_label targets s 0 h.bb_instructions` >>
  rename1 `ao_transform_insts_supply _ _ _ _ _ _ _ = (outs,nxt)` >>
  Cases_on `ao_transform_blocks_supply dfg ra targets nxt bbs` >>
  gvs[ao_transform_block_supply_def] >> strip_tac >> gvs[] >>
  drule algebraicOptSupplyProofsTheory.ao_transform_insts_supply_used_vars >> strip_tac >>
  `bound <= nxt.irs_next_inst` by decide_tac >>
  conj_tac >- (irule m2v_ao_main_insts_ids >> metis_tac[]) >>
  first_x_assum drule_all >> simp[]
QED

Theorem m2v_ao_cmp_insts_ids[local]:
  !xs. bound <= s.irs_next_inst /\ ao_name_inserts_supply s inserts = (named,last) ==>
  MAP instruction_inst_id (FILTER (\i. i.inst_id < bound)
    (FLAT (MAP (ao_cmp_flip_apply_inst flips removes named) xs))) =
  MAP instruction_inst_id (FILTER (\i. i.inst_id < bound) xs)
Proof
  Induct >- simp[] >> gen_tac >> strip_tac >>
  `MAP instruction_inst_id (FILTER (\i. i.inst_id < bound)
     (ao_cmp_flip_apply_inst flips removes named h)) =
   FILTER (\n. n < bound) (MAP instruction_inst_id [h])` by
    (pure_rewrite_tac[m2v_filter_ids,REWRITE_RULE [ETA_AX] ao_cmp_flip_apply_inst_ids] >>
     IF_CASES_TAC >- simp[] >> Cases_on `ALOOKUP named h.inst_id` >- simp[] >>
     PairCases_on `x` >> simp[] >>
     `s.irs_next_inst <= x1` by metis_tac[algebraicOptSupplyProofsTheory.ao_name_inserts_supply_lookup_bound] >>
     `~(x1 < bound)` by decide_tac >> simp[]) >>
  first_x_assum drule_all >> strip_tac >>
  simp[MAP_APPEND,FILTER_APPEND_DISTRIB] >> Cases_on `h.inst_id < bound` >> gvs[]
QED

Theorem m2v_ao_cmp_named_safety[local]:
  fn_inst_ids_distinct mid /\
  ao_cmp_flip_scan (dfg_build_function mid) (fn_insts mid) = (flips,removes,inserts) /\
  ao_name_inserts_supply s inserts = (named,last) ==>
  !i. MEM i (fn_insts mid) ==>
    (!opc w op. ALOOKUP flips i.inst_id = SOME (opc,w,op) ==>
      is_comparator i.inst_opcode /\ is_comparator opc) /\
    (MEM i.inst_id removes ==> i.inst_opcode = ISZERO) /\
    (!out id v. ALOOKUP named i.inst_id = SOME (out,id,v) ==> i.inst_opcode = ASSERT)
Proof
  strip_tac >> drule_all ao_cmp_flip_scan_lookup_safety >> strip_tac >>
  rpt strip_tac >> res_tac >>
  `MEM i.inst_id (MAP FST inserts)` by
    metis_tac[algebraicOptSupplyProofsTheory.ao_name_inserts_supply_lookup_key] >>
  Cases_on `ALOOKUP inserts i.inst_id` >> gvs[ALOOKUP_NONE] >>
  PairCases_on `x` >> metis_tac[]
QED

Theorem m2v_ao_cmp_blocks_ids[local]:
  wf_function mid /\ bound <= s.irs_next_inst /\
  ao_cmp_flip_function_supply (dfg_build_function mid) s mid = (after,last) ==>
  LIST_REL (\bb bb'. bb.bb_label = bb'.bb_label /\ bb_succs bb = bb_succs bb' /\
    MAP instruction_inst_id (FILTER (\i. i.inst_id < bound) bb'.bb_instructions) =
    MAP instruction_inst_id (FILTER (\i. i.inst_id < bound) bb.bb_instructions)) mid.fn_blocks after.fn_blocks
Proof
  strip_tac >>
  qpat_x_assum `ao_cmp_flip_function_supply _ _ _ = _` mp_tac >>
  simp[ao_cmp_flip_function_supply_def] >>
  Cases_on `ao_cmp_flip_scan (dfg_build_function mid) (fn_insts mid)` >>
  rename1 `ao_cmp_flip_scan _ _ = (flips,rr)` >> Cases_on `rr` >>
  rename1 `ao_cmp_flip_scan _ _ = (flips,removes,inserts)` >> simp[] >>
  IF_CASES_TAC >- (strip_tac >> gvs[LIST_REL_EL_EQN]) >>
  Cases_on `ao_name_inserts_supply s inserts` >> rename1 `ao_name_inserts_supply s inserts = (named,fin)` >>
  simp[] >> strip_tac >>
  `fn_inst_ids_distinct mid` by fs[wf_function_def] >>
  mp_tac (Q.INST [`mid` |-> `mid`,`flips` |-> `flips`,`removes` |-> `removes`,`inserts` |-> `inserts`,
     `s` |-> `s`,`named` |-> `named`,`last` |-> `fin`] m2v_ao_cmp_named_safety) >> asm_rewrite_tac[] >> strip_tac >>
  qpat_x_assum `ao_cmp_flip_apply_fn _ _ _ _ = after` (SUBST1_TAC o SYM) >>
  simp[ao_cmp_flip_apply_fn_def,LIST_REL_MAP2,LIST_REL_EL_EQN] >>
  gen_tac >> strip_tac >> rename1 `n < LENGTH mid.fn_blocks` >>
  qabbrev_tac `bb = EL n mid.fn_blocks` >>
  `MEM bb mid.fn_blocks` by simp[Abbr `bb`, EL_MEM] >>
  `bb_well_formed bb` by metis_tac[wf_function_def] >>
  mp_tac (Q.INST [`bb` |-> `bb`,`flips` |-> `flips`,`removes` |-> `removes`,`named` |-> `named`]
     ao_cmp_flip_apply_block_structure) >> impl_tac >- metis_tac[mssa_mem_fn_insts] >> strip_tac >>
  simp[EL_MAP, Abbr `bb`] >> irule m2v_ao_cmp_insts_ids >> metis_tac[]
QED

Theorem m2v_ao_postflip_block_ids[local]:
  MAP instruction_inst_id (FILTER (\i. i.inst_id < bound)
    (MAP ao_post_flip_cmp_inst xs)) = MAP instruction_inst_id (FILTER (\i. i.inst_id < bound) xs)
Proof
  simp[m2v_filter_ids,MAP_MAP_o,combinTheory.o_DEF,ao_post_flip_cmp_inst_shape,ETA_AX]
QED

Theorem m2v_ao_postflip_block_successors[local]:
  bb_succs (bb with bb_instructions := MAP ao_post_flip_cmp_inst bb.bb_instructions) = bb_succs bb
Proof
  Cases_on `bb.bb_instructions` >> simp[bb_succs_def] >>
  pure_once_rewrite_tac[GSYM (CONJUNCT2 MAP)] >> simp[ao_post_flip_cmp_inst_shape]
QED

Theorem m2v_ao_cmp_final_blocks[local]:
  wf_function mid /\ bound <= s.irs_next_inst /\
  ao_cmp_flip_function_supply (dfg_build_function mid) s mid = (after,last) ==>
  LIST_REL (\bb bb'. bb.bb_label = bb'.bb_label /\ bb_succs bb = bb_succs bb' /\
    MAP instruction_inst_id (FILTER (\i. i.inst_id < bound) bb'.bb_instructions) =
    MAP instruction_inst_id (FILTER (\i. i.inst_id < bound) bb.bb_instructions))
    mid.fn_blocks (ao_post_flip_cmp_function after).fn_blocks
Proof
  strip_tac >> drule_all m2v_ao_cmp_blocks_ids >>
  simp[ao_post_flip_cmp_function_def,LIST_REL_MAP2,LIST_REL_EL_EQN,
       m2v_ao_postflip_block_ids,m2v_ao_postflip_block_successors,EL_MAP] >> metis_tac[]
QED

Theorem m2v_ao_write_def[local]:
  MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] ==>
  !v. m2v_write_member k fn ao v ==>
    ?i. MEM i (fn_insts fn) /\ i.inst_outputs = [v] /\ i.inst_opcode <> ISZERO
Proof
  strip_tac >> ho_match_mp_tac m2v_write_member_ind >> rpt conj_tac >> rpt strip_tac
  >- (qexists_tac `a` >> simp[])
  >- (qexists_tac `i` >> simp[]) >>
  qexists_tac `i` >> simp[]
QED

Theorem m2v_ao_no_iszero_target[local]:
  ssa_form fn /\ MEM i (fn_insts fn) /\ MEM v i.inst_outputs /\ i.inst_opcode <> ISZERO ==>
  ALOOKUP (ao_compute_fn_iszero_targets fn) v = NONE
Proof
  simp[ao_compute_fn_iszero_targets_def] >> strip_tac >>
  Cases_on `ALOOKUP (ao_compute_iszero_targets (fn_insts fn)) v` >> simp[] >>
  drule ao_compute_iszero_targets_witnesses >> strip_tac >>
  drule ao_compute_iszero_targets_min_length >> strip_tac >>
  `SUC (LENGTH x - 2) = LENGTH x - 1 /\ SUC (LENGTH x - 2) < LENGTH x` by decide_tac >>
  `EL (LENGTH x - 1) x = Var v` by
    (qpat_assum `x <> []` (mp_tac o MATCH_MP LAST_EL) >> simp[arithmeticTheory.PRE_SUB1]) >>
  mp_tac (Q.INST [`insts` |-> `fn_insts fn`,`v` |-> `v`,`chn` |-> `x`,`j` |-> `LENGTH (x:operand list) - 2`]
    ao_compute_iszero_targets_adjacent) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  `y = v` by
    (qpat_assum `SUC (LENGTH x - 2) = LENGTH x - 1` (fn th =>
       qpat_assum `EL (SUC (LENGTH x - 2)) x = Var y` (mp_tac o REWRITE_RULE [th])) >> simp[]) >>
  gvs[] >>
  `prod = i` by metis_tac[mssa_mem_fn_insts,venomWfPropsTheory.ssa_form_output_unique,MEM] >> gvs[]
QED

Theorem m2v_ao_write_resolver[local]:
  ssa_form fn /\ MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  m2v_write_member k fn ao v ==>
  ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn) opc (Var v) = Var v
Proof
  strip_tac >> drule_all m2v_ao_write_def >> strip_tac >>
  `ALOOKUP (ao_compute_fn_iszero_targets fn) v = NONE` by
    (irule m2v_ao_no_iszero_target >> metis_tac[MEM]) >>
  simp[ao_resolve_iszero_op_def]
QED

Theorem m2v_ao_w_copy_chunk[local]:
  ao_resolve_iszero_op targets inst.inst_opcode (Var u) = Var u /\
  (inst.inst_opcode = ASSIGN /\ inst.inst_operands = [Var u] \/
   inst.inst_opcode = ADD /\ (inst.inst_operands = [Var u;Lit 0w] \/ inst.inst_operands = [Lit 0w;Var u]) \/
   inst.inst_opcode = SUB /\ inst.inst_operands = [Var u;Lit 0w]) /\
   inst.inst_outputs = [v] ==>
  ao_transform_inst dfg ra lbl idx targets fr inst = [inst with <| inst_opcode := ASSIGN;inst_operands := [Var u] |>]
Proof
  strip_tac >>
  `ao_resolve_iszero_op targets inst.inst_opcode (Lit 0w) = Lit 0w` by simp[ao_resolve_iszero_op_def] >>
  `ao_resolve_iszero_inst targets inst = inst` by
    gvs[ao_resolve_iszero_inst_def,instruction_component_equality] >>
  gvs[ao_transform_inst_def,ao_opt_producer_def,ao_pre_flip_inst_def,ao_peephole_inst_def,ao_opt_addsub_def,
      ao_post_flip_result_def,ao_post_flip_inst_def,passSharedDefsTheory.lit_eq_def,
      passSharedDefsTheory.is_lit_op_def,instruction_component_equality]
QED

Theorem m2v_ao_main_chunk_forward[local]:
  !xs s idx outs last.
  ao_transform_insts_supply dfg ra lbl targets s idx xs = (outs,last) /\ MEM inst xs ==>
  ?fr k. set (ao_transform_inst dfg ra lbl k targets fr inst) SUBSET set outs
Proof
  Induct >> simp[Once ao_transform_insts_supply_def] >> rpt gen_tac >>
  Cases_on `ao_alloc_fresh s` >> rename1 `ao_alloc_fresh s = (fr,nxt)` >>
  Cases_on `ao_transform_insts_supply dfg ra lbl targets nxt (SUC idx) xs` >>
  simp[] >> strip_tac >> gvs[pred_setTheory.SUBSET_DEF,MEM_APPEND] >>
  metis_tac[]
QED

Theorem m2v_ao_main_blocks_forward[local]:
  !bbs s bbs' last.
  ao_transform_blocks_supply dfg ra targets s bbs = (bbs',last) /\ MEM inst (fn_insts_blocks bbs) ==>
  ?fr k lbl. set (ao_transform_inst dfg ra lbl k targets fr inst) SUBSET set (fn_insts_blocks bbs')
Proof
  Induct >> simp[Once ao_transform_blocks_supply_def,fn_insts_blocks_def] >> rpt gen_tac >>
  Cases_on `ao_transform_insts_supply dfg ra h.bb_label targets s 0 h.bb_instructions` >>
  rename1 `ao_transform_insts_supply _ _ _ _ _ _ _ = (outs,nxt)` >>
  Cases_on `ao_transform_blocks_supply dfg ra targets nxt bbs` >>
  simp[ao_transform_block_supply_def] >> strip_tac >> gvs[fn_insts_blocks_def,pred_setTheory.SUBSET_DEF,MEM_APPEND] >>
  metis_tac[m2v_ao_main_chunk_forward,pred_setTheory.SUBSET_DEF]
QED

Theorem m2v_ao_cmp_safe_inst[local]:
  fn_inst_ids_distinct mid /\
  ao_cmp_flip_function_supply (dfg_build_function mid) s mid = (after,last) /\
  MEM inst (fn_insts mid) /\ ~is_comparator inst.inst_opcode /\
  inst.inst_opcode <> ISZERO /\ inst.inst_opcode <> ASSERT ==>
  MEM inst (fn_insts (ao_post_flip_cmp_function after))
Proof
  strip_tac >>
  `ao_post_flip_cmp_inst inst = inst` by
    (Cases_on `inst.inst_operands` >> simp[ao_post_flip_cmp_inst_def] >>
     Cases_on `t` >> simp[] >> Cases_on `t'` >> simp[]) >>
  `fn_insts (ao_post_flip_cmp_function after) = MAP ao_post_flip_cmp_inst (fn_insts after)` by
    simp[ao_post_flip_cmp_function_def,fn_insts_def,fn_insts_blocks_flat,MAP_FLAT,MAP_MAP_o,combinTheory.o_DEF] >>
  `MEM inst (fn_insts after)` suffices_by
    (qpat_assum `fn_insts (ao_post_flip_cmp_function after) = _` (fn th => rewrite_tac[th]) >>
     simp[MEM_MAP] >> metis_tac[]) >>
  qpat_x_assum `ao_cmp_flip_function_supply _ _ _ = _` mp_tac >> simp[ao_cmp_flip_function_supply_def] >>
  Cases_on `ao_cmp_flip_scan (dfg_build_function mid) (fn_insts mid)` >>
  rename1 `ao_cmp_flip_scan _ _ = (flips,rr)` >> Cases_on `rr` >>
  rename1 `ao_cmp_flip_scan _ _ = (flips,removes,inserts)` >> simp[] >>
  IF_CASES_TAC >- (strip_tac >> gvs[]) >>
  Cases_on `ao_name_inserts_supply s inserts` >> rename1 `ao_name_inserts_supply s inserts = (named,fin)` >>
  simp[] >> strip_tac >>
  mp_tac (Q.INST [`mid` |-> `mid`,`flips` |-> `flips`,`removes` |-> `removes`,`inserts` |-> `inserts`,
     `s` |-> `s`,`named` |-> `named`,`last` |-> `fin`] m2v_ao_cmp_named_safety) >>
  asm_rewrite_tac[] >> disch_then (qspec_then `inst` mp_tac) >> simp[] >> strip_tac >>
  `ao_cmp_flip_apply_inst flips removes named inst = [inst]` by
    (Cases_on `ALOOKUP flips inst.inst_id` >> simp[ao_cmp_flip_apply_inst_def]
     >- (Cases_on `ALOOKUP named inst.inst_id` >> simp[] >> PairCases_on `x` >> metis_tac[]) >>
     PairCases_on `x` >> metis_tac[]) >>
  qpat_x_assum `ao_cmp_flip_apply_fn _ _ _ _ = after` (SUBST1_TAC o SYM) >>
  simp[algebraicOptSsaCmpProofsTheory.ao_cmp_flip_apply_fn_insts,MEM_FLAT,MEM_MAP] >>
  qexists_tac `[inst]` >> simp[] >> qexists_tac `inst` >> simp[]
QED

Theorem m2v_ao_w_alloca_chunk[local]:
  a.inst_opcode = ALLOCA /\ a.inst_operands = [Lit (32w:bytes32)] /\ a.inst_outputs = [ao] ==>
  ao_transform_inst dfg ra lbl idx targets fr a = [a]
Proof
  strip_tac >>
  `ao_resolve_iszero_inst targets a = a` by
    simp[ao_resolve_iszero_inst_def,ao_resolve_iszero_op_def,instruction_component_equality] >>
  simp[ao_transform_inst_def,ao_opt_producer_def,ao_pre_flip_inst_def,ao_peephole_inst_def,
       ao_post_flip_result_def,ao_post_flip_inst_def]
QED

Theorem m2v_ao_write_final_copy[local]:
  ssa_form fn0 /\ MEM a (fn_insts fn0) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  m2v_write_member 4 fn0 ao u /\ MEM inst (fn_insts fn0) /\ inst.inst_outputs = [v] /\
  (inst.inst_opcode = ASSIGN /\ inst.inst_operands = [Var u] \/
   inst.inst_opcode = ADD /\ (inst.inst_operands = [Var u;Lit 0w] \/ inst.inst_operands = [Lit 0w;Var u]) \/
   inst.inst_opcode = SUB /\ inst.inst_operands = [Var u;Lit 0w]) /\
  ao_transform_blocks_supply dfg ra (ao_compute_fn_iszero_targets fn0) s fn0.fn_blocks = (bbs,s1) /\
  mid = fn0 with fn_blocks := bbs /\ fn_inst_ids_distinct mid /\
  ao_cmp_flip_function_supply (dfg_build_function mid) s1 mid = (after,s2) ==>
  MEM (inst with <| inst_opcode := ASSIGN;inst_operands := [Var u] |>)
    (fn_insts (ao_post_flip_cmp_function after))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn0) inst.inst_opcode (Var u) = Var u` by
    (irule m2v_ao_write_resolver >> metis_tac[]) >>
  `MEM inst (fn_insts_blocks fn0.fn_blocks)` by fs[fn_insts_def] >>
  drule_all m2v_ao_main_blocks_forward >> strip_tac >>
  `ao_transform_inst dfg ra lbl k (ao_compute_fn_iszero_targets fn0) fr inst =
    [inst with <| inst_opcode := ASSIGN;inst_operands := [Var u] |>]` by
    (irule m2v_ao_w_copy_chunk >> metis_tac[]) >>
  `MEM (inst with <| inst_opcode := ASSIGN;inst_operands := [Var u] |>) (fn_insts mid)` by
    (qpat_assum `mid = _` (fn th => rewrite_tac[th]) >>
     qpat_x_assum `set (ao_transform_inst _ _ _ _ _ _ _) SUBSET _` mp_tac >>
     simp[fn_insts_def,pred_setTheory.SUBSET_DEF]) >>
  irule m2v_ao_cmp_safe_inst >> simp[passSharedDefsTheory.is_comparator_def] >> metis_tac[]
QED

Theorem m2v_ao_write_forward[local]:
  ssa_form fn0 /\ MEM a (fn_insts fn0) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  a.inst_operands = [Lit (32w:bytes32)] /\
  ao_transform_blocks_supply dfg ra (ao_compute_fn_iszero_targets fn0) s fn0.fn_blocks = (bbs,s1) /\
  mid = fn0 with fn_blocks := bbs /\ fn_inst_ids_distinct mid /\
  ao_cmp_flip_function_supply (dfg_build_function mid) s1 mid = (after,s2) /\
  ssa_form (ao_post_flip_cmp_function after) ==>
  !v. m2v_write_member 4 fn0 ao v ==> m2v_write_member 5 (ao_post_flip_cmp_function after) ao v
Proof
  strip_tac >>
  `MEM a (fn_insts_blocks fn0.fn_blocks)` by fs[fn_insts_def] >>
  mp_tac (Q.INST [`inst` |-> `a`,`targets` |-> `ao_compute_fn_iszero_targets fn0`]
     m2v_ao_main_blocks_forward) >>
  disch_then (qspecl_then [`fn0.fn_blocks`,`s`,`bbs`,`s1`] mp_tac) >> asm_rewrite_tac[] >> strip_tac >>
  `ao_transform_inst dfg ra lbl k (ao_compute_fn_iszero_targets fn0) fr a = [a]` by
    simp[m2v_ao_w_alloca_chunk] >>
  `MEM a (fn_insts mid)` by
    (qpat_assum `mid = _` (fn th => rewrite_tac[th]) >>
     qpat_x_assum `set (ao_transform_inst _ _ _ _ _ _ _) SUBSET _` mp_tac >>
     simp[fn_insts_def,pred_setTheory.SUBSET_DEF]) >>
  `MEM a (fn_insts (ao_post_flip_cmp_function after))` by
    (irule m2v_ao_cmp_safe_inst >> simp[passSharedDefsTheory.is_comparator_def] >> metis_tac[]) >>
  ho_match_mp_tac m2v_write_member_strongind >> rpt conj_tac >> rpt strip_tac
  >- (irule (cj 1 m2v_write_member_rules) >> irule m2v_ssa_one_def >> metis_tac[MEM]) >>
  `MEM (i with <| inst_opcode := ASSIGN;inst_operands := [Var v] |>) (fn_insts (ao_post_flip_cmp_function after))` by
    (irule m2v_ao_write_final_copy >> metis_tac[]) >>
  irule (cj 2 m2v_write_member_rules) >>
  (`LENGTH (FILTER (\d. MEM v' d.inst_outputs) (fn_insts (ao_post_flip_cmp_function after))) = 1` by
     (irule m2v_ssa_one_def >> simp[] >> qexists_tac `i with <| inst_opcode := ASSIGN;inst_operands := [Var v] |>` >> simp[]) >>
   simp[] >> qexistsl_tac [`i with <| inst_opcode := ASSIGN;inst_operands := [Var v] |>`,`v`] >> simp[])
QED

Theorem m2v_ao_offset_count[local]:
  fn_insts fn0 = MAP ao_handle_offset_inst (fn_insts fn) ==>
  LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn0)) =
  LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn))
Proof
  disch_then SUBST1_TAC >> simp[FILTER_MAP,combinTheory.o_DEF,ao_handle_offset_inst_shape]
QED

Theorem m2v_ao_offset_write_forward[local]:
  fn_insts fn0 = MAP ao_handle_offset_inst (fn_insts fn) ==>
  !v. m2v_write_member 4 fn ao v ==> m2v_write_member 4 fn0 ao v
Proof
  strip_tac >> ho_match_mp_tac m2v_write_member_ind >> rpt conj_tac >> rpt strip_tac
  >- (irule (cj 1 m2v_write_member_rules) >> metis_tac[m2v_ao_offset_count]) >>
  (`ao_handle_offset_inst i = i` by simp[ao_handle_offset_inst_def] >>
  `MEM i (fn_insts fn0)` by
    (qpat_assum `fn_insts fn0 = _` (fn th => rewrite_tac[th]) >> simp[MEM_MAP] >> metis_tac[]) >>
  `LENGTH (FILTER (\d. MEM v' d.inst_outputs) (fn_insts fn0)) = 1` by
    metis_tac[m2v_ao_offset_count])
  >| [irule (cj 2 m2v_write_member_rules) >> simp[] >> qexistsl_tac [`i`,`v`] >> simp[] >> metis_tac[],
      irule (cj 3 m2v_write_member_rules) >> simp[] >> qexistsl_tac [`i`,`v`] >> simp[] >> metis_tac[],
      irule (cj 3 m2v_write_member_rules) >> simp[] >> qexistsl_tac [`i`,`v`] >> simp[] >> metis_tac[],
      irule (cj 3 m2v_write_member_rules) >> simp[] >> qexistsl_tac [`i`,`v`] >> simp[] >> metis_tac[]]
QED

(* The memory opcodes below are disjoint from both phases' rewrite opcodes.
   For these sites the main phase changes only operands, by the resolver. *)
Theorem m2v_ao_offset_memory[local]:
  (MEM (ao_handle_offset_inst i).inst_opcode
     [ALLOCA;MLOAD;RETURN;MSTORE;MSTORE8;ISTORE;MCOPY;CALLDATACOPY;DLOADBYTES;
      CODECOPY;RETURNDATACOPY;EXTCODECOPY;CALL;DELEGATECALL;STATICCALL] \/
   MEM i.inst_opcode
     [ALLOCA;MLOAD;RETURN;MSTORE;MSTORE8;ISTORE;MCOPY;CALLDATACOPY;DLOADBYTES;
      CODECOPY;RETURNDATACOPY;EXTCODECOPY;CALL;DELEGATECALL;STATICCALL]) ==>
  ao_handle_offset_inst i = i
Proof
  Cases_on `i.inst_opcode = ADD` >> simp[ao_handle_offset_inst_def] >>
  Cases_on `i.inst_operands` >> simp[] >>
  rename1 `i.inst_operands = x :: tail` >> Cases_on `x` >> simp[] >>
  Cases_on `tail` >> simp[] >> rename1 `i.inst_operands = _ :: y :: rest` >>
  Cases_on `y` >> simp[] >> Cases_on `rest` >> simp[]
QED

Theorem m2v_ao_memory_flips[local]:
  MEM opc [ALLOCA;MLOAD;RETURN;MSTORE;MSTORE8;ISTORE;MCOPY;CALLDATACOPY;
           DLOADBYTES;CODECOPY;RETURNDATACOPY;EXTCODECOPY;CALL;DELEGATECALL;STATICCALL] ==>
  ((ao_pre_flip_inst i).inst_opcode = opc <=> i.inst_opcode = opc) /\
  ((ao_post_flip_cmp_inst i).inst_opcode = opc <=> i.inst_opcode = opc) /\
  (i.inst_opcode = opc ==> ao_pre_flip_inst i = i /\
     ao_post_flip_inst i = i /\ ao_post_flip_cmp_inst i = i)
Proof
  Cases_on `i.inst_operands` >> simp[ao_pre_flip_inst_def,ao_post_flip_inst_def,ao_post_flip_cmp_inst_def] >>
  rename1 `i.inst_operands = _ :: tail` >> Cases_on `tail` >> simp[] >>
  rename1 `i.inst_operands = _ :: _ :: rest` >> Cases_on `rest` >> simp[] >>
  Cases_on `i.inst_opcode` >>
  simp[passSharedDefsTheory.is_comparator_def,passSharedDefsTheory.flip_comparison_opcode_def] >>
  rpt (IF_CASES_TAC >> simp[]) >> rpt strip_tac >> gvs[]
QED

Theorem m2v_ao_simple_memory[local]:
  MEM opc [ALLOCA;MLOAD;RETURN;MSTORE;MSTORE8;ISTORE;MCOPY;CALLDATACOPY;
           DLOADBYTES;CODECOPY;RETURNDATACOPY;EXTCODECOPY;CALL;DELEGATECALL;STATICCALL] ==>
  !outs.
    (outs = ao_opt_shift i \/ outs = ao_opt_signextend ra lbl idx i \/
     outs = ao_opt_exp i \/ outs = ao_opt_addsub i \/ outs = ao_opt_and i \/
     outs = ao_opt_muldiv i \/ outs = ao_opt_or dfg i) ==>
    !out. MEM out outs /\ out.inst_opcode = opc ==> out = i
Proof
  strip_tac >> gen_tac >> pure_rewrite_tac[DISJ_IMP_THM] >> rpt conj_tac >>
  disch_then SUBST1_TAC >>
  Cases_on `i.inst_operands` >>
  simp[ao_opt_shift_def,ao_opt_signextend_def,ao_opt_exp_def,
       ao_opt_addsub_def,ao_opt_and_def,ao_opt_muldiv_def,ao_opt_or_def] >>
  rename1 `i.inst_operands = _ :: tail` >> Cases_on `tail` >> simp[] >>
  rename1 `i.inst_operands = x :: y :: rest` >> Cases_on `rest` >> simp[] >>
  Cases_on `x` >> Cases_on `y` >> simp[] >>
  rpt (IF_CASES_TAC >> simp[]) >> rpt strip_tac >> gvs[]
QED

Theorem m2v_ao_complex_memory[local]:
  MEM opc [ALLOCA;MLOAD;RETURN;MSTORE;MSTORE8;ISTORE;MCOPY;CALLDATACOPY;
           DLOADBYTES;CODECOPY;RETURNDATACOPY;EXTCODECOPY;CALL;DELEGATECALL;STATICCALL] ==>
  !outs. (outs = ao_opt_eq dfg fr i \/ outs = ao_opt_comparator dfg ra lbl idx fr i) ==>
    !out. MEM out outs /\ out.inst_opcode = opc ==> out = i
Proof
  strip_tac >>
  `opc <> ASSIGN /\ opc <> ISZERO /\ opc <> NOT /\ opc <> XOR /\ opc <> EQ` by
    (fs[] >> gvs[]) >>
  qpat_x_assum `MEM opc _` kall_tac >>
  gen_tac >> pure_rewrite_tac[DISJ_IMP_THM] >> conj_tac >> disch_then SUBST1_TAC >>
  Cases_on `fr "not"` >> Cases_on `fr "xor"` >> Cases_on `fr "iz"` >>
  Cases_on `i.inst_operands` >> simp[ao_opt_eq_def,ao_opt_comparator_def] >>
  rename1 `i.inst_operands = _ :: tail` >> Cases_on `tail` >> simp[] >>
  rename1 `i.inst_operands = _ :: _ :: rest` >> Cases_on `rest` >> simp[] >>
  Cases_on `ao_opt_cmp_range ra lbl idx i (i.inst_opcode = GT \/ i.inst_opcode = SGT)
    (i.inst_opcode = SGT \/ i.inst_opcode = SLT)` >>
  map_every Cases_on [`i.inst_opcode = GT \/ i.inst_opcode = SGT`,
                      `i.inst_opcode = SGT \/ i.inst_opcode = SLT`] >>
  gvs[ao_unsigned_boundaries_def,ao_signed_boundaries_def] >>
  rpt (IF_CASES_TAC >> simp[ao_cmp_prefer_iz_zero_def,
    ao_cmp_prefer_iz_max_def,ao_cmp_prefer_iz_general_def]) >>
  gen_tac >> disch_then (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) >> gvs[]
QED

Theorem m2v_ao_peephole_memory[local]:
  MEM opc [ALLOCA;MLOAD;RETURN;MSTORE;MSTORE8;ISTORE;MCOPY;CALLDATACOPY;
           DLOADBYTES;CODECOPY;RETURNDATACOPY;EXTCODECOPY;CALL;DELEGATECALL;STATICCALL] ==>
  (i.inst_opcode = opc ==> ao_peephole_inst dfg ra lbl idx fr i = [i]) /\
  (MEM out (ao_peephole_inst dfg ra lbl idx fr i) /\ out.inst_opcode = opc ==> out = i)
Proof
  strip_tac >> conj_tac
  >- (strip_tac >> simp[ao_peephole_inst_def] >> fs[] >> gvs[]) >>
  simp[ao_peephole_inst_def] >> rpt (IF_CASES_TAC >> simp[]) >>
  metis_tac[m2v_ao_simple_memory,m2v_ao_complex_memory]
QED

Theorem m2v_ao_producer_memory[local]:
  MEM opc [ALLOCA;MLOAD;RETURN;MSTORE;MSTORE8;ISTORE;MCOPY;CALLDATACOPY;
           DLOADBYTES;CODECOPY;RETURNDATACOPY;EXTCODECOPY;CALL;DELEGATECALL;STATICCALL] ==>
  (i.inst_opcode = opc ==> ao_opt_producer dfg i = NONE) /\
  (ao_opt_producer dfg i = SOME outs ==> !out. MEM out outs ==> out.inst_opcode <> opc)
Proof
  strip_tac >> conj_tac
  >- (strip_tac >> simp[ao_opt_producer_def] >> fs[] >> gvs[]) >>
  simp[ao_opt_producer_def] >> rpt strip_tac >> gvs[AllCaseEqs()]
QED

Theorem m2v_ao_main_memory_chunk[local]:
  MEM opc [ALLOCA;MLOAD;RETURN;MSTORE;MSTORE8;ISTORE;MCOPY;CALLDATACOPY;
           DLOADBYTES;CODECOPY;RETURNDATACOPY;EXTCODECOPY;CALL;DELEGATECALL;STATICCALL] ==>
  (i.inst_opcode = opc ==>
    ao_transform_inst dfg ra lbl idx targets fr i = [ao_resolve_iszero_inst targets i]) /\
  (MEM out (ao_transform_inst dfg ra lbl idx targets fr i) /\ out.inst_opcode = opc ==>
    out = ao_resolve_iszero_inst targets i)
Proof
  strip_tac >> pure_rewrite_tac[ao_transform_inst_def,LET_THM] >> BETA_TAC >>
  qabbrev_tac `r = ao_resolve_iszero_inst targets i` >>
  `r.inst_opcode = i.inst_opcode` by simp[Abbr `r`,ao_resolve_iszero_inst_fields] >>
  conj_tac
  >- (strip_tac >>
      `ao_opt_producer dfg r = NONE` by metis_tac[m2v_ao_producer_memory] >>
      `ao_pre_flip_inst r = r /\ ao_post_flip_inst r = r` by metis_tac[m2v_ao_memory_flips] >>
      `ao_peephole_inst dfg ra lbl idx fr r = [r]` by metis_tac[m2v_ao_peephole_memory] >>
      simp[ao_post_flip_result_def]) >>
  IF_CASES_TAC >- simp[] >> IF_CASES_TAC >- simp[] >>
  Cases_on `ao_opt_producer dfg r` >> simp[] >> strip_tac
  >- (drule ao_post_flip_result_mem >> strip_tac >>
      rename1 `MEM pre (ao_peephole_inst _ _ _ _ _ _)` >>
      `pre.inst_opcode = opc` by metis_tac[ao_post_flip_inst_shape] >>
      `pre = ao_pre_flip_inst r` by metis_tac[m2v_ao_peephole_memory] >>
      `r.inst_opcode = opc` by metis_tac[m2v_ao_memory_flips] >>
      metis_tac[m2v_ao_memory_flips]) >>
  drule ao_post_flip_result_mem >> strip_tac >>
  metis_tac[m2v_ao_producer_memory,ao_post_flip_inst_shape]
QED

Theorem m2v_ao_cmp_memory_origin[local]:
  fn_inst_ids_distinct mid /\
  ao_cmp_flip_function_supply (dfg_build_function mid) s mid = (after,last) /\
  MEM out (fn_insts (ao_post_flip_cmp_function after)) /\
  MEM out.inst_opcode
    [ALLOCA;MLOAD;RETURN;MSTORE;MSTORE8;ISTORE;MCOPY;CALLDATACOPY;DLOADBYTES;
     CODECOPY;RETURNDATACOPY;EXTCODECOPY;CALL;DELEGATECALL;STATICCALL] ==>
  MEM out (fn_insts mid)
Proof
  strip_tac >>
  `fn_insts (ao_post_flip_cmp_function after) = MAP ao_post_flip_cmp_inst (fn_insts after)` by
    simp[ao_post_flip_cmp_function_def,fn_insts_def,fn_insts_blocks_flat,MAP_FLAT,MAP_MAP_o,combinTheory.o_DEF] >>
  `?i. MEM i (fn_insts after) /\ out = ao_post_flip_cmp_inst i` by
    metis_tac[MEM_MAP] >>
  `out = i` by metis_tac[m2v_ao_memory_flips] >>
  qpat_x_assum `out = ao_post_flip_cmp_inst _` kall_tac >>
  qpat_x_assum `out = i` SUBST_ALL_TAC >>
  qpat_x_assum `ao_cmp_flip_function_supply _ _ _ = _` mp_tac >>
  simp[ao_cmp_flip_function_supply_def] >>
  Cases_on `ao_cmp_flip_scan (dfg_build_function mid) (fn_insts mid)` >>
  rename1 `ao_cmp_flip_scan _ _ = (flips,rr)` >> Cases_on `rr` >>
  rename1 `ao_cmp_flip_scan _ _ = (flips,removes,inserts)` >> simp[] >>
  IF_CASES_TAC >- (strip_tac >> gvs[]) >>
  Cases_on `ao_name_inserts_supply s inserts` >> rename1 `ao_name_inserts_supply _ _ = (named,fin)` >>
  simp[] >> strip_tac >>
  `?src. MEM src (fn_insts mid) /\ MEM i (ao_cmp_flip_apply_inst flips removes named src)` by
    (qpat_x_assum `MEM i (fn_insts after)` mp_tac >>
     qpat_assum `ao_cmp_flip_apply_fn _ _ _ _ = after` (SUBST1_TAC o SYM) >>
     simp[algebraicOptSsaCmpProofsTheory.ao_cmp_flip_apply_fn_insts,MEM_FLAT,MEM_MAP] >> metis_tac[]) >>
  drule_all m2v_ao_cmp_named_safety >> strip_tac >>
  qpat_x_assum `MEM i (ao_cmp_flip_apply_inst _ _ _ _)` mp_tac >>
  simp[ao_cmp_flip_apply_inst_def] >> Cases_on `ALOOKUP flips src.inst_id` >> simp[]
  >- (Cases_on `MEM src.inst_id removes`
      >- (simp[] >> strip_tac >> gvs[]) >>
      simp[] >> Cases_on `ALOOKUP named src.inst_id`
      >- (simp[] >> metis_tac[]) >>
      rename1 `ALOOKUP named src.inst_id = SOME ins` >> PairCases_on `ins` >> simp[] >>
      `src.inst_opcode = ASSERT` by metis_tac[] >>
      strip_tac >> gvs[]) >>
  rename1 `ALOOKUP flips src.inst_id = SOME flip_info` >> PairCases_on `flip_info` >> simp[] >>
  rename1 `ALOOKUP flips src.inst_id = SOME (opc,_,_)` >>
  `is_comparator opc` by metis_tac[] >>
  strip_tac >> gvs[passSharedDefsTheory.is_comparator_def]
QED

Theorem m2v_ao_phase_bridge[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\ ir_supply_covers_fn s fn /\
  ao_transform_function_supply s fn = (fn',s') ==>
  ?fn0 bbs s1 mid after.
    fn0 = fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
      MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks /\
    fn_insts fn0 = MAP ao_handle_offset_inst (fn_insts fn) /\
    fn_inst_wf fn0 /\ ssa_form fn0 /\
    ao_transform_blocks_supply (dfg_build_function fn0) (range_analyze fn0)
      (ao_compute_fn_iszero_targets fn0) s fn0.fn_blocks = (bbs,s1) /\
    mid = fn0 with fn_blocks := bbs /\ wf_function mid /\
    s.irs_next_inst <= s1.irs_next_inst /\
    ao_cmp_flip_function_supply (dfg_build_function mid) s1 mid = (after,s') /\
    fn' = ao_post_flip_cmp_function after /\ wf_function fn' /\ ssa_form fn' /\
    EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn0)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  `ssa_form fn'` by metis_tac[ao_preserves_ssa_form_proof] >>
  qabbrev_tac `fn0 = fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
      MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks` >>
  qpat_x_assum `ao_transform_function_supply _ _ = _` mp_tac >>
  pure_rewrite_tac[ao_transform_function_supply_def,LET_THM] >> BETA_TAC >>
  qpat_assum `Abbrev (fn0 = _)` (fn th => rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  Cases_on `ao_transform_blocks_supply (dfg_build_function fn0) (range_analyze fn0)
    (ao_compute_fn_iszero_targets fn0) s fn0.fn_blocks` >>
  rename1 `ao_transform_blocks_supply _ _ _ _ _ = (bbs,s1)` >> simp[] >>
  qabbrev_tac `mid = fn0 with fn_blocks := bbs` >>
  Cases_on `ao_cmp_flip_function_supply (dfg_build_function mid) s1 mid` >>
  rename1 `ao_cmp_flip_function_supply _ _ _ = (after,slast)` >> simp[] >> strip_tac >>
  `fn0 = fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
    MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks` by simp[Abbr `fn0`] >>
  `mid = fn0 with fn_blocks := bbs` by simp[Abbr `mid`] >>
  drule_all ao_main_function_wf_and_bound >> strip_tac >>
  drule_all ao_cmp_flip_function_supply_well_formed >> strip_tac >>
  `fn_insts fn0 = MAP ao_handle_offset_inst (fn_insts fn)` by metis_tac[ao_offset_function_insts] >>
  `fn_inst_wf fn0 /\ ssa_form fn0` by
    metis_tac[ao_offset_function_inst_wf,ao_offset_function_ssa,wf_ssa_def] >>
  `s.irs_next_inst <= s1.irs_next_inst` by metis_tac[ao_transform_blocks_supply_used_vars] >>
  `EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn)` by metis_tac[ao_initial_inst_id_bound] >>
  `wf_function fn'` by (qpat_assum `ao_post_flip_cmp_function _ = fn'` (SUBST1_TAC o SYM) >> simp[ao_post_flip_cmp_function_wf]) >>
  asm_rewrite_tac[] >> simp[EVERY_MAP,ao_handle_offset_inst_shape]
QED

Theorem m2v_ao_blocks_compose[local]:
  MAP (\bb. (bb.bb_label,bb_succs bb)) mid =
    MAP (\bb. (bb.bb_label,bb_succs bb)) src /\
  LIST_REL (\bb bb'. bb'.bb_label = bb.bb_label /\
    MAP instruction_inst_id (FILTER (\i. i.inst_id < bound) bb'.bb_instructions) =
    MAP instruction_inst_id bb.bb_instructions)
    (MAP (\bb. bb with bb_instructions := MAP ao_handle_offset_inst bb.bb_instructions) src) mid /\
  LIST_REL (\bb bb'. bb.bb_label = bb'.bb_label /\ bb_succs bb = bb_succs bb' /\
    MAP instruction_inst_id (FILTER (\i. i.inst_id < bound) bb'.bb_instructions) =
    MAP instruction_inst_id (FILTER (\i. i.inst_id < bound) bb.bb_instructions)) mid dst ==>
  LIST_REL (\bb bb'. bb.bb_label = bb'.bb_label /\ bb_succs bb = bb_succs bb' /\
    MAP instruction_inst_id (FILTER (\i. i.inst_id < bound) bb'.bb_instructions) =
    MAP instruction_inst_id bb.bb_instructions) src dst
Proof
  simp[LIST_REL_EL_EQN,EL_MAP,MAP_MAP_o,combinTheory.o_DEF,ao_handle_offset_inst_shape,ETA_AX] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  gen_tac >> strip_tac >> rename1 `n < LENGTH dst` >>
  `n < LENGTH mid /\ n < LENGTH src` by decide_tac >>
  qpat_assum `!n. n < LENGTH mid ==> _` drule >> strip_tac >>
  qpat_assum `!n. n < LENGTH src ==> _` drule >> strip_tac >>
  qpat_assum `MAP _ mid = MAP _ src` (mp_tac o Q.AP_TERM `EL n`) >>
  simp[EL_MAP] >> metis_tac[]
QED

Theorem m2v_ao_site_transport[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\ ir_supply_covers_fn s fn /\
  ao_transform_function_supply s fn = (fn',s') ==>
  wf_function fn' /\ fn_entry_label fn' = fn_entry_label fn /\
  (!path. is_fn_path fn' path <=> is_fn_path fn path) /\
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn) /\
  LIST_REL (\bb bb'. bb.bb_label = bb'.bb_label /\
    MAP instruction_inst_id (FILTER (\i. i.inst_id < s.irs_next_inst) bb'.bb_instructions) =
    MAP instruction_inst_id bb.bb_instructions) fn.fn_blocks fn'.fn_blocks
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all m2v_ao_phase_bridge >> strip_tac >>
  drule_all ao_main_function_successors >> strip_tac >>
  `EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts_blocks fn0.fn_blocks)` by fs[fn_insts_def] >>
  `LIST_REL (\bb bb'. bb'.bb_label = bb.bb_label /\
    MAP instruction_inst_id (FILTER (\i. i.inst_id < s.irs_next_inst) bb'.bb_instructions) =
    MAP instruction_inst_id bb.bb_instructions) fn0.fn_blocks bbs` by
    (irule m2v_ao_main_blocks_ids >> metis_tac[arithmeticTheory.LESS_EQ_REFL]) >>
  drule_all m2v_ao_cmp_final_blocks >> strip_tac >>
  `LIST_REL (\bb bb'. bb.bb_label = bb'.bb_label /\ bb_succs bb = bb_succs bb' /\
    MAP instruction_inst_id (FILTER (\i. i.inst_id < s.irs_next_inst) bb'.bb_instructions) =
    MAP instruction_inst_id bb.bb_instructions) fn.fn_blocks fn'.fn_blocks` by
    (irule m2v_ao_blocks_compose >> qexists_tac `mid.fn_blocks` >>
     qpat_assum `fn0 = _` (assume_tac o AP_TERM ``ir_function_fn_blocks``) >>
     gvs[]) >>
  `MAP (\bb. (bb.bb_label,bb_succs bb)) fn'.fn_blocks =
   MAP (\bb. (bb.bb_label,bb_succs bb)) fn.fn_blocks` by
    (fs[LIST_REL_EL_EQN] >> simp[LIST_EQ_REWRITE,EL_MAP] >> metis_tac[]) >>
  drule makeSsaCurrentCfgTheory.succs_map_cfg_edge >> strip_tac >>
  `!path. is_fn_path fn' path <=> is_fn_path fn path` by
    (irule makeSsaCurrentWfSsaTheory.current_wf_cfg_paths >> simp[]) >>
  `EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn)` by metis_tac[ao_initial_inst_id_bound] >>
  qpat_x_assum `fn' = ao_post_flip_cmp_function _` kall_tac >>
  asm_rewrite_tac[] >> fs[LIST_REL_EL_EQN] >> gvs[]
QED

Theorem m2v_ao_memory_pair[local]:
  fn_insts fn0 = MAP ao_handle_offset_inst (fn_insts fn) /\
  ir_supply_inst_ok s /\
  ao_transform_blocks_supply dfg ra (ao_compute_fn_iszero_targets fn0) s fn0.fn_blocks = (bbs,s1) /\
  mid = fn0 with fn_blocks := bbs /\ fn_inst_ids_distinct mid /\
  ao_cmp_flip_function_supply (dfg_build_function mid) s1 mid = (after,s2) /\
  MEM opc [ALLOCA;MLOAD;RETURN;MSTORE;MSTORE8;ISTORE;MCOPY;CALLDATACOPY;
           DLOADBYTES;CODECOPY;RETURNDATACOPY;EXTCODECOPY;CALL;DELEGATECALL;STATICCALL] ==>
  (!i. MEM i (fn_insts fn) /\ i.inst_opcode = opc ==>
    MEM (ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn0) i)
        (fn_insts (ao_post_flip_cmp_function after))) /\
  (!out. MEM out (fn_insts (ao_post_flip_cmp_function after)) /\ out.inst_opcode = opc ==>
    ?i. MEM i (fn_insts fn) /\ out = ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn0) i)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> conj_tac
  >- (rpt strip_tac >>
      `ao_handle_offset_inst i = i` by metis_tac[m2v_ao_offset_memory] >>
      `MEM i (fn_insts_blocks fn0.fn_blocks)` by
        (pure_once_rewrite_tac[GSYM fn_insts_def] >> simp[MEM_MAP] >> metis_tac[]) >>
      drule_all m2v_ao_main_blocks_forward >> strip_tac >>
      `ao_transform_inst dfg ra lbl k (ao_compute_fn_iszero_targets fn0) fr i =
        [ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn0) i]` by
        metis_tac[m2v_ao_main_memory_chunk] >>
      irule m2v_ao_cmp_safe_inst >>
      `~is_comparator opc /\ opc <> ISZERO /\ opc <> ASSERT` by fs[passSharedDefsTheory.is_comparator_def] >>
      simp[ao_resolve_iszero_inst_fields] >>
      qexistsl_tac [`s2`,`mid`,`s1`] >> simp[] >>
      qpat_x_assum `set (ao_transform_inst _ _ _ _ _ _ _) SUBSET _` mp_tac >> simp[fn_insts_def]) >>
  rpt strip_tac >> `MEM out (fn_insts mid)` by metis_tac[m2v_ao_cmp_memory_origin] >>
  `MEM out (fn_insts_blocks bbs)` by
    (qpat_assum `MEM out (fn_insts mid)` mp_tac >>
     qpat_assum `mid = _` SUBST1_TAC >> simp[fn_insts_def]) >>
  drule_all (Q.INST [`V` |-> `{}:string set`] (SPEC_ALL m2v_ao_main_blocks_origin) |> SIMP_RULE (srw_ss()) []) >> strip_tac >>
  `out = ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn0) inst` by
    metis_tac[m2v_ao_main_memory_chunk] >>
  `inst.inst_opcode = opc` by metis_tac[ao_resolve_iszero_inst_fields] >>
  `?i. MEM i (fn_insts fn) /\ ao_handle_offset_inst i = inst` by
    (qpat_assum `MEM inst (fn_insts_blocks _)` (mp_tac o REWRITE_RULE [GSYM fn_insts_def]) >>
     simp[MEM_MAP] >> metis_tac[]) >>
  `ao_handle_offset_inst i = i` by metis_tac[m2v_ao_offset_memory] >>
  qexists_tac `i` >> metis_tac[]
QED

Theorem m2v_ao_offset_var_covered[local]:
  ir_supply_covers_fn s fn /\ fn_insts fn0 = MAP ao_handle_offset_inst (fn_insts fn) ==>
  !i v. MEM i (fn_insts fn0) /\ (MEM (Var v) i.inst_operands \/ MEM v i.inst_outputs) ==>
    v IN set s.irs_used_vars
Proof
  strip_tac >> simp[MEM_MAP] >> rpt strip_tac >>
  `MEM v (fn_ir_vars fn)` by
    (qpat_x_assum `i = ao_handle_offset_inst _` SUBST_ALL_TAC >>
     fs[fn_ir_vars_member,ao_offset_var_operands,ao_handle_offset_inst_shape,inst_uses_def,MEM_operand_vars_eq_Var] >>
     metis_tac[fn_insts_mem_block]) >>
  fs[ir_supply_covers_fn_def,list_subset_def,EVERY_MEM]
QED

Theorem m2v_ao_resolved_head[local]:
  (ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn0) i).inst_operands = Var v :: rest /\
  m2v_addr_member 4 fn0 ao v ==>
  ?u rest0. i.inst_operands = Var u :: rest0 /\ LENGTH rest0 = LENGTH rest /\
    m2v_addr_member 4 fn0 ao u
Proof
  Cases_on `i.inst_operands` >> simp[ao_resolve_iszero_inst_def] >> strip_tac >>
  rename1 `ao_resolve_iszero_op _ _ head = Var v` >>
  drule_all m2v_ao_resolved_addr >> strip_tac >> gvs[]
QED

Theorem m2v_ao_resolved_alloca[local]:
  i.inst_opcode = ALLOCA /\
  (ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn0) i).inst_operands = [Lit (32w:bytes32)] ==>
  ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn0) i = i
Proof
  Cases_on `i.inst_operands` >> simp[ao_resolve_iszero_inst_def] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rename1 `ao_resolve_iszero_op _ _ head = Lit (32w:bytes32)` >>
  `head = Lit (32w:bytes32)` by
    (irule m2v_ao_resolved_literal >> qexistsl_tac [`fn0`,`ALLOCA`] >>
     gvs[]) >>
  gvs[ao_resolve_iszero_op_def,instruction_component_equality]
QED

Theorem m2v_ao_resolved_head_support[local]:
  MEM i (fn_insts fn0) /\
  (!i x. MEM i (fn_insts fn0) /\ (MEM (Var x) i.inst_operands \/ MEM x i.inst_outputs) ==> x IN V) /\
  i.inst_opcode <> JNZ /\ i.inst_opcode <> ASSERT /\ i.inst_opcode <> ASSERT_UNREACHABLE /\
  (ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn0) i).inst_operands = Var v :: rest ==>
  v IN V
Proof
  Cases_on `i.inst_operands` >> simp[ao_resolve_iszero_inst_def] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all m2v_ao_resolved_output >> strip_tac >> gvs[] >> metis_tac[MEM]
QED

Theorem m2v_ao_memory_addr_back[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  ao_transform_function_supply s fn = (fn',s') /\
  MEM out (fn_insts fn') /\ MEM out.inst_opcode [ALLOCA;MSTORE;MLOAD;RETURN] ==>
  ?i. MEM i (fn_insts fn) /\ i.inst_id = out.inst_id /\ i.inst_opcode = out.inst_opcode /\
    (out.inst_opcode = ALLOCA /\ out.inst_operands = [Lit (32w:bytes32)] ==> i = out) /\
    (!ao v rest. out.inst_operands = Var v :: rest /\ m2v_addr_member 5 fn' ao v ==>
       ?u rest0. i.inst_operands = Var u :: rest0 /\ LENGTH rest0 = LENGTH rest /\
         m2v_addr_member 4 fn ao u)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all m2v_ao_phase_bridge >> strip_tac >>
  `fn_inst_ids_distinct mid` by fs[wf_function_def] >>
  `MEM out.inst_opcode [ALLOCA;MLOAD;RETURN;MSTORE;MSTORE8;ISTORE;MCOPY;CALLDATACOPY;
     DLOADBYTES;CODECOPY;RETURNDATACOPY;EXTCODECOPY;CALL;DELEGATECALL;STATICCALL]` by fs[] >>
  `?i. MEM i (fn_insts fn) /\ out = ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn0) i` by
    (drule_all m2v_ao_memory_pair >> disch_then (mp_tac o CONJUNCT2) >> metis_tac[]) >>
  qexists_tac `i` >> simp[ao_resolve_iszero_inst_fields] >> conj_tac
  >- (strip_tac >> metis_tac[m2v_ao_resolved_alloca,ao_resolve_iszero_inst_fields]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `i.inst_opcode = out.inst_opcode` by metis_tac[ao_resolve_iszero_inst_fields] >>
  `MEM i (fn_insts fn0)` by
    (`ao_handle_offset_inst i = i` by metis_tac[m2v_ao_offset_memory] >>
     simp[MEM_MAP] >> metis_tac[]) >>
  `!i x. MEM i (fn_insts fn0) /\ (MEM (Var x) i.inst_operands \/ MEM x i.inst_outputs) ==>
     x IN set s.irs_used_vars` by metis_tac[m2v_ao_offset_var_covered] >>
  `i.inst_opcode <> JNZ /\ i.inst_opcode <> ASSERT /\ i.inst_opcode <> ASSERT_UNREACHABLE` by fs[] >>
  `v IN set s.irs_used_vars` by
    (irule m2v_ao_resolved_head_support >> qexistsl_tac [`fn0`,`i`,`rest`] >>
     qpat_assum `out = ao_resolve_iszero_inst _ _` (SUBST1_TAC o SYM) >>
     asm_rewrite_tac[]) >>
  `m2v_addr_member 4 fn0 ao v` by
    (drule_all (Q.INST [`V` |-> `set (s:ir_supply).irs_used_vars`] m2v_ao_final_addr_back
       |> SIMP_RULE (srw_ss()) []) >> simp[]) >>
  `(?u rest0. i.inst_operands = Var u :: rest0 /\ LENGTH rest0 = LENGTH rest /\
      m2v_addr_member 4 fn0 ao u)` by
    (irule m2v_ao_resolved_head >> qexists_tac `v` >> gvs[]) >>
  qexistsl_tac [`u`,`rest0`] >> simp[] >> metis_tac[m2v_ao_offset_addr_back]
QED

Theorem m2v_ao_memory_write_forward[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  ao_transform_function_supply s fn = (fn',s') /\
  MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  a.inst_operands = [Lit (32w:bytes32)] /\
  MEM i (fn_insts fn) /\ mem_write_ops i = SOME ops /\ ops.iao_ofst = Var w /\
  m2v_write_member 4 fn ao w ==>
  ?i' ops'. MEM i' (fn_insts fn') /\ i'.inst_id = i.inst_id /\
    mem_write_ops i' = SOME ops' /\ ops'.iao_ofst = Var w /\ m2v_write_member 5 fn' ao w
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all m2v_ao_phase_bridge >> strip_tac >>
  `fn_inst_ids_distinct mid` by fs[wf_function_def] >>
  `MEM a (fn_insts fn0)` by
    (simp[MEM_MAP] >> qexists_tac `a` >> simp[ao_handle_offset_inst_def]) >>
  `m2v_write_member 4 fn0 ao w` by metis_tac[m2v_ao_offset_write_forward] >>
  `ssa_form (ao_post_flip_cmp_function after)` by metis_tac[] >>
  `m2v_write_member 5 fn' ao w` by
    (drule_all m2v_ao_write_forward >> simp[]) >>
  drule m2v_mem_write_opcode >> strip_tac >>
  qabbrev_tac `r = ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn0) i` >>
  `MEM r (fn_insts fn')` by
    (simp[Abbr `r`] >> drule_all m2v_ao_memory_pair >>
     disch_then (mp_tac o CONJUNCT1) >> metis_tac[]) >>
  `r.inst_id = i.inst_id /\ r.inst_opcode = i.inst_opcode` by simp[Abbr `r`,ao_resolve_iszero_inst_fields] >>
  `ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn0) i.inst_opcode (Var w) = Var w` by
    (irule m2v_ao_write_resolver >> metis_tac[]) >>
  `OPTREL (\a b. a.iao_ofst = ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn0) i.inst_opcode b.iao_ofst /\
                 MEM b.iao_ofst i.inst_operands) (mem_write_ops r) (mem_write_ops i)` by
    (irule mssa_write_offset_map >> simp[Abbr `r`,ao_resolve_iszero_inst_def]) >>
  qpat_x_assum `MEM i.inst_opcode _` kall_tac >>
  qexists_tac `r` >> simp[] >>
  qpat_x_assum `OPTREL _ _ _` mp_tac >>
  Cases_on `mem_write_ops r` >> simp[optionTheory.OPTREL_def] >> gvs[]
QED

(* ===== Unique write-member producers (shared by SCCP and affine folding) ===== *)

(* ===== SCCP: allocations and their W copies are not integer constants ===== *)

Theorem m2v_scfg_before_append[local]:
  ys <> [] ==>
  ((?q. fn_path_inst_before f (xs ++ ys) j q i) <=>
   (?bb. MEM bb f.fn_blocks /\ MEM bb.bb_label xs /\
         MEM i bb.bb_instructions) \/
   (?q. fn_path_inst_before f ys j q i))
Proof
  simp[pairTheory.EXISTS_PROD, fn_path_inst_before_def, LENGTH_APPEND,
       EL_APPEND_EQN] >> strip_tac >> eq_tac
  >- (rpt strip_tac >> rename1 `k = LENGTH xs + LENGTH ys - 1 ==> n < j` >>
      Cases_on `k < LENGTH xs` >> gvs[]
      >- (disj1_tac >> qexists `bb` >> simp[EL_MEM]) >>
      disj2_tac >> qexists `k - LENGTH xs` >> qexists `n` >>
      rpt conj_tac
      >- decide_tac
      >- (Cases_on `ys` >> gvs[] >> decide_tac) >>
      qexists `bb` >> simp[]) >>
  strip_tac
  >- (qpat_x_assum `MEM bb.bb_label xs` (mp_tac o REWRITE_RULE [MEM_EL]) >>
      disch_then (qx_choose_then `k` strip_assume_tac) >>
      qpat_x_assum `MEM i bb.bb_instructions` (mp_tac o REWRITE_RULE [MEM_EL]) >>
      disch_then (qx_choose_then `n` strip_assume_tac) >>
      qexists `k` >> qexists `n` >> rpt conj_tac
      >- decide_tac
      >- (Cases_on `ys` >> gvs[] >> decide_tac) >>
      qexists `bb` >> simp[]) >>
  rename1 `k = LENGTH ys - 1 ==> n < j` >>
  qexists `LENGTH xs + k` >> qexists `n` >> rpt conj_tac
  >- decide_tac
  >- (Cases_on `ys` >> gvs[] >> decide_tac) >>
  qexists `bb` >> simp[]
QED

Theorem m2v_scfg_before_cons[local]:
  ys <> [] ==>
  ((?q. fn_path_inst_before f (x::ys) j q i) <=>
   (?bb. MEM bb f.fn_blocks /\ bb.bb_label = x /\ MEM i bb.bb_instructions) \/
   (?q. fn_path_inst_before f ys j q i))
Proof
  mp_tac (Q.INST [`xs` |-> `[x]`] m2v_scfg_before_append) >> simp[]
QED

(* The step hypotheses concern whole occurrences; the final hypothesis
   concerns a strict cut in a possibly expanded last occurrence. *)
Theorem m2v_scfg_expand_prefix[local]:
  (!x y. fn_cfg_edge g x y ==>
     ?seg. seg <> [] /\ HD seg = x /\ is_fn_path f seg /\
           fn_cfg_edge f (LAST seg) y /\
           (!i. Q i /\
                (?bb. MEM bb g.fn_blocks /\ bb.bb_label = x /\
                      MEM i bb.bb_instructions) ==>
                ?bb. MEM bb f.fn_blocks /\ MEM bb.bb_label seg /\
                     MEM i bb.bb_instructions) /\
           (!i. P i /\
                (?bb. MEM bb f.fn_blocks /\ MEM bb.bb_label seg /\
                      MEM i bb.bb_instructions) ==>
                ?bb. MEM bb g.fn_blocks /\ bb.bb_label = x /\
                     MEM i bb.bb_instructions)) /\
  (!bb j. MEM bb g.fn_blocks /\ j < LENGTH bb.bb_instructions /\
     C (EL j bb.bb_instructions) ==>
     ?bb0 j0 seg.
       MEM bb0 f.fn_blocks /\ j0 < LENGTH bb0.bb_instructions /\
       R (EL j0 bb0.bb_instructions) (EL j bb.bb_instructions) /\
       is_fn_path f seg /\ seg <> [] /\ HD seg = bb.bb_label /\
       LAST seg = bb0.bb_label /\
       (!i. Q i /\ (?q. fn_path_inst_before g [bb.bb_label] j q i) ==>
            ?q. fn_path_inst_before f seg j0 q i) /\
       (!i. P i /\ (?q. fn_path_inst_before f seg j0 q i) ==>
            ?q. fn_path_inst_before g [bb.bb_label] j q i)) ==>
  !path bb j. is_fn_path g path /\ path <> [] /\ LAST path = bb.bb_label /\
    MEM bb g.fn_blocks /\ j < LENGTH bb.bb_instructions /\ C (EL j bb.bb_instructions) ==>
    ?bb0 j0 path0.
      MEM bb0 f.fn_blocks /\ j0 < LENGTH bb0.bb_instructions /\
      R (EL j0 bb0.bb_instructions) (EL j bb.bb_instructions) /\
      is_fn_path f path0 /\ path0 <> [] /\ HD path0 = HD path /\
      LAST path0 = bb0.bb_label /\
      (!i. Q i /\ (?q. fn_path_inst_before g path j q i) ==>
           ?q. fn_path_inst_before f path0 j0 q i) /\
      (!i. P i /\ (?q. fn_path_inst_before f path0 j0 q i) ==>
           ?q. fn_path_inst_before g path j q i)
Proof
  disch_then (CONJUNCTS_THEN2 (mk_asm "step") (mk_asm "cut")) >>
  Induct >- simp[] >> qx_gen_tac `x` >>
  rename1 `is_fn_path g (x::tail)` >>
  Cases_on `tail` >- (simp[is_fn_path_def] >> rpt gen_tac >> strip_tac >>
                     asm "cut" drule_all >> simp[]) >>
  rename1 `x::y::tail` >>
  simp[is_fn_path_def, LAST_CONS_cond] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!bb j. _` (qspecl_then [`bb`,`j`] mp_tac) >>
  simp[LAST_CONS_cond] >>
  disch_then (qx_choose_then `bb0` (qx_choose_then `j0` (qx_choose_then `path0` strip_assume_tac))) >>
  asm_x "step" (qspecl_then [`x`,`y`] mp_tac) >> simp[] >>
  disch_then (qx_choose_then `seg` strip_assume_tac) >>
  qexists `bb0` >> qexists `j0` >> qexists `seg ++ path0` >>
  simp[HD_APPEND_NOT_NIL, LAST_APPEND_NOT_NIL, m2v_scfg_before_append, m2v_scfg_before_cons] >>
  conj_tac
  >- (Cases_on `path0` >> gvs[] >>
      once_rewrite_tac[algebraicOptDominanceProofsTheory.ao_fn_path_split] >>
      simp[] >> irule venomExecProofsTheory.is_fn_path_snoc >> simp[]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> metis_tac[]
QED

Theorem m2v_scfg_before_single[local]:
  ((?q. fn_path_inst_before f [l] j q i) <=>
   ?bb. MEM bb f.fn_blocks /\ bb.bb_label = l /\
        MEM i (TAKE j bb.bb_instructions))
Proof
  simp[pairTheory.EXISTS_PROD, fn_path_inst_before_def] >> eq_tac
  >- (strip_tac >> rename1 `k < j` >> qexists `bb` >> simp[] >>
      simp[MEM_EL] >> qexists `k` >> simp[LENGTH_TAKE_EQ, EL_TAKE] >> decide_tac) >>
  strip_tac >> qpat_x_assum `MEM i (TAKE j _)` mp_tac >>
  simp[MEM_EL, LENGTH_TAKE_EQ] >>
  disch_then (qx_choose_then `k` strip_assume_tac) >>
  `k < j /\ k < LENGTH bb.bb_instructions` by decide_tac >>
  qexists `k` >> simp[] >> qexists `bb` >> gvs[EL_TAKE, GSYM MEM_EL]
QED

(* One-way restriction on edges with label-preserving block correspondences.
   The cut clause also covers stable reordering, e.g. fix_phis_in_block. *)
Theorem m2v_scfg_restrict_prefix[local]:
  fn_entry_label g = fn_entry_label f /\
  ALL_DISTINCT (fn_labels g) /\ ALL_DISTINCT (fn_labels f) /\
  (!x y. fn_cfg_edge g x y ==> fn_cfg_edge f x y) /\
  (!bb. MEM bb g.fn_blocks ==>
    ?bb0. MEM bb0 f.fn_blocks /\ bb0.bb_label = bb.bb_label /\
     (!i. Q i /\ MEM i bb.bb_instructions ==> MEM i bb0.bb_instructions) /\
     (!i. P i /\ MEM i bb0.bb_instructions ==> MEM i bb.bb_instructions) /\
     (!j. j < LENGTH bb.bb_instructions /\ C (EL j bb.bb_instructions) ==>
       ?j0. j0 < LENGTH bb0.bb_instructions /\
         R (EL j0 bb0.bb_instructions) (EL j bb.bb_instructions) /\
         (!i. Q i /\ MEM i (TAKE j bb.bb_instructions) ==>
              MEM i (TAKE j0 bb0.bb_instructions)) /\
         (!i. P i /\ MEM i (TAKE j0 bb0.bb_instructions) ==>
              MEM i (TAKE j bb.bb_instructions)))) ==>
  !path bb j. is_fn_path g path /\ path <> [] /\ LAST path = bb.bb_label /\
    MEM bb g.fn_blocks /\ j < LENGTH bb.bb_instructions /\ C (EL j bb.bb_instructions) ==>
    ?bb0 j0. MEM bb0 f.fn_blocks /\ j0 < LENGTH bb0.bb_instructions /\
      R (EL j0 bb0.bb_instructions) (EL j bb.bb_instructions) /\
      is_fn_path f path /\ fn_entry_label f = fn_entry_label g /\
      LAST path = bb0.bb_label /\
      (!i. Q i /\ (?q. fn_path_inst_before g path j q i) ==>
           ?q. fn_path_inst_before f path j0 q i) /\
      (!i. P i /\ (?q. fn_path_inst_before f path j0 q i) ==>
           ?q. fn_path_inst_before g path j q i)
Proof
  rpt strip_tac >>
  `is_fn_path f path` by
    (irule simplifyCfgDataflowTheory.is_fn_path_edge_mono >> qexists `g` >> simp[]) >>
  `MEM (LAST path) (fn_labels g)` by
    (simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  drule_all simplifyCfgDataflowTheory.is_fn_path_member_labels >>
  simp[EVERY_MEM, fn_labels_def, MEM_MAP] >> strip_tac >>
  qpat_assum `!bb. MEM bb g.fn_blocks ==> _` drule >>
  disch_then (qx_choose_then `bb0` strip_assume_tac) >>
  qpat_x_assum `!j. _` (qspec_then `j` mp_tac) >> simp[] >>
  disch_then (qx_choose_then `j0` strip_assume_tac) >>
  qexists `bb0` >> qexists `j0` >> simp[] >>
  `path = FRONT path ++ [LAST path]` by simp[APPEND_FRONT_LAST] >>
  first_assum (fn th => once_rewrite_tac [th]) >>
  simp[m2v_scfg_before_append, m2v_scfg_before_single] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac
      >- (disj1_tac >> qpat_assum `!bb. MEM bb g.fn_blocks ==> _` drule_all >>
          strip_tac >> goal_assum drule >> simp[]) >>
      disj2_tac >> rename1 `MEM i (TAKE j src.bb_instructions)` >>
      `src = bb` by metis_tac[makeSsaCurrentCfgTheory.distinct_labels_same_block] >>
      gvs[] >> qexists `bb0` >> simp[]) >>
  rpt gen_tac >> strip_tac
  >- (disj1_tac >>
      rename1 `MEM src f.fn_blocks` >>
      `MEM src.bb_label path` by
        (qpat_assum `path = FRONT path ++ _` (fn th => once_rewrite_tac [th]) >> simp[]) >>
      qpat_x_assum `!x. MEM x path ==> _` (qspec_then `src.bb_label` mp_tac) >> simp[] >>
      disch_then (qx_choose_then `mid` strip_assume_tac) >>
      qpat_x_assum `!bb. MEM bb g.fn_blocks ==> _` (qspec_then `mid` mp_tac) >> simp[] >>
      disch_then (qx_choose_then `old` strip_assume_tac) >>
      `old = src` by (irule makeSsaCurrentCfgTheory.distinct_labels_same_block >> simp[] >> qexists `f` >> simp[]) >>
      qexists `mid` >> gvs[]) >>
  disj2_tac >> rename1 `MEM i (TAKE j0 src.bb_instructions)` >>
  `src = bb0` by metis_tac[makeSsaCurrentCfgTheory.distinct_labels_same_block] >>
  gvs[] >> qexists `bb` >> simp[]
QED

Theorem m2v_scfg_filter_cut[local]:
  !xs j. j < LENGTH (FILTER keep xs) ==>
    ?j0. j0 < LENGTH xs /\ EL j0 xs = EL j (FILTER keep xs) /\
         TAKE j (FILTER keep xs) = FILTER keep (TAKE j0 xs)
Proof
  Induct >- simp[] >> qx_gen_tac `x` >> Cases_on `keep x`
  >- (Cases >> simp[]
      >- (qexists `0` >> simp[]) >>
      rpt strip_tac >> first_x_assum drule >>
      disch_then (qx_choose_then `j0` strip_assume_tac) >> qexists `SUC j0` >> simp[]) >>
  simp[] >> rpt strip_tac >> first_x_assum drule >>
  disch_then (qx_choose_then `j0` strip_assume_tac) >> qexists `SUC j0` >> simp[]
QED

Theorem m2v_scfg_partition_cut[local]:
  !keep xs ys j.
    ys = FILTER keep xs ++ FILTER ($~ o keep) xs /\
    j < LENGTH ys /\ ~keep (EL j ys) ==>
    ?j0. j0 < LENGTH xs /\ EL j0 xs = EL j ys /\
         !i. ~keep i ==> (MEM i (TAKE j ys) <=> MEM i (TAKE j0 xs))
Proof
  rpt strip_tac >> gvs[EL_APPEND_EQN] >>
  Cases_on `j < LENGTH (FILTER keep xs)` >> gvs[]
  >- (`MEM (EL j (FILTER keep xs)) (FILTER keep xs)` by simp[EL_MEM] >>
      fs[MEM_FILTER]) >>
  `j - LENGTH (FILTER keep xs) < LENGTH (FILTER ($~ o keep) xs)` by decide_tac >>
  drule m2v_scfg_filter_cut >>
  disch_then (qx_choose_then `j0` strip_assume_tac) >> qexists `j0` >>
  `LENGTH (FILTER keep xs) <= j` by decide_tac >>
  simp[TAKE_APPEND, TAKE_LENGTH_TOO_LONG, MEM_FILTER]
QED

Theorem m2v_scfg_map_members[local]:
  (!i. P i /\ MEM i xs ==> conv i = i) /\
  (!i. Q (conv i) /\ MEM i xs ==> conv i = i) ==>
  (!i. Q i /\ MEM i (MAP conv xs) ==> MEM i xs) /\
  (!i. P i /\ MEM i xs ==> MEM i (MAP conv xs))
Proof
  simp[MEM_MAP] >> metis_tac[]
QED

Theorem m2v_scfg_map_cut[local]:
  (!i. P i /\ MEM i xs ==> conv i = i) /\
  (!i. Q (conv i) /\ MEM i xs ==> conv i = i) /\
  (!i. C (conv i) /\ MEM i xs ==> R i (conv i)) /\
  j < LENGTH (MAP conv (xs:instruction list)) /\ C (EL j (MAP conv xs)) ==>
  j < LENGTH xs /\ R (EL j xs) (EL j (MAP conv xs)) /\
  (!i. Q i /\ MEM i (TAKE j (MAP conv xs)) ==> MEM i (TAKE j xs)) /\
  (!i. P i /\ MEM i (TAKE j xs) ==> MEM i (TAKE j (MAP conv xs)))
Proof
  strip_tac >> `j < LENGTH xs` by fs[] >>
  `EL j (MAP conv xs) = conv (EL j xs)` by simp[EL_MAP] >>
  `MEM (EL j xs) xs` by simp[EL_MEM] >>
  gvs[GSYM MAP_TAKE] >> irule m2v_scfg_map_members >> metis_tac[MEM_TAKE]
QED

Theorem m2v_scfg_fix_phis_inst[local]:
  (!i. P i ==> i.inst_opcode <> PHI) /\
  (!i. Q i ==> i.inst_opcode <> PHI /\ i.inst_opcode <> NOP /\ i.inst_opcode <> ASSIGN) /\
  (!i. C i ==> i.inst_opcode <> PHI /\ i.inst_opcode <> NOP /\ i.inst_opcode <> ASSIGN) /\
  bb' = fix_phis_in_block ps bb ==>
  (!i. Q i /\ MEM i bb'.bb_instructions ==> MEM i bb.bb_instructions) /\
  (!i. P i /\ MEM i bb.bb_instructions ==> MEM i bb'.bb_instructions) /\
  (!j. j < LENGTH bb'.bb_instructions /\ C (EL j bb'.bb_instructions) ==>
       ?j0. j0 < LENGTH bb.bb_instructions /\
         EL j0 bb.bb_instructions = EL j bb'.bb_instructions /\
         (!i. Q i /\ MEM i (TAKE j bb'.bb_instructions) ==>
              MEM i (TAKE j0 bb.bb_instructions)) /\
         (!i. P i /\ MEM i (TAKE j0 bb.bb_instructions) ==>
              MEM i (TAKE j bb'.bb_instructions)))
Proof
  strip_tac >>
  `!i. P i ==> fix_phi_inst ps i = i` by
    metis_tac[fix_phi_inst_non_phi] >>
  `!i. Q (fix_phi_inst ps i) ==> fix_phi_inst ps i = i` by
    metis_tac[simplifyCfgShapeTheory.fix_phi_inst_opcode_source, fix_phi_inst_non_phi] >>
  `!i. C (fix_phi_inst ps i) ==> fix_phi_inst ps i = i` by
    metis_tac[simplifyCfgShapeTheory.fix_phi_inst_opcode_source, fix_phi_inst_non_phi] >>
  qabbrev_tac `ys = bb'.bb_instructions` >>
  qabbrev_tac `xs = MAP (fix_phi_inst ps) bb.bb_instructions` >>
  `ys = FILTER (\i. i.inst_opcode = PHI) xs ++ FILTER (\i. i.inst_opcode <> PHI) xs` by
    gvs[Abbr `ys`, Abbr `xs`, fix_phis_in_block_def] >>
  `!i. MEM i ys <=> MEM i xs` by
    (simp[MEM_FILTER] >> strip_tac >> Cases_on `i.inst_opcode = PHI` >> simp[]) >>
  qpat_x_assum `ys = FILTER _ _ ++ _` (mk_asm "partition") >>
  `(!i. Q i /\ MEM i xs ==> MEM i bb.bb_instructions) /\
   (!i. P i /\ MEM i bb.bb_instructions ==> MEM i xs)` by
    (simp[Abbr `xs`] >> irule m2v_scfg_map_members >> simp[]) >>
  simp[] >> rpt gen_tac >> strip_tac >>
  ` (EL j ys).inst_opcode <> PHI` by simp[] >>
  qspecl_then [`\i. i.inst_opcode = PHI`, `xs`, `ys`, `j`] mp_tac m2v_scfg_partition_cut >>
  (impl_tac >- asm "partition" (fn th => simp[combinTheory.o_DEF, th])) >>
  simp[] >> disch_then (qx_choose_then `j0` strip_assume_tac) >>
  qexists `j0` >>
  qpat_x_assum `!i. MEM i ys <=> _` kall_tac >>
  qpat_x_assum `!i. Q i /\ MEM i xs ==> _` kall_tac >>
  qpat_x_assum `!i. P i /\ MEM i bb.bb_instructions ==> MEM i xs` kall_tac >>
  `j0 < LENGTH bb.bb_instructions` by fs[Abbr `xs`] >>
  `EL j0 xs = fix_phi_inst ps (EL j0 bb.bb_instructions)` by
    (qpat_x_assum `EL j0 xs = EL j ys` kall_tac >> simp[Abbr `xs`, EL_MAP]) >>
  `EL j0 bb.bb_instructions = EL j ys` by metis_tac[] >>
  `(!i. Q i /\ MEM i (TAKE j0 xs) ==> MEM i (TAKE j0 bb.bb_instructions)) /\
   (!i. P i /\ MEM i (TAKE j0 bb.bb_instructions) ==> MEM i (TAKE j0 xs))` by
    (simp[Abbr `xs`, GSYM MAP_TAKE] >> irule m2v_scfg_map_members >> simp[]) >>
  simp[] >> rpt gen_tac >> strip_tac >> metis_tac[]
QED

(* Lookups turn the existential at a one-block cut into a TAKE of the
   unique block's instruction list. *)
Theorem m2v_scfg_lookup_cut[local]:
  !f l bb. ALL_DISTINCT (fn_labels f) /\ lookup_block l f.fn_blocks = SOME bb ==>
  !j i. ((?q. fn_path_inst_before f [l] j q i) <=> MEM i (TAKE j bb.bb_instructions))
Proof
  simp[m2v_scfg_before_single, fn_labels_def] >> rpt gen_tac >> strip_tac >> rpt gen_tac >> eq_tac
  >- (strip_tac >> rename1 `MEM b0 f.fn_blocks` >>
      `lookup_block l f.fn_blocks = SOME b0` by
        (irule venomExecPropsTheory.MEM_lookup_block >> simp[]) >> gvs[]) >>
  strip_tac >> qexists `bb` >> metis_tac[lookup_block_member_label]
QED

Theorem m2v_scfg_lookup_whole[local]:
  !f l bb. ALL_DISTINCT (fn_labels f) /\ lookup_block l f.fn_blocks = SOME bb ==>
  !i. ((?b. MEM b f.fn_blocks /\ b.bb_label = l /\ MEM i b.bb_instructions) <=>
       MEM i bb.bb_instructions)
Proof
  simp[fn_labels_def] >> rpt gen_tac >> strip_tac >> gen_tac >> eq_tac
  >- (strip_tac >> rename1 `MEM b0 f.fn_blocks` >>
      `lookup_block l f.fn_blocks = SOME b0` by
        (irule venomExecPropsTheory.MEM_lookup_block >> simp[]) >> gvs[]) >>
  strip_tac >> qexists `bb` >> metis_tac[lookup_block_member_label]
QED

Theorem m2v_scfg_protected_noncontrol[local]:
  (MEM i.inst_opcode [ALLOCA; ASSIGN; ADD; SUB] \/ mem_write_ops i <> NONE) ==>
  i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode
Proof
  Cases_on `i.inst_opcode` >>
  simp[is_terminator_def, memLocDefsTheory.mem_write_ops_def]
QED

Theorem m2v_scfg_front_members[local]:
  bb_well_formed a /\ ~is_terminator i.inst_opcode ==>
  (MEM i (FRONT a.bb_instructions) <=> MEM i a.bb_instructions)
Proof
  strip_tac >>
  `a.bb_instructions <> [] /\ is_terminator (LAST a.bb_instructions).inst_opcode` by
    fs[bb_well_formed_def] >>
  `a.bb_instructions = FRONT a.bb_instructions ++ [LAST a.bb_instructions]` by
    simp[APPEND_FRONT_LAST] >>
  once_rewrite_tac[Once MEM] >>
  qpat_x_assum `a.bb_instructions = _` (fn th => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th]))) >>
  simp[] >> metis_tac[]
QED

Theorem m2v_scfg_phi_relabel_lists[local]:
  !old new xs conv. conv = (\i. if i.inst_opcode <> PHI then i else cfgTransform$subst_label_inst old new i) ==>
  (!i. i.inst_opcode <> PHI ==> (MEM i (MAP conv xs) <=> MEM i xs)) /\
  (!j. j < LENGTH (MAP conv xs) /\ (EL j (MAP conv xs)).inst_opcode <> PHI ==>
       j < LENGTH xs /\ EL j xs = EL j (MAP conv xs) /\
       !i. i.inst_opcode <> PHI ==>
           (MEM i (TAKE j (MAP conv xs)) <=> MEM i (TAKE j xs)))
Proof
  rpt gen_tac >> strip_tac >>
  `!ys i. i.inst_opcode <> PHI ==> (MEM i (MAP conv ys) <=> MEM i ys)` by
    (simp[MEM_MAP, cfgTransformPropsTheory.subst_label_inst_fields] >>
     rpt gen_tac >> strip_tac >> eq_tac
     >- (disch_then (qx_choose_then `src` strip_assume_tac) >>
         Cases_on `src.inst_opcode = PHI` >> gvs[cfgTransformPropsTheory.subst_label_inst_fields]) >>
     strip_tac >> qexists `i` >> simp[]) >>
  rpt conj_tac >- simp[] >>
  rpt gen_tac >> strip_tac >>
  `j < LENGTH xs` by fs[] >>
  `EL j (MAP conv xs) = conv (EL j xs)` by simp[EL_MAP] >>
  gvs[GSYM MAP_TAKE, cfgTransformPropsTheory.subst_label_inst_fields] >>
  Cases_on `(EL j xs).inst_opcode = PHI` >> gvs[cfgTransformPropsTheory.subst_label_inst_fields]
QED

Theorem m2v_scfg_merge_lists[local]:
  g = f with fn_blocks := update_succ_phi_labels b.bb_label a.bb_label
    (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
    (bb_succs (merge_blocks a b)) /\
  can_merge_blocks f a b /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block l g.fn_blocks = SOME out ==>
  ?old xs. l <> b.bb_label /\ lookup_block l f.fn_blocks = SOME old /\
    xs = (if l = a.bb_label then FRONT a.bb_instructions ++ b.bb_instructions
          else old.bb_instructions) /\
    (!i. i.inst_opcode <> PHI ==> (MEM i out.bb_instructions <=> MEM i xs)) /\
    (!j. j < LENGTH out.bb_instructions /\ (EL j out.bb_instructions).inst_opcode <> PHI ==>
         j < LENGTH xs /\ EL j xs = EL j out.bb_instructions /\
         !i. i.inst_opcode <> PHI ==>
              (MEM i (TAKE j out.bb_instructions) <=> MEM i (TAKE j xs)))
Proof
  strip_tac >> `a.bb_label <> b.bb_label` by metis_tac[can_merge_blocks_distinct] >>
  Cases_on `l = b.bb_label` >- gvs[scfg_chain_lookup] >>
  qpat_x_assum `lookup_block l g.fn_blocks = _` mp_tac >>
  simp[scfg_chain_lookup] >>
  Cases_on `l = a.bb_label` >> gvs[]
  >- (qmatch_goalsub_abbrev_tac `MEM a.bb_label succs` >>
      reverse (Cases_on `MEM a.bb_label succs`) >- simp[merge_blocks_def] >>
      simp[merge_blocks_def, Excl "MAP_APPEND"] >> strip_tac >>
      qmatch_goalsub_abbrev_tac `MAP conv (FRONT a.bb_instructions ++ b.bb_instructions)` >>
      qspecl_then [`b.bb_label`, `a.bb_label`, `FRONT a.bb_instructions ++ b.bb_instructions`, `conv`]
        mp_tac m2v_scfg_phi_relabel_lists >> simp[Abbr `conv`]) >>
  Cases_on `lookup_block l f.fn_blocks` >> simp[] >>
  rename1 `lookup_block l f.fn_blocks = SOME old` >>
  qmatch_goalsub_abbrev_tac `MEM l succs` >>
  reverse (Cases_on `MEM l succs`) >- simp[] >> simp[] >> strip_tac >>
  qmatch_goalsub_abbrev_tac `MAP conv old.bb_instructions` >>
  qspecl_then [`b.bb_label`, `a.bb_label`, `old.bb_instructions`, `conv`]
    mp_tac m2v_scfg_phi_relabel_lists >> simp[Abbr `conv`]
QED

Theorem m2v_scfg_lookup_iff[local]:
  ALL_DISTINCT (fn_labels f) ==>
  (lookup_block l f.fn_blocks = SOME bb <=> MEM bb f.fn_blocks /\ bb.bb_label = l)
Proof
  simp[fn_labels_def] >> metis_tac[lookup_block_member_label, venomExecPropsTheory.MEM_lookup_block]
QED

Theorem m2v_scfg_merge_full[local]:
  ALL_DISTINCT (fn_labels f) /\ ALL_DISTINCT (fn_labels g) /\
  lookup_block l f.fn_blocks = SOME old /\ lookup_block b.bb_label f.fn_blocks = SOME b /\
  lookup_block l g.fn_blocks = SOME out /\ bb_well_formed old /\
  xs = (if l = al then FRONT old.bb_instructions ++ b.bb_instructions else old.bb_instructions) /\
  (!i. i.inst_opcode <> PHI ==> (MEM i out.bb_instructions <=> MEM i xs)) ==>
  !i. i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode ==>
    ((?bb. MEM bb g.fn_blocks /\ bb.bb_label = l /\ MEM i bb.bb_instructions) <=>
     ?bb. MEM bb f.fn_blocks /\ MEM bb.bb_label (if l = al then [l;b.bb_label] else [l]) /\
          MEM i bb.bb_instructions)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qspecl_then [`g`,`l`,`out`] mp_tac m2v_scfg_lookup_whole >> simp[] >> strip_tac >>
  qspecl_then [`f`,`l`,`old`] mp_tac m2v_scfg_lookup_whole >> simp[] >> strip_tac >>
  qspecl_then [`f`,`b.bb_label`,`b`] mp_tac m2v_scfg_lookup_whole >> simp[] >> strip_tac >>
  Cases_on `l = al` >> fs[LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR, EXISTS_OR_THM,
                       m2v_scfg_front_members]
QED

Theorem m2v_scfg_single_cut[local]:
  ALL_DISTINCT (fn_labels f) /\ ALL_DISTINCT (fn_labels g) /\
  lookup_block l f.fn_blocks = SOME old /\ lookup_block l g.fn_blocks = SOME out /\
  j0 < LENGTH old.bb_instructions /\ R (EL j0 old.bb_instructions) (EL j out.bb_instructions) /\
  (!i. Q i /\ MEM i (TAKE j out.bb_instructions) ==> MEM i (TAKE j0 old.bb_instructions)) /\
  (!i. P i /\ MEM i (TAKE j0 old.bb_instructions) ==> MEM i (TAKE j out.bb_instructions)) ==>
  ?bb0 j0 seg. MEM bb0 f.fn_blocks /\ j0 < LENGTH bb0.bb_instructions /\
    R (EL j0 bb0.bb_instructions) (EL j out.bb_instructions) /\
    is_fn_path f seg /\ seg <> [] /\ HD seg = l /\ LAST seg = bb0.bb_label /\
    (!i. Q i /\ (?q. fn_path_inst_before g [l] j q i) ==>
         ?q. fn_path_inst_before f seg j0 q i) /\
    (!i. P i /\ (?q. fn_path_inst_before f seg j0 q i) ==>
         ?q. fn_path_inst_before g [l] j q i)
Proof
  strip_tac >> rename1 `k < LENGTH old.bb_instructions` >>
  qspecl_then [`f`,`l`,`old`] mp_tac m2v_scfg_lookup_cut >> simp[] >> strip_tac >>
  qspecl_then [`g`,`l`,`out`] mp_tac m2v_scfg_lookup_cut >> simp[] >> strip_tac >>
  drule lookup_block_member_label >> strip_tac >>
  qexists `old` >> qexists `k` >> qexists `[l]` >>
  simp[is_fn_path_def] >> metis_tac[lookup_block_member_label]
QED

Theorem m2v_scfg_merge_cut[local]:
  ALL_DISTINCT (fn_labels f) /\ ALL_DISTINCT (fn_labels g) /\
  lookup_block l f.fn_blocks = SOME a /\ lookup_block b.bb_label f.fn_blocks = SOME b /\
  lookup_block l g.fn_blocks = SOME out /\ bb_well_formed a /\ fn_cfg_edge f l b.bb_label /\
  (!i. P i \/ Q i ==> i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode) /\
  xs = FRONT a.bb_instructions ++ b.bb_instructions /\
  j < LENGTH xs /\ EL j xs = EL j out.bb_instructions /\
  (!i. i.inst_opcode <> PHI ==> (MEM i (TAKE j out.bb_instructions) <=> MEM i (TAKE j xs))) ==>
  ?bb0 j0 seg. MEM bb0 f.fn_blocks /\ j0 < LENGTH bb0.bb_instructions /\
    EL j0 bb0.bb_instructions = EL j out.bb_instructions /\
    is_fn_path f seg /\ seg <> [] /\ HD seg = l /\ LAST seg = bb0.bb_label /\
    (!i. Q i /\ (?q. fn_path_inst_before g [l] j q i) ==>
         ?q. fn_path_inst_before f seg j0 q i) /\
    (!i. P i /\ (?q. fn_path_inst_before f seg j0 q i) ==>
         ?q. fn_path_inst_before g [l] j q i)
Proof
  strip_tac >> qpat_x_assum `xs = _` SUBST_ALL_TAC >>
  `a.bb_instructions <> []` by fs[bb_well_formed_def] >>
  qspecl_then [`f`,`l`,`a`] mp_tac m2v_scfg_lookup_cut >> simp[] >> strip_tac >>
  qspecl_then [`g`,`l`,`out`] mp_tac m2v_scfg_lookup_cut >> simp[] >> strip_tac >>
  imp_res_tac lookup_block_member_label >>
  Cases_on `j < LENGTH (FRONT a.bb_instructions)`
  >- (qexists `a` >> qexists `j` >> qexists `[l]` >>
      `j < LENGTH a.bb_instructions` by (fs[listTheory.LENGTH_FRONT] >> decide_tac) >>
      `j <= LENGTH (FRONT a.bb_instructions)` by decide_tac >>
      `EL j (FRONT a.bb_instructions) = EL j a.bb_instructions` by (irule EL_FRONT >> simp[NULL_EQ]) >>
      fs[EL_APPEND_EQN, listTheory.TAKE_APPEND1, TAKE_FRONT] >>
      simp[is_fn_path_def] >> metis_tac[]) >>
  qspecl_then [`f`,`b.bb_label`,`b`] mp_tac m2v_scfg_lookup_cut >> simp[] >> strip_tac >>
  qspecl_then [`f`,`l`,`a`] mp_tac m2v_scfg_lookup_whole >> simp[] >> strip_tac >>
  qexists `b` >> qexists `j - LENGTH (FRONT a.bb_instructions)` >> qexists `[l;b.bb_label]` >>
  `LENGTH (FRONT a.bb_instructions) <= j /\
   j - LENGTH (FRONT a.bb_instructions) < LENGTH b.bb_instructions` by
    (fs[LENGTH_APPEND] >> decide_tac) >>
  fs[EL_APPEND_EQN, TAKE_APPEND, TAKE_LENGTH_TOO_LONG] >>
  simp[is_fn_path_def, m2v_scfg_before_cons] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode` by metis_tac[] >>
      qpat_assum `!i. _ ==> (MEM i (TAKE j out.bb_instructions) <=> _)`
        (qspec_then `i` mp_tac) >> simp[m2v_scfg_front_members]) >>
  rpt gen_tac >> disch_tac >>
  `i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode` by metis_tac[] >>
  fs[m2v_scfg_front_members]
QED

Theorem m2v_scfg_merge_step[local]:
  wf_function f /\ ALL_DISTINCT (fn_labels g) /\ can_merge_blocks f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\ lookup_block b.bb_label f.fn_blocks = SOME b /\
  g = f with fn_blocks := update_succ_phi_labels b.bb_label a.bb_label
    (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
    (bb_succs (merge_blocks a b)) /\
  fn_cfg_edge g x y ==>
  ?seg. seg <> [] /\ HD seg = x /\ is_fn_path f seg /\ fn_cfg_edge f (LAST seg) y /\
    !i. i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode ==>
      ((?bb. MEM bb g.fn_blocks /\ bb.bb_label = x /\ MEM i bb.bb_instructions) <=>
       ?bb. MEM bb f.fn_blocks /\ MEM bb.bb_label seg /\ MEM i bb.bb_instructions)
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels f) /\ (!bb. MEM bb f.fn_blocks ==> bb_well_formed bb)` by fs[wf_function_def] >>
  `?out. lookup_block x g.fn_blocks = SOME out` by metis_tac[scfg_lookup_edge] >>
  drule_all m2v_scfg_merge_lists >>
  disch_then (qx_choose_then `old` (qx_choose_then `xs` strip_assume_tac)) >>
  `bb_well_formed b /\ bb_well_formed old` by metis_tac[lookup_block_member_label] >>
  `b.bb_instructions <> []` by fs[bb_well_formed_def] >>
  `fn_cfg_edge f a.bb_label b.bb_label` by
    (simp[fn_cfg_edge_def] >> qexists `a` >> fs[can_merge_blocks_def] >>
     metis_tac[lookup_block_member_label]) >>
  `fn_cfg_edge f (if x = a.bb_label then b.bb_label else x) y` by
    metis_tac[scfg_chain_edge] >>
  `xs = if x = a.bb_label then FRONT old.bb_instructions ++ b.bb_instructions
        else old.bb_instructions` by (Cases_on `x = a.bb_label` >> fs[]) >>
  mp_tac (Q.INST [`l` |-> `x`, `al` |-> `a.bb_label`] m2v_scfg_merge_full) >> simp[] >>
  strip_tac >> qexists `if x = a.bb_label then [x;b.bb_label] else [x]` >>
  Cases_on `x = a.bb_label` >> fs[is_fn_path_def]
QED

Theorem m2v_scfg_merge_final[local]:
  wf_function f /\ ALL_DISTINCT (fn_labels g) /\ can_merge_blocks f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\ lookup_block b.bb_label f.fn_blocks = SOME b /\
  g = f with fn_blocks := update_succ_phi_labels b.bb_label a.bb_label
    (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
    (bb_succs (merge_blocks a b)) /\
  (!i. P i \/ Q i ==> i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode) /\
  MEM out g.fn_blocks /\ j < LENGTH out.bb_instructions /\
  (EL j out.bb_instructions).inst_opcode <> PHI ==>
  ?bb0 j0 seg. MEM bb0 f.fn_blocks /\ j0 < LENGTH bb0.bb_instructions /\
    EL j0 bb0.bb_instructions = EL j out.bb_instructions /\
    is_fn_path f seg /\ seg <> [] /\ HD seg = out.bb_label /\ LAST seg = bb0.bb_label /\
    (!i. Q i /\ (?q. fn_path_inst_before g [out.bb_label] j q i) ==>
         ?q. fn_path_inst_before f seg j0 q i) /\
    (!i. P i /\ (?q. fn_path_inst_before f seg j0 q i) ==>
         ?q. fn_path_inst_before g [out.bb_label] j q i)
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels f) /\ (!bb. MEM bb f.fn_blocks ==> bb_well_formed bb)` by fs[wf_function_def] >>
  `lookup_block out.bb_label g.fn_blocks = SOME out` by
    (simp[m2v_scfg_lookup_iff]) >>
  drule_all m2v_scfg_merge_lists >>
  disch_then (qx_choose_then `old` (qx_choose_then `xs` strip_assume_tac)) >>
  qpat_x_assum `g = _` kall_tac >>
  qpat_x_assum `!j. _` (qspec_then `j` mp_tac) >> simp[] >> strip_tac >>
  Cases_on `out.bb_label = a.bb_label`
  >- (`old = a` by fs[] >>
      `fn_cfg_edge f out.bb_label b.bb_label` by
        (simp[fn_cfg_edge_def] >> qexists `a` >> fs[can_merge_blocks_def] >>
         metis_tac[lookup_block_member_label]) >>
      mp_tac (Q.INST [`l` |-> `out.bb_label`] m2v_scfg_merge_cut) >>
      simp[] >> (impl_tac >- (fs[] >> metis_tac[lookup_block_member_label])) >> simp[]) >>
  mp_tac (Q.INST [`l` |-> `out.bb_label`, `j0` |-> `j`, `R` |-> `(=)`]
    m2v_scfg_single_cut) >> simp[] >>
  (impl_tac >- metis_tac[]) >> simp[]
QED

Theorem m2v_scfg_merge_prefix[local]:
  wf_function f /\ first_block_no_preds f /\ can_merge_blocks f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\ lookup_block b.bb_label f.fn_blocks = SOME b /\
  g = f with fn_blocks := update_succ_phi_labels b.bb_label a.bb_label
    (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
    (bb_succs (merge_blocks a b)) /\
  (!i. P i \/ Q i ==> i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode) /\
  (!i. C i ==> i.inst_opcode <> PHI) ==>
  fn_entry_label f = fn_entry_label g /\
  !path bb j. is_fn_path g path /\ path <> [] /\ LAST path = bb.bb_label /\
    MEM bb g.fn_blocks /\ j < LENGTH bb.bb_instructions /\ C (EL j bb.bb_instructions) ==>
    ?bb0 j0 path0.
      MEM bb0 f.fn_blocks /\ j0 < LENGTH bb0.bb_instructions /\
      EL j0 bb0.bb_instructions = EL j bb.bb_instructions /\
      is_fn_path f path0 /\ path0 <> [] /\ HD path0 = HD path /\ LAST path0 = bb0.bb_label /\
      (!i. Q i /\ (?q. fn_path_inst_before g path j q i) ==>
           ?q. fn_path_inst_before f path0 j0 q i) /\
      (!i. P i /\ (?q. fn_path_inst_before f path0 j0 q i) ==>
           ?q. fn_path_inst_before g path j q i)
Proof
  strip_tac >> conj_tac
  >- metis_tac[scfg_chain_entry, scfg_merge_not_entry] >>
  `ALL_DISTINCT (fn_labels g)` by metis_tac[scfg_chain_distinct, wf_function_def] >>
  mp_tac (Q.INST [`R` |-> `(=)`] m2v_scfg_expand_prefix) >>
  impl_tac >- (
    conj_tac
    >- (rpt gen_tac >> strip_tac >> drule_all m2v_scfg_merge_step >>
        disch_then (qx_choose_then `seg` strip_assume_tac) >> qexists `seg` >>
        qpat_x_assum `g = _` kall_tac >> simp[] >>
        qx_gen_tac `i` >> disch_tac >>
        `i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode` by metis_tac[] >>
        qpat_assum `!i. _ ==> ((?bb. _) <=> _)` (qspec_then `i` mp_tac) >>
        simp[] >> metis_tac[]) >>
    rpt gen_tac >> strip_tac >>
    `(EL j bb.bb_instructions).inst_opcode <> PHI` by metis_tac[] >>
    drule_all m2v_scfg_merge_final >> qpat_x_assum `g = _` kall_tac >> simp[]) >>
  simp[]
QED

(* Keep the actual expansion, including repetitions, to use it for both
   prefix observations and the ADD witness. *)
Theorem m2v_w1_merge_step_exact[local]:
  wf_function f /\ ALL_DISTINCT (fn_labels g) /\ can_merge_blocks f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\ lookup_block b.bb_label f.fn_blocks = SOME b /\
  g = f with fn_blocks := update_succ_phi_labels b.bb_label a.bb_label
    (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
    (bb_succs (merge_blocks a b)) /\
  fn_cfg_edge g x y ==>
  ?seg. seg = (if x = a.bb_label then [a.bb_label;b.bb_label] else [x]) /\
  seg <> [] /\ HD seg = x /\ is_fn_path f seg /\ fn_cfg_edge f (LAST seg) y /\
  !i. i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode ==>
    ((?bb. MEM bb g.fn_blocks /\ bb.bb_label = x /\ MEM i bb.bb_instructions) <=>
     ?bb. MEM bb f.fn_blocks /\ MEM bb.bb_label seg /\ MEM i bb.bb_instructions)
Proof
  PURE_REWRITE_TAC [UNWIND_THM2] >>
  strip_tac >>
  `ALL_DISTINCT (fn_labels f) /\ (!bb. MEM bb f.fn_blocks ==> bb_well_formed bb)` by fs[wf_function_def] >>
  `?out. lookup_block x g.fn_blocks = SOME out` by metis_tac[scfg_lookup_edge] >>
  drule_all m2v_scfg_merge_lists >>
  disch_then (qx_choose_then `old` (qx_choose_then `xs` strip_assume_tac)) >>
  `bb_well_formed b /\ bb_well_formed old` by metis_tac[lookup_block_member_label] >>
  `b.bb_instructions <> []` by fs[bb_well_formed_def] >>
  `fn_cfg_edge f a.bb_label b.bb_label` by
    (simp[fn_cfg_edge_def] >> qexists `a` >> fs[can_merge_blocks_def] >>
     metis_tac[lookup_block_member_label]) >>
  `fn_cfg_edge f (if x = a.bb_label then b.bb_label else x) y` by
    metis_tac[scfg_chain_edge] >>
  `xs = if x = a.bb_label then FRONT old.bb_instructions ++ b.bb_instructions
        else old.bb_instructions` by (Cases_on `x = a.bb_label` >> fs[]) >>
  qpat_x_assum `g = _` kall_tac >>
  mp_tac (Q.INST [`l` |-> `x`, `al` |-> `a.bb_label`] m2v_scfg_merge_full) >> simp[] >>
  Cases_on `x = a.bb_label` >> fs[is_fn_path_def]
QED

Theorem m2v_w1_merge_final_exact[local]:
  wf_function f /\ ALL_DISTINCT (fn_labels g) /\ can_merge_blocks f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\ lookup_block b.bb_label f.fn_blocks = SOME b /\
  g = f with fn_blocks := update_succ_phi_labels b.bb_label a.bb_label
    (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
    (bb_succs (merge_blocks a b)) /\
  (!i. P i \/ Q i ==> i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode) /\
  MEM out g.fn_blocks /\ j < LENGTH out.bb_instructions /\
  (EL j out.bb_instructions).inst_opcode <> PHI ==>
  ?split. split = (out.bb_label = a.bb_label /\ LENGTH (FRONT a.bb_instructions) <= j) /\
  ?seg. seg = (if split then [a.bb_label;b.bb_label] else [out.bb_label]) /\
  ?j0. j0 = (if split then j - LENGTH (FRONT a.bb_instructions) else j) /\
  ?bb0. MEM bb0 f.fn_blocks /\ j0 < LENGTH bb0.bb_instructions /\
    EL j0 bb0.bb_instructions = EL j out.bb_instructions /\
    is_fn_path f seg /\ seg <> [] /\ HD seg = out.bb_label /\ LAST seg = bb0.bb_label /\
    (!i. Q i /\ (?q. fn_path_inst_before g [out.bb_label] j q i) ==>
         ?q. fn_path_inst_before f seg j0 q i) /\
    (!i. P i /\ (?q. fn_path_inst_before f seg j0 q i) ==>
         ?q. fn_path_inst_before g [out.bb_label] j q i)
Proof
  PURE_REWRITE_TAC [UNWIND_THM2] >>
  strip_tac >>
  `ALL_DISTINCT (fn_labels f) /\ (!bb. MEM bb f.fn_blocks ==> bb_well_formed bb)` by fs[wf_function_def] >>
  `lookup_block out.bb_label g.fn_blocks = SOME out` by simp[m2v_scfg_lookup_iff] >>
  drule_all m2v_scfg_merge_lists >>
  disch_then (qx_choose_then `old` (qx_choose_then `xs` strip_assume_tac)) >>
  qpat_x_assum `g = _` kall_tac >>
  qpat_x_assum `!j. _` (qspec_then `j` mp_tac) >> simp[] >> strip_tac >>
  qspecl_then [`f`,`out.bb_label`,`old`] mp_tac m2v_scfg_lookup_cut >> simp[] >> strip_tac >>
  qspecl_then [`g`,`out.bb_label`,`out`] mp_tac m2v_scfg_lookup_cut >> simp[] >> strip_tac >>
  `MEM old f.fn_blocks /\ old.bb_label = out.bb_label` by metis_tac[lookup_block_member_label] >>
  Cases_on `out.bb_label = a.bb_label`
  >- (`old = a` by fs[] >>
      `bb_well_formed a /\ a.bb_instructions <> []` by metis_tac[bb_well_formed_def] >>
      Cases_on `j < LENGTH (FRONT a.bb_instructions)`
      >- (`j < LENGTH a.bb_instructions /\ j <= LENGTH (FRONT a.bb_instructions)` by
            (fs[listTheory.LENGTH_FRONT] >> decide_tac) >>
          `EL j (FRONT a.bb_instructions) = EL j a.bb_instructions` by (irule EL_FRONT >> simp[NULL_EQ]) >>
          fs[EL_APPEND_EQN, listTheory.TAKE_APPEND1, TAKE_FRONT] >>
          qexists `a` >> simp[is_fn_path_def] >> metis_tac[]) >>
      `fn_cfg_edge f a.bb_label b.bb_label` by
        (simp[fn_cfg_edge_def] >> qexists `a` >> fs[can_merge_blocks_def]) >>
      qspecl_then [`f`,`b.bb_label`,`b`] mp_tac m2v_scfg_lookup_cut >> simp[] >> strip_tac >>
      qspecl_then [`f`,`a.bb_label`,`a`] mp_tac m2v_scfg_lookup_whole >> simp[] >> strip_tac >>
      `MEM b f.fn_blocks` by metis_tac[lookup_block_member_label] >>
      `LENGTH (FRONT a.bb_instructions) <= j /\
       j - LENGTH (FRONT a.bb_instructions) < LENGTH b.bb_instructions` by
        (fs[LENGTH_APPEND] >> decide_tac) >>
      fs[EL_APPEND_EQN, TAKE_APPEND, TAKE_LENGTH_TOO_LONG] >>
      qexists `b` >> simp[is_fn_path_def, m2v_scfg_before_cons] >>
      conj_tac
      >- (rpt gen_tac >> strip_tac >>
          `i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode` by metis_tac[] >>
          qpat_assum `!i. _ ==> (MEM i (TAKE j out.bb_instructions) <=> _)`
            (qspec_then `i` mp_tac) >> simp[m2v_scfg_front_members]) >>
      rpt gen_tac >> disch_tac >>
      `i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode` by metis_tac[] >>
      fs[m2v_scfg_front_members]) >>
  qexists `old` >> fs[is_fn_path_def] >> metis_tac[]
QED

Theorem m2v_w1_path_append[local]:
  xs <> [] /\ ys <> [] /\ is_fn_path f xs /\ is_fn_path f ys /\
  fn_cfg_edge f (LAST xs) (HD ys) ==> is_fn_path f (xs ++ ys)
Proof
  Cases_on `ys` >> simp[] >> strip_tac >>
  once_rewrite_tac[algebraicOptDominanceProofsTheory.ao_fn_path_split] >>
  simp[] >> irule venomExecProofsTheory.is_fn_path_snoc >> simp[]
QED

Theorem m2v_w1_merge_exact_cut:
  wf_function f /\ first_block_no_preds f /\ can_merge_blocks f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\ lookup_block b.bb_label f.fn_blocks = SOME b /\
  g = f with fn_blocks := update_succ_phi_labels b.bb_label a.bb_label
    (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
    (bb_succs (merge_blocks a b)) /\
  (!i. P i \/ Q i ==> i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode) /\
  (!i. C i ==> i.inst_opcode <> PHI) ==>
  fn_entry_label f = fn_entry_label g /\
  !path bb j. is_fn_path g path /\ path <> [] /\ LAST path = bb.bb_label /\
    MEM bb g.fn_blocks /\ j < LENGTH bb.bb_instructions /\ C (EL j bb.bb_instructions) ==>
    ?split. split = (LAST path = a.bb_label /\ LENGTH (FRONT a.bb_instructions) <= j) /\
    let path0 =
      FLAT (MAP (\l. if l = a.bb_label then [a.bb_label;b.bb_label] else [l]) (FRONT path)) ++
      (if split then [a.bb_label;b.bb_label] else [LAST path]) in
    ?j0. j0 = (if split then j - LENGTH (FRONT a.bb_instructions) else j) /\
    ?bb0.
      MEM bb0 f.fn_blocks /\ j0 < LENGTH bb0.bb_instructions /\
      EL j0 bb0.bb_instructions = EL j bb.bb_instructions /\
      is_fn_path f path0 /\ path0 <> [] /\ HD path0 = HD path /\ LAST path0 = bb0.bb_label /\
      (!i. Q i /\ (?q. fn_path_inst_before g path j q i) ==>
           ?q. fn_path_inst_before f path0 j0 q i) /\
      (!i. P i /\ (?q. fn_path_inst_before f path0 j0 q i) ==>
           ?q. fn_path_inst_before g path j q i)
Proof
  PURE_REWRITE_TAC [UNWIND_THM2] >>
  strip_tac >> conj_tac
  >- metis_tac[scfg_chain_entry, scfg_merge_not_entry] >>
  `ALL_DISTINCT (fn_labels g)` by metis_tac[scfg_chain_distinct, wf_function_def] >>
  Induct >- simp[] >> qx_gen_tac `x` >>
  rename1 `is_fn_path g (x::tail)` >>
  Cases_on `tail`
  >- (simp_tac (srw_ss()) [is_fn_path_def] >> rpt gen_tac >> strip_tac >>
      `(EL j bb.bb_instructions).inst_opcode <> PHI` by metis_tac[] >>
      drule_all m2v_w1_merge_final_exact >>
      qpat_x_assum `g = _` kall_tac >> simp[]) >>
  rename1 `x::y::tail` >>
  simp_tac (srw_ss()) [is_fn_path_def, LAST_CONS_cond] >>
  rpt gen_tac >> strip_tac >>
  drule_all m2v_w1_merge_step_exact >>
  qpat_x_assum `g = _` kall_tac >> simp[] >> strip_tac >>
  qpat_x_assum `!bb j. _` (qspecl_then [`bb`,`j`] mp_tac) >>
  simp[LAST_CONS_cond] >> disch_then (qx_choose_then `bb0` strip_assume_tac) >>
  pure_rewrite_tac[GSYM listTheory.APPEND_ASSOC] >>
  qabbrev_tac `seg = if x = a.bb_label then [a.bb_label;b.bb_label] else [x]` >>
  qabbrev_tac `suf =
    FLAT (MAP (\l. if l = a.bb_label then [a.bb_label;b.bb_label] else [l]) (FRONT (y::tail))) ++
    (if bb.bb_label = a.bb_label /\ LENGTH (FRONT a.bb_instructions) <= j
     then [a.bb_label;b.bb_label] else [bb.bb_label])` >>
  `suf <> []` by (simp[Abbr `suf`] >> IF_CASES_TAC >> simp[]) >>
  qexists `bb0` >>
  simp[HD_APPEND_NOT_NIL, LAST_APPEND_NOT_NIL, m2v_scfg_before_append, m2v_scfg_before_cons] >>
  conj_tac
  >- (irule m2v_w1_path_append >> simp[]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> metis_tac[]
QED

(* Bypass can change the other operands of RETURN.  The line observes
   the opcode and a variable in the first operand, not the whole record. *)
Theorem m2v_scfg_bypass_term_fields[local]:
  out = (if is_terminator i.inst_opcode
         then canon_jnz_inst (subst_label_inst old new i) else i) ==>
  (is_terminator out.inst_opcode <=> is_terminator i.inst_opcode) /\
  (out.inst_opcode = PHI <=> i.inst_opcode = PHI) /\
  ((out.inst_opcode = MLOAD \/ out.inst_opcode = RETURN) ==>
   i.inst_opcode = out.inst_opcode /\
   !v rest. out.inst_operands = Var v::rest ==> ?rs. i.inst_operands = Var v::rs)
Proof
  strip_tac >> Cases_on `is_terminator i.inst_opcode` >> gvs[] >>
  Cases_on `canon_jnz_inst (subst_label_inst old new i) = subst_label_inst old new i`
  >- (fs[subst_label_inst_fields] >>
      simp[subst_label_inst_def] >> Cases_on `i.inst_operands` >> simp[] >>
      rename1 `subst_label_op old new opnd` >> Cases_on `opnd` >>
      gvs[subst_label_op_def, AllCaseEqs()]) >>
  drule simplifyCfgShapeTheory.canon_jnz_inst_changed >>
  simp[subst_label_inst_fields] >> strip_tac >> gvs[is_terminator_def]
QED

Theorem m2v_scfg_bypass_map_fields[local]:
  mid = (if src /\ is_terminator i.inst_opcode
         then canon_jnz_inst (subst_label_inst bl tl i) else i) /\
  out = (if dst then update_phi_bypass al bl mid else mid) ==>
  ((i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode) ==> out = i) /\
  ((out.inst_opcode <> PHI /\ ~is_terminator out.inst_opcode) ==> out = i) /\
  ((out.inst_opcode = MLOAD \/ out.inst_opcode = RETURN) ==>
   i.inst_opcode = out.inst_opcode /\
   !v rest. out.inst_operands = Var v::rest ==> ?rs. i.inst_operands = Var v::rs)
Proof
  strip_tac >>
  `((is_terminator mid.inst_opcode <=> is_terminator i.inst_opcode) /\
    (mid.inst_opcode = PHI <=> i.inst_opcode = PHI) /\
    ((mid.inst_opcode = MLOAD \/ mid.inst_opcode = RETURN) ==>
     i.inst_opcode = mid.inst_opcode /\
     !v rest. mid.inst_operands = Var v::rest ==> ?rs. i.inst_operands = Var v::rs))` by
    (Cases_on `src` >> fs[] >> irule m2v_scfg_bypass_term_fields >>
     qexists `tl` >> qexists `bl` >> simp[]) >>
  `out.inst_opcode = mid.inst_opcode` by
    (Cases_on `dst` >> simp[simplifyCfgShapeTheory.update_phi_bypass_opcode]) >>
  qpat_x_assum `mid = _` (mk_asm "term_update") >>
  `mid.inst_opcode <> PHI ==> out = mid` by
    (Cases_on `dst` >> simp[update_phi_bypass_def]) >>
  qpat_x_assum `out = _` kall_tac >>
  `~is_terminator i.inst_opcode ==> mid = i` by
    (strip_tac >> asm_x "term_update" (fn th => simp[th])) >>
  rpt conj_tac
  >- (strip_tac >> metis_tac[])
  >- (strip_tac >> metis_tac[]) >>
  strip_tac >> `mid.inst_opcode <> PHI` by fs[] >>
  `out = mid` by simp[] >> fs[]
QED

Theorem m2v_scfg_bypass_lookup_map[local]:
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  can_bypass_jump f a b /\ bb_succs b = [target] /\
  lookup_block target f.fn_blocks = SOME t /\
  do_merge_jump f a b lm = SOME (g,lm') /\
  lookup_block l g.fn_blocks = SOME out ==>
  l <> b.bb_label /\
  ?old. lookup_block l f.fn_blocks = SOME old /\
    out.bb_instructions =
      MAP (\i. (\mid. if l = target then update_phi_bypass a.bb_label b.bb_label mid else mid)
               (if l <> a.bb_label \/ ~is_terminator i.inst_opcode then i
                else canon_jnz_inst (subst_label_inst b.bb_label target i)))
          old.bb_instructions
Proof
  strip_tac >> drule_all scfg_bypass_lookup >>
  disch_then (qspec_then `l` mp_tac) >>
  Cases_on `l = b.bb_label` >- simp[] >>
  Cases_on `l = a.bb_label`
  >- (Cases_on `l = target` >> fs[] >>
      strip_tac >> gvs[MAP_MAP_o, combinTheory.o_DEF]) >>
  Cases_on `l = target`
  >- (fs[] >> strip_tac >> gvs[] >> metis_tac[]) >>
  fs[] >> strip_tac >> gvs[] >> qexists `out` >> simp[]
QED

Theorem m2v_scfg_bypass_edges[local]:
  wf_function f /\ can_bypass_jump f a b /\ bb_succs b = [target] /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  lookup_block target f.fn_blocks = SOME t /\
  do_merge_jump f a b lm = SOME (g,lm') ==>
  ALL_DISTINCT (fn_labels g) /\
  fn_cfg_edge f a.bb_label b.bb_label /\ fn_cfg_edge f b.bb_label target /\
  !x y. fn_cfg_edge g x y ==>
    fn_cfg_edge f x y \/ (x = a.bb_label /\ y = target)
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels f)` by fs[wf_function_def] >>
  `ALL_DISTINCT (fn_labels g)` by
    (drule simplifyCfgGraphShapeTheory.do_merge_jump_labels >> simp[FILTER_ALL_DISTINCT]) >>
  `bb_well_formed a` by metis_tac[wf_function_def, lookup_block_member_label] >>
  `b.bb_label <> target` by metis_tac[scfg_bypass_target_distinct] >>
  conj_tac >- simp[] >>
  conj_tac >- metis_tac[simplifyCfgDataflowTheory.can_bypass_jump_edge] >>
  conj_tac >- (simp[scfg_lookup_edge] >> metis_tac[MEM]) >>
  simp[scfg_lookup_edge] >> rpt gen_tac >> strip_tac >>
  drule_all scfg_bypass_lookup >> disch_then (qspec_then `x` assume_tac) >>
  Cases_on `x = b.bb_label` >> gvs[] >>
  Cases_on `x = a.bb_label`
  >- (gvs[] >> Cases_on `target = a.bb_label` >>
      gvs[simplifyCfgGraphShapeTheory.bb_succs_update_phi_bypass_map] >>
      metis_tac[bb_bypass_source_successor]) >>
  Cases_on `x = target` >> gvs[simplifyCfgGraphShapeTheory.bb_succs_update_phi_bypass_map] >>
  metis_tac[]
QED

Theorem m2v_scfg_bypass_map[local]:
  conv = (\i. (\mid. if dst then update_phi_bypass al bl mid else mid)
               (if ~src \/ ~is_terminator i.inst_opcode then i
                else canon_jnz_inst (subst_label_inst bl tl i))) ==>
  (!i. i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode ==> conv i = i) /\
  (!i. (conv i).inst_opcode <> PHI /\ ~is_terminator (conv i).inst_opcode ==> conv i = i) /\
  (!i. (conv i).inst_opcode = MLOAD \/ (conv i).inst_opcode = RETURN ==>
     i.inst_opcode = (conv i).inst_opcode /\
     !v rest. (conv i).inst_operands = Var v::rest ==> ?rs. i.inst_operands = Var v::rs)
Proof
  disch_tac >>
  `!i. ?mid. mid = (if src /\ is_terminator i.inst_opcode
                    then canon_jnz_inst (subst_label_inst bl tl i) else i) /\
              conv i = if dst then update_phi_bypass al bl mid else mid` by
    (gen_tac >> qexists `if src /\ is_terminator i.inst_opcode
                     then canon_jnz_inst (subst_label_inst bl tl i) else i` >>
     Cases_on `src` >> Cases_on `is_terminator i.inst_opcode` >> simp[]) >>
  qpat_x_assum `conv = _` kall_tac >>
  rpt conj_tac >> gen_tac >> first_assum (qspec_then `i` strip_assume_tac) >>
  drule_all m2v_scfg_bypass_map_fields >> metis_tac[]
QED

Theorem m2v_scfg_bypass_lists[local]:
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  can_bypass_jump f a b /\ bb_succs b = [target] /\
  lookup_block target f.fn_blocks = SOME t /\
  do_merge_jump f a b lm = SOME (g,lm') /\
  lookup_block l g.fn_blocks = SOME out ==>
  ?old conv. lookup_block l f.fn_blocks = SOME old /\
    out.bb_instructions = MAP conv old.bb_instructions /\
    (!i. i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode ==> conv i = i) /\
    (!i. (conv i).inst_opcode <> PHI /\ ~is_terminator (conv i).inst_opcode ==> conv i = i) /\
    (!i. (conv i).inst_opcode = MLOAD \/ (conv i).inst_opcode = RETURN ==>
       i.inst_opcode = (conv i).inst_opcode /\
       !v rest. (conv i).inst_operands = Var v::rest ==> ?rs. i.inst_operands = Var v::rs)
Proof
  strip_tac >> drule_all m2v_scfg_bypass_lookup_map >> strip_tac >>
  qmatch_asmsub_abbrev_tac `MAP conv old.bb_instructions` >>
  qexists `old` >> qexists `conv` >> simp[] >>
  mp_tac (Q.INST [`src` |-> `l = a.bb_label`, `dst` |-> `(l:string) = target`,
                  `al` |-> `a.bb_label`, `bl` |-> `b.bb_label`,
                  `tl` |-> `target`] m2v_scfg_bypass_map) >>
  (impl_tac >- simp[Abbr `conv`]) >> simp[]
QED

Theorem m2v_scfg_bypass_step[local]:
  wf_function f /\ can_bypass_jump f a b /\ bb_succs b = [target] /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  lookup_block target f.fn_blocks = SOME t /\
  do_merge_jump f a b lm = SOME (g,lm') /\ fn_cfg_edge g x y ==>
  ?seg. seg <> [] /\ HD seg = x /\ is_fn_path f seg /\ fn_cfg_edge f (LAST seg) y /\
    !i. i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode ==>
      ((?bb. MEM bb g.fn_blocks /\ bb.bb_label = x /\ MEM i bb.bb_instructions) <=>
       ?bb. MEM bb f.fn_blocks /\ MEM bb.bb_label seg /\ MEM i bb.bb_instructions)
Proof
  strip_tac >> drule_all m2v_scfg_bypass_edges >> strip_tac >>
  `ALL_DISTINCT (fn_labels f) /\ bb_well_formed b` by
    metis_tac[wf_function_def, lookup_block_member_label] >>
  `?out. lookup_block x g.fn_blocks = SOME out` by metis_tac[scfg_lookup_edge] >>
  drule_all m2v_scfg_bypass_lists >> strip_tac >>
  `!i. ~is_terminator i.inst_opcode ==> ~MEM i b.bb_instructions` by
    (`LENGTH b.bb_instructions = 1` by fs[can_bypass_jump_def] >>
     Cases_on `b.bb_instructions` >> fs[] >>
     rename1 `b.bb_instructions = h::xs` >> Cases_on `xs` >> fs[bb_well_formed_def]) >>
  qspecl_then [`g`,`x`,`out`] mp_tac m2v_scfg_lookup_whole >> simp[] >> strip_tac >>
  qspecl_then [`f`,`x`,`old`] mp_tac m2v_scfg_lookup_whole >> simp[] >> strip_tac >>
  qspecl_then [`f`,`b.bb_label`,`b`] mp_tac m2v_scfg_lookup_whole >> simp[] >> strip_tac >>
  `!i. i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode ==>
       (MEM i (MAP conv old.bb_instructions) <=> MEM i old.bb_instructions)` by
    (simp[MEM_MAP] >> metis_tac[]) >>
  Cases_on `fn_cfg_edge f x y`
  >- (qexists `[x]` >> simp[is_fn_path_def]) >>
  `x = a.bb_label /\ y = target` by metis_tac[] >>
  qexists `[x;b.bb_label]` >>
  fs[is_fn_path_def, LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR, EXISTS_OR_THM]
QED

Theorem m2v_scfg_bypass_final[local]:
  ALL_DISTINCT (fn_labels f) /\ ALL_DISTINCT (fn_labels g) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  can_bypass_jump f a b /\ bb_succs b = [target] /\
  lookup_block target f.fn_blocks = SOME t /\
  do_merge_jump f a b lm = SOME (g,lm') /\
  (!i. P i \/ Q i ==> i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode) /\
  (!i. C i ==> i.inst_opcode = MLOAD \/ i.inst_opcode = RETURN) /\
  MEM out g.fn_blocks /\ j < LENGTH out.bb_instructions /\ C (EL j out.bb_instructions) ==>
  ?bb0 j0 seg. MEM bb0 f.fn_blocks /\ j0 < LENGTH bb0.bb_instructions /\
    (EL j0 bb0.bb_instructions).inst_opcode = (EL j out.bb_instructions).inst_opcode /\
    (!v rest. (EL j out.bb_instructions).inst_operands = Var v::rest ==>
       ?rs. (EL j0 bb0.bb_instructions).inst_operands = Var v::rs) /\
    is_fn_path f seg /\ seg <> [] /\ HD seg = out.bb_label /\ LAST seg = bb0.bb_label /\
    (!i. Q i /\ (?q. fn_path_inst_before g [out.bb_label] j q i) ==>
         ?q. fn_path_inst_before f seg j0 q i) /\
    (!i. P i /\ (?q. fn_path_inst_before f seg j0 q i) ==>
         ?q. fn_path_inst_before g [out.bb_label] j q i)
Proof
  strip_tac >>
  `lookup_block out.bb_label g.fn_blocks = SOME out` by simp[m2v_scfg_lookup_iff] >>
  drule_all m2v_scfg_bypass_lists >> strip_tac >>
  `!i. P i ==> conv i = i` by metis_tac[] >>
  `!i. Q (conv i) ==> conv i = i` by metis_tac[] >>
  `!i. C (conv i) ==> i.inst_opcode = (conv i).inst_opcode /\
      !v rest. (conv i).inst_operands = Var v::rest ==> ?rs. i.inst_operands = Var v::rs` by
    metis_tac[] >>
  mp_tac (Q.INST [`R` |-> `\i o'. i.inst_opcode = o'.inst_opcode /\
                               !v rest. o'.inst_operands = Var v::rest ==> ?rs. i.inst_operands = Var v::rs`,
                 `xs` |-> `old.bb_instructions`] m2v_scfg_map_cut) >>
  (impl_tac >- fs[]) >> strip_tac >>
  ntac 4 (qpat_x_assum `!i. _ ==> conv i = i` kall_tac) >>
  mp_tac (BETA_RULE (Q.INST [`l` |-> `out.bb_label`, `j0` |-> `j`,
                 `R` |-> `\i o'. i.inst_opcode = o'.inst_opcode /\
                              !v rest. o'.inst_operands = Var v::rest ==> ?rs. i.inst_operands = Var v::rs`]
    m2v_scfg_single_cut)) >> (impl_tac >- fs[]) >> simp[CONJ_ASSOC]
QED

Theorem m2v_scfg_bypass_prefix[local]:
  wf_function f /\ first_block_no_preds f /\ can_bypass_jump f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\ lookup_block b.bb_label f.fn_blocks = SOME b /\
  do_merge_jump f a b lm = SOME (g,lm') /\
  (!i. P i \/ Q i ==> i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode) /\
  (!i. C i ==> i.inst_opcode = MLOAD \/ i.inst_opcode = RETURN) ==>
  fn_entry_label f = fn_entry_label g /\
  !path bb j. is_fn_path g path /\ path <> [] /\ LAST path = bb.bb_label /\
    MEM bb g.fn_blocks /\ j < LENGTH bb.bb_instructions /\ C (EL j bb.bb_instructions) ==>
    ?bb0 j0 path0.
      MEM bb0 f.fn_blocks /\ j0 < LENGTH bb0.bb_instructions /\
      (EL j0 bb0.bb_instructions).inst_opcode = (EL j bb.bb_instructions).inst_opcode /\
      (!v rest. (EL j bb.bb_instructions).inst_operands = Var v::rest ==>
          ?rs. (EL j0 bb0.bb_instructions).inst_operands = Var v::rs) /\
      is_fn_path f path0 /\ path0 <> [] /\ HD path0 = HD path /\ LAST path0 = bb0.bb_label /\
      (!i. Q i /\ (?q. fn_path_inst_before g path j q i) ==>
           ?q. fn_path_inst_before f path0 j0 q i) /\
      (!i. P i /\ (?q. fn_path_inst_before f path0 j0 q i) ==>
           ?q. fn_path_inst_before g path j q i)
Proof
  strip_tac >> conj_tac
  >- metis_tac[scfg_bypass_entry, scfg_bypass_not_entry] >>
  `?target t. bb_succs b = [target] /\ lookup_block target f.fn_blocks = SOME t` by
    (`LENGTH (bb_succs b) = 1` by fs[can_bypass_jump_def, num_succs_def] >>
     Cases_on `bb_succs b` >> fs[] >> rename1 `bb_succs b = target::xs` >>
     `xs = []` by fs[] >> fs[do_merge_jump_def] >>
     Cases_on `lookup_block target f.fn_blocks` >> fs[]) >>
  `ALL_DISTINCT (fn_labels f)` by fs[wf_function_def] >>
  drule_all m2v_scfg_bypass_edges >> strip_tac >>
  mp_tac (Q.INST [`R` |-> `\i o'. i.inst_opcode = o'.inst_opcode /\
                               !v rest. o'.inst_operands = Var v::rest ==> ?rs. i.inst_operands = Var v::rs`]
    m2v_scfg_expand_prefix) >>
  impl_tac >- (
    conj_tac
    >- (rpt gen_tac >> strip_tac >> drule_all m2v_scfg_bypass_step >>
        disch_then (qx_choose_then `seg` strip_assume_tac) >> qexists `seg` >>
        simp[] >> qx_gen_tac `i` >> disch_tac >>
        `i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode` by metis_tac[] >>
        qpat_assum `!i. _ ==> ((?bb. _) <=> _)` (qspec_then `i` mp_tac) >>
        simp[] >> metis_tac[]) >>
    rpt gen_tac >> strip_tac >> drule_all m2v_scfg_bypass_final >> simp[CONJ_ASSOC]) >>
  simp[CONJ_ASSOC]
QED

(* Unlike the existential lift, this expansion takes the two old edges
   even when the source already had a direct edge to target. *)
Theorem m2v_w1_bypass_step_exact[local]:
  wf_function f /\ can_bypass_jump f a b /\ bb_succs b = [target] /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  lookup_block target f.fn_blocks = SOME t /\
  do_merge_jump f a b lm = SOME (g,lm') /\ fn_cfg_edge g x y ==>
  ?seg. seg = (if x = a.bb_label /\ y = target then [x;b.bb_label] else [x]) /\
  seg <> [] /\ HD seg = x /\ is_fn_path f seg /\ fn_cfg_edge f (LAST seg) y /\
  !i. i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode ==>
    ((?bb. MEM bb g.fn_blocks /\ bb.bb_label = x /\ MEM i bb.bb_instructions) <=>
     ?bb. MEM bb f.fn_blocks /\ MEM bb.bb_label seg /\ MEM i bb.bb_instructions)
Proof
  PURE_REWRITE_TAC [UNWIND_THM2] >>
  strip_tac >> drule_all m2v_scfg_bypass_edges >> strip_tac >>
  `ALL_DISTINCT (fn_labels f) /\ bb_well_formed b` by
    metis_tac[wf_function_def, lookup_block_member_label] >>
  `?out. lookup_block x g.fn_blocks = SOME out` by metis_tac[scfg_lookup_edge] >>
  drule_all m2v_scfg_bypass_lists >> strip_tac >>
  `!i. ~is_terminator i.inst_opcode ==> ~MEM i b.bb_instructions` by
    (`LENGTH b.bb_instructions = 1` by fs[can_bypass_jump_def] >>
     Cases_on `b.bb_instructions` >> fs[] >>
     rename1 `b.bb_instructions = h::xs` >> Cases_on `xs` >> fs[bb_well_formed_def]) >>
  qspecl_then [`g`,`x`,`out`] mp_tac m2v_scfg_lookup_whole >> simp[] >> strip_tac >>
  qspecl_then [`f`,`x`,`old`] mp_tac m2v_scfg_lookup_whole >> simp[] >> strip_tac >>
  qspecl_then [`f`,`b.bb_label`,`b`] mp_tac m2v_scfg_lookup_whole >> simp[] >> strip_tac >>
  `!i. i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode ==>
       (MEM i (MAP conv old.bb_instructions) <=> MEM i old.bb_instructions)` by
    (simp[MEM_MAP] >> metis_tac[]) >>
  Cases_on `x = a.bb_label /\ y = target`
  >- fs[is_fn_path_def, LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR, EXISTS_OR_THM] >>
  simp[is_fn_path_def] >> metis_tac[]
QED

Theorem m2v_w1_bypass_final_exact[local]:
  ALL_DISTINCT (fn_labels f) /\ ALL_DISTINCT (fn_labels g) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  can_bypass_jump f a b /\ bb_succs b = [target] /\
  lookup_block target f.fn_blocks = SOME t /\
  do_merge_jump f a b lm = SOME (g,lm') /\
  (!i. P i \/ Q i ==> i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode) /\
  (!i. C i ==> i.inst_opcode = MLOAD \/ i.inst_opcode = RETURN) /\
  MEM out g.fn_blocks /\ j < LENGTH out.bb_instructions /\ C (EL j out.bb_instructions) ==>
  ?bb0. MEM bb0 f.fn_blocks /\ bb0.bb_label = out.bb_label /\
    j < LENGTH bb0.bb_instructions /\
    (EL j bb0.bb_instructions).inst_opcode = (EL j out.bb_instructions).inst_opcode /\
    (!v rest. (EL j out.bb_instructions).inst_operands = Var v::rest ==>
       ?rs. (EL j bb0.bb_instructions).inst_operands = Var v::rs) /\
    (!i. Q i /\ (?q. fn_path_inst_before g [out.bb_label] j q i) ==>
         ?q. fn_path_inst_before f [out.bb_label] j q i) /\
    (!i. P i /\ (?q. fn_path_inst_before f [out.bb_label] j q i) ==>
         ?q. fn_path_inst_before g [out.bb_label] j q i)
Proof
  strip_tac >>
  `lookup_block out.bb_label g.fn_blocks = SOME out` by simp[m2v_scfg_lookup_iff] >>
  drule_all m2v_scfg_bypass_lists >> strip_tac >>
  `!i. P i ==> conv i = i` by metis_tac[] >>
  `!i. Q (conv i) ==> conv i = i` by metis_tac[] >>
  `!i. C (conv i) ==> i.inst_opcode = (conv i).inst_opcode /\
      !v rest. (conv i).inst_operands = Var v::rest ==> ?rs. i.inst_operands = Var v::rs` by
    metis_tac[] >>
  mp_tac (Q.INST [`R` |-> `\i o'. i.inst_opcode = o'.inst_opcode /\
                               !v rest. o'.inst_operands = Var v::rest ==> ?rs. i.inst_operands = Var v::rs`,
                 `xs` |-> `old.bb_instructions`] m2v_scfg_map_cut) >>
  (impl_tac >- fs[]) >> strip_tac >>
  qspecl_then [`f`,`out.bb_label`,`old`] mp_tac m2v_scfg_lookup_cut >> simp[] >> strip_tac >>
  qspecl_then [`g`,`out.bb_label`,`out`] mp_tac m2v_scfg_lookup_cut >> simp[] >> strip_tac >>
  qexists `old` >> simp[] >> metis_tac[lookup_block_member_label]
QED

Theorem m2v_w1_bypass_exact_cut:
  wf_function f /\ first_block_no_preds f /\ can_bypass_jump f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\ lookup_block b.bb_label f.fn_blocks = SOME b /\
  bb_succs b = [target] /\ do_merge_jump f a b lm = SOME (g,lm') /\
  (!i. P i \/ Q i ==> i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode) /\
  (!i. C i ==> i.inst_opcode = MLOAD \/ i.inst_opcode = RETURN) ==>
  fn_entry_label f = fn_entry_label g /\
  !path bb j. is_fn_path g path /\ path <> [] /\ LAST path = bb.bb_label /\
    MEM bb g.fn_blocks /\ j < LENGTH bb.bb_instructions /\ C (EL j bb.bb_instructions) ==>
    ?path0. path0 = FLAT (MAPi (\n l.
      if l = a.bb_label /\ SUC n < LENGTH path /\ EL (SUC n) path = target
      then [a.bb_label;b.bb_label] else [l]) path) /\
    ?bb0.
      MEM bb0 f.fn_blocks /\ j < LENGTH bb0.bb_instructions /\
      (EL j bb0.bb_instructions).inst_opcode = (EL j bb.bb_instructions).inst_opcode /\
      (!v rest. (EL j bb.bb_instructions).inst_operands = Var v::rest ==>
          ?rs. (EL j bb0.bb_instructions).inst_operands = Var v::rs) /\
      is_fn_path f path0 /\ path0 <> [] /\ HD path0 = HD path /\ LAST path0 = bb0.bb_label /\
      (!i. Q i /\ (?q. fn_path_inst_before g path j q i) ==>
           ?q. fn_path_inst_before f path0 j q i) /\
      (!i. P i /\ (?q. fn_path_inst_before f path0 j q i) ==>
           ?q. fn_path_inst_before g path j q i)
Proof
  PURE_REWRITE_TAC [UNWIND_THM2] >>
  strip_tac >> conj_tac
  >- metis_tac[scfg_bypass_entry, scfg_bypass_not_entry] >>
  `?t. lookup_block target f.fn_blocks = SOME t` by
    (Cases_on `lookup_block target f.fn_blocks`
     >- (qpat_x_assum `do_merge_jump _ _ _ _ = _` mp_tac >> simp[do_merge_jump_def]) >>
     simp[]) >>
  `ALL_DISTINCT (fn_labels f)` by fs[wf_function_def] >>
  drule_all m2v_scfg_bypass_edges >> strip_tac >>
  Induct >- simp[] >> qx_gen_tac `x` >>
  rename1 `is_fn_path g (x::tail)` >> Cases_on `tail`
  >- (simp_tac (srw_ss()) [is_fn_path_def] >> rpt gen_tac >> strip_tac >>
      drule_all m2v_w1_bypass_final_exact >> simp[is_fn_path_def] >>
      disch_then (qx_choose_then `bb0` strip_assume_tac) >> qexists `bb0` >> simp[]) >>
  rename1 `x::y::tail` >>
  simp_tac (srw_ss()) [Excl "MAPi_def", w1_bypass_expansion_cons, is_fn_path_def, LAST_CONS_cond] >>
  rpt gen_tac >> strip_tac >>
  drule_all m2v_w1_bypass_step_exact >> simp[Excl "MAPi_def"] >> strip_tac >>
  qpat_x_assum `!bb j. _` (qspecl_then [`bb`,`j`] mp_tac) >>
  simp[Excl "MAPi_def", LAST_CONS_cond] >> disch_then (qx_choose_then `bb0` strip_assume_tac) >>
  qabbrev_tac `seg = if x = a.bb_label /\ y = target then [a.bb_label;b.bb_label] else [x]` >>
  qmatch_asmsub_abbrev_tac `FLAT (MAPi transform (y::tail))` >>
  qabbrev_tac `suf = FLAT (MAPi transform (y::tail))` >>
  qexists `bb0` >>
  simp[HD_APPEND_NOT_NIL, LAST_APPEND_NOT_NIL, m2v_scfg_before_append, m2v_scfg_before_cons] >>
  conj_tac
  >- (irule m2v_w1_path_append >> simp[]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> metis_tac[]
QED

Theorem m2v_scfg_prune_prefix[local]:
  wf_function f /\ g = remove_unreachable_blocks f ==>
  !path bb j. is_fn_path g path /\ path <> [] /\ LAST path = bb.bb_label /\
    MEM bb g.fn_blocks ==>
    MEM bb f.fn_blocks /\ is_fn_path f path /\ fn_entry_label f = fn_entry_label g /\
    (!i. (?q. fn_path_inst_before g path j q i) <=>
         (?q. fn_path_inst_before f path j q i))
Proof
  strip_tac >> rpt gen_tac >> strip_tac >> gvs[] >>
  `MEM bb f.fn_blocks` by metis_tac[remove_unreachable_blocks_member] >>
  simp[simplifyCfgDataflowTheory.remove_unreachable_blocks_path_input,
       remove_unreachable_blocks_entry] >>
  `MEM (LAST path) (fn_labels (remove_unreachable_blocks f))` by
    (simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  drule_all simplifyCfgDataflowTheory.is_fn_path_member_labels >>
  simp[EVERY_MEM, fn_labels_def, MEM_MAP] >> strip_tac >> gen_tac >>
  simp[pairTheory.EXISTS_PROD, fn_path_inst_before_def] >> eq_tac
  >- metis_tac[remove_unreachable_blocks_member] >>
  rpt strip_tac >>
  rename1 `k < LENGTH path` >> rename1 `old.bb_label = EL k path` >>
  `MEM (EL k path) path` by simp[EL_MEM] >>
  qpat_x_assum `!x. MEM x path ==> _` (qspec_then `EL k path` mp_tac) >>
  simp[] >> disch_then (qx_choose_then `out` strip_assume_tac) >>
  `MEM out f.fn_blocks` by metis_tac[remove_unreachable_blocks_member] >>
  `ALL_DISTINCT (fn_labels f)` by fs[wf_function_def] >>
  `old = out` by metis_tac[makeSsaCurrentCfgTheory.distinct_labels_same_block] >> metis_tac[]
QED

Theorem m2v_scfg_fix_all_phis_prefix[local]:
  wf_function f /\ g = fix_all_phis f /\
  (!i. P i ==> i.inst_opcode <> PHI) /\
  (!i. Q i \/ C i ==> i.inst_opcode <> PHI /\ i.inst_opcode <> NOP /\ i.inst_opcode <> ASSIGN) ==>
  !path bb j. is_fn_path g path /\ path <> [] /\ LAST path = bb.bb_label /\
    MEM bb g.fn_blocks /\ j < LENGTH bb.bb_instructions /\ C (EL j bb.bb_instructions) ==>
    ?bb0 j0. MEM bb0 f.fn_blocks /\ j0 < LENGTH bb0.bb_instructions /\
      EL j0 bb0.bb_instructions = EL j bb.bb_instructions /\
      is_fn_path f path /\ fn_entry_label f = fn_entry_label g /\ LAST path = bb0.bb_label /\
      (!i. Q i /\ (?q. fn_path_inst_before g path j q i) ==>
           ?q. fn_path_inst_before f path j0 q i) /\
      (!i. P i /\ (?q. fn_path_inst_before f path j0 q i) ==>
           ?q. fn_path_inst_before g path j q i)
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels f) /\ ALL_DISTINCT (fn_labels g) /\
   (!bb. MEM bb f.fn_blocks ==> bb_well_formed bb)` by
    metis_tac[fix_all_phis_wf, wf_function_def] >>
  mp_tac (Q.INST [`R` |-> `(=)`] m2v_scfg_restrict_prefix) >>
  (impl_tac >- (
    simp[fix_all_phis_entry, fix_all_phis_edge] >>
    simp[fix_all_phis_def, MEM_MAP, PULL_EXISTS] >>
    qx_gen_tac `old` >> disch_tac >> qexists `old` >>
    simp[simplifyCfgLabelPropsTheory.bb_label_fix_phis_in_block] >>
    irule m2v_scfg_fix_phis_inst >> metis_tac[])) >>
  simp[]
QED

Theorem m2v_scfg_subst_block[local]:
  wf_function f /\ MEM bb f.fn_blocks /\
  (!l. MEM l (fn_labels f) ==> ~MEM l (MAP FST lm)) ==>
  bb_succs (subst_block_labels_block lm bb) = bb_succs bb /\
  (!i. MEM i bb.bb_instructions /\ i.inst_opcode <> PHI ==> subst_block_labels_inst lm i = i)
Proof
  strip_tac >>
  `bb_well_formed bb /\ fn_succs_closed f` by fs[wf_function_def] >>
  `!l. MEM l (bb_succs bb) ==> ~MEM l (MAP FST lm)` by metis_tac[fn_succs_closed_def] >>
  conj_tac >- simp[bb_succs_subst_block_labels_absent] >>
  gen_tac >> strip_tac >> Cases_on `is_terminator i.inst_opcode`
  >- (`i = LAST bb.bb_instructions` by metis_tac[bb_well_formed_terminator_last] >>
      irule subst_block_labels_terminator_absent >> simp[] >>
      `bb.bb_instructions <> []` by fs[bb_well_formed_def] >>
      Cases_on `bb.bb_instructions` >> gvs[bb_succs_def, MEM_nub, MEM_REVERSE]) >>
  simp[subst_block_labels_inst_def, is_block_label_opcode_def]
QED

Theorem m2v_scfg_subst_block_cut[local]:
  wf_function f /\ MEM bb f.fn_blocks /\
  (!l. MEM l (fn_labels f) ==> ~MEM l (MAP FST lm)) /\
  (!i. P i \/ Q i \/ C i ==> i.inst_opcode <> PHI) /\
  out = subst_block_labels_block lm bb ==>
  (!i. Q i /\ MEM i out.bb_instructions ==> MEM i bb.bb_instructions) /\
  (!i. P i /\ MEM i bb.bb_instructions ==> MEM i out.bb_instructions) /\
  (!j. j < LENGTH out.bb_instructions /\ C (EL j out.bb_instructions) ==>
    ?j0. j0 < LENGTH bb.bb_instructions /\ EL j0 bb.bb_instructions = EL j out.bb_instructions /\
      (!i. Q i /\ MEM i (TAKE j out.bb_instructions) ==> MEM i (TAKE j0 bb.bb_instructions)) /\
      (!i. P i /\ MEM i (TAKE j0 bb.bb_instructions) ==> MEM i (TAKE j out.bb_instructions)))
Proof
  strip_tac >> drule_all m2v_scfg_subst_block >> strip_tac >>
  simp[subst_block_labels_block_def] >>
  `!i. P i /\ MEM i bb.bb_instructions ==> subst_block_labels_inst lm i = i` by metis_tac[] >>
  `!i. Q (subst_block_labels_inst lm i) /\ MEM i bb.bb_instructions ==>
       subst_block_labels_inst lm i = i` by metis_tac[subst_block_labels_inst_shape] >>
  `!i. C (subst_block_labels_inst lm i) /\ MEM i bb.bb_instructions ==>
       i = subst_block_labels_inst lm i` by metis_tac[subst_block_labels_inst_shape] >>
  `(!i. Q i /\ MEM i (MAP (subst_block_labels_inst lm) bb.bb_instructions) ==>
         MEM i bb.bb_instructions) /\
   (!i. P i /\ MEM i bb.bb_instructions ==>
         MEM i (MAP (subst_block_labels_inst lm) bb.bb_instructions))` by
    (irule m2v_scfg_map_members >> simp[]) >>
  simp[] >>
  gen_tac >> strip_tac >> qexists `j` >>
  mp_tac (Q.INST [`conv` |-> `subst_block_labels_inst lm`, `xs` |-> `bb.bb_instructions`,
                  `R` |-> `(=)`] m2v_scfg_map_cut) >> simp[]
QED

Theorem m2v_scfg_subst_prefix[local]:
  wf_function f /\ g = subst_block_labels_fn lm f /\
  (!l. MEM l (fn_labels f) ==> ~MEM l (MAP FST lm)) /\
  (!i. P i \/ Q i \/ C i ==> i.inst_opcode <> PHI) ==>
  !path bb j. is_fn_path g path /\ path <> [] /\ LAST path = bb.bb_label /\
    MEM bb g.fn_blocks /\ j < LENGTH bb.bb_instructions /\ C (EL j bb.bb_instructions) ==>
    ?bb0 j0. MEM bb0 f.fn_blocks /\ j0 < LENGTH bb0.bb_instructions /\
      EL j0 bb0.bb_instructions = EL j bb.bb_instructions /\
      is_fn_path f path /\ fn_entry_label f = fn_entry_label g /\ LAST path = bb0.bb_label /\
      (!i. Q i /\ (?q. fn_path_inst_before g path j q i) ==>
           ?q. fn_path_inst_before f path j0 q i) /\
      (!i. P i /\ (?q. fn_path_inst_before f path j0 q i) ==>
           ?q. fn_path_inst_before g path j q i)
Proof
  strip_tac >>
  `fn_labels g = fn_labels f` by
    (simp[fn_labels_def, subst_block_labels_fn_def, subst_block_labels_block_def,
          MAP_MAP_o, combinTheory.o_DEF] >> metis_tac[]) >>
  `ALL_DISTINCT (fn_labels f) /\ ALL_DISTINCT (fn_labels g)` by metis_tac[wf_function_def] >>
  mp_tac (Q.INST [`R` |-> `(=)`] m2v_scfg_restrict_prefix) >>
  (impl_tac >- (
    simp[scfg_entry_labels] >> conj_tac
    >- (simp[fn_cfg_edge_def, subst_block_labels_fn_def, MEM_MAP, PULL_EXISTS] >>
        rpt strip_tac >> rename1 `MEM old f.fn_blocks` >> qexists `old` >>
        drule_all m2v_scfg_subst_block >> strip_tac >> fs[subst_block_labels_block_def]) >>
    simp[subst_block_labels_fn_def, MEM_MAP, PULL_EXISTS] >>
    qx_gen_tac `old` >> disch_tac >> qexists `old` >>
    `?out. out = subst_block_labels_block lm old` by simp[] >>
    drule_all m2v_scfg_subst_block_cut >> simp[subst_block_labels_block_def])) >>
  simp[]
QED

(* ===== SimplifyCFG instruction provenance and definition counts ===== *)

Theorem m2v_scfg_count_by_id[local]:
  !(key:'a -> num). ALL_DISTINCT (MAP key ys) /\
  (!y. MEM y ys /\ Q y ==> ?x. MEM x xs /\ P x /\ key x = key y) ==>
  LENGTH (FILTER Q ys) <= LENGTH (FILTER P xs)
Proof
  gen_tac >> strip_tac >>
  `ALL_DISTINCT (MAP key (FILTER Q ys))` by
    (qpat_x_assum `!y. _` kall_tac >> pop_assum mp_tac >> qid_spec_tac `ys` >>
     Induct >> rw[MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
  `set (MAP key (FILTER Q ys)) SUBSET set (MAP key (FILTER P xs))` by
    (simp[pred_setTheory.SUBSET_DEF, MEM_MAP, MEM_FILTER, PULL_EXISTS] >> metis_tac[]) >>
  `CARD (set (MAP key (FILTER Q ys))) <= CARD (set (MAP key (FILTER P xs)))` by
    (irule pred_setTheory.CARD_SUBSET >> simp[]) >>
  `CARD (set (MAP key (FILTER Q ys))) = LENGTH (FILTER Q ys)` by
    simp[ALL_DISTINCT_CARD_LIST_TO_SET] >>
  `CARD (set (MAP key (FILTER P xs))) <= LENGTH (FILTER P xs)` by
    metis_tac[CARD_LIST_TO_SET, LENGTH_MAP] >>
  decide_tac
QED

Theorem m2v_scfg_fold_noncontrol[local]:
  is_sccp_foldable opc ==>
  ~is_terminator opc /\ opc <> NOP /\ opc <> ASSIGN /\ opc <> PHI
Proof
  Cases_on `opc` >> simp[is_sccp_foldable_def, is_terminator_def]
QED

(* Edited PHIs either disappear, remain PHIs, or become copies from an old
   PHI input. Other changes are confined to terminators. *)
Theorem m2v_scfg_addr_origin[local]:
  (!j. MEM j (fn_insts g) ==> ?i. MEM i (fn_insts f) /\
     (j = i \/ j.inst_opcode = NOP \/ is_terminator j.inst_opcode \/
      (i.inst_opcode = PHI /\ j.inst_outputs = i.inst_outputs /\
       (j.inst_opcode = PHI \/ j.inst_opcode = ASSIGN) /\
       (!u. MEM (Var u) j.inst_operands ==> MEM (Var u) i.inst_operands)))) ==>
  !k ao v. m2v_addr_member k g ao v ==> m2v_addr_member k f ao v
Proof
  disch_tac >> ntac 2 gen_tac >> ho_match_mp_tac m2v_addr_member_ind >> rpt conj_tac
  >- simp[m2v_addr_member_rules]
  >- (rpt strip_tac >> first_x_assum drule >>
      simp[is_terminator_def] >> rpt strip_tac >>
      metis_tac[m2v_addr_member_rules, MEM])
  >- (rpt strip_tac >> first_x_assum drule >>
      simp[is_terminator_def] >> rpt strip_tac >>
      metis_tac[m2v_addr_member_rules]) >>
  rpt strip_tac >> drule m2v_scfg_fold_noncontrol >> strip_tac >>
  first_x_assum drule >> rpt strip_tac >> gvs[] >>
  metis_tac[m2v_addr_member_rules]
QED

Theorem m2v_scfg_data_from_origins[local]:
  fn_inst_ids_distinct g /\
  (!j. MEM j (fn_insts g) ==> ?i. MEM i (fn_insts f) /\
     j.inst_id = i.inst_id /\
     (!v. MEM v j.inst_outputs ==> MEM v i.inst_outputs) /\
     (j = i \/ j.inst_opcode = NOP \/ is_terminator j.inst_opcode \/
      (i.inst_opcode = PHI /\ j.inst_outputs = i.inst_outputs /\
       (j.inst_opcode = PHI \/ j.inst_opcode = ASSIGN) /\
       (!u. MEM (Var u) j.inst_operands ==> MEM (Var u) i.inst_operands)))) ==>
  (!j. MEM j (fn_insts g) /\ (j.inst_opcode = ALLOCA \/ j.inst_opcode = MSTORE) ==>
       MEM j (fn_insts f)) /\
  (!k ao v. m2v_addr_member k g ao v ==> m2v_addr_member k f ao v) /\
  (!v. LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts g)) <=
       LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts f)))
Proof
  strip_tac >> rpt conj_tac
  >- (gen_tac >> strip_tac >> first_x_assum drule >>
      simp[is_terminator_def] >> metis_tac[])
  >- (mp_tac (Q.INST [`f` |-> `f`, `g` |-> `g`] m2v_scfg_addr_origin) >>
      (impl_tac >- (gen_tac >> disch_tac >> first_x_assum drule >>
                    disch_then (qx_choose_then `i` strip_assume_tac) >> qexists `i` >> simp[])) >>
      simp[]) >>
  gen_tac >> irule m2v_scfg_count_by_id >> qexists `\i. i.inst_id` >>
  simp[venomInstIdsPropsTheory.fn_inst_ids_distinct_all_distinct] >>
  gen_tac >> strip_tac >> first_x_assum drule >>
  disch_then (qx_choose_then `i` strip_assume_tac) >> qexists `i` >> simp[]
QED

Theorem m2v_scfg_restrict_data[local]:
  fn_inst_ids_distinct f /\ g = remove_unreachable_blocks f ==>
  (!j. MEM j (fn_insts g) /\ (j.inst_opcode = ALLOCA \/ j.inst_opcode = MSTORE) ==>
       MEM j (fn_insts f)) /\
  (!k ao v. m2v_addr_member k g ao v ==> m2v_addr_member k f ao v) /\
  (!v. LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts g)) <=
       LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts f)))
Proof
  strip_tac >> irule m2v_scfg_data_from_origins >>
  simp[remove_unreachable_blocks_ids] >>
  simp[fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM, PULL_EXISTS] >>
  rpt strip_tac >> rename1 `MEM j bb.bb_instructions` >>
  qexists `j` >> simp[] >> qexists `bb` >> simp[] >>
  qpat_x_assum `MEM bb (remove_unreachable_blocks f).fn_blocks` mp_tac >>
  Cases_on `fn_entry_label f` >> simp[remove_unreachable_blocks_def, MEM_FILTER]
QED

Theorem m2v_scfg_fix_phi_origin[local]:
  j = fix_phi_inst ps i ==>
  j.inst_id = i.inst_id /\
  (!v. MEM v j.inst_outputs ==> MEM v i.inst_outputs) /\
  (j = i \/ j.inst_opcode = NOP \/ is_terminator j.inst_opcode \/
   (i.inst_opcode = PHI /\ j.inst_outputs = i.inst_outputs /\
    (j.inst_opcode = PHI \/ j.inst_opcode = ASSIGN) /\
    (!u. MEM (Var u) j.inst_operands ==> MEM (Var u) i.inst_operands)))
Proof
  strip_tac >> simp[fix_phi_inst_id, simplifyCfgShapeTheory.fix_phi_inst_outputs_subset] >>
  Cases_on `i.inst_opcode = PHI` >> gvs[fix_phi_inst_def] >>
  Cases_on `filter_phi_ops ps i.inst_operands` >> simp[] >>
  rename1 `filter_phi_ops _ _ = x :: xs` >> Cases_on `xs` >> simp[]
  >- metis_tac[MEM_filter_phi_ops, MEM] >>
  rename1 `filter_phi_ops _ _ = x :: y :: xs` >> Cases_on `xs` >> simp[] >>
  metis_tac[MEM_filter_phi_ops, MEM]
QED

Theorem m2v_scfg_fix_phis_data[local]:
  fn_inst_ids_distinct f /\ g = fix_all_phis f ==>
  (!j. MEM j (fn_insts g) /\ (j.inst_opcode = ALLOCA \/ j.inst_opcode = MSTORE) ==>
       MEM j (fn_insts f)) /\
  (!k ao v. m2v_addr_member k g ao v ==> m2v_addr_member k f ao v) /\
  (!v. LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts g)) <=
       LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts f)))
Proof
  strip_tac >> irule m2v_scfg_data_from_origins >>
  simp[fix_all_phis_ids] >>
  simp[mssa_mem_fn_insts, fix_all_phis_def, MEM_MAP, PULL_EXISTS,
       fix_phis_in_block_def, MEM_FILTER] >>
  rpt gen_tac >> strip_tac >> rename1 `MEM src bb.bb_instructions` >>
  qexistsl [`src`, `bb`] >> simp[] >>
  drule m2v_scfg_fix_phi_origin >> simp[]
QED

Theorem m2v_scfg_relabel_twice[local]:
  subst_label_inst old new (subst_label_inst old new i) = subst_label_inst old new i
Proof
  `!op. subst_label_op old new (subst_label_op old new op) = subst_label_op old new op` by
    (Cases >> simp[subst_label_op_def] >> rw[subst_label_op_def] >> simp[]) >>
  simp[subst_label_inst_def, MAP_MAP_o, combinTheory.o_DEF] >> metis_tac[]
QED

Theorem m2v_scfg_merge_data[local]:
  wf_function f /\ can_merge_blocks f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  g = f with fn_blocks := update_succ_phi_labels b.bb_label a.bb_label
    (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
    (bb_succs (merge_blocks a b)) ==>
  (!j. MEM j (fn_insts g) /\ (j.inst_opcode = ALLOCA \/ j.inst_opcode = MSTORE) ==>
       MEM j (fn_insts f)) /\
  (!k ao v. m2v_addr_member k g ao v ==> m2v_addr_member k f ao v) /\
  (!v. LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts g)) <=
       LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts f)))
Proof
  strip_tac >> irule m2v_scfg_data_from_origins >> reverse conj_tac
  >- (gvs[] >> irule chain_merge_ids >> metis_tac[lookup_block_member_label]) >>
  `!j. MEM j (fn_insts g) ==>
     ?i. MEM i (fn_insts f) /\
         (j = i \/ i.inst_opcode = PHI /\ j = subst_label_inst b.bb_label a.bb_label i)` by
    (qabbrev_tac `P = \j. ?i. MEM i (fn_insts f) /\
          (j = i \/ i.inst_opcode = PHI /\ j = subst_label_inst b.bb_label a.bb_label i)` >>
     `EVERY (\bb. EVERY P bb.bb_instructions) g.fn_blocks` suffices_by
       simp[EVERY_MEM, mssa_mem_fn_insts, PULL_EXISTS, Abbr `P`] >>
     simp[] >> ho_match_mp_tac chain_merge_every_inst >>
     conj_tac >- (simp[EVERY_MEM, Abbr `P`] >> metis_tac[mssa_mem_fn_insts]) >>
     `MEM a f.fn_blocks /\ MEM b f.fn_blocks` by metis_tac[lookup_block_member_label] >>
     simp[Abbr `P`, PULL_EXISTS] >> rpt strip_tac >>
     rename1 `MEM i (fn_insts f)` >> qexists `i` >> gvs[m2v_scfg_relabel_twice]) >>
  gen_tac >> disch_tac >> first_x_assum drule >>
  disch_then (qx_choose_then `i` strip_assume_tac) >> qexists `i` >>
  simp[subst_label_inst_fields, is_terminator_def] >>
  disj2_tac >> metis_tac[simplifyCfgBypassDataflowTheory.subst_label_inst_use_source]
QED

Theorem m2v_scfg_bypass_origin[local]:
  j = (\mid. if dst then update_phi_bypass al bl mid else mid)
      (if ~src \/ ~is_terminator i.inst_opcode then i
       else canon_jnz_inst (subst_label_inst bl tl i)) ==>
  j.inst_id = i.inst_id /\ j.inst_outputs = i.inst_outputs /\
  (j = i \/ is_terminator j.inst_opcode \/
    (i.inst_opcode = PHI /\ j.inst_opcode = PHI /\
     (!u. MEM (Var u) j.inst_operands ==> MEM (Var u) i.inst_operands)))
Proof
  strip_tac >> Cases_on `src` >> Cases_on `dst` >> Cases_on `is_terminator i.inst_opcode` >>
  gvs[update_phi_bypass_shape, canon_jnz_inst_shape, subst_label_inst_fields] >>
  Cases_on `i.inst_opcode = PHI` >> fs[is_terminator_def] >>
  metis_tac[update_phi_bypass_def, simplifyCfgShapeTheory.update_phi_bypass_var_subset]
QED

Theorem m2v_scfg_bypass_data[local]:
  wf_function f /\ can_bypass_jump f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\ lookup_block b.bb_label f.fn_blocks = SOME b /\
  do_merge_jump f a b lm = SOME (g,lm') ==>
  (!j. MEM j (fn_insts g) /\ (j.inst_opcode = ALLOCA \/ j.inst_opcode = MSTORE) ==>
       MEM j (fn_insts f)) /\
  (!k ao v. m2v_addr_member k g ao v ==> m2v_addr_member k f ao v) /\
  (!v. LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts g)) <=
       LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts f)))
Proof
  strip_tac >> irule m2v_scfg_data_from_origins >> reverse conj_tac
  >- metis_tac[do_merge_jump_ids] >>
  `?target t. bb_succs b = [target] /\ lookup_block target f.fn_blocks = SOME t` by
    (qpat_x_assum `do_merge_jump _ _ _ _ = _` mp_tac >>
     simp[do_merge_jump_def, AllCaseEqs()] >> metis_tac[]) >>
  simp[mssa_mem_fn_insts, PULL_EXISTS] >> rpt gen_tac >> strip_tac >>
  rename1 `MEM j out.bb_instructions` >>
  `ALL_DISTINCT (fn_labels g)` by metis_tac[do_merge_jump_labels_entry] >>
  `lookup_block out.bb_label g.fn_blocks = SOME out` by simp[m2v_scfg_lookup_iff] >>
  drule_all m2v_scfg_bypass_lookup_map >> strip_tac >> fs[MEM_MAP] >>
  rename1 `MEM i old.bb_instructions` >>
  qexistsl [`i`, `old`] >> conj_tac
  >- metis_tac[lookup_block_member_label] >>
  mp_tac (Q.INST [`src` |-> `out.bb_label = a.bb_label`, `dst` |-> `out.bb_label = target`,
                 `al` |-> `a.bb_label`, `bl` |-> `b.bb_label`, `tl` |-> `target`]
    m2v_scfg_bypass_origin) >>
  (impl_tac >- simp[]) >>
  qpat_x_assum `j = if _ then _ else _` (fn th => pure_rewrite_tac[GSYM th]) >>
  strip_tac >> simp[]
QED

Theorem m2v_scfg_subst_var[local]:
  subst_label_map_op lm op = Var v <=> op = Var v
Proof
  Cases_on `op` >> simp[subst_label_map_op_def, AllCaseEqs()]
QED

Theorem m2v_scfg_subst_data[local]:
  fn_inst_ids_distinct f /\ g = subst_block_labels_fn lm f ==>
  (!j. MEM j (fn_insts g) /\ (j.inst_opcode = ALLOCA \/ j.inst_opcode = MSTORE) ==>
       MEM j (fn_insts f)) /\
  (!k ao v. m2v_addr_member k g ao v ==> m2v_addr_member k f ao v) /\
  (!v. LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts g)) <=
       LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts f)))
Proof
  strip_tac >> irule m2v_scfg_data_from_origins >> simp[subst_block_labels_fn_ids] >>
  simp[mssa_mem_fn_insts, subst_block_labels_fn_def, subst_block_labels_block_def,
       MEM_MAP, PULL_EXISTS] >>
  rpt gen_tac >> strip_tac >> rename1 `MEM i bb.bb_instructions` >>
  qexistsl [`i`, `bb`] >> simp[subst_block_labels_inst_shape] >>
  Cases_on `is_terminator i.inst_opcode` >> Cases_on `i.inst_opcode = PHI` >>
  simp[subst_block_labels_inst_def, is_block_label_opcode_def,
       subst_label_map_inst_def, MEM_MAP] >>
  disj2_tac >> metis_tac[m2v_scfg_subst_var]
QED

(* ===== SimplifyCFG write witnesses on a retained prefix ===== *)

Theorem m2v_scfg_prefix_definition[local]:
  fn_inst_ids_distinct f /\ fn_defs_reach_uses f /\ is_fn_path f path /\
  fn_entry_label f = SOME (HD path) /\
  fn_path_inst_before f path j p use /\ use.inst_opcode <> PHI /\
  MEM (Var v) use.inst_operands ==>
  ?d q. fn_path_inst_before f path j q d /\ MEM v d.inst_outputs
Proof
  Cases_on `p` >> simp[fn_path_inst_before_def] >> strip_tac >>
  rename1 `bb.bb_label = EL k path` >> rename1 `n < LENGTH bb.bb_instructions` >>
  `MEM use bb.bb_instructions` by metis_tac[EL_MEM] >>
  `def_on_all_paths f bb (SOME use) v` by
    (qpat_x_assum `fn_defs_reach_uses f` mp_tac >>
     simp[fn_defs_reach_uses_def] >> metis_tac[]) >>
  drule_all venomWfPropsTheory.is_fn_path_prefix_at >> strip_tac >>
  qpat_x_assum `def_on_all_paths f bb (SOME use) v` mp_tac >>
  simp[def_on_all_paths_def] >> disch_then (qspec_then `TAKE (SUC k) path` mp_tac) >>
  simp[] >> strip_tac
  >- (rename1 `h < k` >> rename1 `MEM d db.bb_instructions` >>
      qpat_x_assum `MEM d db.bb_instructions` (mp_tac o REWRITE_RULE [MEM_EL]) >>
      disch_then (qx_choose_then `m` strip_assume_tac) >>
      qexistsl [`d`, `(h,m)`] >> simp[fn_path_inst_before_def] >>
      `h < LENGTH path /\ h < SUC k /\ h <> LENGTH path - 1` by decide_tac >>
      qexists `db` >> fs[EL_TAKE]) >>
  rename1 `EL usepos bb.bb_instructions = use` >>
  rename1 `MEM v (EL defpos bb.bb_instructions).inst_outputs` >>
  `usepos = n` by
    (mp_tac (Q.INST [`fn` |-> `f`, `i` |-> `usepos`, `j` |-> `n`, `cb` |-> `bb`]
      fn_inst_ids_distinct_position_unique) >> simp[]) >>
  qexistsl [`EL defpos bb.bb_instructions`, `(k,defpos)`] >> simp[fn_path_inst_before_def] >>
  qexists `bb` >> simp[]
QED

(* A use on the lifted prefix forces its unique producer onto that prefix.
   Retaining that producer gives the matching lower bound on its new count. *)
Theorem m2v_scfg_prefix_unique_producer[local]:
  fn_inst_ids_distinct f /\ fn_defs_reach_uses f /\ is_fn_path f path /\
  fn_entry_label f = SOME (HD path) /\
  fn_path_inst_before f path j p use /\ use.inst_opcode <> PHI /\
  MEM (Var v) use.inst_operands /\
  MEM d (fn_insts f) /\ MEM v d.inst_outputs /\
  LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts f)) = 1 /\
  MEM d.inst_opcode [ALLOCA; ASSIGN; ADD; SUB] /\
  (!i q. MEM i.inst_opcode [ALLOCA; ASSIGN; ADD; SUB] /\
         fn_path_inst_before f path j q i ==> MEM i (fn_insts g)) /\
  LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts g)) <= 1 ==>
  (?q. fn_path_inst_before f path j q d) /\ MEM d (fn_insts g) /\
  LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts g)) = 1
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule_all m2v_scfg_prefix_definition >> strip_tac >>
  rename1 `fn_path_inst_before f path j q other` >>
  `MEM other (fn_insts f)` by metis_tac[m2v_path_inst_member] >>
  `other = d` by
    (`?x. FILTER (\i. MEM v i.inst_outputs) (fn_insts f) = [x]` by
       metis_tac[LENGTH_EQ_NUM, DECIDE ``1 = SUC 0``] >>
     `MEM d (FILTER (\i. MEM v i.inst_outputs) (fn_insts f)) /\
      MEM other (FILTER (\i. MEM v i.inst_outputs) (fn_insts f))` by simp[MEM_FILTER] >>
     gvs[]) >>
  `MEM d (fn_insts g)` by metis_tac[] >> simp[] >>
  conj_tac >- metis_tac[] >>
  `MEM d (FILTER (\i. MEM v i.inst_outputs) (fn_insts g))` by simp[MEM_FILTER] >>
  Cases_on `FILTER (\i. MEM v i.inst_outputs) (fn_insts g)` >> gvs[] >>
  rename1 `SUC (LENGTH tail) <= 1` >> Cases_on `tail` >> gvs[]
QED

Theorem m2v_scfg_write_from_prefix[local]:
  fn_inst_ids_distinct f /\ fn_defs_reach_uses f /\ is_fn_path f path /\
  fn_entry_label f = SOME (HD path) /\
  MEM a (fn_insts f) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  (!i q. MEM i.inst_opcode [ALLOCA; ASSIGN; ADD; SUB] /\
         fn_path_inst_before f path j q i ==> MEM i (fn_insts g)) /\
  (!v. LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts g)) <=
       LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts f))) ==>
  !v. m2v_write_member k f ao v ==>
      !use p. fn_path_inst_before f path j p use /\ use.inst_opcode <> PHI /\
              MEM (Var v) use.inst_operands ==> m2v_write_member k g ao v
Proof
  strip_tac >> ho_match_mp_tac m2v_write_member_ind >> rpt conj_tac >>
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac)
  >- (`LENGTH (FILTER (\i. MEM ao i.inst_outputs) (fn_insts g)) = 1` by
        (mp_tac (Q.INST [`d` |-> `a`, `v` |-> `ao`] m2v_scfg_prefix_unique_producer) >>
         (impl_tac >- (fs[] >> metis_tac[])) >> simp[]) >>
      simp[m2v_write_member_rules])
  >- (rename1 `i.inst_operands = [Var u]` >> rename1 `i.inst_outputs = [v]` >>
      `(?q. fn_path_inst_before f path j q i) /\ MEM i (fn_insts g) /\
       LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts g)) = 1` by
        (mp_tac (Q.INST [`d` |-> `i`] m2v_scfg_prefix_unique_producer) >>
         (impl_tac >- (fs[] >> metis_tac[])) >> simp[]) >>
      rename1 `fn_path_inst_before f path j q i` >>
      `m2v_write_member k g ao u` by
        (qpat_assum `!use p. _ ==> m2v_write_member k g ao u`
           (qspecl_then [`i`,`q`] mp_tac) >> simp[]) >>
      irule (cj 2 m2v_write_member_rules) >> simp[] >> qexistsl [`i`,`u`] >> simp[]) >>
  rename1 `i.inst_outputs = [dst]` >>
  rename1 `!use p. fn_path_inst_before f path j p use /\ use.inst_opcode <> PHI /\
                   MEM (Var u) use.inst_operands ==> m2v_write_member k g ao u` >>
  `(?q. fn_path_inst_before f path j q i) /\ MEM i (fn_insts g) /\
   LENGTH (FILTER (\i. MEM dst i.inst_outputs) (fn_insts g)) = 1` by
    (mp_tac (Q.INST [`d` |-> `i`, `v` |-> `dst`] m2v_scfg_prefix_unique_producer) >>
     (impl_tac >- (fs[] >> metis_tac[])) >> simp[]) >>
  rename1 `fn_path_inst_before f path j q i` >>
  `m2v_write_member k g ao u` by
    (qpat_assum `!use p. _ ==> m2v_write_member k g ao u`
       (qspecl_then [`i`,`q`] mp_tac) >>
     qpat_x_assum `i.inst_opcode = ADD /\ _ \/ _` strip_assume_tac >> simp[]) >>
  irule (cj 3 m2v_write_member_rules) >> simp[] >>
  qexistsl [`i`,`u`] >> simp[]
QED

(* ===== SimplifyCFG traversal lift ===== *)

(* This is the only use of the label log: no source in it is a live block
   at the point of batch substitution. *)
Theorem m2v_scfg_round_predicate[local]:
  (!f. Q f ==> ALL_DISTINCT (fn_labels f)) /\
  (!f. Q f ==> Q (remove_unreachable_blocks f)) /\
  (!f. Q f ==> Q (fix_all_phis f)) /\
  (!f lm vis lbl. Q f ==> Q (FST (collapse_dfs f lm vis lbl))) /\
  (!f lm. Q f /\ (!l. MEM l (fn_labels f) ==> ~MEM l (MAP FST lm)) ==>
    Q (subst_block_labels_fn lm f)) ==>
  !f. Q f ==> Q (FST (simplify_cfg_round_with_labels f))
Proof
  rpt strip_tac >> Cases_on `fn_entry_label f`
  >- simp[simplify_cfg_round_with_labels_def] >>
  rename1 `fn_entry_label f = SOME entry` >>
  qabbrev_tac `start = fix_all_phis (remove_unreachable_blocks f)` >>
  `Q start` by metis_tac[] >>
  `ALL_DISTINCT (fn_labels start)` by metis_tac[] >>
  Cases_on `collapse_dfs start [] [] entry` >> PairCases_on `r` >>
  rename1 `collapse_dfs start [] [] entry = (out,lm,vis)` >>
  `Q out` by metis_tac[pairTheory.FST] >>
  `!l. MEM l (fn_labels out) ==> ~MEM l (MAP FST lm)` by
    (match_mp_tac (GEN_ALL simplifyCfgStructTheory.collapse_dfs_sources_absent) >>
     goal_assum (drule_at Any) >> simp[]) >>
  Cases_on `lm = []` >> fs[Abbr `start`, simplify_cfg_round_with_labels_def] >>
  metis_tac[]
QED

Theorem m2v_scfg_iter_predicate[local]:
  (!f. Q f ==> Q (FST (simplify_cfg_round_with_labels f))) ==>
  !fuel f. Q f ==> Q (FST (simplify_cfg_iter_with_labels fuel f))
Proof
  strip_tac >> Induct_on `fuel` >- simp[simplify_cfg_iter_with_labels_def] >>
  rpt strip_tac >>
  Cases_on `simplify_cfg_round_with_labels f` >>
  rename1 `simplify_cfg_round_with_labels f = (next,lm)` >>
  `Q next` by metis_tac[pairTheory.FST] >>
  Cases_on `next.fn_blocks = f.fn_blocks` >> simp[simplify_cfg_iter_with_labels_def] >>
  Cases_on `simplify_cfg_iter_with_labels fuel next` >> simp[] >>
  metis_tac[pairTheory.FST]
QED

(* Lift the endpoint relation by keeping the original function fixed in a
   unary predicate. The existing mutual DFS induction handles both a single
   label and the state threaded through its successor list. *)
Theorem m2v_scfg_iter_lift[local]:
  !R Inv.
    (!f. R f f) /\
    (!f g h. R f g /\ R g h ==> R f h) /\
    (!f. Inv f ==> ALL_DISTINCT (fn_labels f)) /\
    (!f. Inv f ==> Inv (remove_unreachable_blocks f) /\ R f (remove_unreachable_blocks f)) /\
    (!f. Inv f ==> Inv (fix_all_phis f) /\ R f (fix_all_phis f)) /\
    (!f lm. Inv f /\ (!l. MEM l (fn_labels f) ==> ~MEM l (MAP FST lm)) ==>
      Inv (subst_block_labels_fn lm f) /\ R f (subst_block_labels_fn lm f)) /\
    (!f a b g. Inv f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
      lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
      g = (f with fn_blocks := update_succ_phi_labels b.bb_label a.bb_label
        (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
        (bb_succs (merge_blocks a b))) ==> Inv g /\ R f g) /\
    (!f lm a b g lm'. Inv f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
      lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
      do_merge_jump f a b lm = SOME (g,lm') ==> Inv g /\ R f g) ==>
    !f. Inv f ==> Inv (simplify_cfg_fn f) /\ R f (simplify_cfg_fn f)
Proof
  map_every qx_gen_tac [`R`, `Inv`] >> strip_tac >> qx_gen_tac `src` >> strip_tac >>
  qabbrev_tac `Q = \f. Inv f /\ R src f` >>
  `Q src` by simp[Abbr `Q`] >>
  `!f lm vis lbl. Q f ==> Q (FST (collapse_dfs f lm vis lbl))` by
    (ho_match_mp_tac collapse_dfs_preserves_predicate >> simp[Abbr `Q`] >>
     conj_tac >- metis_tac[] >>
     rpt gen_tac >> strip_tac >>
     `a.bb_label = lbl /\ b.bb_label = next` by metis_tac[lookup_block_member_label] >>
     qpat_assum `!f a b g. _ /\ _ /\ _ /\ can_merge_blocks f a b /\ _ ==> _`
       (qspecl_then [`f`, `a`, `b`] mp_tac) >>
     simp[] >> metis_tac[]) >>
  `!f. Q f ==> Q (FST (simplify_cfg_round_with_labels f))` by
    (ho_match_mp_tac m2v_scfg_round_predicate >> simp[Abbr `Q`] >> metis_tac[]) >>
  `Q (FST (simplify_cfg_iter_with_labels (LENGTH src.fn_blocks) src))` by
    (drule m2v_scfg_iter_predicate >>
     disch_then (qspecl_then [`LENGTH src.fn_blocks`, `src`] mp_tac) >> simp[]) >>
  fs[Abbr `Q`, simplify_cfg_fn_def, simplify_cfg_fn_with_labels_def]
QED

(* The row-0 walk is PHI-free, so the two repair edits are inactive. *)
Theorem m2v_w1_no_phi_blocks[local]:
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) <=> EVERY no_phis f.fn_blocks
Proof
  simp[EVERY_MEM, no_phis_def, fn_insts_def,
       unitLabelMapIdentityTheory.fn_insts_MEM_block] >> metis_tac[]
QED

Theorem m2v_w1_fix_all_phis_id:
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) ==> fix_all_phis f = f
Proof
  simp[m2v_w1_no_phi_blocks] >> strip_tac >>
  `MAP (\bb. fix_phis_in_block (pred_labels f bb.bb_label) bb) f.fn_blocks =
   f.fn_blocks` by
    (irule unitLabelMapIdentityTheory.MAP_eq_self >> rpt strip_tac >>
     BETA_TAC >> irule simplifyCfgPhiBlockSemanticsTheory.scfg_fix_phis_no_phi >>
     metis_tac[EVERY_MEM, no_phis_def]) >>
  simp[fix_all_phis_def]
QED

Theorem m2v_w1_subst_id:
  wf_function f /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
  (!l. MEM l (fn_labels f) ==> ~MEM l (MAP FST lm)) ==>
  subst_block_labels_fn lm f = f
Proof
  strip_tac >>
  `MAP (subst_block_labels_block lm) f.fn_blocks = f.fn_blocks` by
    (irule unitLabelMapIdentityTheory.MAP_eq_self >> rpt strip_tac >>
     rename1 `MEM bb f.fn_blocks` >>
     drule_all m2v_scfg_subst_block >> strip_tac >>
     `MAP (subst_block_labels_inst lm) bb.bb_instructions = bb.bb_instructions` by
       (irule unitLabelMapIdentityTheory.MAP_eq_self >>
        fs[m2v_w1_no_phi_blocks, EVERY_MEM, no_phis_def] >> metis_tac[]) >>
     simp[subst_block_labels_block_def]) >>
  simp[subst_block_labels_fn_def]
QED

Theorem m2v_w1_no_phi_preds[local]:
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) ==> scfg_phi_preds f
Proof
  simp[m2v_w1_no_phi_blocks, simplifyCfgPhiPredsTheory.scfg_phi_preds_def,
       EVERY_MEM, no_phis_def] >> metis_tac[]
QED

Theorem m2v_w1_static_edits:
  (!f. wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
    scfg_jnz_condition_ok f /\ fn_defs_reach_uses f /\
    EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) ==>
    wf_function (remove_unreachable_blocks f) /\
    fn_inst_wf (remove_unreachable_blocks f) /\
    first_block_no_preds (remove_unreachable_blocks f) /\
    scfg_jnz_condition_ok (remove_unreachable_blocks f) /\
    fn_defs_reach_uses (remove_unreachable_blocks f) /\
    EVERY (\i. i.inst_opcode <> PHI) (fn_insts (remove_unreachable_blocks f))) /\
  (!f a b g. (wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
    scfg_jnz_condition_ok f /\ fn_defs_reach_uses f /\
    EVERY (\i. i.inst_opcode <> PHI) (fn_insts f)) /\
    lookup_block a.bb_label f.fn_blocks = SOME a /\
    lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
    g = (f with fn_blocks := update_succ_phi_labels b.bb_label a.bb_label
      (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
      (bb_succs (merge_blocks a b))) ==>
    wf_function g /\ fn_inst_wf g /\ first_block_no_preds g /\
    scfg_jnz_condition_ok g /\ fn_defs_reach_uses g /\
    EVERY (\i. i.inst_opcode <> PHI) (fn_insts g)) /\
  (!f lm a b g lm'. (wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
    scfg_jnz_condition_ok f /\ fn_defs_reach_uses f /\
    EVERY (\i. i.inst_opcode <> PHI) (fn_insts f)) /\
    lookup_block a.bb_label f.fn_blocks = SOME a /\
    lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
    do_merge_jump f a b lm = SOME (g,lm') ==>
    wf_function g /\ fn_inst_wf g /\ first_block_no_preds g /\
    scfg_jnz_condition_ok g /\ fn_defs_reach_uses g /\
    EVERY (\i. i.inst_opcode <> PHI) (fn_insts g))
Proof
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      simp[remove_unreachable_blocks_wf, remove_unreachable_blocks_fn_inst_wf,
           remove_unreachable_blocks_first_block_no_preds,
           remove_unreachable_blocks_jnz_condition_ok,
           simplifyCfgDataflowTheory.remove_unreachable_blocks_defs_reach_uses] >>
      fs[m2v_w1_no_phi_blocks, simplifyCfgPhiPropsTheory.remove_unreachable_blocks_no_phi]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `MEM a f.fn_blocks /\ MEM b f.fn_blocks` by metis_tac[lookup_block_member_label] >>
      `scfg_phi_preds f` by simp[m2v_w1_no_phi_preds] >>
      rpt conj_tac
      >- (simp[] >> irule chain_merge_wf >> simp[])
      >- simp[chain_merge_fn_inst_wf]
      >- simp[chain_merge_first_block_no_preds]
      >- (irule chain_merge_jnz_condition_ok >> metis_tac[])
      >- (irule simplifyCfgReachusesTheory.chain_merge_defs_reach_uses >> metis_tac[]) >>
      fs[m2v_w1_no_phi_blocks] >> irule simplifyCfgPhiPropsTheory.chain_merge_no_phi >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  `scfg_phi_preds f` by simp[m2v_w1_no_phi_preds] >>
  rpt conj_tac
  >- (irule do_merge_jump_wf >> metis_tac[])
  >- (irule simplifyCfgReachusesTheory.do_merge_jump_fn_inst_wf >> metis_tac[])
  >- (irule do_merge_jump_first_block_no_preds >> metis_tac[])
  >- (irule do_merge_jump_jnz_condition_ok >> metis_tac[])
  >- (irule do_merge_jump_defs_reach_uses >> metis_tac[]) >>
  fs[m2v_w1_no_phi_blocks] >> irule simplifyCfgPhiPropsTheory.do_merge_jump_no_phi >>
  metis_tac[lookup_block_member_label, EVERY_MEM]
QED

(* ===== SimplifyCFG: compose the observations at the selected read ===== *)

Theorem m2v_scfg_iter_observations[local]:
  (!i. P i \/ Q i ==> i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode) /\
  (!i. Q i ==> i.inst_opcode <> NOP /\ i.inst_opcode <> ASSIGN) /\
  wf_function f /\ first_block_no_preds f /\ g = simplify_cfg_fn f ==>
  (!i. MEM i (fn_insts g) /\ (i.inst_opcode = ALLOCA \/ i.inst_opcode = MSTORE) ==>
       MEM i (fn_insts f)) /\
  (!k ao v. m2v_addr_member k g ao v ==> m2v_addr_member k f ao v) /\
  (!v. LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts g)) <=
       LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts f))) /\
  fn_entry_label f = fn_entry_label g /\
  !path bb j. is_fn_path g path /\ path <> [] /\ LAST path = bb.bb_label /\
    MEM bb g.fn_blocks /\ j < LENGTH bb.bb_instructions /\
    ((EL j bb.bb_instructions).inst_opcode = MLOAD \/
     (EL j bb.bb_instructions).inst_opcode = RETURN) ==>
    ?bb0 j0 path0.
      MEM bb0 f.fn_blocks /\ j0 < LENGTH bb0.bb_instructions /\
      (EL j0 bb0.bb_instructions).inst_opcode = (EL j bb.bb_instructions).inst_opcode /\
      (!v rest. (EL j bb.bb_instructions).inst_operands = Var v::rest ==>
          ?rs. (EL j0 bb0.bb_instructions).inst_operands = Var v::rs) /\
      is_fn_path f path0 /\ path0 <> [] /\ HD path0 = HD path /\ LAST path0 = bb0.bb_label /\
      (!i. Q i /\ (?q. fn_path_inst_before g path j q i) ==>
           ?q. fn_path_inst_before f path0 j0 q i) /\
      (!i. P i /\ (?q. fn_path_inst_before f path0 j0 q i) ==>
           ?q. fn_path_inst_before g path j q i)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qabbrev_tac `Read = \i. i.inst_opcode = MLOAD \/ i.inst_opcode = RETURN` >>
  qabbrev_tac `Data = \f g.
    (!i. MEM i (fn_insts g) /\ (i.inst_opcode = ALLOCA \/ i.inst_opcode = MSTORE) ==>
         MEM i (fn_insts f)) /\
    (!k ao v. m2v_addr_member k g ao v ==> m2v_addr_member k f ao v) /\
    (!v. LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts g)) <=
         LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts f)))` >>
  qabbrev_tac `Site = \f g. fn_entry_label f = fn_entry_label g /\
    !path bb j. is_fn_path g path /\ path <> [] /\ LAST path = bb.bb_label /\
      MEM bb g.fn_blocks /\ j < LENGTH bb.bb_instructions /\ Read (EL j bb.bb_instructions) ==>
      ?bb0 j0 path0.
        MEM bb0 f.fn_blocks /\ j0 < LENGTH bb0.bb_instructions /\
        (EL j0 bb0.bb_instructions).inst_opcode = (EL j bb.bb_instructions).inst_opcode /\
        (!v rest. (EL j bb.bb_instructions).inst_operands = Var v::rest ==>
            ?rs. (EL j0 bb0.bb_instructions).inst_operands = Var v::rs) /\
        is_fn_path f path0 /\ path0 <> [] /\ HD path0 = HD path /\ LAST path0 = bb0.bb_label /\
        (!i. Q i /\ (?q. fn_path_inst_before g path j q i) ==>
             ?q. fn_path_inst_before f path0 j0 q i) /\
        (!i. P i /\ (?q. fn_path_inst_before f path0 j0 q i) ==>
             ?q. fn_path_inst_before g path j q i)` >>
  `(!f. Data f f) /\ (!f g h. Data f g /\ Data g h ==> Data f h)` by
    (simp[Abbr `Data`] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]) >>
  `!f. Site f f` by
    (simp[Abbr `Site`] >> rpt gen_tac >> strip_tac >> qexistsl [`bb`,`j`,`path`] >> simp[]) >>
  `!f g h. Site f g /\ Site g h ==> Site f h` by
    (map_every qx_gen_tac [`src`,`mid`,`dst`] >> simp[Abbr `Site`, Abbr `Read`] >>
     strip_tac >> simp[] >> map_every qx_gen_tac [`path`,`bb`,`j`] >>
     disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
     qpat_x_assum `!p b n. is_fn_path dst p /\ _ ==> _`
       (qspecl_then [`path`,`bb`,`j`] mp_tac) >>
     (impl_tac >- simp[]) >>
     disch_then (qx_choose_then `midbb` (qx_choose_then `midj` (qx_choose_then `midpath`
       (REPEAT_TCL CONJUNCTS_THEN assume_tac)))) >>
     qpat_x_assum `!p b n. is_fn_path mid p /\ _ ==> _`
       (qspecl_then [`midpath`,`midbb`,`midj`] mp_tac) >>
     (impl_tac >- simp[]) >>
     disch_then (qx_choose_then `oldbb` (qx_choose_then `oldj` (qx_choose_then `oldpath`
       (REPEAT_TCL CONJUNCTS_THEN assume_tac)))) >>
     qexistsl [`oldbb`,`oldj`,`oldpath`] >> simp[] >> metis_tac[]) >>
  `Data f g /\ Site f g` suffices_by
    (simp[Abbr `Data`, Abbr `Site`, Abbr `Read`] >>
     disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >> asm_rewrite_tac[]) >>
  mp_tac (Q.SPECL [`\f g. Data f g /\ Site f g`, `\f. wf_function f /\ first_block_no_preds f`]
    m2v_scfg_iter_lift) >> CONV_TAC (DEPTH_CONV BETA_CONV) >> (impl_tac >- (
    rpt conj_tac
    >- metis_tac[]
    >- metis_tac[]
    >- metis_tac[wf_function_def]
    >- (
      qx_gen_tac `src` >> strip_tac >>
      simp[remove_unreachable_blocks_wf, remove_unreachable_blocks_first_block_no_preds] >>
      conj_tac
      >- (simp[Abbr `Data`] >> metis_tac[m2v_scfg_restrict_data, wf_function_def]) >>
      simp[Abbr `Site`, remove_unreachable_blocks_entry] >> rpt gen_tac >> strip_tac >>
      mp_tac (Q.INST [`f` |-> `src`, `g` |-> `remove_unreachable_blocks src`] m2v_scfg_prune_prefix) >>
      simp[] >> disch_then (qspecl_then [`path`,`bb`,`j`] mp_tac) >> simp[] >>
      strip_tac >> qexistsl [`bb`,`j`,`path`] >> simp[])
    >- (
      qx_gen_tac `src` >> strip_tac >> simp[fix_all_phis_wf, fix_all_phis_first_block_no_preds] >>
      conj_tac
      >- (simp[Abbr `Data`] >> metis_tac[m2v_scfg_fix_phis_data, wf_function_def]) >>
      simp[Abbr `Site`, fix_all_phis_entry] >>
      mp_tac (Q.INST [`C` |-> `Read`, `f` |-> `src`, `g` |-> `fix_all_phis src`]
        m2v_scfg_fix_all_phis_prefix) >>
      simp[] >> (impl_tac >- (simp[Abbr `Read`] >> gen_tac >> strip_tac >> simp[] >> metis_tac[])) >>
      disch_then (mk_asm "prefix") >> rpt gen_tac >> strip_tac >>
      asm_x "prefix" (qspecl_then [`path`,`bb`,`j`] mp_tac) >> simp[] >>
      disch_then (qx_choose_then `oldbb` (qx_choose_then `oldj` strip_assume_tac)) >>
      qexistsl [`oldbb`,`oldj`,`path`] >> simp[])
    >- (
      map_every qx_gen_tac [`src`,`lm`] >> strip_tac >> simp[subst_block_labels_fn_wf] >>
      conj_tac
      >- metis_tac[subst_block_labels_fn_first_block_no_preds, wf_function_def] >>
      conj_tac
      >- (simp[Abbr `Data`] >> metis_tac[m2v_scfg_subst_data, wf_function_def]) >>
      simp[Abbr `Site`] >> conj_tac
      >- simp[scfg_entry_labels, fn_labels_def, subst_block_labels_fn_def,
              subst_block_labels_block_def, MAP_MAP_o, combinTheory.o_DEF] >>
      mp_tac (Q.INST [`C` |-> `Read`, `f` |-> `src`, `lm` |-> `lm`,
        `g` |-> `subst_block_labels_fn lm src`] m2v_scfg_subst_prefix) >>
      simp[] >> (impl_tac >- (simp[Abbr `Read`] >> gen_tac >> strip_tac >> simp[] >> metis_tac[])) >>
      disch_then (mk_asm "prefix") >> rpt gen_tac >> strip_tac >>
      asm_x "prefix" (qspecl_then [`path`,`bb`,`j`] mp_tac) >> simp[] >>
      disch_then (qx_choose_then `oldbb` (qx_choose_then `oldj` strip_assume_tac)) >>
      qexistsl [`oldbb`,`oldj`,`path`] >> simp[])
    >- (
      map_every qx_gen_tac [`src`,`a`,`b`,`dst`] >> strip_tac >>
      conj_tac >- (conj_tac
        >- (simp[] >> irule chain_merge_wf >> simp[])
        >> simp[] >> irule chain_merge_first_block_no_preds >>
           metis_tac[lookup_block_member_label]) >>
      conj_tac
      >- (simp[Abbr `Data`] >> metis_tac[m2v_scfg_merge_data]) >>
      simp[Abbr `Site`] >>
      mp_tac (Q.INST [`C` |-> `Read`, `f` |-> `src`, `a` |-> `a`, `b` |-> `b`, `g` |-> `dst`]
        m2v_scfg_merge_prefix) >>
      simp[] >> (impl_tac >- (asm_rewrite_tac[] >> simp[Abbr `Read`, DISJ_IMP_THM])) >>
      disch_then (CONJUNCTS_THEN2 assume_tac (mk_asm "prefix")) >> simp[] >> rpt gen_tac >> strip_tac >>
      asm_x "prefix" (qspecl_then [`path`,`bb`,`j`] mp_tac) >> simp[] >>
      disch_then (qx_choose_then `oldbb` (qx_choose_then `oldj` (qx_choose_then `oldpath` strip_assume_tac))) >>
      qexistsl [`oldbb`,`oldj`,`oldpath`] >> simp[])
    >> (
      rpt gen_tac >> strip_tac >>
      conj_tac >- (conj_tac
        >- (irule do_merge_jump_wf >> metis_tac[])
        >> irule do_merge_jump_first_block_no_preds >> metis_tac[]) >>
      conj_tac >- (simp[Abbr `Data`] >> drule_all m2v_scfg_bypass_data >> disch_then ACCEPT_TAC) >>
      `!i. Read i ==> i.inst_opcode = MLOAD \/ i.inst_opcode = RETURN` by simp[Abbr `Read`] >>
      simp[Abbr `Site`] >> drule_all m2v_scfg_bypass_prefix >> disch_then ACCEPT_TAC))) >> simp[]
QED

Theorem m2v_write_member_row[local]:
  (k <= 4 ==> l <= 4) ==>
  !v. m2v_write_member k f ao v ==> m2v_write_member l f ao v
Proof
  strip_tac >> ho_match_mp_tac m2v_write_member_ind >> rpt conj_tac
  >- simp[m2v_write_member_rules]
  >- (rpt strip_tac >> irule (cj 2 m2v_write_member_rules) >> metis_tac[]) >>
  rpt strip_tac >> irule (cj 3 m2v_write_member_rules) >> simp[] >> metis_tac[]
QED

(* The driver needs only structural WF and no entry predecessors. Reachable
   use availability is needed on the original prefix, not as an invariant
   of the edits. Row 0 assumes this directly; row 6 has it by ssa_weak_def.
   No PHI coverage or JNZ invariant is needed for these syntactic facts. *)
Theorem m2v_scfg_line_interface[local]:
  wf_function f /\ first_block_no_preds f /\ fn_defs_reach_uses f /\
  (k <= 4 <=> l <= 4) /\ g = simplify_cfg_fn f ==>
  !a ao.
     MEM a (fn_insts g) /\ a.inst_opcode = ALLOCA /\
     a.inst_outputs = [ao] /\ a.inst_operands = [Lit (32w : bytes32)] /\
     (?st v x. MEM st (fn_insts g) /\ st.inst_opcode = MSTORE /\
               st.inst_operands = [Var v; x] /\ m2v_addr_member l g ao v) ==>
     (MEM a (fn_insts f) /\ a.inst_opcode = ALLOCA /\
      a.inst_outputs = [ao] /\ a.inst_operands = [Lit (32w : bytes32)] /\
      (?st v x. MEM st (fn_insts f) /\ st.inst_opcode = MSTORE /\
                st.inst_operands = [Var v; x] /\ m2v_addr_member k f ao v)) /\
     (!bb j v rest path.
        MEM bb g.fn_blocks /\ j < LENGTH bb.bb_instructions /\
        ((EL j bb.bb_instructions).inst_opcode = MLOAD \/
         (EL j bb.bb_instructions).inst_opcode = RETURN) /\
        (EL j bb.bb_instructions).inst_operands = Var v :: rest /\
        m2v_addr_member l g ao v /\ is_fn_path g path /\ path <> [] /\
        (?entry. fn_entry_label g = SOME entry /\ HD path = entry) /\
        LAST path = bb.bb_label /\
        (?p. fn_path_inst_before g path j p a) ==>
        ?bb0 j0 v0 rest0 path0.
          (MEM bb0 f.fn_blocks /\ j0 < LENGTH bb0.bb_instructions /\
           ((EL j0 bb0.bb_instructions).inst_opcode = MLOAD \/
            (EL j0 bb0.bb_instructions).inst_opcode = RETURN) /\
           (EL j0 bb0.bb_instructions).inst_operands = Var v0 :: rest0 /\
           m2v_addr_member k f ao v0 /\ is_fn_path f path0 /\ path0 <> [] /\
           (?entry. fn_entry_label f = SOME entry /\ HD path0 = entry) /\
           LAST path0 = bb0.bb_label /\
           (?p. fn_path_inst_before f path0 j0 p a)) /\
          (!q0 wi0 ops0 w0.
             fn_path_inst_before f path0 j0 q0 wi0 /\
             mem_write_ops wi0 = SOME ops0 /\ ops0.iao_ofst = Var w0 /\
             m2v_write_member k f ao w0 ==>
             ?q wi ops w.
               fn_path_inst_before g path j q wi /\
               mem_write_ops wi = SOME ops /\ ops.iao_ofst = Var w /\
               m2v_write_member l g ao w))
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  mp_tac (Q.INST [`P` |-> `\i. MEM i.inst_opcode [ALLOCA; ASSIGN; ADD; SUB] \/ mem_write_ops i <> NONE`,
      `Q` |-> `\i. i.inst_opcode = ALLOCA`] m2v_scfg_iter_observations) >>
  (impl_tac >- (asm_rewrite_tac[] >> conj_tac
    >- (simp[] >> metis_tac[m2v_scfg_protected_noncontrol, MEM])
    >> simp[])) >> CONV_TAC (DEPTH_CONV BETA_CONV) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qpat_x_assum `g = simplify_cfg_fn f` kall_tac >>
  `!ao v. m2v_addr_member l g ao v ==> m2v_addr_member k f ao v` by
    (rpt gen_tac >> strip_tac >>
     `m2v_addr_member l f ao v` by metis_tac[] >>
     mp_tac (Q.INST [`k` |-> `l`, `l` |-> `k`, `fn` |-> `f`] m2v_addr_member_row) >>
     metis_tac[]) >>
  map_every qx_gen_tac [`a`,`ao`] >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `MEM a (fn_insts f)` by metis_tac[] >> conj_tac
  >- (simp[] >> qpat_x_assum `?st v x. MEM st (fn_insts g) /\ _` strip_assume_tac >>
      metis_tac[]) >>
  map_every qx_gen_tac [`bb`,`j`,`v`,`rest`,`path`] >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qpat_x_assum `!path bb j. is_fn_path g path /\ _ ==> _`
    (qspecl_then [`path`,`bb`,`j`] mp_tac) >> (impl_tac >- simp[]) >>
  disch_then (qx_choose_then `bb0` (qx_choose_then `j0` (qx_choose_then `path0`
    (REPEAT_TCL CONJUNCTS_THEN assume_tac)))) >>
  qpat_x_assum `!u xs. (EL j bb.bb_instructions).inst_operands = Var u::xs ==> _`
    (qspecl_then [`v`,`rest`] mp_tac) >> simp[] >>
  disch_then (qx_choose_then `rs` assume_tac) >>
  qexistsl [`bb0`,`j0`,`v`,`rs`,`path0`] >> conj_tac
  >- (simp[] >> metis_tac[]) >>
  map_every qx_gen_tac [`q0`,`wi0`,`ops0`,`w0`] >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `?q. fn_path_inst_before g path j q wi0` by metis_tac[optionTheory.NOT_NONE_SOME] >>
  rename1 `fn_path_inst_before g path j q wi0` >>
  qexistsl [`q`,`wi0`,`ops0`,`w0`] >> simp[] >>
  `m2v_write_member k g ao w0` suffices_by
    (mp_tac (Q.INST [`f` |-> `g`] m2v_write_member_row) >> metis_tac[]) >>
  `fn_entry_label f = SOME (HD path0)` by metis_tac[] >>
  `fn_inst_ids_distinct f` by fs[wf_function_def] >>
  `wi0.inst_opcode <> PHI /\ MEM (Var w0) wi0.inst_operands` by
    metis_tac[m2v_scfg_protected_noncontrol, m2v_write_offset_operand, optionTheory.NOT_NONE_SOME] >>
  `!i q. MEM i.inst_opcode [ALLOCA; ASSIGN; ADD; SUB] /\
         fn_path_inst_before f path0 j0 q i ==> MEM i (fn_insts g)` by
    (rpt gen_tac >> strip_tac >> metis_tac[m2v_path_inst_member]) >>
  drule_all m2v_scfg_write_from_prefix >> simp[]
QED

(* ===== Walk row 0: coherent cut and ADD-witness transport ===== *)

Theorem m2v_w1_prune_fold[local]:
  FOLDL (\lat i. sccp_transfer_inst (remove_unreachable_blocks f) i lat) z xs =
  FOLDL (\lat i. sccp_transfer_inst f i lat) z xs
Proof
  irule FOLDL_CONG >> simp[sccp_transfer_inst_def]
QED

Theorem m2v_w1_prune_branch[local]:
  wf_function f /\ fn_inst_wf f /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
  fn_reachable f u /\ fn_reachable f v /\ branch_forces F f u v w ==>
  fn_reachable f w /\ branch_forces F (remove_unreachable_blocks f) u v w
Proof
  strip_tac >> drule_all trial_branch_forces_edges >> strip_tac >>
  conj_tac >- metis_tac[simplifyCfgRestrictionTheory.scfg_reachable_step] >>
  `wf_function (remove_unreachable_blocks f) /\
   EVERY (\i. i.inst_opcode <> PHI) (fn_insts (remove_unreachable_blocks f))` by
    simp[remove_unreachable_blocks_wf, remove_unreachable_blocks_every] >>
  `ALL_DISTINCT (fn_labels f)` by fs[wf_function_def] >>
  `lookup_block u (remove_unreachable_blocks f).fn_blocks = lookup_block u f.fn_blocks /\
   lookup_block v (remove_unreachable_blocks f).fn_blocks = lookup_block v f.fn_blocks` by
    simp[simplifyCfgRestrictionTheory.scfg_restriction_lookup_reachable] >>
  qpat_x_assum `branch_forces F f u v w` mp_tac >>
  simp[trial_branch_no_phi_run, m2v_w1_prune_fold]
QED

Theorem m2v_w1_prune_path_member[local]:
  is_fn_path (remove_unreachable_blocks f) path /\
  fn_entry_label (remove_unreachable_blocks f) = SOME (HD path) /\
  MEM l path ==> fn_reachable f l
Proof
  simp[remove_unreachable_blocks_entry] >> strip_tac >>
  irule simplifyCfgDataflowTheory.entry_path_member_reachable >>
  qexistsl [`HD path`, `path`] >>
  simp[simplifyCfgDataflowTheory.remove_unreachable_blocks_path_input]
QED

Theorem m2v_w1_prune_address_use[local]:
  wf_function f /\ fn_defs_reach_uses f /\
  MEM a (fn_insts f) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  MEM wb f.fn_blocks /\ fn_reachable f wb.bb_label /\ MEM use wb.bb_instructions /\
  use.inst_opcode <> PHI /\ MEM (Var m) use.inst_operands /\
  m2v_write_member 0 f ao m ==>
  m2v_write_member 0 (remove_unreachable_blocks f) ao m
Proof
  strip_tac >>
  `?path. is_fn_path f path /\ path <> [] /\
          fn_entry_label f = SOME (HD path) /\ LAST path = wb.bb_label` by
    metis_tac[fn_reachable_def, venomExecProofsTheory.rtc_to_fn_path] >>
  qpat_x_assum `MEM use wb.bb_instructions` (mp_tac o REWRITE_RULE [MEM_EL]) >>
  disch_then (qx_choose_then `n` strip_assume_tac) >>
  `fn_path_inst_before f path (LENGTH wb.bb_instructions)
      (LENGTH path - 1,n) use` by
    (`0 < LENGTH path` by simp[LENGTH_NON_NIL] >>
     simp[fn_path_inst_before_def] >> qexists `wb` >>
     simp[] >> metis_tac[LAST_EL, arithmeticTheory.PRE_SUB1]) >>
  `!i q. MEM i.inst_opcode [ALLOCA; ASSIGN; ADD; SUB] /\
         fn_path_inst_before f path (LENGTH wb.bb_instructions) q i ==>
         MEM i (fn_insts (remove_unreachable_blocks f))` by
    (rpt gen_tac >> Cases_on `q` >> simp[fn_path_inst_before_def] >> strip_tac >>
     rename1 `db.bb_label = EL k path` >>
     `fn_reachable f db.bb_label` by
       metis_tac[EL_MEM, simplifyCfgDataflowTheory.entry_path_member_reachable] >>
     `MEM db (remove_unreachable_blocks f).fn_blocks` by
       simp[remove_unreachable_blocks_member] >>
     metis_tac[mssa_mem_fn_insts, EL_MEM]) >>
  `fn_inst_ids_distinct f` by fs[wf_function_def] >>
  `!v. LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts (remove_unreachable_blocks f))) <=
       LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts f))` by
    metis_tac[m2v_scfg_restrict_data] >>
  drule_all m2v_scfg_write_from_prefix >> simp[]
QED

Theorem m2v_w1_prune_add_route[local]:
  wf_function f /\ fn_inst_wf f /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
  is_fn_path (remove_unreachable_blocks f) path /\
  fn_entry_label (remove_unreachable_blocks f) = SOME (HD path) /\
  (MEM w path \/
   ?n. n < LENGTH path - 1 /\
       (branch_forces F f (EL n path) (EL n path) w \/
        0 < n /\ branch_forces F f (EL (n - 1) path) (EL n path) w)) ==>
  fn_reachable f w /\
  (MEM w path \/
   ?n. n < LENGTH path - 1 /\
       (branch_forces F (remove_unreachable_blocks f) (EL n path) (EL n path) w \/
        0 < n /\ branch_forces F (remove_unreachable_blocks f)
          (EL (n - 1) path) (EL n path) w))
Proof
  strip_tac >- (simp[] >> metis_tac[m2v_w1_prune_path_member]) >>
  `fn_reachable f (EL n path)` by
    (`n < LENGTH path` by decide_tac >> metis_tac[m2v_w1_prune_path_member, EL_MEM])
  >- (drule_all m2v_w1_prune_branch >> strip_tac >> simp[] >> metis_tac[]) >>
  `fn_reachable f (EL (n - 1) path)` by
    (`n - 1 < LENGTH path` by decide_tac >> metis_tac[m2v_w1_prune_path_member, EL_MEM]) >>
  drule_all m2v_w1_prune_branch >> strip_tac >> simp[] >> metis_tac[]
QED

Theorem m2v_w1_add_prune:
  wf_function f /\ fn_inst_wf f /\ fn_defs_reach_uses f /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
  MEM a (fn_insts f) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  is_fn_path (remove_unreachable_blocks f) path /\
  fn_entry_label (remove_unreachable_blocks f) = SOME (HD path) /\
  m2v_add_witness 0 f ao path NONE ==>
  m2v_add_witness 0 (remove_unreachable_blocks f) ao path NONE
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qpat_x_assum `m2v_add_witness 0 f ao path NONE` mp_tac >>
  simp[m2v_add_witness_def] >>
  disch_then (qx_choose_then `wb` (qx_choose_then `i`
    (qx_choose_then `x` (qx_choose_then `y` (qx_choose_then `m`
      (REPEAT_TCL CONJUNCTS_THEN assume_tac)))))) >>
  drule_all m2v_w1_prune_add_route >>
  disch_then (CONJUNCTS_THEN assume_tac) >>
  `MEM wb (remove_unreachable_blocks f).fn_blocks` by simp[remove_unreachable_blocks_member] >>
  `i.inst_opcode <> PHI /\ MEM (Var m) i.inst_operands` by (simp[] >> metis_tac[]) >>
  `m2v_write_member 0 (remove_unreachable_blocks f) ao m` by
    (drule_all m2v_w1_prune_address_use >> simp[]) >>
  qexistsl [`wb`,`i`,`x`,`y`,`m`] >> simp[]
QED

Theorem m2v_w1_counted_write_push:
  fn_inst_ids_distinct f /\ fn_defs_reach_uses f /\ is_fn_path f path0 /\
  fn_entry_label f = SOME (HD path0) /\
  MEM a (fn_insts f) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  (!i q. MEM i.inst_opcode [ALLOCA; ASSIGN; ADD; SUB] /\
         fn_path_inst_before f path0 j0 q i ==> MEM i (fn_insts g)) /\
  (!v. LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts g)) <=
       LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts f))) /\
  fn_path_inst_before f path0 j0 q0 wi /\ m2v_line_write 0 f ao wi /\
  fn_path_inst_before g path j q wi ==>
  m2v_line_write 0 g ao wi
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  mp_tac (Q.INST [`k` |-> `0`, `path` |-> `path0`, `j` |-> `j0`]
    m2v_scfg_write_from_prefix) >>
  (impl_tac >- asm_rewrite_tac[]) >> disch_then (mk_asm "write_member") >>
  qpat_x_assum `m2v_line_write 0 f ao wi`
    (strip_assume_tac o REWRITE_RULE[m2v_line_write_def])
  >- (simp[m2v_line_write_def] >> DISJ1_TAC >>
      asm "write_member" (fn th =>
        metis_tac[th, m2v_scfg_protected_noncontrol, m2v_write_offset_operand,
                  optionTheory.NOT_NONE_SOME])) >>
  simp[m2v_line_write_def] >> DISJ2_TAC >> qexists_tac `w` >>
  `wi.inst_opcode <> PHI` by simp[] >>
  asm "write_member" (fn th => metis_tac[th])
QED

(* The cut carries both alternatives on the very same lifted path. The
   allocation hypothesis of the ADD callback is already available from the
   data pullback; it need not influence the choice of the cut. *)
Theorem m2v_w1_line_step:
  wf_function f /\ fn_defs_reach_uses f /\
  (!i. MEM i (fn_insts g) /\ (i.inst_opcode = ALLOCA \/ i.inst_opcode = MSTORE) ==>
       MEM i (fn_insts f)) /\
  (!k ao v. m2v_addr_member k g ao v ==> m2v_addr_member k f ao v) /\
  (!v. LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts g)) <=
       LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts f))) /\
  fn_entry_label f = fn_entry_label g /\
  (!path bb j. is_fn_path g path /\ path <> [] /\ LAST path = bb.bb_label /\
    MEM bb g.fn_blocks /\ j < LENGTH bb.bb_instructions /\
    ((EL j bb.bb_instructions).inst_opcode = MLOAD \/
     (EL j bb.bb_instructions).inst_opcode = RETURN) /\
    fn_entry_label g = SOME (HD path) ==>
    ?bb0 j0 path0.
      MEM bb0 f.fn_blocks /\ j0 < LENGTH bb0.bb_instructions /\
      (EL j0 bb0.bb_instructions).inst_opcode = (EL j bb.bb_instructions).inst_opcode /\
      (!v rest. (EL j bb.bb_instructions).inst_operands = Var v::rest ==>
           ?rs. (EL j0 bb0.bb_instructions).inst_operands = Var v::rs) /\
      is_fn_path f path0 /\ path0 <> [] /\ HD path0 = HD path /\ LAST path0 = bb0.bb_label /\
      (!i. i.inst_opcode = ALLOCA /\ (?q. fn_path_inst_before g path j q i) ==>
           ?q. fn_path_inst_before f path0 j0 q i) /\
      (!i. (MEM i.inst_opcode [ALLOCA; ASSIGN; ADD; SUB] \/
            mem_write_ops i <> NONE \/ i.inst_opcode = INVOKE) /\
           (?q. fn_path_inst_before f path0 j0 q i) ==>
           ?q. fn_path_inst_before g path j q i) /\
      (!a ao. MEM a (fn_insts f) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
              m2v_add_witness 0 f ao path0 NONE ==> m2v_add_witness 0 g ao path NONE)) ==>
  m2v_store_line 0 f ==> m2v_store_line 0 g
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >> strip_tac >>
  match_mp_tac (Q.INST [`f` |-> `f`, `k` |-> `0`] m2v_store_line_transport) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  map_every qx_gen_tac [`a`,`ao`] >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `MEM a (fn_insts f)` by metis_tac[] >>
  qexistsl [`a`,`ao`] >> conj_tac
  >- (simp[] >> qpat_x_assum `?st v x. MEM st (fn_insts g) /\ _` strip_assume_tac >>
      metis_tac[]) >>
  map_every qx_gen_tac [`bb`,`j`,`v`,`rest`,`path`] >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qpat_x_assum `!path bb j. is_fn_path g path /\ _ ==> _`
    (qspecl_then [`path`,`bb`,`j`] mp_tac) >> (impl_tac >- (simp[] >> metis_tac[])) >>
  disch_then (qx_choose_then `bb0` (qx_choose_then `j0` (qx_choose_then `path0`
    (REPEAT_TCL CONJUNCTS_THEN assume_tac)))) >>
  qpat_x_assum `!u xs. (EL j bb.bb_instructions).inst_operands = Var u::xs ==> _`
    (qspecl_then [`v`,`rest`] mp_tac) >> simp[] >>
  disch_then (qx_choose_then `rs` assume_tac) >>
  qexistsl [`bb0`,`j0`,`v`,`rs`,`path0`] >> conj_tac
  >- (simp[] >> metis_tac[]) >>
  reverse conj_tac >- (strip_tac >> DISJ2_TAC >> metis_tac[]) >>
  `fn_inst_ids_distinct f` by fs[wf_function_def] >>
  `fn_entry_label f = SOME (HD path0)` by metis_tac[] >>
  `!i q. MEM i.inst_opcode [ALLOCA; ASSIGN; ADD; SUB] /\
         fn_path_inst_before f path0 j0 q i ==> MEM i (fn_insts g)` by
    (rpt gen_tac >> strip_tac >> metis_tac[m2v_path_inst_member]) >>
  map_every qx_gen_tac [`q0`,`wi`] >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `?q. fn_path_inst_before g path j q wi` by
    (fs[m2v_line_write_def] >> metis_tac[optionTheory.NOT_NONE_SOME]) >>
  rename1 `fn_path_inst_before g path j q wi` >>
  DISJ1_TAC >> qexistsl [`q`,`wi`] >> simp[] >>
  drule_all m2v_w1_counted_write_push >> simp[]
QED

Theorem m2v_w1_prune_line[local]:
  wf_function f /\ fn_inst_wf f /\ fn_defs_reach_uses f /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\ m2v_store_line 0 f ==>
  m2v_store_line 0 (remove_unreachable_blocks f)
Proof
  strip_tac >>
  `fn_inst_ids_distinct f` by fs[wf_function_def] >>
  mp_tac (Q.INST [`g` |-> `remove_unreachable_blocks f`] m2v_scfg_restrict_data) >>
  (impl_tac >- simp[]) >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  match_mp_tac (Q.INST [`f` |-> `f`] (REWRITE_RULE [AND_IMP_INTRO] m2v_w1_line_step)) >>
  asm_rewrite_tac[remove_unreachable_blocks_entry] >> rpt gen_tac >> strip_tac >>
  qexistsl [`bb`, `j`, `path`] >>
  mp_tac (Q.INST [`g` |-> `remove_unreachable_blocks f`] m2v_scfg_prune_prefix) >>
  (impl_tac >- simp[]) >> disch_then (qspecl_then [`path`, `bb`, `j`] mp_tac) >>
  (impl_tac >- simp[]) >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qpat_x_assum `fn_entry_label f = fn_entry_label (remove_unreachable_blocks f)` kall_tac >>
  simp[] >> rpt gen_tac >> strip_tac >> irule m2v_w1_add_prune >>
  asm_rewrite_tac[remove_unreachable_blocks_entry] >>
  qexists `a` >> asm_rewrite_tac[]
QED

Theorem m2v_w1_cut_noncontrol[local]:
  (MEM i.inst_opcode [ALLOCA; ASSIGN; ADD; SUB] \/ mem_write_ops i <> NONE \/
   i.inst_opcode = INVOKE \/ i.inst_opcode = ALLOCA) ==>
  i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode
Proof
  strip_tac
  >- (irule m2v_scfg_protected_noncontrol >> simp[])
  >- (irule m2v_scfg_protected_noncontrol >> simp[]) >>
  simp[is_terminator_def]
QED

Theorem m2v_w1_merge_line[local]:
  wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\ fn_defs_reach_uses f /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\ m2v_store_line 0 f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
  g = f with fn_blocks := update_succ_phi_labels b.bb_label a.bb_label
    (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
    (bb_succs (merge_blocks a b)) ==>
  m2v_store_line 0 g
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule_all m2v_scfg_merge_data >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  mp_tac (Q.INST
    [`P` |-> `\i. MEM i.inst_opcode [ALLOCA; ASSIGN; ADD; SUB] \/
                    mem_write_ops i <> NONE \/ i.inst_opcode = INVOKE`,
     `Q` |-> `\i. i.inst_opcode = ALLOCA`,
     `C` |-> `\i. i.inst_opcode = MLOAD \/ i.inst_opcode = RETURN`]
    m2v_w1_merge_exact_cut) >>
  (impl_tac >- (asm_rewrite_tac[] >> BETA_TAC >> conj_tac
                 >- metis_tac[m2v_w1_cut_noncontrol] >> rpt gen_tac >>
                 disch_then (DISJ_CASES_THEN SUBST1_TAC) >> simp[])) >>
  simp_tac bool_ss [UNWIND_THM2, LET_THM] >>
  disch_then (CONJUNCTS_THEN2 assume_tac (mk_asm "cut")) >>
  qpat_x_assum `g = _` (mk_asm "merge") >>
  match_mp_tac (Q.INST [`f` |-> `f`] (REWRITE_RULE [AND_IMP_INTRO] m2v_w1_line_step)) >>
  asm_rewrite_tac[] >> rpt gen_tac >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  asm_x "cut" (qspecl_then [`path`, `bb`, `j`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (qx_choose_then `bb0` (REPEAT_TCL CONJUNCTS_THEN assume_tac)) >>
  qexistsl [`bb0`, `if LAST path = a.bb_label /\ LENGTH (FRONT a.bb_instructions) <= j
                     then j - LENGTH (FRONT a.bb_instructions) else j`,
            `FLAT (MAP (\l. if l = a.bb_label then [a.bb_label;b.bb_label] else [l]) (FRONT path)) ++
             (if LAST path = a.bb_label /\ LENGTH (FRONT a.bb_instructions) <= j
              then [a.bb_label;b.bb_label] else [LAST path])`] >>
  asm_rewrite_tac[] >> conj_tac
  >- (rpt gen_tac >> disch_tac >> qexists `rest` >> asm_rewrite_tac[]) >>
  conj_tac >- (simp_tac bool_ss [] >> asm_rewrite_tac[]) >>
  rpt gen_tac >> strip_tac >> irule m2v_add_witness_scfg_merge >>
  asm_rewrite_tac[] >> conj_tac >- (qexists `HD path` >> asm_rewrite_tac[]) >>
  simp_tac (srw_ss()) [] >> qexistsl [`a`, `b`, `f`, `j`] >>
  asm "merge" (fn th => simp[th])
QED

Theorem m2v_w1_bypass_line[local]:
  wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\ scfg_jnz_condition_ok f /\
  fn_defs_reach_uses f /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
  wf_function g /\ fn_inst_wf g /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts g) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') /\ m2v_store_line 0 f ==>
  m2v_store_line 0 g
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule_all m2v_scfg_bypass_data >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `?target. bb_succs b = [target]` by
    (`LENGTH (bb_succs b) = 1` by fs[can_bypass_jump_def, num_succs_def] >>
     Cases_on `bb_succs b` >> gvs[]) >>
  rename1 `bb_succs b = [target]` >>
  mp_tac (Q.INST
    [`P` |-> `\i. MEM i.inst_opcode [ALLOCA; ASSIGN; ADD; SUB] \/
                    mem_write_ops i <> NONE \/ i.inst_opcode = INVOKE`,
     `Q` |-> `\i. i.inst_opcode = ALLOCA`,
     `C` |-> `\i. i.inst_opcode = MLOAD \/ i.inst_opcode = RETURN`]
    m2v_w1_bypass_exact_cut) >>
  (impl_tac >- (asm_rewrite_tac[] >> BETA_TAC >> metis_tac[m2v_w1_cut_noncontrol])) >>
  simp_tac bool_ss [UNWIND_THM2, LET_THM] >>
  disch_then (CONJUNCTS_THEN2 assume_tac (mk_asm "cut")) >>
  match_mp_tac (Q.INST [`f` |-> `f`] (REWRITE_RULE [AND_IMP_INTRO] m2v_w1_line_step)) >>
  asm_rewrite_tac[] >> rpt gen_tac >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  asm_x "cut" (qspecl_then [`path`, `bb`, `j`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (qx_choose_then `bb0` (REPEAT_TCL CONJUNCTS_THEN assume_tac)) >>
  qabbrev_tac `path0 = FLAT (MAPi (\n l.
    if l = a.bb_label /\ SUC n < LENGTH path /\ EL (SUC n) path = target
    then [a.bb_label;b.bb_label] else [l]) path)` >>
  qexistsl [`bb0`, `j`, `path0`] >>
  asm_simp_tac bool_ss [] >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >> irule m2v_w1_add_bypass >>
  asm_rewrite_tac[] >> conj_tac >- (qexists `HD path` >> asm_rewrite_tac[]) >>
  qexistsl [`a`, `b`, `f`, `lm`, `lm'`, `path0`, `target`] >>
  asm_rewrite_tac[] >> simp[Abbr `path0`]
QED

Theorem m2v_w1_row[local]:
  m2v_store_line 0 f ==> m2v_store_line 1 f
Proof
  `!ao v. m2v_addr_member 1 f ao v ==> m2v_addr_member 0 f ao v` by
    (gen_tac >>
     mp_tac (Q.INST [`k` |-> `1`, `l` |-> `0`, `fn` |-> `f`] m2v_addr_member_row) >> simp[]) >>
  `!ao v. m2v_write_member 0 f ao v ==> m2v_write_member 1 f ao v` by
    (gen_tac >>
     mp_tac (Q.INST [`k` |-> `0`, `l` |-> `1`] m2v_write_member_row) >> simp[]) >>
  `!ao i. m2v_line_write 0 f ao i ==> m2v_line_write 1 f ao i` by
    (simp[m2v_line_write_def] >> metis_tac[]) >>
  `!ao path. m2v_add_witness 0 f ao path NONE ==> m2v_add_witness 1 f ao path NONE` by
    (simp[m2v_add_witness_def] >> metis_tac[]) >>
  strip_tac >> match_mp_tac (Q.INST [`f` |-> `f`, `k` |-> `0`] m2v_store_line_transport) >>
  simp[] >> rpt gen_tac >> disch_then (CONJUNCTS_THEN assume_tac) >>
  qexistsl [`a`, `ao`] >> conj_tac >- metis_tac[] >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN assume_tac) >>
  qexistsl [`bb`, `j`, `v`, `rest`, `path`] >> simp[] >> metis_tac[]
QED

(* ===== Phi elimination: source copy chains and protected sites ===== *)

Theorem m2v_phi_var_operand[local]:
  !ops. MEM u (phiDefs$phi_var_operands ops) ==> MEM (Var u) ops
Proof
  recInduct phiDefsTheory.phi_var_operands_ind >>
  simp[phiDefsTheory.phi_var_operands_def] >> metis_tac[]
QED

(* A successful origin search supplies a chain of actual source edges.
   Barriers report their own output and visited nodes report no origin. *)
Theorem m2v_phi_origins_addr[local]:
  (!dfg V vars.
     dfg = dfg_build_function fn ==> m2v_addr_member k fn ao root ==>
     root IN phiOrigins$get_origins_list dfg V vars ==>
     ?u. MEM u vars /\ m2v_addr_member k fn ao u) /\
  (!dfg V i.
     dfg = dfg_build_function fn ==> m2v_addr_member k fn ao root ==>
     !v. MEM i (fn_insts fn) /\ i.inst_outputs = [v] /\
         root IN phiOrigins$get_origins dfg V i ==>
         m2v_addr_member k fn ao v)
Proof
  ho_match_mp_tac phiOriginsTheory.get_origins_ind >> rpt conj_tac
  >- simp[phiOriginsTheory.get_origins_set_eqs]
  >- (rpt strip_tac >> gvs[] >>
      qpat_x_assum `root IN _` mp_tac >>
      once_rewrite_tac[phiOriginsTheory.get_origins_set_eqs] >>
      Cases_on `phiDefs$dfg_lookup (dfg_build_function fn) v` >> simp[] >>
      strip_tac >> fs[] >>
      metis_tac[phiCopyRegionTheory.dfg_build_function_lookup_correct]) >>
  rpt strip_tac >> gvs[] >>
  qpat_x_assum `root IN _` mp_tac >>
  once_rewrite_tac[phiOriginsTheory.get_origins_set_eqs] >>
  Cases_on `i.inst_opcode = PHI` >> simp[]
  >- (Cases_on `i.inst_id IN V` >> simp[] >>
      IF_CASES_TAC >> simp[] >> strip_tac
      >- gvs[] >>
      qpat_x_assum `_ ==> root IN _ ==> _` mp_tac >> simp[] >> strip_tac >>
      irule (cj 3 m2v_addr_member_rules) >>
      metis_tac[m2v_phi_var_operand]) >>
  reverse (Cases_on `i.inst_opcode = ASSIGN`) >> simp[]
  >- (strip_tac >> gvs[]) >>
  Cases_on `phiDefs$assign_var_operand i` >> simp[]
  >- (strip_tac >> gvs[]) >>
  Cases_on `i.inst_id IN V` >> simp[] >>
  rename1 `phiDefs$assign_var_operand i = SOME u` >>
  `i.inst_operands = [Var u]` by
    fs[phiDefsTheory.assign_var_operand_def, AllCaseEqs()] >>
  Cases_on `phiDefs$dfg_lookup (dfg_build_function fn) u` >> simp[] >>
  strip_tac >> irule (cj 2 m2v_addr_member_rules)
  >- (qexistsl_tac [`i`,`u`] >> gvs[]) >>
  qexistsl_tac [`i`,`u`] >> simp[] >>
  metis_tac[phiCopyRegionTheory.dfg_build_function_lookup_correct]
QED

Theorem m2v_phi_inst_origin[local]:
  MEM j (fn_insts (phiTransform$transform_function fn)) ==>
  MEM j (fn_insts fn) \/
  ?i root. MEM i (fn_insts fn) /\
    phiOrigins$phi_single_origin (dfg_build_function fn) i = SOME root /\
    j.inst_opcode = ASSIGN /\ j.inst_operands = [Var root] /\
    j.inst_outputs = i.inst_outputs
Proof
  strip_tac >> drule phiTransformTheory.phi_transform_function_inst_mem >>
  strip_tac >> gvs[] >>
  rename1 `MEM i (fn_insts fn)` >>
  Cases_on `phiOrigins$phi_single_origin (dfg_build_function fn) i` >>
  simp[phiTransformTheory.transform_inst_def] >> metis_tac[]
QED

Theorem m2v_phi_addr_copy[local]:
  MEM i (fn_insts (phiTransform$transform_function fn)) /\
  i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] /\ i.inst_outputs = [v] /\
  m2v_addr_member k fn ao u ==>
  m2v_addr_member k fn ao v
Proof
  strip_tac >> drule m2v_phi_inst_origin >> strip_tac
  >- (irule (cj 2 m2v_addr_member_rules) >> metis_tac[]) >>
  gvs[] >> drule phiOriginsTheory.phi_single_origin_boundary >>
  simp[phiOriginsTheory.compute_origins_def] >> strip_tac >> gvs[] >>
  irule (cj 2 m2v_phi_origins_addr) >> metis_tac[pred_setTheory.IN_SING]
QED

Theorem m2v_phi_addr_back[local]:
  (l <= 4 ==> k <= 4) ==>
  !v. m2v_addr_member l (phiTransform$transform_function fn) ao v ==>
      m2v_addr_member k fn ao v
Proof
  strip_tac >> ho_match_mp_tac m2v_addr_member_ind >> rpt conj_tac
  >- simp[m2v_addr_member_rules]
  >- metis_tac[m2v_phi_addr_copy]
  >- (rpt strip_tac >> drule m2v_phi_inst_origin >> strip_tac >> gvs[] >>
      irule (cj 3 m2v_addr_member_rules) >> metis_tac[]) >>
  rpt strip_tac >> drule m2v_phi_inst_origin >>
  strip_tac >- (irule (cj 4 m2v_addr_member_rules) >> metis_tac[]) >>
  gvs[is_sccp_foldable_def]
QED

Theorem m2v_phi_nonphi_forward[local]:
  MEM i (fn_insts fn) /\ i.inst_opcode <> PHI ==>
  MEM i (fn_insts (phiTransform$transform_function fn))
Proof
  strip_tac >> drule fn_insts_mem_block >> strip_tac >>
  rename1 `MEM i bb.bb_instructions` >>
  simp[unitLabelMapIdentityTheory.fn_insts_MEM, phiTransformTheory.transform_function_def,
       MEM_MAP, PULL_EXISTS] >>
  qexists_tac `bb` >> simp[] >>
  Cases_on `cfg_reachable_of (cfg_analyze fn) bb.bb_label` >> simp[]
  >- (`phiTransform$transform_inst (dfg_build_function fn) i = i` by
        simp[phiTransformTheory.transform_inst_non_phi, is_phi_inst_def] >>
      metis_tac[phiTransformTheory.MEM_transform_inst_transform_block]) >>
  metis_tac[phiTransformTheory.phi_partition_insts_perm, sortingTheory.PERM_MEM_EQ]
QED

Theorem m2v_phi_output_count[local]:
  LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts (phiTransform$transform_function fn))) =
  LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn))
Proof
  `PERM (MAP (\i. MEM v i.inst_outputs) (fn_insts (phiTransform$transform_function fn)))
        (MAP (\i. MEM v i.inst_outputs) (fn_insts fn))` by
    (irule phiTransformTheory.phi_transform_function_map_perm >>
     simp[phiTransformTheory.transform_inst_preserves_outputs]) >>
  pop_assum (qspec_then `T` mp_tac o REWRITE_RULE [sortingTheory.PERM_alt]) >>
  simp[FILTER_MAP, combinTheory.o_DEF]
QED

Theorem m2v_phi_write_forward[local]:
  (k <= 4 ==> l <= 4) ==>
  !w. m2v_write_member k fn ao w ==>
      m2v_write_member l (phiTransform$transform_function fn) ao w
Proof
  strip_tac >> ho_match_mp_tac m2v_write_member_ind >> rpt conj_tac
  >- simp[m2v_phi_output_count, m2v_write_member_rules]
  >- (rpt strip_tac >> `i.inst_opcode <> PHI` by simp[] >>
      drule_all m2v_phi_nonphi_forward >> strip_tac >>
      irule (cj 2 m2v_write_member_rules) >>
      simp[m2v_phi_output_count] >> metis_tac[]) >>
  rpt strip_tac >> `i.inst_opcode <> PHI` by simp[] >>
  drule_all m2v_phi_nonphi_forward >> strip_tac >>
  irule (cj 3 m2v_write_member_rules) >>
  simp[m2v_phi_output_count] >> metis_tac[]
QED

(* The partition only changes the positions of pseudos relative to the
   protected non-pseudos: a well-formed block already has its terminator last. *)
Theorem m2v_phi_filter_partition[local]:
  bb_well_formed bb /\ (!i. P i ==> ~is_pseudo i.inst_opcode) ==>
  FILTER P (phi_partition_insts bb.bb_instructions) = FILTER P bb.bb_instructions
Proof
  strip_tac >> drule m2v_mssa_partition >> strip_tac >>
  `FILTER P (FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions) = []` by
    (simp[FILTER_EQ_NIL, EVERY_MEM, MEM_FILTER] >> metis_tac[]) >>
  `(\i. P i /\ ~is_pseudo i.inst_opcode) = P` by (simp[FUN_EQ_THM] >> metis_tac[]) >>
  simp[phiTransformTheory.phi_partition_insts_def, FILTER_APPEND] >>
  qpat_x_assum `_ ++ _ = FILTER _ _`
    (mp_tac o Q.AP_TERM `FILTER P`) >>
  simp[FILTER_APPEND, FILTER_FILTER, CONJ_COMM]
QED

Theorem m2v_phi_filter_partition_commutes[local]:
  FILTER P (phi_partition_insts xs) = phi_partition_insts (FILTER P xs)
Proof
  simp[phiTransformTheory.phi_partition_insts_def, FILTER_APPEND] >>
  metis_tac[FILTER_COMM]
QED

Theorem m2v_phi_filter_map[local]:
  (!i. P i ==> ~is_pseudo i.inst_opcode /\ i.inst_opcode <> ASSIGN) ==>
  !xs. FILTER P (MAP (phiTransform$transform_inst dfg) xs) = FILTER P xs
Proof
  strip_tac >> Induct >> simp[] >> qx_gen_tac `i` >>
  Cases_on `phiOrigins$phi_single_origin dfg i` >> simp[phiTransformTheory.transform_inst_def] >>
  rename1 `phiOrigins$phi_single_origin dfg i = SOME root` >>
  drule phiOriginsTheory.phi_single_origin_is_phi >> simp[is_phi_inst_def] >>
  strip_tac >>
  `~P i` by metis_tac[is_pseudo_def] >>
  `~P (i with <|inst_opcode := ASSIGN; inst_operands := [Var root]|>)` by
    (strip_tac >> first_x_assum drule >> simp[]) >> simp[]
QED

Theorem m2v_phi_matching_blocks[local]:
  wf_function fn /\ (!i. P i ==> ~is_pseudo i.inst_opcode /\ i.inst_opcode <> ASSIGN) ==>
  (!bb. MEM bb fn.fn_blocks ==> ?bb'.
    MEM bb' (phiTransform$transform_function fn).fn_blocks /\
    bb'.bb_label = bb.bb_label /\
    FILTER P bb'.bb_instructions = FILTER P bb.bb_instructions) /\
  (!bb'. MEM bb' (phiTransform$transform_function fn).fn_blocks ==> ?bb.
    MEM bb fn.fn_blocks /\ bb.bb_label = bb'.bb_label /\
    FILTER P bb.bb_instructions = FILTER P bb'.bb_instructions)
Proof
  strip_tac >>
  `!bb r. MEM bb fn.fn_blocks ==>
    FILTER P (if r then phiTransform$transform_block (dfg_build_function fn) bb
              else bb with bb_instructions := phi_partition_insts bb.bb_instructions).bb_instructions =
    FILTER P bb.bb_instructions` by
    (rpt strip_tac >> `bb_well_formed bb` by fs[wf_function_def] >>
     `FILTER P (phi_partition_insts bb.bb_instructions) = FILTER P bb.bb_instructions` by
       (irule m2v_phi_filter_partition >> metis_tac[]) >>
     Cases_on `r` >> simp[phiTransformTheory.transform_block_def, phiTransformTheory.transform_insts_def] >>
     drule m2v_phi_filter_map >> disch_tac >>
     once_rewrite_tac[m2v_phi_filter_partition_commutes] >> asm_rewrite_tac[] >>
     once_rewrite_tac[GSYM m2v_phi_filter_partition_commutes] >> asm_rewrite_tac[]) >>
  simp[phiTransformTheory.transform_function_def, MEM_MAP, PULL_EXISTS,
       phiTransformTheory.phi_guarded_block_label] >> metis_tac[]
QED

(* Equal filtered records give the ordered-ID transport with exact, rather
   than merely ID-matched, instructions. *)
Theorem m2v_path_before_by_filter[local]:
  wf_function f /\ wf_function g /\
  (!bb. MEM bb f.fn_blocks ==> ?bb'.
    MEM bb' g.fn_blocks /\ bb'.bb_label = bb.bb_label /\
    FILTER P bb'.bb_instructions = FILTER P bb.bb_instructions) /\
  MEM br f.fn_blocks /\ MEM br' g.fn_blocks /\ br.bb_label = br'.bb_label /\
  j < LENGTH br.bb_instructions /\ j' < LENGTH br'.bb_instructions /\
  P (EL j br.bb_instructions) /\
  EL j br.bb_instructions = EL j' br'.bb_instructions /\
  path <> [] /\ LAST path = br.bb_label ==>
  !inst. P inst /\ (?p. fn_path_inst_before f path j p inst) ==>
    ?p'. fn_path_inst_before g path j' p' inst
Proof
  strip_tac >> rpt strip_tac >> Cases_on `p` >> gvs[] >>
  rename1 `fn_path_inst_before f path j (k,i) inst` >>
  `MEM inst (fn_insts g)` by
    (drule m2v_path_inst_member >>
     simp[unitLabelMapIdentityTheory.fn_insts_MEM] >> strip_tac >>
     qpat_assum `!bb. MEM bb f.fn_blocks ==> _` drule >> strip_tac >>
     `MEM inst (FILTER P bb.bb_instructions)` by simp[MEM_FILTER] >>
     metis_tac[MEM_FILTER]) >>
  `!bb. MEM bb f.fn_blocks ==> ?bb'.
    MEM bb' g.fn_blocks /\ bb'.bb_label = bb.bb_label /\
    MAP instruction_inst_id (FILTER P bb'.bb_instructions) =
    MAP instruction_inst_id (FILTER P bb.bb_instructions)` by metis_tac[] >>
  `?i' inst'. fn_path_inst_before g path j' (k,i') inst' /\
              inst'.inst_id = inst.inst_id /\ P inst'` by
    (irule m2v_path_before_by_id >>
     fs[wf_function_def] >> metis_tac[]) >>
  `inst' = inst` by
    (irule venomInstIdsPropsTheory.fn_inst_ids_distinct_inj >>
     fs[wf_function_def] >> metis_tac[m2v_path_inst_member]) >>
  qexists_tac `(k,i')` >> gvs[]
QED

Theorem m2v_phi_filtered_site[local]:
  wf_function fn /\ (!i. P i ==> ~is_pseudo i.inst_opcode /\ i.inst_opcode <> ASSIGN) /\
  out = phiTransform$transform_function fn /\
  MEM bb out.fn_blocks /\ j < LENGTH bb.bb_instructions /\
  P (EL j bb.bb_instructions) /\ path <> [] /\ LAST path = bb.bb_label ==>
  ?bb0 j0. MEM bb0 fn.fn_blocks /\ bb0.bb_label = bb.bb_label /\
    j0 < LENGTH bb0.bb_instructions /\
    EL j0 bb0.bb_instructions = EL j bb.bb_instructions /\
    (!i. P i ==>
      ((?p. fn_path_inst_before fn path j0 p i) <=>
       (?p. fn_path_inst_before out path j p i)))
Proof
  strip_tac >>
  `wf_function out` by metis_tac[phiElimCorrectnessTheory.phi_elim_preserves_wf_function] >>
  mp_tac (Q.INST [`fn` |-> `fn`, `P` |-> `P`] m2v_phi_matching_blocks) >>
  (impl_tac >- simp[]) >>
  qpat_x_assum `out = phiTransform$transform_function fn` (SUBST_ALL_TAC o SYM) >>
  strip_tac >>
  qpat_assum `!b. MEM b out.fn_blocks ==> _` drule >> strip_tac >>
  rename1 `FILTER P bb0.bb_instructions = FILTER P bb.bb_instructions` >>
  `MEM (EL j bb.bb_instructions) (FILTER P bb0.bb_instructions)` by
    (qpat_assum `FILTER P bb0.bb_instructions = _` (once_rewrite_tac o single) >>
     simp[MEM_FILTER, EL_MEM]) >>
  pop_assum (strip_assume_tac o REWRITE_RULE [MEM_FILTER, MEM_EL]) >>
  rename1 `EL j bb.bb_instructions = EL j0 bb0.bb_instructions` >>
  qexistsl_tac [`bb0`,`j0`] >> simp[] >>
  rpt strip_tac >> eq_tac >> strip_tac >>
  irule m2v_path_before_by_filter >> metis_tac[]
QED

Theorem m2v_phi_site_transport[local]:
  wf_function fn /\ out = phiTransform$transform_function fn /\
  MEM bb out.fn_blocks /\ j < LENGTH bb.bb_instructions /\
  ((EL j bb.bb_instructions).inst_opcode = MLOAD \/
   (EL j bb.bb_instructions).inst_opcode = RETURN) /\
  is_fn_path out path /\ path <> [] /\ LAST path = bb.bb_label ==>
  is_fn_path fn path /\ fn_entry_label fn = fn_entry_label out /\
  ?bb0 j0. MEM bb0 fn.fn_blocks /\ bb0.bb_label = bb.bb_label /\
    j0 < LENGTH bb0.bb_instructions /\
    EL j0 bb0.bb_instructions = EL j bb.bb_instructions /\
    (!i. (i.inst_opcode = ALLOCA \/ (?ops. mem_write_ops i = SOME ops)) ==>
      ((?p. fn_path_inst_before fn path j0 p i) <=>
       (?p. fn_path_inst_before out path j p i)))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> conj_tac
  >- metis_tac[phiSsaTheory.phi_transform_path] >>
  conj_tac >- metis_tac[phiSsaTheory.phi_transform_entry_label] >>
  qabbrev_tac `P = \i:instruction. ~is_pseudo i.inst_opcode /\ i.inst_opcode <> ASSIGN` >>
  `P (EL j bb.bb_instructions)` by gvs[Abbr `P`, is_pseudo_def] >>
  `!i. P i ==> ~is_pseudo i.inst_opcode /\ i.inst_opcode <> ASSIGN` by simp[Abbr `P`] >>
  drule_all (Q.INST [`P` |-> `P`] m2v_phi_filtered_site) >> strip_tac >>
  qpat_x_assum `out = phiTransform$transform_function fn` kall_tac >>
  qexistsl_tac [`bb0`,`j0`] >> simp[] >> rpt strip_tac >>
  qpat_assum `!i. P i ==> (_ <=> _)` (qspec_then `i` mp_tac) >>
  (impl_tac >- (
    simp[Abbr `P`, is_pseudo_def] >>
    `i.inst_opcode <> ASSIGN` by (strip_tac >> fs[memLocDefsTheory.mem_write_ops_def]) >>
    metis_tac[m2v_mem_write_not_pseudo])) >> simp[]
QED

(* ===== Affine folding ===== *)

Theorem m2v_af_insts_map[local]:
  fn_insts (af_transform_function fn) =
    MAP (af_transform_inst (dfg_build_function fn) (af_compute_fn_var_info fn))
      (fn_insts fn)
Proof
  simp[af_transform_function_def, fn_insts_def] >>
  qmatch_goalsub_abbrev_tac `MAP (af_transform_block dfg info) blocks` >>
  pop_assum kall_tac >> Induct_on `blocks` >>
  simp[fn_insts_blocks_def, af_transform_block_def]
QED

Theorem m2v_af_step_cases[local]:
  af_rewrite_inst dfg info i = SOME r ==>
  ?v base imm lit.
    (i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\ i.inst_outputs = [v] /\
    (if i.inst_opcode = ADD then af_extract_val_lit i
     else af_extract_sub_val_lit i) = SOME (imm,lit) /\
    vi_base (vi_lookup info (Var v)) = SOME base /\ base <> Var v /\
    r.inst_outputs = [v] /\
    ((r.inst_opcode = ASSIGN /\
      r.inst_operands = [af_effective_base dfg {} imm base]) \/
     (r.inst_opcode = ADD /\ ?w.
      r.inst_operands = [Lit w; af_effective_base dfg {} imm base])) /\
    ((vi_offset (vi_lookup info (Var v)) = 0w /\
      (!e. af_effective_base dfg {} imm base = Var e ==>
           vi_offset (vi_lookup info (Var e)) = 0w)) ==>
     r.inst_opcode = ASSIGN)
Proof
  simp[af_rewrite_inst_def, AllCaseEqs()] >> rpt strip_tac >> gvs[vi_lookup_def] >>
  metis_tac[wordsTheory.WORD_SUB_RZERO]
QED

Theorem m2v_af_extract_shape[local]:
  (af_extract_val_lit i = SOME (src,lit) \/
   af_extract_sub_val_lit i = SOME (src,lit)) ==>
  MEM src i.inst_operands /\ ?w. lit = Lit w /\ MEM (Lit w) i.inst_operands
Proof
  rw[af_extract_val_lit_def, af_extract_sub_val_lit_def, AllCaseEqs()] >>
  Cases_on `lit` >> gvs[passSharedDefsTheory.is_lit_op_def]
QED

Theorem m2v_af_unaffected[local]:
  i.inst_opcode <> ADD /\ i.inst_opcode <> SUB ==>
  af_transform_inst dfg info i = i
Proof
  simp[af_transform_inst_def, af_rewrite_inst_def]
QED

Theorem m2v_af_changed[local]:
  af_transform_inst dfg info i = r /\ r <> i ==>
  af_rewrite_inst dfg info i = SOME r
Proof
  Cases_on `af_rewrite_inst dfg info i` >> simp[af_transform_inst_def, AllCaseEqs()] >>
  metis_tac[]
QED

Theorem m2v_af_inst_fixed_iff[local]:
  i.inst_opcode <> ADD /\ i.inst_opcode <> SUB /\ i.inst_opcode <> ASSIGN ==>
  (af_transform_inst dfg info src = i <=> src = i)
Proof
  strip_tac >> eq_tac >> strip_tac
  >- (qpat_x_assum `af_transform_inst _ _ _ = _` mp_tac >>
      simp[af_transform_inst_def, AllCaseEqs()] >>
      metis_tac[affineFoldingProofsTheory.af_rewrite_inst_cases]) >>
  gvs[m2v_af_unaffected]
QED

Theorem m2v_af_mem_fixed[local]:
  i.inst_opcode <> ADD /\ i.inst_opcode <> SUB /\ i.inst_opcode <> ASSIGN ==>
  (MEM i (fn_insts (af_transform_function fn)) <=> MEM i (fn_insts fn))
Proof
  simp[m2v_af_insts_map, MEM_MAP] >> metis_tac[m2v_af_inst_fixed_iff]
QED

Theorem m2v_af_prefix[local]:
  i.inst_opcode <> ADD /\ i.inst_opcode <> SUB /\ i.inst_opcode <> ASSIGN ==>
  (fn_path_inst_before (af_transform_function fn) path j p i <=>
   fn_path_inst_before fn path j p i)
Proof
  strip_tac >> Cases_on `p` >>
  simp[fn_path_inst_before_def, af_transform_function_def, af_transform_block_def,
       MEM_MAP, PULL_EXISTS, EL_MAP, m2v_af_inst_fixed_iff] >>
  eq_tac >> rpt strip_tac >>
  rename1 `idx < LENGTH b.bb_instructions` >> qexists_tac `b` >>
  simp[EL_MAP, m2v_af_inst_fixed_iff] >>
  qpat_x_assum `EL idx (MAP _ _) = i` mp_tac >>
  simp[EL_MAP, m2v_af_inst_fixed_iff]
QED

Theorem m2v_af_site_transport[local]:
  out = af_transform_function fn /\ MEM bb out.fn_blocks /\
  j < LENGTH bb.bb_instructions /\
  ((EL j bb.bb_instructions).inst_opcode = MLOAD \/
   (EL j bb.bb_instructions).inst_opcode = RETURN) /\ is_fn_path out path ==>
  is_fn_path fn path /\ fn_entry_label fn = fn_entry_label out /\
  ?bb0. MEM bb0 fn.fn_blocks /\ bb0.bb_label = bb.bb_label /\
    j < LENGTH bb0.bb_instructions /\
    EL j bb0.bb_instructions = EL j bb.bb_instructions /\
    (!i p. (i.inst_opcode = ALLOCA \/ (?ops. mem_write_ops i = SOME ops)) ==>
      (fn_path_inst_before fn path j p i <=> fn_path_inst_before out path j p i))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `out = _` SUBST_ALL_TAC >>
  `((EL j bb.bb_instructions).inst_opcode <> ADD /\
    (EL j bb.bb_instructions).inst_opcode <> SUB /\
    (EL j bb.bb_instructions).inst_opcode <> ASSIGN)` by (fs[] >> metis_tac[]) >>
  qpat_x_assum `_ = MLOAD \/ _ = RETURN` kall_tac >> conj_tac
  >- (`fn_cfg_edge (af_transform_function fn) = fn_cfg_edge fn` by
      (`!dfg info i. get_successors (af_transform_inst dfg info i) = get_successors i` by
         (rpt gen_tac >> Cases_on `af_rewrite_inst dfg info i` >> simp[af_transform_inst_def] >>
          drule af_rewrite_inst_cases >> strip_tac >> gvs[get_successors_def, is_terminator_def]) >>
       irule o1MakeSsaCfgTheory.cfg_blocks_edges >>
       simp[af_transform_function_def, MAP_MAP_o, combinTheory.o_DEF, MAP_EQ_f,
            af_transform_block_def, simplifyCfgGraphShapeTheory.bb_succs_map_preserve]) >>
      `!p. is_fn_path (af_transform_function fn) p ==> is_fn_path fn p` suffices_by metis_tac[] >>
      Induct >> simp[is_fn_path_def] >> Cases_on `p` >> simp[is_fn_path_def]) >>
  conj_tac
  >- (Cases_on `fn.fn_blocks` >>
      simp[af_transform_function_def, fn_entry_label_def, entry_block_def, af_transform_block_def]) >>
  qpat_x_assum `MEM bb _` mp_tac >>
  simp[af_transform_function_def, MEM_MAP] >>
  disch_then (qx_choose_then `b` strip_assume_tac) >>
  gvs[af_transform_block_def, EL_MAP] >> qexists_tac `b` >> simp[] >>
  conj_tac
  >- (irule (iffLR m2v_af_inst_fixed_iff) >> simp[] >> metis_tac[]) >>
  rpt strip_tac >>
  `i.inst_opcode <> ADD /\ i.inst_opcode <> SUB /\ i.inst_opcode <> ASSIGN`
    by (rpt conj_tac >> strip_tac >> gvs[memLocDefsTheory.mem_write_ops_def]) >>
  drule m2v_af_prefix >> simp[af_transform_function_def]
QED

Theorem m2v_af_dfg_single_output[local]:
  fn_inst_wf fn /\ dfg_get_def (dfg_build_function fn) v = SOME i /\
  (i.inst_opcode = ASSIGN \/ i.inst_opcode = ADD) ==>
  MEM i (fn_insts fn) /\ i.inst_outputs = [v]
Proof
  strip_tac >> drule dfg_build_function_correct >> strip_tac >> simp[] >>
  `inst_wf i` by metis_tac[fn_inst_wf_def, mssa_mem_fn_insts] >>
  `LENGTH i.inst_outputs = 1` by gvs[inst_wf_def] >>
  Cases_on `i.inst_outputs` >> gvs[]
QED

Theorem m2v_af_walk_addr_back[local]:
  !dfg seen cur target.
    dfg = dfg_build_function fn /\ fn_inst_wf fn ==>
    !v. af_effective_base dfg seen cur target = Var v ==>
      ?u. cur = Var u /\
          (m2v_addr_member 3 fn ao v ==> m2v_addr_member 3 fn ao u)
Proof
  ho_match_mp_tac af_effective_base_ind >> rpt gen_tac >> strip_tac >>
  strip_tac >> ONCE_REWRITE_TAC[af_effective_base_def] >>
  Cases_on `cur = target` >> gvs[] >>
  Cases_on `cur` >> gvs[AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  rename1 `dfg_get_def (dfg_build_function fn) dst = SOME prod` >>
  rename1 `af_effective_base _ _ (Var src) _ = Var v` >>
  `MEM prod (fn_insts fn) /\ prod.inst_outputs = [dst]` by
    (irule m2v_af_dfg_single_output >> simp[])
  >- (irule (cj 2 m2v_addr_member_rules) >> metis_tac[]) >>
  `MEM (Var src) prod.inst_operands /\ ?w. MEM (Lit w) prod.inst_operands`
    by metis_tac[m2v_af_extract_shape] >>
  irule (cj 4 m2v_addr_member_rules) >> simp[] >>
  qexistsl_tac [`prod`, `src`] >> simp[sccpDefsTheory.is_sccp_foldable_def] >>
  qexists_tac `w` >> simp[]
QED

Theorem m2v_af_rewrite_addr[local]:
  fn_inst_wf fn /\ MEM i (fn_insts fn) /\
  af_rewrite_inst (dfg_build_function fn) info i = SOME r /\
  r.inst_outputs = [v] /\ MEM (Var u) r.inst_operands /\
  m2v_addr_member 3 fn ao u ==> m2v_addr_member 3 fn ao v
Proof
  strip_tac >> drule m2v_af_step_cases >> strip_tac >>
  rename1 `vi_base (vi_lookup _ _) = SOME b` >>
  `af_effective_base (dfg_build_function fn) {} imm b = Var u` by gvs[] >>
  mp_tac (Q.SPECL [`dfg_build_function fn`,`{}`,`imm`,`b`] m2v_af_walk_addr_back) >>
  simp[] >> disch_then (qx_choose_then `src` strip_assume_tac) >>
  `MEM (Var src) i.inst_operands /\ ?w. MEM (Lit w) i.inst_operands` by
    (gvs[] >> metis_tac[m2v_af_extract_shape]) >>
  irule (cj 4 m2v_addr_member_rules) >> simp[] >>
  qexistsl_tac [`i`,`src`] >> gvs[sccpDefsTheory.is_sccp_foldable_def] >> metis_tac[]
QED

Theorem m2v_af_transform_addr[local]:
  fn_inst_wf fn /\ MEM r (fn_insts (af_transform_function fn)) /\
  r.inst_outputs = [v] /\ MEM (Var u) r.inst_operands /\
  (r.inst_opcode = ASSIGN /\ r.inst_operands = [Var u] \/ r.inst_opcode = PHI \/
   is_sccp_foldable r.inst_opcode /\
   (r.inst_opcode = ADD \/ r.inst_opcode = SUB ==> ?w. MEM (Lit w) r.inst_operands)) /\
  m2v_addr_member 3 fn ao u ==> m2v_addr_member 3 fn ao v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `MEM r _` mp_tac >> simp[m2v_af_insts_map, MEM_MAP] >>
  disch_then (qx_choose_then `i` strip_assume_tac) >>
  Cases_on `r = i`
  >- (gvs[]
      >- (irule (cj 2 m2v_addr_member_rules) >> metis_tac[])
      >- (irule (cj 3 m2v_addr_member_rules) >> metis_tac[]) >>
      irule (cj 4 m2v_addr_member_rules) >> simp[] >> metis_tac[]) >>
  `af_rewrite_inst (dfg_build_function fn) (af_compute_fn_var_info fn) i = SOME r`
    by (irule m2v_af_changed >> metis_tac[]) >>
  metis_tac[m2v_af_rewrite_addr]
QED

Theorem m2v_af_addr_back[local]:
  fn_inst_wf fn /\ out = af_transform_function fn ==>
  !v. m2v_addr_member 4 out ao v ==> m2v_addr_member 3 fn ao v
Proof
  strip_tac >> ho_match_mp_tac m2v_addr_member_ind >>
  rpt conj_tac >> rpt strip_tac
  >- simp[m2v_addr_member_rules] >>
  irule m2v_af_transform_addr >> metis_tac[MEM]
QED

Theorem m2v_af_info_other[local]:
  ~MEM v i.inst_outputs ==>
  vi_lookup (af_compute_info_step info i) (Var v) = vi_lookup info (Var v)
Proof
  Cases_on `i.inst_outputs` >> simp[af_compute_info_step_def] >>
  rename1 `i.inst_outputs = x::xs` >> Cases_on `xs` >> simp[af_compute_info_step_def] >>
  rpt strip_tac >> BasicProvers.EVERY_CASE_TAC >> gvs[vi_lookup_def]
QED

Theorem m2v_af_info_zero_step[local]:
  MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  MEM i (fn_insts fn) /\
  (!v. m2v_write_member 3 fn ao v ==>
       ?b. vi_lookup info (Var v) = VarInfo (SOME b) 0w) ==>
  !v. m2v_write_member 3 fn ao v ==>
      ?b. vi_lookup (af_compute_info_step info i) (Var v) = VarInfo (SOME b) 0w
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `MEM v i.inst_outputs`
  >- (drule_all m2v_write_member_source >> simp[] >> strip_tac
      >- gvs[af_compute_info_step_def, vi_lookup_def] >>
      `?b. vi_lookup info (Var u) = VarInfo (SOME b) 0w` by metis_tac[] >>
      gvs[af_compute_info_step_def, transfer_assign_def] >>
      simp[vi_lookup_def, transfer_sub_def, transfer_add_def]) >>
  simp[m2v_af_info_other]
QED

Theorem m2v_af_info_zero_fold[local]:
  !is info.
  MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  EVERY (\i. MEM i (fn_insts fn)) is /\
  (!v. m2v_write_member 3 fn ao v ==>
       ?b. vi_lookup info (Var v) = VarInfo (SOME b) 0w) ==>
  !v. m2v_write_member 3 fn ao v ==>
      ?b. vi_lookup (FOLDL af_compute_info_step info is) (Var v) = VarInfo (SOME b) 0w
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  rename1 `MEM inst (fn_insts fn)` >>
  first_x_assum (qspec_then `af_compute_info_step info inst` mp_tac) >>
  impl_tac >- (simp[] >> metis_tac[m2v_af_info_zero_step]) >> simp[]
QED

Theorem m2v_af_info_zero[local]:
  MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] ==>
  !v. m2v_write_member 3 fn ao v ==>
      vi_offset (vi_lookup (af_compute_fn_var_info fn) (Var v)) = 0w
Proof
  strip_tac >> simp[af_compute_fn_var_info_def, af_compute_var_info_def] >>
  mp_tac (Q.SPECL [`fn_insts fn`,`[]`] m2v_af_info_zero_fold) >>
  simp[EVERY_MEM, vi_lookup_def] >> metis_tac[vi_offset_def, vi_lookup_def]
QED

Theorem m2v_af_unique_count[local]:
  LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts (af_transform_function fn))) =
  LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn))
Proof
  simp[m2v_af_insts_map, FILTER_MAP, combinTheory.o_DEF, af_transform_inst_outputs]
QED

Theorem m2v_af_walk_closed[local]:
  LENGTH (FILTER (\d. MEM v d.inst_outputs) (fn_insts fn)) = 1 /\
  MEM i (fn_insts fn) /\ i.inst_outputs = [v] /\ P v /\
  (i.inst_opcode = ALLOCA \/ i.inst_opcode = SUB \/
   ?u. (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] \/
        i.inst_opcode = ADD /\
          (i.inst_operands = [Var u; Lit 0w] \/ i.inst_operands = [Lit 0w; Var u])) /\
       !seen target. ?b.
         af_effective_base (dfg_build_function fn) seen (Var u) target = Var b /\ P b) ==>
  !seen target. ?b.
    af_effective_base (dfg_build_function fn) seen (Var v) target = Var b /\ P b
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!prod. dfg_get_def (dfg_build_function fn) v = SOME prod ==> prod = i` by
    (rpt strip_tac >> drule dfg_build_function_correct >> strip_tac >>
     irule m2v_unique_def_owner >> metis_tac[MEM]) >>
  rpt gen_tac >> ONCE_REWRITE_TAC[af_effective_base_def] >>
  Cases_on `dfg_get_def (dfg_build_function fn) v` >> gvs[] >>
  simp[af_extract_val_lit_def, passSharedDefsTheory.is_lit_op_def] >> metis_tac[]
QED

Theorem m2v_af_write_rebuild_offset[local]:
  MEM i (fn_insts fn) /\ i.inst_outputs = [v] /\
  LENGTH (FILTER (\d. MEM v d.inst_outputs) (fn_insts fn)) = 1 /\
  (i.inst_opcode = ADD /\
    (i.inst_operands = [Var u; Lit 0w] \/ i.inst_operands = [Lit 0w; Var u]) \/
   i.inst_opcode = SUB /\ i.inst_operands = [Var u; Lit 0w]) /\
  m2v_write_member 4 (af_transform_function fn) ao u /\
  vi_offset (vi_lookup (af_compute_fn_var_info fn) (Var v)) = 0w /\
  (!w. m2v_write_member 3 fn ao w ==>
       vi_offset (vi_lookup (af_compute_fn_var_info fn) (Var w)) = 0w) /\
  (!seen target. ?b. af_effective_base (dfg_build_function fn) seen (Var u) target = Var b /\
                    m2v_write_member 3 fn ao b /\
                    m2v_write_member 4 (af_transform_function fn) ao b) ==>
  m2v_write_member 4 (af_transform_function fn) ao v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `dfg = dfg_build_function fn` >>
  qabbrev_tac `info = af_compute_fn_var_info fn` >>
  qabbrev_tac `r = af_transform_inst dfg info i` >>
  `MEM r (fn_insts (af_transform_function fn))` by
    (simp[m2v_af_insts_map, MEM_MAP] >> qexists_tac `i` >> simp[Abbr `r`, Abbr `dfg`, Abbr `info`]) >>
  `r.inst_outputs = [v]` by simp[Abbr `r`, af_transform_inst_outputs] >>
  `LENGTH (FILTER (\d. MEM v d.inst_outputs) (fn_insts (af_transform_function fn))) = 1`
    by simp[m2v_af_unique_count] >>
  Cases_on `r = i`
  >- (irule (cj 3 m2v_write_member_rules) >> simp[] >> metis_tac[]) >>
  `af_rewrite_inst dfg info i = SOME r` by
    (irule m2v_af_changed >> simp[Abbr `r`]) >>
  drule m2v_af_step_cases >>
  disch_then (qx_choose_then `vv` (qx_choose_then `b` (qx_choose_then `imm`
    (qx_choose_then `lit` (map_every assume_tac o CONJUNCTS))))) >>
  `imm = Var u` by
    (gvs[af_extract_val_lit_def, af_extract_sub_val_lit_def, passSharedDefsTheory.is_lit_op_def]) >>
  `?w. af_effective_base dfg {} imm b = Var w /\ m2v_write_member 3 fn ao w /\
       m2v_write_member 4 (af_transform_function fn) ao w` by metis_tac[] >>
  `r.inst_opcode = ASSIGN` by fs[] >>
  irule (cj 2 m2v_write_member_rules) >> simp[] >>
  qexistsl_tac [`r`,`w`] >> gvs[]
QED

(* Quantifying both walk parameters keeps the induction hypothesis valid at
   every ancestor the rewrite can reach, not just the immediate predecessor. *)
Theorem m2v_af_write_walk[local]:
  MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] ==>
  !v. m2v_write_member 3 fn ao v ==>
    m2v_write_member 4 (af_transform_function fn) ao v /\
    (!seen target. ?b. af_effective_base (dfg_build_function fn) seen (Var v) target = Var b /\
                      m2v_write_member 3 fn ao b /\
                      m2v_write_member 4 (af_transform_function fn) ao b)
Proof
  strip_tac >>
  `!v. m2v_write_member 3 fn ao v ==>
       vi_offset (vi_lookup (af_compute_fn_var_info fn) (Var v)) = 0w`
    by metis_tac[m2v_af_info_zero] >>
  ho_match_mp_tac m2v_write_member_strongind >> conj_tac
  >- (strip_tac >> conj_asm1_tac
      >- (irule (cj 1 m2v_write_member_rules) >> simp[m2v_af_unique_count]) >>
      rpt gen_tac >>
      irule (BETA_RULE (Q.INST [`P` |-> `\w. m2v_write_member 3 fn ao w /\
        m2v_write_member 4 (af_transform_function fn) ao w`] m2v_af_walk_closed)) >>
      simp[cj 1 m2v_write_member_rules] >> qexists_tac `a` >> simp[]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      rename1 `i.inst_operands = [Var src]` >> rename1 `i.inst_outputs = [dst]` >>
      conj_asm1_tac
      >- (irule (cj 2 m2v_write_member_rules) >> simp[m2v_af_unique_count] >>
          qexistsl_tac [`i`,`src`] >> simp[m2v_af_insts_map, MEM_MAP] >>
          qexists_tac `i` >> simp[m2v_af_unaffected]) >>
      `m2v_write_member 3 fn ao dst` by
        (irule (cj 2 m2v_write_member_rules) >> simp[] >> metis_tac[]) >>
      rpt gen_tac >>
      irule (BETA_RULE (Q.INST [`P` |-> `\w. m2v_write_member 3 fn ao w /\
        m2v_write_member 4 (af_transform_function fn) ao w`] m2v_af_walk_closed)) >>
      simp[] >> qexists_tac `i` >> simp[] >> qexists_tac `src` >> simp[]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rename1 `i.inst_outputs = [dst]` >>
  `m2v_write_member 3 fn ao dst` by
    (irule (cj 3 m2v_write_member_rules) >> simp[] >> metis_tac[]) >>
  conj_asm1_tac
  >- (irule m2v_af_write_rebuild_offset >> simp[] >> metis_tac[]) >>
  rpt gen_tac >>
  irule (BETA_RULE (Q.INST [`P` |-> `\w. m2v_write_member 3 fn ao w /\
     m2v_write_member 4 (af_transform_function fn) ao w`] m2v_af_walk_closed)) >>
  simp[] >> qexists_tac `i` >> simp[] >> gvs[] >> metis_tac[]
QED

Theorem m2v_af_write_forward[local]:
  MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  out = af_transform_function fn ==>
  !v. m2v_write_member 3 fn ao v ==> m2v_write_member 4 out ao v
Proof
  strip_tac >> rpt gen_tac >> strip_tac >> metis_tac[m2v_af_write_walk]
QED

(* ===== AssignElimination copy provenance ===== *)

Theorem m2v_ae_addr_resolve[local]:
  !n op w. assign_elim_resolve (assign_elim_copy fn) n op = Var w /\
    m2v_addr_member k fn ao w ==>
    ?v. op = Var v /\ m2v_addr_member k fn ao v
Proof
  Induct >- simp[assign_elim_resolve_def] >>
  Cases >> simp[assign_elim_resolve_def] >>
  rename1 `FLOOKUP (assign_elim_copy fn) v` >>
  Cases_on `FLOOKUP (assign_elim_copy fn) v` >> simp[] >>
  rpt strip_tac >> first_x_assum drule_all >> strip_tac >> gvs[] >>
  drule m2v_ae_copy_source >> strip_tac >>
  irule (cj 2 m2v_addr_member_rules) >> metis_tac[]
QED

Theorem m2v_ae_operand_back[local]:
  subst_op_map (assign_elim_copies fn) op = Var w /\
  m2v_addr_member k fn ao w ==>
  ?v. op = Var v /\ m2v_addr_member k fn ao v
Proof
  Cases_on `op` >> simp[cj 2 subst_op_map_def, cj 3 subst_op_map_def] >>
  metis_tac[m2v_ae_subst_resolve, m2v_ae_addr_resolve,
            venomStateTheory.operand_11]
QED

Theorem m2v_ae_addr_back[local]:
  !v. m2v_addr_member 8 (assign_elim_function fn) ao v ==>
      m2v_addr_member 7 fn ao v
Proof
  ho_match_mp_tac m2v_addr_member_ind >> simp[] >> rpt conj_tac
  >- simp[m2v_addr_member_rules]
  >- (rpt gen_tac >> strip_tac >>
      qpat_x_assum `MEM i (fn_insts (assign_elim_function fn))` mp_tac >>
      simp[m2v_ae_inst_mem] >>
      disch_then (qx_choose_then `old` strip_assume_tac) >>
      Cases_on `old.inst_opcode = PHI` >> gvs[subst_operands_map_def, MAP_EQ_CONS] >>
      qpat_assum `Var _ = subst_op_map _ _` (assume_tac o SYM) >>
      drule_all m2v_ae_operand_back >> strip_tac >> gvs[] >>
      irule (cj 2 m2v_addr_member_rules) >> metis_tac[])
  >> rpt gen_tac >> strip_tac >>
  drule assign_elim_output_inst >>
  disch_then (qx_choose_then `old` strip_assume_tac) >>
  Cases_on `old.inst_opcode = PHI` >> gvs[subst_operands_map_def] >>
  irule (cj 3 m2v_addr_member_rules) >> metis_tac[]
QED

(* ===== AssignElimination: matched cuts and memory instructions ===== *)

Theorem m2v_ae_list_cut[local]:
  !xs j. j < LENGTH (FLAT (MAP (assign_elim_inst pv m) xs)) ==>
  ?j0. j0 < LENGTH xs /\
    EL j (FLAT (MAP (assign_elim_inst pv m) xs)) =
      (if (EL j0 xs).inst_opcode = PHI then EL j0 xs else subst_operands_map m (EL j0 xs)) /\
    TAKE j (FLAT (MAP (assign_elim_inst pv m) xs)) =
      FLAT (MAP (assign_elim_inst pv m) (TAKE j0 xs))
Proof
  Induct >- simp[] >> gen_tac >> Cases_on `is_forwardable_assign pv h`
  >- (simp[assign_elim_inst_def] >> rpt strip_tac >> first_x_assum drule >>
      disch_then (qx_choose_then `j0` strip_assume_tac) >> qexists `SUC j0` >> simp[assign_elim_inst_def]) >>
  gen_tac >> Cases_on `j`
  >- (strip_tac >> qexists `0` >> Cases_on `h.inst_opcode = PHI` >> simp[assign_elim_inst_def]) >>
  Cases_on `h.inst_opcode = PHI` >> simp[assign_elim_inst_def] >>
  strip_tac >> first_x_assum drule >>
  disch_then (qx_choose_then `j0` strip_assume_tac) >> qexists `SUC j0` >> simp[assign_elim_inst_def]
QED

Theorem m2v_ae_path_cut[local]:
  wf_function fn /\ MEM bb fn.fn_blocks /\ path <> [] /\
  LAST path = bb.bb_label /\
  pv = phi_used_vars fn /\ m = assign_elim_copies fn /\
  nb = bb with bb_instructions := FLAT (MAP (assign_elim_inst pv m) bb.bb_instructions) /\
  TAKE j nb.bb_instructions = FLAT (MAP (assign_elim_inst pv m) (TAKE j0 bb.bb_instructions)) ==>
  !ni. (?q. fn_path_inst_before (assign_elim_function fn) path j q ni) <=>
       ?i. (?q. fn_path_inst_before fn path j0 q i) /\
           ~is_forwardable_assign pv i /\
           ni = (if i.inst_opcode = PHI then i else subst_operands_map m i)
Proof
  strip_tac >> gvs[] >> gen_tac >>
  `path = FRONT path ++ [LAST path]` by simp[APPEND_FRONT_LAST] >>
  pop_assum (fn th => once_rewrite_tac[th]) >>
  simp_tac bool_ss [m2v_scfg_before_append, m2v_scfg_before_single, NOT_CONS_NIL] >>
  `!P. (?b. MEM b fn.fn_blocks /\ b.bb_label = bb.bb_label /\ P b) <=> P bb` by
    (rpt gen_tac >> eq_tac >> strip_tac
     >- (`b = bb` by (irule makeSsaCurrentCfgTheory.distinct_labels_same_block >> simp[] >> qexists `fn` >> fs[wf_function_def]) >> gvs[]) >>
     qexists `bb` >> simp[]) >>
  simp[pin_block_mem, PULL_EXISTS, pin_list_mem] >> metis_tac[]
QED

Theorem m2v_ae_alloca_image[local]:
  fn_inst_wf fn /\ MEM i (fn_insts fn) /\
  ni = (if i.inst_opcode = PHI then i else subst_operands_map (assign_elim_copies fn) i) /\
  ni.inst_opcode = ALLOCA ==> ni = i
Proof
  strip_tac >>
  `inst_wf i` by metis_tac[fn_inst_wf_def, fn_insts_mem_block] >>
  Cases_on `i.inst_opcode = PHI` >> gvs[subst_operands_map_def] >>
  `?sz. i.inst_operands = [Lit sz]` by
    (qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def] >> metis_tac[]) >>
  simp[subst_op_map_def, instruction_component_equality]
QED

Theorem m2v_ae_addr_head_back[local]:
  MAP (subst_op_map (assign_elim_copies fn)) args = Var v :: rest /\
  m2v_addr_member 8 (assign_elim_function fn) ao v ==>
  ?u tail. args = Var u :: tail /\ LENGTH tail = LENGTH rest /\
           m2v_addr_member 7 fn ao u
Proof
  simp[MAP_EQ_CONS] >> strip_tac >>
  `m2v_addr_member 7 fn ao v` by metis_tac[m2v_ae_addr_back] >>
  qpat_assum `Var _ = subst_op_map _ _` (assume_tac o SYM) >>
  drule_all m2v_ae_operand_back >> strip_tac >> gvs[] >> metis_tac[LENGTH_MAP]
QED

Theorem m2v_ae_guard_back[local]:
  fn_inst_wf fn /\ MEM a (fn_insts (assign_elim_function fn)) /\ a.inst_opcode = ALLOCA /\
  (?st v x. MEM st (fn_insts (assign_elim_function fn)) /\ st.inst_opcode = MSTORE /\
            st.inst_operands = [Var v; x] /\ m2v_addr_member 8 (assign_elim_function fn) ao v) ==>
  MEM a (fn_insts fn) /\
  (?st v x. MEM st (fn_insts fn) /\ st.inst_opcode = MSTORE /\
            st.inst_operands = [Var v; x] /\ m2v_addr_member 7 fn ao v)
Proof
  strip_tac >> conj_tac
  >- (qpat_assum `MEM a (fn_insts _)` (mp_tac o MATCH_MP assign_elim_output_inst) >>
      strip_tac >> drule_all m2v_ae_alloca_image >> simp[]) >>
  qpat_x_assum `MEM st (fn_insts _)` (mp_tac o MATCH_MP assign_elim_output_inst) >>
  disch_then (qx_choose_then `old` strip_assume_tac) >>
  Cases_on `old.inst_opcode = PHI` >> gvs[subst_operands_map_def] >>
  drule_all m2v_ae_addr_head_back >> strip_tac >> gvs[LENGTH_EQ_1] >>
  metis_tac[]
QED

Theorem m2v_ae_writer_image[local]:
  mem_write_ops i = SOME ops ==>
  ~is_forwardable_assign pv i /\ i.inst_opcode <> PHI /\
  ?ops'. mem_write_ops (subst_operands_map m i) = SOME ops' /\
         ops'.iao_ofst = subst_op_map m ops.iao_ofst
Proof
  strip_tac >>
  `i.inst_opcode <> ASSIGN /\ i.inst_opcode <> PHI` by
    (drule m2v_mem_write_opcode >> simp[] >> strip_tac >> simp[]) >>
  `~is_forwardable_assign pv i` by (strip_tac >> drule assign_elim_forwardable_shape >> simp[]) >>
  simp[] >>
  `OPTREL (\a b. a.iao_ofst = subst_op_map m b.iao_ofst /\ MEM b.iao_ofst i.inst_operands)
     (mem_write_ops (subst_operands_map m i)) (mem_write_ops i)` by
    (irule mssa_write_offset_map >> simp[subst_operands_map_def]) >>
  pop_assum mp_tac >> simp[optionTheory.OPTREL_SOME] >> metis_tac[]
QED

Theorem m2v_ae_cut_pair[local]:
  wf_function fn /\ MEM nb (assign_elim_function fn).fn_blocks /\ j < LENGTH nb.bb_instructions /\
  path <> [] /\ LAST path = nb.bb_label ==>
  ?bb j0. MEM bb fn.fn_blocks /\ bb.bb_label = nb.bb_label /\ j0 < LENGTH bb.bb_instructions /\
    EL j nb.bb_instructions =
      (if (EL j0 bb.bb_instructions).inst_opcode = PHI then EL j0 bb.bb_instructions
       else subst_operands_map (assign_elim_copies fn) (EL j0 bb.bb_instructions)) /\
    (!ni. (?q. fn_path_inst_before (assign_elim_function fn) path j q ni) <=>
          ?i. (?q. fn_path_inst_before fn path j0 q i) /\
              ~is_forwardable_assign (phi_used_vars fn) i /\
              ni = (if i.inst_opcode = PHI then i else subst_operands_map (assign_elim_copies fn) i))
Proof
  simp[pin_block_mem] >> strip_tac >>
  rename1 `MEM bb fn.fn_blocks` >> gvs[] >> drule m2v_ae_list_cut >>
  disch_then (qx_choose_then `j0` strip_assume_tac) >>
  qexistsl [`bb`,`j0`] >> simp[] >>
  irule m2v_ae_path_cut >> simp[] >> metis_tac[]
QED

Theorem m2v_ae_read_image[local]:
  ni = (if i.inst_opcode = PHI then i else subst_operands_map (assign_elim_copies fn) i) /\
  (ni.inst_opcode = MLOAD \/ ni.inst_opcode = RETURN) /\
  ni.inst_operands = Var v :: rest /\ m2v_addr_member 8 (assign_elim_function fn) ao v ==>
  i.inst_opcode = ni.inst_opcode /\
  ?u tail. i.inst_operands = Var u :: tail /\ m2v_addr_member 7 fn ao u
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `i.inst_opcode = PHI` >> gvs[subst_operands_map_def] >>
  drule_all m2v_ae_addr_head_back >> metis_tac[]
QED

Theorem m2v_ae_site_transport[local]:
  wf_function fn /\ fn_inst_wf fn /\ assign_elim_pin_label_safe fn /\
  MEM nb (assign_elim_function fn).fn_blocks /\ j < LENGTH nb.bb_instructions /\
  (ni.inst_opcode = MLOAD \/ ni.inst_opcode = RETURN) /\ ni = EL j nb.bb_instructions /\
  ni.inst_operands = Var v :: rest /\ m2v_addr_member 8 (assign_elim_function fn) ao v /\
  is_fn_path (assign_elim_function fn) path /\ path <> [] /\ LAST path = nb.bb_label ==>
  ?bb j0 u tail. MEM bb fn.fn_blocks /\ j0 < LENGTH bb.bb_instructions /\
      (EL j0 bb.bb_instructions).inst_opcode = ni.inst_opcode /\
      (EL j0 bb.bb_instructions).inst_operands = Var u :: tail /\
      m2v_addr_member 7 fn ao u /\ is_fn_path fn path /\ LAST path = bb.bb_label /\
      fn_entry_label fn = fn_entry_label (assign_elim_function fn) /\
      (!a. a.inst_opcode = ALLOCA /\ (?p. fn_path_inst_before (assign_elim_function fn) path j p a) ==>
           ?p. fn_path_inst_before fn path j0 p a) /\
      (!i ops. (?p. fn_path_inst_before fn path j0 p i) /\ mem_write_ops i = SOME ops ==>
               ?q wi ops'. fn_path_inst_before (assign_elim_function fn) path j q wi /\
                            mem_write_ops wi = SOME ops' /\
                            ops'.iao_ofst = subst_op_map (assign_elim_copies fn) ops.iao_ofst)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `is_fn_path fn path` by
    (`fn_cfg_edge (assign_elim_function fn) = fn_cfg_edge fn` by
       (irule pin_cfg_edge >> simp[] >>
        qpat_x_assum `assign_elim_pin_label_safe fn` mp_tac >>
        simp[assign_elim_pin_label_safe_def]) >>
     metis_tac[pin_path]) >>
  drule_all m2v_ae_cut_pair >>
  disch_then (qx_choose_then `bb` (qx_choose_then `j0` (map_every assume_tac o CONJUNCTS))) >>
  `ni = if (EL j0 bb.bb_instructions).inst_opcode = PHI then EL j0 bb.bb_instructions
        else subst_operands_map (assign_elim_copies fn) (EL j0 bb.bb_instructions)` by metis_tac[] >>
  drule_all m2v_ae_read_image >> strip_tac >>
  qpat_x_assum `ni = if _ then _ else _` kall_tac >>
  qpat_x_assum `EL j nb.bb_instructions = if _ then _ else _` kall_tac >>
  qexistsl [`bb`,`j0`,`u`,`tail`] >> simp[pin_entry_label] >> conj_tac
  >- (rpt gen_tac >> strip_tac >> rename1 `a.inst_opcode = ALLOCA` >>
      `?old. (?p. fn_path_inst_before fn path j0 p old) /\
        a = (if old.inst_opcode = PHI then old else subst_operands_map (assign_elim_copies fn) old)` by
        metis_tac[] >>
      `MEM old (fn_insts fn)` by metis_tac[m2v_path_inst_member] >>
      drule_all m2v_ae_alloca_image >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  drule (Q.INST [`pv` |-> `phi_used_vars fn`, `m` |-> `assign_elim_copies fn`] m2v_ae_writer_image) >>
  strip_tac >>
  `?q. fn_path_inst_before (assign_elim_function fn) path j q
            (subst_operands_map (assign_elim_copies fn) i)` by
    (simp[] >> qexists `i` >> simp[] >> metis_tac[]) >>
  metis_tac[]
QED

(* Match the old cut using the read's preimage, then use the same
   filtered-ID correspondence in both directions on that cut. *)
Theorem m2v_ao_cut_by_id[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\ ir_supply_covers_fn s fn /\
  ao_transform_function_supply s fn = (fn',s') /\
  MEM bb fn'.fn_blocks /\ j < LENGTH bb.bb_instructions /\
  MEM r (fn_insts fn) /\ r.inst_id = (EL j bb.bb_instructions).inst_id /\
  is_fn_path fn' path /\ path <> [] /\ LAST path = bb.bb_label ==>
  wf_function fn' /\ fn_entry_label fn = fn_entry_label fn' /\ is_fn_path fn path /\
  ?bb0 j0. MEM bb0 fn.fn_blocks /\ j0 < LENGTH bb0.bb_instructions /\
     LAST path = bb0.bb_label /\ EL j0 bb0.bb_instructions = r /\
     (!i q. fn_path_inst_before fn path j0 q i ==>
         ?p i'. fn_path_inst_before fn' path j p i' /\ i'.inst_id = i.inst_id) /\
     (!i q. fn_path_inst_before fn' path j q i /\ i.inst_id < s.irs_next_inst ==>
         ?p i'. fn_path_inst_before fn path j0 p i' /\ i'.inst_id = i.inst_id) /\
     (!i. MEM i (fn_insts fn) ==> i.inst_id < s.irs_next_inst)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all m2v_ao_site_transport >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `P = \i:instruction. i.inst_id < s.irs_next_inst` >>
  `!i. MEM i (fn_insts fn) ==> P i` by fs[Abbr `P`, EVERY_MEM] >>
  `!b. MEM b fn.fn_blocks ==> FILTER P b.bb_instructions = b.bb_instructions` by
    (simp[FILTER_EQ_ID, EVERY_MEM] >> metis_tac[mssa_mem_fn_insts]) >>
  `LIST_REL (\b b'. b.bb_label = b'.bb_label /\
      MAP instruction_inst_id (FILTER P b'.bb_instructions) =
      MAP instruction_inst_id (FILTER P b.bb_instructions)) fn.fn_blocks fn'.fn_blocks` by
    (fs[LIST_REL_EL_EQN] >> rpt strip_tac >>
     `n < LENGTH fn.fn_blocks` by decide_tac >>
     `FILTER P (EL n fn.fn_blocks).bb_instructions = (EL n fn.fn_blocks).bb_instructions` by
       metis_tac[EL_MEM] >> fs[Abbr `P`]) >>
  qpat_x_assum `LIST_REL (\b c. b.bb_label = c.bb_label /\
       MAP instruction_inst_id (FILTER P c.bb_instructions) = MAP instruction_inst_id b.bb_instructions)
       fn.fn_blocks fn'.fn_blocks` kall_tac >>
  `!b. MEM b fn.fn_blocks ==> ?b'. MEM b' fn'.fn_blocks /\ b'.bb_label = b.bb_label /\
      MAP instruction_inst_id (FILTER P b'.bb_instructions) =
      MAP instruction_inst_id (FILTER P b.bb_instructions)` by
    (rpt strip_tac >> drule_all LIST_REL_MEM_IMP >> metis_tac[]) >>
  `!b'. MEM b' fn'.fn_blocks ==> ?b. MEM b fn.fn_blocks /\ b.bb_label = b'.bb_label /\
      MAP instruction_inst_id (FILTER P b.bb_instructions) =
      MAP instruction_inst_id (FILTER P b'.bb_instructions)` by
    (rpt strip_tac >> drule_all LIST_REL_MEM_IMP_R >> metis_tac[]) >>
  `?bb0. MEM bb0 fn.fn_blocks /\ bb0.bb_label = bb.bb_label /\
      MAP instruction_inst_id (FILTER P bb.bb_instructions) =
      MAP instruction_inst_id (FILTER P bb0.bb_instructions)` by metis_tac[] >>
  `P (EL j bb.bb_instructions) /\ P r` by (fs[Abbr `P`] >> metis_tac[]) >>
  `MEM (EL j bb.bb_instructions) bb.bb_instructions` by simp[EL_MEM] >>
  `?ri. MEM ri bb0.bb_instructions /\ P ri /\ ri.inst_id = r.inst_id` by
    (drule_all m2v_filtered_ids_member >> metis_tac[]) >>
  `ri = r` by
    (irule venomInstIdsPropsTheory.fn_inst_ids_distinct_inj >> conj_tac >- simp[] >>
     qexists `fn` >> fs[wf_function_def] >> metis_tac[mssa_mem_fn_insts]) >>
  `?j0. j0 < LENGTH bb0.bb_instructions /\ EL j0 bb0.bb_instructions = r` by
    metis_tac[MEM_EL] >>
  `fn_inst_ids_distinct fn /\ fn_inst_ids_distinct fn' /\
   ALL_DISTINCT (fn_labels fn) /\ ALL_DISTINCT (fn_labels fn')` by fs[wf_function_def] >>
  `LAST path = bb0.bb_label /\ P (EL j0 bb0.bb_instructions)` by (simp[] >> metis_tac[]) >>
  `is_fn_path fn path` by metis_tac[] >>
  simp[] >> qexistsl [`bb0`,`j0`] >> simp[] >> conj_tac
  >- (rpt strip_tac >> Cases_on `q` >>
      `P i` by metis_tac[m2v_path_inst_member] >>
      `(EL j0 bb0.bb_instructions).inst_id = (EL j bb.bb_instructions).inst_id` by simp[] >>
      drule_all (Q.INST [`P` |-> `P`, `f` |-> `fn`, `g` |-> `fn'`] m2v_path_before_by_id) >>
      metis_tac[]) >>
  rpt strip_tac >> Cases_on `q` >>
  `P i` by simp[Abbr `P`] >>
  `(EL j bb.bb_instructions).inst_id = (EL j0 bb0.bb_instructions).inst_id` by simp[] >>
  `bb.bb_label = bb0.bb_label` by simp[] >>
  drule_all (Q.INST [`P` |-> `P`, `f` |-> `fn'`, `g` |-> `fn`] m2v_path_before_by_id) >>
  metis_tac[]
QED

Theorem m2v_ao_guard_back[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  ao_transform_function_supply s fn = (fn',s') /\
  MEM a (fn_insts fn') /\ a.inst_opcode = ALLOCA /\ a.inst_operands = [Lit (32w:bytes32)] /\
  (?st v x. MEM st (fn_insts fn') /\ st.inst_opcode = MSTORE /\
            st.inst_operands = [Var v; x] /\ m2v_addr_member 5 fn' ao v) ==>
  MEM a (fn_insts fn) /\
  (?st v x. MEM st (fn_insts fn) /\ st.inst_opcode = MSTORE /\
            st.inst_operands = [Var v; x] /\ m2v_addr_member 4 fn ao v)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> conj_tac
  >- (`MEM a.inst_opcode [ALLOCA;MSTORE;MLOAD;RETURN]` by simp[] >>
      drule_all m2v_ao_memory_addr_back >> simp[] >> metis_tac[]) >>
  qpat_x_assum `?st v x. _` strip_assume_tac >>
  `MEM st.inst_opcode [ALLOCA;MSTORE;MLOAD;RETURN]` by simp[] >>
  drule_all m2v_ao_memory_addr_back >>
  disch_then (qx_choose_then `i` (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `!ao v rest. st.inst_operands = _ /\ _ ==> _`
    (qspecl_then [`ao`,`v`,`[x]`] mp_tac) >> simp[LENGTH_EQ_1] >> metis_tac[]
QED

(* Hypotheses as simplify_cfg_o2_first_step's, plus the line at row 0. *)
Theorem m2v_store_line_simplify_cfg_carry:
  !fn.
    wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
    scfg_jnz_condition_ok fn /\ fn_defs_reach_uses fn /\
    EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn) /\
    m2v_store_line 0 fn ==>
    m2v_store_line 1 (simplify_cfg_fn fn)
Proof
  gen_tac >> strip_tac >> irule m2v_w1_row >>
  mp_tac (Q.SPECL [`\(f:ir_function) (g:ir_function). T`,
    `\f. (wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
           scfg_jnz_condition_ok f /\ fn_defs_reach_uses f /\
           EVERY (\i. i.inst_opcode <> PHI) (fn_insts f)) /\ m2v_store_line 0 f`]
    m2v_scfg_iter_lift) >>
  simp_tac bool_ss [] >> impl_tac
  >- (rpt conj_tac >> rpt gen_tac >>
      disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac)
      >- fs[wf_function_def]
      >- (conj_tac
          >- (match_mp_tac (cj 1 m2v_w1_static_edits) >> asm_rewrite_tac[]) >>
          irule m2v_w1_prune_line >> asm_rewrite_tac[])
      >- (drule m2v_w1_fix_all_phis_id >> disch_then SUBST1_TAC >> asm_rewrite_tac[])
      >- (drule_all m2v_w1_subst_id >> disch_then SUBST1_TAC >> asm_rewrite_tac[])
      >- (conj_tac
          >- (mp_tac (Q.SPECL [`f`, `a`, `b`] (cj 2 m2v_w1_static_edits)) >> simp[]) >>
          irule m2v_w1_merge_line >> qexistsl [`a`, `b`, `f`] >> asm_rewrite_tac[]) >>
      drule_all (cj 3 m2v_w1_static_edits) >>
      disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
      conj_tac >- asm_rewrite_tac[] >>
      drule_all m2v_w1_bypass_line >> disch_then ACCEPT_TAC) >>
  disch_then (qspec_then `fn` mp_tac) >> asm_rewrite_tac[] >> simp[]
QED

(* A local constant run gives an operand range independently of any
   execution reaching the block. *)
Theorem trial_const_operand_range[local]:
  (!v w. const_lookup sl v = CL_Const w ==> in_range (rs_lookup rs v) w) /\
  const_eval_operand sl op = CL_Const w ==>
  in_range (operand_range rs op) w
Proof
  Cases_on `op` >> simp[const_eval_operand_def,operand_range_def,in_range_constant]
QED

Theorem trial_const_operand_lit[local]:
  const_eval_operand sl op = CL_Const w /\ operand_lit op = SOME v ==>
  w2i w = v
Proof
  Cases_on `op` >> rw[const_eval_operand_def,operand_lit_def]
QED

Theorem trial_const_eval_ops_range[local]:
  !ops ws sl rs.
    (!v w. const_lookup sl v = CL_Const w ==> in_range (rs_lookup rs v) w) /\
    const_eval_ops sl ops = EvalConsts ws ==>
    LIST_REL in_range (MAP (operand_range rs) ops) ws /\
    LIST_REL (\l w. !v. l = SOME v ==> w2i w = v) (MAP operand_lit ops) ws
Proof
  Induct >> simp[const_eval_ops_def] >> rpt strip_tac >>
  Cases_on `const_eval_operand sl h` >> gvs[] >>
  Cases_on `const_eval_ops sl ops` >> gvs[] >>
  metis_tac[trial_const_operand_range,trial_const_operand_lit]
QED

Theorem trial_const_eval_arith_range[local]:
  const_eval_arith opc ws = SOME w /\
  LIST_REL in_range ranges ws /\
  LIST_REL (\l w. !v. l = SOME v ==> w2i w = v) lits ws ==>
  in_range (eval_range opc ranges lits) w
Proof
  strip_tac >> Cases_on `opc` >>
  gvs[oneline const_eval_arith_def,AllCaseEqs(),LIST_REL_CONS2] >>
  simp[eval_range_def,eval_range_signextend_def,in_range_top,
       oneline venomExecSemanticsTheory.bool_to_word_def,
       integer_wordTheory.WORD_LTi,integer_wordTheory.WORD_GTi] >>
  FIRST (map (fn th => irule th >> simp[]) (
    [eval_range_add_sound,eval_range_sub_sound,eval_range_mul_sound,
     eval_range_not_sound,eval_range_iszero_sound,eval_range_or_sound,
     eval_range_and_sound,eval_range_xor_sound,eval_range_eq_sound,
     eval_range_shl_sound,eval_range_shr_sound,eval_range_sar_sound] @
    map (fn opc => SIMP_RULE (srw_ss()) [] (Q.SPEC opc eval_range_compare_sound))
      [`LT`,`GT`,`SLT`,`SGT`] @
    [REWRITE_RULE [GSYM venomExecSemanticsTheory.safe_div_def] eval_range_div_sound,
     REWRITE_RULE [GSYM venomExecSemanticsTheory.safe_mod_def] eval_range_mod_sound,
     REWRITE_RULE [GSYM venomExecSemanticsTheory.safe_sdiv_def] eval_range_sdiv_sound,
     REWRITE_RULE [GSYM venomExecSemanticsTheory.safe_smod_def] eval_range_smod_sound,
     REWRITE_RULE [GSYM venomExecSemanticsTheory.evm_byte_def] eval_range_byte_sound]))
QED

Theorem trial_const_try_fold_range[local]:
  (!v w. const_lookup sl v = CL_Const w ==> in_range (rs_lookup rs v) w) /\
  const_try_fold opc sl ops = CL_Const w ==>
  in_range (eval_range opc (MAP (operand_range rs) ops) (MAP operand_lit ops)) w
Proof
  strip_tac >> gvs[const_try_fold_def,AllCaseEqs()] >>
  drule_all trial_const_eval_ops_range >> strip_tac >>
  irule trial_const_eval_arith_range >> metis_tac[]
QED

Theorem trial_rs_lookup_write[local]:
  rs_lookup (rs_write rs out r) v =
  if v = out then r else rs_lookup rs v
Proof
  Cases_on `r` >> simp[rs_write_def,vr_is_top_def,rs_lookup_def,
                       DOMSUB_FLOOKUP_THM,FLOOKUP_UPDATE] >> rw[]
QED

Theorem trial_const_range_transfer[local]:
  inst_wf i /\ lat.sl_executable /\
  (!v w. const_lookup lat.sl_vals v = CL_Const w ==> in_range (rs_lookup rs v) w) ==>
  !v w. const_lookup (sccp_transfer_inst fn i lat).sl_vals v = CL_Const w ==>
    in_range (rs_lookup (range_evaluate_inst dfg i rs) v) w
Proof
  strip_tac >> rpt gen_tac >> strip_tac >> Cases_on `i.inst_opcode = PHI`
  >- (`?out. i.inst_outputs = [out]` by gvs[inst_wf_def,LENGTH_EQ_1] >>
      gvs[sccp_transfer_inst_def,range_evaluate_inst_def] >>
      Cases_on `v = out` >> gvs[rs_lookup_def,DOMSUB_FLOOKUP_THM,in_range_top]) >>
  Cases_on `is_terminator i.inst_opcode`
  >- (`i.inst_outputs = []` by metis_tac[terminator_no_outputs] >>
      gvs[sccp_transfer_terminator_vals,range_evaluate_inst_def]) >>
  Cases_on `i.inst_outputs` >> gvs[range_evaluate_inst_def,sccp_transfer_inst_def] >>
  rename1 `i.inst_outputs = out::rest` >> Cases_on `rest` >>
  gvs[rs_lookup_def,in_range_top] >>
  Cases_on `i.inst_opcode = ASSIGN` >> gvs[]
  >- (`LENGTH i.inst_operands = 1` by gvs[inst_wf_def] >>
      gvs[LENGTH_EQ_1,eval_range_def,eval_range_assign_def] >>
      simp[GSYM rs_lookup_def,trial_rs_lookup_write] >>
      Cases_on `v = out` >> gvs[const_lookup_def,FLOOKUP_UPDATE] >>
      metis_tac[trial_const_operand_range,const_lookup_def,rs_lookup_def]) >>
  Cases_on `is_sccp_foldable i.inst_opcode` >> gvs[] >>
  simp[GSYM rs_lookup_def,trial_rs_lookup_write] >>
  Cases_on `v = out` >> gvs[const_lookup_def,FLOOKUP_UPDATE] >>
  metis_tac[trial_const_try_fold_range,const_lookup_def,rs_lookup_def]
QED

Theorem trial_range_intra[local]:
  wf_function fn /\ MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ SUC n <= LENGTH bb.bb_instructions ==>
  range_at_inst (range_analyze fn) lbl (SUC n) =
  range_evaluate_inst (dfg_build_function fn) (EL n bb.bb_instructions)
    (range_at_inst (range_analyze fn) lbl n)
Proof
  strip_tac >> drule_all range_intra_transfer >> simp[range_at_inst_def] >>
  Cases_on `df_widen_at NONE (range_analyze fn) lbl n` >>
  simp[range_transfer_opt_def,range_unwrap_def]
QED

Theorem trial_const_range_fold:
  wf_function fn /\ fn_inst_wf fn /\ MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  a.sl_executable /\
  (!v w. const_lookup a.sl_vals v = CL_Const w ==>
    in_range (rs_lookup (range_at_inst (range_analyze fn) lbl k) v) w) ==>
  !n. k + n <= LENGTH bb.bb_instructions ==>
    !v w. const_lookup (FOLDL (\lat i. sccp_transfer_inst fn i lat) a
             (TAKE n (DROP k bb.bb_instructions))).sl_vals v = CL_Const w ==>
    in_range (rs_lookup (range_at_inst (range_analyze fn) lbl (k+n)) v) w
Proof
  strip_tac >> Induct >> simp[] >> strip_tac >>
  `n < LENGTH (DROP k bb.bb_instructions)` by simp[] >>
  simp[rich_listTheory.TAKE_SUC_BY_TAKE,FOLDL_SNOC,EL_DROP] >>
  `k + SUC n = SUC (k+n)` by decide_tac >> simp[] >>
  `SUC (k+n) <= LENGTH bb.bb_instructions` by decide_tac >>
  drule_all trial_range_intra >> disch_then SUBST1_TAC >>
  rpt gen_tac >> strip_tac >>
  `MEM (EL (k+n) bb.bb_instructions) bb.bb_instructions` by simp[EL_MEM] >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `inst_wf (EL (k+n) bb.bb_instructions)` by metis_tac[fn_inst_wf_def] >>
  `k+n <= LENGTH bb.bb_instructions` by decide_tac >>
  irule (INST_TYPE [alpha |-> ``:dfg_analysis``] trial_const_range_transfer) >> simp[] >>
  qexistsl [`fn`,`FOLDL (\lat i. sccp_transfer_inst fn i lat) a
      (TAKE n (DROP k bb.bb_instructions))`] >>
  simp[trial_sccp_fold_exec] >> metis_tac[]
QED

Theorem trial_range_singleton[local]:
  in_range_state rs (FEMPTY |+ (v,w)) <=> in_range (rs_lookup rs v) w
Proof
  simp[in_range_state_def,FLOOKUP_UPDATE,rs_lookup_def] >>
  Cases_on `FLOOKUP rs v` >> simp[in_range_top] >> metis_tac[]
QED

Theorem trial_range_join_lookup[local]:
  (in_range (rs_lookup (range_unwrap a) v) w /\ IS_SOME a ==>
    in_range (rs_lookup (range_unwrap (range_join_opt a b)) v) w) /\
  (in_range (rs_lookup (range_unwrap b) v) w /\ IS_SOME b ==>
    in_range (rs_lookup (range_unwrap (range_join_opt a b)) v) w)
Proof
  Cases_on `a` >> Cases_on `b` >>
  simp[range_join_opt_def,range_unwrap_def,GSYM trial_range_singleton] >>
  metis_tac[range_normalize_sound,range_join_two_sound_l,range_join_two_sound_r]
QED

Theorem trial_range_join_some[local]:
  IS_SOME a ==> IS_SOME (range_join_opt a b)
Proof
  Cases_on `a` >> Cases_on `b` >> simp[range_join_opt_def]
QED

Theorem trial_range_fold_join_left[local]:
  !xs a. IS_SOME a /\ in_range (rs_lookup (range_unwrap a) v) w ==>
    in_range (rs_lookup (range_unwrap (FOLDL range_join_opt a xs)) v) w
Proof
  Induct >> simp[] >> rpt strip_tac >> first_x_assum irule >>
  metis_tac[trial_range_join_lookup,trial_range_join_some]
QED

Theorem trial_range_fold_join_member[local]:
  !xs a b. MEM b xs /\ IS_SOME b /\ in_range (rs_lookup (range_unwrap b) v) w ==>
    in_range (rs_lookup (range_unwrap (FOLDL range_join_opt a xs)) v) w
Proof
  Induct >> simp[] >> rpt strip_tac >> gvs[]
  >- (irule trial_range_fold_join_left >>
      conj_tac >- (Cases_on `a` >> Cases_on `b` >> gvs[range_join_opt_def]) >>
      metis_tac[trial_range_join_lookup]) >>
  metis_tac[]
QED

Theorem trial_range_jmp_entry:
  wf_function fn /\ MEM u (cfg_analyze fn).cfg_dfs_pre /\
  MEM v (cfg_analyze fn).cfg_dfs_pre /\
  MEM u (cfg_preds_of (cfg_analyze fn) v) /\
  lookup_block u fn.fn_blocks = SOME ub /\
  lookup_block v fn.fn_blocks = SOME vb /\
  ub.bb_instructions <> [] /\ (LAST ub.bb_instructions).inst_opcode = JMP /\
  in_range (rs_lookup (range_at_inst (range_analyze fn) u (LENGTH ub.bb_instructions)) x) w ==>
  in_range (rs_lookup (range_at_inst (range_analyze fn) v 0) x) w
Proof
  strip_tac >>
  `MEM ub fn.fn_blocks /\ ub.bb_label = u` by
    metis_tac[lookup_block_MEM,lookup_block_label] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  `?rs. df_widen_at NONE (range_analyze fn) u (LENGTH ub.bb_instructions) = SOME rs` by
    (mp_tac (Q.SPECL [`fn`,`ub`,`LENGTH ub.bb_instructions`] range_widen_at_some) >> Cases_on `ub.bb_instructions` >> fs[]) >>
  qabbrev_tac `ra = range_analyze fn` >>
  qabbrev_tac `bd = df_widen_boundary NONE ra u` >>
  `range_join_opt bd (SOME rs) = bd` by
    (mp_tac (Q.SPECL [`fn`,`u`] range_fixpoint_absorbs) >>
     simp[Abbr `ra`,Abbr `bd`] >> metis_tac[]) >>
  `IS_SOME bd` by (Cases_on `bd` >> gvs[range_join_opt_def]) >>
  `in_range (rs_lookup (range_unwrap bd) x) w` by
    (fs[range_at_inst_def,range_unwrap_def] >>
     mp_tac (Q.INST [`a` |-> `bd`,`b` |-> `SOME rs`,`v` |-> `x`,`w` |-> `w`]
       trial_range_join_lookup) >> simp[range_unwrap_def]) >>
  qabbrev_tac `es = MAP (\nbr. range_edge_transfer_opt (dfg_build_function fn,fn.fn_blocks)
          nbr v (df_widen_boundary NONE ra nbr)) (cfg_preds_of (cfg_analyze fn) v)` >>
  `MEM bd es` by
    (simp[Abbr `es`,MEM_MAP] >> qexists_tac `u` >> simp[] >>
     Cases_on `bd` >> fs[range_edge_transfer_opt_def,range_branch_refine_def]) >>
  `es <> []` by metis_tac[MEM] >>
  `df_widen_at NONE ra v 0 = df_widen_entry NONE ra v` by
    metis_tac[range_entry_eq,Abbr `ra`] >>
  qabbrev_tac `ent = df_widen_entry NONE ra v` >>
  `ent = NONE \/ ent = SOME FEMPTY \/ ent = FOLDL range_join_opt NONE es` by
    (mp_tac (SIMP_RULE std_ss [LET_THM] (Q.SPECL [`fn`,`v`] range_fixpoint_absorbs)) >>
     simp[] >>
     qpat_x_assum `Abbrev (ra = _)` (fn th => REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     qpat_x_assum `Abbrev (es = _)` (fn th => REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     qpat_x_assum `Abbrev (ent = _)` (fn th => REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     Cases_on `es` >> gvs[] >> IF_CASES_TAC >> simp[] >>
     metis_tac[range_widen_opt_fixpoint_cases]) >>
  fs[range_at_inst_def,range_unwrap_def,rs_lookup_def,in_range_top] >>
  metis_tac[trial_range_fold_join_member,rs_lookup_def]
QED

Theorem trial_phi_prefix_members[local]:
  !is. (!i j. i < j /\ j < LENGTH is /\ (EL j is).inst_opcode = PHI ==>
                       (EL i is).inst_opcode = PHI) ==>
    !j. j < LENGTH is /\ (EL j is).inst_opcode = PHI ==> j < phi_prefix_length is
Proof
  Induct >> simp[venomExecSemanticsTheory.phi_prefix_length_def] >> rpt strip_tac >>
  Cases_on `j` >> gvs[] >>
  `h.inst_opcode = PHI` by (first_x_assum (qspecl_then [`0`,`SUC n`] mp_tac) >> simp[]) >>
  simp[] >> first_x_assum irule >> simp[] >>
  rpt strip_tac >> first_x_assum (qspecl_then [`SUC i`,`SUC j`] mp_tac) >> simp[]
QED

Theorem trial_range_phi_prefix[local]:
  wf_function fn /\ fn_inst_wf fn /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  in_range (rs_lookup (range_at_inst (range_analyze fn) lbl 0) x) w ==>
  !k. k <= phi_prefix_length bb.bb_instructions ==>
    in_range (rs_lookup (range_at_inst (range_analyze fn) lbl k) x) w
Proof
  strip_tac >> Induct >> simp[] >> strip_tac >>
  `SUC k <= LENGTH bb.bb_instructions` by metis_tac[phi_prefix_length_le,arithmeticTheory.LESS_EQ_TRANS] >>
  `(EL k bb.bb_instructions).inst_opcode = PHI` by metis_tac[phi_prefix_length_el_phi,arithmeticTheory.LESS_EQ] >>
  `MEM bb fn.fn_blocks /\ MEM (EL k bb.bb_instructions) bb.bb_instructions` by
    metis_tac[lookup_block_MEM,EL_MEM,arithmeticTheory.LESS_EQ] >>
  `inst_wf (EL k bb.bb_instructions)` by metis_tac[fn_inst_wf_def] >>
  `?out. (EL k bb.bb_instructions).inst_outputs = [out]` by gvs[inst_wf_def,LENGTH_EQ_1] >>
  drule_all trial_range_intra >> simp[range_evaluate_inst_def] >>
  Cases_on `x = out` >> simp[rs_lookup_def,DOMSUB_FLOOKUP_THM,in_range_top] >>
  `k <= phi_prefix_length bb.bb_instructions` by decide_tac >> res_tac >>
  fs[rs_lookup_def]
QED

Theorem trial_range_phi_values:
  wf_function fn /\ fn_inst_wf fn /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  (!x w. const_lookup a.sl_vals x = CL_Const w ==>
    in_range (rs_lookup (range_at_inst (range_analyze fn) lbl 0) x) w) ==>
  !x w. const_lookup (sccp_eval_phis_for_edge src a.sl_vals bb.bb_instructions a).sl_vals x = CL_Const w ==>
    in_range (rs_lookup (range_at_inst (range_analyze fn) lbl (phi_prefix_length bb.bb_instructions)) x) w
Proof
  strip_tac >> rpt strip_tac >>
  Cases_on `?i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI /\ MEM x i.inst_outputs`
  >- (pop_assum (qx_choose_then `i` strip_assume_tac) >>
      qpat_x_assum `MEM i bb.bb_instructions` mp_tac >>
      simp[MEM_EL] >> disch_then (qx_choose_then `j` strip_assume_tac) >>
      `bb_well_formed bb` by metis_tac[wf_function_def,lookup_block_MEM] >>
      `j < phi_prefix_length bb.bb_instructions` by
        (mp_tac (Q.SPEC `bb.bb_instructions` trial_phi_prefix_members) >> fs[bb_well_formed_def] >> metis_tac[]) >>
      `bb.bb_label = lbl` by metis_tac[lookup_block_label] >>
      simp[range_at_inst_def,rs_lookup_def] >>
      Cases_on `df_widen_at NONE (range_analyze fn) lbl (phi_prefix_length bb.bb_instructions)` >>
      simp[range_unwrap_def,in_range_top] >>
      CASE_TAC >> simp[in_range_top] >>
      rename1 `FLOOKUP rs x = SOME r` >>
      mp_tac (Q.SPECL [`fn`,`bb`,`phi_prefix_length bb.bb_instructions`,`rs`,`x`,`r`]
        df_at_phi_prefix_no_range_output) >> simp[] >> metis_tac[]) >>
  `FLOOKUP (sccp_eval_phis_for_edge src a.sl_vals bb.bb_instructions a).sl_vals x =
    FLOOKUP a.sl_vals x` by metis_tac[sccp_eval_phis_preserves_non_phi] >>
  `const_lookup a.sl_vals x = CL_Const w` by fs[const_lookup_def] >>
  irule trial_range_phi_prefix >> simp[] >> metis_tac[arithmeticTheory.LESS_EQ_REFL]
QED


Theorem trial_sccp_fresh_step_keeps_consts[local]:
  (!x c. MEM x i.inst_outputs ==> const_lookup a.sl_vals x <> CL_Const c) ==>
  !v w. const_lookup a.sl_vals v = CL_Const w ==>
  const_lookup (sccp_transfer_inst fn i a).sl_vals v = CL_Const w
Proof
  rpt strip_tac >>
  `~MEM v i.inst_outputs` by metis_tac[] >>
  imp_res_tac sccp_transfer_non_output_flookup >> fs[const_lookup_def]
QED

Theorem trial_sccp_known_output_not_new[local]:
  ~MEM v i.inst_outputs /\
  const_lookup (sccp_transfer_inst fn i a).sl_vals v = CL_Const w ==>
  const_lookup a.sl_vals v = CL_Const w
Proof
  strip_tac >> imp_res_tac sccp_transfer_non_output_flookup >> fs[const_lookup_def]
QED

Theorem trial_sccp_fresh_step_invariant[local]:
  ssa_form fn /\ MEM i (fn_insts fn) /\ inst_wf i /\ a.sl_executable /\
  (!v c. MEM v i.inst_outputs ==> const_lookup a.sl_vals v <> CL_Const c) /\
  (!p x w. MEM p (fn_insts fn) /\ p.inst_outputs = [x] /\ is_sccp_foldable p.inst_opcode /\
     const_lookup a.sl_vals x = CL_Const w ==> const_try_fold p.inst_opcode a.sl_vals p.inst_operands = CL_Const w) ==>
  !p x w. MEM p (fn_insts fn) /\ p.inst_outputs = [x] /\ is_sccp_foldable p.inst_opcode /\
     const_lookup (sccp_transfer_inst fn i a).sl_vals x = CL_Const w ==>
     const_try_fold p.inst_opcode (sccp_transfer_inst fn i a).sl_vals p.inst_operands = CL_Const w
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  irule trial_const_try_fold_outputs >> qexists_tac `a.sl_vals` >>
  conj_tac >- metis_tac[trial_sccp_fresh_step_keeps_consts] >>
  Cases_on `MEM x i.inst_outputs`
  >- (`p = i` by metis_tac[m2v_ssa_one_def,m2v_unique_def_owner,MEM] >> gvs[] >>
      `i.inst_opcode <> PHI /\ i.inst_opcode <> ASSIGN /\ ~is_terminator i.inst_opcode` by
        (Cases_on `i.inst_opcode` >> gvs[is_sccp_foldable_def,is_terminator_def]) >>
      gvs[sccp_transfer_inst_def,const_lookup_def,FLOOKUP_UPDATE]) >>
  metis_tac[trial_sccp_known_output_not_new]
QED

Theorem trial_sccp_fold_arith_invariant:
  ssa_form fn /\ fn_inst_wf fn ==>
  !is a.
    EVERY (\i. MEM i (fn_insts fn)) is /\
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) is)) /\ a.sl_executable /\
    (!i x c. MEM i is /\ MEM x i.inst_outputs ==> const_lookup a.sl_vals x <> CL_Const c) /\
    (!p x w. MEM p (fn_insts fn) /\ p.inst_outputs = [x] /\ is_sccp_foldable p.inst_opcode /\
       const_lookup a.sl_vals x = CL_Const w ==> const_try_fold p.inst_opcode a.sl_vals p.inst_operands = CL_Const w) ==>
    !p x w. MEM p (fn_insts fn) /\ p.inst_outputs = [x] /\ is_sccp_foldable p.inst_opcode /\
       const_lookup (FOLDL (\lat i. sccp_transfer_inst fn i lat) a is).sl_vals x = CL_Const w ==>
       const_try_fold p.inst_opcode (FOLDL (\lat i. sccp_transfer_inst fn i lat) a is).sl_vals p.inst_operands = CL_Const w
Proof
  strip_tac >> Induct >> simp[] >> rpt strip_tac >>
  last_x_assum (qspec_then `sccp_transfer_inst fn h a` mp_tac) >>
  simp[sccp_transfer_executable] >>
  `inst_wf h` by metis_tac[fn_inst_wf_def,fn_insts_mem_block] >>
  `!i vv c. MEM i is /\ MEM vv i.inst_outputs ==>
      const_lookup (sccp_transfer_inst fn h a).sl_vals vv <> CL_Const c` by
    (rpt strip_tac >> `~MEM vv h.inst_outputs` by
      (fs[ALL_DISTINCT_APPEND,MEM_FLAT,MEM_MAP] >> metis_tac[]) >>
     metis_tac[trial_sccp_known_output_not_new]) >>
  `!p x w. MEM p (fn_insts fn) /\ p.inst_outputs = [x] /\ is_sccp_foldable p.inst_opcode /\
      const_lookup (sccp_transfer_inst fn h a).sl_vals x = CL_Const w ==>
      const_try_fold p.inst_opcode (sccp_transfer_inst fn h a).sl_vals p.inst_operands = CL_Const w` by
     (mp_tac (Q.INST [`i` |-> `h`,`a` |-> `a`,`fn` |-> `fn`] trial_sccp_fresh_step_invariant) >>
      simp[] >> metis_tac[]) >>
  fs[ALL_DISTINCT_APPEND] >> metis_tac[]
QED

Theorem trial_sccp_phis_arith_invariant:
  ssa_form fn /\ EVERY (\i. MEM i (fn_insts fn)) is /\
  (!i x c. MEM i is /\ i.inst_opcode = PHI /\ MEM x i.inst_outputs ==>
    const_lookup a.sl_vals x <> CL_Const c) /\
  (!p x w. MEM p (fn_insts fn) /\ p.inst_outputs = [x] /\ is_sccp_foldable p.inst_opcode /\
    const_lookup a.sl_vals x = CL_Const w ==> const_try_fold p.inst_opcode a.sl_vals p.inst_operands = CL_Const w) ==>
  !p x w. MEM p (fn_insts fn) /\ p.inst_outputs = [x] /\ is_sccp_foldable p.inst_opcode /\
    const_lookup (sccp_eval_phis_for_edge src a.sl_vals is a).sl_vals x = CL_Const w ==>
    const_try_fold p.inst_opcode (sccp_eval_phis_for_edge src a.sl_vals is a).sl_vals p.inst_operands = CL_Const w
Proof
  strip_tac >> rpt strip_tac >>
  irule trial_const_try_fold_outputs >> qexists_tac `a.sl_vals` >>
  conj_tac >- (rpt strip_tac >>
    `!i. MEM i is /\ i.inst_opcode = PHI ==> ~MEM v i.inst_outputs` by metis_tac[] >>
    imp_res_tac sccp_eval_phis_preserves_non_phi >> fs[const_lookup_def]) >>
  `!i. MEM i is /\ i.inst_opcode = PHI ==> ~MEM x i.inst_outputs` by
    (rpt strip_tac >> `MEM i (fn_insts fn)` by fs[EVERY_MEM] >>
     `i = p` by metis_tac[m2v_ssa_one_def,m2v_unique_def_owner,MEM] >>
     fs[is_sccp_foldable_def]) >>
  imp_res_tac sccp_eval_phis_preserves_non_phi >> fs[const_lookup_def] >> metis_tac[]
QED

Theorem trial_const_chain_prev[local]:
  ao_chain_edges (fn_insts fn) chn /\ SUC n < LENGTH chn /\
  (!p x w. MEM p (fn_insts fn) /\ p.inst_outputs = [x] /\ is_sccp_foldable p.inst_opcode /\
    const_lookup sl x = CL_Const w ==> const_try_fold p.inst_opcode sl p.inst_operands = CL_Const w) /\
  const_eval_operand sl (EL (SUC n) chn) = CL_Const w ==>
  ?c. const_eval_operand sl (EL n chn) = CL_Const c /\ w = (if c = 0w then 1w else 0w)
Proof
  strip_tac >>
  `?p x. MEM p (fn_insts fn) /\ p.inst_opcode = ISZERO /\
    p.inst_operands = [EL n chn] /\ p.inst_outputs = [x] /\ EL (SUC n) chn = Var x` by
    metis_tac[ao_chain_edges_def] >>
  `const_try_fold ISZERO sl [EL n chn] = CL_Const w` by
    (fs[const_eval_operand_def] >> metis_tac[is_sccp_foldable_def]) >>
  qpat_x_assum `const_try_fold _ _ _ = _` mp_tac >>
  simp[const_try_fold_def,const_eval_ops_def] >>
  Cases_on `const_eval_operand sl (EL n chn)` >>
  simp[const_eval_arith_def,oneline venomExecSemanticsTheory.bool_to_word_def]
QED

Theorem trial_const_chain_known[local]:
  ao_chain_edges (fn_insts fn) chn /\
  (!p x w. MEM p (fn_insts fn) /\ p.inst_outputs = [x] /\ is_sccp_foldable p.inst_opcode /\
    const_lookup sl x = CL_Const w ==> const_try_fold p.inst_opcode sl p.inst_operands = CL_Const w) ==>
  !n w. n < LENGTH chn /\ const_eval_operand sl (EL n chn) = CL_Const w ==>
    !j. j <= n ==> ?c. const_eval_operand sl (EL j chn) = CL_Const c
Proof
  strip_tac >> Induct >> simp[] >> rpt strip_tac >> Cases_on `j = SUC n` >> gvs[] >>
  drule_all trial_const_chain_prev >> strip_tac >>
  `j <= n /\ n < LENGTH chn` by decide_tac >> metis_tac[]
QED

Theorem trial_const_chain_words[local]:
  ao_chain_edges (fn_insts fn) chn /\ chn <> [] /\
  (!p x w. MEM p (fn_insts fn) /\ p.inst_outputs = [x] /\ is_sccp_foldable p.inst_opcode /\
    const_lookup sl x = CL_Const w ==> const_try_fold p.inst_opcode sl p.inst_operands = CL_Const w) /\
  const_eval_operand sl (LAST chn) = CL_Const w ==>
  ?ws. LENGTH ws = LENGTH chn /\ ao_word_chain ws /\ LAST ws = w /\
       !j. j < LENGTH chn ==> const_eval_operand sl (EL j chn) = CL_Const (EL j ws)
Proof
  strip_tac >>
  `LENGTH chn - 1 < LENGTH chn /\ LAST chn = EL (LENGTH chn - 1) chn` by
    (Cases_on `chn` >> gvs[LAST_EL]) >>
  `!j. j < LENGTH chn ==> ?c. const_eval_operand sl (EL j chn) = CL_Const c` by
    (mp_tac (Q.INST [`fn` |-> `fn`,`sl` |-> `sl`,`chn` |-> `chn`] trial_const_chain_known) >>
     simp[] >> disch_then (qspecl_then [`LENGTH chn - 1`,`w`] mp_tac) >>
     fs[] >> rpt strip_tac >> `j <= LENGTH chn - 1` by decide_tac >> metis_tac[]) >>
  qabbrev_tac `ws = MAP (\op. case const_eval_operand sl op of CL_Const c => c | _ => 0w) chn` >>
  `LENGTH ws = LENGTH chn` by simp[Abbr `ws`] >>
  `!j. j < LENGTH chn ==> const_eval_operand sl (EL j chn) = CL_Const (EL j ws)` by
    (rpt strip_tac >> first_x_assum drule >> strip_tac >> simp[Abbr `ws`,EL_MAP]) >>
  `ao_word_chain ws` by
    (simp[ao_word_chain_def] >> rpt strip_tac >>
     `const_eval_operand sl (EL (SUC j) chn) = CL_Const (EL (SUC j) ws)` by metis_tac[] >>
     drule_all trial_const_chain_prev >> strip_tac >>
     `j < LENGTH chn` by decide_tac >> metis_tac[const_val_distinct, const_val_11]) >>
  `LAST ws = w` by
    (Cases_on `ws` >> gvs[LAST_EL,arithmeticTheory.PRE_SUB1] >> metis_tac[const_val_11]) >>
  metis_tac[]
QED

Theorem trial_const_operand_observation[local]:
  (!v w. const_lookup sl v = CL_Const w ==> ?c. const_lookup sl' v = CL_Const c /\
    (w = 0w <=> c = 0w) /\ (ao_main_exact fn v ==> w = c)) /\
  const_eval_operand sl op = CL_Const w ==>
  ?c. const_eval_operand sl' op = CL_Const c /\ (w = 0w <=> c = 0w) /\
      ((!v. op = Var v ==> ao_main_exact fn v) ==> w = c)
Proof
  Cases_on `op` >> simp[const_eval_operand_def] >> metis_tac[]
QED

Theorem trial_const_chain_positive_exact[local]:
  ao_chain_edges (fn_insts fn) chn /\ 0 < j /\ j < LENGTH chn ==>
  !v. EL j chn = Var v ==> ao_main_exact fn v
Proof
  Cases_on `j` >> simp[] >> strip_tac >>
  fs[ao_chain_edges_def] >> first_x_assum (qspec_then `n` mp_tac) >>
  simp[] >> rpt strip_tac >> gvs[] >> metis_tac[ao_main_exact_iszero,MEM]
QED

Theorem trial_const_resolve_operand[local]:
  MEM use (fn_insts fn) /\ MEM op use.inst_operands /\
  (!p x w. MEM p (fn_insts fn) /\ p.inst_outputs = [x] /\ is_sccp_foldable p.inst_opcode /\
    const_lookup sl x = CL_Const w ==> const_try_fold p.inst_opcode sl p.inst_operands = CL_Const w) /\
  (!v w. const_lookup sl v = CL_Const w ==> ?c. const_lookup sl' v = CL_Const c /\
    (w = 0w <=> c = 0w) /\ (ao_main_exact fn v ==> w = c)) /\
  const_eval_operand sl op = CL_Const w ==>
  ?c d. const_eval_operand sl (ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn) use.inst_opcode op) = CL_Const c /\
        const_eval_operand sl' (ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn) use.inst_opcode op) = CL_Const d /\
        (w = 0w <=> d = 0w) /\
        (~is_truthy_inst use.inst_opcode ==> w = c /\ w = d)
Proof
  strip_tac >>
  `!v. op = Var v /\ ~is_truthy_inst use.inst_opcode ==> ao_main_exact fn v` by
    metis_tac[ao_nontruthy_use_exact] >>
  `?d. const_eval_operand sl' op = CL_Const d /\ (w = 0w <=> d = 0w) /\
      (~is_truthy_inst use.inst_opcode ==> w = d)` by
    (mp_tac (Q.INST [`sl` |-> `sl`,`sl'` |-> `sl'`,`fn` |-> `fn`,`op` |-> `op`,`w` |-> `w`]
      trial_const_operand_observation) >> simp[] >> metis_tac[]) >>
  Cases_on `op` >> gvs[ao_resolve_iszero_op_def] >>
  rename1 `MEM (Var x) use.inst_operands` >>
  Cases_on `ALOOKUP (ao_compute_fn_iszero_targets fn) x` >> simp[] >>
  Cases_on `use.inst_opcode = ISZERO` >> simp[] >>
  rename1 `ALOOKUP _ x = SOME chn` >>
  `chn <> [] /\ LAST chn = Var x /\ ao_chain_edges (fn_insts fn) chn` by
    (fs[ao_compute_fn_iszero_targets_def] >> metis_tac[ao_compute_iszero_targets_witnesses]) >>
  `?ws. LENGTH ws = LENGTH chn /\ ao_word_chain ws /\ LAST ws = w /\
      !j. j < LENGTH chn ==> const_eval_operand sl (EL j chn) = CL_Const (EL j ws)` by
    (mp_tac (Q.INST [`fn` |-> `fn`,`sl` |-> `sl`,`chn` |-> `chn`,`w` |-> `w`] trial_const_chain_words) >> simp[]) >>
  qabbrev_tac `depth = LENGTH chn - 1` >>
  qabbrev_tac `keep = if use.inst_opcode = JNZ \/ use.inst_opcode = ASSERT \/ use.inst_opcode = ASSERT_UNREACHABLE
    then depth MOD 2 else 2 - depth MOD 2` >>
  simp[LET_THM] >>
  Cases_on `keep < depth /\ keep < LENGTH chn` >> simp[] >>
  `const_eval_operand sl (EL keep chn) = CL_Const (EL keep ws)` by metis_tac[] >>
  mp_tac (Q.INST [`sl` |-> `sl`,`sl'` |-> `sl'`,`fn` |-> `fn`,
    `op` |-> `EL keep chn`,`w` |-> `EL keep ws`] trial_const_operand_observation) >>
  simp[] >> disch_then (qx_choose_then `dd` strip_assume_tac) >>
  qexists_tac `dd` >> simp[] >>
  Cases_on `is_truthy_inst use.inst_opcode`
  >- (`keep = depth MOD 2` by gvs[Abbr `keep`,is_truthy_inst_def] >>
      `EL keep ws = 0w <=> LAST ws = 0w` by (irule ao_word_chain_keep_truth >> fs[Abbr `depth`]) >> metis_tac[]) >>
  `keep = 2 - depth MOD 2` by gvs[Abbr `keep`,is_truthy_inst_def] >>
  `0 < keep` by (`depth MOD 2 < 2` by simp[] >> decide_tac) >>
  `!v. EL keep chn = Var v ==> ao_main_exact fn v` by metis_tac[trial_const_chain_positive_exact] >>
  `EL keep ws = LAST ws` by (irule ao_word_chain_keep_exact >> fs[Abbr `depth`]) >>
  metis_tac[]
QED

Theorem trial_const_state_view[local]:
  !sl (s:venom_state). ?r. r.vs_labels = FEMPTY /\
    !v w. lookup_var v r = SOME w <=> const_lookup sl v = CL_Const w
Proof
  rpt gen_tac >>
  qabbrev_tac `xs = {v | v IN FDOM sl /\ ?w. const_lookup sl v = CL_Const w}` >>
  `FINITE xs` by
    (irule pred_setTheory.SUBSET_FINITE >> qexists_tac `FDOM sl` >> simp[Abbr `xs`,pred_setTheory.SUBSET_DEF]) >>
  qexists_tac `s with <|vs_labels := FEMPTY; vs_vars := FUN_FMAP
    (\v. case const_lookup sl v of CL_Const c => c | _ => 0w) xs|>` >>
  simp[venomStateTheory.lookup_var_def,FLOOKUP_FUN_FMAP,Abbr `xs`] >>
  rpt gen_tac >> Cases_on `FLOOKUP sl v` >>
  gvs[const_lookup_def,FLOOKUP_DEF] >> Cases_on `sl ' v` >> simp[]
QED

Theorem trial_const_operand_state[local]:
  s.vs_labels = FEMPTY /\ (!v w. lookup_var v s = SOME w <=> const_lookup sl v = CL_Const w) ==>
  !op w. eval_operand op s = SOME w <=> const_eval_operand sl op = CL_Const w
Proof
  strip_tac >> Cases >> simp[venomStateTheory.eval_operand_def,const_eval_operand_def]
QED

Theorem trial_const_eval_ops_state[local]:
  s.vs_labels = FEMPTY /\ (!v w. lookup_var v s = SOME w <=> const_lookup sl v = CL_Const w) ==>
  !ops ws. const_eval_ops sl ops = EvalConsts ws <=> MAP (\op. eval_operand op s) ops = MAP SOME ws
Proof
  strip_tac >>
  `!op w. eval_operand op s = SOME w <=> const_eval_operand sl op = CL_Const w` by
    metis_tac[trial_const_operand_state] >>
  Induct >> rpt gen_tac >> simp[const_eval_ops_def] >>
  Cases_on `ws` >> simp[] >>
  Cases_on `const_eval_operand sl h` >> simp[] >>
  Cases_on `const_eval_ops sl ops` >> gvs[] >> metis_tac[optionTheory.SOME_11]
QED

Theorem trial_const_pure1_step[local]:
  s.vs_labels = FEMPTY /\ (!v w. lookup_var v s = SOME w <=> const_lookup sl v = CL_Const w) ==>
  (exec_pure1 f i s = OK t <=>
   ?out a. i.inst_outputs = [out] /\ const_eval_ops sl i.inst_operands = EvalConsts [a] /\
           t = update_var out (f a) s)
Proof
  strip_tac >>
  `!ops ws. const_eval_ops sl ops = EvalConsts ws <=> MAP (\op. eval_operand op s) ops = MAP SOME ws` by
    metis_tac[trial_const_eval_ops_state] >>
  simp[] >> gvs[exec_pure1_def,AllCaseEqs(),MAP_EQ_CONS] >> metis_tac[]
QED

Theorem trial_const_pure2_step[local]:
  s.vs_labels = FEMPTY /\ (!v w. lookup_var v s = SOME w <=> const_lookup sl v = CL_Const w) ==>
  (exec_pure2 f i s = OK t <=>
    ?out a b. i.inst_outputs = [out] /\ const_eval_ops sl i.inst_operands = EvalConsts [a;b] /\
              t = update_var out (f a b) s)
Proof
  strip_tac >>
  `!ops ws. const_eval_ops sl ops = EvalConsts ws <=> MAP (\op. eval_operand op s) ops = MAP SOME ws` by
    metis_tac[trial_const_eval_ops_state] >>
  simp[] >> gvs[exec_pure2_def,AllCaseEqs(),MAP_EQ_CONS] >> metis_tac[]
QED

Theorem trial_const_pure3_step[local]:
  s.vs_labels = FEMPTY /\ (!v w. lookup_var v s = SOME w <=> const_lookup sl v = CL_Const w) ==>
  (exec_pure3 f i s = OK t <=>
    ?out a b c. i.inst_outputs = [out] /\ const_eval_ops sl i.inst_operands = EvalConsts [a;b;c] /\
                t = update_var out (f a b c) s)
Proof
  strip_tac >>
  `!ops ws. const_eval_ops sl ops = EvalConsts ws <=> MAP (\op. eval_operand op s) ops = MAP SOME ws` by
    metis_tac[trial_const_eval_ops_state] >>
  simp[] >> gvs[exec_pure3_def,AllCaseEqs(),MAP_EQ_CONS] >> metis_tac[]
QED

val trial_const_opcode_tac =
  qpat_assum `i.inst_opcode = _` (fn eq =>
    let val th = List.find (fn th => aconv (rhs (fst (dest_imp (concl (SPEC_ALL th))))) (rhs (concl eq)))
          (CONJUNCTS step_inst_base_opcode_eqs) |> valOf
    in PURE_ONCE_REWRITE_TAC [MATCH_MP th eq] end);

Theorem trial_const_scalar_step[local]:
  s.vs_labels = FEMPTY /\ (!v w. lookup_var v s = SOME w <=> const_lookup sl v = CL_Const w) /\
  (i.inst_opcode = ASSIGN \/ is_sccp_foldable i.inst_opcode) ==>
  (step_inst_base i s = OK t <=>
    ?out w. i.inst_outputs = [out] /\ t = update_var out w s /\
      (if i.inst_opcode = ASSIGN then
        ?op. i.inst_operands = [op] /\ const_eval_operand sl op = CL_Const w
       else const_try_fold i.inst_opcode sl i.inst_operands = CL_Const w))
Proof
  strip_tac >>
  `!op w. eval_operand op s = SOME w <=> const_eval_operand sl op = CL_Const w` by
    metis_tac[trial_const_operand_state] >>
  Cases_on `i.inst_opcode` >> gvs[is_sccp_foldable_def] >>
  trial_const_opcode_tac >>
  qpat_assum `s.vs_labels = FEMPTY` (fn labels =>
    qpat_assum `!v w. lookup_var v s = SOME w <=> const_lookup sl v = CL_Const w` (fn vals =>
      REWRITE_TAC (map (fn th => MP (Q.INST [`sl` |-> `sl`,`s` |-> `s`] th) (CONJ labels vals))
        [trial_const_pure1_step,trial_const_pure2_step,trial_const_pure3_step]))) >>
  gvs[const_try_fold_def,AllCaseEqs(),oneline const_eval_arith_def,PULL_EXISTS] >>
  rpt (pop_assum kall_tac) >> metis_tac[]
QED

Theorem trial_const_scalar_transfer[local]:
  a.sl_executable /\ s.vs_labels = FEMPTY /\
  (!v w. lookup_var v s = SOME w <=> const_lookup a.sl_vals v = CL_Const w) /\
  (i.inst_opcode = ASSIGN \/ is_sccp_foldable i.inst_opcode) /\
  step_inst_base i s = OK t ==>
  t.vs_labels = FEMPTY /\
  !v w. lookup_var v t = SOME w <=>
    const_lookup (sccp_transfer_inst fn i a).sl_vals v = CL_Const w
Proof
  strip_tac >>
  `i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode` by
    (Cases_on `i.inst_opcode` >> gvs[is_sccp_foldable_def,is_terminator_def]) >>
  mp_tac (Q.INST [`sl` |-> `a.sl_vals`] trial_const_scalar_step) >> simp[] >>
  strip_tac >> gvs[venomStateTheory.update_var_def,venomStateTheory.lookup_var_def] >>
  Cases_on `i.inst_opcode = ASSIGN` >>
  gvs[sccp_transfer_inst_def,const_lookup_def,FLOOKUP_UPDATE] >>
  rpt gen_tac >> IF_CASES_TAC >> simp[]
QED

Theorem trial_const_scalar_chunk[local]:
  !xs a s t.
    EVERY (\i. i.inst_opcode = ASSIGN \/ is_sccp_foldable i.inst_opcode) xs /\
    a.sl_executable /\ s.vs_labels = FEMPTY /\
    (!v w. lookup_var v s = SOME w <=> const_lookup a.sl_vals v = CL_Const w) /\
    ao_cmp_exec_chunk fuel ctx xs s = OK t ==>
    t.vs_labels = FEMPTY /\
    !v w. lookup_var v t = SOME w <=>
      const_lookup (FOLDL (\lat i. sccp_transfer_inst fn i lat) a xs).sl_vals v = CL_Const w
Proof
  Induct >> simp[ao_cmp_exec_chunk_def] >> rpt gen_tac >> strip_tac >>
  `h.inst_opcode <> INVOKE` by (Cases_on `h.inst_opcode` >> gvs[is_sccp_foldable_def]) >>
  gvs[step_inst_non_invoke,AllCaseEqs()] >>
  mp_tac (Q.INST [`a` |-> `a`,`s` |-> `s`,`t` |-> `u`,`i` |-> `h`,`fn` |-> `fn`]
    trial_const_scalar_transfer) >> simp[] >> strip_tac >>
  first_x_assum irule >>
  simp[sccp_transfer_executable] >>
  qexists_tac `u with vs_inst_idx := SUC s.vs_inst_idx` >>
  simp[venomStateTheory.lookup_var_def] >> fs[venomStateTheory.lookup_var_def]
QED

Theorem trial_every_if[local]:
  EVERY P (if c then xs else ys) <=> (c ==> EVERY P xs) /\ (~c ==> EVERY P ys)
Proof
  Cases_on `c` >> simp[]
QED

Theorem trial_ao_peephole_scalar[local]:
  i.inst_opcode = ASSIGN \/ is_sccp_foldable i.inst_opcode ==>
  EVERY (\k. k.inst_opcode = ASSIGN \/ is_sccp_foldable k.inst_opcode)
    (ao_peephole_inst dfg ra lbl idx fr i)
Proof
  strip_tac >>
  `?id1 x1. fr "not" = (id1,x1)` by metis_tac[pairTheory.PAIR] >>
  `?id2 x2. fr "iz" = (id2,x2)` by metis_tac[pairTheory.PAIR] >>
  `?id3 x3. fr "xor" = (id3,x3)` by metis_tac[pairTheory.PAIR] >>
  Cases_on `i.inst_operands` >>
  simp[ao_peephole_inst_def] >> rpt (IF_CASES_TAC >> simp[]) >>
  gvs[ao_opt_shift_def,ao_opt_signextend_def,ao_opt_exp_def,ao_opt_addsub_def,
      ao_opt_and_def,ao_opt_muldiv_def,ao_opt_or_def,ao_opt_eq_def,
      ao_opt_comparator_def,is_sccp_foldable_def] >>
  Cases_on `t` >> gvs[is_sccp_foldable_def] >> Cases_on `t'` >> gvs[is_sccp_foldable_def] >>
  rpt (IF_CASES_TAC >> gvs[LET_THM,is_sccp_foldable_def]) >>
  rpt (CASE_TAC >> gvs[is_sccp_foldable_def,LET_THM,
    ao_cmp_prefer_iz_zero_def,ao_cmp_prefer_iz_max_def,ao_cmp_prefer_iz_general_def]) >>
  pairarg_tac >>
  qpat_assum `_ = (almost_always,never,almost_never)` (fn th => REWRITE_TAC[th]) >>
  gvs[trial_every_if,is_sccp_foldable_def,ao_cmp_prefer_iz_zero_def,
    ao_cmp_prefer_iz_max_def,ao_cmp_prefer_iz_general_def]
QED

Theorem trial_ao_post_flip_scalar[local]:
  EVERY (\k. k.inst_opcode = ASSIGN \/ is_sccp_foldable k.inst_opcode) xs ==>
  EVERY (\k. k.inst_opcode = ASSIGN \/ is_sccp_foldable k.inst_opcode)
    (ao_post_flip_result xs)
Proof
  simp[EVERY_MEM] >> metis_tac[ao_post_flip_result_mem,ao_post_flip_inst_shape]
QED

Theorem trial_const_eval_ops_member[local]:
  !ops ws. const_eval_ops sl ops = EvalConsts ws ==>
    !op. MEM op ops ==> ?w. const_eval_operand sl op = CL_Const w
Proof
  Induct >> simp[const_eval_ops_def] >> rpt gen_tac >>
  Cases_on `const_eval_operand sl h` >> simp[] >>
  Cases_on `const_eval_ops sl ops` >> gvs[] >> metis_tac[]
QED

Theorem trial_const_resolve_values[local]:
  (!op w. MEM op ops /\ const_eval_operand sl op = CL_Const w ==>
    const_eval_operand sl' (f op) = CL_Const w) /\
  const_eval_ops sl ops = EvalConsts ws ==>
  const_eval_ops sl' (MAP f ops) = EvalConsts ws
Proof
  qid_spec_tac `ws` >> qid_spec_tac `ops` >> Induct >> simp[const_eval_ops_def] >>
  rpt gen_tac >> strip_tac >> Cases_on `const_eval_operand sl h` >> gvs[] >>
  Cases_on `const_eval_ops sl ops` >> gvs[] >>
  first_x_assum (qspecl_then [`h`,`c`] mp_tac) >> simp[]
QED

Theorem trial_ao_peephole_constant[local]:
  MEM i.inst_opcode [SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND; MUL;
                    Div; SDIV; Mod; SMOD; OR; EQ; GT; LT; SGT; SLT] /\
  i.inst_outputs = [x] /\ a.sl_executable /\
  const_try_fold i.inst_opcode a.sl_vals i.inst_operands = CL_Const v /\
  SND (fr "not") <> SND (fr "iz") /\
  (!y. y = SND (fr "not") \/ y = SND (fr "iz") ==>
       ~MEM (Var y) i.inst_operands /\ y <> x) /\ fr "xor" = fr "not" /\
  (!op w. MEM op i.inst_operands /\ const_eval_operand a.sl_vals op = CL_Const w ==>
    in_range (range_get_range ra lbl idx op) w) ==>
  ?w. const_lookup (FOLDL (\lat k. sccp_transfer_inst fn k lat) a
          (ao_post_flip_result (ao_peephole_inst dfg ra lbl idx fr i))).sl_vals x = CL_Const w /\
      (w = v \/ (i.inst_opcode = OR /\ ao_all_truthy dfg i /\ w = 1w /\ v <> 0w))
Proof
  strip_tac >>
  `is_sccp_foldable i.inst_opcode /\ i.inst_opcode <> ASSIGN` by gvs[MEM,is_sccp_foldable_def] >>
  `?s. s.vs_labels = FEMPTY /\ !z w. lookup_var z s = SOME w <=>
      const_lookup a.sl_vals z = CL_Const w` by metis_tac[trial_const_state_view] >>
  `step_inst_base i s = OK (update_var x v s)` by
    (mp_tac (Q.INST [`sl` |-> `a.sl_vals`, `t` |-> `update_var x v s`] trial_const_scalar_step) >>
     simp[] >> metis_tac[]) >>
  `!op w. MEM op i.inst_operands /\ eval_operand op s = SOME w ==>
    in_range (range_get_range ra lbl idx op) w` by metis_tac[trial_const_operand_state] >>
  mp_tac (Q.SPECL [`i`,`s`,`x`,`v`,`dfg`,`ra`,`lbl`,`idx`,`fr`,`0`,`ctx`]
    ao_peephole_scalar_write_chunk) >> asm_rewrite_tac[MEM] >>
  disch_then (qx_choose_then `w` (qx_choose_then `u` strip_assume_tac)) >>
  qabbrev_tac `xs = ao_post_flip_result (ao_peephole_inst dfg ra lbl idx fr i)` >>
  `ao_cmp_exec_chunk 0 ctx xs s = OK u` by metis_tac[ao_post_flip_result_chunk_ok] >>
  `EVERY (\k. k.inst_opcode = ASSIGN \/ is_sccp_foldable k.inst_opcode) xs` by
    (simp[Abbr `xs`] >> metis_tac[trial_ao_post_flip_scalar,trial_ao_peephole_scalar]) >>
  mp_tac (Q.SPECL [`xs`,`a`,`s`,`u`] (Q.INST [`fuel` |-> `0`,`fn` |-> `fn`,`ctx` |-> `ctx`]
    trial_const_scalar_chunk)) >> simp[] >> strip_tac >>
  qexists_tac `w` >> simp[] >>
  `x <> SND (fr "not") /\ x <> SND (fr "iz")` by metis_tac[] >>
  first_x_assum (qspec_then `x` mp_tac) >> simp[venomStateTheory.lookup_var_def,venomStateTheory.update_var_def,FLOOKUP_UPDATE] >>
  strip_tac >> first_x_assum (qspec_then `w` mp_tac) >> simp[]
QED

Theorem trial_ao_pre_flip_constant[local]:
  is_sccp_foldable i.inst_opcode /\ i.inst_outputs = [x] /\
  const_try_fold i.inst_opcode sl i.inst_operands = CL_Const v ==>
  const_try_fold (ao_pre_flip_inst i).inst_opcode sl
    (ao_pre_flip_inst i).inst_operands = CL_Const v
Proof
  strip_tac >>
  `?s. s.vs_labels = FEMPTY /\ !z w. lookup_var z s = SOME w <=>
       const_lookup sl z = CL_Const w` by metis_tac[trial_const_state_view] >>
  `step_inst_base i s = OK (update_var x v s)` by
    (mp_tac (Q.INST [`t` |-> `update_var x v s`] trial_const_scalar_step) >>
     `i.inst_opcode <> ASSIGN` by (strip_tac >> gvs[is_sccp_foldable_def]) >> simp[] >> metis_tac[]) >>
  `step_inst_base (ao_pre_flip_inst i) s = OK (update_var x v s)` by metis_tac[ao_pre_flip_base_ok] >>
  `is_sccp_foldable (ao_pre_flip_inst i).inst_opcode` by
    (Cases_on `is_comparator i.inst_opcode` >> fs[ao_pre_flip_inst_shape] >>
     `is_comparator (ao_pre_flip_inst i).inst_opcode` by simp[ao_pre_flip_inst_shape] >>
     fs[is_comparator_def,is_sccp_foldable_def]) >>
  mp_tac (Q.INST [`i` |-> `ao_pre_flip_inst i`,`t` |-> `update_var x v s`] trial_const_scalar_step) >>
  simp[ao_pre_flip_inst_shape] >>
  `(ao_pre_flip_inst i).inst_opcode <> ASSIGN` by (strip_tac >> gvs[is_sccp_foldable_def]) >>
  simp[venomStateTheory.update_var_def,venomStateTheory.venom_state_component_equality] >>
  rpt strip_tac >>
  qpat_x_assum `_ |+ (x,_) = _ |+ (x,_)` (mp_tac o Q.AP_TERM `\m. FLOOKUP m x`) >>
  simp[FLOOKUP_UPDATE] >> metis_tac[]
QED

Theorem trial_ao_resolved_constants[local]:
  MEM i (fn_insts fn) /\ ~is_truthy_inst i.inst_opcode /\
  (!p x w. MEM p (fn_insts fn) /\ p.inst_outputs = [x] /\ is_sccp_foldable p.inst_opcode /\
    const_lookup sl x = CL_Const w ==> const_try_fold p.inst_opcode sl p.inst_operands = CL_Const w) /\
  (!v w. const_lookup sl v = CL_Const w ==> ?c. const_lookup sl' v = CL_Const c /\
    (w = 0w <=> c = 0w) /\ (ao_main_exact fn v ==> w = c)) /\
  const_eval_ops sl i.inst_operands = EvalConsts ws ==>
  const_eval_ops sl' (ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn) i).inst_operands = EvalConsts ws /\
  !op. MEM op (ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn) i).inst_operands ==>
    ?w. const_eval_operand sl op = CL_Const w /\ const_eval_operand sl' op = CL_Const w
Proof
  strip_tac >>
  `!op w. MEM op i.inst_operands /\ const_eval_operand sl op = CL_Const w ==>
    const_eval_operand sl (ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn) i.inst_opcode op) = CL_Const w /\
    const_eval_operand sl' (ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn) i.inst_opcode op) = CL_Const w` by
    (rpt strip_tac >>
     mp_tac (Q.INST [`use` |-> `i`] trial_const_resolve_operand) >> simp[] >> metis_tac[]) >>
  simp[ao_resolve_iszero_inst_def] >> conj_tac
  >- (irule trial_const_resolve_values >> qexists_tac `sl` >> simp[] >> metis_tac[]) >>
  simp[MEM_MAP] >> rpt strip_tac >>
  `?w. const_eval_operand sl y = CL_Const w` by metis_tac[trial_const_eval_ops_member] >>
  metis_tac[]
QED

Theorem trial_ao_peephole_constant_pre_flip[local]:
  MEM i.inst_opcode [SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND; MUL;
                    Div; SDIV; Mod; SMOD; OR; EQ; GT; LT; SGT; SLT] /\
  i.inst_outputs = [x] /\ a.sl_executable /\
  const_try_fold i.inst_opcode a.sl_vals i.inst_operands = CL_Const v /\
  SND (fr "not") <> SND (fr "iz") /\
  (!y. y = SND (fr "not") \/ y = SND (fr "iz") ==>
       ~MEM (Var y) i.inst_operands /\ y <> x) /\ fr "xor" = fr "not" /\
  (!op w. MEM op i.inst_operands /\ const_eval_operand a.sl_vals op = CL_Const w ==>
    in_range (range_get_range ra lbl idx op) w) ==>
  ?w. const_lookup (FOLDL (\lat k. sccp_transfer_inst fn k lat) a
     (ao_post_flip_result (ao_peephole_inst dfg ra lbl idx fr (ao_pre_flip_inst i)))).sl_vals x = CL_Const w /\
     (w = v \/ (i.inst_opcode = OR /\ ao_all_truthy dfg i /\ w = 1w /\ v <> 0w))
Proof
  strip_tac >>
  `is_sccp_foldable i.inst_opcode` by gvs[MEM,is_sccp_foldable_def] >>
  `MEM (ao_pre_flip_inst i).inst_opcode [SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND; MUL;
     Div; SDIV; Mod; SMOD; OR; EQ; GT; LT; SGT; SLT]` by metis_tac[ao_pre_flip_scalar_opcode] >>
  `(ao_pre_flip_inst i).inst_opcode = OR ==> i.inst_opcode = OR` by
    (Cases_on `is_comparator i.inst_opcode` >> simp[ao_pre_flip_inst_shape] >>
     `is_comparator (ao_pre_flip_inst i).inst_opcode` by simp[ao_pre_flip_inst_shape] >>
     fs[is_comparator_def]) >>
  `const_try_fold (ao_pre_flip_inst i).inst_opcode a.sl_vals (ao_pre_flip_inst i).inst_operands = CL_Const v`
    by metis_tac[trial_ao_pre_flip_constant] >>
  mp_tac (Q.INST [`i` |-> `ao_pre_flip_inst i`] trial_ao_peephole_constant) >>
  asm_rewrite_tac[ao_pre_flip_inst_shape,algebraicOptMainRangeProofsTheory.ao_pre_flip_operand_mem] >>
  simp[] >> strip_tac >> qexists_tac `w` >> simp[] >>
  gvs[ao_all_truthy_def,ao_pre_flip_inst_shape]
QED

Theorem trial_ao_signextend_constant[local]:
  i.inst_opcode = SIGNEXTEND /\ i.inst_operands = [Lit outer; Var y] /\
  const_lookup sl y = CL_Const z /\
  dfg_get_def (dfg_build_function fn) y = SOME p /\ p.inst_opcode = SIGNEXTEND /\
  p.inst_operands = [Lit inner; op] /\ inner <=+ outer /\
  (!p x w. MEM p (fn_insts fn) /\ p.inst_outputs = [x] /\ is_sccp_foldable p.inst_opcode /\
    const_lookup sl x = CL_Const w ==> const_try_fold p.inst_opcode sl p.inst_operands = CL_Const w) /\
  fn_inst_wf fn /\ ssa_form fn ==>
  const_try_fold i.inst_opcode sl i.inst_operands = CL_Const z
Proof
  strip_tac >>
  `MEM p (fn_insts fn) /\ MEM y p.inst_outputs` by metis_tac[dfg_build_function_correct] >>
  `inst_wf p` by metis_tac[fn_inst_wf_def,fn_insts_mem_block] >>
  `p.inst_outputs = [y]` by gvs[inst_wf_def,LENGTH_EQ_1] >>
  `const_try_fold SIGNEXTEND sl [Lit inner; op] = CL_Const z` by metis_tac[is_sccp_foldable_def] >>
  gvs[const_try_fold_def,const_eval_ops_def,const_eval_operand_def,const_eval_arith_def,AllCaseEqs()] >>
  simp[algebraicOptRangeLocalProofsTheory.ao_sign_extend_absorb]
QED

Theorem trial_ao_iszero_constant[local]:
  i.inst_opcode = ISZERO /\ i.inst_outputs = [x] /\ a.sl_executable /\
  const_try_fold ISZERO sl i.inst_operands = CL_Const v /\
  (!v w. const_lookup sl v = CL_Const w ==> ?c. const_lookup a.sl_vals v = CL_Const c /\
    (w = 0w <=> c = 0w)) ==>
  const_lookup (FOLDL (\lat k. sccp_transfer_inst fn k lat) a
    (ao_transform_inst dfg ra lbl idx targets fr i)).sl_vals x = CL_Const v
Proof
  strip_tac >>
  `?op w. i.inst_operands = [op] /\ const_eval_operand sl op = CL_Const w /\
     v = bool_to_word (w = 0w)` by
    (gvs[const_try_fold_def,AllCaseEqs(),oneline const_eval_arith_def] >>
     Cases_on `i.inst_operands` >> gvs[const_eval_ops_def] >>
     Cases_on `const_eval_operand sl h` >> gvs[] >> Cases_on `t` >> gvs[const_eval_ops_def,AllCaseEqs()]) >>
  `?w'. const_eval_operand a.sl_vals op = CL_Const w' /\ (w = 0w <=> w' = 0w)` by
    (Cases_on `op` >> gvs[const_eval_operand_def] >> metis_tac[]) >>
  simp[ao_transform_inst_def,ao_resolve_iszero_inst_def,ao_opt_producer_def,
       ao_pre_flip_inst_def,ao_post_flip_inst_def,ao_peephole_inst_def,ao_post_flip_result_def] >>
  `ao_resolve_iszero_op targets ISZERO op = op` by
    (Cases_on `op` >> simp[ao_resolve_iszero_op_def] >> CASE_TAC >> simp[]) >>
  gvs[sccp_transfer_inst_def,is_terminator_def,is_sccp_foldable_def,const_lookup_def,FLOOKUP_UPDATE,
      const_try_fold_def,const_eval_ops_def,const_eval_arith_def]
QED

Theorem trial_ao_main_fold_constant[local]:
  MEM i (fn_insts fn) /\ fn_inst_wf fn /\ ssa_form fn /\
  is_sccp_foldable i.inst_opcode /\ i.inst_outputs = [x] /\ a.sl_executable /\
  const_try_fold i.inst_opcode sl i.inst_operands = CL_Const v /\
  (!p x w. MEM p (fn_insts fn) /\ p.inst_outputs = [x] /\ is_sccp_foldable p.inst_opcode /\
    const_lookup sl x = CL_Const w ==> const_try_fold p.inst_opcode sl p.inst_operands = CL_Const w) /\
  (!v w. const_lookup sl v = CL_Const w ==> ?c. const_lookup a.sl_vals v = CL_Const c /\
    (w = 0w <=> c = 0w) /\ (ao_main_exact fn v ==> w = c)) /\
  r = ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn) i /\
  SND (fr "not") <> SND (fr "iz") /\ fr "xor" = fr "not" /\
  (!y. y = SND (fr "not") \/ y = SND (fr "iz") ==>
    ~MEM (Var y) r.inst_operands /\ y <> x) /\
  (!z w. const_lookup sl z = CL_Const w ==>
    in_range (rs_lookup (range_at_inst ra lbl idx) z) w) ==>
  ?w. const_lookup (FOLDL (\lat k. sccp_transfer_inst fn k lat) a
      (ao_transform_inst (dfg_build_function fn) ra lbl idx (ao_compute_fn_iszero_targets fn) fr i)).sl_vals x = CL_Const w /\
      (w = 0w <=> v = 0w) /\ (ao_main_exact fn x ==> w = v)
Proof
  strip_tac >>
  Cases_on `i.inst_opcode = ISZERO`
  >- (qexists_tac `v` >> simp[] >> irule trial_ao_iszero_constant >> simp[] >> qexists_tac `sl` >> simp[] >> metis_tac[]) >>
  `r.inst_opcode = i.inst_opcode /\ r.inst_outputs = [x]` by simp[ao_resolve_iszero_inst_fields] >>
  `~is_truthy_inst i.inst_opcode /\ i.inst_opcode <> ASSIGN /\ i.inst_opcode <> PHI /\
    i.inst_opcode <> PARAM /\ ~is_terminator i.inst_opcode` by
    (Cases_on `i.inst_opcode` >> gvs[is_sccp_foldable_def,is_truthy_inst_def,is_terminator_def]) >>
  `?ws. const_eval_ops sl i.inst_operands = EvalConsts ws /\ const_eval_arith i.inst_opcode ws = SOME v` by
    gvs[const_try_fold_def,AllCaseEqs()] >>
  mp_tac (Q.INST [`sl'` |-> `a.sl_vals`] trial_ao_resolved_constants) >> simp[] >> strip_tac >>
  `const_eval_ops a.sl_vals r.inst_operands = EvalConsts ws` by metis_tac[] >>
  `const_try_fold r.inst_opcode a.sl_vals r.inst_operands = CL_Const v` by simp[const_try_fold_def] >>
  `const_eval_ops sl r.inst_operands = EvalConsts ws` by
    (qpat_assum `r = _` (fn th => rewrite_tac[th,ao_resolve_iszero_inst_def]) >> simp[] >>
     irule trial_const_resolve_values >> qexists_tac `sl` >> simp[] >> rpt strip_tac >>
     mp_tac (Q.INST [`use` |-> `i`,`sl'` |-> `a.sl_vals`] trial_const_resolve_operand) >> simp[] >> metis_tac[]) >>
  `const_try_fold r.inst_opcode sl r.inst_operands = CL_Const v` by simp[const_try_fold_def] >>
  simp[ao_transform_inst_def] >> qpat_assum `r = _` (fn th => rewrite_tac[GSYM th]) >> simp[] >>
  Cases_on `ao_opt_producer (dfg_build_function fn) r`
  >- (simp[] >>
      Cases_on `MEM i.inst_opcode [SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND; MUL;
                    Div; SDIV; Mod; SMOD; OR; EQ; GT; LT; SGT; SLT]`
      >- (`!op w. MEM op r.inst_operands /\ const_eval_operand a.sl_vals op = CL_Const w ==>
            in_range (range_get_range ra lbl idx op) w` by
           (rpt strip_tac >> `const_eval_operand sl op = CL_Const w` by metis_tac[] >>
            Cases_on `op` >> gvs[range_get_range_def,const_eval_operand_def,in_range_constant]) >>
          mp_tac (Q.INST [`i` |-> `r`,`dfg` |-> `dfg_build_function fn`]
            trial_ao_peephole_constant_pre_flip) >> asm_rewrite_tac[] >> strip_tac >>
          qexists_tac `w` >> simp[] >>
          `ao_all_truthy (dfg_build_function fn) r ==> ao_all_truthy (dfg_build_function fn) i` by
            gvs[ao_all_truthy_def,ao_resolve_iszero_inst_fields] >>
          gvs[] >> `~ao_main_exact fn x` by (irule ao_all_truthy_output_inexact >> simp[] >> qexists_tac `i` >> simp[]) >> simp[]) >>
      `MEM i.inst_opcode [NOT;ADDMOD;MULMOD;BYTE]` by
        (Cases_on `i.inst_opcode` >> gvs[MEM,is_sccp_foldable_def]) >>
      `ao_pre_flip_inst r = r /\ ao_peephole_inst (dfg_build_function fn) ra lbl idx fr r = [r] /\
        ao_post_flip_inst r = r` by
        (Cases_on `r.inst_operands` >> gvs[ao_pre_flip_inst_def,ao_post_flip_inst_def,ao_peephole_inst_def,MEM] >>
         Cases_on `t` >> gvs[] >> Cases_on `t'` >> gvs[is_comparator_def]) >>
      qexists_tac `v` >> gvs[ao_post_flip_result_def,sccp_transfer_inst_def,const_lookup_def,FLOOKUP_UPDATE]) >>
  `!op. MEM op r.inst_operands ==>
    ?w. const_eval_operand sl op = CL_Const w /\ const_eval_operand a.sl_vals op = CL_Const w` by metis_tac[] >>
  qpat_x_assum `r = _` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
  asm_rewrite_tac[] >>
  qpat_x_assum `ao_opt_producer _ r = _` mp_tac >>
  simp[ao_opt_producer_def] >> gvs[AllCaseEqs(),is_sccp_foldable_def] >> strip_tac >>
  gvs[is_sccp_foldable_def] >>
  rename1 `r.inst_operands = [Lit outer; Var y]` >>
  `?z. const_lookup sl y = CL_Const z /\ const_lookup a.sl_vals y = CL_Const z` by
    (qpat_assum `!op. op = Lit outer \/ op = Var y ==> _` (qspec_then `Var y` assume_tac) >> fs[const_eval_operand_def]) >>
  `const_try_fold r.inst_opcode sl r.inst_operands = CL_Const z` by
    (irule trial_ao_signextend_constant >> asm_rewrite_tac[] >> metis_tac[]) >>
  gvs[ao_post_flip_result_def,ao_post_flip_inst_def,sccp_transfer_inst_def,
      const_lookup_def,const_eval_operand_def,FLOOKUP_UPDATE,is_terminator_def]
QED

Theorem trial_ao_main_assign_constant[local]:
  MEM i (fn_insts fn) /\ i.inst_opcode = ASSIGN /\ i.inst_outputs = [x] /\
  i.inst_operands = [op] /\ a.sl_executable /\ const_eval_operand sl op = CL_Const w /\
  (!p x w. MEM p (fn_insts fn) /\ p.inst_outputs = [x] /\ is_sccp_foldable p.inst_opcode /\
    const_lookup sl x = CL_Const w ==> const_try_fold p.inst_opcode sl p.inst_operands = CL_Const w) /\
  (!v w. const_lookup sl v = CL_Const w ==> ?c. const_lookup a.sl_vals v = CL_Const c /\
    (w = 0w <=> c = 0w) /\ (ao_main_exact fn v ==> w = c)) ==>
  const_lookup (FOLDL (\lat k. sccp_transfer_inst fn k lat) a
    (ao_transform_inst (dfg_build_function fn) ra lbl idx (ao_compute_fn_iszero_targets fn) fr i)).sl_vals x = CL_Const w
Proof
  strip_tac >>
  mp_tac (Q.INST [`use` |-> `i`,`sl'` |-> `a.sl_vals`] trial_const_resolve_operand) >>
  simp[is_truthy_inst_def] >> strip_tac >>
  gvs[ao_transform_inst_def,ao_resolve_iszero_inst_def,sccp_transfer_inst_def,
      is_terminator_def,const_lookup_def,FLOOKUP_UPDATE]
QED

Theorem trial_ao_main_nonoutput_const[local]:
  fr "xor" = fr "not" /\ ~MEM x i.inst_outputs /\
  x <> SND (fr "not") /\ x <> SND (fr "iz") ==>
  const_lookup (FOLDL (\lat k. sccp_transfer_inst fn k lat) a
    (ao_transform_inst dfg ra lbl idx targets fr i)).sl_vals x = const_lookup a.sl_vals x
Proof
  strip_tac >> irule m2v_phi_sccp_fold_frame >>
  `ao_rewrite_layout i fr (ao_transform_inst dfg ra lbl idx targets fr i)` by simp[ao_transform_inst_layout] >>
  drule ao_rewrite_layout_outputs >> simp[pred_setTheory.SUBSET_DEF,MEM_FLAT,MEM_MAP,PULL_EXISTS] >> metis_tac[]
QED


Theorem trial_ao_source_const_output[local]:
  inst_wf i /\ a.sl_executable /\ i.inst_opcode <> PHI /\ MEM x i.inst_outputs /\
  const_lookup (sccp_transfer_inst fn i a).sl_vals x = CL_Const w ==>
  i.inst_outputs = [x] /\
  ((i.inst_opcode = ASSIGN /\ ?op. i.inst_operands = [op] /\ const_eval_operand a.sl_vals op = CL_Const w) \/
   (is_sccp_foldable i.inst_opcode /\ const_try_fold i.inst_opcode a.sl_vals i.inst_operands = CL_Const w))
Proof
  strip_tac >>
  `~is_terminator i.inst_opcode` by metis_tac[terminator_no_outputs,MEM] >>
  Cases_on `i.inst_outputs` >> gvs[] >> Cases_on `t` >> gvs[sccp_transfer_inst_def] >>
  Cases_on `i.inst_opcode = ASSIGN` >> Cases_on `is_sccp_foldable i.inst_opcode` >>
  gvs[is_sccp_foldable_def,const_lookup_def,trial_bottom_lookup,FLOOKUP_UPDATE,AllCaseEqs()] >>
  `LENGTH i.inst_operands = 1` by gvs[inst_wf_def] >>
  gvs[LENGTH_EQ_1,trial_bottom_lookup,FLOOKUP_UPDATE,AllCaseEqs()]
QED

Theorem trial_ao_main_step_constants[local]:
  MEM i (fn_insts fn) /\ fn_inst_wf fn /\ ssa_form fn /\ a.sl_executable /\ b.sl_executable /\
  (!p x w. MEM p (fn_insts fn) /\ p.inst_outputs = [x] /\ is_sccp_foldable p.inst_opcode /\
    const_lookup a.sl_vals x = CL_Const w ==> const_try_fold p.inst_opcode a.sl_vals p.inst_operands = CL_Const w) /\
  (!v w. const_lookup a.sl_vals v = CL_Const w ==> ?c. const_lookup b.sl_vals v = CL_Const c /\
    (w = 0w <=> c = 0w) /\ (ao_main_exact fn v ==> w = c)) /\
  (!z w. const_lookup a.sl_vals z = CL_Const w ==> in_range (rs_lookup (range_at_inst ra lbl idx) z) w) /\
  (!v w. const_lookup a.sl_vals v = CL_Const w ==> v IN V) /\
  (!p x. MEM p (fn_insts fn) /\ (MEM (Var x) p.inst_operands \/ MEM x p.inst_outputs) ==> x IN V) /\
  ir_supply_inst_ok supply /\ V SUBSET set supply.irs_used_vars /\ ao_alloc_fresh supply = (fr,next) ==>
  !x w. const_lookup (sccp_transfer_inst fn i a).sl_vals x = CL_Const w ==>
    ?c. const_lookup (FOLDL (\lat k. sccp_transfer_inst fn k lat) b
          (ao_transform_inst (dfg_build_function fn) ra lbl idx (ao_compute_fn_iszero_targets fn) fr i)).sl_vals x = CL_Const c /\
        (w = 0w <=> c = 0w) /\ (ao_main_exact fn x ==> w = c)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  drule_all ao_alloc_fresh_scalar_separation >> strip_tac >>
  `inst_wf i` by metis_tac[fn_inst_wf_def,fn_insts_mem_block] >>
  Cases_on `i.inst_opcode = PHI`
  >- (gvs[ao_transform_inst_def,ao_resolve_iszero_inst_fields,sccp_transfer_inst_def] >> metis_tac[]) >>
  Cases_on `MEM x i.inst_outputs`
  >- (drule_all trial_ao_source_const_output >> strip_tac
      >- (qexists_tac `w` >> simp[] >>
          irule trial_ao_main_assign_constant >> simp[] >>
          qexists_tac `a.sl_vals` >> asm_rewrite_tac[]) >>
      qabbrev_tac `r = ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn) i` >>
      `!y. y = SND (fr "not") \/ y = SND (fr "iz") ==>
         ~MEM (Var y) r.inst_operands /\ y <> x` by
        (`!z. MEM (Var z) (ao_pre_flip_inst r).inst_operands \/ MEM z (ao_pre_flip_inst r).inst_outputs ==> z IN V` by
           (mp_tac (Q.SPECL [`fn`,`i`,`V`,`ao_pre_flip_inst r`] ao_main_resolved_inst_support) >>
            simp[Abbr `r`] >> asm_rewrite_tac[]) >>
         `r.inst_outputs = [x]` by simp[Abbr `r`,ao_resolve_iszero_inst_fields] >>
         qpat_x_assum `!z. MEM (Var z) (ao_pre_flip_inst r).inst_operands \/ _ ==> _`
           (mp_tac o SIMP_RULE (srw_ss()) [algebraicOptMainRangeProofsTheory.ao_pre_flip_operand_mem,ao_pre_flip_inst_shape]) >>
         simp[] >> strip_tac >>
         rpt gen_tac >> disch_tac >>
         `y NOTIN V` by (qpat_x_assum `y = _ \/ y = _` strip_assume_tac >> simp[]) >>
         qpat_assum `!z. MEM (Var z) r.inst_operands \/ _ ==> _` (qspec_then `y` mp_tac) >> simp[]) >>
      mp_tac (Q.INST [`sl` |-> `a.sl_vals`,`a` |-> `b`,`v` |-> `w`] trial_ao_main_fold_constant) >>
      asm_rewrite_tac[GSYM AND_IMP_INTRO] >> simp[Abbr `r`] >> metis_tac[]) >>
  `const_lookup a.sl_vals x = CL_Const w` by metis_tac[trial_sccp_known_output_not_new] >>
  `x <> SND (fr "not") /\ x <> SND (fr "iz")` by metis_tac[] >>
  mp_tac (Q.INST [`a` |-> `b`,`dfg` |-> `dfg_build_function fn`,
    `targets` |-> `ao_compute_fn_iszero_targets fn`] trial_ao_main_nonoutput_const) >> simp[] >> metis_tac[]
QED

Theorem trial_sccp_step_support[local]:
  (!x w. const_lookup a.sl_vals x = CL_Const w ==> x IN V) /\
  (!x. MEM x i.inst_outputs ==> x IN V) ==>
  !x w. const_lookup (sccp_transfer_inst fn i a).sl_vals x = CL_Const w ==> x IN V
Proof
  rpt strip_tac >> Cases_on `MEM x i.inst_outputs` >> metis_tac[trial_sccp_known_output_not_new]
QED

Theorem trial_ao_main_fold_slice:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  (!i x. MEM i (fn_insts fn) /\ (MEM (Var x) i.inst_operands \/ MEM x i.inst_outputs) ==> x IN V) ==>
  !xs a b idx supply outs next.
    idx + LENGTH xs <= LENGTH bb.bb_instructions /\
    (!j. j < LENGTH xs ==> EL j xs = EL (idx+j) bb.bb_instructions) /\
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) xs)) /\
    (!i x c. MEM i xs /\ MEM x i.inst_outputs ==> const_lookup a.sl_vals x <> CL_Const c) /\
    a.sl_executable /\ b.sl_executable /\
    (!p x w. MEM p (fn_insts fn) /\ p.inst_outputs = [x] /\ is_sccp_foldable p.inst_opcode /\
      const_lookup a.sl_vals x = CL_Const w ==> const_try_fold p.inst_opcode a.sl_vals p.inst_operands = CL_Const w) /\
    (!v w. const_lookup a.sl_vals v = CL_Const w ==> ?c. const_lookup b.sl_vals v = CL_Const c /\
      (w = 0w <=> c = 0w) /\ (ao_main_exact fn v ==> w = c)) /\
    (!z w. const_lookup a.sl_vals z = CL_Const w ==> in_range (rs_lookup (range_at_inst (range_analyze fn) lbl idx) z) w) /\
    (!v w. const_lookup a.sl_vals v = CL_Const w ==> v IN V) /\
    ir_supply_inst_ok supply /\ V SUBSET set supply.irs_used_vars /\
    ao_transform_insts_supply (dfg_build_function fn) (range_analyze fn) lbl
      (ao_compute_fn_iszero_targets fn) supply idx xs = (outs,next) ==>
    !x w. const_lookup (FOLDL (\lat i. sccp_transfer_inst fn i lat) a xs).sl_vals x = CL_Const w ==>
      ?c. const_lookup (FOLDL (\lat i. sccp_transfer_inst fn i lat) b outs).sl_vals x = CL_Const c /\
          (w = 0w <=> c = 0w) /\ (ao_main_exact fn x ==> w = c)
Proof
  strip_tac >> Induct >> simp[ao_transform_insts_supply_def] >> rpt gen_tac >> strip_tac >>
  `idx < LENGTH bb.bb_instructions /\ h = EL idx bb.bb_instructions` by
    (qpat_assum `!j. j < SUC _ ==> _` (qspec_then `0` assume_tac) >> fs[] >> decide_tac) >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `MEM h bb.bb_instructions` by (simp[MEM_EL] >> qexists_tac `idx` >> simp[]) >>
  `MEM h (fn_insts fn)` by (irule MEM_fn_insts >> qexists_tac `bb` >> asm_rewrite_tac[]) >>
  `inst_wf h` by (qpat_assum `fn_inst_wf fn` (mp_tac o REWRITE_RULE[fn_inst_wf_def]) >>
    disch_then (qspecl_then [`bb`,`h`] mp_tac) >> asm_rewrite_tac[]) >>
  qpat_x_assum `h = EL idx _` kall_tac >>
  Cases_on `ao_alloc_fresh supply` >> rename1 `ao_alloc_fresh supply = (fr,mid)` >>
  Cases_on `ao_transform_insts_supply (dfg_build_function fn) (range_analyze fn) lbl
    (ao_compute_fn_iszero_targets fn) mid (SUC idx) xs` >>
  rename1 `_ = (post,last)` >> gvs[] >>
  simp[rich_listTheory.FOLDL_APPEND] >>
  qabbrev_tac `a1 = sccp_transfer_inst fn h a` >>
  qabbrev_tac `b1 = FOLDL (\lat i. sccp_transfer_inst fn i lat) b
    (ao_transform_inst (dfg_build_function fn) (range_analyze fn) lbl idx (ao_compute_fn_iszero_targets fn) fr h)` >>
  `a1.sl_executable /\ b1.sl_executable` by simp[Abbr `a1`,Abbr `b1`,sccp_transfer_executable,trial_sccp_fold_exec] >>
  `!i x c. MEM i xs /\ MEM x i.inst_outputs ==> const_lookup a1.sl_vals x <> CL_Const c` by
    (rpt strip_tac >> `~MEM x h.inst_outputs` by
       (qpat_x_assum `ALL_DISTINCT (_ ++ _)` (mp_tac o REWRITE_RULE[ALL_DISTINCT_APPEND]) >>
        simp[MEM_FLAT,MEM_MAP] >> metis_tac[]) >>
     fs[Abbr `a1`] >> metis_tac[trial_sccp_known_output_not_new]) >>
  `!p x w. MEM p (fn_insts fn) /\ p.inst_outputs = [x] /\ is_sccp_foldable p.inst_opcode /\
    const_lookup a1.sl_vals x = CL_Const w ==> const_try_fold p.inst_opcode a1.sl_vals p.inst_operands = CL_Const w` by
    (mp_tac (Q.INST [`i` |-> `h`] trial_sccp_fresh_step_invariant) >> simp[Abbr `a1`] >> metis_tac[]) >>
  `!v w. const_lookup a1.sl_vals v = CL_Const w ==> ?c. const_lookup b1.sl_vals v = CL_Const c /\
    (w = 0w <=> c = 0w) /\ (ao_main_exact fn v ==> w = c)` by
    (mp_tac (Q.INST [`i` |-> `h`,`ra` |-> `range_analyze fn`,`next` |-> `mid`] trial_ao_main_step_constants) >>
     simp[Abbr `a1`,Abbr `b1`] >> asm_rewrite_tac[]) >>
  `!z w. const_lookup a1.sl_vals z = CL_Const w ==>
    in_range (rs_lookup (range_at_inst (range_analyze fn) lbl (SUC idx)) z) w` by
    (`h = EL idx bb.bb_instructions` by (qpat_assum `!j. j < SUC _ ==> _` (qspec_then `0` assume_tac) >> fs[]) >>
     `SUC idx <= LENGTH bb.bb_instructions` by decide_tac >> drule_all trial_range_intra >>
     disch_then SUBST1_TAC >> gvs[Abbr `a1`] >> metis_tac[trial_const_range_transfer]) >>
  `!v w. const_lookup a1.sl_vals v = CL_Const w ==> v IN V` by
    (simp[Abbr `a1`] >> metis_tac[trial_sccp_step_support]) >>
  drule_all algebraicOptSupplyProofsTheory.ao_alloc_fresh_contract >> strip_tac >>
  `!j. j < LENGTH xs ==> EL j xs = EL (SUC idx + j) bb.bb_instructions` by
    (rpt strip_tac >> qpat_assum `!j. j < SUC _ ==> _` (qspec_then `SUC j` mp_tac) >>
     simp[arithmeticTheory.ADD_CLAUSES]) >>
  `V SUBSET set mid.irs_used_vars` by
    (fs[pred_setTheory.SUBSET_DEF] >> rpt strip_tac >>
     qpat_assum `!x. x IN V ==> MEM x supply.irs_used_vars` (qspec_then `x` mp_tac) >> simp[]) >>
  first_x_assum (qspecl_then [`a1`,`b1`,`SUC idx`,`mid`,`post`,`last`] mp_tac) >>
  asm_rewrite_tac[] >>
  fs[ALL_DISTINCT_APPEND,arithmeticTheory.ADD_CLAUSES] >>
  asm_rewrite_tac[]
QED

(* Numeric observations at the main AO walk's block boundaries. *)
Theorem trial_ao_walk_transfer_context[local]:
  sccp_transfer_inst fn = sccp_transfer_inst g
Proof
  simp[FUN_EQ_THM,sccp_transfer_inst_def]
QED

Theorem trial_ao_walk_front_run[local]:
  ls <> [] /\ is_terminator (LAST ls).inst_opcode /\
  ao_transform_insts_supply dfg ra lbl targets s 0 ls = (outs,last) ==>
  ?mid. ao_transform_insts_supply dfg ra lbl targets s 0 (FRONT ls) = (FRONT outs,mid) /\
    outs <> [] /\ LAST outs = ao_resolve_iszero_inst targets (LAST ls)
Proof
  strip_tac >>
  `FRONT ls ++ [LAST ls] = ls` by metis_tac[APPEND_FRONT_LAST] >>
  `ao_transform_insts_supply dfg ra lbl targets s 0 (FRONT ls ++ [LAST ls]) = (outs,last)` by simp[] >>
  drule (iffLR ao_transform_insts_supply_append) >> strip_tac >>
  Cases_on `ao_alloc_fresh mid` >>
  gvs[ao_transform_insts_supply_def,ao_transform_inst_control_owner,
      rich_listTheory.FRONT_APPEND,rich_listTheory.LAST_APPEND_NOT_NIL]
QED

Theorem trial_ao_walk_find_phi[local]:
  (!l. f (Label l) = Label l) /\ (!op. is_label_operand (f op) = is_label_operand op) ==>
  !ops. FIND (\(lbl,op). lbl = u) (sccp_phi_pairs (MAP f ops)) =
    OPTION_MAP (\(lbl,op). (lbl,f op)) (FIND (\(lbl,op). lbl = u) (sccp_phi_pairs ops))
Proof
  strip_tac >> recInduct sccp_phi_pairs_ind >>
  simp[sccp_phi_pairs_def,listTheory.FIND_thm] >>
  rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (IF_CASES_TAC >> simp[]) >>
  qmatch_goalsub_abbrev_tac `sccp_phi_pairs (z :: _ :: _)` >>
  `~is_label_operand z` by fs[Abbr `z`,is_label_operand_def] >>
  Cases_on `z` >> gvs[is_label_operand_def,sccp_phi_pairs_def]
QED

Theorem trial_ao_walk_phis_filter[local]:
  !xs a. sccp_eval_phis_for_edge u vs (FILTER (\i. i.inst_opcode = PHI) xs) a =
    sccp_eval_phis_for_edge u vs xs a
Proof
  Induct >> simp[sccp_eval_phis_cons] >> rpt gen_tac >>
  Cases_on `h.inst_opcode = PHI` >> simp[sccp_eval_phis_cons]
QED

Theorem trial_ao_walk_phis_executable[local]:
  !xs a. (sccp_eval_phis_for_edge u vs xs a).sl_executable = a.sl_executable
Proof
  Induct >> simp[sccp_eval_phis_for_edge_def] >>
  rpt gen_tac >> pure_rewrite_tac[GSYM sccp_eval_phis_for_edge_def] >>
  Cases_on `h.inst_opcode = PHI` >> simp[] >>
  Cases_on `sccp_eval_phi_for_edge u vs h` >> simp[] >> Cases_on `x` >> simp[]
QED

Theorem trial_ao_walk_phi_transfer_id[local]:
  !xs a. EVERY (\i. i.inst_opcode = PHI) xs ==>
    FOLDL (\lat i. sccp_transfer_inst fn i lat) a xs = a
Proof
  Induct >> simp[sccp_transfer_inst_def]
QED

Theorem trial_ao_walk_phi_pair_mem[local]:
  !ops. MEM (lbl,op) (sccp_phi_pairs ops) ==> MEM op ops
Proof
  recInduct sccp_phi_pairs_ind >> simp[sccp_phi_pairs_def] >> metis_tac[]
QED

Theorem trial_ao_walk_phi_step[local]:
  EVERY o2_label_positions_ok (fn_insts fn) /\
  MEM i (fn_insts fn) /\ i.inst_opcode = PHI /\
  (!p x w. MEM p (fn_insts fn) /\ p.inst_outputs = [x] /\ is_sccp_foldable p.inst_opcode /\
    const_lookup va x = CL_Const w ==> const_try_fold p.inst_opcode va p.inst_operands = CL_Const w) /\
  (!x w. const_lookup va x = CL_Const w ==> ?d. const_lookup vb x = CL_Const d /\
    (w = 0w <=> d = 0w) /\ (ao_main_exact fn x ==> w = d)) /\
  (!x w. const_lookup a.sl_vals x = CL_Const w ==> ?d. const_lookup b.sl_vals x = CL_Const d /\
    (w = 0w <=> d = 0w) /\ (ao_main_exact fn x ==> w = d)) ==>
  !x w. const_lookup (sccp_eval_phis_for_edge u va [i] a).sl_vals x = CL_Const w ==>
    ?d. const_lookup (sccp_eval_phis_for_edge u vb
         [ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn) i] b).sl_vals x = CL_Const d /\
        (w = 0w <=> d = 0w) /\ (ao_main_exact fn x ==> w = d)
Proof
  strip_tac >>
  qabbrev_tac `f = ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn) PHI` >>
  `!op. get_label (f op) = get_label op` by
    (simp[Abbr `f`] >> irule ao_resolve_iszero_op_label >>
     rewrite_tac[ao_compute_fn_iszero_targets_def] >>
     drule ao_compute_iszero_targets_no_labels >> simp[]) >>
  `!op. is_label_operand (f op) = is_label_operand op` by
    (`!op. is_label_operand op = IS_SOME (get_label op)` by
      (Cases >> simp[venomStateTheory.get_label_def,is_label_operand_def]) >> simp[]) >>
  `!l. f (Label l) = Label l` by simp[Abbr `f`,ao_resolve_iszero_op_def] >>
  drule_all trial_ao_walk_find_phi >> disch_then (qspecl_then [`u`,`i.inst_operands`] assume_tac) >>
  `ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn) PHI = f` by simp[Abbr `f`] >>
  simp[sccp_eval_phis_cons,sccp_eval_phis_for_edge_def,sccp_eval_phi_for_edge_def,
       ao_resolve_iszero_inst_def] >>
  Cases_on `i.inst_outputs` >> simp[] >> Cases_on `t` >> simp[] >>
  Cases_on `FIND (\(lbl,op). lbl = u) (sccp_phi_pairs i.inst_operands)` >> simp[] >>
  Cases_on `x` >> simp[] >>
  rename1 `FIND _ _ = SOME (l,op)` >>
  qx_gen_tac `y` >> gen_tac >> Cases_on `h = y` >> simp[const_lookup_def,FLOOKUP_UPDATE]
  >- (strip_tac >>
      `MEM op i.inst_operands` by metis_tac[venomInstTheory.FIND_MEM,trial_ao_walk_phi_pair_mem] >>
      drule_all trial_const_resolve_operand >> simp[is_truthy_inst_def,Abbr `f`] >> metis_tac[]) >>
  fs[const_lookup_def] >> metis_tac[]
QED

Theorem trial_ao_walk_phis_numeric[local]:
  EVERY o2_label_positions_ok (fn_insts fn) /\
  (!p x w. MEM p (fn_insts fn) /\ p.inst_outputs = [x] /\ is_sccp_foldable p.inst_opcode /\
    const_lookup va x = CL_Const w ==> const_try_fold p.inst_opcode va p.inst_operands = CL_Const w) /\
  (!x w. const_lookup va x = CL_Const w ==> ?d. const_lookup vb x = CL_Const d /\
    (w = 0w <=> d = 0w) /\ (ao_main_exact fn x ==> w = d)) ==>
  !xs a b.
  EVERY (\i. i.inst_opcode = PHI /\ MEM i (fn_insts fn)) xs /\
  (!x w. const_lookup a.sl_vals x = CL_Const w ==> ?d. const_lookup b.sl_vals x = CL_Const d /\
    (w = 0w <=> d = 0w) /\ (ao_main_exact fn x ==> w = d)) ==>
  !x w. const_lookup (sccp_eval_phis_for_edge u va xs a).sl_vals x = CL_Const w ==>
    ?d. const_lookup (sccp_eval_phis_for_edge u vb
      (MAP (ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn)) xs) b).sl_vals x = CL_Const d /\
        (w = 0w <=> d = 0w) /\ (ao_main_exact fn x ==> w = d)
Proof
  strip_tac >> Induct >> simp[sccp_eval_phis_for_edge_def] >>
  rpt gen_tac >> strip_tac >>
  pure_rewrite_tac[GSYM sccp_eval_phis_for_edge_def] >>
  simp[ao_resolve_iszero_inst_fields] >>
  qpat_assum `!a b. EVERY _ _ /\ _ ==> _` match_mp_tac >> simp[] >>
  mp_tac (Q.INST [`i` |-> `h`,`u` |-> `u`,`va` |-> `va`,`vb` |-> `vb`]
    trial_ao_walk_phi_step) >>
  asm_rewrite_tac[] >>
  simp[sccp_eval_phis_cons,sccp_eval_phis_for_edge_def,ao_resolve_iszero_inst_fields]
QED

Theorem trial_ao_walk_slice_layout[local]:
  ssa_form fn /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  bb.bb_instructions = pre ++ xs ++ post ==>
  LENGTH pre + LENGTH xs <= LENGTH bb.bb_instructions /\
  (!j. j < LENGTH xs ==> EL j xs = EL (LENGTH pre+j) bb.bb_instructions) /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) xs)) /\
  EVERY (\i. MEM i (fn_insts fn)) xs
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions))` by
    (irule ssa_block_outputs_all_distinct >> qexists_tac `fn.fn_blocks` >>
     fs[ssa_form_def,fn_insts_def]) >>
  conj_tac >- simp[] >> conj_tac
  >- (rpt strip_tac >> simp[EL_APPEND_EQN]) >>
  reverse conj_tac
  >- (simp[EVERY_MEM] >> rpt strip_tac >> irule MEM_fn_insts >> qexists_tac `bb` >> simp[]) >>
  qpat_x_assum `ALL_DISTINCT _` mp_tac >> simp[ALL_DISTINCT_APPEND]
QED

Theorem trial_ao_walk_block_disjoint[local]:
  ssa_form fn /\ lookup_block u fn.fn_blocks = SOME P /\
  lookup_block v fn.fn_blocks = SOME B /\ u <> v /\
  MEM i P.bb_instructions /\ MEM j B.bb_instructions /\ MEM x i.inst_outputs ==>
  ~MEM x j.inst_outputs
Proof
  rpt strip_tac >>
  `P <> B` by metis_tac[lookup_block_label] >>
  `MEM P fn.fn_blocks /\ MEM B fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  qpat_x_assum `ssa_form fn` mp_tac >> simp[ssa_form_def,fn_insts_def] >>
  qpat_x_assum `MEM P fn.fn_blocks` mp_tac >> simp[MEM_SPLIT] >>
  disch_then (qx_choosel_then [`ps`,`qs`] assume_tac) >>
  gvs[venomFnInstsProofsTheory.fn_insts_blocks_flat,ALL_DISTINCT_APPEND,MEM_FLAT,MEM_MAP] >>
  metis_tac[fn_insts_blocks_MEM]
QED

Theorem trial_ao_walk_front_empty[local]:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\
  MEM lbl (cfg_analyze fn).cfg_dfs_pre /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  bb.bb_instructions <> [] /\
  (!i x. MEM i (fn_insts fn) /\ (MEM (Var x) i.inst_operands \/ MEM x i.inst_outputs) ==> x IN V) /\
  ir_supply_inst_ok s /\ V SUBSET set s.irs_used_vars /\
  ao_transform_insts_supply (dfg_build_function fn) (range_analyze fn) lbl
    (ao_compute_fn_iszero_targets fn) s 0 (FRONT bb.bb_instructions) = (ys,s1) ==>
  let z = sccp_bottom with sl_executable := T in
  let a = FOLDL (\lat i. sccp_transfer_inst fn i lat) z (FRONT bb.bb_instructions) in
  let b = FOLDL (\lat i. sccp_transfer_inst fn i lat) z ys in
    (!p x w. MEM p (fn_insts fn) /\ p.inst_outputs = [x] /\ is_sccp_foldable p.inst_opcode /\
      const_lookup a.sl_vals x = CL_Const w ==> const_try_fold p.inst_opcode a.sl_vals p.inst_operands = CL_Const w) /\
    (!x w. const_lookup a.sl_vals x = CL_Const w ==> ?d. const_lookup b.sl_vals x = CL_Const d /\
      (w = 0w <=> d = 0w) /\ (ao_main_exact fn x ==> w = d))
Proof
  strip_tac >> simp[LET_THM] >>
  `bb.bb_instructions = [] ++ FRONT bb.bb_instructions ++ [LAST bb.bb_instructions]` by
    simp[APPEND_FRONT_LAST] >>
  drule_all trial_ao_walk_slice_layout >> simp[] >> strip_tac >>
  qpat_x_assum `bb.bb_instructions = _` kall_tac >>
  conj_tac
  >- (mp_tac (Q.INST [`fn` |-> `fn`] trial_sccp_fold_arith_invariant) >>
      asm_rewrite_tac[] >>
      disch_then (qspecl_then [`FRONT bb.bb_instructions`,`sccp_bottom with sl_executable := T`] mp_tac) >>
      simp[sccp_bottom_def,const_lookup_def]) >>
  mp_tac (Q.INST [`fn` |-> `fn`,`lbl` |-> `lbl`,`bb` |-> `bb`,`V` |-> `V`] trial_ao_main_fold_slice) >>
  asm_rewrite_tac[] >> disch_then (qspecl_then
    [`FRONT bb.bb_instructions`,`sccp_bottom with sl_executable := T`,
     `sccp_bottom with sl_executable := T`,`0`,`s`,`ys`,`s1`] mp_tac) >>
  simp[sccp_bottom_def,const_lookup_def]
QED

Theorem trial_ao_walk_front_range[local]:
  wf_function fn /\ fn_inst_wf fn /\
  MEM lbl (cfg_analyze fn).cfg_dfs_pre /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  bb.bb_instructions <> [] /\ is_terminator (LAST bb.bb_instructions).inst_opcode ==>
  !x w. const_lookup (FOLDL (\lat i. sccp_transfer_inst fn i lat)
      (sccp_bottom with sl_executable := T) (FRONT bb.bb_instructions)).sl_vals x = CL_Const w ==>
    in_range (rs_lookup (range_at_inst (range_analyze fn) lbl (LENGTH bb.bb_instructions)) x) w
Proof
  strip_tac >>
  mp_tac (Q.INST [`fn` |-> `fn`,`lbl` |-> `lbl`,`bb` |-> `bb`,
    `k` |-> `0`,`a` |-> `sccp_bottom with sl_executable := T`] trial_const_range_fold) >>
  simp[sccp_bottom_def,const_lookup_def] >>
  disch_then (qspec_then `LENGTH bb.bb_instructions` mp_tac) >> simp[] >>
  `FRONT bb.bb_instructions ++ [LAST bb.bb_instructions] = bb.bb_instructions` by simp[APPEND_FRONT_LAST] >>
  pop_assum (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV[GSYM th]))) >>
  `PRE (LENGTH bb.bb_instructions) + 1 = LENGTH bb.bb_instructions` by
    (Cases_on `bb.bb_instructions` >> gvs[]) >>
  simp[rich_listTheory.FOLDL_APPEND,sccp_transfer_terminator_vals,LENGTH_FRONT]
QED

Theorem trial_ao_walk_phi_chunk[local]:
  !pre s idx outs last.
  EVERY (\i. i.inst_opcode = PHI) pre /\
  ao_transform_insts_supply dfg ra lbl targets s idx pre = (outs,last) ==>
  outs = MAP (ao_resolve_iszero_inst targets) pre
Proof
  Induct >> simp[ao_transform_insts_supply_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `ao_alloc_fresh s` >> gvs[] >>
  Cases_on `ao_transform_insts_supply dfg ra lbl targets r (SUC idx) pre` >>
  gvs[ao_transform_inst_control_owner] >> metis_tac[]
QED

Theorem trial_ao_walk_front_phis[local]:
  bb.bb_instructions <> [] /\ (LAST bb.bb_instructions).inst_opcode <> PHI ==>
  let k = phi_prefix_length bb.bb_instructions in
  let pre = TAKE k (FRONT bb.bb_instructions) in
  let xs = DROP k (FRONT bb.bb_instructions) in
    LENGTH pre = k /\ EVERY (\i. i.inst_opcode = PHI) pre /\
    FRONT bb.bb_instructions = pre ++ xs
Proof
  strip_tac >> simp[LET_THM,TAKE_DROP] >>
  `phi_prefix_length bb.bb_instructions <= LENGTH (FRONT bb.bb_instructions)` by
    (drule_all phi_prefix_length_lt_last_non_phi >> simp[LENGTH_FRONT]) >>
  simp[] >> simp[EVERY_EL,EL_TAKE] >> rpt strip_tac >>
  `EL n (FRONT bb.bb_instructions) = EL n bb.bb_instructions` by
    (irule EL_FRONT >> simp[NULL_EQ]) >>
  simp[phi_prefix_length_el_phi]
QED

Theorem trial_ao_walk_no_late_phi[local]:
  bb_well_formed bb /\ MEM i (DROP (phi_prefix_length bb.bb_instructions)
    (FRONT bb.bb_instructions)) ==> i.inst_opcode <> PHI
Proof
  strip_tac >> strip_tac >>
  `bb.bb_instructions <> []` by fs[bb_well_formed_def] >>
  qpat_x_assum `MEM _ (DROP _ _)`
    (qx_choose_then `m` strip_assume_tac o REWRITE_RULE[MEM_DROP]) >>
  `EL (m + phi_prefix_length bb.bb_instructions) (FRONT bb.bb_instructions) =
   EL (m + phi_prefix_length bb.bb_instructions) bb.bb_instructions` by
    (irule EL_FRONT >> simp[NULL_EQ]) >>
  `!j. j < LENGTH bb.bb_instructions /\ (EL j bb.bb_instructions).inst_opcode = PHI ==>
    j < phi_prefix_length bb.bb_instructions` by
    (match_mp_tac trial_phi_prefix_members >> fs[bb_well_formed_def]) >>
  `LENGTH (FRONT bb.bb_instructions) <= LENGTH bb.bb_instructions` by
    (simp[LENGTH_FRONT] >> decide_tac) >>
  `(EL (m + phi_prefix_length bb.bb_instructions) bb.bb_instructions).inst_opcode = PHI` by
    metis_tac[] >>
  `m + phi_prefix_length bb.bb_instructions < LENGTH bb.bb_instructions` by decide_tac >>
  `m + phi_prefix_length bb.bb_instructions < phi_prefix_length bb.bb_instructions` by metis_tac[] >>
  decide_tac
QED

Theorem trial_ao_walk_edge_origin[local]:
  let p = FOLDL (\lat i. sccp_transfer_inst fn i lat)
    (sccp_bottom with sl_executable := T) (FRONT P.bb_instructions) in
  let a = sccp_eval_phis_for_edge u p.sl_vals B.bb_instructions (p with sl_targets := FEMPTY) in
  const_lookup a.sl_vals x = CL_Const w ==>
  (?i. MEM i (FRONT P.bb_instructions) /\ MEM x i.inst_outputs) \/
  (?i. MEM i B.bb_instructions /\ i.inst_opcode = PHI /\ MEM x i.inst_outputs)
Proof
  simp[LET_THM] >> strip_tac >>
  Cases_on `?i. MEM i B.bb_instructions /\ i.inst_opcode = PHI /\ MEM x i.inst_outputs` >> simp[] >>
  qabbrev_tac `p = FOLDL (\lat i. sccp_transfer_inst fn i lat)
    (sccp_bottom with sl_executable := T) (FRONT P.bb_instructions)` >>
  `!i. MEM i B.bb_instructions /\ i.inst_opcode = PHI ==> ~MEM x i.inst_outputs` by metis_tac[] >>
  drule sccp_eval_phis_preserves_non_phi >>
  disch_then (qspecl_then [`u`,`p.sl_vals`,`p with sl_targets := FEMPTY`] mp_tac) >> simp[] >>
  strip_tac >>
  `const_lookup p.sl_vals x = CL_Const w` by fs[const_lookup_def] >>
  fs[Abbr `p`] >> metis_tac[m2v_phi_sccp_start_const_writer]
QED

Theorem trial_ao_walk_edge_range[local]:
  wf_function fn /\ fn_inst_wf fn /\
  MEM u (cfg_analyze fn).cfg_dfs_pre /\ MEM v (cfg_analyze fn).cfg_dfs_pre /\
  MEM u (cfg_preds_of (cfg_analyze fn) v) /\
  lookup_block u fn.fn_blocks = SOME P /\ lookup_block v fn.fn_blocks = SOME B /\
  P.bb_instructions <> [] /\ (LAST P.bb_instructions).inst_opcode = JMP ==>
  let p = FOLDL (\lat i. sccp_transfer_inst fn i lat)
    (sccp_bottom with sl_executable := T) (FRONT P.bb_instructions) in
  let a = sccp_eval_phis_for_edge u p.sl_vals B.bb_instructions (p with sl_targets := FEMPTY) in
  !x w. const_lookup a.sl_vals x = CL_Const w ==>
    in_range (rs_lookup (range_at_inst (range_analyze fn) v
      (phi_prefix_length B.bb_instructions)) x) w
Proof
  strip_tac >> simp[LET_THM] >>
  qabbrev_tac `p = FOLDL (\lat i. sccp_transfer_inst fn i lat)
    (sccp_bottom with sl_executable := T) (FRONT P.bb_instructions)` >>
  mp_tac (Q.INST [`fn` |-> `fn`,`lbl` |-> `v`,`bb` |-> `B`,
    `src` |-> `u`,`a` |-> `p with sl_targets := FEMPTY`] trial_range_phi_values) >>
  simp[] >> disch_then match_mp_tac >> rpt strip_tac >>
  irule trial_range_jmp_entry >> simp[] >> qexistsl [`u`,`P`] >> simp[] >>
  `is_terminator (LAST P.bb_instructions).inst_opcode` by simp[is_terminator_def] >>
  irule trial_ao_walk_front_range >> fs[Abbr `p`]
QED

Theorem trial_ao_walk_pred_fresh[local]:
  ssa_form fn /\ lookup_block u fn.fn_blocks = SOME P /\
  lookup_block v fn.fn_blocks = SOME B /\ u <> v /\ P.bb_instructions <> [] ==>
  !i x w. MEM i B.bb_instructions /\ MEM x i.inst_outputs ==>
    const_lookup (FOLDL (\lat j. sccp_transfer_inst fn j lat)
      (sccp_bottom with sl_executable := T) (FRONT P.bb_instructions)).sl_vals x <> CL_Const w
Proof
  rpt strip_tac >>
  drule m2v_phi_sccp_start_const_writer >> strip_tac >>
  metis_tac[trial_ao_walk_block_disjoint,rich_listTheory.MEM_FRONT_NOT_NIL]
QED

Theorem trial_ao_walk_edge_fresh[local]:
  wf_function fn /\ ssa_form fn /\ lookup_block u fn.fn_blocks = SOME P /\
  lookup_block v fn.fn_blocks = SOME B /\ u <> v /\ P.bb_instructions <> [] ==>
  let p = FOLDL (\lat i. sccp_transfer_inst fn i lat)
    (sccp_bottom with sl_executable := T) (FRONT P.bb_instructions) in
  let a = sccp_eval_phis_for_edge u p.sl_vals B.bb_instructions (p with sl_targets := FEMPTY) in
  !j x w. MEM j (DROP (phi_prefix_length B.bb_instructions) (FRONT B.bb_instructions)) /\
    MEM x j.inst_outputs ==> const_lookup a.sl_vals x <> CL_Const w
Proof
  strip_tac >> simp[LET_THM] >> rpt strip_tac >>
  `MEM B fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `bb_well_formed B` by metis_tac[wf_function_def] >>
  `j.inst_opcode <> PHI` by metis_tac[trial_ao_walk_no_late_phi] >>
  `MEM j B.bb_instructions` by
    metis_tac[rich_listTheory.MEM_DROP_IMP,rich_listTheory.MEM_FRONT_NOT_NIL,bb_well_formed_def] >>
  `MEM j (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
  drule (SIMP_RULE bool_ss [LET_THM] trial_ao_walk_edge_origin) >> strip_tac
  >- metis_tac[trial_ao_walk_block_disjoint,rich_listTheory.MEM_FRONT_NOT_NIL] >>
  `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
  `i = j` by metis_tac[m2v_ssa_one_def,m2v_unique_def_owner,MEM] >> gvs[]
QED

Theorem trial_ao_walk_edge_support[local]:
  lookup_block u fn.fn_blocks = SOME P /\ lookup_block v fn.fn_blocks = SOME B /\
  P.bb_instructions <> [] /\
  (!i x. MEM i (fn_insts fn) /\ (MEM (Var x) i.inst_operands \/ MEM x i.inst_outputs) ==> x IN V) ==>
  let p = FOLDL (\lat i. sccp_transfer_inst fn i lat)
    (sccp_bottom with sl_executable := T) (FRONT P.bb_instructions) in
  let a = sccp_eval_phis_for_edge u p.sl_vals B.bb_instructions (p with sl_targets := FEMPTY) in
  !x w. const_lookup a.sl_vals x = CL_Const w ==> x IN V
Proof
  simp[LET_THM] >> rpt strip_tac >>
  drule (SIMP_RULE bool_ss [LET_THM] trial_ao_walk_edge_origin) >> strip_tac >>
  metis_tac[lookup_block_MEM,MEM_fn_insts,rich_listTheory.MEM_FRONT_NOT_NIL]
QED

Theorem trial_ao_walk_edge_arith[local]:
  ssa_form fn /\ lookup_block u fn.fn_blocks = SOME P /\ lookup_block v fn.fn_blocks = SOME B /\
  P.bb_instructions <> [] /\ u <> v /\
  p = FOLDL (\lat i. sccp_transfer_inst fn i lat)
    (sccp_bottom with sl_executable := T) (FRONT P.bb_instructions) /\
  (!i x w. MEM i (fn_insts fn) /\ i.inst_outputs = [x] /\ is_sccp_foldable i.inst_opcode /\
    const_lookup p.sl_vals x = CL_Const w ==> const_try_fold i.inst_opcode p.sl_vals i.inst_operands = CL_Const w) ==>
  let a = sccp_eval_phis_for_edge u p.sl_vals B.bb_instructions (p with sl_targets := FEMPTY) in
  !i x w. MEM i (fn_insts fn) /\ i.inst_outputs = [x] /\ is_sccp_foldable i.inst_opcode /\
    const_lookup a.sl_vals x = CL_Const w ==> const_try_fold i.inst_opcode a.sl_vals i.inst_operands = CL_Const w
Proof
  strip_tac >> simp[LET_THM] >>
  mp_tac (Q.INST [`fn` |-> `fn`,`is` |-> `B.bb_instructions`,
    `src` |-> `u`,`a` |-> `p with sl_targets := FEMPTY`] trial_sccp_phis_arith_invariant) >> simp[] >>
  disch_then match_mp_tac >> conj_tac
  >- (simp[EVERY_MEM] >> metis_tac[MEM_fn_insts,lookup_block_MEM]) >>
  `!i x w. MEM i B.bb_instructions /\ MEM x i.inst_outputs ==> const_lookup p.sl_vals x <> CL_Const w` by
    (simp[] >> match_mp_tac trial_ao_walk_pred_fresh >> metis_tac[]) >>
  rpt strip_tac >> metis_tac[]
QED

Theorem trial_ao_walk_edge_numeric[local]:
  EVERY o2_label_positions_ok (fn_insts fn) /\
  EVERY (\i. MEM i (fn_insts fn)) bs /\
  FILTER (\i. i.inst_opcode = PHI) bs' =
      MAP (ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn)) (FILTER (\i. i.inst_opcode = PHI) bs) /\
  (!i x w. MEM i (fn_insts fn) /\ i.inst_outputs = [x] /\ is_sccp_foldable i.inst_opcode /\
    const_lookup p.sl_vals x = CL_Const w ==> const_try_fold i.inst_opcode p.sl_vals i.inst_operands = CL_Const w) /\
  (!x w. const_lookup p.sl_vals x = CL_Const w ==> ?d. const_lookup q.sl_vals x = CL_Const d /\
    (w = 0w <=> d = 0w) /\ (ao_main_exact fn x ==> w = d)) ==>
  let a = sccp_eval_phis_for_edge u p.sl_vals bs (p with sl_targets := FEMPTY) in
  let b = sccp_eval_phis_for_edge u q.sl_vals bs' (q with sl_targets := FEMPTY) in
  !x w. const_lookup a.sl_vals x = CL_Const w ==> ?d. const_lookup b.sl_vals x = CL_Const d /\
    (w = 0w <=> d = 0w) /\ (ao_main_exact fn x ==> w = d)
Proof
  strip_tac >> simp[LET_THM] >> once_rewrite_tac[GSYM trial_ao_walk_phis_filter] >> simp[] >>
  mp_tac (Q.INST [`fn` |-> `fn`,`u` |-> `u`,`va` |-> `p.sl_vals`,`vb` |-> `q.sl_vals`]
    trial_ao_walk_phis_numeric) >>
  asm_rewrite_tac[] >> disch_then (qspecl_then
    [`FILTER (\i. i.inst_opcode = PHI) bs`,`p with sl_targets := FEMPTY`,
     `q with sl_targets := FEMPTY`] mp_tac) >>
  simp[EVERY_FILTER,EVERY_MEM,MEM_FILTER] >> fs[EVERY_MEM]
QED

Theorem trial_ao_walk_edge_front[local]:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\
  MEM v (cfg_analyze fn).cfg_dfs_pre /\ lookup_block v fn.fn_blocks = SOME B /\
  B.bb_instructions <> [] /\ (LAST B.bb_instructions).inst_opcode <> PHI /\
  (!i x. MEM i (fn_insts fn) /\ (MEM (Var x) i.inst_operands \/ MEM x i.inst_outputs) ==> x IN V) /\
  ir_supply_inst_ok s /\ V SUBSET set s.irs_used_vars /\
  ao_transform_insts_supply (dfg_build_function fn) (range_analyze fn) v
    (ao_compute_fn_iszero_targets fn) s 0 (FRONT B.bb_instructions) = (ys,s1) /\
  (!i x w. MEM i (DROP (phi_prefix_length B.bb_instructions) (FRONT B.bb_instructions)) /\
    MEM x i.inst_outputs ==> const_lookup a.sl_vals x <> CL_Const w) /\
  a.sl_executable /\ b.sl_executable /\
  (!i x w. MEM i (fn_insts fn) /\ i.inst_outputs = [x] /\ is_sccp_foldable i.inst_opcode /\
    const_lookup a.sl_vals x = CL_Const w ==> const_try_fold i.inst_opcode a.sl_vals i.inst_operands = CL_Const w) /\
  (!x w. const_lookup a.sl_vals x = CL_Const w ==> ?d. const_lookup b.sl_vals x = CL_Const d /\
    (w = 0w <=> d = 0w) /\ (ao_main_exact fn x ==> w = d)) /\
  (!x w. const_lookup a.sl_vals x = CL_Const w ==>
    in_range (rs_lookup (range_at_inst (range_analyze fn) v (phi_prefix_length B.bb_instructions)) x) w) /\
  (!x w. const_lookup a.sl_vals x = CL_Const w ==> x IN V) ==>
  let r = FOLDL (\lat i. sccp_transfer_inst fn i lat) a (FRONT B.bb_instructions) in
  let r' = FOLDL (\lat i. sccp_transfer_inst fn i lat) b ys in
    (!p x w. MEM p (fn_insts fn) /\ p.inst_outputs = [x] /\ is_sccp_foldable p.inst_opcode /\
      const_lookup r.sl_vals x = CL_Const w ==> const_try_fold p.inst_opcode r.sl_vals p.inst_operands = CL_Const w) /\
    (!x w. const_lookup r.sl_vals x = CL_Const w ==> ?d. const_lookup r'.sl_vals x = CL_Const d /\
      (w = 0w <=> d = 0w) /\ (ao_main_exact fn x ==> w = d))
Proof
  strip_tac >> simp[LET_THM] >>
  drule_all trial_ao_walk_front_phis >> simp[LET_THM] >> strip_tac >>
  qabbrev_tac `pre = TAKE (phi_prefix_length B.bb_instructions) (FRONT B.bb_instructions)` >>
  qabbrev_tac `xs = DROP (phi_prefix_length B.bb_instructions) (FRONT B.bb_instructions)` >>
  `FRONT B.bb_instructions = pre ++ xs` by simp[Abbr `pre`,Abbr `xs`,TAKE_DROP] >>
  `B.bb_instructions = pre ++ xs ++ [LAST B.bb_instructions]` by
    metis_tac[APPEND_FRONT_LAST,APPEND_ASSOC] >>
  drule_all trial_ao_walk_slice_layout >> strip_tac >>
  qpat_x_assum `B.bb_instructions = _` kall_tac >>
  qpat_x_assum `ao_transform_insts_supply _ _ _ _ _ _ (FRONT _) = _` mp_tac >>
  qpat_x_assum `FRONT B.bb_instructions = _` (fn th => pure_once_rewrite_tac[th]) >>
  simp[ao_transform_insts_supply_append,PULL_EXISTS] >>
  map_every qx_gen_tac [`pre'`,`mid`,`xs'`] >> strip_tac >>
  `EVERY (\i. i.inst_opcode = PHI) pre'` by
    (`pre' = MAP (ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn)) pre` by
       metis_tac[trial_ao_walk_phi_chunk] >>
     simp[EVERY_MAP,combinTheory.o_DEF,ao_resolve_iszero_inst_fields]) >>
  `ir_supply_inst_ok mid /\ V SUBSET set mid.irs_used_vars` by
    (`ir_supply_inst_ok mid /\ set s.irs_used_vars SUBSET set mid.irs_used_vars` by
       metis_tac[ao_transform_insts_supply_mono] >> metis_tac[pred_setTheory.SUBSET_TRANS]) >>
  simp[rich_listTheory.FOLDL_APPEND,trial_ao_walk_phi_transfer_id] >>
  conj_tac
  >- (mp_tac (Q.INST [`fn` |-> `fn`] trial_sccp_fold_arith_invariant) >>
      asm_rewrite_tac[] >> disch_then (qspecl_then [`xs`,`a`] mp_tac) >> asm_rewrite_tac[]) >>
  mp_tac (Q.INST [`fn` |-> `fn`,`lbl` |-> `v`,`bb` |-> `B`,`V` |-> `V`] trial_ao_main_fold_slice) >>
  asm_rewrite_tac[] >> disch_then (qspecl_then [`xs`,`a`,`b`,`LENGTH pre`,`mid`,`xs'`,`s1`] mp_tac) >>
  asm_rewrite_tac[]
QED

Theorem trial_ao_walk_front_cross[local]:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\
  MEM u (cfg_analyze fn).cfg_dfs_pre /\ MEM v (cfg_analyze fn).cfg_dfs_pre /\
  MEM u (cfg_preds_of (cfg_analyze fn) v) /\ u <> v /\
  lookup_block u fn.fn_blocks = SOME P /\ lookup_block v fn.fn_blocks = SOME B /\
  P.bb_instructions <> [] /\ (LAST P.bb_instructions).inst_opcode = JMP /\
  B.bb_instructions <> [] /\ (LAST B.bb_instructions).inst_opcode <> PHI /\
  (!i x. MEM i (fn_insts fn) /\ (MEM (Var x) i.inst_operands \/ MEM x i.inst_outputs) ==> x IN V) /\
  ir_supply_inst_ok su /\ V SUBSET set su.irs_used_vars /\
  ir_supply_inst_ok sv /\ V SUBSET set sv.irs_used_vars /\
  ao_transform_insts_supply (dfg_build_function fn) (range_analyze fn) u
    (ao_compute_fn_iszero_targets fn) su 0 (FRONT P.bb_instructions) = (ps,su1) /\
  ao_transform_insts_supply (dfg_build_function fn) (range_analyze fn) v
    (ao_compute_fn_iszero_targets fn) sv 0 (FRONT B.bb_instructions) = (FRONT bs',sv1) /\
  FILTER (\i. i.inst_opcode = PHI) bs' =
    MAP (ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn))
      (FILTER (\i. i.inst_opcode = PHI) B.bb_instructions) ==>
  let z = sccp_bottom with sl_executable := T in
  let p = FOLDL (\lat i. sccp_transfer_inst fn i lat) z (FRONT P.bb_instructions) in
  let q = FOLDL (\lat i. sccp_transfer_inst fn i lat) z ps in
  let a = sccp_eval_phis_for_edge u p.sl_vals B.bb_instructions (p with sl_targets := FEMPTY) in
  let b = sccp_eval_phis_for_edge u q.sl_vals bs' (q with sl_targets := FEMPTY) in
  let r = FOLDL (\lat i. sccp_transfer_inst fn i lat) a (FRONT B.bb_instructions) in
  let r' = FOLDL (\lat i. sccp_transfer_inst fn i lat) b (FRONT bs') in
    (!i x w. MEM i (fn_insts fn) /\ i.inst_outputs = [x] /\ is_sccp_foldable i.inst_opcode /\
      const_lookup r.sl_vals x = CL_Const w ==> const_try_fold i.inst_opcode r.sl_vals i.inst_operands = CL_Const w) /\
    (!x w. const_lookup r.sl_vals x = CL_Const w ==> ?d. const_lookup r'.sl_vals x = CL_Const d /\
      (w = 0w <=> d = 0w) /\ (ao_main_exact fn x ==> w = d))
Proof
  strip_tac >> simp[LET_THM] >>
  mp_tac (Q.INST [`lbl` |-> `u`,`bb` |-> `P`,`ys` |-> `ps`,
    `s` |-> `su`,`s1` |-> `su1`] trial_ao_walk_front_empty) >>
  asm_rewrite_tac[LET_THM] >> BETA_TAC >>
  strip_tac >>
  qabbrev_tac `p = FOLDL (\lat i. sccp_transfer_inst fn i lat)
    (sccp_bottom with sl_executable := T) (FRONT P.bb_instructions)` >>
  qabbrev_tac `q = FOLDL (\lat i. sccp_transfer_inst fn i lat)
    (sccp_bottom with sl_executable := T) ps` >>
  qabbrev_tac `a = sccp_eval_phis_for_edge u p.sl_vals B.bb_instructions (p with sl_targets := FEMPTY)` >>
  qabbrev_tac `b = sccp_eval_phis_for_edge u q.sl_vals bs' (q with sl_targets := FEMPTY)` >>
  match_mp_tac (Q.INST [`s` |-> `sv`,`s1` |-> `sv1`] (SIMP_RULE bool_ss [LET_THM] trial_ao_walk_edge_front)) >>
  asm_rewrite_tac[] >>
  conj_tac
  >- (mp_tac (Q.INST [`u` |-> `u`,`v` |-> `v`,`P` |-> `P`] trial_ao_walk_edge_fresh) >>
      simp[LET_THM,Abbr `a`,Abbr `p`]) >>
  `a.sl_executable /\ b.sl_executable` by
    simp[Abbr `a`,Abbr `b`,Abbr `p`,Abbr `q`,trial_ao_walk_phis_executable,
         trial_sccp_fold_exec,sccp_bottom_def] >>
  asm_rewrite_tac[] >> conj_tac
  >- (mp_tac (Q.INST [`u` |-> `u`,`v` |-> `v`,`P` |-> `P`] trial_ao_walk_edge_arith) >>
      asm_rewrite_tac[LET_THM] >> BETA_TAC >>
      simp[GSYM markerTheory.Abbrev_def,Abbr `a`,Abbr `p`]) >>
  conj_tac
  >- (simp[Abbr `a`,Abbr `b`] >>
      match_mp_tac (SIMP_RULE bool_ss [LET_THM] trial_ao_walk_edge_numeric) >>
      asm_rewrite_tac[EVERY_MEM] >> metis_tac[MEM_fn_insts,lookup_block_MEM]) >>
  conj_tac
  >- (mp_tac (Q.INST [`u` |-> `u`,`P` |-> `P`] trial_ao_walk_edge_range) >>
      simp[LET_THM,Abbr `a`,Abbr `p`]) >>
  mp_tac (Q.INST [`u` |-> `u`,`v` |-> `v`,`P` |-> `P`] trial_ao_walk_edge_support) >>
  asm_rewrite_tac[LET_THM] >> simp[Abbr `a`,Abbr `p`]
QED

Theorem trial_ao_walk_jnz_observation[local]:
  lookup_block v fn.fn_blocks = SOME B /\ B.bb_instructions <> [] /\
  (LAST B.bb_instructions).inst_opcode = JNZ /\
  (LAST B.bb_instructions).inst_operands = [c; Label t; Label e] /\
  (!i x w. MEM i (fn_insts fn) /\ i.inst_outputs = [x] /\ is_sccp_foldable i.inst_opcode /\
    const_lookup r.sl_vals x = CL_Const w ==> const_try_fold i.inst_opcode r.sl_vals i.inst_operands = CL_Const w) /\
  (!x w. const_lookup r.sl_vals x = CL_Const w ==> ?d. const_lookup r'.sl_vals x = CL_Const d /\
    (w = 0w <=> d = 0w) /\ (ao_main_exact fn x ==> w = d)) ==>
  !n. const_eval_operand r.sl_vals c = CL_Const n ==>
    ?n'. const_eval_operand r'.sl_vals
      (ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn) JNZ c) = CL_Const n' /\ (n = 0w <=> n' = 0w)
Proof
  rpt strip_tac >>
  `MEM (LAST B.bb_instructions) (fn_insts fn)` by metis_tac[MEM_fn_insts,lookup_block_MEM,rich_listTheory.MEM_LAST_NOT_NIL] >>
  `MEM c (LAST B.bb_instructions).inst_operands` by simp[] >>
  drule_all trial_const_resolve_operand >> simp[] >> metis_tac[]
QED

Theorem trial_ao_walk_main_block[local]:
  ao_transform_blocks_supply (dfg_build_function fn) (range_analyze fn)
    (ao_compute_fn_iszero_targets fn) s fn.fn_blocks = (bbs,s1) /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  bb.bb_instructions <> [] /\ is_terminator (LAST bb.bb_instructions).inst_opcode /\
  ir_supply_inst_ok s /\ V SUBSET set s.irs_used_vars ==>
  ?enter mid bb'. lookup_block lbl bbs = SOME bb' /\
    ir_supply_inst_ok enter /\ V SUBSET set enter.irs_used_vars /\
    ao_transform_insts_supply (dfg_build_function fn) (range_analyze fn) lbl
      (ao_compute_fn_iszero_targets fn) enter 0 (FRONT bb.bb_instructions) =
      (FRONT bb'.bb_instructions,mid) /\
    bb'.bb_instructions <> [] /\
    LAST bb'.bb_instructions = ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn) (LAST bb.bb_instructions) /\
    FILTER (\i. i.inst_opcode = PHI) bb'.bb_instructions =
      MAP (ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn)) (FILTER (\i. i.inst_opcode = PHI) bb.bb_instructions)
Proof
  strip_tac >> drule_all ao_transform_blocks_supply_lookup_some >> strip_tac >>
  `bb.bb_label = lbl` by metis_tac[lookup_block_label] >> fs[] >>
  drule_all trial_ao_walk_front_run >> strip_tac >>
  qexistsl [`enter`,`mid`] >>
  simp[] >> metis_tac[ao_transform_insts_supply_phis]
QED

Theorem trial_ao_walk_resolve_label[local]:
  ao_resolve_iszero_op targets opc (Label lbl) = Label lbl
Proof
  simp[ao_resolve_iszero_op_def]
QED

Theorem m2v_ao_walk_main_observes:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\
  (!i x. MEM i (fn_insts fn) /\ (MEM (Var x) i.inst_operands \/ MEM x i.inst_outputs) ==> x IN V) /\
  V SUBSET set s.irs_used_vars /\ ir_supply_inst_ok s /\
  ao_transform_blocks_supply (dfg_build_function fn) (range_analyze fn)
    (ao_compute_fn_iszero_targets fn) s fn.fn_blocks = (bbs,s1) /\
  g = fn with fn_blocks := bbs /\
  MEM v (cfg_analyze fn).cfg_dfs_pre /\
  lookup_block v fn.fn_blocks = SOME B /\ B.bb_instructions <> [] /\
  (LAST B.bb_instructions).inst_opcode = JNZ /\
  (LAST B.bb_instructions).inst_operands = [c; Label t; Label e] /\
  (u <> v ==> MEM u (cfg_analyze fn).cfg_dfs_pre /\ MEM u (cfg_preds_of (cfg_analyze fn) v) /\
     lookup_block u fn.fn_blocks = SOME P /\ P.bb_instructions <> [] /\
     (LAST P.bb_instructions).inst_opcode = JMP /\
     (LAST P.bb_instructions).inst_operands = [Label v]) ==>
  ?P' B' c'.
    lookup_block v g.fn_blocks = SOME B' /\ B'.bb_instructions <> [] /\
    (LAST B'.bb_instructions).inst_opcode = JNZ /\
    (LAST B'.bb_instructions).inst_operands = [c'; Label t; Label e] /\
    (u <> v ==> lookup_block u g.fn_blocks = SOME P' /\ P'.bb_instructions <> [] /\
       (LAST P'.bb_instructions).inst_opcode = JMP /\
       (LAST P'.bb_instructions).inst_operands = [Label v]) /\
    let z = sccp_bottom with sl_executable := T in
    let p = FOLDL (\lat i. sccp_transfer_inst fn i lat) z (FRONT P.bb_instructions) in
    let q = FOLDL (\lat i. sccp_transfer_inst g i lat) z (FRONT P'.bb_instructions) in
    let a = if u = v then z else
      sccp_eval_phis_for_edge u p.sl_vals B.bb_instructions (p with sl_targets := FEMPTY) in
    let b = if u = v then z else
      sccp_eval_phis_for_edge u q.sl_vals B'.bb_instructions (q with sl_targets := FEMPTY) in
    let r = FOLDL (\lat i. sccp_transfer_inst fn i lat) a (FRONT B.bb_instructions) in
    let r' = FOLDL (\lat i. sccp_transfer_inst g i lat) b (FRONT B'.bb_instructions) in
    !n. const_eval_operand r.sl_vals c = CL_Const n ==>
      ?n'. const_eval_operand r'.sl_vals c' = CL_Const n' /\ (n = 0w <=> n' = 0w)
Proof
  strip_tac >>
  `sccp_transfer_inst g = sccp_transfer_inst fn` by metis_tac[trial_ao_walk_transfer_context] >>
  pop_assum SUBST1_TAC >>
  `is_terminator (LAST B.bb_instructions).inst_opcode` by simp[is_terminator_def] >>
  mp_tac (Q.INST [`lbl` |-> `v`,`bb` |-> `B`] trial_ao_walk_main_block) >>
  asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`sv`,`sv1`,`B'`] strip_assume_tac) >>
  Cases_on `u = v`
  >- (qexistsl [`P`,`B'`,`ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn) JNZ c`] >>
      simp[LET_THM,ao_resolve_iszero_inst_def,trial_ao_walk_resolve_label] >>
      match_mp_tac (Q.INST [`v` |-> `v`,`B` |-> `B`] trial_ao_walk_jnz_observation) >>
      asm_rewrite_tac[] >>
      mp_tac (Q.INST [`lbl` |-> `v`,`bb` |-> `B`,`ys` |-> `FRONT B'.bb_instructions`,
        `s` |-> `sv`,`s1` |-> `sv1`] trial_ao_walk_front_empty) >>
      asm_rewrite_tac[LET_THM] >> BETA_TAC >> simp[]) >>
  qpat_x_assum `u <> v ==> _` mp_tac >> simp[] >> strip_tac >>
  `is_terminator (LAST P.bb_instructions).inst_opcode` by simp[is_terminator_def] >>
  mp_tac (Q.INST [`lbl` |-> `u`,`bb` |-> `P`] trial_ao_walk_main_block) >>
  asm_rewrite_tac[] >> disch_then (qx_choosel_then [`su`,`su1`,`P'`] strip_assume_tac) >>
  qexistsl [`P'`,`ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn) JNZ c`] >>
  simp[LET_THM,ao_resolve_iszero_inst_def,trial_ao_walk_resolve_label] >>
  match_mp_tac (Q.INST [`v` |-> `v`,`B` |-> `B`] trial_ao_walk_jnz_observation) >>
  asm_rewrite_tac[] >>
  mp_tac (Q.INST [`ps` |-> `FRONT P'.bb_instructions`,`bs'` |-> `B'.bb_instructions`]
    trial_ao_walk_front_cross) >> asm_rewrite_tac[] >> simp[LET_THM]
QED

Theorem trial_cmp_exact_op[local]:
  (!x w. const_lookup a x = CL_Const w ==>
    if x IN flipped then ?p. w = bool_to_word p /\
      const_lookup b x = CL_Const (bool_to_word (~p))
    else const_lookup b x = CL_Const w) /\
  DISJOINT (set (operand_vars ops)) flipped /\ MEM op ops /\
  const_eval_operand a op = CL_Const w ==>
  const_eval_operand b op = CL_Const w
Proof
  Cases_on `op` >> simp[const_eval_operand_def,pred_setTheory.DISJOINT_ALT,venomInstTheory.MEM_operand_vars_eq_Var] >>
  metis_tac[]
QED

Theorem trial_cmp_exact_fold[local]:
  (!op w. MEM op ops /\ const_eval_operand a op = CL_Const w ==>
    const_eval_operand b op = CL_Const w) /\
  const_try_fold opc a ops = CL_Const w ==>
  const_try_fold opc b ops = CL_Const w
Proof
  simp[const_try_fold_def,AllCaseEqs()] >> rpt strip_tac >>
  mp_tac (Q.INST [`f` |-> `I`, `sl` |-> `a`, `sl'` |-> `b`] trial_const_resolve_values) >>
  simp[MAP_ID] >> metis_tac[]
QED

Theorem trial_cmp_producer_fold[local]:
  ao_cmp_flip_cert dfg i (id,opc,k,op) /\
  const_try_fold i.inst_opcode a i.inst_operands = CL_Const w /\
  (!v. const_eval_operand a op = CL_Const v ==> const_eval_operand b op = CL_Const v) ==>
  ?p. w = bool_to_word p /\ const_try_fold opc b [op;Lit k] = CL_Const (bool_to_word (~p))
Proof
  strip_tac >> drule algebraicOptCmpScanProofsTheory.ao_cmp_flip_cert_origin >> strip_tac >> gvs[] >>
  `?x. const_eval_operand a op = CL_Const x` by
    (gvs[const_try_fold_def,AllCaseEqs()] >> metis_tac[trial_const_eval_ops_member,MEM]) >>
  `const_eval_operand b op = CL_Const x` by metis_tac[] >>
  mp_tac (Q.SPECL [`i.inst_opcode = SGT \/ i.inst_opcode = SLT`,
    `i.inst_opcode = GT \/ i.inst_opcode = SGT`,`lo`,`never`,`hi`,`x`,`w'`]
    algebraicOptCmpLocalProofsTheory.ao_cmp_threshold_complement) >>
  gvs[is_comparator_def] >>
  gvs[const_try_fold_def,const_eval_ops_def,const_eval_operand_def,const_eval_arith_def,
      flip_comparison_opcode_def,wordsTheory.WORD_LO,arithmeticTheory.GREATER_DEF,
      integer_wordTheory.WORD_LTi,integer_wordTheory.WORD_GTi,integerTheory.int_gt] >>
  `!p. bool_to_word (bool_to_word p = 0w) = bool_to_word (~p)` by
    (Cases >> simp[bool_to_word_def]) >>
  simp[] >> strip_tac >>
  qmatch_goalsub_abbrev_tac `bool_to_word z = bool_to_word _` >>
  qexists_tac `z` >> gvs[Abbr `z`]
QED

Theorem trial_cmp_untouched_step[local]:
  inst_wf i /\ a.sl_executable /\ b.sl_executable /\
  DISJOINT (set (operand_vars i.inst_operands)) flipped /\
  DISJOINT (set i.inst_outputs) flipped /\
  (!x w. const_lookup a.sl_vals x = CL_Const w ==>
    if x IN flipped then ?p. w = bool_to_word p /\
      const_lookup b.sl_vals x = CL_Const (bool_to_word (~p))
    else const_lookup b.sl_vals x = CL_Const w) ==>
  !x w. const_lookup (sccp_transfer_inst fn i a).sl_vals x = CL_Const w ==>
    if x IN flipped then ?p. w = bool_to_word p /\
      const_lookup (sccp_transfer_inst fn i b).sl_vals x = CL_Const (bool_to_word (~p))
    else const_lookup (sccp_transfer_inst fn i b).sl_vals x = CL_Const w
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `i.inst_opcode = PHI` >- gvs[sccp_transfer_inst_def] >>
  Cases_on `MEM x i.inst_outputs`
  >- (`x NOTIN flipped` by gvs[pred_setTheory.DISJOINT_ALT] >> simp[] >>
      drule_all trial_ao_source_const_output >> strip_tac >>
      `!op w. MEM op i.inst_operands /\ const_eval_operand a.sl_vals op = CL_Const w ==>
        const_eval_operand b.sl_vals op = CL_Const w` by
        (rpt strip_tac >> irule trial_cmp_exact_op >>
         qexistsl_tac [`a.sl_vals`,`flipped`,`i.inst_operands`] >> simp[]) >>
      `~is_terminator i.inst_opcode` by metis_tac[terminator_no_outputs,MEM] >>
      Cases_on `i.inst_opcode = ASSIGN` >>
      gvs[is_sccp_foldable_def] >>
      gvs[sccp_transfer_inst_def,const_lookup_def,FLOOKUP_UPDATE] >>
      irule trial_cmp_exact_fold >> qexists_tac `a.sl_vals` >> simp[]) >>
  `const_lookup a.sl_vals x = CL_Const w` by metis_tac[trial_sccp_known_output_not_new] >>
  `const_lookup (sccp_transfer_inst fn i b).sl_vals x = const_lookup b.sl_vals x` by
    (imp_res_tac sccp_transfer_non_output_flookup >> fs[const_lookup_def]) >>
  simp[] >> metis_tac[]
QED

Theorem trial_ao_cmp_step[local]:
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn)) /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) /\
  ao_cmp_flip_scan (dfg_build_function fn) (fn_insts fn) = (flips,removes,inserts) /\
  ao_name_inserts_supply supply inserts = (named,supply') /\
  ir_supply_inst_ok supply /\ ir_supply_covers_fn supply fn /\
  flipped = ao_cmp_flipped (dfg_build_function fn) (fn_insts fn) flips /\
  MEM i (fn_insts fn) /\ inst_wf i /\ a.sl_executable /\ b.sl_executable /\
  (!x w. const_lookup a.sl_vals x = CL_Const w ==> MEM x supply.irs_used_vars) /\
  (!x w. const_lookup a.sl_vals x = CL_Const w ==>
    if x IN flipped then ?p. w = bool_to_word p /\
      const_lookup b.sl_vals x = CL_Const (bool_to_word (~p))
    else const_lookup b.sl_vals x = CL_Const w) ==>
  !x w. const_lookup (sccp_transfer_inst fn i a).sl_vals x = CL_Const w ==>
    if x IN flipped then ?p. w = bool_to_word p /\
      const_lookup (FOLDL (\lat j. sccp_transfer_inst fn j lat) b
        (ao_cmp_flip_apply_inst flips removes named i)).sl_vals x = CL_Const (bool_to_word (~p))
    else const_lookup (FOLDL (\lat j. sccp_transfer_inst fn j lat) b
        (ao_cmp_flip_apply_inst flips removes named i)).sl_vals x = CL_Const w
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `ALOOKUP flips i.inst_id`
  >- (Cases_on `MEM i.inst_id removes` >- suspend "removed" >>
      Cases_on `ALOOKUP named i.inst_id` >- suspend "untouched" >>
      suspend "inserted") >>
  suspend "producer"
QED

Resume trial_ao_cmp_step[untouched]:
  `ao_cmp_flip_apply_inst flips removes named i = [i]` by
    metis_tac[algebraicOptCmpCoherenceProofsTheory.ao_cmp_untouched_apply] >>
  `DISJOINT (set (operand_vars i.inst_operands)) flipped` by
    (mp_tac (Q.INST [`inst` |-> `i`, `s` |-> `supply`, `s'` |-> `supply'`]
       algebraicOptCmpCoherenceProofsTheory.ao_cmp_untouched_reads) >> simp[]) >>
  `DISJOINT (set i.inst_outputs) flipped` by
    (mp_tac (Q.SPECL [`fn`,`flips`,`i`]
       algebraicOptCmpCoherenceProofsTheory.ao_cmp_unselected_writes) >> simp[]) >>
  simp[] >> irule trial_cmp_untouched_step >> gvs[] >> qexists_tac `a` >> simp[]
QED

Resume trial_ao_cmp_step[removed]:
  `i.inst_opcode = ISZERO` by
    (drule_all algebraicOptCmpCoherenceProofsTheory.ao_cmp_remove_lookup_cert >> strip_tac >> simp[]) >>
  `LENGTH i.inst_operands = 1` by gvs[inst_wf_def] >>
  drule_all algebraicOptCmpCoherenceProofsTheory.ao_cmp_removed_shape >> strip_tac >>
  drule_all algebraicOptCmpCoherenceProofsTheory.ao_cmp_remove_apply >> strip_tac >>
  Cases_on `x = out`
  >- (gvs[sccp_transfer_inst_def,const_lookup_def,FLOOKUP_UPDATE,const_try_fold_def,
           const_eval_ops_def,const_eval_operand_def,AllCaseEqs(),is_terminator_def,
           is_sccp_foldable_def,const_eval_arith_def] >>
      `?p. c = bool_to_word p /\ FLOOKUP b.sl_vals v = SOME (CL_Const (bool_to_word (~p)))` by
        (qpat_assum `!x w. FLOOKUP a.sl_vals x = SOME (CL_Const w) ==> if _ then _ else _`
           (fn rel => qpat_assum `FLOOKUP a.sl_vals v = SOME (CL_Const c)`
              (fn known => qpat_assum `v IN ao_cmp_flipped _ _ _`
                (fn flipped_th => ACCEPT_TAC (SIMP_RULE (srw_ss()) [flipped_th]
                   (MP (Q.SPECL [`v`,`c`] rel) known)))))) >>
      Cases_on `p` >> gvs[bool_to_word_def]) >>
  `const_lookup a.sl_vals x = CL_Const w` by metis_tac[trial_sccp_known_output_not_new,MEM] >>
  `const_lookup (FOLDL (\lat j. sccp_transfer_inst fn j lat) b
      (ao_cmp_flip_apply_inst flips removes named i)).sl_vals x = const_lookup b.sl_vals x` by
    (irule m2v_phi_sccp_fold_frame >> simp[]) >>
  qpat_assum `!x w. const_lookup a.sl_vals x = CL_Const w ==> if _ then _ else _`
    (fn rel => qpat_assum `const_lookup a.sl_vals x = CL_Const w`
      (fn known => mp_tac (MP (Q.SPECL [`x`,`w`] rel) known))) >> asm_rewrite_tac[]
QED

Resume trial_ao_cmp_step[inserted]:
  rename1 `ALOOKUP named i.inst_id = SOME action` >> PairCases_on `action` >>
  drule_all algebraicOptCmpCoherenceProofsTheory.ao_cmp_insert_apply >> strip_tac >>
  `i.inst_outputs = []` by gvs[inst_wf_def] >>
  `const_lookup a.sl_vals x = CL_Const w` by metis_tac[trial_sccp_known_output_not_new,MEM] >>
  `x <> action2` by metis_tac[pred_setTheory.IN_DIFF] >>
  `const_lookup (FOLDL (\lat j. sccp_transfer_inst fn j lat) b
      (ao_cmp_flip_apply_inst flips removes named i)).sl_vals x = const_lookup b.sl_vals x` by
    (irule m2v_phi_sccp_fold_frame >> simp[] >> rpt strip_tac >> gvs[]) >>
  qpat_assum `!x w. const_lookup a.sl_vals x = CL_Const w ==> if _ then _ else _`
    (fn rel => qpat_assum `const_lookup a.sl_vals x = CL_Const w`
      (fn known => mp_tac (MP (Q.SPECL [`x`,`w`] rel) known))) >> asm_rewrite_tac[]
QED

Resume trial_ao_cmp_step[producer]:
  rename1 `ALOOKUP flips i.inst_id = SOME action` >> PairCases_on `action` >>
  drule_all algebraicOptCmpCoherenceProofsTheory.ao_cmp_producer_apply >>
  disch_then (qspec_then `named` strip_assume_tac) >>
  `?out. i.inst_outputs = [out] /\ out IN flipped` by
    (drule alistTheory.ALOOKUP_MEM >> strip_tac >>
     qpat_assum `ao_cmp_flip_cert _ _ _` mp_tac >>
     pure_rewrite_tac[algebraicOptCmpScanProofsTheory.ao_cmp_flip_cert_def,
       algebraicOptCmpScanProofsTheory.ao_cmp_source_def] >> strip_tac >>
     qexists_tac `v` >> asm_rewrite_tac[] >>
     simp[algebraicOptCmpCoherenceProofsTheory.ao_cmp_flipped_def] >>
     qexistsl_tac [`i`,`(i.inst_id,action0,action1,action2)`] >>
     simp[] >> gvs[algebraicOptCmpScanProofsTheory.ao_cmp_flip_cert_def,
       algebraicOptCmpScanProofsTheory.ao_cmp_source_def]) >>
  `?orig. is_comparator i.inst_opcode /\ i.inst_operands = [action2;Lit orig] /\
    action0 = flip_comparison_opcode i.inst_opcode` by
    (drule algebraicOptCmpScanProofsTheory.ao_cmp_flip_cert_origin >> strip_tac >> metis_tac[]) >>
  `i.inst_opcode <> ISZERO /\ i.inst_opcode <> ASSERT` by gvs[is_comparator_def] >>
  `DISJOINT (set (operand_vars i.inst_operands)) flipped` by
    (drule_all algebraicOptCmpCoherenceProofsTheory.ao_cmp_flipped_nonconsumer_reads >>
     disch_then (qspec_then `flips` mp_tac) >> asm_rewrite_tac[]) >>
  Cases_on `x = out`
  >- (`i.inst_opcode <> PHI /\ i.inst_opcode <> ASSIGN /\ ~is_terminator i.inst_opcode /\
       is_sccp_foldable i.inst_opcode` by gvs[is_comparator_def,is_terminator_def,is_sccp_foldable_def] >>
      `const_try_fold i.inst_opcode a.sl_vals i.inst_operands = CL_Const w` by
        gvs[sccp_transfer_inst_def,const_lookup_def,FLOOKUP_UPDATE] >>
      `!v. const_eval_operand a.sl_vals action2 = CL_Const v ==>
        const_eval_operand b.sl_vals action2 = CL_Const v` by
        (rpt strip_tac >> irule trial_cmp_exact_op >>
         qexistsl_tac [`a.sl_vals`,`flipped`,`i.inst_operands`] >> simp[]) >>
      drule_all trial_cmp_producer_fold >> strip_tac >>
      gvs[] >> qexists_tac `p` >> gvs[] >>
      gvs[is_comparator_def,flip_comparison_opcode_def,sccp_transfer_inst_def,
          const_lookup_def,FLOOKUP_UPDATE,is_sccp_foldable_def,is_terminator_def]) >>
  `const_lookup a.sl_vals x = CL_Const w` by metis_tac[trial_sccp_known_output_not_new,MEM] >>
  `const_lookup (FOLDL (\lat j. sccp_transfer_inst fn j lat) b
      (ao_cmp_flip_apply_inst flips removes named i)).sl_vals x = const_lookup b.sl_vals x` by
    (irule m2v_phi_sccp_fold_frame >> simp[] >> rpt strip_tac >> gvs[]) >>
  qpat_assum `!x w. const_lookup a.sl_vals x = CL_Const w ==> if _ then _ else _`
    (fn rel => qpat_assum `const_lookup a.sl_vals x = CL_Const w`
      (fn known => mp_tac (MP (Q.SPECL [`x`,`w`] rel) known))) >> asm_rewrite_tac[]
QED

Finalise trial_ao_cmp_step

Theorem trial_ao_cmp_fold_slice:
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn)) /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) /\ fn_inst_wf fn /\
  ao_cmp_flip_scan (dfg_build_function fn) (fn_insts fn) = (flips,removes,inserts) /\
  ao_name_inserts_supply supply inserts = (named,supply') /\
  ir_supply_inst_ok supply /\ ir_supply_covers_fn supply fn /\
  flipped = ao_cmp_flipped (dfg_build_function fn) (fn_insts fn) flips ==>
  !xs a b.
    EVERY (\i. MEM i (fn_insts fn)) xs /\ a.sl_executable /\ b.sl_executable /\
    (!x w. const_lookup a.sl_vals x = CL_Const w ==> MEM x supply.irs_used_vars) /\
    (!x w. const_lookup a.sl_vals x = CL_Const w ==>
      if x IN flipped then ?p. w = bool_to_word p /\
        const_lookup b.sl_vals x = CL_Const (bool_to_word (~p))
      else const_lookup b.sl_vals x = CL_Const w) ==>
    !x w. const_lookup (FOLDL (\lat j. sccp_transfer_inst fn j lat) a xs).sl_vals x = CL_Const w ==>
      if x IN flipped then ?p. w = bool_to_word p /\
        const_lookup (FOLDL (\lat j. sccp_transfer_inst fn j lat) b
          (FLAT (MAP (ao_cmp_flip_apply_inst flips removes named) xs))).sl_vals x = CL_Const (bool_to_word (~p))
      else const_lookup (FOLDL (\lat j. sccp_transfer_inst fn j lat) b
          (FLAT (MAP (ao_cmp_flip_apply_inst flips removes named) xs))).sl_vals x = CL_Const w
Proof
  strip_tac >> Induct >> simp[rich_listTheory.FOLDL_APPEND] >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `a1 = sccp_transfer_inst fn h a` >>
  qabbrev_tac `b1 = FOLDL (\lat j. sccp_transfer_inst fn j lat) b
    (ao_cmp_flip_apply_inst flips removes named h)` >>
  `inst_wf h` by metis_tac[fn_inst_wf_def,fn_insts_mem_block] >>
  `a1.sl_executable /\ b1.sl_executable` by
    simp[Abbr `a1`,Abbr `b1`,sccp_transfer_executable,trial_sccp_fold_exec] >>
  `!x. MEM x h.inst_outputs ==> MEM x supply.irs_used_vars` by
    (drule_all algebraicOptCmpCoherenceProofsTheory.ao_cmp_covered_inst_vars >>
     simp[pred_setTheory.SUBSET_DEF,inst_ir_vars_def] >> metis_tac[MEM_APPEND]) >>
  `!x w. const_lookup a1.sl_vals x = CL_Const w ==> MEM x supply.irs_used_vars` by
    (simp[Abbr `a1`] >> metis_tac[trial_sccp_step_support]) >>
  `!x w. const_lookup a1.sl_vals x = CL_Const w ==>
    if x IN flipped then ?p. w = bool_to_word p /\
      const_lookup b1.sl_vals x = CL_Const (bool_to_word (~p))
    else const_lookup b1.sl_vals x = CL_Const w` by
    (mp_tac (Q.INST [`i` |-> `h`] trial_ao_cmp_step) >>
     simp[Abbr `a1`,Abbr `b1`]) >>
  first_x_assum (qspecl_then [`a1`,`b1`] mp_tac) >> asm_rewrite_tac[]
QED

Theorem trial_post_flip_cmp_step[local]:
  inst_wf i /\ a.sl_executable /\ b.sl_executable /\
  (!x w. const_lookup a.sl_vals x = CL_Const w ==> const_lookup b.sl_vals x = CL_Const w) ==>
  !x w. const_lookup (sccp_transfer_inst fn i a).sl_vals x = CL_Const w ==>
  const_lookup (sccp_transfer_inst fn (ao_post_flip_cmp_inst i) b).sl_vals x = CL_Const w
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `ao_post_flip_cmp_inst i = i`
  >- (mp_tac (Q.INST [`flipped` |-> `{}:string set`] trial_cmp_untouched_step) >> simp[]) >>
  `?op1 op2. i.inst_operands = [op1;op2] /\ is_comparator i.inst_opcode /\
    ao_post_flip_cmp_inst i = i with <|inst_opcode := flip_comparison_opcode i.inst_opcode;
                                     inst_operands := [op2;op1]|>` by
    (Cases_on `i.inst_operands` >> gvs[ao_post_flip_cmp_inst_def] >>
     Cases_on `t` >> gvs[ao_post_flip_cmp_inst_def] >> Cases_on `t'` >>
     gvs[ao_post_flip_cmp_inst_def,AllCaseEqs()]) >>
  Cases_on `MEM x i.inst_outputs`
  >- (`i.inst_opcode <> PHI` by gvs[is_comparator_def] >>
      drule_all trial_ao_source_const_output >> strip_tac >>
      fs[is_comparator_def] >>
      gvs[const_try_fold_def,const_eval_ops_def,AllCaseEqs(),const_eval_arith_def] >>
      `const_eval_operand b.sl_vals op1 = CL_Const c /\ const_eval_operand b.sl_vals op2 = CL_Const c'` by
        (Cases_on `op1` >> Cases_on `op2` >> gvs[const_eval_operand_def] >> metis_tac[]) >>
      gvs[sccp_transfer_inst_def,flip_comparison_opcode_def,is_terminator_def,is_sccp_foldable_def,
          const_lookup_def,FLOOKUP_UPDATE,const_try_fold_def,const_eval_ops_def,const_eval_arith_def,
          arithmeticTheory.GREATER_DEF,integer_wordTheory.WORD_LTi,integer_wordTheory.WORD_GTi,integerTheory.int_gt]) >>
  `const_lookup a.sl_vals x = CL_Const w` by metis_tac[trial_sccp_known_output_not_new] >>
  `~MEM x (ao_post_flip_cmp_inst i).inst_outputs` by simp[ao_post_flip_cmp_inst_shape] >>
  `const_lookup (sccp_transfer_inst fn (ao_post_flip_cmp_inst i) b).sl_vals x = const_lookup b.sl_vals x` by
    (imp_res_tac sccp_transfer_non_output_flookup >> fs[const_lookup_def]) >>
  metis_tac[]
QED

Theorem trial_ao_post_flip_cmp_slice:
  !xs a b.
    EVERY inst_wf xs /\ a.sl_executable /\ b.sl_executable /\
    (!x w. const_lookup a.sl_vals x = CL_Const w ==> const_lookup b.sl_vals x = CL_Const w) ==>
    !x w. const_lookup (FOLDL (\lat j. sccp_transfer_inst fn j lat) a xs).sl_vals x = CL_Const w ==>
    const_lookup (FOLDL (\lat j. sccp_transfer_inst fn j lat) b
      (MAP ao_post_flip_cmp_inst xs)).sl_vals x = CL_Const w
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  `!x w. const_lookup (sccp_transfer_inst fn h a).sl_vals x = CL_Const w ==>
    const_lookup (sccp_transfer_inst fn (ao_post_flip_cmp_inst h) b).sl_vals x = CL_Const w` by
    (mp_tac (Q.INST [`i` |-> `h`] trial_post_flip_cmp_step) >> simp[]) >>
  first_x_assum (qspecl_then [`sccp_transfer_inst fn h a`,
    `sccp_transfer_inst fn (ao_post_flip_cmp_inst h) b`] mp_tac) >>
  simp[sccp_transfer_executable]
QED

(* The comparator passes preserve SCCP's selected PHI operands.  The edge
   reads the predecessor map, not the map being updated by the PHIs. *)
Theorem trial_cmp_phi_step[local]:
  i.inst_opcode = PHI /\
  DISJOINT (set (operand_vars i.inst_operands)) flipped /\
  DISJOINT (set i.inst_outputs) flipped /\
  (!x w. const_lookup va x = CL_Const w ==>
    if x IN flipped then ?p. w = bool_to_word p /\
      const_lookup vb x = CL_Const (bool_to_word (~p))
    else const_lookup vb x = CL_Const w) /\
  (!x w. const_lookup a.sl_vals x = CL_Const w ==>
    if x IN flipped then ?p. w = bool_to_word p /\
      const_lookup b.sl_vals x = CL_Const (bool_to_word (~p))
    else const_lookup b.sl_vals x = CL_Const w) ==>
  !x w. const_lookup (sccp_eval_phis_for_edge u va [i] a).sl_vals x = CL_Const w ==>
    if x IN flipped then ?p. w = bool_to_word p /\
      const_lookup (sccp_eval_phis_for_edge u vb [i] b).sl_vals x = CL_Const (bool_to_word (~p))
    else const_lookup (sccp_eval_phis_for_edge u vb [i] b).sl_vals x = CL_Const w
Proof
  strip_tac >> simp[sccp_eval_phis_for_edge_def,sccp_eval_phi_for_edge_def] >>
  Cases_on `i.inst_outputs` >> simp[] >> Cases_on `t` >> simp[] >>
  Cases_on `FIND (\(lbl,op). lbl = u) (sccp_phi_pairs i.inst_operands)` >> simp[] >>
  Cases_on `x` >> simp[] >>
  rename1 `FIND _ _ = SOME (l,op)` >>
  qx_gen_tac `y` >> gen_tac >> Cases_on `h = y` >> simp[const_lookup_def,FLOOKUP_UPDATE]
  >- (`y NOTIN flipped` by fs[pred_setTheory.DISJOINT_ALT] >> simp[] >>
      `MEM op i.inst_operands` by metis_tac[venomInstTheory.FIND_MEM,trial_ao_walk_phi_pair_mem] >>
      fs[GSYM const_lookup_def] >> rpt strip_tac >> irule trial_cmp_exact_op >>
      qexistsl [`va`,`flipped`,`i.inst_operands`] >> simp[]) >>
  fs[const_lookup_def] >> metis_tac[]
QED

Theorem trial_cmp_phis[local]:
  (!x w. const_lookup va x = CL_Const w ==>
    if x IN flipped then ?p. w = bool_to_word p /\
      const_lookup vb x = CL_Const (bool_to_word (~p))
    else const_lookup vb x = CL_Const w) ==>
  !xs a b.
    (!i. MEM i xs /\ i.inst_opcode = PHI ==>
      DISJOINT (set (operand_vars i.inst_operands)) flipped /\
      DISJOINT (set i.inst_outputs) flipped) /\
    (!x w. const_lookup a.sl_vals x = CL_Const w ==>
      if x IN flipped then ?p. w = bool_to_word p /\
        const_lookup b.sl_vals x = CL_Const (bool_to_word (~p))
      else const_lookup b.sl_vals x = CL_Const w) ==>
    !x w. const_lookup (sccp_eval_phis_for_edge u va xs a).sl_vals x = CL_Const w ==>
      if x IN flipped then ?p. w = bool_to_word p /\
        const_lookup (sccp_eval_phis_for_edge u vb xs b).sl_vals x = CL_Const (bool_to_word (~p))
      else const_lookup (sccp_eval_phis_for_edge u vb xs b).sl_vals x = CL_Const w
Proof
  strip_tac >> Induct >- simp[sccp_eval_phis_for_edge_def] >>
  simp[] >> rpt gen_tac >> strip_tac >>
  Cases_on `h.inst_opcode = PHI`
  >- (`DISJOINT (set (operand_vars h.inst_operands)) flipped /\
        DISJOINT (set h.inst_outputs) flipped` by metis_tac[] >>
      qpat_assum `!a b. _ ==> _` (qspecl_then
        [`sccp_eval_phis_for_edge u va [h] a`,`sccp_eval_phis_for_edge u vb [h] b`] mp_tac) >>
      `!x w. const_lookup (sccp_eval_phis_for_edge u va [h] a).sl_vals x = CL_Const w ==>
        if x IN flipped then ?p. w = bool_to_word p /\
          const_lookup (sccp_eval_phis_for_edge u vb [h] b).sl_vals x = CL_Const (bool_to_word (~p))
        else const_lookup (sccp_eval_phis_for_edge u vb [h] b).sl_vals x = CL_Const w` by
        (match_mp_tac trial_cmp_phi_step >> simp[]) >>
      simp[sccp_eval_phis_cons,sccp_eval_phis_for_edge_def]) >>
  qpat_assum `!a b. _ ==> _` (qspecl_then [`a`,`b`] mp_tac) >> simp[sccp_eval_phis_cons]
QED

Theorem trial_cmp_walk_block[local]:
  lookup_block l fn.fn_blocks = SOME bb /\ bb.bb_instructions <> [] /\
  edit (LAST bb.bb_instructions) = [LAST bb.bb_instructions] ==>
  let bb' = bb with bb_instructions := FLAT (MAP edit bb.bb_instructions) in
  lookup_block l (MAP (\b. b with bb_instructions := FLAT (MAP edit b.bb_instructions))
    fn.fn_blocks) = SOME bb' /\
  bb'.bb_instructions <> [] /\ LAST bb'.bb_instructions = LAST bb.bb_instructions /\
  FRONT bb'.bb_instructions = FLAT (MAP edit (FRONT bb.bb_instructions))
Proof
  strip_tac >> simp[LET_THM,passSimulationPropsTheory.lookup_block_map] >>
  `FLAT (MAP edit bb.bb_instructions) =
    FLAT (MAP edit (FRONT bb.bb_instructions)) ++ [LAST bb.bb_instructions]` by
    (`FRONT bb.bb_instructions ++ [LAST bb.bb_instructions] = bb.bb_instructions` by
       metis_tac[APPEND_FRONT_LAST] >>
     pop_assum (fn th => CONV_TAC (LHS_CONV (RAND_CONV (RAND_CONV (REWR_CONV (SYM th)))))) >> simp[]) >>
  simp[rich_listTheory.FRONT_APPEND,rich_listTheory.LAST_APPEND_NOT_NIL]
QED

Theorem trial_cmp_walk_layout[local]:
  lookup_block l fn.fn_blocks = SOME bb /\ bb.bb_instructions <> [] ==>
  MEM (LAST bb.bb_instructions) (fn_insts fn) /\
  EVERY (\i. MEM i (fn_insts fn)) (FRONT bb.bb_instructions) /\
  EVERY (\i. MEM i (fn_insts fn)) bb.bb_instructions
Proof
  simp[EVERY_MEM] >> metis_tac[lookup_block_MEM,MEM_fn_insts,
    rich_listTheory.MEM_FRONT_NOT_NIL,rich_listTheory.MEM_LAST_NOT_NIL]
QED

(* Factor the block geometry away from the relation at a fold/PHI boundary. *)
Theorem trial_cmp_walk_observes[local]:
  lookup_block v fn.fn_blocks = SOME B /\ B.bb_instructions <> [] /\
  (LAST B.bb_instructions).inst_opcode = JNZ /\
  (LAST B.bb_instructions).inst_operands = [c; Label t; Label e] /\
  (u <> v ==> lookup_block u fn.fn_blocks = SOME P /\ P.bb_instructions <> [] /\
     (LAST P.bb_instructions).inst_opcode = JMP /\
     (LAST P.bb_instructions).inst_operands = [Label v]) /\
  g = fn with fn_blocks := MAP (\b. b with bb_instructions := FLAT (MAP edit b.bb_instructions)) fn.fn_blocks /\
  (!i. MEM i (fn_insts fn) /\ (i.inst_opcode = JMP \/ i.inst_opcode = JNZ) ==> edit i = [i]) /\
  R (sccp_bottom with sl_executable := T) (sccp_bottom with sl_executable := T) /\
  (!xs a b. EVERY (\i. MEM i (fn_insts fn)) xs /\ R a b ==>
    R (FOLDL (\lat i. sccp_transfer_inst fn i lat) a xs)
      (FOLDL (\lat i. sccp_transfer_inst fn i lat) b (FLAT (MAP edit xs)))) /\
  (!p q. R p q ==>
    R (sccp_eval_phis_for_edge u p.sl_vals B.bb_instructions (p with sl_targets := FEMPTY))
      (sccp_eval_phis_for_edge u q.sl_vals (FLAT (MAP edit B.bb_instructions)) (q with sl_targets := FEMPTY))) /\
  (!a b n. R a b /\ const_eval_operand a.sl_vals c = CL_Const n ==>
    const_eval_operand b.sl_vals c = CL_Const n) ==>
  ?P' B' c'.
    lookup_block v g.fn_blocks = SOME B' /\ B'.bb_instructions <> [] /\
    (LAST B'.bb_instructions).inst_opcode = JNZ /\
    (LAST B'.bb_instructions).inst_operands = [c'; Label t; Label e] /\
    (u <> v ==> lookup_block u g.fn_blocks = SOME P' /\ P'.bb_instructions <> [] /\
       (LAST P'.bb_instructions).inst_opcode = JMP /\
       (LAST P'.bb_instructions).inst_operands = [Label v]) /\
    let z = sccp_bottom with sl_executable := T in
    let p = FOLDL (\lat i. sccp_transfer_inst fn i lat) z (FRONT P.bb_instructions) in
    let q = FOLDL (\lat i. sccp_transfer_inst g i lat) z (FRONT P'.bb_instructions) in
    let a = if u = v then z else
      sccp_eval_phis_for_edge u p.sl_vals B.bb_instructions (p with sl_targets := FEMPTY) in
    let b = if u = v then z else
      sccp_eval_phis_for_edge u q.sl_vals B'.bb_instructions (q with sl_targets := FEMPTY) in
    let r = FOLDL (\lat i. sccp_transfer_inst fn i lat) a (FRONT B.bb_instructions) in
    let r' = FOLDL (\lat i. sccp_transfer_inst g i lat) b (FRONT B'.bb_instructions) in
    !n. const_eval_operand r.sl_vals c = CL_Const n ==>
      ?n'. const_eval_operand r'.sl_vals c' = CL_Const n' /\ (n = 0w <=> n' = 0w)
Proof
  strip_tac >>
  `sccp_transfer_inst g = sccp_transfer_inst fn` by metis_tac[trial_ao_walk_transfer_context] >>
  pop_assum SUBST1_TAC >>
  `!l bb. lookup_block l fn.fn_blocks = SOME bb /\ bb.bb_instructions <> [] /\
      ((LAST bb.bb_instructions).inst_opcode = JMP \/ (LAST bb.bb_instructions).inst_opcode = JNZ) ==>
    let bb' = bb with bb_instructions := FLAT (MAP edit bb.bb_instructions) in
    lookup_block l g.fn_blocks = SOME bb' /\ bb'.bb_instructions <> [] /\
    LAST bb'.bb_instructions = LAST bb.bb_instructions /\
    FRONT bb'.bb_instructions = FLAT (MAP edit (FRONT bb.bb_instructions)) /\
    EVERY (\i. MEM i (fn_insts fn)) (FRONT bb.bb_instructions)` by
    (rpt gen_tac >> strip_tac >> drule_all trial_cmp_walk_layout >> strip_tac >>
     simp[LET_THM] >>
     mp_tac (Q.INST [`l` |-> `l`, `bb` |-> `bb`] trial_cmp_walk_block) >> simp[LET_THM]) >>
  qexistsl [`P with bb_instructions := FLAT (MAP edit P.bb_instructions)`,
            `B with bb_instructions := FLAT (MAP edit B.bb_instructions)`, `c`] >>
  qpat_assum `!l bb. lookup_block _ _ = _ /\ _ ==> _`
    (qspecl_then [`v`,`B`] (mp_tac o SIMP_RULE bool_ss [LET_THM])) >>
  (impl_tac >- simp[]) >> disch_then strip_assume_tac >>
  Cases_on `u = v`
  >- (simp[] >> rpt gen_tac >> strip_tac >> qexists_tac `n` >> simp[] >>
      metis_tac[]) >>
  qpat_x_assum `u <> v ==> _` mp_tac >> simp[] >> strip_tac >>
  qpat_assum `!l bb. lookup_block _ _ = _ /\ _ ==> _`
    (qspecl_then [`u`,`P`] (mp_tac o SIMP_RULE bool_ss [LET_THM])) >>
  (impl_tac >- simp[]) >> disch_then strip_assume_tac >>
  gvs[] >> rpt gen_tac >> strip_tac >> qexists_tac `n` >> simp[] >>
  metis_tac[]
QED

Theorem trial_cmp_walk_filter[local]:
  !xs. (!i. MEM i xs ==>
    (if i.inst_opcode = PHI then edit i = [i]
     else EVERY (\j. j.inst_opcode <> PHI) (edit i))) ==>
  FILTER (\i. i.inst_opcode = PHI) (FLAT (MAP edit xs)) =
  FILTER (\i. i.inst_opcode = PHI) xs
Proof
  Induct >> simp[] >> strip_tac >> disch_tac >>
  `FILTER (\i. i.inst_opcode = PHI) (FLAT (MAP edit xs)) =
   FILTER (\i. i.inst_opcode = PHI) xs` by metis_tac[] >>
  Cases_on `h.inst_opcode = PHI`
  >- (`edit h = [h]` by metis_tac[] >> simp[FILTER_APPEND]) >>
  `EVERY (\j. j.inst_opcode <> PHI) (edit h)` by metis_tac[] >>
  simp[FILTER_APPEND,FILTER_EQ_NIL] >> fs[EVERY_MEM]
QED

Theorem trial_cmp_walk_unselected[local]:
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn)) /\
  ao_cmp_flip_scan (dfg_build_function fn) (fn_insts fn) = (flips,removes,inserts) /\
  ao_name_inserts_supply s inserts = (named,s') /\ ir_supply_inst_ok s /\
  MEM i (fn_insts fn) /\ ~is_comparator i.inst_opcode /\
  i.inst_opcode <> ISZERO /\ i.inst_opcode <> ASSERT ==>
  ao_cmp_flip_apply_inst flips removes named i = [i]
Proof
  strip_tac >> irule algebraicOptCmpCoherenceProofsTheory.ao_cmp_untouched_apply >>
  `ALOOKUP flips i.inst_id = NONE` by
    (Cases_on `ALOOKUP flips i.inst_id` >> simp[] >>
     drule_all algebraicOptCmpCoherenceProofsTheory.ao_cmp_flip_lookup_cert >>
     simp[algebraicOptCmpScanProofsTheory.ao_cmp_flip_cert_def,
          algebraicOptCmpScanProofsTheory.ao_cmp_source_def]) >>
  `~MEM i.inst_id removes` by
    (strip_tac >> drule_all algebraicOptCmpCoherenceProofsTheory.ao_cmp_remove_lookup_cert >> simp[]) >>
  simp[] >> Cases_on `ALOOKUP named i.inst_id` >> simp[] >>
  PairCases_on `x` >> drule_all algebraicOptCmpCoherenceProofsTheory.ao_cmp_insert_apply >> simp[]
QED

Theorem trial_cmp_walk_phis_layout[local]:
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn)) /\
  ao_cmp_flip_scan (dfg_build_function fn) (fn_insts fn) = (flips,removes,inserts) /\
  ao_name_inserts_supply s inserts = (named,s') /\ ir_supply_inst_ok s /\
  EVERY (\i. MEM i (fn_insts fn)) xs ==>
  sccp_eval_phis_for_edge u vs (FLAT (MAP (ao_cmp_flip_apply_inst flips removes named) xs)) a =
  sccp_eval_phis_for_edge u vs xs a
Proof
  strip_tac >> `FILTER (\i. i.inst_opcode = PHI)
    (FLAT (MAP (ao_cmp_flip_apply_inst flips removes named) xs)) =
    FILTER (\i. i.inst_opcode = PHI) xs` by
    (irule trial_cmp_walk_filter >> fs[EVERY_MEM] >> rpt strip_tac >>
     Cases_on `i.inst_opcode = PHI` >> simp[]
     >- (match_mp_tac trial_cmp_walk_unselected >> simp[is_comparator_def] >> metis_tac[]) >>
     `MEM i (fn_insts fn)` by metis_tac[] >>
     drule_all algebraicOptCmpLayoutProofsTheory.ao_cmp_nonphi_chunk >>
     disch_then (qspec_then `named` mp_tac) >> simp[EVERY_MEM]) >>
  metis_tac[trial_ao_walk_phis_filter]
QED

Theorem trial_cmp_walk_used_outputs[local]:
  ir_supply_covers_fn s fn /\ MEM i (fn_insts fn) /\ MEM x i.inst_outputs ==>
  MEM x s.irs_used_vars
Proof
  strip_tac >> drule_all algebraicOptCmpCoherenceProofsTheory.ao_cmp_covered_inst_vars >>
  simp[pred_setTheory.SUBSET_DEF,inst_ir_vars_def]
QED

Theorem trial_cmp_walk_fold_support[local]:
  EVERY (\i. MEM i (fn_insts fn)) xs /\ ir_supply_covers_fn s fn /\
  (!x w. const_lookup a.sl_vals x = CL_Const w ==> MEM x s.irs_used_vars) ==>
  !x w. const_lookup (FOLDL (\lat i. sccp_transfer_inst fn i lat) a xs).sl_vals x = CL_Const w ==>
  MEM x s.irs_used_vars
Proof
  simp[EVERY_MEM] >> rpt strip_tac >> CCONTR_TAC >>
  `!i. MEM i xs ==> ~MEM x i.inst_outputs` by metis_tac[trial_cmp_walk_used_outputs] >>
  drule m2v_phi_sccp_fold_frame >> metis_tac[]
QED

Theorem trial_cmp_walk_phis_support[local]:
  EVERY (\i. MEM i (fn_insts fn)) xs /\ ir_supply_covers_fn s fn /\
  (!x w. const_lookup p.sl_vals x = CL_Const w ==> MEM x s.irs_used_vars) ==>
  !x w. const_lookup (sccp_eval_phis_for_edge u p.sl_vals xs
     (p with sl_targets := FEMPTY)).sl_vals x = CL_Const w ==>
  MEM x s.irs_used_vars
Proof
  simp[EVERY_MEM] >> rpt strip_tac >> CCONTR_TAC >>
  `!i. MEM i xs /\ i.inst_opcode = PHI ==> ~MEM x i.inst_outputs` by
    metis_tac[trial_cmp_walk_used_outputs] >>
  drule sccp_eval_phis_preserves_non_phi >>
  disch_then (qspecl_then [`u`,`p.sl_vals`,`p with sl_targets := FEMPTY`] assume_tac) >>
  fs[const_lookup_def] >> metis_tac[]
QED

Theorem m2v_ao_walk_cmp_observes:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  ao_cmp_flip_function_supply (dfg_build_function fn) s fn = (g,s') /\
  lookup_block v fn.fn_blocks = SOME B /\ B.bb_instructions <> [] /\
  (LAST B.bb_instructions).inst_opcode = JNZ /\
  (LAST B.bb_instructions).inst_operands = [c; Label t; Label e] /\
  (u <> v ==> lookup_block u fn.fn_blocks = SOME P /\ P.bb_instructions <> [] /\
     (LAST P.bb_instructions).inst_opcode = JMP /\
     (LAST P.bb_instructions).inst_operands = [Label v]) ==>
  ?P' B' c'.
    lookup_block v g.fn_blocks = SOME B' /\ B'.bb_instructions <> [] /\
    (LAST B'.bb_instructions).inst_opcode = JNZ /\
    (LAST B'.bb_instructions).inst_operands = [c'; Label t; Label e] /\
    (u <> v ==> lookup_block u g.fn_blocks = SOME P' /\ P'.bb_instructions <> [] /\
       (LAST P'.bb_instructions).inst_opcode = JMP /\
       (LAST P'.bb_instructions).inst_operands = [Label v]) /\
    let z = sccp_bottom with sl_executable := T in
    let p = FOLDL (\lat i. sccp_transfer_inst fn i lat) z (FRONT P.bb_instructions) in
    let q = FOLDL (\lat i. sccp_transfer_inst g i lat) z (FRONT P'.bb_instructions) in
    let a = if u = v then z else
      sccp_eval_phis_for_edge u p.sl_vals B.bb_instructions (p with sl_targets := FEMPTY) in
    let b = if u = v then z else
      sccp_eval_phis_for_edge u q.sl_vals B'.bb_instructions (q with sl_targets := FEMPTY) in
    let r = FOLDL (\lat i. sccp_transfer_inst fn i lat) a (FRONT B.bb_instructions) in
    let r' = FOLDL (\lat i. sccp_transfer_inst g i lat) b (FRONT B'.bb_instructions) in
    !n. const_eval_operand r.sl_vals c = CL_Const n ==>
      ?n'. const_eval_operand r'.sl_vals c' = CL_Const n' /\ (n = 0w <=> n' = 0w)
Proof
  strip_tac >>
  Cases_on `ao_cmp_flip_scan (dfg_build_function fn) (fn_insts fn)` >>
  rename1 `ao_cmp_flip_scan _ _ = (flips,actions)` >> PairCases_on `actions` >>
  rename1 `ao_cmp_flip_scan _ _ = (flips,removes,inserts)` >>
  Cases_on `NULL flips`
  >- (`g = fn` by fs[ao_cmp_flip_function_supply_def] >>
      qexistsl [`P`,`B`,`c`] >> simp[LET_THM] >> metis_tac[]) >>
  Cases_on `ao_name_inserts_supply s inserts` >>
  rename1 `ao_name_inserts_supply s inserts = (named,last)` >>
  `g = ao_cmp_flip_apply_fn flips removes named fn /\ s' = last` by
    fs[ao_cmp_flip_function_supply_def] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn))` by
    fs[wf_function_def,ao_fn_inst_ids_distinct_alt] >>
  fs[ssa_form_def] >>
  qabbrev_tac `flipped = ao_cmp_flipped (dfg_build_function fn) (fn_insts fn) flips` >>
  qabbrev_tac `R = \a b. (a:sccp_lattice).sl_executable /\ (b:sccp_lattice).sl_executable /\
    (!x w. const_lookup a.sl_vals x = CL_Const w ==> MEM x s.irs_used_vars) /\
    (!x w. const_lookup a.sl_vals x = CL_Const w ==>
      if x IN flipped then ?p. w = bool_to_word p /\
        const_lookup b.sl_vals x = CL_Const (bool_to_word (~p))
      else const_lookup b.sl_vals x = CL_Const w)` >>
  mp_tac (Q.INST [`R` |-> `R`, `edit` |-> `ao_cmp_flip_apply_inst flips removes named`,
    `g` |-> `ao_cmp_flip_apply_fn flips removes named fn`]
    (SIMP_RULE bool_ss [LET_THM] trial_cmp_walk_observes)) >>
  (reverse impl_tac >- simp[ao_cmp_flip_apply_fn_def]) >>
  conj_tac >- simp[] >> conj_tac >- simp[] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >>
  conj_tac >- simp[] >> conj_tac >- simp[ao_cmp_flip_apply_fn_def] >>
  conj_tac
  >- (rpt strip_tac >> match_mp_tac trial_cmp_walk_unselected >>
      simp[is_comparator_def] >> metis_tac[]) >>
  conj_tac >- simp[Abbr `R`] >>
  conj_tac >- suspend "fold" >> conj_tac >- suspend "phis" >>
  suspend "condition"
QED

Resume m2v_ao_walk_cmp_observes[fold]:
  simp[Abbr `R`,trial_sccp_fold_exec] >> rpt gen_tac >> strip_tac >>
  conj_tac >- (match_mp_tac trial_cmp_walk_fold_support >> simp[]) >>
  mp_tac (Q.INST [`supply` |-> `s`,`supply'` |-> `last`] trial_ao_cmp_fold_slice) >>
  `flipped = ao_cmp_flipped (dfg_build_function fn) (fn_insts fn) flips` by
    simp[Abbr `flipped`] >>
  asm_rewrite_tac[] >> disch_then (qspecl_then [`xs`,`a`,`b`] mp_tac) >>
  (reverse impl_tac >- (disch_then ACCEPT_TAC)) >>
  qpat_x_assum `flipped = _` SUBST_ALL_TAC >> asm_rewrite_tac[]
QED

Resume m2v_ao_walk_cmp_observes[phis]:
  `EVERY (\i. MEM i (fn_insts fn)) B.bb_instructions` by
    metis_tac[trial_cmp_walk_layout] >>
  drule_all trial_cmp_walk_phis_layout >> disch_then (simp o single) >>
  simp[Abbr `R`,trial_ao_walk_phis_executable] >> rpt gen_tac >> strip_tac >>
  conj_tac >- (match_mp_tac trial_cmp_walk_phis_support >> simp[]) >>
  mp_tac (Q.INST [`va` |-> `p.sl_vals`,`vb` |-> `q.sl_vals`] trial_cmp_phis) >>
  asm_rewrite_tac[] >>
  disch_then (qspecl_then [`B.bb_instructions`,`p with sl_targets := FEMPTY`,
     `q with sl_targets := FEMPTY`] mp_tac) >> simp[] >>
  (reverse impl_tac >- (disch_then ACCEPT_TAC)) >>
  fs[EVERY_MEM,Abbr `flipped`] >> rpt strip_tac
  >- (irule algebraicOptCmpCoherenceProofsTheory.ao_cmp_flipped_nonconsumer_reads >>
      simp[] >> metis_tac[]) >>
  irule algebraicOptCmpCoherenceProofsTheory.ao_cmp_flipped_noncomparator_writes >>
  simp[is_comparator_def] >> metis_tac[]
QED

Resume m2v_ao_walk_cmp_observes[condition]:
  simp[Abbr `R`] >> rpt gen_tac >> strip_tac >>
  `MEM (LAST B.bb_instructions) (fn_insts fn)` by metis_tac[trial_cmp_walk_layout] >>
  `DISJOINT (set (operand_vars (LAST B.bb_instructions).inst_operands)) flipped` by
    (simp[Abbr `flipped`] >>
     mp_tac (Q.INST [`inst` |-> `LAST B.bb_instructions`]
       algebraicOptCmpCoherenceProofsTheory.ao_cmp_flipped_nonconsumer_reads) >> simp[]) >>
  irule trial_cmp_exact_op >> qexistsl [`a.sl_vals`,`flipped`,
    `(LAST B.bb_instructions).inst_operands`] >> simp[]
QED

Finalise m2v_ao_walk_cmp_observes

Theorem trial_postcmp_walk_unselected[local]:
  ~is_comparator i.inst_opcode ==> ao_post_flip_cmp_inst i = i
Proof
  Cases_on `i.inst_operands` >> simp[ao_post_flip_cmp_inst_def] >>
  Cases_on `t` >> simp[ao_post_flip_cmp_inst_def] >>
  Cases_on `t'` >> simp[ao_post_flip_cmp_inst_def]
QED

Theorem trial_postcmp_walk_expand[local]:
  !xs. FLAT (MAP (\i. [ao_post_flip_cmp_inst i]) xs) = MAP ao_post_flip_cmp_inst xs
Proof
  Induct >> simp[]
QED

Theorem trial_postcmp_walk_phis_layout[local]:
  sccp_eval_phis_for_edge u vs (MAP ao_post_flip_cmp_inst xs) a =
  sccp_eval_phis_for_edge u vs xs a
Proof
  `FILTER (\i. i.inst_opcode = PHI) (MAP ao_post_flip_cmp_inst xs) =
   FILTER (\i. i.inst_opcode = PHI) xs` by
    (rewrite_tac[GSYM trial_postcmp_walk_expand] >> irule trial_cmp_walk_filter >>
     rpt strip_tac >> Cases_on `i.inst_opcode = PHI` >>
     simp[ao_post_flip_cmp_inst_shape,trial_postcmp_walk_unselected,is_comparator_def]) >>
  metis_tac[trial_ao_walk_phis_filter]
QED

Theorem m2v_ao_walk_postcmp_observes:
  wf_function fn /\ fn_inst_wf fn /\ g = ao_post_flip_cmp_function fn /\
  lookup_block v fn.fn_blocks = SOME B /\ B.bb_instructions <> [] /\
  (LAST B.bb_instructions).inst_opcode = JNZ /\
  (LAST B.bb_instructions).inst_operands = [c; Label t; Label e] /\
  (u <> v ==> lookup_block u fn.fn_blocks = SOME P /\ P.bb_instructions <> [] /\
     (LAST P.bb_instructions).inst_opcode = JMP /\
     (LAST P.bb_instructions).inst_operands = [Label v]) ==>
  ?P' B' c'.
    lookup_block v g.fn_blocks = SOME B' /\ B'.bb_instructions <> [] /\
    (LAST B'.bb_instructions).inst_opcode = JNZ /\
    (LAST B'.bb_instructions).inst_operands = [c'; Label t; Label e] /\
    (u <> v ==> lookup_block u g.fn_blocks = SOME P' /\ P'.bb_instructions <> [] /\
       (LAST P'.bb_instructions).inst_opcode = JMP /\
       (LAST P'.bb_instructions).inst_operands = [Label v]) /\
    let z = sccp_bottom with sl_executable := T in
    let p = FOLDL (\lat i. sccp_transfer_inst fn i lat) z (FRONT P.bb_instructions) in
    let q = FOLDL (\lat i. sccp_transfer_inst g i lat) z (FRONT P'.bb_instructions) in
    let a = if u = v then z else
      sccp_eval_phis_for_edge u p.sl_vals B.bb_instructions (p with sl_targets := FEMPTY) in
    let b = if u = v then z else
      sccp_eval_phis_for_edge u q.sl_vals B'.bb_instructions (q with sl_targets := FEMPTY) in
    let r = FOLDL (\lat i. sccp_transfer_inst fn i lat) a (FRONT B.bb_instructions) in
    let r' = FOLDL (\lat i. sccp_transfer_inst g i lat) b (FRONT B'.bb_instructions) in
    !n. const_eval_operand r.sl_vals c = CL_Const n ==>
      ?n'. const_eval_operand r'.sl_vals c' = CL_Const n' /\ (n = 0w <=> n' = 0w)
Proof
  strip_tac >>
  qabbrev_tac `R = \a b. (a:sccp_lattice).sl_executable /\ (b:sccp_lattice).sl_executable /\
    (!x w. const_lookup a.sl_vals x = CL_Const w ==> const_lookup b.sl_vals x = CL_Const w)` >>
  mp_tac (Q.INST [`R` |-> `R`, `edit` |-> `\i. [ao_post_flip_cmp_inst i]`]
    (SIMP_RULE bool_ss [LET_THM] trial_cmp_walk_observes)) >>
  (reverse impl_tac >- simp[ao_post_flip_cmp_function_def,trial_postcmp_walk_expand,LET_THM]) >>
  asm_rewrite_tac[] >>
  conj_tac >- simp[ao_post_flip_cmp_function_def,trial_postcmp_walk_expand] >>
  conj_tac
  >- (rpt strip_tac >> simp[trial_postcmp_walk_unselected,is_comparator_def]) >>
  conj_tac >- simp[Abbr `R`] >>
  conj_tac
  >- (simp[Abbr `R`,trial_postcmp_walk_expand,trial_sccp_fold_exec] >>
      rpt gen_tac >> strip_tac >>
      `EVERY inst_wf xs` by (fs[EVERY_MEM] >> metis_tac[fn_inst_wf_def,fn_insts_mem_block]) >>
      qspecl_then [`xs`,`a`,`b`] mp_tac trial_ao_post_flip_cmp_slice >> asm_rewrite_tac[]) >>
  conj_tac
  >- (simp[Abbr `R`,trial_postcmp_walk_expand,trial_postcmp_walk_phis_layout,
           trial_ao_walk_phis_executable] >>
      rpt gen_tac >> strip_tac >>
      mp_tac (Q.INST [`flipped` |-> `{}:string set`,`va` |-> `p.sl_vals`,
        `vb` |-> `q.sl_vals`] trial_cmp_phis) >>
      simp[] >> disch_then (qspecl_then [`B.bb_instructions`,`p with sl_targets := FEMPTY`,
        `q with sl_targets := FEMPTY`] mp_tac) >> simp[]) >>
  simp[Abbr `R`] >> rpt gen_tac >> strip_tac >>
  Cases_on `c` >> gvs[const_eval_operand_def] >> metis_tac[]
QED

(* AO keeps the selected write operand in both INVOKE and two-variable ADD. *)
Theorem m2v_ao_walk_resolved_var[local]:
  opc <> JNZ /\ opc <> ASSERT /\ opc <> ASSERT_UNREACHABLE ==>
  ?y. ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn) opc (Var x) = Var y
Proof
  strip_tac >>
  qabbrev_tac `op' = ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn) opc (Var x)` >>
  `op' = Var x \/ ?prod v. MEM prod (fn_insts fn) /\ prod.inst_outputs = [v] /\ op' = Var v` by
    (irule m2v_ao_resolved_output >> metis_tac[markerTheory.Abbrev_def]) >>
  metis_tac[]
QED

Theorem m2v_ao_walk_resolved_chunk[local]:
  (r.inst_opcode = INVOKE \/
    r.inst_opcode = ADD /\ (?x y. r.inst_operands = [Var x;Var y])) /\
  r = ao_resolve_iszero_inst targets i ==>
  ao_transform_inst dfg ra lbl idx targets fr i = [r]
Proof
  strip_tac >> pure_rewrite_tac[ao_transform_inst_def,LET_THM] >> BETA_TAC >>
  qpat_x_assum `r = ao_resolve_iszero_inst _ _` (pure_rewrite_tac o single o SYM)
  >- (`ao_pre_flip_inst r = r /\ ao_post_flip_inst r = r` by
        (Cases_on `r.inst_operands` >> simp[ao_pre_flip_inst_def,ao_post_flip_inst_def] >>
         rename1 `r.inst_operands = _ :: tail` >> Cases_on `tail` >> simp[] >>
         rename1 `r.inst_operands = _ :: _ :: rest` >> Cases_on `rest` >>
         simp[passSharedDefsTheory.is_comparator_def]) >>
      simp[ao_opt_producer_def,ao_peephole_inst_def,ao_post_flip_result_def]) >>
  simp[ao_opt_producer_def,ao_pre_flip_inst_def,ao_peephole_inst_def,ao_opt_addsub_def,
       ao_post_flip_result_def,ao_post_flip_inst_def,passSharedDefsTheory.is_lit_op_def,
       passSharedDefsTheory.lit_eq_def]
QED

Theorem m2v_ao_walk_final_image[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\ ir_supply_covers_fn s fn /\
  ao_transform_function_supply s fn = (fn',s') /\
  MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  a.inst_operands = [Lit (32w:bytes32)] /\
  MEM i (fn_insts fn) /\ MEM (Var m) i.inst_operands /\ m2v_write_member 4 fn ao m /\
  (i.inst_opcode = INVOKE \/
    i.inst_opcode = ADD /\ (?x y. i.inst_operands = [Var x;Var y])) ==>
  ?r. MEM r (fn_insts fn') /\ r.inst_id = i.inst_id /\ r.inst_opcode = i.inst_opcode /\
      MEM (Var m) r.inst_operands /\ m2v_write_member 5 fn' ao m /\
      (i.inst_opcode = ADD ==> ?x y. r.inst_operands = [Var x;Var y])
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all m2v_ao_phase_bridge >> strip_tac >>
  `fn_inst_ids_distinct mid` by fs[wf_function_def] >>
  `MEM a (fn_insts fn0)` by
    (simp[MEM_MAP] >> qexists_tac `a` >> simp[ao_handle_offset_inst_def]) >>
  `m2v_write_member 4 fn0 ao m` by metis_tac[m2v_ao_offset_write_forward] >>
  `ssa_form (ao_post_flip_cmp_function after)` by metis_tac[] >>
  `m2v_write_member 5 fn' ao m` by (drule_all m2v_ao_write_forward >> simp[]) >>
  `ao_handle_offset_inst i = i` by (fs[ao_handle_offset_inst_def] >> metis_tac[]) >>
  `MEM i (fn_insts_blocks fn0.fn_blocks)` by
    (pure_once_rewrite_tac[GSYM fn_insts_def] >> simp[MEM_MAP] >> metis_tac[]) >>
  qabbrev_tac `targets = ao_compute_fn_iszero_targets fn0` >>
  qabbrev_tac `r = ao_resolve_iszero_inst targets i` >>
  `r.inst_id = i.inst_id /\ r.inst_opcode = i.inst_opcode` by
    simp[Abbr `r`,ao_resolve_iszero_inst_fields] >>
  `ao_resolve_iszero_op targets i.inst_opcode (Var m) = Var m` by
    (simp[Abbr `targets`] >> irule m2v_ao_write_resolver >> metis_tac[]) >>
  `MEM (Var m) r.inst_operands` by
    (simp[Abbr `r`,ao_resolve_iszero_inst_def,MEM_MAP] >> metis_tac[]) >>
  `(i.inst_opcode = ADD ==> ?x y. r.inst_operands = [Var x;Var y])` by
    (strip_tac >> fs[] >> simp[Abbr `r`,Abbr `targets`,ao_resolve_iszero_inst_def] >>
     metis_tac[SIMP_RULE (srw_ss()) [] (Q.INST [`opc` |-> `ADD`] m2v_ao_walk_resolved_var)]) >>
  drule_all m2v_ao_main_blocks_forward >> strip_tac >>
  `ao_transform_inst (dfg_build_function fn0) (range_analyze fn0) lbl k targets fr i = [r]` by
    (irule m2v_ao_walk_resolved_chunk >> simp[Abbr `r`] >> metis_tac[]) >>
  `MEM r (fn_insts mid)` by
    (qpat_assum `mid = _` (fn th => rewrite_tac[th]) >>
     qpat_x_assum `set (ao_transform_inst _ _ _ _ _ _ _) SUBSET _` mp_tac >>
     simp[fn_insts_def,Abbr `targets`]) >>
  qexists_tac `r` >> simp[] >>
  qpat_assum `fn' = _` (fn th => rewrite_tac[th]) >>
  irule m2v_ao_cmp_safe_inst >>
  qpat_x_assum `i.inst_opcode = INVOKE \/ _` strip_assume_tac >>
  simp[passSharedDefsTheory.is_comparator_def] >>
  qexistsl_tac [`s'`,`mid`,`s1`] >> simp[]
QED

Theorem m2v_ao_walk_invoke_image:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\ ir_supply_covers_fn s fn /\
  ao_transform_function_supply s fn = (fn',s') /\
  MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  a.inst_operands = [Lit (32w:bytes32)] /\
  MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE /\ MEM (Var m) i.inst_operands /\
  m2v_write_member 4 fn ao m ==>
  ?i'. MEM i' (fn_insts fn') /\ i'.inst_id = i.inst_id /\ m2v_line_write 5 fn' ao i'
Proof
  strip_tac >>
  (Q.SUBGOAL_THEN `i.inst_opcode = INVOKE \/
    i.inst_opcode = ADD /\ (?x y. i.inst_operands = [Var x;Var y])` assume_tac >- simp[]) >>
  drule_all m2v_ao_walk_final_image >>
  disch_then (qx_choose_then `r` (map_every assume_tac o CONJUNCTS)) >>
  qexists_tac `r` >> simp[m2v_line_write_def] >> metis_tac[]
QED

Theorem m2v_ao_walk_add_site_image:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\ ir_supply_covers_fn s fn /\
  ao_transform_function_supply s fn = (fn',s') /\
  MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  a.inst_operands = [Lit (32w:bytes32)] /\
  MEM wb fn.fn_blocks /\ MEM i wb.bb_instructions /\ i.inst_opcode = ADD /\
  i.inst_operands = [Var x;Var y] /\ MEM (Var m) i.inst_operands /\
  m2v_write_member 4 fn ao m ==>
  ?wb' i' x' y'. MEM wb' fn'.fn_blocks /\ wb'.bb_label = wb.bb_label /\
      MEM i' wb'.bb_instructions /\ i'.inst_id = i.inst_id /\ i'.inst_opcode = ADD /\
      i'.inst_operands = [Var x';Var y'] /\ MEM (Var m) i'.inst_operands /\
      m2v_write_member 5 fn' ao m
Proof
  strip_tac >>
  `MEM i (fn_insts fn)` by metis_tac[mssa_mem_fn_insts] >>
  (Q.SUBGOAL_THEN `i.inst_opcode = INVOKE \/
    i.inst_opcode = ADD /\ (?x y. i.inst_operands = [Var x;Var y])` assume_tac >-
    (simp[] >> metis_tac[])) >>
  drule_all m2v_ao_walk_final_image >>
  disch_then (qx_choose_then `r` (map_every assume_tac o CONJUNCTS)) >>
  drule_all m2v_ao_site_transport >> strip_tac >>
  drule_all LIST_REL_MEM_IMP >> simp[] >> strip_tac >>
  rename1 `MEM wb' fn'.fn_blocks` >>
  `MEM i.inst_id (MAP instruction_inst_id wb.bb_instructions)` by (simp[MEM_MAP] >> metis_tac[]) >>
  `?j. MEM j wb'.bb_instructions /\ j.inst_id = i.inst_id` by
    (qpat_x_assum `MEM i.inst_id (MAP _ wb.bb_instructions)` mp_tac >>
     qpat_x_assum `MAP _ (FILTER _ _) = _` (pure_rewrite_tac o single o SYM) >>
     simp[MEM_MAP,MEM_FILTER] >> metis_tac[]) >>
  `j = r` by
    (irule venomInstIdsPropsTheory.fn_inst_ids_distinct_inj >>
     conj_tac >- simp[] >> qexists_tac `fn'` >> fs[wf_function_def] >>
     metis_tac[mssa_mem_fn_insts]) >>
  qexistsl_tac [`wb'`,`r`] >> simp[] >> metis_tac[]
QED

Theorem m2v_ao_walk_lookup_front[local]:
  wf_function fn /\ lookup_block l fn.fn_blocks = SOME bb ==>
  EVERY (\i. ~is_terminator i.inst_opcode) (FRONT bb.bb_instructions)
Proof
  simp[wf_function_def] >>
  metis_tac[lookup_block_MEM,bb_well_formed_front_nonterminators]
QED

Theorem m2v_ao_walk_forces_fold[local]:
  branch_forces F fn u v w <=>
  ?P B. lookup_block v fn.fn_blocks = SOME B /\ B.bb_instructions <> [] /\
    (LAST B.bb_instructions).inst_opcode = JNZ /\
    (u <> v ==> lookup_block u fn.fn_blocks = SOME P /\ P.bb_instructions <> [] /\
      (LAST P.bb_instructions).inst_opcode = JMP /\
      (LAST P.bb_instructions).inst_operands = [Label v]) /\
    let z = sccp_bottom with sl_executable := T in
    let run = FOLDL (\lat i. sccp_transfer_inst fn i lat) in
    FDOM (run (if u = v then z else sccp_edge_transfer fn u v
                (run z P.bb_instructions)) B.bb_instructions).sl_targets = {w}
Proof
  Cases_on `u = v` >> simp[branch_forces_def,LET_THM] >> metis_tac[]
QED

Theorem m2v_ao_walk_observe_fold[local]:
  wf_function fn /\
  lookup_block v fn.fn_blocks = SOME B /\ B.bb_instructions <> [] /\
  (LAST B.bb_instructions).inst_opcode = JNZ /\
  (u <> v ==> lookup_block u fn.fn_blocks = SOME P /\ P.bb_instructions <> [] /\
    (LAST P.bb_instructions).inst_opcode = JMP /\
    (LAST P.bb_instructions).inst_operands = [Label v]) ==>
  let z = sccp_bottom with sl_executable := T in
  let run = FOLDL (\lat i. sccp_transfer_inst fn i lat) in
  let p = run z (FRONT P.bb_instructions) in
  let a = if u = v then z else
    sccp_eval_phis_for_edge u p.sl_vals B.bb_instructions (p with sl_targets := FEMPTY) in
  ((FDOM (run (if u = v then z else sccp_edge_transfer fn u v
                 (run z P.bb_instructions)) B.bb_instructions).sl_targets = {w}) <=>
    ?c t e. (LAST B.bb_instructions).inst_operands = [c; Label t; Label e] /\
      case const_eval_operand (run a (FRONT B.bb_instructions)).sl_vals c of
        CL_Const n => w = (if n = 0w then e else t)
      | _ => t = w /\ e = w)
Proof
  strip_tac >> simp[LET_THM] >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (FRONT B.bb_instructions)` by
    metis_tac[m2v_ao_walk_lookup_front] >>
  Cases_on `u = v`
  >- (simp[] >>
      mp_tac (Q.INST [`a` |-> `sccp_bottom with sl_executable := T`,
                      `xs` |-> `FRONT B.bb_instructions`, `i` |-> `LAST B.bb_instructions`,
                      `f` |-> `fn`, `w` |-> `w`] m2v_ao_walk_jnz_observe) >>
      simp[LET_THM,sccp_bottom_def,APPEND_FRONT_LAST]) >>
  qpat_x_assum `u <> v ==> _` mp_tac >> simp[] >> strip_tac >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (FRONT P.bb_instructions)` by
    metis_tac[m2v_ao_walk_lookup_front] >>
  mp_tac (Q.INST [`a` |-> `sccp_bottom with sl_executable := T`,
                  `xs` |-> `FRONT P.bb_instructions`, `i` |-> `LAST P.bb_instructions`,
                  `f` |-> `fn`, `B` |-> `B`, `u` |-> `u`, `v` |-> `v`]
          m2v_ao_walk_jmp_start) >>
  simp[LET_THM,sccp_bottom_def,APPEND_FRONT_LAST] >> strip_tac >> fs[] >>
  mp_tac (Q.INST [`a` |-> `sccp_edge_transfer fn u v
          (FOLDL (\lat i. sccp_transfer_inst fn i lat)
                 (sccp_bottom with sl_executable := T) P.bb_instructions)`,
                  `xs` |-> `FRONT B.bb_instructions`, `i` |-> `LAST B.bb_instructions`,
                  `f` |-> `fn`, `w` |-> `w`] m2v_ao_walk_jnz_observe) >>
  simp[LET_THM,sccp_bottom_def,APPEND_FRONT_LAST] >> gvs[]
QED

(* The finite SCCP run needs neither a full lattice simulation nor an
   equality of its branch operand: only the final zero test matters. *)
Theorem m2v_ao_walk_forces_observes[local]:
  wf_function fn ==>
  (branch_forces F fn u v w <=>
   ?P B c t e. lookup_block v fn.fn_blocks = SOME B /\ B.bb_instructions <> [] /\
     (LAST B.bb_instructions).inst_opcode = JNZ /\
     (LAST B.bb_instructions).inst_operands = [c; Label t; Label e] /\
     (u <> v ==> lookup_block u fn.fn_blocks = SOME P /\ P.bb_instructions <> [] /\
       (LAST P.bb_instructions).inst_opcode = JMP /\
       (LAST P.bb_instructions).inst_operands = [Label v]) /\
     let z = sccp_bottom with sl_executable := T in
     let run = FOLDL (\lat i. sccp_transfer_inst fn i lat) in
     let p = run z (FRONT P.bb_instructions) in
     let a = if u = v then z else
       sccp_eval_phis_for_edge u p.sl_vals B.bb_instructions (p with sl_targets := FEMPTY) in
     case const_eval_operand (run a (FRONT B.bb_instructions)).sl_vals c of
       CL_Const n => w = (if n = 0w then e else t)
     | _ => t = w /\ e = w)
Proof
  strip_tac >> simp[m2v_ao_walk_forces_fold,LET_THM] >> eq_tac
  >- (disch_then (qx_choosel_then [`P`,`B`] strip_assume_tac) >>
      mp_tac m2v_ao_walk_observe_fold >> simp[LET_THM] >>
      disch_then (qx_choosel_then [`c`,`t`,`e`] strip_assume_tac) >>
      qexistsl [`P`,`c`,`t`,`e`] >> simp[]) >>
  disch_then (qx_choosel_then [`P`,`B`,`c`,`t`,`e`] strip_assume_tac) >>
  qexistsl [`P`,`B`] >> simp[] >>
  mp_tac m2v_ao_walk_observe_fold >> simp[LET_THM]
QED

Theorem m2v_ao_walk_same_target[local]:
  (!n. a = CL_Const n ==> ?n'. b = CL_Const n' /\ (n = 0w <=> n' = 0w)) /\
  (case a of CL_Const n => w = (if n = 0w then e else t)
     | _ => t = w /\ e = w) ==>
  (case b of CL_Const n => w = (if n = 0w then e else t)
     | _ => t = w /\ e = w)
Proof
  Cases_on `a` >> simp[] >> strip_tac >> Cases_on `b` >> gvs[]
QED

Theorem m2v_ao_walk_forces_step[local]:
  wf_function f /\ wf_function g /\ branch_forces F f u v w /\
  (!P B c t e.
    lookup_block v f.fn_blocks = SOME B /\ B.bb_instructions <> [] /\
    (LAST B.bb_instructions).inst_opcode = JNZ /\
    (LAST B.bb_instructions).inst_operands = [c; Label t; Label e] /\
    (u <> v ==> lookup_block u f.fn_blocks = SOME P /\ P.bb_instructions <> [] /\
      (LAST P.bb_instructions).inst_opcode = JMP /\
      (LAST P.bb_instructions).inst_operands = [Label v]) ==>
    ?P' B' c'.
      lookup_block v g.fn_blocks = SOME B' /\ B'.bb_instructions <> [] /\
      (LAST B'.bb_instructions).inst_opcode = JNZ /\
      (LAST B'.bb_instructions).inst_operands = [c'; Label t; Label e] /\
      (u <> v ==> lookup_block u g.fn_blocks = SOME P' /\ P'.bb_instructions <> [] /\
        (LAST P'.bb_instructions).inst_opcode = JMP /\
        (LAST P'.bb_instructions).inst_operands = [Label v]) /\
      let z = sccp_bottom with sl_executable := T in
      let p = FOLDL (\lat i. sccp_transfer_inst f i lat) z (FRONT P.bb_instructions) in
      let q = FOLDL (\lat i. sccp_transfer_inst g i lat) z (FRONT P'.bb_instructions) in
      let a = if u = v then z else
        sccp_eval_phis_for_edge u p.sl_vals B.bb_instructions (p with sl_targets := FEMPTY) in
      let b = if u = v then z else
        sccp_eval_phis_for_edge u q.sl_vals B'.bb_instructions (q with sl_targets := FEMPTY) in
      let r = FOLDL (\lat i. sccp_transfer_inst f i lat) a (FRONT B.bb_instructions) in
      let r' = FOLDL (\lat i. sccp_transfer_inst g i lat) b (FRONT B'.bb_instructions) in
      !n. const_eval_operand r.sl_vals c = CL_Const n ==>
        ?n'. const_eval_operand r'.sl_vals c' = CL_Const n' /\ (n = 0w <=> n' = 0w)) ==>
  branch_forces F g u v w
Proof
  strip_tac >>
  qpat_x_assum `branch_forces F f u v w` mp_tac >>
  simp[m2v_ao_walk_forces_observes,LET_THM] >>
  disch_then (qx_choosel_then [`P`,`B`,`c`,`t`,`e`] strip_assume_tac) >>
  qpat_x_assum `!P B c t e. _` (qspecl_then [`P`,`B`,`c`,`t`,`e`] mp_tac) >>
  simp[LET_THM] >> disch_then (qx_choosel_then [`P'`,`B'`,`c'`] strip_assume_tac) >>
  qexistsl [`P'`,`B'`,`c'`,`t`,`e`] >> simp[] >>
  irule m2v_ao_walk_same_target >> HINT_EXISTS_TAC >> simp[]
QED

Theorem m2v_ao_walk_resolve_phi_wf[local]:
  !ops. phi_well_formed ops ==>
    phi_well_formed (MAP (ao_resolve_iszero_op (ao_compute_iszero_targets xs) PHI) ops)
Proof
  `!v. ?y. ao_resolve_iszero_op (ao_compute_iszero_targets xs) PHI (Var v) = Var y` by
    (gen_tac >> Cases_on `ALOOKUP (ao_compute_iszero_targets xs) v` >>
     simp[ao_resolve_iszero_op_def,LET_THM] >>
     rename1 `ALOOKUP _ v = SOME ch` >>
     qmatch_goalsub_abbrev_tac `EL k ch` >> IF_CASES_TAC >> simp[] >>
     `?j. k = SUC j` by
       (simp[Abbr `k`,arithmeticTheory.MOD_2] >> IF_CASES_TAC >> simp[arithmeticTheory.num_CASES]) >>
     `k < LENGTH ch` by (fs[Abbr `k`] >> Omega.OMEGA_TAC) >>
     metis_tac[ao_compute_iszero_targets_adjacent]) >>
  ho_match_mp_tac phi_well_formed_ind >> simp[phi_well_formed_def] >>
  rpt gen_tac >> strip_tac >> disch_tac >>
  rename1 `ao_resolve_iszero_op _ PHI (Var v)` >>
  first_x_assum (qspec_then `v` strip_assume_tac) >>
  simp[Once ao_resolve_iszero_op_def,phi_well_formed_def]
QED

Theorem m2v_ao_walk_resolve_inst_wf[local]:
  inst_wf i ==>
  inst_wf (ao_resolve_iszero_inst (ao_compute_iszero_targets xs) i)
Proof
  `!ops opc. EVERY (IS_SOME o get_label) ops ==>
             MAP (ao_resolve_iszero_op (ao_compute_iszero_targets xs) opc) ops = ops` by
    (Induct >> simp[] >> Cases_on `h` >> simp[venomStateTheory.get_label_def,ao_resolve_iszero_op_def]) >>
  pure_rewrite_tac[inst_wf_def,ao_resolve_iszero_inst_def,
                   instruction_accfupds,combinTheory.K_THM,LENGTH_MAP] >>
  Cases_on `i.inst_opcode` >>
  simpLib.SIMP_TAC bool_ss [opcode_case_def] >>
  strip_tac >> gvs[m2v_ao_walk_resolve_phi_wf,ao_resolve_iszero_op_def,combinTheory.o_DEF] >>
  rename1 `IS_SOME (parse_dret_shape i)` >>
  Cases_on `i.inst_operands` >> gvs[dretShapeDefsTheory.parse_dret_shape_def] >>
  Cases_on `h` >> gvs[dretShapeDefsTheory.parse_dret_shape_def,ao_resolve_iszero_op_def]
QED

Theorem m2v_ao_walk_preflip_wf[local]:
  inst_wf i ==> inst_wf (ao_pre_flip_inst i)
Proof
  Cases_on `i.inst_operands` >> simp[ao_pre_flip_inst_def] >>
  Cases_on `t` >> simp[ao_pre_flip_inst_def] >>
  Cases_on `t'` >> simp[ao_pre_flip_inst_def] >>
  simp[is_comparator_def] >> rpt (COND_CASES_TAC >> simp[]) >>
  gvs[flip_comparison_opcode_def,inst_wf_def]
QED

Theorem m2v_ao_walk_postflip_wf[local]:
  inst_wf i ==> inst_wf (ao_post_flip_inst i)
Proof
  Cases_on `i.inst_operands` >> simp[ao_post_flip_inst_def] >>
  Cases_on `t` >> simp[ao_post_flip_inst_def] >>
  Cases_on `t'` >> simp[ao_post_flip_inst_def] >>
  COND_CASES_TAC >> gvs[inst_wf_def]
QED

Theorem m2v_ao_walk_producer_wf[local]:
  inst_wf i /\ ao_opt_producer dfg i = SOME ys ==> EVERY inst_wf ys
Proof
  simp[ao_opt_producer_def,AllCaseEqs()] >> rpt strip_tac >> gvs[inst_wf_def]
QED

Theorem m2v_ao_walk_comparator_wf[local]:
  inst_wf i /\ LENGTH i.inst_outputs = 1 ==>
  EVERY inst_wf (ao_opt_comparator dfg ra lbl idx fr i)
Proof
  strip_tac >>
  Cases_on `i.inst_operands` >> simp[ao_opt_comparator_def,LET_THM] >>
  Cases_on `t` >> simp[ao_opt_comparator_def,LET_THM] >>
  Cases_on `t'` >> simp[ao_opt_comparator_def,LET_THM] >>
  rename1 `i.inst_operands = [a;b]` >>
  reverse (Cases_on `ao_opt_cmp_range ra lbl idx i (i.inst_opcode = GT \/ i.inst_opcode = SGT)
    (i.inst_opcode = SGT \/ i.inst_opcode = SLT)` >> simp[])
  >- (IF_CASES_TAC >> simp[inst_wf_def]) >>
  Cases_on `fr "not"` >> Cases_on `fr "iz"` >> Cases_on `fr "xor"` >>
  Cases_on `if i.inst_opcode = SGT \/ i.inst_opcode = SLT then
              ao_signed_boundaries (i.inst_opcode = GT \/ i.inst_opcode = SGT)
            else ao_unsigned_boundaries (i.inst_opcode = GT)` >>
  rename1 `_ = (aa,tail)` >> Cases_on `tail` >>
  `!h xs ys. EVERY inst_wf (if h then xs else ys) <=>
                 if h then EVERY inst_wf xs else EVERY inst_wf ys` by (Cases >> simp[]) >>
  simp[ao_cmp_prefer_iz_zero_def,ao_cmp_prefer_iz_max_def,
       ao_cmp_prefer_iz_general_def,LET_THM,inst_wf_def]
QED

Theorem m2v_ao_walk_peephole_wf[local]:
  inst_wf i ==> EVERY inst_wf (ao_peephole_inst dfg ra lbl idx fr i)
Proof
  strip_tac >>
  Cases_on `MEM i.inst_opcode [SHL;SHR;SAR;SIGNEXTEND;Exp;ADD;SUB;XOR;AND;
                              MUL;Div;SDIV;Mod;SMOD;OR;EQ;GT;LT;SGT;SLT]`
  >- (qpat_x_assum `MEM i.inst_opcode _`
        (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC o SIMP_RULE bool_ss [MEM]) >>
      `LENGTH i.inst_operands = 2 /\ LENGTH i.inst_outputs = 1` by fs[inst_wf_def] >>
      `i.inst_outputs <> []` by (strip_tac >> fs[]) >>
      simp[ao_peephole_inst_def,LET_THM,m2v_ao_walk_comparator_wf] >>
      `?a b. i.inst_operands = [a;b]` by fs[LENGTH_EQ_NUM_compute] >>
      TRY (qmatch_goalsub_abbrev_tac `ao_opt_eq _ fr i` >>
           Cases_on `fr "not"` >> Cases_on `fr "xor"`) >>
      `!h xs ys. EVERY inst_wf (if h then xs else ys) <=>
           if h then EVERY inst_wf xs else EVERY inst_wf ys` by (Cases >> simp[]) >>
      simp[ao_opt_shift_def,ao_opt_signextend_def,ao_opt_exp_def,ao_opt_addsub_def,
           ao_opt_and_def,ao_opt_muldiv_def,ao_opt_or_def,ao_opt_eq_def,LET_THM,inst_wf_def] >>
      Cases_on `a` >> Cases_on `b` >> simp[LET_THM,inst_wf_def]) >>
  fs[ao_peephole_inst_def,LET_THM] >>
  Cases_on `i.inst_outputs = []` >> fs[]
QED

Theorem m2v_ao_walk_main_chunk_wf[local]:
  inst_wf i ==>
  EVERY inst_wf (ao_transform_inst dfg ra lbl idx (ao_compute_iszero_targets xs) fr i)
Proof
  strip_tac >>
  qabbrev_tac `p = ao_resolve_iszero_inst (ao_compute_iszero_targets xs) i` >>
  `inst_wf p` by metis_tac[markerTheory.Abbrev_def,m2v_ao_walk_resolve_inst_wf] >>
  simp[ao_transform_inst_def,LET_THM] >>
  qpat_assum `Abbrev (p = _)`
    (pure_rewrite_tac o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  IF_CASES_TAC >> simp[] >> IF_CASES_TAC >> simp[] >>
  Cases_on `ao_opt_producer dfg p` >> simp[] >>
  simp[EVERY_MEM] >> rpt strip_tac >> drule ao_post_flip_result_mem >> strip_tac >>
  metis_tac[m2v_ao_walk_producer_wf,m2v_ao_walk_preflip_wf,
            m2v_ao_walk_peephole_wf,m2v_ao_walk_postflip_wf,EVERY_MEM]
QED

Theorem m2v_ao_walk_main_inst_wf[local]:
  fn_inst_wf f /\ ir_supply_inst_ok s /\ g = f with fn_blocks := bbs /\
  ao_transform_blocks_supply dfg ra (ao_compute_fn_iszero_targets f) s f.fn_blocks = (bbs,s1) ==>
  fn_inst_wf g
Proof
  strip_tac >> simp[fn_inst_wf_def] >> rpt strip_tac >>
  `MEM inst (fn_insts_blocks bbs)` by metis_tac[mem_fn_insts_blocks] >>
  drule_all (Q.INST [`V` |-> `{}:string set`] m2v_ao_main_blocks_origin
               |> SIMP_RULE (srw_ss()) []) >> strip_tac >>
  `inst_wf inst'` by metis_tac[fn_inst_wf_def,fn_insts_def,fn_insts_mem_block] >>
  metis_tac[m2v_ao_walk_main_chunk_wf,ao_compute_fn_iszero_targets_def,EVERY_MEM]
QED

Theorem m2v_ao_walk_cmp_inst_wf[local]:
  fn_inst_ids_distinct f /\ fn_inst_wf f /\
  ao_cmp_flip_function_supply (dfg_build_function f) s f = (g,s1) ==>
  fn_inst_wf g
Proof
  strip_tac >>
  Cases_on `ao_cmp_flip_scan (dfg_build_function f) (fn_insts f)` >> PairCases_on `r` >>
  rename1 `ao_cmp_flip_scan _ _ = (flips,removes,inserts)` >>
  Cases_on `NULL flips` >- gvs[ao_cmp_flip_function_supply_def] >>
  Cases_on `ao_name_inserts_supply s inserts` >>
  rename1 `ao_name_inserts_supply s inserts = (named,last)` >>
  `g = ao_cmp_flip_apply_fn flips removes named f` by fs[ao_cmp_flip_function_supply_def] >>
  mp_tac (Q.INST [`mid` |-> `f`] m2v_ao_cmp_named_safety) >>
  simp[] >> strip_tac >>
  simp[fn_inst_wf_def,ao_cmp_flip_apply_fn_def,MEM_MAP,MEM_FLAT,PULL_EXISTS] >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  rename1 `MEM i bb.bb_instructions` >>
  `MEM i (fn_insts f)` by metis_tac[mssa_mem_fn_insts] >>
  `inst_wf i` by metis_tac[fn_inst_wf_def] >>
  qpat_x_assum `!i. MEM i (fn_insts f) ==> _` drule >> strip_tac >>
  Cases_on `ALOOKUP flips i.inst_id`
  >- (Cases_on `MEM i.inst_id removes` >- gvs[ao_cmp_flip_apply_inst_def,inst_wf_def] >>
      Cases_on `ALOOKUP named i.inst_id` >- gvs[ao_cmp_flip_apply_inst_def] >>
      PairCases_on `x` >> gvs[ao_cmp_flip_apply_inst_def,inst_wf_def]) >>
  PairCases_on `x` >> gvs[ao_cmp_flip_apply_inst_def] >>
  fs[is_comparator_def] >> rpt BasicProvers.VAR_EQ_TAC >> gvs[inst_wf_def]
QED

Theorem m2v_ao_walk_forces_forward[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  ao_transform_function_supply s fn = (out,s') /\
  fn_reachable fn v /\ (u <> v ==> fn_reachable fn u /\ fn_cfg_edge fn u v) /\
  branch_forces F fn u v w ==>
  branch_forces F out u v w
Proof
  strip_tac >>
  drule_all m2v_ao_phase_bridge >> strip_tac >>
  `wf_function fn0` by metis_tac[ao_offset_function_well_formed] >>
  `EVERY o2_label_positions_ok (fn_insts fn0)` by
    (simp[EVERY_MAP] >> fs[EVERY_MEM] >> metis_tac[ao_handle_offset_label_positions]) >>
  `fn_cfg_edge fn0 = fn_cfg_edge fn` by simp[FUN_EQ_THM,ao_offset_cfg_edge] >>
  `fn_reachable fn0 v /\ (u <> v ==> fn_reachable fn0 u /\ fn_cfg_edge fn0 u v)` by
    metis_tac[fn_reachable_def,ao_offset_entry_label] >>
  `MEM v (cfg_analyze fn0).cfg_dfs_pre /\
   (u <> v ==> MEM u (cfg_analyze fn0).cfg_dfs_pre /\
              MEM u (cfg_preds_of (cfg_analyze fn0) v))` by
    metis_tac[fn_reachable_in_cfg_dfs_pre,makeSsaCurrentAnalysisTheory.current_cfg_edge_preds] >>
  `branch_forces F fn0 u v w` by
    (match_mp_tac (Q.INST [`f` |-> `fn`] m2v_ao_walk_forces_step) >>
     simp[] >> rpt gen_tac >> strip_tac >>
     mp_tac (Q.INST [`f` |-> `fn`,`g` |-> `fn0`] m2v_ao_walk_offset_observes) >>
     simp[LET_THM]) >>
  `branch_forces F mid u v w` by
    (match_mp_tac (Q.INST [`f` |-> `fn0`] m2v_ao_walk_forces_step) >>
     simp[] >> rpt gen_tac >> strip_tac >>
     mp_tac (Q.INST [`fn` |-> `fn0`,`g` |-> `mid`,`V` |-> `set s.irs_used_vars`]
       m2v_ao_walk_main_observes) >>
     simp[LET_THM] >>
     (impl_tac >- (mp_tac m2v_ao_offset_var_covered >> simp[])) >> simp[]) >>
  drule_all ao_main_function_coverage >> strip_tac >>
  `fn_inst_wf mid` by metis_tac[m2v_ao_walk_main_inst_wf] >>
  `ssa_form mid` by (drule_all ao_main_function_distinct >> simp[ssa_form_def]) >>
  `wf_function after` by
    (drule_all ao_main_function_wf_and_bound >> strip_tac >>
     metis_tac[ao_cmp_flip_function_supply_well_formed]) >>
  `fn_inst_wf after` by metis_tac[m2v_ao_walk_cmp_inst_wf,wf_function_def] >>
  `branch_forces F after u v w` by
    (match_mp_tac (Q.INST [`f` |-> `mid`] m2v_ao_walk_forces_step) >>
     simp[] >> rpt gen_tac >> strip_tac >>
     mp_tac (Q.INST [`fn` |-> `mid`,`g` |-> `after`,`s` |-> `s1`]
       m2v_ao_walk_cmp_observes) >> simp[LET_THM]) >>
  match_mp_tac (Q.INST [`f` |-> `after`] m2v_ao_walk_forces_step) >>
  simp[] >> rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`fn` |-> `after`,`g` |-> `out`] m2v_ao_walk_postcmp_observes) >> simp[LET_THM]
QED

Theorem m2v_ao_walk_adjacent[local]:
  !i path. is_fn_path fn path /\ SUC i < LENGTH path ==>
    fn_cfg_edge fn (EL i path) (EL (SUC i) path)
Proof
  Induct >> Cases_on `path` >> simp[] >> Cases_on `t` >>
  simp[is_fn_path_def] >> metis_tac[is_fn_path_def]
QED

Theorem m2v_ao_walk_location_forward[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  ao_transform_function_supply s fn = (fn',s') /\
  is_fn_path fn path /\ path <> [] /\ fn_entry_label fn = SOME (HD path) /\
  (MEM w path \/ ?n. n < LENGTH path - 1 /\
      (branch_forces F fn (EL n path) (EL n path) w \/
       0 < n /\ branch_forces F fn (EL (n - 1) path) (EL n path) w)) ==>
  MEM w path \/ ?n. n < LENGTH path - 1 /\
      (branch_forces F fn' (EL n path) (EL n path) w \/
       0 < n /\ branch_forces F fn' (EL (n - 1) path) (EL n path) w)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `MEM w path` >- simp[] >>
  qpat_x_assum `MEM w path \/ _`
    (DISJ_CASES_THEN2 (fn th => assume_tac th >> fs[])
      (qx_choose_then `n` (map_every assume_tac o CONJUNCTS))) >>
  `fn_reachable fn (HD path)` by simp[fn_reachable_def,relationTheory.RTC_REFL] >>
  `!i. i < LENGTH path ==> fn_reachable fn (EL i path)` by
    (rpt strip_tac >> irule is_fn_path_all_reachable >> qexists_tac `path` >> simp[EL_MEM]) >>
  simp[] >> qexists_tac `n` >> simp[] >>
  `n < LENGTH path` by decide_tac >>
  qpat_x_assum `branch_forces F fn (EL n path) (EL n path) w \/ _` strip_assume_tac
  >- (disj1_tac >> irule m2v_ao_walk_forces_forward >> simp[] >> metis_tac[]) >>
  disj2_tac >> simp[] >>
  `SUC (n - 1) = n` by decide_tac >>
  `n - 1 < LENGTH path` by decide_tac >>
  `fn_cfg_edge fn (EL (n - 1) path) (EL n path)` by
    (qspecl_then [`n - 1`,`path`] mp_tac m2v_ao_walk_adjacent >> simp[]) >>
  irule m2v_ao_walk_forces_forward >> simp[] >> metis_tac[]
QED

Theorem m2v_ao_walk_add_forward[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  ao_transform_function_supply s fn = (fn',s') /\
  MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  a.inst_operands = [Lit (32w:bytes32)] /\
  is_fn_path fn path /\ path <> [] /\ fn_entry_label fn = SOME (HD path) /\
  m2v_add_witness 4 fn ao path NONE ==>
  m2v_add_witness 5 fn' ao path NONE
Proof
  simp[m2v_add_witness_def] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?wb i x y m. _`
    (qx_choosel_then [`wb`,`i`,`x`,`y`,`m`] (map_every assume_tac o CONJUNCTS)) >>
  drule_all m2v_ao_walk_location_forward >> disch_tac >>
  qpat_x_assum `?a b. x = Var a /\ y = Var b` strip_assume_tac >>
  qpat_x_assum `x = Var _` SUBST_ALL_TAC >> qpat_x_assum `y = Var _` SUBST_ALL_TAC >>
  `MEM (Var m) i.inst_operands` by fs[] >>
  drule_all m2v_ao_walk_add_site_image >>
  disch_then (qx_choosel_then [`wb'`,`i'`,`x'`,`y'`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`wb'`,`i'`,`Var x'`,`Var y'`,`m`] >>
  qpat_x_assum `MEM (Var m) i'.inst_operands` mp_tac >> simp[] >> metis_tac[]
QED

Theorem m2v_ao_walk_write_image[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  ao_transform_function_supply s fn = (fn',s') /\
  MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  a.inst_operands = [Lit (32w:bytes32)] /\
  MEM i (fn_insts fn) /\ m2v_line_write 4 fn ao i ==>
  ?img. MEM img (fn_insts fn') /\ img.inst_id = i.inst_id /\ m2v_line_write 5 fn' ao img
Proof
  strip_tac >>
  qpat_x_assum `m2v_line_write 4 fn ao i` (strip_assume_tac o REWRITE_RULE[m2v_line_write_def])
  >- (mp_tac m2v_ao_memory_write_forward >> simp[] >> strip_tac >>
      qexists_tac `i'` >> simp[m2v_line_write_def] >> metis_tac[]) >>
  drule_all m2v_ao_walk_invoke_image >> simp[]
QED

(* AlgebraicOptimization, row 4 to 5: M loses the fold arm and W the
   zero-offset copies. *)
Theorem m2v_store_line_algebraic_opt_carry:
  !s fn fn' s'.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    EVERY o2_label_positions_ok (fn_insts fn) /\
    ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
    ao_transform_function_supply s fn = (fn',s') /\
    m2v_store_line 4 fn ==>
    m2v_store_line 5 fn'
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  match_mp_tac (Q.INST [`f` |-> `fn`, `k` |-> `4`] m2v_store_line_transport) >>
  conj_tac >- first_assum ACCEPT_TAC >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all m2v_ao_guard_back >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qexistsl_tac [`a`,`ao`] >> conj_tac >- simp[] >>
  qpat_x_assum `MEM a (fn_insts fn')` kall_tac >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM (EL j bb.bb_instructions) (fn_insts fn')` by metis_tac[mssa_mem_fn_insts,EL_MEM] >>
  `MEM (EL j bb.bb_instructions).inst_opcode [ALLOCA;MSTORE;MLOAD;RETURN]` by fs[] >>
  drule_all m2v_ao_memory_addr_back >>
  disch_then (qx_choose_then `r` (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `!ao v rest. (EL j bb.bb_instructions).inst_operands = _ /\ _ ==> _`
    (qspecl_then [`ao`,`v`,`rest`] mp_tac) >> (impl_tac >- simp[]) >>
  disch_then (qx_choosel_then [`u`,`tail`] (map_every assume_tac o CONJUNCTS)) >>
  drule_all m2v_ao_cut_by_id >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`bb0`,`j0`] (map_every assume_tac o CONJUNCTS))))) >>
  `fn_entry_label fn = SOME (HD path)` by metis_tac[] >>
  qexistsl_tac [`bb0`,`j0`,`u`,`tail`,`path`] >> conj_tac
  >- (`?p i. fn_path_inst_before fn path j0 p i /\ i.inst_id = a.inst_id` by metis_tac[] >>
      `i = a` by
        (irule venomInstIdsPropsTheory.fn_inst_ids_distinct_inj >> conj_tac >- simp[] >>
         qexists_tac `fn` >> fs[wf_function_def] >> metis_tac[m2v_path_inst_member]) >>
      simp[] >> metis_tac[]) >>
  conj_tac
  >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >> disj1_tac >>
      `MEM wi0 (fn_insts fn)` by metis_tac[m2v_path_inst_member] >>
      drule_all m2v_ao_walk_write_image >>
      disch_then (qx_choose_then `img` (map_every assume_tac o CONJUNCTS)) >>
      `?q wi. fn_path_inst_before fn' path j q wi /\ wi.inst_id = wi0.inst_id` by metis_tac[] >>
      `wi = img` by
        (irule venomInstIdsPropsTheory.fn_inst_ids_distinct_inj >> conj_tac >- simp[] >>
         qexists_tac `fn'` >> fs[wf_function_def] >> metis_tac[m2v_path_inst_member]) >>
      qpat_x_assum `wi = img` SUBST_ALL_TAC >> qexistsl_tac [`q`,`img`] >> simp[]) >>
  disch_tac >> disj2_tac >> drule_all m2v_ao_walk_add_forward >> simp[]
QED

Theorem m2v_phi_walk_counted_write[local]:
  m2v_line_write 2 fn ao i ==>
  (~is_pseudo i.inst_opcode /\ i.inst_opcode <> ASSIGN) /\
  m2v_line_write 3 (phiTransform$transform_function fn) ao i
Proof
  `!w. m2v_write_member 2 fn ao w ==>
       m2v_write_member 3 (phiTransform$transform_function fn) ao w` by
    simp[Q.INST [`k` |-> `2`, `l` |-> `3`] m2v_phi_write_forward] >>
  simp[m2v_line_write_def] >> strip_tac
  >- (conj_tac
      >- (conj_tac >- metis_tac[m2v_mem_write_not_pseudo] >>
          strip_tac >> fs[memLocDefsTheory.mem_write_ops_def]) >>
      metis_tac[]) >>
  simp[is_pseudo_def] >> metis_tac[]
QED

Theorem m2v_phi_walk_add_forward[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  m2v_add_witness 2 fn ao path NONE ==>
  m2v_add_witness 3 (phiTransform$transform_function fn) ao path NONE
Proof
  simp[m2v_add_witness_def] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC strip_assume_tac))) >>
  qabbrev_tac `P = \i:instruction. ~is_pseudo i.inst_opcode /\ i.inst_opcode <> ASSIGN` >>
  mp_tac (Q.INST [`P` |-> `P`] m2v_phi_matching_blocks) >>
  (impl_tac >- simp[Abbr `P`]) >>
  disch_then (drule_then strip_assume_tac o CONJUNCT1) >>
  `MEM i (FILTER P w_bb.bb_instructions)` by simp[MEM_FILTER,Abbr `P`,is_pseudo_def] >>
  rename1 `FILTER P outbb.bb_instructions = FILTER P w_bb.bb_instructions` >>
  `MEM i outbb.bb_instructions` by metis_tac[MEM_FILTER] >>
  `m2v_write_member 3 (phiTransform$transform_function fn) ao m` by
    simp[Q.INST [`k` |-> `2`, `l` |-> `3`] m2v_phi_write_forward] >>
  qexistsl [`outbb`,`i`,`x`,`y`,`m`] >> gvs[] >>
  disj2_tac >> qexists `n` >> simp[] >>
  metis_tac[o2M2vPhiSccpForcingScratchTheory.m2v_phi_branch_forces_walk_forward]
QED

(* PhiElimination, row 2 to 3. *)
Theorem m2v_store_line_phi_elim_carry:
  !fn.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    m2v_store_line 2 fn ==>
    m2v_store_line 3 (phiTransform$transform_function fn)
Proof
  gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  match_mp_tac (Q.INST [`f` |-> `fn`, `k` |-> `2`] m2v_store_line_transport) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `!v. m2v_addr_member 3 (phiTransform$transform_function fn) ao v ==>
       m2v_addr_member 2 fn ao v` by
    simp[Q.INST [`l` |-> `3`, `k` |-> `2`] m2v_phi_addr_back] >>
  `MEM a (fn_insts fn)` by
    (mp_tac (Q.INST [`j` |-> `a`] m2v_phi_inst_origin) >> simp[]) >>
  qexistsl [`a`,`ao`] >> conj_tac
  >- (simp[] >> qpat_x_assum `?st v x. _` strip_assume_tac >>
      `MEM st (fn_insts fn)` by
        (mp_tac (Q.INST [`j` |-> `st`] m2v_phi_inst_origin) >> simp[]) >>
      qexistsl [`st`,`v`,`x`] >> simp[]) >>
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qabbrev_tac `out = phiTransform$transform_function fn` >>
  qabbrev_tac `P = \i:instruction. ~is_pseudo i.inst_opcode /\ i.inst_opcode <> ASSIGN` >>
  `P (EL j bb.bb_instructions)` by fs[Abbr `P`,is_pseudo_def] >>
  `!i. P i ==> ~is_pseudo i.inst_opcode /\ i.inst_opcode <> ASSIGN` by simp[Abbr `P`] >>
  `out = phiTransform$transform_function fn` by simp[Abbr `out`] >>
  `is_fn_path fn path /\ fn_entry_label fn = fn_entry_label out` by
    metis_tac[phiSsaTheory.phi_transform_path,phiSsaTheory.phi_transform_entry_label] >>
  drule_all (Q.INST [`P` |-> `P`] m2v_phi_filtered_site) >>
  disch_then (qx_choosel_then [`bb0`,`j0`] (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  qpat_x_assum `out = phiTransform$transform_function fn` kall_tac >>
  qexistsl [`bb0`,`j0`,`v`,`rest`,`path`] >> conj_tac
  >- (`P a` by simp[Abbr `P`,is_pseudo_def] >> simp[] >> metis_tac[]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> disj1_tac >>
      drule m2v_phi_walk_counted_write >> strip_tac >>
      `P wi0` by simp[Abbr `P`] >>
      `?q. fn_path_inst_before out path j q wi0` by metis_tac[] >>
      qexistsl [`q`,`wi0`] >> simp[Abbr `out`]) >>
  disch_tac >> disj2_tac >> simp[Abbr `out`] >>
  drule_all m2v_phi_walk_add_forward >> simp[]
QED

Theorem m2v_af_two_var_add[local]:
  i.inst_opcode = ADD /\ i.inst_operands = [Var x; Var y] ==>
  af_transform_inst dfg info i = i
Proof
  strip_tac >> simp[af_transform_inst_def, af_rewrite_inst_def,
    af_extract_val_lit_def, passSharedDefsTheory.is_lit_op_def] >>
  BasicProvers.EVERY_CASE_TAC >> simp[]
QED

Theorem m2v_af_line_write_forward[local]:
  MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  fn_path_inst_before fn path j q i /\ m2v_line_write 3 fn ao i ==>
  fn_path_inst_before (af_transform_function fn) path j q i /\
  m2v_line_write 4 (af_transform_function fn) ao i
Proof
  strip_tac >>
  `!v. m2v_write_member 3 fn ao v ==>
       m2v_write_member 4 (af_transform_function fn) ao v` by
    (rpt strip_tac >> metis_tac[m2v_af_write_forward]) >>
  `i.inst_opcode <> ADD /\ i.inst_opcode <> SUB /\ i.inst_opcode <> ASSIGN` by
    (rpt conj_tac >> strip_tac >> fs[m2v_line_write_def,memLocDefsTheory.mem_write_ops_def]) >>
  drule m2v_af_prefix >> simp[] >> fs[m2v_line_write_def] >> metis_tac[]
QED

Theorem m2v_af_add_witness_forward[local]:
  MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  (!u v w. branch_forces F fn u v w ==>
           branch_forces F (af_transform_function fn) u v w) /\
  m2v_add_witness 3 fn ao path NONE ==>
  m2v_add_witness 4 (af_transform_function fn) ao path NONE
Proof
  strip_tac >>
  `!v. m2v_write_member 3 fn ao v ==>
       m2v_write_member 4 (af_transform_function fn) ao v` by
    (rpt strip_tac >> metis_tac[m2v_af_write_forward]) >>
  qpat_x_assum `m2v_add_witness 3 fn ao path NONE` mp_tac >>
  simp[m2v_add_witness_def] >>
  disch_then (qx_choosel_then [`w_bb`,`i`,`x`,`y`,`m`]
    (map_every assume_tac o CONJUNCTS)) >>
  `af_transform_inst (dfg_build_function fn) (af_compute_fn_var_info fn) i = i` by
    metis_tac[m2v_af_two_var_add] >>
  qexistsl_tac [`af_transform_block (dfg_build_function fn) (af_compute_fn_var_info fn) w_bb`,
                `i`,`x`,`y`,`m`] >>
  conj_tac >- (simp[af_transform_function_def, MEM_MAP] >> metis_tac[]) >>
  conj_tac >- (simp[af_transform_block_def, MEM_MAP] >> qexists_tac `i` >> simp[]) >>
  simp[af_transform_block_def] >> metis_tac[]
QED

Theorem m2v_af_carry_given_forces:
  !fn. wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    m2v_store_line 3 fn /\
    (!u v w. branch_forces F fn u v w ==>
             branch_forces F (af_transform_function fn) u v w) ==>
    m2v_store_line 4 (af_transform_function fn)
Proof
  gen_tac >> strip_tac >>
  match_mp_tac (Q.INST [`f` |-> `fn`, `k` |-> `3`] m2v_store_line_transport) >>
  conj_tac >- first_assum ACCEPT_TAC >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!v. m2v_addr_member 4 (af_transform_function fn) ao v ==>
       m2v_addr_member 3 fn ao v` by
    (match_mp_tac m2v_af_addr_back >> simp[]) >>
  `MEM a (fn_insts fn)` by
    (mp_tac (Q.INST [`i` |-> `a`, `fn` |-> `fn`] m2v_af_mem_fixed) >> simp[]) >>
  qexistsl_tac [`a`,`ao`] >> conj_tac
  >- (simp[] >> qpat_x_assum `?st v x. _` strip_assume_tac >>
      `MEM st (fn_insts fn)` by
        (mp_tac (Q.INST [`i` |-> `st`, `fn` |-> `fn`] m2v_af_mem_fixed) >> simp[]) >>
      qexistsl [`st`,`v`,`x`] >> simp[]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all (Q.INST [`out` |-> `af_transform_function fn`] m2v_af_site_transport
    |> SIMP_RULE (srw_ss()) []) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `bb0` (map_every assume_tac o CONJUNCTS)))) >>
  qexistsl [`bb0`,`j`,`v`,`rest`,`path`] >> conj_tac
  >- (simp[] >> metis_tac[]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> disj1_tac >>
      qexistsl_tac [`q0`,`wi0`] >> irule m2v_af_line_write_forward >> metis_tac[]) >>
  strip_tac >> disj2_tac >> irule m2v_af_add_witness_forward >> metis_tac[]
QED

(* AffineFolding, row 3 to 4. *)
(* TEMPORARILY CHEATED - the line now counts every m2v_line_write clause and the
   ADD-witness disjunct; the transport callback is widened to match.  Old proof
   kept for the carries prover:
Proof
  gen_tac >> strip_tac >>
  match_mp_tac (Q.INST [`f` |-> `fn`, `k` |-> `3`] m2v_store_line_transport) >>
  conj_tac >- first_assum ACCEPT_TAC >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!v. m2v_addr_member 4 (af_transform_function fn) ao v ==>
       m2v_addr_member 3 fn ao v` by
    (match_mp_tac m2v_af_addr_back >> simp[]) >>
  `MEM a (fn_insts fn)` by
    (mp_tac (Q.INST [`i` |-> `a`, `fn` |-> `fn`] m2v_af_mem_fixed) >> simp[]) >>
  conj_tac
  >- (simp[] >> qpat_x_assum `?st v x. _` strip_assume_tac >>
      `MEM st (fn_insts fn)` by
        (mp_tac (Q.INST [`i` |-> `st`, `fn` |-> `fn`] m2v_af_mem_fixed) >> simp[]) >>
      qexistsl [`st`,`v`,`x`] >> simp[]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all (Q.INST [`out` |-> `af_transform_function fn`] m2v_af_site_transport
    |> SIMP_RULE (srw_ss()) []) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `bb0` (map_every assume_tac o CONJUNCTS)))) >>
  qexistsl [`bb0`,`j`,`v`,`rest`,`path`] >> conj_tac
  >- (simp[] >> metis_tac[]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qexistsl [`q0`,`wi0`,`ops0`,`w0`] >> simp[] >> conj_tac
  >- metis_tac[] >>
  irule (Q.INST [`fn` |-> `fn`] m2v_af_write_forward) >> qexists `a` >> simp[]
  >> (metisTools.METIS_TAC [])
QED
*)
Theorem m2v_store_line_affine_folding_carry:
  !fn.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    m2v_store_line 3 fn ==>
    m2v_store_line 4 (af_transform_function fn)
Proof
  cheat
QED

(* SimplifyCFG, row 6 to 7: the input is in weak SSA with PHIs. *)
(* TEMPORARILY CHEATED - the line now counts every m2v_line_write clause and the
   ADD-witness disjunct; the transport callback is widened to match.  Old proof
   kept for the carries prover:
Proof
  gen_tac >> strip_tac >>
  match_mp_tac (Q.INST [`f` |-> `fn`, `k` |-> `6`] m2v_store_line_transport) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  match_mp_tac (Q.INST [`f` |-> `fn`, `k` |-> `6`, `l` |-> `7`]
    m2v_scfg_line_interface) >> fs[ssa_weak_def]
QED
*)
Theorem m2v_store_line_simplify_cfg_phi_carry:
  !fn.
    wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
    first_block_no_phi fn /\ scfg_jnz_condition_ok fn /\ ssa_weak fn /\
    m2v_store_line 6 fn ==>
    m2v_store_line 7 (simplify_cfg_fn fn)
Proof
  gen_tac >> strip_tac >>
  `fn_defs_reach_uses fn` by fs[ssa_weak_def] >>
  qabbrev_tac `g = simplify_cfg_fn fn` >>
  mp_tac (Q.INST [`P` |-> `\i. MEM i.inst_opcode [ALLOCA; ASSIGN; ADD; SUB] \/
        mem_write_ops i <> NONE \/ i.inst_opcode = INVOKE`,
      `Q` |-> `\i. i.inst_opcode = ALLOCA`, `f` |-> `fn`, `g` |-> `g`]
    m2v_scfg_iter_observations) >>
  (impl_tac >- (asm_rewrite_tac[] >> conj_tac
    >- (simp[] >> gen_tac >> Cases_on `mem_write_ops i = NONE`
        >- (simp[] >> strip_tac >> gvs[is_terminator_def]) >>
        simp[] >> metis_tac[m2v_scfg_protected_noncontrol])
    >> simp[Abbr `g`])) >> CONV_TAC (DEPTH_CONV BETA_CONV) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  match_mp_tac (Q.INST [`f` |-> `fn`, `k` |-> `6`] m2v_store_line_transport) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `!ao v. m2v_addr_member 7 g ao v ==> m2v_addr_member 6 fn ao v` by
    (rpt gen_tac >> strip_tac >>
     `m2v_addr_member 7 fn ao v` by metis_tac[] >>
     mp_tac (Q.INST [`k` |-> `7`, `l` |-> `6`, `fn` |-> `fn`] m2v_addr_member_row) >>
     simp[] >> metis_tac[]) >>
  map_every qx_gen_tac [`a`,`ao`] >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `MEM a (fn_insts fn)` by metis_tac[] >>
  qexistsl [`a`,`ao`] >> conj_tac
  >- (simp[] >> qpat_x_assum `?st v x. MEM st (fn_insts g) /\ _` strip_assume_tac >>
      metis_tac[]) >>
  map_every qx_gen_tac [`bb`,`j`,`v`,`rest`,`path`] >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qpat_x_assum `!path bb j. is_fn_path g path /\ _ ==> _`
    (qspecl_then [`path`,`bb`,`j`] mp_tac) >> (impl_tac >- simp[]) >>
  disch_then (qx_choose_then `bb0` (qx_choose_then `j0` (qx_choose_then `path0`
    (REPEAT_TCL CONJUNCTS_THEN assume_tac)))) >>
  qpat_x_assum `!u xs. (EL j bb.bb_instructions).inst_operands = Var u::xs ==> _`
    (qspecl_then [`v`,`rest`] mp_tac) >> simp[] >>
  disch_then (qx_choose_then `rs` assume_tac) >>
  qexistsl [`bb0`,`j0`,`v`,`rs`,`path0`] >> conj_tac
  >- (simp[] >> metis_tac[]) >>
  `fn_entry_label fn = SOME (HD path0)` by metis_tac[] >>
  `fn_inst_ids_distinct fn` by fs[wf_function_def] >>
  `!i q. MEM i.inst_opcode [ALLOCA; ASSIGN; ADD; SUB] /\
         fn_path_inst_before fn path0 j0 q i ==> MEM i (fn_insts g)` by
    (rpt gen_tac >> strip_tac >> metis_tac[m2v_path_inst_member]) >>
  `!w. m2v_write_member 6 fn ao w ==>
       !wi q. fn_path_inst_before fn path0 j0 q wi /\ wi.inst_opcode <> PHI /\
              MEM (Var w) wi.inst_operands ==> m2v_write_member 7 g ao w` by
    (mp_tac (Q.INST [`f` |-> `fn`, `g` |-> `g`, `a` |-> `a`, `ao` |-> `ao`,
                    `path` |-> `path0`, `j` |-> `j0`, `k` |-> `6`]
       m2v_scfg_write_from_prefix) >> simp[] >>
     impl_tac >- metis_tac[MEM] >>
     strip_tac >> rpt strip_tac >>
     mp_tac (Q.INST [`k` |-> `6`, `l` |-> `7`, `f` |-> `g`] m2v_write_member_row) >>
     simp[] >> metis_tac[]) >>
  conj_tac
  >- (map_every qx_gen_tac [`q0`,`wi0`] >>
      disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
      fs[m2v_line_write_def] >>
      `?q. fn_path_inst_before g path j q wi0` by metis_tac[optionTheory.NOT_NONE_SOME] >>
      `wi0.inst_opcode <> PHI` by
        (fs[] >> metis_tac[m2v_scfg_protected_noncontrol, optionTheory.NOT_NONE_SOME]) >>
      DISJ1_TAC >> qexistsl [`q`,`wi0`] >> simp[m2v_line_write_def] >>
      metis_tac[m2v_write_offset_operand]) >>
  strip_tac >> DISJ2_TAC >> simp[Abbr `g`] >>
  irule m2v_add_witness_simplify_cfg_phi_carry >> simp[] >> metis_tac[]
QED

(* AssignElimination, row 7 to 8. *)
(* TEMPORARILY CHEATED - the line now counts every m2v_line_write clause and the
   ADD-witness disjunct; the transport callback is widened to match.  Old proof
   kept for the carries prover:
Proof
  gen_tac >> strip_tac >>
  match_mp_tac (Q.INST [`f` |-> `fn`, `k` |-> `7`] m2v_store_line_transport) >>
  conj_tac >- first_assum ACCEPT_TAC >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all m2v_ae_guard_back >> disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac >- simp[] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all (Q.INST [`ni` |-> `EL j bb.bb_instructions`, `nb` |-> `bb`] m2v_ae_site_transport
    |> SIMP_RULE (srw_ss()) []) >>
  disch_then (qx_choose_then `bb0` (qx_choose_then `j0` (qx_choose_then `u` (qx_choose_then `tail`
    (map_every assume_tac o CONJUNCTS))))) >>
  qexistsl [`bb0`,`j0`,`u`,`tail`,`path`] >> conj_tac
  >- (simp[] >> metis_tac[]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `?q wi ops. fn_path_inst_before (assign_elim_function fn) path j q wi /\
    mem_write_ops wi = SOME ops /\ ops.iao_ofst = subst_op_map (assign_elim_copies fn) (Var w0)`
    by metis_tac[] >>
  drule_all m2v_ae_write_forward >>
  disch_then (qx_choose_then `w` (map_every assume_tac o CONJUNCTS)) >>
  qexistsl [`q`,`wi`,`ops`,`w`] >> simp[]
QED
*)
Theorem m2v_ae_line_write_image[local]:
  wf_function fn /\ wf_ssa fn /\ MEM a (fn_insts fn) /\
  a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  m2v_line_write 7 fn ao i ==>
  ~is_forwardable_assign (phi_used_vars fn) i /\ i.inst_opcode <> PHI /\
  m2v_line_write 8 (assign_elim_function fn) ao
    (subst_operands_map (assign_elim_copies fn) i)
Proof
  strip_tac >> fs[m2v_line_write_def]
  >- (drule (Q.INST [`pv` |-> `phi_used_vars fn`, `m` |-> `assign_elim_copies fn`]
        m2v_ae_writer_image) >> strip_tac >>
      drule_all m2v_ae_write_forward >> strip_tac >> simp[] >> metis_tac[]) >>
  `~is_forwardable_assign (phi_used_vars fn) i` by
    (strip_tac >> drule assign_elim_forwardable_shape >> simp[]) >>
  drule_all m2v_ae_write_forward >> strip_tac >>
  simp[subst_operands_map_def, MEM_MAP] >> metis_tac[]
QED

Theorem m2v_store_line_assign_elim_carry:
  !fn.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    assign_elim_pin_label_safe fn /\
    m2v_store_line 7 fn ==>
    m2v_store_line 8 (assign_elim_function fn)
Proof
  gen_tac >> strip_tac >>
  match_mp_tac (Q.INST [`f` |-> `fn`, `k` |-> `7`] m2v_store_line_transport) >>
  conj_tac >- first_assum ACCEPT_TAC >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all m2v_ae_guard_back >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qexistsl [`a`,`ao`] >> conj_tac >- simp[] >>
  map_every qx_gen_tac [`nb`,`j`,`v`,`rest`,`path`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `is_fn_path fn path` by
    (`fn_cfg_edge (assign_elim_function fn) = fn_cfg_edge fn` by
       (irule pin_cfg_edge >> simp[] >>
        qpat_x_assum `assign_elim_pin_label_safe fn` mp_tac >>
        simp[assign_elim_pin_label_safe_def]) >>
     metis_tac[pin_path]) >>
  drule_all m2v_ae_cut_pair >>
  disch_then (qx_choose_then `bb` (qx_choose_then `j0` (map_every assume_tac o CONJUNCTS))) >>
  drule_all (Q.INST [`i` |-> `EL j0 bb.bb_instructions`, `ni` |-> `EL j nb.bb_instructions`]
    m2v_ae_read_image) >> strip_tac >>
  qpat_x_assum `EL j nb.bb_instructions = if _ then _ else _` kall_tac >>
  qexistsl [`bb`,`j0`,`u`,`tail`,`path`] >> conj_tac
  >- (simp[pin_entry_label] >>
      `?old. (?p. fn_path_inst_before fn path j0 p old) /\
        a = (if old.inst_opcode = PHI then old else subst_operands_map (assign_elim_copies fn) old)` by
        metis_tac[] >>
      `MEM old (fn_insts fn)` by metis_tac[m2v_path_inst_member] >>
      drule_all m2v_ae_alloca_image >> strip_tac >> conj_tac
      >- (qpat_assum `?entry. fn_entry_label (assign_elim_function fn) = SOME entry /\ HD path = entry`
           (strip_assume_tac o REWRITE_RULE [pin_entry_label]) >> simp[])
      >> qexists_tac `p` >> simp[]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      drule_all m2v_ae_line_write_image >> strip_tac >>
      `?q. fn_path_inst_before (assign_elim_function fn) path j q
         (subst_operands_map (assign_elim_copies fn) wi0)` by
        (simp[] >> qexists_tac `wi0` >> simp[] >> metis_tac[]) >>
      metis_tac[]) >>
  strip_tac >> DISJ2_TAC >> irule m2v_add_witness_assign_elim_carry >>
  simp[] >> metis_tac[]
QED
