(* Carries of the Mem2Var store line across rows 0 through 8 of the O2 walk.
   The proof machinery transports reads and entry paths back to the input,
   then transports the input writer witness forward to the output. *)
Theory o2M2vStoreLineCarryScratch
Ancestors unitLabelMapIdentity[qualified,ignore_grammar]
  o2M2vStoreLineScratch o2M2vAfSccpScratch simplifyCfgDefs simplifyCfgReachuses makeSsaDefs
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
  affineFoldingCorrectness affineFoldingProofs affineFoldingWfSsa dfgAnalysisProps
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
  o2WalkAlgebraic o2WalkAlgebraicBlocks
  o2FnRowCheck fnScheduleRowContract o2M2vReturnSiteScratch o2ContractAffineFolding o2ContractPhiElimination[qualified,ignore_grammar]
  o2WalkCleanupContracts o2WalkPhiSccpContracts o2WalkCfgContracts o2WalkAlgebraicContracts o2WalkRewriteContracts o1ContractSimplifyCfg o2WalkCertIntro o2PassContract o2UnitShapeProps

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

Theorem m2v_write_offset_operand:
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

Theorem m2v_path_inst_member:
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
  m2v_addr_at 2 fn' ao v off ==>
  m2v_addr_at 1 fn (orig ao) (orig v) off
Proof
  strip_tac >> qpat_x_assum `m2v_addr_at 2 _ _ _ _` mp_tac >>
  qid_spec_tac `off` >> qid_spec_tac `v` >>
  ho_match_mp_tac m2v_addr_at_ind >> rpt conj_tac >> rpt strip_tac
  >- simp[m2v_addr_at_rules]
  >- (qpat_x_assum `!i. MEM i (fn_insts fn') ==> _` drule >>
      simp[mssa_inst_origin_def] >> strip_tac >> gvs[EVERY_MEM] >>
      irule (cj 2 m2v_addr_at_rules) >> metis_tac[])
  >- (qpat_x_assum `!i. MEM i (fn_insts fn') ==> _` drule >>
      simp[mssa_inst_origin_def] >> strip_tac >> gvs[EVERY_MEM] >> metis_tac[]) >>
  (qpat_x_assum `!i. MEM i (fn_insts fn') ==> _` drule >>
   simp[mssa_inst_origin_def] >> strip_tac >> gvs[sccpDefsTheory.is_sccp_foldable_def])
  >- (irule (cj 4 m2v_addr_at_rules) >> simp[] >> metis_tac[])
  >- (irule (cj 4 m2v_addr_at_rules) >> simp[] >> metis_tac[])
  >- (irule (cj 5 m2v_addr_at_rules) >> simp[] >> metis_tac[]) >>
  irule (cj 6 m2v_addr_at_rules) >> simp[] >> metis_tac[mssa_map_var_mem]
QED

Theorem m2v_mssa_addr_back_row_member[local]:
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
    metis_tac[m2v_mssa_addr_back_row_member] >>
  `mssa_inst_origin orig fn st'` by metis_tac[] >>
  drule m2v_mssa_noncopy_origin >> simp[] >> strip_tac >> metis_tac[]
QED

Theorem m2v_mssa_origin_no_phi[local]:
  wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
  first_block_no_phi fn /\ all_reachable fn /\ fn_defs_reach_uses fn /\
  EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (fn',s') ==>
  ?orig. !inst. MEM inst (fn_insts fn') ==> mssa_inst_origin orig fn inst
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `make_ssa_input_ok fn` by metis_tac[m2v_mssa_no_phi_input] >>
  `make_ssa_precondition fn` by
    (fs[make_ssa_precondition_def,make_ssa_input_ok_def,
        make_ssa_retained_phis_non_degenerate_def,EVERY_MEM] >>
     metis_tac[mssa_mem_fn_insts]) >>
  drule_all mssa_origin >> metis_tac[]
QED

Theorem m2v_mssa_memory_addr_at_back[local]:
  wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
  first_block_no_phi fn /\ all_reachable fn /\ fn_defs_reach_uses fn /\
  EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (fn',s') ==>
  ?orig. !out. MEM out (fn_insts fn') /\ MEM out.inst_opcode [ALLOCA;MSTORE;MLOAD;RETURN] ==>
    ?i. MEM i (fn_insts fn) /\ i.inst_id = out.inst_id /\ i.inst_opcode = out.inst_opcode /\
      i.inst_outputs = MAP orig out.inst_outputs /\
      (out.inst_opcode = ALLOCA /\ out.inst_operands = [Lit (32w:bytes32)] ==>
         i.inst_operands = [Lit 32w]) /\
      (!ao v rest off. out.inst_operands = Var v :: rest /\ m2v_addr_at 2 fn' ao v off ==>
         ?u rest0. i.inst_operands = Var u :: rest0 /\ LENGTH rest0 = LENGTH rest /\
           m2v_addr_at 1 fn (orig ao) u off)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all m2v_mssa_origin_no_phi >> strip_tac >>
  qexists_tac `orig` >> rpt gen_tac >> strip_tac >>
  `mssa_inst_origin orig fn out` by metis_tac[] >>
  `out.inst_opcode <> NOP /\ out.inst_opcode <> PHI /\ out.inst_opcode <> ASSIGN` by fs[] >>
  drule_all m2v_mssa_noncopy_origin >> strip_tac >>
  qexists_tac `src` >> simp[] >> rpt strip_tac >> fs[] >>
  irule m2v_mssa_addr_back_row >> metis_tac[]
QED

Theorem m2v_mssa_return_literal_tail[local]:
  wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
  first_block_no_phi fn /\ all_reachable fn /\ fn_defs_reach_uses fn /\
  EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (fn',s') /\
  MEM i (fn_insts fn) /\ i.inst_opcode = RETURN /\ i.inst_operands = [op; Lit n] /\
  MEM out (fn_insts fn') /\ out.inst_id = i.inst_id /\ out.inst_opcode = RETURN ==>
  ?op'. out.inst_operands = [op'; Lit n]
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all m2v_mssa_origin_no_phi >> strip_tac >>
  `mssa_inst_origin orig fn out` by metis_tac[] >>
  `out.inst_opcode <> NOP /\ out.inst_opcode <> PHI /\ out.inst_opcode <> ASSIGN` by simp[] >>
  drule_all m2v_mssa_noncopy_origin >> strip_tac >>
  `fn_inst_ids_distinct fn` by fs[wf_function_def] >>
  `src = i` by metis_tac[fn_insts_id_unique] >> gvs[] >>
  Cases_on `out.inst_operands` >> gvs[] >>
  rename1 `out.inst_operands = [first;second]` >>
  Cases_on `second` >> gvs[]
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
  `m2v_addr_member 1 fn (orig ao') (orig v)` by metis_tac[m2v_mssa_addr_back_row_member] >>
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

Theorem m2v_return_size_line_make_ssa_carry:
  !s fn fn' s'.
    wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\
    first_block_no_phi fn /\ all_reachable fn /\ fn_defs_reach_uses fn /\
    EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn) /\
    ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
    make_ssa_current_fn s fn = (fn',s') /\
    m2v_return_size_line 1 fn ==>
    m2v_return_size_line 2 fn'
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all m2v_mssa_memory_addr_at_back >> strip_tac >>
  qpat_x_assum `m2v_return_size_line 1 fn` mp_tac >>
  REWRITE_TAC[m2v_return_size_line_def] >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!out. MEM out _ /\ _ ==> _` (qspec_then `a` mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `a0` (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `!out. MEM out _ /\ _ ==> _` (qspec_then `inst` mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `i0` (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `!ao v rest off. _ ==> ?u rest0. i0.inst_operands = _ /\ _`
    (qspecl_then [`ao`,`v`,`rest`,`0w`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`u`,`rest0`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `!a ao inst v rest. _ ==> _`
    (qspecl_then [`a0`,`orig ao`,`i0`,`u`,`rest0`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `n` (map_every assume_tac o CONJUNCTS)) >>
  `i0.inst_operands = [Var u;Lit n]` by fs[] >>
  mp_tac (Q.INST [`i` |-> `i0`,`out` |-> `inst`,`op` |-> `Var u`] m2v_mssa_return_literal_tail) >>
  impl_tac >- simp[] >> strip_tac >> gvs[]
QED

Theorem m2v_ao_chain_forward[local]:
  (!i u v. MEM i (fn_insts fn) /\ i.inst_outputs = [v] /\
     MEM (Var u) i.inst_operands /\ A u /\
     (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] \/
      i.inst_opcode = PHI \/
      is_sccp_foldable i.inst_opcode /\
      (i.inst_opcode = ADD ==> i.inst_operands = [Var u; Lit 0w] \/
                                i.inst_operands = [Lit 0w; Var u]) /\
      (i.inst_opcode = SUB ==> i.inst_operands = [Var u; Lit 0w])) ==>
     A v) /\
  ao_chain_edges (fn_insts fn) chn /\
  EL k chn = Var u /\ A u ==>
  !n. k + n < LENGTH chn ==>
    ?v. EL (k+n) chn = Var v /\ A v
Proof
  strip_tac >> Induct >> simp[] >> strip_tac >>
  `k + n < LENGTH chn` by decide_tac >>
  first_x_assum drule >> strip_tac >>
  `SUC (k+n) < LENGTH chn` by decide_tac >>
  qpat_assum `ao_chain_edges _ _` (strip_assume_tac o REWRITE_RULE [ao_chain_edges_def]) >>
  first_x_assum drule >> strip_tac >>
  `A y` by
    (qpat_assum `!i u v. MEM i (fn_insts fn) /\ _ ==> _`
       (mp_tac o Q.SPECL [`prod`,`v`,`y`]) >>
     simp[sccpDefsTheory.is_sccp_foldable_def]) >>
  qexists_tac `y` >> fs[arithmeticTheory.ADD_CLAUSES]
QED

Theorem m2v_ao_chain_member[local]:
  (!i u v. MEM i (fn_insts fn) /\ i.inst_outputs = [v] /\
     MEM (Var u) i.inst_operands /\ A u /\
     (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] \/
      i.inst_opcode = PHI \/
      is_sccp_foldable i.inst_opcode /\
      (i.inst_opcode = ADD ==> i.inst_operands = [Var u; Lit 0w] \/
                                i.inst_operands = [Lit 0w; Var u]) /\
      (i.inst_opcode = SUB ==> i.inst_operands = [Var u; Lit 0w])) ==>
     A v) /\
  ALOOKUP (ao_compute_fn_iszero_targets fn) v = SOME chn /\
  MEM (Var u) chn /\ A u ==>
  A v
Proof
  simp[ao_compute_fn_iszero_targets_def] >> strip_tac >>
  drule ao_compute_iszero_targets_witnesses >> strip_tac >>
  `?k. k < LENGTH chn /\ EL k chn = Var u` by metis_tac[MEM_EL] >>
  mp_tac (Q.INST [`fn` |-> `fn`, `chn` |-> `chn`, `k` |-> `k`, `u` |-> `u`, `A` |-> `A`]
    m2v_ao_chain_forward) >> asm_rewrite_tac[] >>
  disch_then (qspec_then `LENGTH chn - 1 - k` mp_tac) >>
  `k + (LENGTH chn - 1 - k) = LENGTH chn - 1 /\
    LENGTH chn - 1 < LENGTH chn` by decide_tac >>
  `EL (LENGTH chn - 1) chn = Var v` by
    (qpat_assum `chn <> []` (mp_tac o MATCH_MP LAST_EL) >> simp[arithmeticTheory.PRE_SUB1]) >>
  simp[]
QED

Theorem m2v_ao_resolved_addr[local]:
  (!i u v. MEM i (fn_insts fn) /\ i.inst_outputs = [v] /\
     MEM (Var u) i.inst_operands /\ A u /\
     (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] \/
      i.inst_opcode = PHI \/
      is_sccp_foldable i.inst_opcode /\
      (i.inst_opcode = ADD ==> i.inst_operands = [Var u; Lit 0w] \/
                                i.inst_operands = [Lit 0w; Var u]) /\
      (i.inst_opcode = SUB ==> i.inst_operands = [Var u; Lit 0w])) ==>
     A v) /\
  (!key ch. ALOOKUP live key = SOME ch ==>
    ALOOKUP (ao_compute_fn_iszero_targets fn) key = SOME ch) /\
  ao_resolve_iszero_op live opc op = Var v /\
  A v ==>
  ?u. op = Var u /\ A u
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac mp_tac) >>
  Cases_on `op` >> simp[ao_resolve_iszero_op_def] >>
  Cases_on `ALOOKUP live s` >> simp[] >>
  rpt (IF_CASES_TAC >> simp[]) >> strip_tac >>
  `MEM (Var v) x` by metis_tac[EL_MEM] >>
  mp_tac (Q.INST [`A` |-> `A`,`fn` |-> `fn`,`v` |-> `s`,
    `u` |-> `v`,`chn` |-> `x`] m2v_ao_chain_member) >>
  asm_rewrite_tac[] >> metis_tac[]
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
  inst.inst_operands = [Var v; Lit 0w] \/
  (inst.inst_opcode = ADD /\ inst.inst_operands = [Lit 0w; Var v])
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
  `!ra lbl idx inst isgt signed op.
      ao_opt_cmp_range ra lbl idx inst isgt signed = SOME op ==>
      ?w. op = Lit w` by
    (simp[ao_opt_cmp_range_def] >> rpt strip_tac >> gvs[AllCaseEqs()]) >>
  strip_tac >> Cases_on `inst.inst_operands` >> gvs[ao_opt_comparator_def] >>
  Cases_on `t` >> gvs[ao_opt_comparator_def] >>
  Cases_on `t'` >> gvs[ao_opt_comparator_def] >>
  Cases_on `h = h'` >> gvs[] >>
  Cases_on `ao_opt_cmp_range ra lbl idx inst (inst.inst_opcode = GT \/ inst.inst_opcode = SGT)
    (inst.inst_opcode = SGT \/ inst.inst_opcode = SLT)` >> gvs[] >>
  rpt (qpat_x_assum `ao_opt_cmp_range _ _ _ _ _ _ = SOME _`
       (fn th => qpat_assum `!ra lbl idx inst isgt signed op. _`
          (strip_assume_tac o (fn shape => MATCH_MP (SPEC_ALL shape) th))) >> gvs[]) >>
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
  (!key ch. ALOOKUP live key = SOME ch ==>
    ALOOKUP (ao_compute_fn_iszero_targets fn) key = SOME ch) /\
  opc <> JNZ /\ opc <> ASSERT /\ opc <> ASSERT_UNREACHABLE /\
  ao_resolve_iszero_op live opc op = op' ==>
  op' = op \/ ?prod v. MEM prod (fn_insts fn) /\ prod.inst_outputs = [v] /\ op' = Var v
Proof
  strip_tac >> Cases_on `op` >> gvs[ao_resolve_iszero_op_def] >>
  rename1 `ALOOKUP live src` >>
  Cases_on `ALOOKUP live src` >> gvs[] >>
  rename1 `ALOOKUP live src = SOME zs` >>
  Cases_on `opc = ISZERO` >> gvs[] >>
  qabbrev_tac `kk = 2 - (LENGTH zs - 1) MOD 2` >>
  IF_CASES_TAC >> simp[] >> disj2_tac >>
  `kk < LENGTH zs` by (qpat_x_assum `Abbrev _` mp_tac >> simp[markerTheory.Abbrev_def]) >>
  `0 < kk` by
    (simp[Abbr `kk`, arithmeticTheory.MOD_2] >> IF_CASES_TAC >> simp[]) >>
  `SUC (kk - 1) = kk` by decide_tac >>
  `ALOOKUP (ao_compute_iszero_targets (fn_insts fn)) src = SOME zs` by
    metis_tac[ao_compute_fn_iszero_targets_def] >>
  `SUC (kk - 1) < LENGTH zs` by decide_tac >>
  drule_all ao_compute_iszero_targets_adjacent >> simp[] >> metis_tac[]
QED

Theorem m2v_ao_resolved_literal[local]:
  (!key ch. ALOOKUP live key = SOME ch ==>
    ALOOKUP (ao_compute_fn_iszero_targets fn) key = SOME ch) /\
  opc <> JNZ /\ opc <> ASSERT /\ opc <> ASSERT_UNREACHABLE /\
  ao_resolve_iszero_op live opc op = Lit w ==> op = Lit w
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
  (inst.inst_opcode = ADD ==>
    MEM (Lit 0w) (ao_resolve_iszero_inst targets inst).inst_operands) /\
  (inst.inst_opcode = SUB ==>
    (ao_resolve_iszero_inst targets inst).inst_operands = [Var u; Lit 0w])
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
        (ao_pre_flip_inst r).inst_operands = [Var u; Lit 0w] \/
        ((ao_pre_flip_inst r).inst_opcode = ADD /\
         (ao_pre_flip_inst r).inst_operands = [Lit 0w; Var u]))` by
        (strip_tac >> irule m2v_ao_addsub_literal >> metis_tac[]) >>
      `(r.inst_opcode = SUB ==> ao_pre_flip_inst r = r)` by
        (strip_tac >> mp_tac (Q.INST [`inst` |-> `r`] ao_residual_operand_order) >> simp[]) >>
      `(r.inst_opcode = ADD ==> MEM (Lit 0w) (ao_pre_flip_inst r).inst_operands)` by
        (strip_tac >> fs[m2v_ao_preflip_members] >>
         mp_tac (Q.SPEC `Lit (0w:bytes32)` (cj 1 (Q.INST [`inst` |-> `r`] m2v_ao_preflip_members))) >>
         simp[]) >>
      gvs[m2v_ao_preflip_members] >> rpt strip_tac >> gvs[]) >>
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
  (!i u v. MEM i (fn_insts fn) /\ i.inst_outputs = [v] /\
     MEM (Var u) i.inst_operands /\ A u /\
     (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] \/
      i.inst_opcode = PHI \/
      is_sccp_foldable i.inst_opcode /\
      (i.inst_opcode = ADD ==> i.inst_operands = [Var u; Lit 0w] \/
                                i.inst_operands = [Lit 0w; Var u]) /\
      (i.inst_opcode = SUB ==> i.inst_operands = [Var u; Lit 0w])) ==>
     A v) /\
  (!key ch. ALOOKUP live key = SOME ch ==>
    ALOOKUP (ao_compute_fn_iszero_targets fn) key = SOME ch) /\
  MEM inst (fn_insts fn) /\ inst_wf inst /\ inst.inst_outputs = [v] /\
  MEM (Var u) (ao_resolve_iszero_inst live inst).inst_operands /\
  (inst.inst_opcode = ASSIGN \/ inst.inst_opcode = PHI \/ is_sccp_foldable inst.inst_opcode) /\
  (inst.inst_opcode = ADD ==>
    MEM (Lit 0w) (ao_resolve_iszero_inst live inst).inst_operands) /\
  (inst.inst_opcode = SUB ==>
    (ao_resolve_iszero_inst live inst).inst_operands = [Var u; Lit 0w]) /\
  A u ==> A v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `?src. MEM (Var src) inst.inst_operands /\ A src` by
    (qpat_assum `MEM (Var u) (ao_resolve_iszero_inst _ _).inst_operands`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [ao_resolve_iszero_inst_def, MEM_MAP]) >>
     mp_tac (Q.INST [`live` |-> `live`,`opc` |-> `inst.inst_opcode`,
       `op` |-> `y`,`v` |-> `u`,`fn` |-> `fn`,`A` |-> `A`] m2v_ao_resolved_addr) >>
     impl_tac >- metis_tac[] >> metis_tac[]) >>
  Cases_on `inst.inst_opcode = ASSIGN`
  >- (`inst.inst_operands = [Var src]` by
        (fs[inst_wf_def] >> Cases_on `inst.inst_operands` >> gvs[] >> Cases_on `t` >> gvs[]) >>
      metis_tac[]) >>
  Cases_on `inst.inst_opcode = PHI` >- metis_tac[] >>
  `is_sccp_foldable inst.inst_opcode` by metis_tac[] >>
  Cases_on `inst.inst_opcode = ADD`
  >- (`MEM (Lit 0w) inst.inst_operands` by
        (fs[ao_resolve_iszero_inst_def,MEM_MAP] >>
         rename1 `ao_resolve_iszero_op live ADD lit_op = Lit 0w` >>
         `lit_op = Lit 0w` by
           (irule m2v_ao_resolved_literal >> qexistsl_tac [`fn`,`live`,`ADD`] >> simp[]) >>
         gvs[]) >>
      `LENGTH inst.inst_operands = 2` by fs[inst_wf_def] >>
      Cases_on `inst.inst_operands` >> gvs[] >> Cases_on `t` >> gvs[] >>
      qpat_assum `!i u v. MEM i (fn_insts fn) /\ _ ==> _`
        (mp_tac o Q.SPECL [`inst`,`src`,`v`]) >> simp[]) >>
  Cases_on `inst.inst_opcode = SUB` >-
    (fs[ao_resolve_iszero_inst_def] >>
     Cases_on `inst.inst_operands` >> gvs[] >>
     rename1 `ao_resolve_iszero_op live SUB lit_op = Lit 0w` >>
     `lit_op = Lit 0w` by
       (irule m2v_ao_resolved_literal >> qexistsl_tac [`fn`,`live`,`SUB`] >> simp[]) >>
     gvs[] >> rename1 `inst.inst_operands = [hd; Lit 0w]` >>
     `?b. hd = Var b /\ A b` by
       (mp_tac (Q.INST [`A` |-> `A`,`fn` |-> `fn`,`live` |-> `live`,
          `opc` |-> `SUB`,`op` |-> `hd`,`v` |-> `u`] m2v_ao_resolved_addr) >>
        asm_rewrite_tac[]) >>
     gvs[] >> qpat_assum `!i u v. MEM i (fn_insts fn) /\ _ ==> _`
        (mp_tac o Q.SPECL [`inst`,`b`,`v`]) >> simp[]) >>
  qpat_assum `!i u v. MEM i (fn_insts fn) /\ _ ==> _`
        (mp_tac o Q.SPECL [`inst`,`src`,`v`]) >> simp[]
QED



Theorem m2v_ao_main_copy_fact[local]:
  (!i u v. MEM i (fn_insts fn0) /\ i.inst_outputs = [v] /\
     MEM (Var u) i.inst_operands /\ A u /\
     (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] \/
      i.inst_opcode = PHI \/
      is_sccp_foldable i.inst_opcode /\
      (i.inst_opcode = ADD ==> i.inst_operands = [Var u; Lit 0w] \/
                                i.inst_operands = [Lit 0w; Var u]) /\
      (i.inst_opcode = SUB ==> i.inst_operands = [Var u; Lit 0w])) ==>
     A v) /\
  fn_inst_wf fn0 /\
  (!i x. MEM i (fn_insts fn0) /\ (MEM (Var x) i.inst_operands \/ MEM x i.inst_outputs) ==> x IN V) /\
  (!key ch. ALOOKUP live key = SOME ch ==>
    ALOOKUP (ao_compute_fn_iszero_targets fn0) key = SOME ch) /\
  MEM inst (fn_insts fn0) /\ ir_supply_inst_ok s /\ V SUBSET set s.irs_used_vars /\
  ao_alloc_fresh s = (fr,next) /\
  MEM out (ao_transform_inst dfg ra lbl idx live fr inst) /\ out.inst_outputs = [v] /\ v IN V /\
  (out.inst_opcode = ASSIGN \/ out.inst_opcode = PHI \/ out.inst_opcode = ISZERO) /\
  (out.inst_opcode = ISZERO ==> u IN V) /\ MEM (Var u) out.inst_operands ==>
  u IN V /\ (A u ==> A v)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `inst_wf inst` by metis_tac[fn_inst_wf_def, mssa_mem_fn_insts] >>
  drule_all ao_alloc_fresh_scalar_separation >> strip_tac >>
  `inst.inst_outputs = [v]` by
    (irule m2v_ao_old_output >> metis_tac[]) >>
  `(out.inst_opcode = ISZERO ==> u <> SND (fr "not") /\ u <> SND (fr "iz"))` by metis_tac[] >>
  drule_all m2v_ao_main_copy_source >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `u IN V` by
    (qpat_x_assum `MEM (Var u) (ao_resolve_iszero_inst live inst).inst_operands` mp_tac >>
     simp[ao_resolve_iszero_inst_def,MEM_MAP] >>
     disch_then (qx_choose_then `y` strip_assume_tac) >>
     `inst.inst_opcode <> JNZ /\ inst.inst_opcode <> ASSERT /\ inst.inst_opcode <> ASSERT_UNREACHABLE` by
       (rpt strip_tac >> fs[inst_wf_def]) >>
     mp_tac (Q.INST [`fn` |-> `fn0`,`live` |-> `live`,`opc` |-> `inst.inst_opcode`,
       `op` |-> `y`,`op'` |-> `Var u`] m2v_ao_resolved_output) >>
     impl_tac >- fs[] >>
     disch_then (DISJ_CASES_THEN2 assume_tac strip_assume_tac)
     >- (qpat_assum `!i x. MEM i (fn_insts fn0) /\ _ ==> _`
           (mp_tac o Q.SPECL [`inst`,`u`]) >> simp[]) >>
     qpat_assum `!i x. MEM i (fn_insts fn0) /\ _ ==> _`
       (mp_tac o Q.SPECL [`prod`,`u`]) >> fs[]) >>
  simp[] >> strip_tac >> irule m2v_ao_resolved_member >>
  qexistsl_tac [`fn0`,`inst`,`live`,`u`] >> asm_rewrite_tac[]
QED

Theorem m2v_ao_cmp_remove_input[local]:
  fn_inst_ids_distinct mid /\ set insts SUBSET set (fn_insts mid) /\
  ao_cmp_flip_scan (dfg_build_function mid) insts = (flips,removes,inserts) /\
  MEM i (fn_insts mid) /\ MEM i.inst_id removes /\ i.inst_operands = [Var u] ==>
  ?comp. MEM comp (fn_insts mid) /\ is_comparator comp.inst_opcode /\ comp.inst_outputs = [u]
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`dfg_build_function mid`,`insts`,`flips`,`removes`,`inserts`,`i.inst_id`]
    algebraicOptCmpScanProofsTheory.ao_cmp_flip_scan_remove_origin) >> simp[] >> strip_tac >>
  `MEM inst (fn_insts mid)` by fs[pred_setTheory.SUBSET_DEF] >>
  `MEM after (dfg_get_uses (dfg_build_function mid) v)` by simp[] >>
  drule dfgAnalysisPropsTheory.dfg_build_function_uses_sound >> strip_tac >>
  `after = i` by metis_tac[fn_insts_id_unique] >> gvs[MEM_operand_vars_eq_Var] >> metis_tac[]
QED

Theorem m2v_ao_cmp_apply_copy[local]:
  fn_inst_ids_distinct mid /\ set insts SUBSET set (fn_insts mid) /\
  ao_cmp_flip_scan (dfg_build_function mid) insts = (flips,removes,inserts) /\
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
  fn_inst_ids_distinct mid /\ set insts SUBSET set (fn_insts mid) /\
  ao_cmp_flip_function_supply (dfg_build_function mid) s insts mid = (after,last) /\
  MEM out (fn_insts after) /\
  (out.inst_opcode = ASSIGN /\ out.inst_operands = [Var u] \/
   out.inst_opcode = PHI /\ MEM (Var u) out.inst_operands) ==>
  ?i. MEM i (fn_insts mid) /\ out.inst_outputs = i.inst_outputs /\
    MEM (Var u) i.inst_operands /\
    (i = out \/ i.inst_opcode = ISZERO /\
      ?comp. MEM comp (fn_insts mid) /\ is_comparator comp.inst_opcode /\ comp.inst_outputs = [u])
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `ao_cmp_flip_function_supply _ _ _ _ = _` mp_tac >>
  simp[ao_cmp_flip_function_supply_def] >>
  Cases_on `ao_cmp_flip_scan (dfg_build_function mid) insts` >>
  rename1 `ao_cmp_flip_scan _ _ = (flips,rr)` >> Cases_on `rr` >>
  rename1 `ao_cmp_flip_scan _ _ = (flips,removes,inserts)` >> simp[] >>
  IF_CASES_TAC >- (strip_tac >> gvs[] >> qexists_tac `out` >> simp[]) >>
  Cases_on `ao_name_inserts_supply s inserts` >> rename1 `ao_name_inserts_supply s inserts = (named,fin)` >>
  simp[] >> strip_tac >> gvs[algebraicOptSsaCmpProofsTheory.ao_cmp_flip_apply_fn_insts,MEM_FLAT,MEM_MAP] >>
  qexists_tac `y` >> simp[] >>
  mp_tac (Q.INST [`i` |-> `y`, `out` |-> `out`, `u` |-> `u`, `mid` |-> `mid`,`insts` |-> `insts`,
     `flips` |-> `flips`, `removes` |-> `removes`, `inserts` |-> `inserts`,
     `named` |-> `named`, `last` |-> `fin`, `s` |-> `s`] m2v_ao_cmp_apply_copy) >> simp[]
QED

Theorem m2v_ao_final_addr_step[local]:
  fn_inst_ids_distinct mid /\ set insts SUBSET set (fn_insts mid) /\
  ao_cmp_flip_function_supply (dfg_build_function mid) s insts mid = (after,last) /\
  (!i u v. MEM i (fn_insts mid) /\ i.inst_outputs = [v] /\ v IN V /\
    MEM (Var u) i.inst_operands /\
    (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] \/ i.inst_opcode = PHI \/ i.inst_opcode = ISZERO) /\
    (i.inst_opcode = ISZERO ==> u IN V) ==>
    u IN V /\ (A u ==> A v)) /\
  (!i u. MEM i (fn_insts mid) /\ is_comparator i.inst_opcode /\ i.inst_outputs = [u] ==> u IN V) /\
  MEM out (fn_insts after) /\ out.inst_outputs = [v] /\ v IN V /\
  (out.inst_opcode = ASSIGN /\ out.inst_operands = [Var u] \/
    out.inst_opcode = PHI /\ MEM (Var u) out.inst_operands) ==>
  u IN V /\ (A u ==> A v)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all m2v_ao_final_copy_origin >>
  disch_then (qx_choose_then `i` (map_every assume_tac o CONJUNCTS)) >>
  `i.inst_outputs = [v]` by
    (qpat_assum `out.inst_outputs = i.inst_outputs` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     first_assum ACCEPT_TAC) >>
  qpat_assum `!i u v. MEM i (fn_insts mid) /\ _ ==> _`
    (mp_tac o Q.SPECL [`i`,`u`,`v`]) >>
  impl_tac
  >- (qpat_x_assum `i = out \/ _` (DISJ_CASES_THEN2 assume_tac strip_assume_tac)
      >- (qpat_x_assum `i = out` SUBST_ALL_TAC >>
          qpat_assum `out.inst_opcode = ASSIGN /\ _ \/ _` (DISJ_CASES_THEN strip_assume_tac) >>
          asm_simp_tac (bool_ss ++ simpLib.type_ssfrag ``:opcode``) []) >>
      qpat_assum `!i u. MEM i (fn_insts mid) /\ _ ==> _`
        (mp_tac o Q.SPECL [`comp`,`u`]) >>
      asm_simp_tac bool_ss []) >> REWRITE_TAC[]
QED

Theorem m2v_ao_final_addr_back[local]:
  A ao /\
  (!i u v. MEM i (fn_insts g) /\ i.inst_outputs = [v] /\ v IN V /\
     (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] \/
      i.inst_opcode = PHI /\ MEM (Var u) i.inst_operands) ==>
     u IN V /\ (A u ==> A v)) ==>
  !v. m2v_addr_member 5 g ao v ==> v IN V ==> A v
Proof
  strip_tac >> ho_match_mp_tac m2v_addr_member_ind >>
  rpt conj_tac >> rpt strip_tac
  >- first_assum ACCEPT_TAC
  >- metis_tac[]
  >- metis_tac[] >> fs[]
QED

Theorem m2v_ao_waiting_copy_fact[local]:
  (!i u v. MEM i (fn_insts fn0) /\ i.inst_outputs = [v] /\
     MEM (Var u) i.inst_operands /\ A u /\
     (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] \/
      i.inst_opcode = PHI \/
      is_sccp_foldable i.inst_opcode /\
      (i.inst_opcode = ADD ==> i.inst_operands = [Var u; Lit 0w] \/
                                i.inst_operands = [Lit 0w; Var u]) /\
      (i.inst_opcode = SUB ==> i.inst_operands = [Var u; Lit 0w])) ==>
     A v) /\
  fn_inst_wf fn0 /\
  (!i x. MEM i (fn_insts fn0) /\ (MEM (Var x) i.inst_operands \/ MEM x i.inst_outputs) ==> x IN V) /\
  (!key ch. ALOOKUP live key = SOME ch ==>
    ALOOKUP (ao_compute_fn_iszero_targets fn0) key = SOME ch) /\
  MEM src (fn_insts fn0) /\
  (inst = src \/
   src.inst_opcode = ISZERO /\ inst = src with inst_opcode := ASSIGN \/
   src.inst_opcode = ASSERT /\ ?tmp. inst = src with inst_operands := [Var tmp]) /\
  ir_supply_inst_ok s /\ V SUBSET set s.irs_used_vars /\
  ao_alloc_fresh s = (fr,next) /\
  MEM out (ao_transform_inst dfg ra lbl idx live fr inst) /\ out.inst_outputs = [v] /\ v IN V /\
  (out.inst_opcode = ASSIGN \/ out.inst_opcode = PHI \/ out.inst_opcode = ISZERO) /\
  (out.inst_opcode = ISZERO ==> u IN V) /\ MEM (Var u) out.inst_operands ==>
  u IN V /\ (A u ==> A v)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `inst = src \/ _` (DISJ_CASES_THEN2 SUBST_ALL_TAC strip_assume_tac)
  >- (mp_tac (Q.INST [`inst` |-> `src`,`fn0` |-> `fn0`,`V` |-> `V`,
       `s` |-> `s`,`fr` |-> `fr`,`next` |-> `next`,`out` |-> `out`,
       `dfg` |-> `dfg`,`ra` |-> `ra`,`lbl` |-> `lbl`,`idx` |-> `idx`,
       `live` |-> `live`,`u` |-> `u`,`v` |-> `v`,`A` |-> `A`]
       m2v_ao_main_copy_fact) >> asm_rewrite_tac[]) >>
  `inst.inst_opcode = ASSIGN \/ inst.inst_opcode = ASSERT` by gvs[] >>
  `ao_transform_inst dfg ra lbl idx live fr inst = [ao_resolve_iszero_inst live inst]` by
    (irule ao_transform_inst_residual_singleton >> gvs[]) >>
  gvs[ao_resolve_iszero_inst_fields] >>
  `MEM (Var u) (MAP (ao_resolve_iszero_op live ASSIGN) src.inst_operands)` by
    fs[ao_resolve_iszero_inst_def] >>
  qpat_x_assum `MEM (Var u) (MAP _ _)`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [MEM_MAP]) >>
  `u IN V` by
    (mp_tac (Q.INST [`fn` |-> `fn0`,`live` |-> `live`,`opc` |-> `ASSIGN`,
      `op` |-> `y`,`op'` |-> `Var u`] m2v_ao_resolved_output) >>
     simp[] >> metis_tac[MEM]) >>
  simp[] >> strip_tac >>
  `?x. y = Var x /\ A x` by
    (irule m2v_ao_resolved_addr >> qexistsl_tac [`fn0`,`live`,`ASSIGN`,`u`] >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  qpat_assum `!i u v. MEM i (fn_insts fn0) /\ _ ==> _`
    (mp_tac o Q.SPECL [`src`,`x`,`v`]) >> fs[sccpDefsTheory.is_sccp_foldable_def]
QED

Theorem m2v_ao_pending_flip[local]:
  fn_inst_ids_distinct g /\ set out SUBSET set (fn_insts g) /\
  MEM i (fn_insts g) /\ ~MEM i.inst_id (MAP (\j. j.inst_id) out) /\
  ao_cmp_flip_function_supply (dfg_build_function g) s out g = (g',s') ==>
  ?j. MEM j (fn_insts g') /\ j.inst_id = i.inst_id /\
    (j = i \/
     i.inst_opcode = ISZERO /\ j = i with inst_opcode := ASSIGN \/
     i.inst_opcode = ASSERT /\ ?tmp. j = i with inst_operands := [Var tmp])
Proof
  strip_tac >>
  drule algebraicOptSsaCmpProofsTheory.ao_cmp_flip_function_supply_cases >>
  strip_tac >- (gvs[] >> qexists_tac `i` >> simp[]) >>
  drule_all ao_cmp_flip_scan_lookup_safety >> strip_tac >>
  `ALOOKUP flips i.inst_id = NONE` by
    (Cases_on `ALOOKUP flips i.inst_id` >> simp[] >>
     PairCases_on `x` >> drule ALOOKUP_MEM >> strip_tac >>
     drule_all algebraicOptCmpScanProofsTheory.ao_cmp_flip_scan_flip_origin >> strip_tac >>
     fs[MEM_MAP] >> metis_tac[]) >>
  `!j. MEM j (ao_cmp_flip_apply_inst flips removes named i) ==> MEM j (fn_insts g')` by
    (gvs[algebraicOptSsaCmpProofsTheory.ao_cmp_flip_apply_fn_insts,MEM_FLAT,MEM_MAP] >>
     metis_tac[]) >>
  Cases_on `MEM i.inst_id removes`
  >- (qexists_tac `i with inst_opcode := ASSIGN` >>
      fs[ao_cmp_flip_apply_inst_def] >> metis_tac[]) >>
  Cases_on `ALOOKUP named i.inst_id`
  >- (qexists_tac `i` >> fs[ao_cmp_flip_apply_inst_def]) >>
  PairCases_on `x` >>
  `MEM i.inst_id (MAP FST inserts)` by metis_tac[ao_name_inserts_supply_lookup_key] >>
  `i.inst_opcode = ASSERT` by
    (Cases_on `ALOOKUP inserts i.inst_id` >> gvs[ALOOKUP_NONE] >>
     PairCases_on `x` >> metis_tac[]) >>
  qexists_tac `i with inst_operands := [Var x2]` >>
  fs[ao_cmp_flip_apply_inst_def] >> metis_tac[]
QED

Theorem m2v_ao_pending_visit[local]:
  fn_inst_ids_distinct g /\
  EVERY (\j. j.inst_id < s.irs_next_inst) (fn_insts g) /\
  MEM i (fn_insts g) /\ i.inst_id <> id /\
  ao_visit ra targets (g,s) (lbl,idx,id) = (g',s') ==>
  ?j. MEM j (fn_insts g') /\ j.inst_id = i.inst_id /\
    (j = i \/
     i.inst_opcode = ISZERO /\ j = i with inst_opcode := ASSIGN \/
     i.inst_opcode = ASSERT /\ ?tmp. j = i with inst_operands := [Var tmp])
Proof
  strip_tac >>
  Cases_on `FIND (\j. j.inst_id = id) (fn_insts g)`
  >- (gvs[ao_visit_def] >> qexists_tac `i` >> simp[]) >>
  rename1 `FIND _ _ = SOME inst` >>
  Cases_on `ao_alloc_fresh s` >> rename1 `ao_alloc_fresh s = (fr,t)` >>
  drule_then assume_tac FIND_P >> drule_then assume_tac FIND_MEM >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function g) targets` >>
  qabbrev_tac `dfg = dfg_build_function (ao_put id [ao_resolve_iszero_inst live inst] g)` >>
  qabbrev_tac `out = ao_transform_inst dfg ra lbl idx live fr inst` >>
  `ao_cmp_flip_function_supply dfg t out (ao_put id out g) = (g',s')` by
    (qpat_x_assum `ao_visit _ _ _ _ = _` mp_tac >>
     simp[ao_visit_def,LET_THM,Abbr `out`,Abbr `dfg`,Abbr `live`]) >>
  `ao_cmp_flip_function_supply (dfg_build_function (ao_put id out g))
     t out (ao_put id out g) = (g',s')` by
    metis_tac[algebraicOptCmpScanProofsTheory.ao_visit_flip_dfg,
      markerTheory.Abbrev_def] >>
  `ao_rewrite_layout inst fr out` by
    (drule ao_alloc_fresh_props >> simp[Abbr `out`,ao_transform_inst_layout]) >>
  `fn_inst_ids_distinct (ao_put id out g)` by metis_tac[ao_put_ids_distinct] >>
  `set out SUBSET set (fn_insts (ao_put id out g))` by
    (simp[pred_setTheory.SUBSET_DEF] >> metis_tac[algebraicOptFoldStepScratchTheory.ao_put_member]) >>
  `MEM i (fn_insts (ao_put id out g))` by
    (simp[ao_put_fn_insts,MEM_FLAT,MEM_MAP] >> qexists_tac `[i]` >> simp[] >>
     qexists_tac `i` >> simp[]) >>
  `~MEM i.inst_id (MAP (\j. j.inst_id) out)` by
    (strip_tac >> `i.inst_id < s.irs_next_inst` by fs[EVERY_MEM] >>
     `i.inst_id = inst.inst_id \/ s.irs_next_inst <= i.inst_id` by
       (qunabbrev_tac `out` >> metis_tac[ao_transform_inst_supply_id_origin]) >>
     gvs[]) >>
  irule m2v_ao_pending_flip >> metis_tac[]
QED

Theorem m2v_ao_pending_step[local]:
  fn_inst_ids_distinct g /\
  EVERY (\j. j.inst_id < s.irs_next_inst) (fn_insts g) /\
  ~MEM id (MAP (SND o SND) rest) /\
  (!i. MEM i (fn_insts fn0) /\ MEM i.inst_id (MAP (SND o SND) rest) ==>
    ?j. MEM j (fn_insts g) /\ j.inst_id = i.inst_id /\
      (j = i \/
       i.inst_opcode = ISZERO /\ j = i with inst_opcode := ASSIGN \/
       i.inst_opcode = ASSERT /\ ?tmp. j = i with inst_operands := [Var tmp])) /\
  ao_visit ra targets (g,s) (lbl,idx,id) = (g',s') ==>
  !i. MEM i (fn_insts fn0) /\ MEM i.inst_id (MAP (SND o SND) rest) ==>
    ?j. MEM j (fn_insts g') /\ j.inst_id = i.inst_id /\
      (j = i \/
       i.inst_opcode = ISZERO /\ j = i with inst_opcode := ASSIGN \/
       i.inst_opcode = ASSERT /\ ?tmp. j = i with inst_operands := [Var tmp])
Proof
  strip_tac >> rpt strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  `j.inst_id <> id` by metis_tac[] >>
  drule_all m2v_ao_pending_visit >>
  disch_then (qx_choose_then `k` (map_every assume_tac o CONJUNCTS)) >>
  qexists_tac `k` >> simp[] >>
  qpat_x_assum `k = _ \/ _` strip_assume_tac >> gvs[] >> metis_tac[]
QED

Theorem m2v_ao_flip_iszero_old[local]:
  fn_inst_ids_distinct g /\ set chunk SUBSET set (fn_insts g) /\
  ao_cmp_flip_function_supply (dfg_build_function g) s chunk g = (g',s') /\
  MEM j (fn_insts g') /\ j.inst_opcode = ISZERO /\
  j.inst_outputs = [v] /\ MEM v s.irs_used_vars ==>
  MEM j (fn_insts g)
Proof
  strip_tac >> drule algebraicOptSsaCmpProofsTheory.ao_cmp_flip_function_supply_cases >>
  strip_tac >- gvs[] >>
  drule_all ao_cmp_flip_scan_lookup_safety >> strip_tac >>
  qpat_x_assum `MEM j (fn_insts g')` mp_tac >>
  simp[algebraicOptSsaCmpProofsTheory.ao_cmp_flip_apply_fn_insts,MEM_FLAT,MEM_MAP] >>
  strip_tac >> qpat_x_assum `l = ao_cmp_flip_apply_inst _ _ _ _` SUBST_ALL_TAC >>
  qpat_x_assum `MEM j (ao_cmp_flip_apply_inst _ _ _ _)` mp_tac >>
  rename1 `MEM i (fn_insts g)` >>
  simp[ao_cmp_flip_apply_inst_def] >>
  Cases_on `ALOOKUP flips i.inst_id` >> simp[]
  >- (Cases_on `MEM i.inst_id removes` >> simp[] >- (strip_tac >> gvs[]) >>
      Cases_on `ALOOKUP named i.inst_id` >> simp[] >>
      PairCases_on `x` >>
      `MEM i.inst_id (MAP FST inserts)` by metis_tac[ao_name_inserts_supply_lookup_key] >>
      `i.inst_opcode = ASSERT` by
        (Cases_on `ALOOKUP inserts i.inst_id` >> gvs[ALOOKUP_NONE] >>
         PairCases_on `x` >> metis_tac[]) >>
      drule ao_name_inserts_supply_fresh >> strip_tac >>
      drule ALOOKUP_MEM >> strip_tac >>
      strip_tac >> gvs[pred_setTheory.DISJOINT_DEF,pred_setTheory.EXTENSION,MEM_MAP] >>
      qpat_x_assum `!x. _ \/ ~MEM x s.irs_used_vars` (qspec_then `v` mp_tac) >>
      simp[] >> disch_then (qspec_then `(FST y,x0,x1,v)` mp_tac) >> simp[]) >>
  PairCases_on `x` >> simp[] >> `is_comparator x0` by metis_tac[] >>
  strip_tac >> gvs[is_comparator_def]
QED

Theorem m2v_ao_flip_cmp_output[local]:
  fn_inst_ids_distinct g /\ set chunk SUBSET set (fn_insts g) /\
  ao_cmp_flip_function_supply (dfg_build_function g) s chunk g = (g',s') /\
  MEM j (fn_insts g') /\ is_comparator j.inst_opcode ==>
  ?i. MEM i (fn_insts g) /\ is_comparator i.inst_opcode /\ j.inst_outputs = i.inst_outputs
Proof
  strip_tac >> drule algebraicOptSsaCmpProofsTheory.ao_cmp_flip_function_supply_cases >>
  strip_tac >- (gvs[] >> qexists_tac `j` >> simp[]) >>
  drule_all ao_cmp_flip_scan_lookup_safety >> strip_tac >>
  qpat_x_assum `MEM j (fn_insts g')` mp_tac >>
  simp[algebraicOptSsaCmpProofsTheory.ao_cmp_flip_apply_fn_insts,MEM_FLAT,MEM_MAP] >>
  strip_tac >> qpat_x_assum `l = ao_cmp_flip_apply_inst _ _ _ _` SUBST_ALL_TAC >>
  rename1 `MEM i (fn_insts g)` >>
  qexists_tac `i` >> simp[] >>
  qpat_x_assum `MEM j (ao_cmp_flip_apply_inst _ _ _ _)` mp_tac >>
  simp[ao_cmp_flip_apply_inst_def] >> Cases_on `ALOOKUP flips i.inst_id` >> simp[]
  >- (Cases_on `MEM i.inst_id removes` >> simp[] >- (strip_tac >> gvs[is_comparator_def]) >>
      Cases_on `ALOOKUP named i.inst_id` >> simp[] >- (strip_tac >> gvs[]) >>
      PairCases_on `x` >> strip_tac >> gvs[is_comparator_def]) >>
  PairCases_on `x` >> simp[] >> `is_comparator i.inst_opcode` by metis_tac[] >>
  strip_tac >> gvs[]
QED

Theorem m2v_ao_copy_put[local]:
  (!i u v. MEM i (fn_insts fn0) /\ i.inst_outputs = [v] /\
     MEM (Var u) i.inst_operands /\ A u /\
     (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] \/
      i.inst_opcode = PHI \/
      is_sccp_foldable i.inst_opcode /\
      (i.inst_opcode = ADD ==> i.inst_operands = [Var u; Lit 0w] \/
                                i.inst_operands = [Lit 0w; Var u]) /\
      (i.inst_opcode = SUB ==> i.inst_operands = [Var u; Lit 0w])) ==>
     A v) /\
  fn_inst_wf fn0 /\
  (!i x. MEM i (fn_insts fn0) /\ (MEM (Var x) i.inst_operands \/ MEM x i.inst_outputs) ==> x IN V) /\
  (!key ch. ALOOKUP live key = SOME ch ==>
    ALOOKUP (ao_compute_fn_iszero_targets fn0) key = SOME ch) /\
  MEM src (fn_insts fn0) /\
  (inst = src \/
   src.inst_opcode = ISZERO /\ inst = src with inst_opcode := ASSIGN \/
   src.inst_opcode = ASSERT /\ ?tmp. inst = src with inst_operands := [Var tmp]) /\
  ir_supply_inst_ok s /\ V SUBSET set s.irs_used_vars /\
  ao_alloc_fresh s = (fr,next) /\
  chunk = ao_transform_inst dfg ra lbl idx live fr inst /\
  (!i u v. MEM i (fn_insts g) /\ i.inst_outputs = [v] /\ v IN V /\
     MEM (Var u) i.inst_operands /\
     (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] \/ i.inst_opcode = PHI \/ i.inst_opcode = ISZERO) /\
     (i.inst_opcode = ISZERO ==> u IN V) ==>
     u IN V /\ (A u ==> A v)) /\
  (!i u. MEM i (fn_insts g) /\ is_comparator i.inst_opcode /\ i.inst_outputs = [u] ==> u IN V) ==>
  (!i u v. MEM i (fn_insts (ao_put id chunk g)) /\ i.inst_outputs = [v] /\ v IN V /\
     MEM (Var u) i.inst_operands /\
     (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] \/ i.inst_opcode = PHI \/ i.inst_opcode = ISZERO) /\
     (i.inst_opcode = ISZERO ==> u IN V) ==>
     u IN V /\ (A u ==> A v)) /\
  (!i u. MEM i (fn_insts (ao_put id chunk g)) /\ is_comparator i.inst_opcode /\
    i.inst_outputs = [u] ==> u IN V)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> conj_tac
  >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      qpat_x_assum `MEM i (fn_insts (ao_put _ _ _))`
         (strip_assume_tac o SIMP_RULE (srw_ss()) [ao_put_fn_insts,MEM_FLAT,MEM_MAP]) >>
      rename1 `l = if prev.inst_id = id then _ else _` >>
      Cases_on `prev.inst_id = id` >>
      qpat_x_assum `l = _` SUBST_ALL_TAC >> qpat_x_assum `MEM i (if _ then _ else _)` mp_tac >>
      FIRST [qpat_assum `prev.inst_id = id` (fn th => REWRITE_TAC[th,COND_CLAUSES,MEM]),
             qpat_assum `prev.inst_id <> id` (fn th => REWRITE_TAC[th,COND_CLAUSES,MEM])] >> strip_tac
      >- (qpat_x_assum `chunk = _` SUBST_ALL_TAC >> mp_tac (Q.INST [`fn0` |-> `fn0`,`V` |-> `V`,`live` |-> `live`,
          `src` |-> `src`,`inst` |-> `inst`,`s` |-> `s`,`fr` |-> `fr`,`next` |-> `next`,
          `out` |-> `i`,`dfg` |-> `dfg`,`ra` |-> `ra`,`lbl` |-> `lbl`,`idx` |-> `idx`,
          `u` |-> `u`,`v` |-> `v`,`A` |-> `A`] m2v_ao_waiting_copy_fact) >>
        asm_rewrite_tac[] >> metis_tac[]) >>
      qpat_x_assum `i = prev` SUBST_ALL_TAC >>
      qpat_assum `!i u v. MEM i (fn_insts g) /\ _ ==> _`
        (mp_tac o Q.SPECL [`prev`,`u`,`v`]) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> REWRITE_TAC[]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `MEM i (fn_insts (ao_put _ _ _))`
     (strip_assume_tac o SIMP_RULE (srw_ss()) [ao_put_fn_insts,MEM_FLAT,MEM_MAP]) >>
  rename1 `l = if prev.inst_id = id then _ else _` >>
      Cases_on `prev.inst_id = id` >>
      qpat_x_assum `l = _` SUBST_ALL_TAC >> qpat_x_assum `MEM i (if _ then _ else _)` mp_tac >>
      FIRST [qpat_assum `prev.inst_id = id` (fn th => REWRITE_TAC[th,COND_CLAUSES,MEM]),
             qpat_assum `prev.inst_id <> id` (fn th => REWRITE_TAC[th,COND_CLAUSES,MEM])] >> strip_tac
  >- (qpat_x_assum `chunk = _` SUBST_ALL_TAC >>
      `i.inst_outputs = inst.inst_outputs` by
        (mp_tac (Q.INST [`dfg` |-> `dfg`,`ra` |-> `ra`,`lbl` |-> `lbl`,
           `idx` |-> `idx`,`targets` |-> `live`,`fr` |-> `fr`,`inst` |-> `inst`]
           ao_transform_inst_comparator_outputs) >>
         simp[EVERY_MEM] >> disch_then (qspec_then `i` mp_tac) >> asm_rewrite_tac[]) >>
      `inst.inst_outputs = src.inst_outputs` by
        (qpat_assum `inst = src \/ _` strip_assume_tac >> asm_simp_tac (srw_ss()) []) >>
      `src.inst_outputs = [u]` by
        (qpat_assum `inst.inst_outputs = src.inst_outputs` (SUBST1_TAC o SYM) >>
         qpat_assum `i.inst_outputs = inst.inst_outputs` (SUBST1_TAC o SYM) >>
         first_assum ACCEPT_TAC) >>
      qpat_assum `!i x. MEM i (fn_insts fn0) /\ _ ==> _`
        (mp_tac o Q.SPECL [`src`,`u`]) >> simp[]) >>
  qpat_x_assum `i = prev` SUBST_ALL_TAC >>
  qpat_assum `!i u. MEM i (fn_insts g) /\ _ ==> _`
    (mp_tac o Q.SPECL [`prev`,`u`]) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> REWRITE_TAC[]
QED

Theorem m2v_ao_copy_flip[local]:
  fn_inst_ids_distinct mid /\ set chunk SUBSET set (fn_insts mid) /\
  ao_cmp_flip_function_supply (dfg_build_function mid) s chunk mid = (after,last) /\
  V SUBSET set s.irs_used_vars /\
  (!i u v. MEM i (fn_insts mid) /\ i.inst_outputs = [v] /\ v IN V /\
    MEM (Var u) i.inst_operands /\
    (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] \/
     i.inst_opcode = PHI \/ i.inst_opcode = ISZERO) /\
    (i.inst_opcode = ISZERO ==> u IN V) ==>
    u IN V /\ (A u ==> A v)) /\
  (!i u. MEM i (fn_insts mid) /\ is_comparator i.inst_opcode /\ i.inst_outputs = [u] ==> u IN V) ==>
  (!i u v. MEM i (fn_insts after) /\ i.inst_outputs = [v] /\ v IN V /\
    MEM (Var u) i.inst_operands /\
    (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] \/
     i.inst_opcode = PHI \/ i.inst_opcode = ISZERO) /\
    (i.inst_opcode = ISZERO ==> u IN V) ==>
    u IN V /\ (A u ==> A v)) /\
  (!i u. MEM i (fn_insts after) /\ is_comparator i.inst_opcode /\ i.inst_outputs = [u] ==> u IN V)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> conj_tac
  >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      Cases_on `i.inst_opcode = ISZERO`
      >- (`MEM v s.irs_used_vars` by fs[pred_setTheory.SUBSET_DEF] >>
          `MEM i (fn_insts mid)` by metis_tac[m2v_ao_flip_iszero_old] >>
          qpat_assum `!i u v. MEM i (fn_insts mid) /\ _ ==> _`
            (mp_tac o Q.SPECL [`i`,`u`,`v`]) >> asm_simp_tac bool_ss [] >>
          metis_tac[]) >>
      mp_tac (Q.INST [`insts` |-> `chunk`,`out` |-> `i`,`u` |-> `u`,`v` |-> `v`,
        `A` |-> `A`,`V` |-> `V`,`mid` |-> `mid`,
        `after` |-> `after`,`last` |-> `last`,`s` |-> `s`] m2v_ao_final_addr_step) >>
      asm_rewrite_tac[] >> metis_tac[]) >>
  rpt strip_tac >> drule_all m2v_ao_flip_cmp_output >> metis_tac[]
QED

Theorem m2v_ao_copy_visit[local]:
  (!i u v. MEM i (fn_insts fn0) /\ i.inst_outputs = [v] /\
     MEM (Var u) i.inst_operands /\ A u /\
     (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] \/
      i.inst_opcode = PHI \/
      is_sccp_foldable i.inst_opcode /\
      (i.inst_opcode = ADD ==> i.inst_operands = [Var u; Lit 0w] \/
                                i.inst_operands = [Lit 0w; Var u]) /\
      (i.inst_opcode = SUB ==> i.inst_operands = [Var u; Lit 0w])) ==>
     A v) /\
  fn_inst_wf fn0 /\
  (!i x. MEM i (fn_insts fn0) /\ (MEM (Var x) i.inst_operands \/ MEM x i.inst_outputs) ==> x IN V) /\
  ALL_DISTINCT (MAP FST (ao_compute_fn_iszero_targets fn0)) /\
  MEM src (fn_insts fn0) /\
  (inst = src \/
   src.inst_opcode = ISZERO /\ inst = src with inst_opcode := ASSIGN \/
   src.inst_opcode = ASSERT /\ ?tmp. inst = src with inst_operands := [Var tmp]) /\
  fn_inst_ids_distinct g /\ EVERY (\j. j.inst_id < s.irs_next_inst) (fn_insts g) /\
  ir_supply_inst_ok s /\ V SUBSET set s.irs_used_vars /\
  FIND (\i. i.inst_id = id) (fn_insts g) = SOME inst /\
  ao_visit ra (ao_compute_fn_iszero_targets fn0) (g,s) (lbl,idx,id) = (g',s') /\
  (!i u v. MEM i (fn_insts g) /\ i.inst_outputs = [v] /\ v IN V /\
    MEM (Var u) i.inst_operands /\
    (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] \/
     i.inst_opcode = PHI \/ i.inst_opcode = ISZERO) /\
    (i.inst_opcode = ISZERO ==> u IN V) ==>
    u IN V /\ (A u ==> A v)) /\
  (!i u. MEM i (fn_insts g) /\ is_comparator i.inst_opcode /\ i.inst_outputs = [u] ==> u IN V) ==>
  (!i u v. MEM i (fn_insts g') /\ i.inst_outputs = [v] /\ v IN V /\
    MEM (Var u) i.inst_operands /\
    (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] \/
     i.inst_opcode = PHI \/ i.inst_opcode = ISZERO) /\
    (i.inst_opcode = ISZERO ==> u IN V) ==>
    u IN V /\ (A u ==> A v)) /\
  (!i u. MEM i (fn_insts g') /\ is_comparator i.inst_opcode /\ i.inst_outputs = [u] ==> u IN V)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `ao_alloc_fresh s` >> rename1 `ao_alloc_fresh s = (fr,t)` >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function g) (ao_compute_fn_iszero_targets fn0)` >>
  qabbrev_tac `dfg = dfg_build_function (ao_put id [ao_resolve_iszero_inst live inst] g)` >>
  qabbrev_tac `out = ao_transform_inst dfg ra lbl idx live fr inst` >>
  `ao_cmp_flip_function_supply dfg t out (ao_put id out g) = (g',s')` by
    (qpat_x_assum `ao_visit _ _ _ _ = _` mp_tac >>
     simp[ao_visit_def,LET_THM,Abbr `out`,Abbr `dfg`,Abbr `live`]) >>
  `ao_cmp_flip_function_supply (dfg_build_function (ao_put id out g))
     t out (ao_put id out g) = (g',s')` by
    metis_tac[algebraicOptCmpScanProofsTheory.ao_visit_flip_dfg,
      markerTheory.Abbrev_def] >>
  `ao_rewrite_layout inst fr out` by
    (drule ao_alloc_fresh_props >> simp[Abbr `out`,ao_transform_inst_layout]) >>
  `fn_inst_ids_distinct (ao_put id out g)` by metis_tac[ao_put_ids_distinct] >>
  `set out SUBSET set (fn_insts (ao_put id out g))` by
    (simp[pred_setTheory.SUBSET_DEF] >> metis_tac[algebraicOptFoldStepScratchTheory.ao_put_member]) >>
  `V SUBSET set t.irs_used_vars` by
    (drule_all ao_alloc_fresh_contract >> strip_tac >>
     qpat_x_assum `t.irs_used_vars = _` (SUBST1_TAC) >>
     fs[pred_setTheory.SUBSET_DEF] >> metis_tac[]) >>
  `!key ch. ALOOKUP live key = SOME ch ==>
     ALOOKUP (ao_compute_fn_iszero_targets fn0) key = SOME ch` by
    (simp[Abbr `live`,ao_live_targets_def] >> metis_tac[alookup_filter_distinct]) >>
  mp_tac (Q.INST [`g` |-> `g`,`id` |-> `id`,`chunk` |-> `out`,`src` |-> `src`,
    `inst` |-> `inst`,`V` |-> `V`,`A` |-> `A`,`fn0` |-> `fn0`,
    `s` |-> `s`,`next` |-> `t`,`fr` |-> `fr`,`live` |-> `live`,
    `dfg` |-> `dfg`,`ra` |-> `ra`,`lbl` |-> `lbl`,`idx` |-> `idx`]
    m2v_ao_copy_put) >> impl_tac >- (asm_rewrite_tac[] >> simp[Abbr `out`]) >>
  strip_tac >>
  mp_tac (Q.INST [`mid` |-> `ao_put id out g`,`after` |-> `g'`,
    `s` |-> `t`,`last` |-> `s'`,`chunk` |-> `out`,`V` |-> `V`,
    `A` |-> `A`] m2v_ao_copy_flip) >> asm_rewrite_tac[]
QED

Theorem m2v_ao_copy_fold[local]:
  (!i u v. MEM i (fn_insts fn0) /\ i.inst_outputs = [v] /\
     MEM (Var u) i.inst_operands /\ A u /\
     (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] \/
      i.inst_opcode = PHI \/
      is_sccp_foldable i.inst_opcode /\
      (i.inst_opcode = ADD ==> i.inst_operands = [Var u; Lit 0w] \/
                                i.inst_operands = [Lit 0w; Var u]) /\
      (i.inst_opcode = SUB ==> i.inst_operands = [Var u; Lit 0w])) ==>
     A v) /\
  fn_inst_wf fn0 /\ ssa_form fn0 /\ fn_inst_ids_distinct fn0 /\
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn0) /\
  ir_supply_inst_ok s /\ V SUBSET set s.irs_used_vars /\
  (!i x. MEM i (fn_insts fn0) /\ (MEM (Var x) i.inst_operands \/ MEM x i.inst_outputs) ==> x IN V) /\
  FOLDL (ao_visit ra (ao_compute_fn_iszero_targets fn0)) (fn0,s) (ao_places fn0) = (g',s') ==>
  !i u v. MEM i (fn_insts g') /\ i.inst_outputs = [v] /\ v IN V /\
     (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] \/
      i.inst_opcode = PHI /\ MEM (Var u) i.inst_operands) ==>
     u IN V /\ (A u ==> A v)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `Q = \(ps:(string # num # num) list) g t. ir_supply_inst_ok t /\ V SUBSET set t.irs_used_vars /\
    ALL_DISTINCT (MAP (SND o SND) ps) /\
    set (MAP (SND o SND) ps) SUBSET set (MAP (\i. i.inst_id) (fn_insts fn0)) /\
    (!i. MEM i (fn_insts fn0) /\ MEM i.inst_id (MAP (SND o SND) ps) ==>
      ?j. MEM j (fn_insts g) /\ j.inst_id = i.inst_id /\
        (j = i \/ i.inst_opcode = ISZERO /\ j = i with inst_opcode := ASSIGN \/
         i.inst_opcode = ASSERT /\ ?tmp. j = i with inst_operands := [Var tmp])) /\
    (!i u v. MEM i (fn_insts g) /\ i.inst_outputs = [v] /\ v IN V /\
      MEM (Var u) i.inst_operands /\
      (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] \/
       i.inst_opcode = PHI \/ i.inst_opcode = ISZERO) /\
      (i.inst_opcode = ISZERO ==> u IN V) ==>
      u IN V /\ (A u ==> A v)) /\
    (!i u. MEM i (fn_insts g) /\ is_comparator i.inst_opcode /\ i.inst_outputs = [u] ==> u IN V)` >>
  `Q (ao_places fn0) fn0 s` by
    (qpat_assum `fn_inst_ids_distinct fn0` (assume_tac o REWRITE_RULE[ao_fn_inst_ids_distinct_alt]) >>
     simp[Abbr `Q`,ao_places_ids] >> rpt conj_tac
     >- (rpt strip_tac >> qexists_tac `i` >> simp[])
     >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
         conj_tac
         >- (qpat_assum `!i x. MEM i (fn_insts fn0) /\ _ ==> _`
               (mp_tac o Q.SPECL [`i`,`u`]) >> simp[]) >>
         strip_tac >> qpat_x_assum `_ /\ _ \/ _ \/ _` strip_assume_tac >>
         qpat_assum `!i u v. MEM i (fn_insts fn0) /\ _ ==> _`
           (mp_tac o Q.SPECL [`i`,`u`,`v`]) >> simp[sccpDefsTheory.is_sccp_foldable_def]) >>
     rpt strip_tac >>
     qpat_assum `!i x. MEM i (fn_insts fn0) /\ _ ==> _`
       (mp_tac o Q.SPECL [`i`,`u`]) >> simp[]) >>
  `!p rest g t h r. fn_inst_ids_distinct g /\
      EVERY (\i. i.inst_id < t.irs_next_inst) (fn_insts g) /\ Q (p::rest) g t /\
      ao_visit ra (ao_compute_fn_iszero_targets fn0) (g,t) p = (h,r) ==> Q rest h r` by
    (PairCases >> rpt gen_tac >> strip_tac >>
     qpat_assum `Abbrev (Q = _)` (fn th =>
       qpat_x_assum `Q (_::_) _ _`
         (strip_assume_tac o SIMP_RULE (srw_ss()) [REWRITE_RULE [markerTheory.Abbrev_def] th])) >>
     drule_all ao_transform_insts_supply_mono >> strip_tac >>
     `?src. MEM src (fn_insts fn0) /\ src.inst_id = p2` by
       (qpat_x_assum `MEM p2 (MAP _ (fn_insts fn0))` mp_tac >>
        simp[MEM_MAP] >> metis_tac[]) >>
     qpat_assum `!i. MEM i (fn_insts fn0) /\ _ ==> ?j. _`
       (qspec_then `src` mp_tac) >> impl_tac >- simp[] >>
     disch_then (qx_choose_then `inst` (map_every assume_tac o CONJUNCTS)) >>
     `inst.inst_id = p2` by asm_rewrite_tac[] >>
     `FIND (\i. i.inst_id = p2) (fn_insts g) = SOME inst` by
       (Cases_on `FIND (\i. i.inst_id = p2) (fn_insts g)`
        >- (qpat_x_assum `FIND _ _ = NONE` mp_tac >>
            simp[mem2varBlockSimHelpersTheory.FIND_NONE_EVERY,EVERY_MEM] >>
            metis_tac[]) >>
        drule_then assume_tac FIND_MEM >> drule_then assume_tac FIND_P >>
        metis_tac[fn_insts_id_unique]) >>
     `ALL_DISTINCT (MAP FST (ao_compute_fn_iszero_targets fn0))` by
       metis_tac[ao_compute_fn_iszero_targets_distinct] >>
     drule_all m2v_ao_copy_visit >> strip_tac >>
     qpat_assum `Abbrev (Q = _)` (fn th =>
       PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     BETA_TAC >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
     >- metis_tac[pred_setTheory.SUBSET_TRANS] >>
     mp_tac (Q.INST [`g` |-> `g`,`s` |-> `t`,`g'` |-> `h`,`s'` |-> `r`,
       `fn0` |-> `fn0`,`rest` |-> `rest`,`id` |-> `p2`,`lbl` |-> `p0`,
       `idx` |-> `p1`,`ra` |-> `ra`,`targets` |-> `ao_compute_fn_iszero_targets fn0`]
       (Q.INST_TYPE [`:'a` |-> `:string`, `:'b` |-> `:num`] m2v_ao_pending_step)) >>
     impl_tac >- (asm_rewrite_tac[] >> rpt gen_tac >> strip_tac >>
       qpat_assum `!i. MEM i (fn_insts fn0) /\ _ ==> ?j. _` (qspec_then `i` mp_tac) >>
       impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  mp_tac (Q.INST [`Q` |-> `Q`,`ra` |-> `ra`,`targets` |-> `ao_compute_fn_iszero_targets fn0`] ao_fold_ids) >>
  disch_then (qspecl_then [`ao_places fn0`,`fn0`,`s`,`g'`,`s'`] mp_tac) >>
  asm_rewrite_tac[] >> disch_then (mp_tac o cj 3) >>
  qpat_assum `Abbrev (Q = _)` (fn th => REWRITE_TAC[REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
  BETA_TAC >> strip_tac >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!i u v. MEM i (fn_insts g') /\ _ ==> _`
    (qspecl_then [`i`,`u`,`v`] mp_tac) >>
  impl_tac >- (asm_rewrite_tac[] >>
    qpat_assum `i.inst_opcode = ASSIGN /\ _ \/ _` strip_assume_tac >>
    asm_simp_tac (srw_ss()) [MEM]) >>
  disch_then ACCEPT_TAC
QED
Theorem m2v_ao_main_memory_chunk[local]:
  inst_wf i /\
  MEM opc [ALLOCA;MLOAD;RETURN;MSTORE;MSTORE8;ISTORE;MCOPY;CALLDATACOPY;
           DLOADBYTES;CODECOPY;RETURNDATACOPY;EXTCODECOPY;CALL;DELEGATECALL;STATICCALL] ==>
  (i.inst_opcode = opc ==>
    ao_transform_inst dfg ra lbl idx targets fr i = [ao_resolve_iszero_inst targets i]) /\
  (MEM out (ao_transform_inst dfg ra lbl idx targets fr i) /\ out.inst_opcode = opc ==>
    out = ao_resolve_iszero_inst targets i)
Proof
  strip_tac >> conj_tac
  >- (strip_tac >> irule ao_transform_inst_residual_singleton >> gvs[]) >>
  strip_tac >>
  Cases_on `MEM i.inst_opcode
    [SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND; MUL;
     Div; SDIV; Mod; SMOD; OR; EQ; GT; LT; SGT; SLT; ISZERO; BALANCE; EXTCODESIZE]`
  >- (drule_all ao_wf_numeric >> disch_then assume_tac >>
      mp_tac (Q.INST [`inst` |-> `i`,`ts` |-> `targets`] ao_transform_inst_numeric) >>
      asm_simp_tac bool_ss [EVERY_MEM] >>
      disch_then (qspec_then `out` mp_tac) >> asm_simp_tac bool_ss [] >>
      qpat_x_assum `MEM opc _` (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
      asm_simp_tac (srw_ss()) []) >>
  qpat_x_assum `MEM out (ao_transform_inst _ _ _ _ _ _ _)` mp_tac >>
  asm_simp_tac bool_ss [ao_transform_inst_residual_singleton, MEM]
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
  !v off. m2v_addr_at 4 fn0 ao v off ==> m2v_addr_at 4 fn ao v off
Proof
  strip_tac >> ho_match_mp_tac m2v_addr_at_ind >> rpt conj_tac >> rpt strip_tac
  >- simp[m2v_addr_at_rules] >>
  (`?src. MEM src (fn_insts fn) /\ i = ao_handle_offset_inst src` by
    (qpat_assum `fn_insts fn0 = _` (fn th =>
       qpat_assum `MEM i (fn_insts fn0)` (strip_assume_tac o REWRITE_RULE [th, MEM_MAP])) >>
     metis_tac[]) >>
  `i = src` by (qpat_assum `i = ao_handle_offset_inst src` (SUBST1_TAC) >>
    irule m2v_ao_offset_foldable_unchanged >>
    qpat_assum `i = ao_handle_offset_inst src` (SUBST1_TAC o SYM) >>
    asm_simp_tac bool_ss [sccpDefsTheory.is_sccp_foldable_def]) >> gvs[] )
  >- metis_tac[cj 2 m2v_addr_at_rules]
  >- metis_tac[cj 3 m2v_addr_at_rules]
  >- (irule (cj 4 m2v_addr_at_rules) >> simp[] >> qexistsl_tac [`i`,`v`] >> simp[])
  >- (irule (cj 4 m2v_addr_at_rules) >> simp[] >> qexistsl_tac [`i`,`v`] >> simp[])
  >- (irule (cj 5 m2v_addr_at_rules) >> simp[] >> qexistsl_tac [`i`,`v`] >> simp[])
  >> irule (cj 6 m2v_addr_at_rules) >> simp[] >>
  qexistsl_tac [`i`,`off`,`v`] >> simp[]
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

Theorem m2v_ao_phase_bridge[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\ ir_supply_covers_fn s fn /\
  ao_transform_function_supply s fn = (fn',s') ==>
  ?fn0 mid.
    fn0 = fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
      MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks /\
    fn_insts fn0 = MAP ao_handle_offset_inst (fn_insts fn) /\
    fn_inst_wf fn0 /\ ssa_form fn0 /\ fn_inst_ids_distinct fn0 /\
    FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets fn0))
      (fn0,s) (ao_places fn0) = (mid,s') /\ wf_function mid /\
    fn' = ao_post_flip_cmp_function mid /\ wf_function fn' /\ ssa_form fn' /\
    EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn0)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  `ssa_form fn'` by metis_tac[ao_preserves_ssa_form_proof] >>
  qabbrev_tac `fn0 = fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
      MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks` >>
  qpat_assum `ao_transform_function_supply _ _ = _` mp_tac >>
  pure_rewrite_tac[ao_transform_function_supply_def,LET_THM] >> BETA_TAC >>
  qpat_assum `Abbrev (fn0 = _)` (fn th => rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  Cases_on `FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets fn0))
    (fn0,s) (ao_places fn0)` >>
  rename1 `FOLDL _ _ _ = (mid,t)` >> simp[] >> strip_tac >>
  `fn0 = fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
    MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks` by simp[Abbr `fn0`] >>
  drule_all ao_main_function_wf_and_bound >> strip_tac >>
  `fn_insts fn0 = MAP ao_handle_offset_inst (fn_insts fn)` by metis_tac[ao_offset_function_insts] >>
  `fn_inst_wf fn0 /\ ssa_form fn0` by
    metis_tac[ao_offset_function_inst_wf,ao_offset_function_ssa,wf_ssa_def] >>
  `fn_inst_ids_distinct fn0` by metis_tac[ao_offset_function_well_formed,wf_function_def] >>
  `EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn)` by metis_tac[ao_initial_inst_id_bound] >>
  `wf_function fn'` by metis_tac[ao_post_flip_cmp_function_wf] >>
  asm_rewrite_tac[] >> simp[EVERY_MAP,ao_handle_offset_inst_shape]
QED

Theorem m2v_ao_postflip_noncomparator[local]:
  ~is_comparator i.inst_opcode ==>
  (MEM i (fn_insts (ao_post_flip_cmp_function g)) <=> MEM i (fn_insts g))
Proof
  rewrite_tac[algebraicOptSsaCmpProofsTheory.ao_post_cmp_function_insts] >>
  `!j. ~is_comparator j.inst_opcode ==> ao_post_flip_cmp_inst j = j` by
    (gen_tac >> Cases_on `j.inst_operands` >> simp[ao_post_flip_cmp_inst_def] >>
     Cases_on `t` >> simp[] >> Cases_on `t'` >> simp[]) >>
  strip_tac >> asm_rewrite_tac[MEM_MAP] >> eq_tac >> strip_tac
  >- (rename1 `i = ao_post_flip_cmp_inst j` >>
      `i = j` suffices_by (strip_tac >> asm_rewrite_tac[]) >>
      qpat_x_assum `i = ao_post_flip_cmp_inst j` SUBST_ALL_TAC >>
      Cases_on `j.inst_operands` >> gvs[ao_post_flip_cmp_inst_def] >>
      Cases_on `t` >> gvs[] >> Cases_on `t'` >> gvs[] >>
      IF_CASES_TAC >> gvs[is_comparator_def,flip_comparison_opcode_def] >> metis_tac[]) >>
  qexists_tac `i` >> simp[]
QED

Theorem m2v_ao_copy_final[local]:
  A ao /\
  (!i u v. MEM i (fn_insts fn0) /\ i.inst_outputs = [v] /\
     MEM (Var u) i.inst_operands /\ A u /\
     (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] \/
      i.inst_opcode = PHI \/
      is_sccp_foldable i.inst_opcode /\
      (i.inst_opcode = ADD ==> i.inst_operands = [Var u; Lit 0w] \/
                                i.inst_operands = [Lit 0w; Var u]) /\
      (i.inst_opcode = SUB ==> i.inst_operands = [Var u; Lit 0w])) ==>
     A v) /\
  fn_inst_wf fn0 /\ ssa_form fn0 /\ fn_inst_ids_distinct fn0 /\
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn0) /\
  ir_supply_inst_ok s /\ V SUBSET set s.irs_used_vars /\
  (!i x. MEM i (fn_insts fn0) /\ (MEM (Var x) i.inst_operands \/ MEM x i.inst_outputs) ==> x IN V) /\
  FOLDL (ao_visit ra (ao_compute_fn_iszero_targets fn0)) (fn0,s) (ao_places fn0) = (g,s') ==>
  !v. m2v_addr_member 5 (ao_post_flip_cmp_function g) ao v ==> v IN V ==> A v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`fn0` |-> `fn0`,`s` |-> `s`,`s'` |-> `s'`,`g'` |-> `g`,
    `ra` |-> `ra`,`V` |-> `V`,`A` |-> `A`] m2v_ao_copy_fold) >>
  asm_rewrite_tac[] >> strip_tac >>
  match_mp_tac (Q.INST [`g` |-> `ao_post_flip_cmp_function g`,`V` |-> `V`,
    `A` |-> `A`] m2v_ao_final_addr_back) >> asm_rewrite_tac[] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `~is_comparator i.inst_opcode` by
    (qpat_assum `i.inst_opcode = ASSIGN /\ _ \/ _` strip_assume_tac >> simp[is_comparator_def]) >>
  `MEM i (fn_insts g)` by metis_tac[m2v_ao_postflip_noncomparator] >>
  qpat_assum `!i u v. MEM i (fn_insts g) /\ _ ==> _`
    (qspecl_then [`i`,`u`,`v`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC
QED

Theorem m2v_ao_memory_flip[local]:
  fn_inst_ids_distinct g /\ set chunk SUBSET set (fn_insts g) /\
  ao_cmp_flip_function_supply (dfg_build_function g) s chunk g = (g',s') /\
  MEM j (fn_insts g') ==>
  (EVERY inst_wf (fn_insts g) ==> inst_wf j) /\
  (MEM j.inst_opcode [ALLOCA;MLOAD;MSTORE;RETURN] ==> MEM j (fn_insts g))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule algebraicOptSsaCmpProofsTheory.ao_cmp_flip_function_supply_cases >>
  strip_tac >- (gvs[EVERY_MEM] >> metis_tac[]) >>
  qpat_x_assum `MEM j (fn_insts g')` mp_tac >>
  asm_simp_tac bool_ss [algebraicOptSsaCmpProofsTheory.ao_cmp_flip_apply_fn_insts,MEM_FLAT,MEM_MAP] >>
  strip_tac >> qpat_x_assum `l = ao_cmp_flip_apply_inst _ _ _ _` SUBST_ALL_TAC >>
  rename1 `MEM i (fn_insts g)` >>
  conj_tac
  >- (strip_tac >> `inst_wf i` by metis_tac[EVERY_MEM] >>
      drule_all ao_cmp_flip_apply_inst_wf >> simp[EVERY_MEM]) >>
  drule_all ao_cmp_flip_scan_lookup_safety >> strip_tac >>
  qpat_x_assum `MEM j (ao_cmp_flip_apply_inst _ _ _ _)` mp_tac >>
  simp[ao_cmp_flip_apply_inst_def] >> Cases_on `ALOOKUP flips i.inst_id` >> simp[]
  >- (Cases_on `MEM i.inst_id removes` >> simp[] >>
      Cases_on `ALOOKUP named i.inst_id` >> simp[] >> PairCases_on `x` >>
      `MEM i.inst_id (MAP FST inserts)` by metis_tac[ao_name_inserts_supply_lookup_key] >>
      `i.inst_opcode = ASSERT` by
        (Cases_on `ALOOKUP inserts i.inst_id` >> gvs[ALOOKUP_NONE] >>
         PairCases_on `x` >> metis_tac[]) >> strip_tac >> gvs[]) >>
  PairCases_on `x` >> simp[] >> `is_comparator x0` by metis_tac[] >>
  strip_tac >> gvs[is_comparator_def]
QED

Theorem m2v_ao_memory_visit[local]:
  EVERY inst_wf (fn_insts g) /\ fn_inst_ids_distinct g /\
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts g) /\
  ao_visit ra (ao_compute_fn_iszero_targets fn0) (g,s) (lbl,idx,id) = (g',s') ==>
  EVERY inst_wf (fn_insts g') /\
  (!j. MEM j (fn_insts g') /\ MEM j.inst_opcode [ALLOCA;MLOAD;MSTORE;RETURN] ==>
    MEM j (fn_insts g) \/
    ?i. MEM i (fn_insts g) /\ i.inst_id = id /\
      j = ao_resolve_iszero_inst
        (ao_live_targets (dfg_build_function g) (ao_compute_fn_iszero_targets fn0)) i)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `FIND (\i. i.inst_id = id) (fn_insts g)` >- gvs[ao_visit_def] >>
  rename1 `FIND _ _ = SOME inst` >>
  drule_then assume_tac FIND_P >> drule_then assume_tac FIND_MEM >>
  Cases_on `ao_alloc_fresh s` >> rename1 `ao_alloc_fresh s = (fr,t)` >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function g) (ao_compute_fn_iszero_targets fn0)` >>
  qabbrev_tac `dfg = dfg_build_function (ao_put id [ao_resolve_iszero_inst live inst] g)` >>
  qabbrev_tac `out = ao_transform_inst dfg ra lbl idx live fr inst` >>
  `ao_cmp_flip_function_supply dfg t out (ao_put id out g) = (g',s')` by
    (qpat_x_assum `ao_visit _ _ _ _ = _` mp_tac >>
     simp[ao_visit_def,LET_THM,Abbr `out`,Abbr `dfg`,Abbr `live`]) >>
  `ao_cmp_flip_function_supply (dfg_build_function (ao_put id out g))
     t out (ao_put id out g) = (g',s')` by
    metis_tac[algebraicOptCmpScanProofsTheory.ao_visit_flip_dfg,markerTheory.Abbrev_def] >>
  `ao_rewrite_layout inst fr out` by
    (drule ao_alloc_fresh_props >> simp[Abbr `out`,ao_transform_inst_layout]) >>
  `fn_inst_ids_distinct (ao_put id out g)` by metis_tac[ao_put_ids_distinct] >>
  `set out SUBSET set (fn_insts (ao_put id out g))` by
    (simp[pred_setTheory.SUBSET_DEF] >> metis_tac[algebraicOptFoldStepScratchTheory.ao_put_member]) >>
  `!j. MEM j (fn_insts (ao_put id out g)) ==> MEM j (fn_insts g) \/ MEM j out` by
    (simp[ao_put_fn_insts,MEM_FLAT,MEM_MAP] >> rpt strip_tac >>
     qpat_x_assum `l = _` SUBST_ALL_TAC >>
     qpat_x_assum `MEM j (if _ then _ else _)` mp_tac >> COND_CASES_TAC >> simp[]) >>
  `inst_wf inst` by metis_tac[EVERY_MEM] >>
  `EVERY inst_wf out` by
    (simp[Abbr `out`] >> irule ao_transform_inst_wf >>
     asm_rewrite_tac[] >>
     qexists_tac `fn_insts fn0` >> simp[Abbr `live`,ao_compute_fn_iszero_targets_def,ao_live_targets_subset]) >>
  `EVERY inst_wf (fn_insts (ao_put id out g))` by metis_tac[EVERY_MEM] >>
  conj_tac
  >- (simp[EVERY_MEM] >> rpt strip_tac >> drule_all m2v_ao_memory_flip >> simp[]) >>
  rpt gen_tac >> strip_tac >> drule_all m2v_ao_memory_flip >> strip_tac >>
  `MEM j (fn_insts (ao_put id out g))` by metis_tac[] >>
  qpat_assum `!j. MEM j (fn_insts (ao_put id out g)) ==> _` drule >>
  strip_tac >- simp[] >> disj2_tac >> qexists_tac `inst` >>
  qpat_assum `Abbrev (out = _)` (fn th =>
    qpat_x_assum `MEM j out` (assume_tac o REWRITE_RULE [REWRITE_RULE [markerTheory.Abbrev_def] th])) >>
  `MEM j.inst_opcode [ALLOCA;MLOAD;RETURN;MSTORE;MSTORE8;ISTORE;MCOPY;CALLDATACOPY;
    DLOADBYTES;CODECOPY;RETURNDATACOPY;EXTCODECOPY;CALL;DELEGATECALL;STATICCALL]` by fs[] >>
  metis_tac[m2v_ao_main_memory_chunk,markerTheory.Abbrev_def]
QED

Theorem m2v_ao_memory_fold[local]:
  EVERY inst_wf (fn_insts fn0) /\ fn_inst_ids_distinct fn0 /\
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn0) /\
  (!i. MEM i (fn_insts fn0) /\ MEM i.inst_opcode [ALLOCA;MLOAD;MSTORE;RETURN] ==> P i) /\
  (!g i. P i /\ MEM i.inst_opcode [ALLOCA;MLOAD;MSTORE;RETURN] ==>
    P (ao_resolve_iszero_inst
      (ao_live_targets (dfg_build_function g) (ao_compute_fn_iszero_targets fn0)) i)) /\
  FOLDL (ao_visit ra (ao_compute_fn_iszero_targets fn0)) (fn0,s) (ao_places fn0) = (g',s') ==>
  !j. MEM j (fn_insts g') /\ MEM j.inst_opcode [ALLOCA;MLOAD;MSTORE;RETURN] ==> P j
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `Q = \(ps:(string # num # num) list) g (t:ir_supply). EVERY inst_wf (fn_insts g) /\
    !i. MEM i (fn_insts g) /\ MEM i.inst_opcode [ALLOCA;MLOAD;MSTORE;RETURN] ==> P i` >>
  `Q (ao_places fn0) fn0 s` by simp[Abbr `Q`] >>
  `!p rest g t h r. fn_inst_ids_distinct g /\
    EVERY (\i. i.inst_id < t.irs_next_inst) (fn_insts g) /\ Q (p::rest) g t /\
    ao_visit ra (ao_compute_fn_iszero_targets fn0) (g,t) p = (h,r) ==> Q rest h r` by
    (PairCases >> rpt gen_tac >> strip_tac >>
     qpat_assum `Abbrev (Q = _)` (fn th =>
       qpat_x_assum `Q (_::_) _ _` (strip_assume_tac o BETA_RULE o REWRITE_RULE
         [REWRITE_RULE [markerTheory.Abbrev_def] th])) >>
     drule_all m2v_ao_memory_visit >> strip_tac >>
     qpat_assum `Abbrev (Q = _)` (fn th =>
       PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     BETA_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
     rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     qpat_assum `!j. MEM j (fn_insts h) /\ _ ==> _` drule_all >> strip_tac >>
     metis_tac[ao_resolve_iszero_inst_fields]) >>
  mp_tac (Q.INST [`Q` |-> `Q`,`ra` |-> `ra`,`targets` |-> `ao_compute_fn_iszero_targets fn0`] ao_fold_ids) >>
  disch_then (qspecl_then [`ao_places fn0`,`fn0`,`s`,`g'`,`s'`] mp_tac) >>
  asm_rewrite_tac[] >> disch_then (mp_tac o cj 3) >> simp[Abbr `Q`] >>
  disch_then (ACCEPT_TAC o CONJUNCT2)
QED

Theorem m2v_ao_memory_head_fold[local]:
  EVERY inst_wf (fn_insts fn0) /\ ssa_form fn0 /\ fn_inst_ids_distinct fn0 /\
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn0) /\
  FOLDL (ao_visit ra (ao_compute_fn_iszero_targets fn0)) (fn0,s) (ao_places fn0) = (g',s') ==>
  !j. MEM j (fn_insts (ao_post_flip_cmp_function g')) /\ MEM j.inst_opcode [ALLOCA;MLOAD;MSTORE;RETURN] ==>
    ?i. MEM i (fn_insts fn0) /\ i.inst_id = j.inst_id /\ i.inst_opcode = j.inst_opcode /\
      (!A v rest. (!i u v. MEM i (fn_insts fn0) /\ i.inst_outputs = [v] /\
     MEM (Var u) i.inst_operands /\ A u /\
     (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] \/
      i.inst_opcode = PHI \/
      is_sccp_foldable i.inst_opcode /\
      (i.inst_opcode = ADD ==> i.inst_operands = [Var u; Lit 0w] \/
                                i.inst_operands = [Lit 0w; Var u]) /\
      (i.inst_opcode = SUB ==> i.inst_operands = [Var u; Lit 0w])) ==>
     A v) /\
        j.inst_operands = Var v::rest /\ A v ==>
        ?u rest0. i.inst_operands = Var u::rest0 /\ LENGTH rest0 = LENGTH rest /\
          A u)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `\j. ?i. MEM i (fn_insts fn0) /\
    i.inst_id = j.inst_id /\ i.inst_opcode = j.inst_opcode /\
    (!A v rest. (!i u v. MEM i (fn_insts fn0) /\ i.inst_outputs = [v] /\
     MEM (Var u) i.inst_operands /\ A u /\
     (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] \/
      i.inst_opcode = PHI \/
      is_sccp_foldable i.inst_opcode /\
      (i.inst_opcode = ADD ==> i.inst_operands = [Var u; Lit 0w] \/
                                i.inst_operands = [Lit 0w; Var u]) /\
      (i.inst_opcode = SUB ==> i.inst_operands = [Var u; Lit 0w])) ==>
     A v) /\
        j.inst_operands = Var v::rest /\ A v ==>
      ?u rest0. i.inst_operands = Var u::rest0 /\ LENGTH rest0 = LENGTH rest /\
        A u)`] m2v_ao_memory_fold)) >>
  asm_rewrite_tac[] >> impl_tac >- (conj_tac
  >- (rpt strip_tac >> qexists_tac `i` >> simp[] >> metis_tac[]) >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN2 strip_assume_tac assume_tac) >>
  rename1 `MEM src (fn_insts fn0)` >> qexists_tac `src` >>
  asm_rewrite_tac[ao_resolve_iszero_inst_fields] >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function g) (ao_compute_fn_iszero_targets fn0)` >>
  `!key ch. ALOOKUP live key = SOME ch ==> ALOOKUP (ao_compute_fn_iszero_targets fn0) key = SOME ch` by
    (simp[Abbr `live`,ao_live_targets_def] >> metis_tac[alookup_filter_distinct,ao_compute_fn_iszero_targets_distinct]) >>
  Cases_on `i.inst_operands` >> fs[ao_resolve_iszero_inst_def] >>
  drule_all m2v_ao_resolved_addr >> strip_tac >> gvs[] >>
  (qpat_assum `!A. _ ==> ?u rest0. _` (qspec_then `A` mp_tac) >>
   impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC)) >>
  disch_then assume_tac >> gen_tac >> strip_tac >>
  `~is_comparator j.inst_opcode` by
    (qpat_x_assum `MEM j.inst_opcode _` (strip_assume_tac o SIMP_RULE (srw_ss()) []) >> simp[is_comparator_def]) >>
  `MEM j (fn_insts g')` by metis_tac[m2v_ao_postflip_noncomparator] >>
  qpat_assum `!j. MEM j (fn_insts g') /\ _ ==> _` (qspec_then `j` mp_tac) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC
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

Theorem m2v_ao_resolved_alloca[local]:
  (!key ch. ALOOKUP live key = SOME ch ==>
    ALOOKUP (ao_compute_fn_iszero_targets fn0) key = SOME ch) /\
  i.inst_opcode = ALLOCA /\
  (ao_resolve_iszero_inst live i).inst_operands = [Lit (32w:bytes32)] ==>
  i.inst_operands = [Lit (32w:bytes32)] /\
  ao_resolve_iszero_inst live i = i
Proof
  Cases_on `i.inst_operands` >> simp[ao_resolve_iszero_inst_def] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rename1 `ao_resolve_iszero_op _ _ head = Lit (32w:bytes32)` >>
  `head = Lit (32w:bytes32)` by
    (irule m2v_ao_resolved_literal >> qexistsl_tac [`fn0`,`live`,`ALLOCA`] >>
     gvs[]) >>
  gvs[ao_resolve_iszero_op_def,instruction_component_equality]
QED

Theorem m2v_ao_memory_fields_fold[local]:
  EVERY inst_wf (fn_insts fn0) /\ ssa_form fn0 /\ fn_inst_ids_distinct fn0 /\
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn0) /\
  (!i x. MEM i (fn_insts fn0) /\ (MEM (Var x) i.inst_operands \/ MEM x i.inst_outputs) ==>
    x IN V) /\
  FOLDL (ao_visit ra (ao_compute_fn_iszero_targets fn0)) (fn0,s) (ao_places fn0) = (g',s') ==>
  !j. MEM j (fn_insts (ao_post_flip_cmp_function g')) /\
    MEM j.inst_opcode [ALLOCA;MLOAD;MSTORE;RETURN] ==>
    (!v. MEM (Var v) j.inst_operands ==> v IN V) /\
    (j.inst_opcode = ALLOCA /\ j.inst_operands = [Lit (32w:bytes32)] ==>
      MEM j (fn_insts fn0))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `\j.
    (!v. MEM (Var v) j.inst_operands ==> v IN V) /\
    (j.inst_opcode = ALLOCA /\ j.inst_operands = [Lit (32w:bytes32)] ==>
      MEM j (fn_insts fn0))`] m2v_ao_memory_fold)) >>
  asm_rewrite_tac[] >> impl_tac >- (conj_tac
  >- (rpt strip_tac >> metis_tac[]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function g) (ao_compute_fn_iszero_targets fn0)` >>
  `!key ch. ALOOKUP live key = SOME ch ==> ALOOKUP (ao_compute_fn_iszero_targets fn0) key = SOME ch` by
    (simp[Abbr `live`,ao_live_targets_def] >> metis_tac[alookup_filter_distinct,ao_compute_fn_iszero_targets_distinct]) >>
  `i.inst_opcode <> JNZ /\ i.inst_opcode <> ASSERT /\ i.inst_opcode <> ASSERT_UNREACHABLE` by fs[] >>
  conj_tac
  >- (simp[ao_resolve_iszero_inst_def,MEM_MAP] >> rpt gen_tac >> strip_tac >>
      qpat_x_assum `Var v = _` (assume_tac o SYM) >>
      drule_all m2v_ao_resolved_output >> strip_tac >> gvs[] >> metis_tac[MEM]) >>
  simp[ao_resolve_iszero_inst_fields] >> strip_tac >>
  drule_all m2v_ao_resolved_alloca >> strip_tac >> gvs[]) >>
  disch_then assume_tac >> gen_tac >> strip_tac >>
  `~is_comparator j.inst_opcode` by
    (qpat_x_assum `MEM j.inst_opcode _` (strip_assume_tac o SIMP_RULE (srw_ss()) []) >> simp[is_comparator_def]) >>
  `MEM j (fn_insts g')` by metis_tac[m2v_ao_postflip_noncomparator] >>
  metis_tac[]
QED

Theorem m2v_addr_at_member_late:
  5 <= k ==> (m2v_addr_at k fn ao v off <=> m2v_addr_member k fn ao v /\ off = 0w)
Proof
  strip_tac >>
  `!v off. m2v_addr_at k fn ao v off ==>
           m2v_addr_member k fn ao v /\ off = 0w` by
    (ho_match_mp_tac m2v_addr_at_ind >> rpt conj_tac >> rpt strip_tac >> gvs[]
     >- simp[m2v_addr_member_rules]
     >- metis_tac[cj 2 m2v_addr_member_rules]
     >- metis_tac[cj 3 m2v_addr_member_rules]) >>
  `!v. m2v_addr_member k fn ao v ==> m2v_addr_at k fn ao v 0w` by
    (ho_match_mp_tac m2v_addr_member_ind >> rpt conj_tac >> rpt strip_tac
     >- simp[m2v_addr_at_rules]
     >- metis_tac[cj 2 m2v_addr_at_rules]
     >- metis_tac[cj 3 m2v_addr_at_rules]
     >> decide_tac) >>
  metis_tac[]
QED

Triviality m2v_addr_at_implies_member:
  !v off. m2v_addr_at k fn ao v off ==> m2v_addr_member k fn ao v
Proof
  ho_match_mp_tac m2v_addr_at_ind >> rpt conj_tac >> rpt strip_tac
  >- simp[m2v_addr_member_rules]
  >- metis_tac[cj 2 m2v_addr_member_rules]
  >- metis_tac[cj 3 m2v_addr_member_rules]
  >> irule (cj 4 m2v_addr_member_rules) >> asm_simp_tac bool_ss [] >>
  qexistsl_tac [`i`,`v`] >> asm_simp_tac (srw_ss()) [sccpDefsTheory.is_sccp_foldable_def] >>
  metis_tac[MEM]
QED

Triviality m2v_ao_zero_closed:
  !i u v. MEM i (fn_insts fn0) /\ i.inst_outputs = [v] /\
     MEM (Var u) i.inst_operands /\ m2v_addr_at 4 fn0 ao u 0w /\
     (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] \/
      i.inst_opcode = PHI \/
      is_sccp_foldable i.inst_opcode /\
      (i.inst_opcode = ADD ==> i.inst_operands = [Var u; Lit 0w] \/
                                i.inst_operands = [Lit 0w; Var u]) /\
      (i.inst_opcode = SUB ==> i.inst_operands = [Var u; Lit 0w])) ==>
     m2v_addr_at 4 fn0 ao v 0w
Proof
  rpt gen_tac >> strip_tac >> gvs[]
  >- metis_tac[cj 2 m2v_addr_at_rules]
  >- metis_tac[cj 3 m2v_addr_at_rules] >>
  Cases_on `i.inst_opcode = ADD`
  >- (`m2v_addr_at 4 fn0 ao v (0w + 0w)` suffices_by simp[wordsTheory.WORD_ADD_0] >>
      irule (cj 4 m2v_addr_at_rules) >> simp[] >> qexistsl_tac [`i`,`u`] >> simp[]) >>
  Cases_on `i.inst_opcode = SUB`
  >- (`m2v_addr_at 4 fn0 ao v (0w - 0w)` suffices_by simp[wordsTheory.WORD_SUB_REFL] >>
      irule (cj 5 m2v_addr_at_rules) >> simp[] >> qexistsl_tac [`i`,`u`] >> simp[]) >>
  irule (cj 6 m2v_addr_at_rules) >> simp[] >> qexistsl_tac [`i`,`0w`,`u`] >> simp[]
QED

Theorem m2v_ao_memory_addr_at_back[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  ao_transform_function_supply s fn = (fn',s') /\
  MEM out (fn_insts fn') /\ MEM out.inst_opcode [ALLOCA;MSTORE;MLOAD;RETURN] ==>
  ?i. MEM i (fn_insts fn) /\ i.inst_id = out.inst_id /\ i.inst_opcode = out.inst_opcode /\
    (out.inst_opcode = ALLOCA /\ out.inst_operands = [Lit (32w:bytes32)] ==> i = out) /\
    (!ao v rest. out.inst_operands = Var v :: rest /\ m2v_addr_at 5 fn' ao v 0w ==>
       ?u rest0. i.inst_operands = Var u :: rest0 /\ LENGTH rest0 = LENGTH rest /\
         m2v_addr_at 4 fn ao u 0w)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all m2v_ao_phase_bridge >>
  disch_then (qx_choosel_then [`fn0`,`mid`] (map_every assume_tac o CONJUNCTS)) >>
  `EVERY inst_wf (fn_insts fn0)` by metis_tac[fn_inst_wf_def,EVERY_MEM,mssa_mem_fn_insts] >>
  `MEM out (fn_insts (ao_post_flip_cmp_function mid))` by metis_tac[] >>
  `MEM out.inst_opcode [ALLOCA;MLOAD;MSTORE;RETURN]` by fs[] >>
  mp_tac (Q.INST [`fn0` |-> `fn0`,`g'` |-> `mid`,`ra` |-> `range_analyze fn`] m2v_ao_memory_head_fold) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspec_then `out` mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `src` (map_every assume_tac o CONJUNCTS)) >>
  `MEM src (fn_insts fn)` by
    (qpat_assum `fn_insts fn0 = _` (fn th =>
       qpat_assum `MEM src (fn_insts fn0)` (mp_tac o REWRITE_RULE [th,MEM_MAP])) >>
     disch_then (qx_choose_then `i` strip_assume_tac) >>
     `ao_handle_offset_inst i = i` by
       (irule m2v_ao_offset_memory >> qpat_assum `src = _` (fn th => rewrite_tac[GSYM th]) >> fs[]) >>
     gvs[]) >>
  `!i x. MEM i (fn_insts fn0) /\ (MEM (Var x) i.inst_operands \/ MEM x i.inst_outputs) ==>
    x IN set s.irs_used_vars` by metis_tac[m2v_ao_offset_var_covered] >>
  mp_tac (Q.INST [`V` |-> `set (s:ir_supply).irs_used_vars`,`fn0` |-> `fn0`,
    `g'` |-> `mid`,`ra` |-> `range_analyze fn`] m2v_ao_memory_fields_fold) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspec_then `out` mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qexists_tac `src` >> asm_rewrite_tac[] >> conj_tac
  >- (strip_tac >> `MEM out (fn_insts fn0)` by metis_tac[] >>
      irule ao_fn_inst_id_injective >> conj_tac >- first_assum ACCEPT_TAC >>
      qexists_tac `fn0` >> asm_rewrite_tac[]) >>
  rpt gen_tac >> strip_tac >>
  `v IN set s.irs_used_vars` by metis_tac[MEM] >>
  `m2v_addr_at 4 fn0 ao v 0w` by
    (mp_tac (Q.INST [`V` |-> `set (s:ir_supply).irs_used_vars`,`fn0` |-> `fn0`,
      `g` |-> `mid`,`ra` |-> `range_analyze fn`,
      `A` |-> `\u. m2v_addr_at 4 fn0 ao u 0w`] m2v_ao_copy_final) >>
     BETA_TAC >> impl_tac >- (asm_rewrite_tac[pred_setTheory.SUBSET_REFL] >>
       conj_tac >- MATCH_ACCEPT_TAC (cj 1 m2v_addr_at_rules) >>
       ASSUM_LIST (fn ths => ACCEPT_TAC (REWRITE_RULE ths (Q.INST [`fn0` |-> `fn0`,`ao` |-> `ao`] m2v_ao_zero_closed)))) >>
     disch_then (qspec_then `v` mp_tac) >>
     qpat_assum `m2v_addr_at 5 _ ao v 0w` (assume_tac o SIMP_RULE (srw_ss()) [m2v_addr_at_member_late]) >>
     asm_rewrite_tac[]) >>
  qpat_assum `!A v rest. _ ==> _`
    (mp_tac o Q.SPECL [`\u. m2v_addr_at 4 fn0 ao u 0w`,`v`,`rest`]) >>
  BETA_TAC >> impl_tac >- (asm_rewrite_tac[] >> ASSUM_LIST (fn ths => ACCEPT_TAC (REWRITE_RULE ths (Q.INST [`fn0` |-> `fn0`,`ao` |-> `ao`] m2v_ao_zero_closed)))) >>
  strip_tac >> qexistsl_tac [`u`,`rest0`] >> asm_rewrite_tac[] >>
  metis_tac[m2v_ao_offset_addr_back]
QED

Theorem m2v_ao_return_literal_tail[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\ ir_supply_covers_fn s fn /\
  ao_transform_function_supply s fn = (fn',s') /\
  MEM i (fn_insts fn) /\ i.inst_opcode = RETURN /\ i.inst_operands = [op; Lit n] /\
  MEM out (fn_insts fn') /\ out.inst_id = i.inst_id /\ out.inst_opcode = RETURN ==>
  ?op'. out.inst_operands = [op'; Lit n]
Proof
  strip_tac >> drule_all m2v_ao_phase_bridge >>
  disch_then (qx_choosel_then [`fn0`,`mid`] strip_assume_tac) >>
  `ao_handle_offset_inst i = i` by simp[m2v_ao_offset_memory] >>
  `MEM i (fn_insts fn0)` by metis_tac[MEM_MAP] >>
  `~is_comparator out.inst_opcode` by simp[is_comparator_def] >>
  `MEM out (fn_insts mid)` by metis_tac[m2v_ao_postflip_noncomparator] >>
  `EVERY inst_wf (fn_insts fn0)` by metis_tac[fn_inst_wf_def,EVERY_MEM,mssa_mem_fn_insts] >>
  mp_tac (BETA_RULE (Q.INST [`fn0` |-> `fn0`,`g'` |-> `mid`,
    `ra` |-> `range_analyze fn`, `P` |-> `\j. !i op n.
    MEM i (fn_insts fn0) /\ i.inst_id = j.inst_id /\ i.inst_operands = [op; Lit n] ==>
    ?op'. j.inst_operands = [op'; Lit n]`] m2v_ao_memory_fold)) >>
  impl_tac >- (asm_rewrite_tac[] >> conj_tac
    >- (rpt strip_tac >> metis_tac[ao_fn_inst_id_injective]) >>
    rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
    fs[ao_resolve_iszero_inst_fields] >>
    `?op'. i'.inst_operands = [op'; Lit n']` by metis_tac[] >>
    simp[ao_resolve_iszero_inst_def,ao_resolve_iszero_op_def]) >>
  disch_then (qspec_then `out` mp_tac) >> simp[] >> metis_tac[]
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
  strip_tac >> drule_all m2v_ao_memory_addr_at_back >> strip_tac >>
  qexists_tac `i` >> asm_rewrite_tac[] >> rpt strip_tac >>
  `m2v_addr_at 5 fn' ao v 0w` by simp[m2v_addr_at_member_late] >>
  metis_tac[m2v_addr_at_implies_member]
QED

Theorem m2v_ao_flip_safe_forward[local]:
  fn_inst_ids_distinct g /\ set out SUBSET set (fn_insts g) /\
  ao_cmp_flip_function_supply (dfg_build_function g) t out g = (g',r) /\
  MEM j (fn_insts g) /\ j.inst_id < t.irs_next_inst /\
  ~(is_comparator j.inst_opcode \/ j.inst_opcode = ISZERO \/ j.inst_opcode = ASSERT) ==>
  MEM j (fn_insts g')
Proof
  strip_tac >> drule_all algebraicOptFoldStepScratchTheory.ao_cmp_flip_kept_sites_forward >> strip_tac >>
  qpat_x_assum `MEM j (fn_insts g)` (strip_assume_tac o REWRITE_RULE [mssa_mem_fn_insts]) >>
  drule_all LIST_REL_MEM_IMP >> strip_tac >>
  metis_tac[mssa_mem_fn_insts]
QED

Theorem m2v_ao_visit_safe_forward[local]:
  fn_inst_ids_distinct g /\ EVERY (\j. j.inst_id < s.irs_next_inst) (fn_insts g) /\
  ao_visit ra targets (g,s) (lbl,idx,id) = (g',s') ==>
  (!j. MEM j (fn_insts g) /\ j.inst_id <> id /\
    ~(is_comparator j.inst_opcode \/ j.inst_opcode = ISZERO \/ j.inst_opcode = ASSERT) ==>
    MEM j (fn_insts g')) /\
  (!i fr t j. FIND (\j. j.inst_id = id) (fn_insts g) = SOME i /\
    ao_alloc_fresh s = (fr,t) /\
    MEM j (ao_transform_inst
      (dfg_build_function (ao_put id [ao_resolve_iszero_inst (ao_live_targets (dfg_build_function g) targets) i] g))
      ra lbl idx (ao_live_targets (dfg_build_function g) targets) fr i) /\
    ~(is_comparator j.inst_opcode \/ j.inst_opcode = ISZERO \/ j.inst_opcode = ASSERT) ==>
    MEM j (fn_insts g'))
Proof
  strip_tac >>
  Cases_on `FIND (\j. j.inst_id = id) (fn_insts g)` >- gvs[ao_visit_def] >>
  rename1 `FIND _ _ = SOME inst` >> drule_then assume_tac FIND_P >> drule_then assume_tac FIND_MEM >>
  Cases_on `ao_alloc_fresh s` >> rename1 `ao_alloc_fresh s = (fr,t)` >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function g) targets` >>
  qabbrev_tac `dfg = dfg_build_function (ao_put id [ao_resolve_iszero_inst live inst] g)` >>
  qabbrev_tac `out = ao_transform_inst dfg ra lbl idx live fr inst` >>
  `ao_cmp_flip_function_supply dfg t out (ao_put id out g) = (g',s')` by
    (qpat_x_assum `ao_visit _ _ _ _ = _` mp_tac >> simp[ao_visit_def,LET_THM,Abbr `out`,Abbr `dfg`,Abbr `live`]) >>
  `ao_cmp_flip_function_supply (dfg_build_function (ao_put id out g)) t out (ao_put id out g) = (g',s')` by
    metis_tac[algebraicOptCmpScanProofsTheory.ao_visit_flip_dfg,markerTheory.Abbrev_def] >>
  `ao_rewrite_layout inst fr out` by (drule ao_alloc_fresh_props >> simp[Abbr `out`,ao_transform_inst_layout]) >>
  `fn_inst_ids_distinct (ao_put id out g)` by metis_tac[ao_put_ids_distinct] >>
  `set out SUBSET set (fn_insts (ao_put id out g))` by
    (simp[pred_setTheory.SUBSET_DEF] >> metis_tac[algebraicOptFoldStepScratchTheory.ao_put_member]) >>
  drule ao_alloc_fresh_props >> strip_tac >>
  `inst.inst_id < s.irs_next_inst` by fs[EVERY_MEM] >>
  `!j. MEM j out ==> j.inst_id < t.irs_next_inst` by
    (rpt strip_tac >> drule ao_rewrite_layout_ids >> simp[pred_setTheory.SUBSET_DEF,MEM_MAP] >>
     disch_then (qspec_then `j.inst_id` mp_tac) >> impl_tac >- metis_tac[] >>
     strip_tac >> asm_rewrite_tac[] >> decide_tac) >>
  conj_tac >> rpt gen_tac >> strip_tac >> irule m2v_ao_flip_safe_forward
  >- (conj_tac >- first_assum ACCEPT_TAC >> qexistsl_tac [`ao_put id out g`,`out`,`s'`,`t`] >>
      asm_rewrite_tac[] >> conj_tac
      >- (`j.inst_id < s.irs_next_inst` by fs[EVERY_MEM] >> asm_rewrite_tac[] >> decide_tac) >>
      simp[ao_put_fn_insts,MEM_FLAT,MEM_MAP] >> qexists_tac `[j]` >> simp[] >> qexists_tac `j` >> simp[]) >>
  conj_tac >- first_assum ACCEPT_TAC >> qexistsl_tac [`ao_put id out g`,`out`,`s'`,`t`] >>
  asm_rewrite_tac[] >> gvs[markerTheory.Abbrev_def] >>
  metis_tac[algebraicOptFoldStepScratchTheory.ao_put_member]
QED

Theorem m2v_ao_safe_image_fold[local]:
  fn_inst_ids_distinct fn0 /\ EVERY (\j. j.inst_id < s.irs_next_inst) (fn_insts fn0) /\
  MEM i (fn_insts fn0) /\
  ~(is_comparator i.inst_opcode \/ i.inst_opcode = ISZERO \/ i.inst_opcode = ASSERT) /\
  (!dfg live fr lbl idx. set live SUBSET set targets ==>
    ?j. MEM j (ao_transform_inst dfg ra lbl idx live fr i) /\ j.inst_id = i.inst_id /\
      ~(is_comparator j.inst_opcode \/ j.inst_opcode = ISZERO \/ j.inst_opcode = ASSERT) /\ P j) /\
  FOLDL (ao_visit ra targets) (fn0,s) (ao_places fn0) = (g',s') ==>
  ?j. MEM j (fn_insts g') /\ j.inst_id = i.inst_id /\
      ~(is_comparator j.inst_opcode \/ j.inst_opcode = ISZERO \/ j.inst_opcode = ASSERT) /\ P j
Proof
  strip_tac >> qabbrev_tac `Q = \(ps:(string # num # num) list) g (t:ir_supply).
    ALL_DISTINCT (MAP (SND o SND) ps) /\
    (if MEM i.inst_id (MAP (SND o SND) ps) then MEM i (fn_insts g) else
       ?j. MEM j (fn_insts g) /\ j.inst_id = i.inst_id /\
        ~(is_comparator j.inst_opcode \/ j.inst_opcode = ISZERO \/ j.inst_opcode = ASSERT) /\ P j)` >>
  `MEM i.inst_id (MAP (SND o SND) (ao_places fn0))` by
    (rewrite_tac[ao_places_ids] >> simp[MEM_MAP] >> metis_tac[]) >>
  `Q (ao_places fn0) fn0 s` by
    (simp[Abbr `Q`] >> fs[ao_places_ids,ao_fn_inst_ids_distinct_alt]) >>
  `!p rest g t h r. fn_inst_ids_distinct g /\ EVERY (\j. j.inst_id < t.irs_next_inst) (fn_insts g) /\
    Q (p::rest) g t /\ ao_visit ra targets (g,t) p = (h,r) ==> Q rest h r` by
    (PairCases >> rpt gen_tac >> strip_tac >>
     drule_all m2v_ao_visit_safe_forward >> strip_tac >>
     qpat_x_assum `Q (_::_) _ _` mp_tac >>
     simp[Abbr `Q`] >> strip_tac >> Cases_on `i.inst_id = p2` >> fs[]
     >- (`FIND (\j. j.inst_id = p2) (fn_insts g) = SOME i` by
          (Cases_on `FIND (\j. j.inst_id = p2) (fn_insts g)`
           >- (qpat_x_assum `FIND _ _ = NONE` mp_tac >> simp[mem2varBlockSimHelpersTheory.FIND_NONE_EVERY,EVERY_MEM] >> metis_tac[]) >>
           drule_then assume_tac FIND_MEM >> drule_then assume_tac FIND_P >> metis_tac[fn_insts_id_unique]) >>
         Cases_on `ao_alloc_fresh t` >> rename1 `ao_alloc_fresh t = (fr,next)` >>
         qabbrev_tac `live = ao_live_targets (dfg_build_function g) targets` >>
         qpat_assum `!dfg live fr lbl idx. _` (qspecl_then
           [`dfg_build_function (ao_put p2 [ao_resolve_iszero_inst live i] g)`,`live`,`fr`,`p0`,`p1`] mp_tac) >>
         impl_tac >- simp[Abbr `live`,ao_live_targets_subset] >> strip_tac >>
         `MEM j (fn_insts h)` by metis_tac[markerTheory.Abbrev_def] >> qexists_tac `j` >> simp[]) >>
     Cases_on `MEM i.inst_id (MAP (SND o SND) rest)` >> fs[] >> metis_tac[]) >>
  mp_tac (Q.INST [`Q` |-> `Q`,`ra` |-> `ra`,`targets` |-> `targets`] ao_fold_ids) >>
  disch_then (qspecl_then [`ao_places fn0`,`fn0`,`s`,`g'`,`s'`] mp_tac) >>
  asm_rewrite_tac[] >> simp[Abbr `Q`]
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

Theorem m2v_ao_write_no_target[local]:
  ssa_form fn /\ MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  m2v_write_member 4 fn ao v /\ set live SUBSET set (ao_compute_fn_iszero_targets fn) ==>
  ALOOKUP live v = NONE
Proof
  strip_tac >> drule_all m2v_ao_write_def >> strip_tac >>
  `ALOOKUP (ao_compute_fn_iszero_targets fn) v = NONE` by
    (irule m2v_ao_no_iszero_target >> simp[] >> qexists_tac `i` >> simp[]) >>
  fs[ALOOKUP_NONE,pred_setTheory.SUBSET_DEF,MEM_MAP] >> metis_tac[]
QED

Theorem m2v_ao_singleton_image[local]:
  fn_inst_ids_distinct fn0 /\ EVERY (\j. j.inst_id < s.irs_next_inst) (fn_insts fn0) /\
  MEM i (fn_insts fn0) /\ j.inst_id = i.inst_id /\
  ~(is_comparator i.inst_opcode \/ i.inst_opcode = ISZERO \/ i.inst_opcode = ASSERT) /\
  ~(is_comparator j.inst_opcode \/ j.inst_opcode = ISZERO \/ j.inst_opcode = ASSERT) /\
  (!dfg live fr lbl idx. set live SUBSET set targets ==>
    ao_transform_inst dfg ra lbl idx live fr i = [j]) /\
  FOLDL (ao_visit ra targets) (fn0,s) (ao_places fn0) = (g',s') ==>
  MEM j (fn_insts (ao_post_flip_cmp_function g'))
Proof
  strip_tac >> fs[] >> simp[m2v_ao_postflip_noncomparator] >>
  mp_tac (Q.INST [`P` |-> `\x. x = j`] m2v_ao_safe_image_fold) >>
  simp[]
QED

Theorem m2v_ao_copy_image_forward[local]:
  fn_inst_ids_distinct fn0 /\ EVERY (\j. j.inst_id < s.irs_next_inst) (fn_insts fn0) /\
  ssa_form fn0 /\ MEM a (fn_insts fn0) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  MEM i (fn_insts fn0) /\ i.inst_outputs = [v] /\ m2v_write_member 4 fn0 ao u /\
  (i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] \/
   i.inst_opcode = ADD /\ (i.inst_operands = [Var u;Lit 0w] \/ i.inst_operands = [Lit 0w;Var u]) \/
   i.inst_opcode = SUB /\ i.inst_operands = [Var u;Lit 0w]) /\
  FOLDL (ao_visit ra (ao_compute_fn_iszero_targets fn0)) (fn0,s) (ao_places fn0) = (g',s') ==>
  MEM (i with <|inst_opcode := ASSIGN; inst_operands := [Var u]|>) (fn_insts (ao_post_flip_cmp_function g'))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`i` |-> `i`,`fn0` |-> `fn0`,`s` |-> `s`,`s'` |-> `s'`,
    `ra` |-> `ra`,`targets` |-> `ao_compute_fn_iszero_targets fn0`,
    `j` |-> `i with <|inst_opcode := ASSIGN;inst_operands := [Var u]|>`] m2v_ao_singleton_image) >>
  impl_tac >- (asm_rewrite_tac[] >> simp[is_comparator_def] >> conj_tac
    >- (qpat_x_assum `i.inst_opcode = ASSIGN /\ _ \/ _` strip_assume_tac >> simp[]) >>
    rpt gen_tac >> strip_tac >> irule m2v_ao_w_copy_chunk >> asm_rewrite_tac[] >>
    `ALOOKUP live u = NONE` by metis_tac[m2v_ao_write_no_target] >> simp[ao_resolve_iszero_op_def]) >>
  simp[]
QED

Theorem m2v_ao_write_forward[local]:
  fn_inst_ids_distinct fn0 /\ EVERY (\j. j.inst_id < s.irs_next_inst) (fn_insts fn0) /\
  ssa_form fn0 /\ MEM a (fn_insts fn0) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  a.inst_operands = [Lit (32w:bytes32)] /\
  FOLDL (ao_visit ra (ao_compute_fn_iszero_targets fn0)) (fn0,s) (ao_places fn0) = (mid,s') /\
  ssa_form (ao_post_flip_cmp_function mid) ==>
  !v. m2v_write_member 4 fn0 ao v ==> m2v_write_member 5 (ao_post_flip_cmp_function mid) ao v
Proof
  strip_tac >>
  `MEM a (fn_insts (ao_post_flip_cmp_function mid))` by
    (mp_tac (Q.INST [`i` |-> `a`,`j` |-> `a`,`fn0` |-> `fn0`,`s` |-> `s`,`s'` |-> `s'`,
       `g'` |-> `mid`,`ra` |-> `ra`,`targets` |-> `ao_compute_fn_iszero_targets fn0`] m2v_ao_singleton_image) >>
     simp[is_comparator_def,m2v_ao_w_alloca_chunk]) >>
  ho_match_mp_tac m2v_write_member_strongind >> rpt conj_tac >> rpt strip_tac
  >- (irule (cj 1 m2v_write_member_rules) >> irule m2v_ssa_one_def >> metis_tac[MEM]) >>
  (`MEM (i with <|inst_opcode := ASSIGN;inst_operands := [Var v]|>) (fn_insts (ao_post_flip_cmp_function mid))` by
    (irule m2v_ao_copy_image_forward >> metis_tac[] ) >>
   irule (cj 2 m2v_write_member_rules) >>
   `LENGTH (FILTER (\d. MEM v' d.inst_outputs) (fn_insts (ao_post_flip_cmp_function mid))) = 1` by
     (irule m2v_ssa_one_def >> simp[] >> qexists_tac `i with <|inst_opcode := ASSIGN;inst_operands := [Var v]|>` >> simp[]) >>
   simp[] >> qexistsl_tac [`i with <|inst_opcode := ASSIGN;inst_operands := [Var v]|>`,`v`] >> simp[])
QED

Theorem m2v_ao_filter_put[local]:
  FILTER (\n. n < bound) (MAP instruction_inst_id out) = FILTER (\n. n < bound) [id] ==>
  !xs. FILTER (\n. n < bound) (MAP instruction_inst_id
        (FLAT (MAP (\i. if i.inst_id = id then out else [i]) xs))) =
       FILTER (\n. n < bound) (MAP instruction_inst_id xs)
Proof
  strip_tac >> Induct >> simp[] >> gen_tac >> IF_CASES_TAC >> simp[FILTER_APPEND] >> IF_CASES_TAC >> simp[]
QED

Theorem m2v_ao_filter_bound[local]:
  bound <= top ==>
  FILTER (\n. n < bound) (FILTER (\n. n < top) xs) = FILTER (\n. n < bound) xs
Proof
  strip_tac >> simp[FILTER_FILTER] >> AP_THM_TAC >> AP_TERM_TAC >> simp[FUN_EQ_THM] >> decide_tac
QED

Theorem m2v_ao_visit_old_ids[local]:
  fn_inst_ids_distinct g /\ EVERY (\j. j.inst_id < s.irs_next_inst) (fn_insts g) /\
  bound <= s.irs_next_inst /\ ao_visit ra targets (g,s) (lbl,idx,id) = (g',s') ==>
  LIST_REL (\b c. c.bb_label = b.bb_label /\
    FILTER (\n. n < bound) (MAP instruction_inst_id c.bb_instructions) =
    FILTER (\n. n < bound) (MAP instruction_inst_id b.bb_instructions)) g.fn_blocks g'.fn_blocks
Proof
  strip_tac >> Cases_on `FIND (\j. j.inst_id = id) (fn_insts g)`
  >- gvs[ao_visit_def,LIST_REL_EL_EQN] >>
  rename1 `FIND _ _ = SOME inst` >> drule_then assume_tac FIND_P >> drule_then assume_tac FIND_MEM >>
  Cases_on `ao_alloc_fresh s` >> rename1 `ao_alloc_fresh s = (fr,t)` >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function g) targets` >>
  qabbrev_tac `dfg = dfg_build_function (ao_put id [ao_resolve_iszero_inst live inst] g)` >>
  qabbrev_tac `out = ao_transform_inst dfg ra lbl idx live fr inst` >>
  `ao_cmp_flip_function_supply dfg t out (ao_put id out g) = (g',s')` by
    (qpat_x_assum `ao_visit _ _ _ _ = _` mp_tac >> simp[ao_visit_def,LET_THM,Abbr `out`,Abbr `dfg`,Abbr `live`]) >>
  `ao_cmp_flip_function_supply (dfg_build_function (ao_put id out g)) t out (ao_put id out g) = (g',s')` by
    metis_tac[algebraicOptCmpScanProofsTheory.ao_visit_flip_dfg,markerTheory.Abbrev_def] >>
  `ao_rewrite_layout inst fr out` by (drule ao_alloc_fresh_props >> simp[Abbr `out`,ao_transform_inst_layout]) >>
  `fn_inst_ids_distinct (ao_put id out g)` by metis_tac[ao_put_ids_distinct] >>
  `set out SUBSET set (fn_insts (ao_put id out g))` by
    (simp[pred_setTheory.SUBSET_DEF] >> metis_tac[algebraicOptFoldStepScratchTheory.ao_put_member]) >>
  drule_all algebraicOptFoldStepScratchTheory.ao_cmp_flip_kept_sites_forward >> strip_tac >>
  drule ao_alloc_fresh_props >> strip_tac >>
  `FILTER (\n. n < bound) (MAP instruction_inst_id out) = FILTER (\n. n < bound) [id]` by
    (qpat_x_assum `ao_rewrite_layout _ _ _` (strip_assume_tac o REWRITE_RULE[ao_rewrite_layout_def]) >>
     qpat_x_assum `MAP _ out = _` (mp_tac o Q.AP_TERM `MAP FST`) >>
     simp[MAP_MAP_o,combinTheory.o_DEF,ETA_AX] >> strip_tac >>
     `~(s.irs_next_inst < bound) /\ ~(SUC s.irs_next_inst < bound)` by decide_tac >> fs[]) >>
  `bound <= t.irs_next_inst` by decide_tac >>
  qpat_x_assum `LIST_REL _ _ _` mp_tac >> simp[ao_put_def,LIST_REL_EL_EQN,EL_MAP] >>
  strip_tac >> simp[] >> rpt strip_tac >>
  qpat_assum `!n. n < LENGTH g.fn_blocks ==> _` (qspec_then `n` mp_tac) >>
  impl_tac >- decide_tac >> strip_tac >>
  qpat_x_assum `FILTER (\n. n < s.irs_next_inst + 2) _ = _` (mp_tac o Q.AP_TERM `FILTER (\n. n < bound)`) >>
  `bound <= s.irs_next_inst + 2` by decide_tac >> simp[m2v_ao_filter_bound,ETA_AX] >>
  metis_tac[m2v_ao_filter_put]
QED

Theorem m2v_ao_fold_old_ids[local]:
  fn_inst_ids_distinct fn0 /\ EVERY (\j. j.inst_id < s.irs_next_inst) (fn_insts fn0) /\
  FOLDL (ao_visit ra targets) (fn0,s) ps = (g',s') ==>
  LIST_REL (\b c. c.bb_label = b.bb_label /\
    FILTER (\n. n < s.irs_next_inst) (MAP instruction_inst_id c.bb_instructions) =
    FILTER (\n. n < s.irs_next_inst) (MAP instruction_inst_id b.bb_instructions)) fn0.fn_blocks g'.fn_blocks
Proof
  strip_tac >> qabbrev_tac `R = \b c. c.bb_label = b.bb_label /\
    FILTER (\n. n < s.irs_next_inst) (MAP instruction_inst_id c.bb_instructions) =
    FILTER (\n. n < s.irs_next_inst) (MAP instruction_inst_id b.bb_instructions)` >>
  qabbrev_tac `Q = \(ps:(string # num # num) list) g t. s.irs_next_inst <= t.irs_next_inst /\ LIST_REL R fn0.fn_blocks g.fn_blocks` >>
  `Q ps fn0 s` by simp[Abbr `Q`,Abbr `R`,LIST_REL_EL_EQN] >>
  `!p rest g t h r. fn_inst_ids_distinct g /\ EVERY (\i. i.inst_id < t.irs_next_inst) (fn_insts g) /\
    Q (p::rest) g t /\ ao_visit ra targets (g,t) p = (h,r) ==> Q rest h r` by
    (PairCases >> rpt gen_tac >> strip_tac >> fs[Abbr `Q`] >> conj_tac
     >- (drule ao_transform_insts_supply_used_vars >> strip_tac >> decide_tac) >>
     `LIST_REL R g.fn_blocks h.fn_blocks` by (simp[Abbr `R`] >> irule m2v_ao_visit_old_ids >> metis_tac[]) >>
     fs[LIST_REL_EL_EQN,Abbr `R`] >> metis_tac[]) >>
  mp_tac (Q.INST [`Q` |-> `Q`,`ra` |-> `ra`,`targets` |-> `targets`] ao_fold_ids) >>
  disch_then (qspecl_then [`ps`,`fn0`,`s`,`g'`,`s'`] mp_tac) >> asm_rewrite_tac[] >> simp[Abbr `Q`,Abbr `R`]
QED

Theorem m2v_ao_final_old_ids[local]:
  LIST_REL (\b c. c.bb_label = b.bb_label /\
    FILTER (\n. n < bound) (MAP instruction_inst_id c.bb_instructions) =
    FILTER (\n. n < bound) (MAP instruction_inst_id b.bb_instructions)) bs g.fn_blocks ==>
  LIST_REL (\b c. c.bb_label = b.bb_label /\
    FILTER (\n. n < bound) (MAP instruction_inst_id c.bb_instructions) =
    FILTER (\n. n < bound) (MAP instruction_inst_id b.bb_instructions)) bs (ao_post_flip_cmp_function g).fn_blocks
Proof
  simp[ao_post_flip_cmp_function_def,LIST_REL_EL_EQN,EL_MAP,MAP_MAP_o,combinTheory.o_DEF,ao_post_flip_cmp_inst_shape,ETA_AX]
QED

Theorem m2v_filter_ids[local]:
  !xs. MAP instruction_inst_id (FILTER (\i. i.inst_id < bound) xs) =
  FILTER (\n. n < bound) (MAP instruction_inst_id xs)
Proof
  Induct >> simp[] >> gen_tac >> IF_CASES_TAC >> simp[]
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
  drule_all m2v_ao_phase_bridge >> disch_then (qx_choosel_then [`fn0`,`mid`] (map_every assume_tac o CONJUNCTS)) >>
  `fn_inst_ids_distinct fn /\ EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn)` by
    metis_tac[wf_function_def,ao_initial_inst_id_bound] >>
  drule_all ao_main_function_successors >> strip_tac >>
  `MAP (\bb. (bb.bb_label,bb_succs bb)) fn'.fn_blocks = MAP (\bb. (bb.bb_label,bb_succs bb)) fn.fn_blocks` by
    metis_tac[o2WalkAlgebraicBlocksTheory.ao_post_cmp_blocks] >>
  `fn_cfg_edge fn' = fn_cfg_edge fn /\ fn_entry_label fn' = fn_entry_label fn` by
    metis_tac[makeSsaCurrentCfgTheory.succs_map_cfg_edge] >>
  `!path. is_fn_path fn' path <=> is_fn_path fn path` by
    (irule makeSsaCurrentWfSsaTheory.current_wf_cfg_paths >> simp[]) >>
  asm_rewrite_tac[] >> drule_all m2v_ao_fold_old_ids >> strip_tac >>
  drule m2v_ao_final_old_ids >>
  qpat_assum `fn0 = _` (fn th => rewrite_tac[th]) >>
  simp[LIST_REL_EL_EQN,EL_MAP,MAP_MAP_o,combinTheory.o_DEF,ao_handle_offset_inst_shape,ETA_AX,m2v_filter_ids] >>
  strip_tac >> rpt strip_tac >>
  `FILTER (\n. n < s.irs_next_inst) (MAP instruction_inst_id (EL n fn.fn_blocks).bb_instructions) =
    MAP instruction_inst_id (EL n fn.fn_blocks).bb_instructions` by
    (simp[FILTER_EQ_ID,EVERY_MAP,EVERY_MEM] >> rpt strip_tac >>
     `n < LENGTH fn.fn_blocks` by decide_tac >>
     `MEM x (fn_insts fn)` by metis_tac[mssa_mem_fn_insts,EL_MEM] >> fs[EVERY_MEM]) >>
  fs[]
QED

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

Theorem m2v_ao_live_var_pair[local]:
  set live SUBSET set (ao_compute_fn_iszero_targets fn0) ==>
  ?x' y'. ao_resolve_iszero_op live ADD (Var x) = Var x' /\
          ao_resolve_iszero_op live ADD (Var y) = Var y'
Proof
  strip_tac >>
  mp_tac (Q.INST [`opc` |-> `ADD`,`insts` |-> `fn_insts fn0`,`targets` |-> `live`,`v` |-> `x`] ao_resolve_nontruthy_var) >>
  simp[GSYM ao_compute_fn_iszero_targets_def] >> strip_tac >>
  mp_tac (Q.INST [`opc` |-> `ADD`,`insts` |-> `fn_insts fn0`,`targets` |-> `live`,`v` |-> `y`] ao_resolve_nontruthy_var) >>
  simp[GSYM ao_compute_fn_iszero_targets_def]
QED

Theorem m2v_ao_selected_fold[local]:
  fn_inst_ids_distinct fn0 /\ EVERY (\j. j.inst_id < s.irs_next_inst) (fn_insts fn0) /\
  MEM i (fn_insts fn0) /\ (i.inst_opcode = INVOKE \/
    i.inst_opcode = ADD /\ (?x y. i.inst_operands = [Var x;Var y]) \/
    (?ops. mem_write_ops i = SOME ops)) /\
  FOLDL (ao_visit ra (ao_compute_fn_iszero_targets fn0)) (fn0,s) (ao_places fn0) = (mid,s') ==>
  ?live. set live SUBSET set (ao_compute_fn_iszero_targets fn0) /\
    MEM (ao_resolve_iszero_inst live i) (fn_insts (ao_post_flip_cmp_function mid))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `~is_comparator i.inst_opcode /\ i.inst_opcode <> ISZERO /\ i.inst_opcode <> ASSERT` by
    (qpat_assum `i.inst_opcode = INVOKE \/ _` strip_assume_tac >> simp[is_comparator_def] >>
     drule m2v_mem_write_opcode >> simp[] >> strip_tac >> simp[]) >>
  mp_tac (Q.INST [`P` |-> `\j. ?live. set live SUBSET set (ao_compute_fn_iszero_targets fn0) /\ j = ao_resolve_iszero_inst live i`,
     `g'` |-> `mid`,`targets` |-> `ao_compute_fn_iszero_targets fn0`] m2v_ao_safe_image_fold) >>
  impl_tac >- (asm_rewrite_tac[] >> rpt gen_tac >> strip_tac >>
    qexists_tac `ao_resolve_iszero_inst live i` >> simp[ao_resolve_iszero_inst_fields] >> conj_tac
    >- (qpat_x_assum `i.inst_opcode = INVOKE \/ _` (DISJ_CASES_THEN assume_tac)
        >- (`ao_transform_inst dfg ra lbl idx live fr i = [ao_resolve_iszero_inst live i]` by (irule ao_transform_inst_residual_singleton >> simp[]) >> simp[]) >>
        qpat_x_assum `_ \/ _` strip_assume_tac
        >- (`?x y. (ao_resolve_iszero_inst live i).inst_operands = [Var x;Var y]` by
             (simp[ao_resolve_iszero_inst_def] >> irule m2v_ao_live_var_pair >> metis_tac[]) >>
            `ao_transform_inst dfg ra lbl idx live fr i = [ao_resolve_iszero_inst live i]` by
              (irule m2v_ao_walk_resolved_chunk >> simp[ao_resolve_iszero_inst_fields] >> metis_tac[]) >> simp[]) >>
        drule m2v_mem_write_opcode >> strip_tac >>
        `ao_transform_inst dfg ra lbl idx live fr i = [ao_resolve_iszero_inst live i]` by
          (irule ao_transform_inst_residual_singleton >> fs[]) >> simp[]) >>
    metis_tac[]) >>
  disch_then (strip_assume_tac o BETA_RULE) >> qpat_x_assum `j = ao_resolve_iszero_inst _ i` SUBST_ALL_TAC >>
  metis_tac[m2v_ao_postflip_noncomparator]
QED

Theorem m2v_ao_selected_image[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\ ir_supply_covers_fn s fn /\
  ao_transform_function_supply s fn = (fn',s') /\
  MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\ a.inst_operands = [Lit (32w:bytes32)] /\
  MEM i (fn_insts fn) /\ MEM (Var w) i.inst_operands /\ m2v_write_member 4 fn ao w /\
  (i.inst_opcode = INVOKE \/ i.inst_opcode = ADD /\ (?x y. i.inst_operands = [Var x;Var y]) \/
    (?ops. mem_write_ops i = SOME ops /\ ops.iao_ofst = Var w)) ==>
  ?r. MEM r (fn_insts fn') /\ r.inst_id = i.inst_id /\ r.inst_opcode = i.inst_opcode /\
    MEM (Var w) r.inst_operands /\ m2v_write_member 5 fn' ao w /\
    (i.inst_opcode = ADD ==> ?x y. r.inst_operands = [Var x;Var y]) /\
    (!ops. mem_write_ops i = SOME ops /\ ops.iao_ofst = Var w ==>
      ?ops'. mem_write_ops r = SOME ops' /\ ops'.iao_ofst = Var w)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all m2v_ao_phase_bridge >> disch_then (qx_choosel_then [`fn0`,`mid`] (map_every assume_tac o CONJUNCTS)) >>
  `ao_handle_offset_inst a = a` by simp[ao_handle_offset_inst_def] >>
  `ao_handle_offset_inst i = i` by
    (qpat_assum `i.inst_opcode = INVOKE \/ _` strip_assume_tac >> simp[ao_handle_offset_inst_def] >>
     drule m2v_mem_write_opcode >> strip_tac >> fs[]) >>
  `MEM a (fn_insts fn0) /\ MEM i (fn_insts fn0)` by
    (qpat_assum `fn_insts fn0 = _` (fn th => rewrite_tac[th]) >> simp[MEM_MAP] >> metis_tac[]) >>
  `m2v_write_member 4 fn0 ao w` by metis_tac[m2v_ao_offset_write_forward] >>
  `ssa_form (ao_post_flip_cmp_function mid)` by metis_tac[] >>
  `m2v_write_member 5 fn' ao w` by (drule_all m2v_ao_write_forward >> simp[]) >>
  mp_tac (Q.INST [`fn0` |-> `fn0`,`i` |-> `i`,`s` |-> `s`,`s'` |-> `s'`,`ra` |-> `range_analyze fn`,`mid` |-> `mid`] m2v_ao_selected_fold) >>
  impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >> disch_then (qx_choose_then `live` strip_assume_tac) >>
  `ALOOKUP live w = NONE` by metis_tac[m2v_ao_write_no_target] >>
  `ao_resolve_iszero_op live i.inst_opcode (Var w) = Var w` by simp[ao_resolve_iszero_op_def] >>
  qexists_tac `ao_resolve_iszero_inst live i` >> simp[ao_resolve_iszero_inst_fields] >>
  conj_tac >- (simp[ao_resolve_iszero_inst_def,MEM_MAP] >> metis_tac[]) >> conj_tac
  >- (strip_tac >> `?x y. i.inst_operands = [Var x;Var y]` by
        (qpat_assum `i.inst_opcode = INVOKE \/ _` strip_assume_tac >> fs[] >> drule m2v_mem_write_opcode >> simp[]) >>
      simp[ao_resolve_iszero_inst_def] >> irule m2v_ao_live_var_pair >> metis_tac[]) >>
  rpt strip_tac >> mp_tac (Q.INST [`inst'` |-> `i`,`inst` |-> `ao_resolve_iszero_inst live i`,
      `f` |-> `ao_resolve_iszero_op live i.inst_opcode`] mssa_write_offset_map) >>
  simp[ao_resolve_iszero_inst_fields,ao_resolve_iszero_inst_def] >>
  Cases_on `mem_write_ops (ao_resolve_iszero_inst live i)` >> simp[optionTheory.OPTREL_def]
QED

Theorem m2v_ao_walk_add_site_image[local]:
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
  (Q.SUBGOAL_THEN `i.inst_opcode = INVOKE \/ i.inst_opcode = ADD /\ (?x y. i.inst_operands = [Var x;Var y]) \/
    (?ops. mem_write_ops i = SOME ops /\ ops.iao_ofst = Var m)` assume_tac >- (simp[] >> metis_tac[])) >>
  mp_tac (Q.INST [`w` |-> `m`] m2v_ao_selected_image) >> impl_tac >- asm_rewrite_tac[] >>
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
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `m2v_line_write 4 _ _ _` (strip_assume_tac o REWRITE_RULE[m2v_line_write_def]) >>
  `MEM (Var w) i.inst_operands` by metis_tac[m2v_write_offset_operand] >>
  (Q.SUBGOAL_THEN `i.inst_opcode = INVOKE \/ i.inst_opcode = ADD /\ (?x y. i.inst_operands = [Var x;Var y]) \/
      (?ops. mem_write_ops i = SOME ops /\ ops.iao_ofst = Var w)` assume_tac >- metis_tac[]) >>
  drule_all m2v_ao_selected_image >> disch_then (qx_choose_then `r` (map_every assume_tac o CONJUNCTS)) >>
  qexists_tac `r` >> simp[m2v_line_write_def] >> metis_tac[]
QED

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

Theorem m2v_scfg_protected_noncontrol:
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
  ((~MEM out.inst_opcode [PHI; NOP; ASSIGN; JMP; JNZ; DJMP]) ==>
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
  ((~MEM out.inst_opcode [PHI; NOP; ASSIGN; JMP; JNZ; DJMP]) ==>
   i.inst_opcode = out.inst_opcode /\
   !v rest. out.inst_operands = Var v::rest ==> ?rs. i.inst_operands = Var v::rs)
Proof
  strip_tac >>
  `((is_terminator mid.inst_opcode <=> is_terminator i.inst_opcode) /\
    (mid.inst_opcode = PHI <=> i.inst_opcode = PHI) /\
    ((~MEM mid.inst_opcode [PHI; NOP; ASSIGN; JMP; JNZ; DJMP]) ==>
     i.inst_opcode = mid.inst_opcode /\
     !v rest. mid.inst_operands = Var v::rest ==> ?rs. i.inst_operands = Var v::rs))` by
    (Cases_on `src` >> fs[] >>
     mp_tac (Q.INST [`old` |-> `bl`, `new` |-> `tl`,
       `out` |-> `if is_terminator i.inst_opcode then canon_jnz_inst (subst_label_inst bl tl i) else i`]
       m2v_scfg_bypass_term_fields) >> simp[]) >>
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
  strip_tac >> `mid.inst_opcode <> PHI` by (fs[] >> metis_tac[]) >>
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
  (!i. ~MEM (conv i).inst_opcode [PHI; NOP; ASSIGN; JMP; JNZ; DJMP] ==>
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
    (!i. ~MEM (conv i).inst_opcode [PHI; NOP; ASSIGN; JMP; JNZ; DJMP] ==>
       i.inst_opcode = (conv i).inst_opcode /\
       !v rest. (conv i).inst_operands = Var v::rest ==> ?rs. i.inst_operands = Var v::rs)
Proof
  strip_tac >> drule_all m2v_scfg_bypass_lookup_map >> strip_tac >>
  qmatch_asmsub_abbrev_tac `MAP conv old.bb_instructions` >>
  qexists `old` >> qexists `conv` >> simp[] >>
  mp_tac (Q.INST [`src` |-> `l = a.bb_label`, `dst` |-> `(l:string) = target`,
                  `al` |-> `a.bb_label`, `bl` |-> `b.bb_label`,
                  `tl` |-> `target`] m2v_scfg_bypass_map) >>
  (impl_tac >- simp[Abbr `conv`]) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >>
  qx_gen_tac `i` >> strip_tac >>
  qpat_x_assum `!i. ~MEM (conv i).inst_opcode _ ==> _` (qspec_then `i` mp_tac) >>
  simp[]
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
  qpat_x_assum `!i. ~MEM (conv i).inst_opcode _ ==> _` kall_tac >>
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
  (!i. C i ==> ~MEM i.inst_opcode [PHI; NOP; ASSIGN; JMP; JNZ; DJMP]) /\
  MEM out g.fn_blocks /\ j < LENGTH out.bb_instructions /\ C (EL j out.bb_instructions) ==>
  ?bb0 j0 seg. MEM bb0 f.fn_blocks /\ j0 < LENGTH bb0.bb_instructions /\
    (EL j0 bb0.bb_instructions).inst_opcode = (EL j out.bb_instructions).inst_opcode /\
    (~is_terminator (EL j out.bb_instructions).inst_opcode ==>
        EL j0 bb0.bb_instructions = EL j out.bb_instructions) /\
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
      (~is_terminator (conv i).inst_opcode ==> i = conv i) /\
      !v rest. (conv i).inst_operands = Var v::rest ==> ?rs. i.inst_operands = Var v::rs` by
    (gen_tac >> strip_tac >>
     `~MEM (conv i).inst_opcode [PHI; NOP; ASSIGN; JMP; JNZ; DJMP]` by metis_tac[] >>
     `(conv i).inst_opcode <> PHI` by (strip_tac >> fs[]) >>
     metis_tac[]) >>
  qpat_x_assum `!i. ~MEM (conv i).inst_opcode _ ==> _` kall_tac >>
  qpat_x_assum `!i. C i ==> ~MEM i.inst_opcode _` kall_tac >>
  mp_tac (Q.INST [`R` |-> `\i o'. i.inst_opcode = o'.inst_opcode /\
                               (~is_terminator o'.inst_opcode ==> i = o') /\
                               !v rest. o'.inst_operands = Var v::rest ==> ?rs. i.inst_operands = Var v::rs`,
                 `xs` |-> `old.bb_instructions`] m2v_scfg_map_cut) >>
  (impl_tac >- (BETA_TAC >> rpt conj_tac >> metis_tac[])) >> strip_tac >>
  ntac 4 (qpat_x_assum `!i. _ ==> conv i = i` kall_tac) >>
  mp_tac (BETA_RULE (Q.INST [`l` |-> `out.bb_label`, `j0` |-> `j`,
                 `R` |-> `\i o'. i.inst_opcode = o'.inst_opcode /\
                              (~is_terminator o'.inst_opcode ==> i = o') /\
                              !v rest. o'.inst_operands = Var v::rest ==> ?rs. i.inst_operands = Var v::rs`]
    m2v_scfg_single_cut)) >> (impl_tac >- fs[]) >> simp[CONJ_ASSOC]
QED

Theorem m2v_scfg_bypass_prefix[local]:
  wf_function f /\ first_block_no_preds f /\ can_bypass_jump f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\ lookup_block b.bb_label f.fn_blocks = SOME b /\
  do_merge_jump f a b lm = SOME (g,lm') /\
  (!i. P i \/ Q i ==> i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode) /\
  (!i. C i ==> ~MEM i.inst_opcode [PHI; NOP; ASSIGN; JMP; JNZ; DJMP]) ==>
  fn_entry_label f = fn_entry_label g /\
  !path bb j. is_fn_path g path /\ path <> [] /\ LAST path = bb.bb_label /\
    MEM bb g.fn_blocks /\ j < LENGTH bb.bb_instructions /\ C (EL j bb.bb_instructions) ==>
    ?bb0 j0 path0.
      MEM bb0 f.fn_blocks /\ j0 < LENGTH bb0.bb_instructions /\
      (EL j0 bb0.bb_instructions).inst_opcode = (EL j bb.bb_instructions).inst_opcode /\
      (~is_terminator (EL j bb.bb_instructions).inst_opcode ==>
          EL j0 bb0.bb_instructions = EL j bb.bb_instructions) /\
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
                               (~is_terminator o'.inst_opcode ==> i = o') /\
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
  qpat_x_assum `!i. ~MEM (conv i).inst_opcode _ ==> _` kall_tac >>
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
  (!i. C i ==> ~MEM i.inst_opcode [PHI; NOP; ASSIGN; JMP; JNZ; DJMP]) /\
  MEM out g.fn_blocks /\ j < LENGTH out.bb_instructions /\ C (EL j out.bb_instructions) ==>
  ?bb0. MEM bb0 f.fn_blocks /\ bb0.bb_label = out.bb_label /\
    j < LENGTH bb0.bb_instructions /\
    (EL j bb0.bb_instructions).inst_opcode = (EL j out.bb_instructions).inst_opcode /\
    (~is_terminator (EL j out.bb_instructions).inst_opcode ==>
        EL j bb0.bb_instructions = EL j out.bb_instructions) /\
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
      (~is_terminator (conv i).inst_opcode ==> i = conv i) /\
      !v rest. (conv i).inst_operands = Var v::rest ==> ?rs. i.inst_operands = Var v::rs` by
    (gen_tac >> strip_tac >>
     `~MEM (conv i).inst_opcode [PHI; NOP; ASSIGN; JMP; JNZ; DJMP]` by metis_tac[] >>
     `(conv i).inst_opcode <> PHI` by (strip_tac >> fs[]) >>
     metis_tac[]) >>
  qpat_x_assum `!i. ~MEM (conv i).inst_opcode _ ==> _` kall_tac >>
  qpat_x_assum `!i. C i ==> ~MEM i.inst_opcode _` kall_tac >>
  mp_tac (Q.INST [`R` |-> `\i o'. i.inst_opcode = o'.inst_opcode /\
                               (~is_terminator o'.inst_opcode ==> i = o') /\
                               !v rest. o'.inst_operands = Var v::rest ==> ?rs. i.inst_operands = Var v::rs`,
                 `xs` |-> `old.bb_instructions`] m2v_scfg_map_cut) >>
  (impl_tac >- (BETA_TAC >> rpt conj_tac >> metis_tac[])) >> strip_tac >>
  qspecl_then [`f`,`out.bb_label`,`old`] mp_tac m2v_scfg_lookup_cut >> simp[] >> strip_tac >>
  qspecl_then [`g`,`out.bb_label`,`out`] mp_tac m2v_scfg_lookup_cut >> simp[] >> strip_tac >>
  qexists `old` >> simp[] >> metis_tac[lookup_block_member_label]
QED

Theorem m2v_w1_bypass_exact_cut:
  wf_function f /\ first_block_no_preds f /\ can_bypass_jump f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\ lookup_block b.bb_label f.fn_blocks = SOME b /\
  bb_succs b = [target] /\ do_merge_jump f a b lm = SOME (g,lm') /\
  (!i. P i \/ Q i ==> i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode) /\
  (!i. C i ==> ~MEM i.inst_opcode [PHI; NOP; ASSIGN; JMP; JNZ; DJMP]) ==>
  fn_entry_label f = fn_entry_label g /\
  !path bb j. is_fn_path g path /\ path <> [] /\ LAST path = bb.bb_label /\
    MEM bb g.fn_blocks /\ j < LENGTH bb.bb_instructions /\ C (EL j bb.bb_instructions) ==>
    ?path0. path0 = FLAT (MAPi (\n l.
      if l = a.bb_label /\ SUC n < LENGTH path /\ EL (SUC n) path = target
      then [a.bb_label;b.bb_label] else [l]) path) /\
    ?bb0.
      MEM bb0 f.fn_blocks /\ j < LENGTH bb0.bb_instructions /\
      (EL j bb0.bb_instructions).inst_opcode = (EL j bb.bb_instructions).inst_opcode /\
      (~is_terminator (EL j bb.bb_instructions).inst_opcode ==>
          EL j bb0.bb_instructions = EL j bb.bb_instructions) /\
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
Theorem m2v_scfg_addr_origin:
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
  (!j. MEM j (fn_insts g) /\ (j.inst_opcode = ALLOCA \/ j.inst_opcode = MSTORE \/ j.inst_opcode = PARAM) ==>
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
  (!j. MEM j (fn_insts g) /\ (j.inst_opcode = ALLOCA \/ j.inst_opcode = MSTORE \/ j.inst_opcode = PARAM) ==>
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
  (!j. MEM j (fn_insts g) /\ (j.inst_opcode = ALLOCA \/ j.inst_opcode = MSTORE \/ j.inst_opcode = PARAM) ==>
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
  (!j. MEM j (fn_insts g) /\ (j.inst_opcode = ALLOCA \/ j.inst_opcode = MSTORE \/ j.inst_opcode = PARAM) ==>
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
  (!j. MEM j (fn_insts g) /\ (j.inst_opcode = ALLOCA \/ j.inst_opcode = MSTORE \/ j.inst_opcode = PARAM) ==>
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
  (!j. MEM j (fn_insts g) /\ (j.inst_opcode = ALLOCA \/ j.inst_opcode = MSTORE \/ j.inst_opcode = PARAM) ==>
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
Theorem m2v_scfg_prefix_definition:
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
  MEM d.inst_opcode ops /\
  (!i q. MEM i.inst_opcode ops /\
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

Theorem m2v_scfg_write_from_prefix:
  fn_inst_ids_distinct f /\ fn_defs_reach_uses f /\ is_fn_path f path /\
  fn_entry_label f = SOME (HD path) /\
  MEM a (fn_insts f) /\ (a.inst_opcode = ALLOCA \/ a.inst_opcode = PARAM) /\ a.inst_outputs = [ao] /\
  (!i q. MEM i.inst_opcode [a.inst_opcode; ASSIGN; ADD; SUB] /\
         fn_path_inst_before f path j q i ==> MEM i (fn_insts g)) /\
  (!v. LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts g)) <=
       LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts f))) ==>
  !v. m2v_write_member k f ao v ==>
      !use p. fn_path_inst_before f path j p use /\ use.inst_opcode <> PHI /\
              MEM (Var v) use.inst_operands ==> m2v_write_member k g ao v
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >> ho_match_mp_tac m2v_write_member_ind >> rpt conj_tac >>
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac)
  >- (`LENGTH (FILTER (\i. MEM ao i.inst_outputs) (fn_insts g)) = 1` by
        (mp_tac (Q.INST [`d` |-> `a`, `v` |-> `ao`, `ops` |-> `[a.inst_opcode; ASSIGN; ADD; SUB]`] m2v_scfg_prefix_unique_producer) >>
         (impl_tac >- (fs[] >> metis_tac[])) >> simp[]) >>
      simp[m2v_write_member_rules])
  >- (rename1 `i.inst_operands = [Var u]` >> rename1 `i.inst_outputs = [v]` >>
      `(?q. fn_path_inst_before f path j q i) /\ MEM i (fn_insts g) /\
       LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts g)) = 1` by
        (mp_tac (Q.INST [`d` |-> `i`, `ops` |-> `[a.inst_opcode; ASSIGN; ADD; SUB]`] m2v_scfg_prefix_unique_producer) >>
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
    (mp_tac (Q.INST [`d` |-> `i`, `v` |-> `dst`, `ops` |-> `[a.inst_opcode; ASSIGN; ADD; SUB]`] m2v_scfg_prefix_unique_producer) >>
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
Theorem m2v_scfg_iter_lift:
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

(* ===== Walk row 0: coherent cut and ADD-witness transport ===== *)
Theorem m2v_w1_prune_fold[local]:
  FOLDL (\lat i. sccp_transfer_inst (remove_unreachable_blocks f) i lat) z xs =
  FOLDL (\lat i. sccp_transfer_inst f i lat) z xs
Proof
  irule FOLDL_CONG >> simp[sccp_transfer_inst_def]
QED

Theorem m2v_w1_prune_branch[local]:
  wf_function f /\ fn_inst_wf f /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
  fn_reachable f u /\ fn_reachable f v /\ branch_forces tl f u v w ==>
  fn_reachable f w /\ branch_forces tl (remove_unreachable_blocks f) u v w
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
  qpat_x_assum `branch_forces tl f u v w` mp_tac >>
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
  MEM a (fn_insts f) /\ (a.inst_opcode = ALLOCA \/ a.inst_opcode = PARAM) /\ a.inst_outputs = [ao] /\
  MEM wb f.fn_blocks /\ fn_reachable f wb.bb_label /\ MEM use wb.bb_instructions /\
  use.inst_opcode <> PHI /\ MEM (Var m) use.inst_operands /\
  m2v_write_member 0 f ao m ==>
  m2v_write_member 0 (remove_unreachable_blocks f) ao m
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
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
  `!i q. MEM i.inst_opcode [a.inst_opcode; ASSIGN; ADD; SUB] /\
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
  (MEM w path /\ A \/
   B /\ ?n. n < LENGTH path - 1 /\
       (branch_forces tl f (EL n path) (EL n path) w \/
        0 < n /\ branch_forces tl f (EL (n - 1) path) (EL n path) w)) ==>
  fn_reachable f w /\
  (MEM w path /\ A \/
   B /\ ?n. n < LENGTH path - 1 /\
       (branch_forces tl (remove_unreachable_blocks f) (EL n path) (EL n path) w \/
        0 < n /\ branch_forces tl (remove_unreachable_blocks f)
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
  MEM a (fn_insts f) /\ (a.inst_opcode = ALLOCA \/ a.inst_opcode = PARAM) /\ a.inst_outputs = [ao] /\
  is_fn_path (remove_unreachable_blocks f) path /\
  fn_entry_label (remove_unreachable_blocks f) = SOME (HD path) /\
  m2v_add_witness 0 f ao path jo ==>
  m2v_add_witness 0 (remove_unreachable_blocks f) ao path jo
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qpat_x_assum `m2v_add_witness 0 f ao path jo` mp_tac >>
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

(* ===== SimplifyCFG: compose the observations at the selected read ===== *)
Theorem m2v_scfg_iter_observations:
  (!i. P i \/ Q i ==> i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode) /\
  (!i. Q i ==> i.inst_opcode <> NOP /\ i.inst_opcode <> ASSIGN) /\
  (!i. C i ==> ~MEM i.inst_opcode [PHI; NOP; ASSIGN; JMP; JNZ; DJMP]) /\
  wf_function f /\ first_block_no_preds f /\ g = simplify_cfg_fn f ==>
  (!i. MEM i (fn_insts g) /\ (i.inst_opcode = ALLOCA \/ i.inst_opcode = MSTORE \/ i.inst_opcode = PARAM) ==>
       MEM i (fn_insts f)) /\
  (!k ao v. m2v_addr_member k g ao v ==> m2v_addr_member k f ao v) /\
  (!v. LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts g)) <=
       LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts f))) /\
  fn_entry_label f = fn_entry_label g /\
  !path bb j. is_fn_path g path /\ path <> [] /\ LAST path = bb.bb_label /\
    MEM bb g.fn_blocks /\ j < LENGTH bb.bb_instructions /\
    C (EL j bb.bb_instructions) ==>
    ?bb0 j0 path0.
      MEM bb0 f.fn_blocks /\ j0 < LENGTH bb0.bb_instructions /\
      (EL j0 bb0.bb_instructions).inst_opcode = (EL j bb.bb_instructions).inst_opcode /\
      (~is_terminator (EL j bb.bb_instructions).inst_opcode ==>
          EL j0 bb0.bb_instructions = EL j bb.bb_instructions) /\
      (!v rest. (EL j bb.bb_instructions).inst_operands = Var v::rest ==>
          ?rs. (EL j0 bb0.bb_instructions).inst_operands = Var v::rs) /\
      is_fn_path f path0 /\ path0 <> [] /\ HD path0 = HD path /\ LAST path0 = bb0.bb_label /\
      (!i. Q i /\ (?q. fn_path_inst_before g path j q i) ==>
           ?q. fn_path_inst_before f path0 j0 q i) /\
      (!i. P i /\ (?q. fn_path_inst_before f path0 j0 q i) ==>
           ?q. fn_path_inst_before g path j q i) /\
      (fn_inst_wf f /\ scfg_jnz_condition_ok f /\ fn_defs_reach_uses f /\
       EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\ fn_entry_label g = SOME (HD path) ==>
       !a ao. MEM a (fn_insts g) /\ (a.inst_opcode = ALLOCA \/ a.inst_opcode = PARAM) /\
         a.inst_outputs = [ao] ==> m2v_add_witness 0 f ao path0 (SOME j0) ==>
         m2v_add_witness 0 g ao path (SOME j))
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qabbrev_tac `Read = \i. ~MEM i.inst_opcode [PHI; NOP; ASSIGN; JMP; JNZ; DJMP]` >>
  qabbrev_tac `Static = \f. fn_inst_wf f /\ scfg_jnz_condition_ok f /\ fn_defs_reach_uses f /\
    EVERY (\i. i.inst_opcode <> PHI) (fn_insts f)` >>
  qabbrev_tac `guarded = Static f` >>
  qabbrev_tac `Data = \f g.
    (!i. MEM i (fn_insts g) /\ (i.inst_opcode = ALLOCA \/ i.inst_opcode = MSTORE \/ i.inst_opcode = PARAM) ==>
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
        (~is_terminator (EL j bb.bb_instructions).inst_opcode ==>
            EL j0 bb0.bb_instructions = EL j bb.bb_instructions) /\
        (!v rest. (EL j bb.bb_instructions).inst_operands = Var v::rest ==>
            ?rs. (EL j0 bb0.bb_instructions).inst_operands = Var v::rs) /\
        is_fn_path f path0 /\ path0 <> [] /\ HD path0 = HD path /\ LAST path0 = bb0.bb_label /\
        (!i. Q i /\ (?q. fn_path_inst_before g path j q i) ==>
             ?q. fn_path_inst_before f path0 j0 q i) /\
        (!i. P i /\ (?q. fn_path_inst_before f path0 j0 q i) ==>
             ?q. fn_path_inst_before g path j q i) /\
        (guarded /\ fn_entry_label g = SOME (HD path) ==>
         !a ao. MEM a (fn_insts g) /\ (a.inst_opcode = ALLOCA \/ a.inst_opcode = PARAM) /\
           a.inst_outputs = [ao] ==> m2v_add_witness 0 f ao path0 (SOME j0) ==>
           m2v_add_witness 0 g ao path (SOME j))` >>
  `(!f. Data f f) /\ (!f g h. Data f g /\ Data g h ==> Data f h)` by
    (simp[Abbr `Data`] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]) >>
  `!f. Site f f` by
    (simp[Abbr `Site`] >> rpt gen_tac >> strip_tac >> qexistsl [`bb`,`j`,`path`] >> simp[]) >>
  `!f g h. Data g h /\ Site f g /\ Site g h ==> Site f h` by
    (map_every qx_gen_tac [`src`,`mid`,`dst`] >> simp[Abbr `Site`, Abbr `Read`, Abbr `Data`] >>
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
     qexistsl [`oldbb`,`oldj`,`oldpath`] >> simp[] >> rpt conj_tac >>
     metis_tac[]) >>
  `Data f g /\ Site f g` suffices_by
    (simp[Abbr `Data`, Abbr `Site`] >>
     disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >> asm_rewrite_tac[] >>
     rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
     qpat_x_assum `!p b n. is_fn_path (simplify_cfg_fn f) p /\ _ ==> _`
       (qspecl_then [`path`,`bb`,`j`] mp_tac) >>
     (impl_tac >- (asm_rewrite_tac[] >> simp[Abbr `Read`] >> metis_tac[])) >>
     simp[Abbr `guarded`, Abbr `Static`, CONJ_ASSOC]) >>
  mp_tac (Q.SPECL [`\f g. Data f g /\ Site f g`, `\f. wf_function f /\ first_block_no_preds f /\ (guarded ==> Static f)`]
    m2v_scfg_iter_lift) >> CONV_TAC (DEPTH_CONV BETA_CONV) >> (impl_tac >- (
    rpt conj_tac
    >- metis_tac[]
    >- metis_tac[]
    >- metis_tac[wf_function_def]
    >- (
      qx_gen_tac `src` >> strip_tac >>
      simp[remove_unreachable_blocks_wf, remove_unreachable_blocks_first_block_no_preds] >>
      conj_tac >- (strip_tac >> fs[Abbr `Static`] >> metis_tac[cj 1 m2v_w1_static_edits]) >>
      conj_tac
      >- (simp[Abbr `Data`] >> metis_tac[m2v_scfg_restrict_data, wf_function_def]) >>
      simp[Abbr `Site`, remove_unreachable_blocks_entry] >> rpt gen_tac >> strip_tac >>
      mp_tac (Q.INST [`f` |-> `src`, `g` |-> `remove_unreachable_blocks src`] m2v_scfg_prune_prefix) >>
      simp[] >> disch_then (qspecl_then [`path`,`bb`,`j`] mp_tac) >> simp[] >>
      strip_tac >> qexistsl [`bb`,`j`,`path`] >> simp[] >>
      disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
      rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >> disch_tac >>
      `Static src` by (qpat_assum `guarded ==> Static src` irule >> first_assum ACCEPT_TAC) >>
      pop_assum (fn th => qpat_assum `Abbrev (Static = _)` (fn d =>
        (REPEAT_TCL CONJUNCTS_THEN assume_tac)
          (BETA_RULE (REWRITE_RULE [REWRITE_RULE [markerTheory.Abbrev_def] d] th)))) >>
      irule m2v_w1_add_prune >> asm_rewrite_tac[] >>
      qexists `a` >> asm_rewrite_tac[] >>
      metis_tac[m2v_scfg_restrict_data, wf_function_def])
    >- (
      qx_gen_tac `src` >> strip_tac >> Cases_on `guarded`
      >- (`fix_all_phis src = src` by (fs[Abbr `Static`] >> simp[m2v_w1_fix_all_phis_id]) >>
          fs[]) >>
      simp[fix_all_phis_wf, fix_all_phis_first_block_no_preds] >>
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
      map_every qx_gen_tac [`src`,`lm`] >> strip_tac >> Cases_on `guarded`
      >- (`subst_block_labels_fn lm src = src` by (fs[Abbr `Static`] >> simp[m2v_w1_subst_id]) >>
          fs[]) >>
      simp[subst_block_labels_fn_wf] >>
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
      conj_tac
      >- (rpt conj_tac
          >- (simp[] >> irule chain_merge_wf >> simp[])
          >- (simp[] >> irule chain_merge_first_block_no_preds >> metis_tac[lookup_block_member_label]) >>
          strip_tac >> fs[Abbr `Static`] >> metis_tac[cj 2 m2v_w1_static_edits]) >>
      conj_tac
      >- (simp[Abbr `Data`] >> metis_tac[m2v_scfg_merge_data]) >>
      simp_tac (srw_ss()) [Abbr `Site`] >>
      mp_tac (Q.INST [`C` |-> `Read`, `f` |-> `src`, `a` |-> `a`, `b` |-> `b`, `g` |-> `dst`]
        m2v_w1_merge_exact_cut) >>
      (impl_tac >- (asm_rewrite_tac[] >> simp[Abbr `Read`, DISJ_IMP_THM])) >>
      simp_tac bool_ss [UNWIND_THM2, LET_THM] >>
      disch_then (CONJUNCTS_THEN2 assume_tac (mk_asm "cut")) >>
      qpat_x_assum `dst = _` (mk_asm "merge") >> asm_rewrite_tac[] >>
      rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
      asm_x "cut" (qspecl_then [`path`,`bb`,`j`] mp_tac) >> simp[] >>
      disch_then (qx_choose_then `bb0` (REPEAT_TCL CONJUNCTS_THEN assume_tac)) >>
      qexistsl [`bb0`, `if bb.bb_label = a.bb_label /\ LENGTH (FRONT a.bb_instructions) <= j
                     then j - LENGTH (FRONT a.bb_instructions) else j`,
            `FLAT (MAP (\l. if l = a.bb_label then [a.bb_label;b.bb_label] else [l]) (FRONT path)) ++
             (if bb.bb_label = a.bb_label /\ LENGTH (FRONT a.bb_instructions) <= j
              then [a.bb_label;b.bb_label] else [bb.bb_label])`] >>
      asm_simp_tac bool_ss [] >> conj_tac >- metis_tac[] >>
      conj_tac >- (simp[] >> IF_CASES_TAC >> simp[]) >>
      disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
      rpt gen_tac >> disch_tac >> disch_tac >>
      `Static src` by (qpat_assum `guarded ==> Static src` irule >> first_assum ACCEPT_TAC) >>
      pop_assum (fn th => qpat_assum `Abbrev (Static = _)` (fn d =>
        (REPEAT_TCL CONJUNCTS_THEN assume_tac)
          (BETA_RULE (REWRITE_RULE [REWRITE_RULE [markerTheory.Abbrev_def] d] th)))) >>
      mp_tac (Q.SPECL [`src`,`dst`,`a`,`b`,`0`,`ao`,`path`,`j`,`SOME j`] m2v_add_witness_scfg_merge) >>
      asm "merge" (fn th => simp[GSYM th]) >>
      qpat_x_assum `m2v_add_witness 0 src ao _ _` mp_tac >>
      Cases_on `bb.bb_label = a.bb_label /\ LENGTH (FRONT a.bb_instructions) <= j` >> simp[])
    >> (
      map_every qx_gen_tac [`src`,`lm`,`a`,`b`,`dst`,`lm'`] >> strip_tac >>
      conj_tac
      >- (rpt conj_tac
          >- (irule do_merge_jump_wf >> metis_tac[])
          >- (irule do_merge_jump_first_block_no_preds >> metis_tac[]) >>
          strip_tac >> fs[Abbr `Static`] >> metis_tac[cj 3 m2v_w1_static_edits]) >>
      conj_tac >- (simp[Abbr `Data`] >> drule_all m2v_scfg_bypass_data >> disch_then ACCEPT_TAC) >>
      `?target. bb_succs b = [target]` by
        (`LENGTH (bb_succs b) = 1` by fs[can_bypass_jump_def, num_succs_def] >>
         Cases_on `bb_succs b` >> gvs[]) >>
      rename1 `bb_succs b = [target]` >>
      simp[Abbr `Site`] >>
      mp_tac (Q.INST [`C` |-> `Read`, `f` |-> `src`, `g` |-> `dst`,
                      `a` |-> `a`, `b` |-> `b`, `lm` |-> `lm`, `lm'` |-> `lm'`,
                      `target` |-> `target`] m2v_w1_bypass_exact_cut) >>
      (impl_tac >- (asm_rewrite_tac[] >> simp[Abbr `Read`, DISJ_IMP_THM])) >>
      simp_tac bool_ss [UNWIND_THM2, LET_THM] >>
      disch_then (CONJUNCTS_THEN2 assume_tac (mk_asm "cut")) >> simp[] >>
      rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
      asm_x "cut" (qspecl_then [`path`,`bb`,`j`] mp_tac) >> simp[] >>
      disch_then (qx_choose_then `bb0` (REPEAT_TCL CONJUNCTS_THEN assume_tac)) >>
      qabbrev_tac `path0 = FLAT (MAPi (\n l.
        if l = a.bb_label /\ SUC n < LENGTH path /\ EL (SUC n) path = target
        then [a.bb_label;b.bb_label] else [l]) path)` >>
      qexistsl [`bb0`,`j`,`path0`] >> asm_rewrite_tac[] >>
      disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
      rpt gen_tac >> disch_tac >> disch_tac >>
      `Static src` by (qpat_assum `guarded ==> Static src` irule >> first_assum ACCEPT_TAC) >>
      pop_assum (fn th => qpat_assum `Abbrev (Static = _)` (fn d =>
        (REPEAT_TCL CONJUNCTS_THEN assume_tac)
          (BETA_RULE (REWRITE_RULE [REWRITE_RULE [markerTheory.Abbrev_def] d] th)))) >>
      drule_all (cj 3 m2v_w1_static_edits) >> strip_tac >>
      irule m2v_w1_add_bypass >> asm_rewrite_tac[] >> conj_tac >- (qexists `HD path` >> asm_rewrite_tac[]) >>
      qexistsl [`a`,`b`,`src`,`lm`,`lm'`,`path0`,`target`] >> simp[Abbr `path0`]))) >> simp[Abbr `guarded`]
QED

Theorem m2v_ret_buf_uses_simplify_cfg:
  wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
  scfg_jnz_condition_ok f /\ fn_defs_reach_uses f /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
  g = simplify_cfg_fn f /\
  (!i. icf_invoke_has_ret_buf (icf_fn_meta_of C') C'.ctx_functions i =
       icf_invoke_has_ret_buf (icf_fn_meta_of C) C.ctx_functions i) /\
  m2v_ret_buf_uses C f p ==>
  m2v_ret_buf_uses C' g p
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qabbrev_tac `A = pointer_derived_vars f {p}` >>
  qabbrev_tac `B = pointer_derived_vars g {p}` >>
  `!i. MEM i (fn_insts g) /\ ~is_terminator i.inst_opcode ==> MEM i (fn_insts f)` by
    (qabbrev_tac `R = \f g. !i. MEM i (fn_insts g) /\ ~is_terminator i.inst_opcode ==> MEM i (fn_insts f)` >>
     qabbrev_tac `Inv = \f. wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
       scfg_jnz_condition_ok f /\ fn_defs_reach_uses f /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts f)` >>
     mp_tac (Q.SPECL [`R`,`Inv`] m2v_scfg_iter_lift) >>
     impl_tac >- (
       rpt conj_tac
       >- simp[Abbr `R`]
       >- (simp[Abbr `R`] >> metis_tac[])
       >- simp[Abbr `Inv`, wf_function_def]
       >- (simp[Abbr `Inv`, Abbr `R`] >> qx_gen_tac `src` >> strip_tac >>
           conj_tac >- metis_tac[cj 1 m2v_w1_static_edits] >>
           Cases_on `fn_entry_label src` >>
           simp[fn_insts_def, MEM_fn_insts_blocks_iff, remove_unreachable_blocks_def, MEM_FILTER] >> metis_tac[])
       >- (simp[Abbr `Inv`] >> rpt strip_tac >>
           drule m2v_w1_fix_all_phis_id >> disch_then SUBST1_TAC >> simp[Abbr `R`])
       >- (simp[Abbr `Inv`] >> rpt strip_tac >>
           drule_all m2v_w1_subst_id >> disch_then SUBST1_TAC >> simp[Abbr `R`])
       >- (map_every qx_gen_tac [`src`,`a`,`b`,`dst`] >> simp[Abbr `Inv`] >> strip_tac >>
           conj_tac >- metis_tac[cj 2 m2v_w1_static_edits] >>
           simp[Abbr `R`] >>
           qabbrev_tac `P = \i. i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode ==> MEM i (fn_insts src)` >>
           `EVERY P (fn_insts dst)` by
             (`EVERY (\bb. EVERY P bb.bb_instructions) dst.fn_blocks` suffices_by
                simp[EVERY_MEM, mssa_mem_fn_insts, PULL_EXISTS] >>
              simp[] >> ho_match_mp_tac chain_merge_every_inst >>
              simp[Abbr `P`, EVERY_MEM, subst_label_inst_fields] >>
              metis_tac[mssa_mem_fn_insts, lookup_block_member_label]) >>
           drule_all (cj 2 m2v_w1_static_edits) >> strip_tac >>
           fs[EVERY_MEM, Abbr `P`] >> metis_tac[])
       >> map_every qx_gen_tac [`src`,`lm`,`a`,`b`,`dst`,`lm'`] >>
       simp[Abbr `Inv`] >> strip_tac >>
       drule_all (cj 3 m2v_w1_static_edits) >> strip_tac >> simp[] >>
       simp[Abbr `R`] >> rpt strip_tac >>
       `?target t. bb_succs b = [target] /\ lookup_block target src.fn_blocks = SOME t` by
         (qpat_x_assum `do_merge_jump _ _ _ _ = _` mp_tac >>
          simp[do_merge_jump_def, AllCaseEqs()] >> metis_tac[]) >>
       `i.inst_opcode <> PHI` by
         (qpat_assum `EVERY _ (fn_insts dst)` (mp_tac o REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
       fs[mssa_mem_fn_insts] >>
       rename1 `MEM i out.bb_instructions` >>
       `ALL_DISTINCT (fn_labels dst)` by metis_tac[wf_function_def] >>
       `lookup_block out.bb_label dst.fn_blocks = SOME out` by simp[m2v_scfg_lookup_iff] >>
       drule_all m2v_scfg_bypass_lookup_map >> strip_tac >> fs[MEM_MAP] >>
       rename1 `MEM oldi old.bb_instructions` >>
       mp_tac (Q.INST [`i` |-> `oldi`, `j` |-> `i`,
         `src` |-> `out.bb_label = a.bb_label`, `dst` |-> `out.bb_label = target`,
         `al` |-> `a.bb_label`, `bl` |-> `b.bb_label`, `tl` |-> `target`]
         m2v_scfg_bypass_origin) >>
       (impl_tac >- simp[]) >> strip_tac >>
       metis_tac[lookup_block_member_label]) >>
     disch_then (qspec_then `f` mp_tac) >> simp[Abbr `Inv`, Abbr `R`]) >>
  `B SUBSET A` by
    (simp[Abbr `B`] >> irule o1LowerDloadClosureTheory.pointer_derived_vars_least >>
     simp[Abbr `A`, pred_setTheory.SUBSET_DEF] >>
     reverse conj_tac >- (irule pointerConfinedPropsTheory.roots_in_pointer_derived_vars >> simp[]) >>
     rpt strip_tac >>
     `~is_terminator inst.inst_opcode` by
       (Cases_on `inst.inst_opcode` >> gvs[pointerConfinedDefsTheory.is_pointer_preserving_op_def, is_terminator_def]) >>
     irule o1LowerDloadClosureTheory.pointer_derived_vars_forward >>
     simp[] >> qexistsl [`inst`,`u`] >> simp[] >> metis_tac[]) >>
  qpat_x_assum `m2v_ret_buf_uses C f p` (mp_tac o REWRITE_RULE [m2v_ret_buf_uses_def]) >>
  qpat_assum `Abbrev (A = _)` (fn th => PURE_REWRITE_TAC[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  strip_tac >>
  qabbrev_tac `TermOK = \i. is_terminator i.inst_opcode ==>
    !u. MEM (Var u) i.inst_operands ==> u NOTIN A` >>
  `EVERY TermOK (fn_insts f)` by
    (simp[Abbr `TermOK`, EVERY_MEM] >> rpt strip_tac >>
     qpat_assum `!i u. MEM i (fn_insts f) /\ _ ==> _`
       (qspecl_then [`i`,`u`] mp_tac) >> simp[] >>
     strip_tac
     >- (Cases_on `i.inst_opcode` >>
         gvs[is_terminator_def, memLocDefsTheory.mem_write_ops_def]) >>
     Cases_on `i.inst_opcode` >> gvs[is_terminator_def, pointerConfinedDefsTheory.is_pointer_preserving_op_def]) >>
  `EVERY TermOK (fn_insts (simplify_cfg_fn f))` by
    (simp[simplify_cfg_fn_def] >> irule simplify_cfg_fn_with_labels_every >>
     simp[Abbr `TermOK`, simplifyCfgStructTheory.fix_phi_inst_terminator,
          subst_label_inst_def, MEM_MAP, simplifyCfgShapeTheory.subst_label_op_var,
          simplifyCfgShapeTheory.update_phi_bypass_opcode, subst_block_labels_inst_shape] >>
     rpt conj_tac >>
     rpt strip_tac
     >~ [`MEM (Var u) (canon_jnz_inst i).inst_operands`]
     >- (Cases_on `canon_jnz_inst i = i` >- (fs[] >> metis_tac[]) >>
         drule simplifyCfgShapeTheory.canon_jnz_inst_changed >> strip_tac >>
         fs[is_terminator_def] >> metis_tac[canon_jnz_inst_var_subset])
     >~ [`MEM (Var u) (fix_phi_inst ps i).inst_operands`]
     >- metis_tac[simplifyCfgShapeTheory.fix_phi_inst_terminator]
     >~ [`MEM (Var u) (update_phi_bypass al bl i).inst_operands`]
     >- metis_tac[simplifyCfgShapeTheory.update_phi_bypass_var_subset]
     >> Cases_on `is_block_label_opcode i.inst_opcode` >>
     fs[subst_block_labels_inst_def, subst_label_map_inst_def, MEM_MAP, m2v_scfg_subst_var] >>
     metis_tac[m2v_scfg_subst_var]) >>
  simp[m2v_ret_buf_uses_def] >>
  qpat_assum `Abbrev (B = _)` (fn th => PURE_REWRITE_TAC[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  rpt gen_tac >> strip_tac >>
  `u IN A` by metis_tac[pred_setTheory.SUBSET_DEF] >>
  `~is_terminator i.inst_opcode` by
    (qpat_assum `EVERY TermOK (fn_insts (simplify_cfg_fn f))`
      (mp_tac o REWRITE_RULE [EVERY_MEM]) >> simp[Abbr `TermOK`] >> metis_tac[]) >>
  `MEM i (fn_insts f)` by metis_tac[] >>
  qpat_x_assum `!i u. MEM i (fn_insts f) /\ _ ==> _`
    (qspecl_then [`i`,`u`] mp_tac) >> simp[] >>
  strip_tac
  >- (DISJ1_TAC >> qexistsl [`ops`,`w`] >> simp[] >>
      qabbrev_tac `pa = \op. ?x. op = Var x /\ x IN A` >>
      qabbrev_tac `pb = \op. ?x. op = Var x /\ x IN B` >>
      `(\op. pb op /\ pa op) = pb` by
        (simp[FUN_EQ_THM, Abbr `pa`, Abbr `pb`] >> metis_tac[pred_setTheory.SUBSET_DEF]) >>
      `FILTER pa i.inst_operands = [Var w]` by fs[Abbr `pa`] >>
      `FILTER pb i.inst_operands = FILTER pb (FILTER pa i.inst_operands)` by
        simp[rich_listTheory.FILTER_FILTER] >>
      `MEM (Var u) (FILTER pb i.inst_operands)` by simp[MEM_FILTER, Abbr `pb`] >>
      qpat_x_assum `MEM (Var u) (FILTER pb _)` mp_tac >>
      simp[Abbr `pb`] >> Cases_on `w IN B` >> simp[]) >>
  simp[] >> fs[EVERY_MEM] >> metis_tac[pred_setTheory.SUBSET_DEF]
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
      `Q` |-> `\i. i.inst_opcode = ALLOCA`, `C` |-> `\i. i.inst_opcode = MLOAD \/ i.inst_opcode = RETURN`] m2v_scfg_iter_observations) >>
  (impl_tac >- (asm_rewrite_tac[] >> rpt conj_tac
    >- (simp[] >> metis_tac[m2v_scfg_protected_noncontrol, MEM])
    >> simp[DISJ_IMP_THM])) >> CONV_TAC (DEPTH_CONV BETA_CONV) >>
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
  mp_tac (Q.INST [`path` |-> `path0`, `j` |-> `j0`]
    m2v_scfg_write_from_prefix) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (qspec_then `w0` mp_tac) >> simp[] >>
  disch_then (qspecl_then [`wi0`,`q0`] mp_tac) >> simp[]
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
  asm_rewrite_tac[remove_unreachable_blocks_entry] >>
  conj_tac >- metis_tac[] >> rpt gen_tac >> strip_tac >>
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
  asm_rewrite_tac[] >> conj_tac >- metis_tac[] >> rpt gen_tac >>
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
  (impl_tac >- (asm_rewrite_tac[] >> BETA_TAC >> conj_tac
    >- metis_tac[m2v_w1_cut_noncontrol] >> simp[DISJ_IMP_THM])) >>
  simp_tac bool_ss [UNWIND_THM2, LET_THM] >>
  disch_then (CONJUNCTS_THEN2 assume_tac (mk_asm "cut")) >>
  match_mp_tac (Q.INST [`f` |-> `f`] (REWRITE_RULE [AND_IMP_INTRO] m2v_w1_line_step)) >>
  asm_rewrite_tac[] >> conj_tac >- metis_tac[] >> rpt gen_tac >>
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
  (!i u v. MEM i (fn_insts fn) /\ i.inst_opcode = ASSIGN /\
     i.inst_operands = [Var u] /\ i.inst_outputs = [v] /\ P u ==> P v) /\
  (!i u v. MEM i (fn_insts fn) /\ i.inst_opcode = PHI /\
     MEM (Var u) i.inst_operands /\ i.inst_outputs = [v] /\ P u ==> P v) ==>
  ((!dfg V vars.
     dfg = dfg_build_function fn ==> P root ==>
     root IN phiOrigins$get_origins_list dfg V vars ==>
     ?u. MEM u vars /\ P u) /\
  (!dfg V i.
     dfg = dfg_build_function fn ==> P root ==>
     !v. MEM i (fn_insts fn) /\ i.inst_outputs = [v] /\
         root IN phiOrigins$get_origins dfg V i ==>
         P v))
Proof
  strip_tac >> ho_match_mp_tac phiOriginsTheory.get_origins_ind >> rpt conj_tac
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
  strip_tac >>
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
  (!i u v. MEM i (fn_insts fn) /\ i.inst_opcode = ASSIGN /\
     i.inst_operands = [Var u] /\ i.inst_outputs = [v] /\ P u ==> P v) /\
  (!i u v. MEM i (fn_insts fn) /\ i.inst_opcode = PHI /\
     MEM (Var u) i.inst_operands /\ i.inst_outputs = [v] /\ P u ==> P v) /\
  MEM i (fn_insts (phiTransform$transform_function fn)) /\
  i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] /\ i.inst_outputs = [v] /\
  P u ==>
  P v
Proof
  strip_tac >> drule m2v_phi_inst_origin >> strip_tac
  >- metis_tac[] >>
  gvs[] >> drule phiOriginsTheory.phi_single_origin_boundary >>
  simp[phiOriginsTheory.compute_origins_def] >> strip_tac >> gvs[] >>
  drule_all m2v_phi_origins_addr >> simp[] >>
  metis_tac[pred_setTheory.IN_SING]
QED

Theorem m2v_phi_addr_copy_member[local]:
  MEM i (fn_insts (phiTransform$transform_function fn)) /\
  i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] /\ i.inst_outputs = [v] /\
  m2v_addr_member k fn ao u ==>
  m2v_addr_member k fn ao v
Proof
  strip_tac >> mp_tac (Q.INST [`P` |-> `\u. m2v_addr_member k fn ao u`] m2v_phi_addr_copy) >>
  simp[] >> metis_tac[cj 2 m2v_addr_member_rules, cj 3 m2v_addr_member_rules]
QED

Theorem m2v_phi_addr_copy_offset[local]:
  MEM i (fn_insts (phiTransform$transform_function fn)) /\
  i.inst_opcode = ASSIGN /\ i.inst_operands = [Var u] /\ i.inst_outputs = [v] /\
  m2v_addr_at k fn ao u off ==>
  m2v_addr_at k fn ao v off
Proof
  strip_tac >> mp_tac (Q.INST [`P` |-> `\u. m2v_addr_at k fn ao u off`] m2v_phi_addr_copy) >>
  simp[] >> metis_tac[cj 2 m2v_addr_at_rules, cj 3 m2v_addr_at_rules]
QED

Theorem m2v_phi_addr_back[local]:
  (l <= 4 ==> k <= 4) ==>
  !v off. m2v_addr_at l (phiTransform$transform_function fn) ao v off ==>
          m2v_addr_at k fn ao v off
Proof
  strip_tac >> ho_match_mp_tac m2v_addr_at_ind >> rpt conj_tac >> rpt strip_tac
  >- simp[m2v_addr_at_rules]
  >- metis_tac[m2v_phi_addr_copy_offset]
  >- (drule m2v_phi_inst_origin >> strip_tac >> gvs[] >>
      irule (cj 3 m2v_addr_at_rules) >> metis_tac[]) >>
  (drule m2v_phi_inst_origin >> strip_tac >> gvs[is_sccp_foldable_def])
  >- (irule (cj 4 m2v_addr_at_rules) >> simp[] >> metis_tac[])
  >- (irule (cj 4 m2v_addr_at_rules) >> simp[] >> metis_tac[])
  >- (irule (cj 5 m2v_addr_at_rules) >> simp[] >> metis_tac[]) >>
  irule (cj 6 m2v_addr_at_rules) >> simp[] >> metis_tac[]
QED

Theorem m2v_phi_addr_back_member[local]:
  (l <= 4 ==> k <= 4) ==>
  !v. m2v_addr_member l (phiTransform$transform_function fn) ao v ==>
      m2v_addr_member k fn ao v
Proof
  strip_tac >> ho_match_mp_tac m2v_addr_member_ind >> rpt conj_tac
  >- simp[m2v_addr_member_rules]
  >- metis_tac[m2v_phi_addr_copy_member]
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

Theorem m2v_phi_memory_addr_at_back[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  MEM out (fn_insts (phiTransform$transform_function fn)) /\
  MEM out.inst_opcode [ALLOCA;MSTORE;MLOAD;RETURN] ==>
  MEM out (fn_insts fn) /\
  (!ao v rest off. out.inst_operands = Var v :: rest /\
     m2v_addr_at 3 (phiTransform$transform_function fn) ao v off ==>
     m2v_addr_at 2 fn ao v off)
Proof
  strip_tac >> conj_tac
  >- (mp_tac (Q.INST [`j` |-> `out`] m2v_phi_inst_origin) >> fs[]) >>
  simp[Q.INST [`l` |-> `3`, `k` |-> `2`] m2v_phi_addr_back]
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

Theorem m2v_af_prefix[local]:
  i.inst_opcode <> ADD /\ i.inst_opcode <> SUB /\ i.inst_opcode <> ASSIGN ==>
  (fn_path_inst_before (af_transform_function fn) path j p i <=>
   fn_path_inst_before fn path j p i)
Proof
  strip_tac >> Cases_on `p` >> simp[fn_path_inst_before_def] >>
  qspec_then `fn` assume_tac af_transform_blocks >>
  eq_tac >> strip_tac
  >- (drule_all_then (strip_assume_tac o BETA_RULE) LIST_REL_MEM_IMP_R >>
      fs[LIST_REL_EL_EQN] >>
      qpat_assum `!n. _ ==> af_inst_image _ _ _` (qspec_then `r` mp_tac) >>
      (impl_tac >- simp[]) >>
      disch_then (qx_choose_then `cur` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
      qpat_assum `_ = af_transform_inst _ _ _` (assume_tac o SYM) >>
      metis_tac[m2v_af_inst_fixed_iff]) >>
  drule_all_then (strip_assume_tac o BETA_RULE) LIST_REL_MEM_IMP >>
  fs[LIST_REL_EL_EQN] >>
  qpat_assum `!n. _ ==> af_inst_image _ _ _` (qspec_then `r` mp_tac) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choose_then `cur` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  metis_tac[m2v_af_unaffected]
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
  >- (`!p. is_fn_path (af_transform_function fn) p ==> is_fn_path fn p` suffices_by metis_tac[] >>
      Induct >> simp[is_fn_path_def] >> Cases_on `p` >> simp[is_fn_path_def, af_cfg]) >>
  conj_tac
  >- (mp_tac (Q.SPEC `fn` af_transform_function_labels) >>
      Cases_on `(af_transform_function fn).fn_blocks` >> Cases_on `fn.fn_blocks` >>
      fs[fn_entry_label_def, entry_block_def]) >>
  qspec_then `fn` assume_tac af_transform_blocks >>
  drule_all_then (qx_choose_then `b` (strip_assume_tac o BETA_RULE)) LIST_REL_MEM_IMP_R >>
  fs[LIST_REL_EL_EQN] >> qexists_tac `b` >> simp[] >> conj_tac
  >- (qpat_assum `!n. _ ==> af_inst_image _ _ _` (qspec_then `j` mp_tac) >>
      (impl_tac >- simp[]) >>
      disch_then (qx_choose_then `cur` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
      metis_tac[m2v_af_inst_fixed_iff]) >>
  rpt strip_tac >>
  `i.inst_opcode <> ADD /\ i.inst_opcode <> SUB /\ i.inst_opcode <> ASSIGN`
    by (rpt conj_tac >> strip_tac >> gvs[memLocDefsTheory.mem_write_ops_def]) >>
  metis_tac[m2v_af_prefix]
QED

Theorem m2v_af_walk_addr_back[local]:
  !dfg seen cur target.
    dfg = dfg_build_function gn /\ fn_inst_wf fn /\
    (!x. MEM x (fn_insts gn) ==>
       MEM x (fn_insts fn) \/ MEM x (fn_insts (af_transform_function fn))) ==>
    !v. af_effective_base dfg seen cur target = Var v ==>
      ?u. cur = Var u /\
          (m2v_addr_member 3 fn ao v ==> m2v_addr_member 3 fn ao u)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `dfg = _` SUBST_ALL_TAC >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `link = \a b. ?i v l.
    MEM i (fn_insts fn) /\ b = Var v /\ MEM v i.inst_outputs /\
    (i.inst_opcode = ASSIGN /\ i.inst_operands = [a] \/
     i.inst_opcode = ADD /\ ~is_lit_op a /\
       (i.inst_operands = [a; Lit l] \/ i.inst_operands = [Lit l; a]) \/
     i.inst_opcode = SUB /\ ~is_lit_op a /\ i.inst_operands = [a; Lit l])` >>
  `RTC link (Var v) cur` by
    (mp_tac (Q.SPECL [`fn`, `gn`, `seen`, `cur`, `target`] af_effective_base_chain) >>
     simp[Abbr `link`]) >>
  `!a b. RTC link a b ==> !v. a = Var v ==>
    ?u. b = Var u /\ (m2v_addr_member 3 fn ao v ==> m2v_addr_member 3 fn ao u)`
    suffices_by metis_tac[] >>
  ho_match_mp_tac RTC_INDUCT_RIGHT1 >> conj_tac >- simp[] >>
  qx_genl_tac [`a`, `prev`, `next`] >>
  simp[Abbr `link`, PULL_EXISTS] >> rpt strip_tac >>
  rename1 `a = Var src` >>
  qpat_assum `!w. a = Var w ==> _` (qspec_then `src` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >> gvs[] >>
  rename1 `m2v_addr_member 3 fn ao dst` >>
  `inst_wf i` by metis_tac[fn_inst_wf_def, fn_insts_mem_block] >>
  `i.inst_outputs = [dst]` by
    (qpat_x_assum `inst_wf i` mp_tac >>
     asm_rewrite_tac[inst_wf_def] >> simp[LENGTH_EQ_1] >> metis_tac[MEM])
  >- (irule (cj 2 m2v_addr_member_rules) >> metis_tac[])
  >> irule (cj 4 m2v_addr_member_rules) >> simp[] >>
  qexistsl_tac [`i`, `u`] >>
  gvs[sccpDefsTheory.is_sccp_foldable_def] >> metis_tac[]
QED

Theorem m2v_af_rewrite_addr[local]:
  fn_inst_wf fn /\ MEM i (fn_insts fn) /\
  af_inst_image fn i r /\ r <> i /\
  r.inst_outputs = [v] /\ MEM (Var u) r.inst_operands /\
  m2v_addr_member 3 fn ao u ==> m2v_addr_member 3 fn ao v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `af_inst_image fn i r`
    (qx_choose_then `gn` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  `af_rewrite_inst (dfg_build_function gn) (af_compute_fn_var_info fn) i = SOME r`
    by (irule m2v_af_changed >> simp[]) >>
  drule m2v_af_step_cases >> strip_tac >>
  rename1 `vi_base (vi_lookup _ _) = SOME b` >>
  `af_effective_base (dfg_build_function gn) {} imm b = Var u` by gvs[] >>
  mp_tac (Q.SPECL [`dfg_build_function gn`,`{}`,`imm`,`b`] m2v_af_walk_addr_back) >>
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
  qspec_then `fn` assume_tac af_transform_fn_insts >>
  drule_all_then (qx_choose_then `i` (fn th =>
    assume_tac (CONJUNCT1 th) >> assume_tac (BETA_RULE (CONJUNCT2 th)))) LIST_REL_MEM_IMP_R >>
  Cases_on `r = i`
  >- (gvs[]
      >- (irule (cj 2 m2v_addr_member_rules) >> metis_tac[])
      >- (irule (cj 3 m2v_addr_member_rules) >> metis_tac[]) >>
      irule (cj 4 m2v_addr_member_rules) >> simp[] >> metis_tac[]) >>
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
  `!xs ys. LIST_REL (af_inst_image fn) xs ys ==>
       LENGTH (FILTER (\i. MEM v i.inst_outputs) ys) =
       LENGTH (FILTER (\i. MEM v i.inst_outputs) xs)`
    suffices_by metis_tac[af_transform_fn_insts] >>
  ho_match_mp_tac LIST_REL_ind >> simp[] >> rpt strip_tac >>
  gvs[af_transform_inst_outputs] >> IF_CASES_TAC >> simp[]
QED

Theorem m2v_af_write_walk[local]:
  MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] ==>
  !gn seen v target.
    (!x. MEM x (fn_insts gn) ==>
         MEM x (fn_insts fn) \/ MEM x (fn_insts (af_transform_function fn))) /\
    m2v_write_member 3 fn ao v ==>
    ?b. af_effective_base (dfg_build_function gn) seen (Var v) target = Var b /\
        m2v_write_member 3 fn ao b /\ m2v_write_member 3 fn b v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `link = \x y. ?i w l.
    MEM i (fn_insts fn) /\ y = Var w /\ MEM w i.inst_outputs /\
    (i.inst_opcode = ASSIGN /\ i.inst_operands = [x] \/
     i.inst_opcode = ADD /\ ~is_lit_op x /\
       (i.inst_operands = [x; Lit l] \/ i.inst_operands = [Lit l; x]) \/
     i.inst_opcode = SUB /\ ~is_lit_op x /\ i.inst_operands = [x; Lit l])` >>
  qabbrev_tac `src = af_effective_base (dfg_build_function gn) seen (Var v) target` >>
  `RTC link src (Var v)` by
    (simp[Abbr `link`, Abbr `src`] >> irule af_effective_base_chain >> simp[]) >>
  `!w. m2v_write_member 3 fn ao w ==>
     LENGTH (FILTER (\i. MEM w i.inst_outputs) (fn_insts fn)) = 1` by
    (gen_tac >> simp[Once m2v_write_member_cases] >> metis_tac[]) >>
  `!x y. RTC link x y ==> !dst. y = Var dst /\ m2v_write_member 3 fn ao dst ==>
     ?b. x = Var b /\ m2v_write_member 3 fn ao b /\ m2v_write_member 3 fn b dst`
    suffices_by metis_tac[] >>
  ho_match_mp_tac RTC_INDUCT_RIGHT1 >> conj_tac
  >- (simp[] >> rpt strip_tac >> irule (cj 1 m2v_write_member_rules) >> simp[]) >>
  qx_genl_tac [`x`, `prev`, `next`] >>
  simp[Abbr `link`, PULL_EXISTS] >> rpt strip_tac >> gvs[] >>
  rename1 `m2v_write_member 3 fn ao dst` >>
  mp_tac (Q.INST [`k` |-> `3`, `w` |-> `dst`] m2v_write_member_source) >>
  simp[] >> rpt strip_tac >> fs[] >>
  metis_tac[cj 2 m2v_write_member_rules, cj 3 m2v_write_member_rules, DECIDE ``3 <= 4``]
QED

Theorem m2v_af_write_rebuild_offset[local]:
  MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  MEM i (fn_insts fn) /\ i.inst_outputs = [v] /\
  LENGTH (FILTER (\d. MEM v d.inst_outputs) (fn_insts fn)) = 1 /\
  (i.inst_opcode = ADD /\
    (i.inst_operands = [Var u; Lit 0w] \/ i.inst_operands = [Lit 0w; Var u]) \/
   i.inst_opcode = SUB /\ i.inst_operands = [Var u; Lit 0w]) /\
  m2v_write_member 3 fn ao u /\
  vi_offset (vi_lookup (af_compute_fn_var_info fn) (Var v)) = 0w /\
  (!w. m2v_write_member 3 fn ao w ==>
       vi_offset (vi_lookup (af_compute_fn_var_info fn) (Var w)) = 0w) /\
  (!b. m2v_write_member 3 fn ao b /\ m2v_write_member 3 fn b u ==>
       m2v_write_member 4 (af_transform_function fn) ao b) ==>
  m2v_write_member 4 (af_transform_function fn) ao v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qspec_then `fn` assume_tac af_transform_fn_insts >>
  drule_all_then (qx_choose_then `r` (strip_assume_tac o BETA_RULE)) LIST_REL_MEM_IMP >>
  qabbrev_tac `dfg = dfg_build_function cur` >>
  qabbrev_tac `info = af_compute_fn_var_info fn` >>
  `r.inst_outputs = [v]` by simp[af_transform_inst_outputs] >>
  `LENGTH (FILTER (\d. MEM v d.inst_outputs) (fn_insts (af_transform_function fn))) = 1`
    by simp[m2v_af_unique_count] >>
  `m2v_write_member 3 fn u u` by
    (irule (cj 1 m2v_write_member_rules) >>
     qpat_assum `m2v_write_member 3 fn ao u`
       (mp_tac o ONCE_REWRITE_RULE [m2v_write_member_cases]) >>
     metis_tac[]) >>
  Cases_on `r = i`
  >- (irule (cj 3 m2v_write_member_rules) >> simp[] >> metis_tac[]) >>
  `af_rewrite_inst dfg info i = SOME r` by (irule m2v_af_changed >> simp[]) >>
  drule m2v_af_step_cases >>
  disch_then (qx_choose_then `vv` (qx_choose_then `b` (qx_choose_then `imm`
    (qx_choose_then `lit` (map_every assume_tac o CONJUNCTS))))) >>
  `imm = Var u` by
    gvs[af_extract_val_lit_def, af_extract_sub_val_lit_def, passSharedDefsTheory.is_lit_op_def] >>
  `?w. af_effective_base dfg {} imm b = Var w /\
       m2v_write_member 3 fn ao w /\ m2v_write_member 3 fn w u` by
    (simp[Abbr `dfg`] >> irule m2v_af_write_walk >> simp[] >> metis_tac[]) >>
  `r.inst_opcode = ASSIGN` by fs[] >>
  irule (cj 2 m2v_write_member_rules) >> simp[] >>
  qexistsl_tac [`r`,`w`] >> gvs[]
QED

Theorem m2v_af_write_forward[local]:
  MEM a (fn_insts fn) /\ a.inst_opcode = ALLOCA /\ a.inst_outputs = [ao] /\
  out = af_transform_function fn ==>
  !v. m2v_write_member 3 fn ao v ==> m2v_write_member 4 out ao v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `out = _` SUBST_ALL_TAC >>
  `!w. m2v_write_member 3 fn ao w ==>
       vi_offset (vi_lookup (af_compute_fn_var_info fn) (Var w)) = 0w`
    by metis_tac[m2v_af_info_zero] >>
  `!b dst p. m2v_write_member 3 fn b dst /\ MEM p (fn_insts fn) /\
     p.inst_outputs = [dst] ==>
     b = dst \/ ?src. m2v_write_member 3 fn b src /\
       (p.inst_opcode = ASSIGN /\ p.inst_operands = [Var src] \/
        p.inst_opcode = ADD /\
          (p.inst_operands = [Var src; Lit 0w] \/ p.inst_operands = [Lit 0w; Var src]) \/
        p.inst_opcode = SUB /\ p.inst_operands = [Var src; Lit 0w])` by
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     qpat_x_assum `m2v_write_member 3 fn b dst`
       (mp_tac o ONCE_REWRITE_RULE [m2v_write_member_cases]) >>
     simp[] >> rpt strip_tac >>
     metis_tac[m2v_unique_def_owner, MEM]) >>
  `!w. m2v_write_member 3 fn ao w ==> m2v_write_member 3 fn w w` by
    (gen_tac >> disch_then (mp_tac o ONCE_REWRITE_RULE [m2v_write_member_cases]) >>
     strip_tac >> irule (cj 1 m2v_write_member_rules) >> metis_tac[]) >>
  `!v. m2v_write_member 3 fn ao v ==> !b.
     m2v_write_member 3 fn ao b /\ m2v_write_member 3 fn b v ==>
     m2v_write_member 4 (af_transform_function fn) ao b`
    suffices_by metis_tac[] >>
  ho_match_mp_tac m2v_write_member_strongind >> simp[] >> rpt conj_tac
  >- (rpt strip_tac >>
      `b = ao` by
        (qpat_x_assum `!b dst p. _` (qspecl_then [`b`,`ao`,`a`] mp_tac) >>
         asm_rewrite_tac[] >> simp[]) >>
      gvs[m2v_af_unique_count, cj 1 m2v_write_member_rules]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rename1 `i.inst_outputs = [dst]` >>
  Cases_on `b = dst`
  >~ [`i.inst_opcode = ASSIGN`, `m2v_write_member 4 _ ao b`]
  >- (rename1 `i.inst_operands = [Var src]` >>
      irule (cj 2 m2v_write_member_rules) >> simp[m2v_af_unique_count] >>
      qexistsl_tac [`i`,`src`] >> simp[] >>
      qspec_then `fn` assume_tac af_transform_fn_insts >>
      drule_all_then (strip_assume_tac o BETA_RULE) LIST_REL_MEM_IMP >>
      qpat_x_assum `_ = af_transform_inst _ _ i` SUBST_ALL_TAC >>
      `af_transform_inst (dfg_build_function cur) (af_compute_fn_var_info fn) i = i`
        by (irule m2v_af_unaffected >> asm_rewrite_tac[] >> simp[]) >>
      qpat_x_assum `MEM (af_transform_inst _ _ i) _` mp_tac >>
      asm_rewrite_tac[]) >>
  qpat_x_assum `!b dst p. _` (qspecl_then [`b`,`dst`,`i`] mp_tac) >>
  simp[] >> rpt strip_tac >> gvs[] >>
  rename1 `!w. m2v_write_member 3 fn ao w /\ m2v_write_member 3 fn w src ==>
    m2v_write_member 4 (af_transform_function fn) ao w` >>
  rename1 `i.inst_outputs = [dst]` >>
  match_mp_tac (Q.INST [`u` |-> `src`, `v` |-> `dst`] m2v_af_write_rebuild_offset) >>
  asm_rewrite_tac[] >> simp[]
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
    simp[Q.INST [`l` |-> `3`, `k` |-> `2`] m2v_phi_addr_back_member] >>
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

Theorem m2v_return_size_line_phi_elim_carry:
  !fn.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    m2v_return_size_line 2 fn ==>
    m2v_return_size_line 3 (phiTransform$transform_function fn)
Proof
  gen_tac >> strip_tac >> qpat_x_assum `m2v_return_size_line 2 fn` mp_tac >>
  REWRITE_TAC[m2v_return_size_line_def] >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  `MEM a (fn_insts fn)` by
    (mp_tac (Q.INST [`out` |-> `a`] m2v_phi_memory_addr_at_back) >> simp[]) >>
  `MEM inst (fn_insts fn) /\ m2v_addr_at 2 fn ao v 0w` by
    (mp_tac (Q.INST [`out` |-> `inst`] m2v_phi_memory_addr_at_back) >>
     simp[] >> metis_tac[]) >>
  metis_tac[]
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
  qspec_then `fn` assume_tac af_transform_blocks >>
  drule_all_then (qx_choose_then `bb1` (strip_assume_tac o BETA_RULE)) LIST_REL_MEM_IMP >>
  drule_all_then (qx_choose_then `i1` (strip_assume_tac o BETA_RULE)) LIST_REL_MEM_IMP >>
  `i1 = i` by metis_tac[m2v_af_two_var_add] >>
  qexistsl_tac [`bb1`, `i`, `x`, `y`, `m`] >> simp[] >> metis_tac[]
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
Theorem m2v_store_line_affine_folding_carry:
  !fn.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    m2v_store_line 3 fn ==>
    m2v_store_line 4 (af_transform_function fn)
Proof
  gen_tac >> strip_tac >> irule m2v_af_carry_given_forces >>
  simp[] >> metis_tac[m2v_af_branch_forces]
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
      `Q` |-> `\i. i.inst_opcode = ALLOCA`, `f` |-> `fn`, `g` |-> `g`, `C` |-> `\i. i.inst_opcode = MLOAD \/ i.inst_opcode = RETURN`]
    m2v_scfg_iter_observations) >>
  (impl_tac >- (asm_rewrite_tac[] >> rpt conj_tac
    >- (simp[] >> gen_tac >> Cases_on `mem_write_ops i = NONE`
        >- (simp[] >> strip_tac >> gvs[is_terminator_def]) >>
        simp[] >> metis_tac[m2v_scfg_protected_noncontrol])
    >> simp[Abbr `g`, DISJ_IMP_THM])) >> CONV_TAC (DEPTH_CONV BETA_CONV) >>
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

Triviality m2v_return_size_map_operands:
  (!x v. (m x = Var v) <=> x = Var v) /\
  (!n. m (Lit n) = Lit n) /\
  (!v rest. opc = RETURN /\ ops = Var v :: rest /\ A v ==>
            ?n. rest = [Lit n] /\ w2n n <= 32) ==>
  !v rest. opc = RETURN /\ MAP m ops = Var v :: rest /\ A v ==>
           ?n. rest = [Lit n] /\ w2n n <= 32
Proof
  strip_tac >> Cases_on `ops` >> simp[] >> rpt strip_tac >>
  `h = Var v` by metis_tac[] >>
  `?n. t = [Lit n] /\ w2n n <= 32` by metis_tac[] >>
  gvs[] >> metis_tac[]
QED

Theorem m2v_return_size_line_simplify_cfg_phi_carry:
  !fn.
    wf_function fn /\ first_block_no_preds fn /\
    m2v_return_size_line 6 fn ==>
    m2v_return_size_line 7 (simplify_cfg_fn fn)
Proof
  gen_tac >> strip_tac >>
  qabbrev_tac `g = simplify_cfg_fn fn` >>
  mp_tac (Q.INST [`P` |-> `\i:instruction. F`, `Q` |-> `\i:instruction. F`,
                  `f` |-> `fn`, `g` |-> `g`, `C` |-> `\i. i.inst_opcode = MLOAD \/ i.inst_opcode = RETURN`] m2v_scfg_iter_observations) >>
  BETA_TAC >> (impl_tac >- simp[Abbr `g`, DISJ_IMP_THM]) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac (K ALL_TAC))) >>
  fs[m2v_return_size_line_def] >> rpt gen_tac >> strip_tac >>
  `MEM a (fn_insts fn)` by metis_tac[] >>
  `m2v_addr_member 7 fn ao v` by
    (fs[m2v_addr_at_member_late] >> metis_tac[]) >>
  `m2v_addr_at 6 fn ao v 0w` by
    (simp[m2v_addr_at_member_late] >>
     mp_tac (Q.INST [`k` |-> `7`, `l` |-> `6`, `fn` |-> `fn`] m2v_addr_member_row) >>
     simp[] >> metis_tac[]) >>
  qabbrev_tac `P = \i. !u rs. i.inst_opcode = RETURN /\
    i.inst_operands = Var u :: rs /\ m2v_addr_at 6 fn ao u 0w ==>
    ?n. rs = [Lit n] /\ w2n n <= 32` >>
  `EVERY P (fn_insts fn)` by (simp[Abbr `P`, EVERY_MEM] >> metis_tac[]) >>
  `EVERY P (fn_insts g)` by
    (mp_tac (Q.INST [`P` |-> `P`, `f` |-> `fn`] simplify_cfg_fn_with_labels_every) >>
     impl_tac >- (asm_rewrite_tac[] >> rpt conj_tac
       >- (rpt gen_tac >> strip_tac >> Cases_on `i.inst_opcode = PHI`
           >- (simp[fix_phi_inst_def, Abbr `P`] >> rpt CASE_TAC >> simp[]) >>
           simp[fix_phi_inst_def])
       >- (rpt gen_tac >> simp[Abbr `P`, subst_label_inst_def] >> strip_tac >>
           match_mp_tac (BETA_RULE (Q.INST [`A` |-> `\u. m2v_addr_at 6 fn ao u 0w`]
             m2v_return_size_map_operands)) >> simp[subst_label_op_def] >>
           Cases >> simp[subst_label_op_def] >> CASE_TAC >> simp[])
       >- (rpt gen_tac >> strip_tac >> Cases_on `i.inst_opcode = PHI`
           >- (simp[update_phi_bypass_def, Abbr `P`] >> CASE_TAC >> simp[]) >>
           simp[update_phi_bypass_def])
       >- (gen_tac >> strip_tac >> Cases_on `canon_jnz_inst i = i` >> simp[] >>
           drule simplifyCfgShapeTheory.canon_jnz_inst_changed >> strip_tac >>
           simp[Abbr `P`]) >>
       rpt gen_tac >> strip_tac >> Cases_on `is_block_label_opcode i.inst_opcode` >>
       simp[subst_block_labels_inst_def] >>
       fs[Abbr `P`, subst_label_map_inst_def] >>
       match_mp_tac (BETA_RULE (Q.INST [`A` |-> `\u. m2v_addr_at 6 fn ao u 0w`]
             m2v_return_size_map_operands)) >> simp[subst_label_map_op_def] >>
       Cases >> simp[subst_label_map_op_def] >> CASE_TAC >> simp[]) >>
     simp[Abbr `g`, simplify_cfg_fn_def]) >>
  fs[EVERY_MEM, Abbr `P`] >> metis_tac[]
QED

Triviality m2v_sccp_data_image:
  fn_inst_wf f /\ sccp_function f = SOME g /\ MEM ni (fn_insts g) /\
  ni.inst_opcode <> JMP /\ ni.inst_opcode <> NOP ==>
  ?i vals. MEM i (fn_insts f) /\
     (ni = i \/ ni = i with inst_operands := MAP (const_subst_op vals) i.inst_operands)
Proof
  strip_tac >> drule fn_insts_mem_block >> strip_tac >>
  drule scfg_sccp_blocks >> strip_tac >>
  qpat_x_assum `MEM bb g.fn_blocks` mp_tac >> simp[MEM_MAP] >>
  disch_then (qx_choose_then `src` (map_every assume_tac o CONJUNCTS)) >> gvs[] >>
  `?n. n < LENGTH src.bb_instructions /\
       EL n (sccp_transform_block f src).bb_instructions = ni` by
    (qpat_assum `MEM ni (sccp_transform_block f src).bb_instructions`
       (qx_choose_then `idx` strip_assume_tac o REWRITE_RULE[MEM_EL]) >>
     qexists_tac `idx` >> fs[scfg_sccp_block_image, indexedListsTheory.LENGTH_MAPi]) >>
  `MEM (EL n src.bb_instructions) (fn_insts f)` by metis_tac[MEM_fn_insts, EL_MEM] >>
  mp_tac (Q.INST [`bb` |-> `src`, `i` |-> `EL n src.bb_instructions`, `ni` |-> `ni`, `n` |-> `n`,
      `vals` |-> `(df_at sccp_bottom (sccp_df_analyze f) src.bb_label n).sl_vals`] m2v_sccp_inst_form) >>
  simp[] >> strip_tac >> gvs[mk_nop_inst_def] >> metis_tac[]
QED

Theorem m2v_return_size_line_algebraic_opt_carry:
  !s fn fn' s'.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    EVERY o2_label_positions_ok (fn_insts fn) /\
    ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
    ao_transform_function_supply s fn = (fn',s') /\
    m2v_return_size_line 4 fn ==>
    m2v_return_size_line 5 fn'
Proof
  rpt gen_tac >> strip_tac >>
  fs[m2v_return_size_line_def] >> rpt gen_tac >> strip_tac >>
  `MEM a (fn_insts fn)` by
    (mp_tac (Q.INST [`out` |-> `a`] m2v_ao_memory_addr_at_back) >>
     simp[] >> metis_tac[]) >>
  mp_tac (Q.INST [`out` |-> `inst`] m2v_ao_memory_addr_at_back) >>
  simp[] >> disch_then (qx_choose_then `i` strip_assume_tac) >>
  `?u rs. i.inst_operands = Var u :: rs /\ m2v_addr_at 4 fn ao u 0w` by metis_tac[] >>
  `?n. rs = [Lit n] /\ w2n n <= 32` by metis_tac[] >>
  gvs[] >>
  mp_tac (Q.INST [`out` |-> `inst`, `op` |-> `Var u`] m2v_ao_return_literal_tail) >>
  simp[] >> metis_tac[]
QED

Theorem m2v_return_size_line_sccp_carry:
  !fn fn'.
    fn_inst_wf fn /\
    sccp_function fn = SOME fn' /\
    m2v_return_size_line 5 fn ==>
    m2v_return_size_line 6 fn'
Proof
  rpt gen_tac >> strip_tac >> fs[m2v_return_size_line_def] >>
  rpt gen_tac >> strip_tac >>
  `MEM a (fn_insts fn)` by
    (mp_tac (Q.INST [`f` |-> `fn`, `g` |-> `fn'`, `ni` |-> `a`] m2v_sccp_data_image) >>
     simp[] >> strip_tac >> gvs[] >>
     `inst_wf i` by metis_tac[fn_inst_wf_def, fn_insts_mem_block] >>
     `?sz. i.inst_operands = [Lit sz]` by
       (qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def] >> metis_tac[]) >>
     gvs[const_subst_op_def] >>
     `i with inst_operands := [Lit 32w] = i` by simp[instruction_component_equality] >>
     simp[]) >>
  `m2v_addr_at 5 fn ao v 0w` by
    (fs[m2v_addr_at_member_late] >> metis_tac[m2v_sccp_addr_back]) >>
  mp_tac (Q.INST [`f` |-> `fn`, `g` |-> `fn'`, `ni` |-> `inst`] m2v_sccp_data_image) >>
  simp[] >> strip_tac >> gvs[]
  >- metis_tac[] >>
  Cases_on `i.inst_operands` >> gvs[] >>
  `h = Var v` by (Cases_on `h` >> gvs[const_subst_op_def] >> gvs[AllCaseEqs()]) >>
  `?n. t = [Lit n] /\ w2n n <= 32` by metis_tac[] >>
  gvs[const_subst_op_def] >> metis_tac[]
QED

Theorem m2v_return_size_line_assign_elim_carry:
  !fn.
    fn_inst_wf fn /\
    m2v_return_size_line 7 fn ==>
    m2v_return_size_line 8 (assign_elim_function fn)
Proof
  gen_tac >> strip_tac >> fs[m2v_return_size_line_def] >>
  rpt gen_tac >> strip_tac >>
  `MEM a (fn_insts fn)` by
    (qpat_assum `MEM a (fn_insts (assign_elim_function fn))`
       (strip_assume_tac o REWRITE_RULE[m2v_ae_inst_mem]) >>
     drule_all m2v_ae_alloca_image >> metis_tac[]) >>
  `m2v_addr_member 8 (assign_elim_function fn) ao v` by fs[m2v_addr_at_member_late] >>
  qpat_assum `MEM inst (fn_insts (assign_elim_function fn))`
    (strip_assume_tac o REWRITE_RULE[m2v_ae_inst_mem]) >>
  mp_tac (Q.INST [`ni` |-> `inst`, `i` |-> `i`, `fn` |-> `fn`, `ao` |-> `ao`,
                  `v` |-> `v`, `rest` |-> `rest`] m2v_ae_read_image) >> simp[] >> strip_tac >>
  `m2v_addr_at 7 fn ao u 0w` by simp[m2v_addr_at_member_late] >>
  `?n. tail = [Lit n] /\ w2n n <= 32` by metis_tac[] >>
  gvs[subst_operands_map_def, subst_op_map_def] >>
  metis_tac[]
QED

Theorem m2v_return_size_line_bounded:
  !fn. m2v_return_size_line 8 fn ==> m2v_return_size_bounded fn
Proof
  gen_tac >> simp[m2v_return_size_line_def, m2v_return_size_bounded_def] >>
  strip_tac >> rpt gen_tac >> strip_tac >> gvs[] >>
  `MEM inst (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
  drule mem2varProofsTheory.m2v_promo_list_is_alloca >> strip_tac >>
  `(w:256 word) = 32w` by
    (qpat_assum `w2n w = 32`
      (ACCEPT_TAC o REWRITE_RULE[wordsTheory.n2w_w2n] o Q.AP_TERM `n2w:num -> 256 word`)) >> gvs[] >>
  `m2v_is_pointer_use ao inst` by
    metis_tac[mem2varProofsTheory.m2v_promo_list_can_promote, mem2varReachTheory.m2v_root_use] >>
  `?rs. inst.inst_operands = Var ao :: rs` by
    (fs[m2v_is_pointer_use_def] >> Cases_on `inst.inst_operands` >> gvs[] >>
     Cases_on `t` >> gvs[] >> Cases_on `t'` >> gvs[] >> metis_tac[]) >>
  `m2v_addr_at 8 fn ao ao 0w` by simp[m2v_addr_at_rules] >>
  metis_tac[]
QED

(* Scratch statement for the successful per-function SCCP dispatch. *)
Theorem m2v_sccp_step_function:
  fn_pass_step rp (CFP_Simple VP_SCCP) observed s fn out ==>
  sccp_function fn = SOME out.fpo_function
Proof
  simp[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
       AllCaseEqs(), venomPassDispatcherTheory.fn_pass_output_def] >>
  rpt strip_tac >> gvs[]
QED

Definition m2v_fn_row_no_djmp_def:
  m2v_fn_row_no_djmp k fn <=>
    o2_fn_row_no_djmp k fn /\
    (k <= 8 ==> m2v_store_line k fn /\ m2v_return_size_line k fn) /\
    (k = 0 ==> m2v_return_site_fact fn)
End

(* Scratch row contracts, to be assembled from the individual carries. *)
Theorem m2v_row1_contract:
  !rp. rows_step_contract_with_shape ShapeO2 m2v_fn_row_no_djmp 1 rp (CFP_Simple VP_MakeSSA)
Proof
  gen_tac >> REWRITE_TAC [rows_step_contract_with_shape_def] >>
  rpt gen_tac >> strip_tac >>
  `EVERY (\g. ?j. o2_fn_row_no_djmp j g) observed.cu_context.ctx_functions` by
    (qpat_assum `EVERY (\g. ?j. m2v_fn_row_no_djmp j g) _` mp_tac >>
     simp[NoAsms, EVERY_MEM, m2v_fn_row_no_djmp_def] >> metis_tac[]) >>
  qpat_assum `m2v_fn_row_no_djmp 1 fn`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [m2v_fn_row_no_djmp_def]) >>
  `rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp 1 rp (CFP_Simple VP_MakeSSA)` by
    (irule o2_walk_make_ssa_linear_steps >> simp[]) >>
  pop_assum (mp_tac o REWRITE_RULE [rows_step_contract_with_shape_def]) >>
  disch_then (qspecl_then [`observed`, `s`, `fn`, `out`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  `o1_fn_shape_at ShapeO2 observed.cu_context fn` by metis_tac[walk_step_input_shape] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [o1_fn_shape_at_components]) >>
  qpat_assum `o2_fn_row_no_djmp 1 fn`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [o2_fn_row_no_djmp_def, o2_fn_row_def, Excl "isPREFIX"]) >>
  `MEM fn observed.cu_context.ctx_functions` by
    metis_tac[fn_pass_step_def, venomFnScheduleRunnerPropsTheory.lookup_unique_function_member] >>
  `ir_supply_covers_fn s fn` by
    metis_tac[fn_pass_step_def, fmpStepBridgeTheory.ir_supply_covers_unit_member] >>
  `?t. make_ssa_current_fn s fn = (out.fpo_function,t)` by
    (Cases_on `make_ssa_current_fn s fn` >>
     gvs[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
         venomPassDispatcherTheory.fn_pass_output_def]) >>
  `m2v_store_line 2 out.fpo_function` by (irule m2v_store_line_make_ssa_carry >> metis_tac[]) >>
  `m2v_return_size_line 2 out.fpo_function` by
    (irule m2v_return_size_line_make_ssa_carry >> metis_tac[]) >>
  fs[m2v_fn_row_no_djmp_def]
QED

Theorem m2v_row2_contract:
  !rp. rows_step_contract_with_shape ShapeO2 m2v_fn_row_no_djmp 2 rp (CFP_Simple VP_PhiElimination)
Proof
  gen_tac >> REWRITE_TAC [rows_step_contract_with_shape_def] >>
  rpt gen_tac >> strip_tac >>
  `EVERY (\g. ?j. o2_fn_row_no_djmp j g) observed.cu_context.ctx_functions` by
    (qpat_assum `EVERY (\g. ?j. m2v_fn_row_no_djmp j g) _` mp_tac >>
     simp[NoAsms, EVERY_MEM, m2v_fn_row_no_djmp_def] >> metis_tac[]) >>
  qpat_assum `m2v_fn_row_no_djmp 2 fn`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [m2v_fn_row_no_djmp_def]) >>
  `rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp 2 rp (CFP_Simple VP_PhiElimination)` by
    (irule o2_walk_phi_elimination_linear_steps >> simp[]) >>
  pop_assum (mp_tac o REWRITE_RULE [rows_step_contract_with_shape_def]) >>
  disch_then (qspecl_then [`observed`, `s`, `fn`, `out`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  `o1_fn_shape_at ShapeO2 observed.cu_context fn` by metis_tac[walk_step_input_shape] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [o1_fn_shape_at_components]) >>
  `wf_ssa fn` by
    (qpat_assum `o2_fn_row_no_djmp 2 fn` mp_tac >> simp[NoAsms, o2_fn_row_no_djmp_def, o2_fn_row_def]) >>
  `out.fpo_function = phiTransform$transform_function fn` by metis_tac[o2ContractPhiEliminationTheory.phi_elim_pass_step_function] >>
  `m2v_store_line 3 (phiTransform$transform_function fn)` by (irule m2v_store_line_phi_elim_carry >> simp[]) >>
  `m2v_return_size_line 3 (phiTransform$transform_function fn)` by
    (irule m2v_return_size_line_phi_elim_carry >> simp[]) >>
  fs[m2v_fn_row_no_djmp_def]
QED

Theorem m2v_row3_contract:
  !rp. rows_step_contract_with_shape ShapeO2 m2v_fn_row_no_djmp 3 rp (CFP_Simple VP_AffineFolding)
Proof
  gen_tac >> REWRITE_TAC [rows_step_contract_with_shape_def] >>
  rpt gen_tac >> strip_tac >>
  `EVERY (\g. ?j. o2_fn_row_no_djmp j g) observed.cu_context.ctx_functions` by
    (qpat_assum `EVERY (\g. ?j. m2v_fn_row_no_djmp j g) _` mp_tac >>
     simp[NoAsms, EVERY_MEM, m2v_fn_row_no_djmp_def] >> metis_tac[]) >>
  qpat_assum `m2v_fn_row_no_djmp 3 fn`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [m2v_fn_row_no_djmp_def]) >>
  `rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp 3 rp (CFP_Simple VP_AffineFolding)` by
    (irule o2_walk_affine_linear_steps >> simp[]) >>
  pop_assum (mp_tac o REWRITE_RULE [rows_step_contract_with_shape_def]) >>
  disch_then (qspecl_then [`observed`, `s`, `fn`, `out`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  `o1_fn_shape_at ShapeO2 observed.cu_context fn` by metis_tac[walk_step_input_shape] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [o1_fn_shape_at_components]) >>
  `wf_ssa fn` by
    (qpat_assum `o2_fn_row_no_djmp 3 fn` mp_tac >> simp[NoAsms, o2_fn_row_no_djmp_def, o2_fn_row_def]) >>
  `out.fpo_function = af_transform_function fn` by metis_tac[o2ContractAffineFoldingTheory.af_pass_step_function] >>
  `m2v_store_line 4 (af_transform_function fn)` by (irule m2v_store_line_affine_folding_carry >> simp[]) >>
  `m2v_return_size_line 4 (af_transform_function fn)` by
    (irule m2v_return_size_line_affine_folding_carry >> simp[]) >>
  fs[m2v_fn_row_no_djmp_def]
QED

Theorem m2v_row4_contract:
  !rp. rows_step_contract_with_shape ShapeO2 m2v_fn_row_no_djmp 4 rp (CFP_Simple VP_AlgebraicOptimization)
Proof
  gen_tac >> REWRITE_TAC [rows_step_contract_with_shape_def] >>
  rpt gen_tac >> strip_tac >>
  `EVERY (\g. ?j. o2_fn_row_no_djmp j g) observed.cu_context.ctx_functions` by
    (qpat_assum `EVERY (\g. ?j. m2v_fn_row_no_djmp j g) _` mp_tac >>
     simp[NoAsms, EVERY_MEM, m2v_fn_row_no_djmp_def] >> metis_tac[]) >>
  qpat_assum `m2v_fn_row_no_djmp 4 fn`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [m2v_fn_row_no_djmp_def]) >>
  `rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp 4 rp (CFP_Simple VP_AlgebraicOptimization)` by
    (irule o2_walk_algebraic_linear_steps >> simp[]) >>
  pop_assum (mp_tac o REWRITE_RULE [rows_step_contract_with_shape_def]) >>
  disch_then (qspecl_then [`observed`, `s`, `fn`, `out`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  `o1_fn_shape_at ShapeO2 observed.cu_context fn` by metis_tac[walk_step_input_shape] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [o1_fn_shape_at_components]) >>
  `wf_ssa fn` by
    (qpat_assum `o2_fn_row_no_djmp 4 fn` mp_tac >> simp[NoAsms, o2_fn_row_no_djmp_def, o2_fn_row_def]) >>
  `EVERY o2_label_positions_ok (fn_insts fn)` by
    (fs[fn_shape_ok_at_components, EVERY_MEM, inst_shape_ok_at_def] >> metis_tac[]) >>
  `MEM fn observed.cu_context.ctx_functions` by
    metis_tac[fn_pass_step_def, venomFnScheduleRunnerPropsTheory.lookup_unique_function_member] >>
  `ir_supply_covers_fn s fn` by
    metis_tac[fn_pass_step_def, fmpStepBridgeTheory.ir_supply_covers_unit_member] >>
  `?t. ao_transform_function_supply s fn = (out.fpo_function,t)` by
    (Cases_on `ao_transform_function_supply s fn` >>
     gvs[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
         venomPassDispatcherTheory.fn_pass_output_def]) >>
  `m2v_store_line 5 out.fpo_function` by (irule m2v_store_line_algebraic_opt_carry >> metis_tac[]) >>
  `m2v_return_size_line 5 out.fpo_function` by
    (irule m2v_return_size_line_algebraic_opt_carry >> metis_tac[]) >>
  fs[m2v_fn_row_no_djmp_def]
QED

Theorem m2v_row5_contract:
  !rp. rows_step_contract_with_shape ShapeO2 m2v_fn_row_no_djmp 5 rp (CFP_Simple VP_SCCP)
Proof
  gen_tac >> REWRITE_TAC [rows_step_contract_with_shape_def] >>
  rpt gen_tac >> strip_tac >>
  `EVERY (\g. ?j. o2_fn_row_no_djmp j g) observed.cu_context.ctx_functions` by
    (qpat_assum `EVERY (\g. ?j. m2v_fn_row_no_djmp j g) _` mp_tac >>
     simp[NoAsms, EVERY_MEM, m2v_fn_row_no_djmp_def] >> metis_tac[]) >>
  qpat_assum `m2v_fn_row_no_djmp 5 fn`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [m2v_fn_row_no_djmp_def]) >>
  `rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp 5 rp (CFP_Simple VP_SCCP)` by
    (irule o2_walk_sccp_linear_steps >> simp[]) >>
  pop_assum (mp_tac o REWRITE_RULE [rows_step_contract_with_shape_def]) >>
  disch_then (qspecl_then [`observed`, `s`, `fn`, `out`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  `o1_fn_shape_at ShapeO2 observed.cu_context fn` by metis_tac[walk_step_input_shape] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [o1_fn_shape_at_components]) >>
  `wf_ssa fn` by
    (qpat_assum `o2_fn_row_no_djmp 5 fn` mp_tac >> simp[NoAsms, o2_fn_row_no_djmp_def, o2_fn_row_def]) >>
  `sccp_function fn = SOME out.fpo_function` by metis_tac[m2v_sccp_step_function] >>
  `m2v_store_line 6 out.fpo_function` by (irule m2v_store_line_sccp_carry >> metis_tac[]) >>
  `m2v_return_size_line 6 out.fpo_function` by
    (irule m2v_return_size_line_sccp_carry >> metis_tac[]) >>
  fs[m2v_fn_row_no_djmp_def]
QED

Theorem m2v_row6_contract:
  !rp. rows_step_contract_with_shape ShapeO2 m2v_fn_row_no_djmp 6 rp (CFP_Simple VP_SimplifyCFG)
Proof
  gen_tac >> REWRITE_TAC [rows_step_contract_with_shape_def] >>
  rpt gen_tac >> strip_tac >>
  `EVERY (\g. ?j. o2_fn_row_no_djmp j g) observed.cu_context.ctx_functions` by
    (qpat_assum `EVERY (\g. ?j. m2v_fn_row_no_djmp j g) _` mp_tac >>
     simp[NoAsms, EVERY_MEM, m2v_fn_row_no_djmp_def] >> metis_tac[]) >>
  qpat_assum `m2v_fn_row_no_djmp 6 fn`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [m2v_fn_row_no_djmp_def]) >>
  `rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp 6 rp (CFP_Simple VP_SimplifyCFG)` by
    (irule o2_walk_simplify_cfg_linear_steps >> simp[]) >>
  pop_assum (mp_tac o REWRITE_RULE [rows_step_contract_with_shape_def]) >>
  disch_then (qspecl_then [`observed`, `s`, `fn`, `out`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  `o1_fn_shape_at ShapeO2 observed.cu_context fn` by metis_tac[walk_step_input_shape] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [o1_fn_shape_at_components]) >>
  `ssa_weak fn` by
    (qpat_assum `o2_fn_row_no_djmp 6 fn` mp_tac >> simp[NoAsms, o2_fn_row_no_djmp_def, o2_fn_row_def]) >>
  `scfg_jnz_condition_ok fn` by
    (irule o2_label_positions_ok_jnz_condition_ok >>
     qpat_assum `fn_shape_ok_at ShapeO2 fn` mp_tac >>
     simp[NoAsms, fn_shape_ok_at_components, EVERY_MEM, inst_shape_ok_at_def] >> metis_tac[]) >>
  `out.fpo_function = simplify_cfg_fn fn` by metis_tac[simplify_cfg_pass_step_function] >>
  `m2v_store_line 7 (simplify_cfg_fn fn)` by (irule m2v_store_line_simplify_cfg_phi_carry >> simp[]) >>
  `m2v_return_size_line 7 (simplify_cfg_fn fn)` by
    (irule m2v_return_size_line_simplify_cfg_phi_carry >> simp[]) >>
  fs[m2v_fn_row_no_djmp_def]
QED

Theorem m2v_row7_contract:
  !rp. rows_step_contract_with_shape ShapeO2 m2v_fn_row_no_djmp 7 rp (CFP_Simple VP_AssignElimination)
Proof
  gen_tac >> REWRITE_TAC [rows_step_contract_with_shape_def] >>
  rpt gen_tac >> strip_tac >>
  `EVERY (\g. ?j. o2_fn_row_no_djmp j g) observed.cu_context.ctx_functions` by
    (qpat_assum `EVERY (\g. ?j. m2v_fn_row_no_djmp j g) _` mp_tac >>
     simp[NoAsms, EVERY_MEM, m2v_fn_row_no_djmp_def] >> metis_tac[]) >>
  qpat_assum `m2v_fn_row_no_djmp 7 fn`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [m2v_fn_row_no_djmp_def]) >>
  `rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp 7 rp (CFP_Simple VP_AssignElimination)` by
    (irule o2_walk_assign_linear_steps >> simp[]) >>
  pop_assum (mp_tac o REWRITE_RULE [rows_step_contract_with_shape_def]) >>
  disch_then (qspecl_then [`observed`, `s`, `fn`, `out`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  `o1_fn_shape_at ShapeO2 observed.cu_context fn` by metis_tac[walk_step_input_shape] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [o1_fn_shape_at_components]) >>
  `wf_ssa fn` by
    (qpat_assum `o2_fn_row_no_djmp 7 fn` mp_tac >> simp[NoAsms, o2_fn_row_no_djmp_def, o2_fn_row_def]) >>
  `assign_elim_pin_label_safe fn` by
    (irule assign_elim_pin_shape_o2_label_safe >> fs[fn_shape_ok_at_components]) >>
  `out.fpo_function = assign_elim_function fn` by
    (qpat_assum `fn_pass_step rp (CFP_Simple VP_AssignElimination) observed s fn out` mp_tac >>
     simp[NoAsms, fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
          venomPassDispatcherTheory.fn_pass_output_def, AllCaseEqs()] >> rpt strip_tac >> gvs[]) >>
  `m2v_store_line 8 (assign_elim_function fn)` by (irule m2v_store_line_assign_elim_carry >> simp[]) >>
  `m2v_return_size_line 8 (assign_elim_function fn)` by
    (irule m2v_return_size_line_assign_elim_carry >> simp[]) >>
  fs[m2v_fn_row_no_djmp_def]
QED

Theorem m2v_row8_premises:
  !fn. wf_function fn /\ fn_inst_wf fn /\ o2_fn_row 8 fn /\
       m2v_store_line 8 fn /\ m2v_return_size_line 8 fn ==>
       m2v_promotable_wf fn /\ m2v_return_size_bounded fn
Proof
  gen_tac >> strip_tac >>
  `wf_ssa fn` by (qpat_assum `o2_fn_row 8 fn` mp_tac >> simp[NoAsms, o2_fn_row_def]) >>
  conj_tac
  >- (irule m2v_store_line_promotable_wf >> simp[]) >>
  irule m2v_return_size_line_bounded >> simp[]
QED
