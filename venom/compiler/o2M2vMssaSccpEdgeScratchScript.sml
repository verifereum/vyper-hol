Theory o2M2vMssaSccpEdgeScratch
Ancestors
  makeSsaCurrentCutInv makeSsaCurrentWfSsa makeSsaCurrentEdgeTransport
  makeSsaCurrentEntryProvenance makeSsaCurrentExternalExclusion
  makeSsaCurrentCarrierExternal makeSsaCurrentSourceCuts
  makeSsaCurrentPlacementDefs makeSsaCurrentTokens makeSsaCurrentLastSite
  makeSsaCurrentAllocation makeSsaCurrentCertificate livenessTransferProofs
  livenessDefs o1FrameLockstep
  sccpDefs sccpProofsBase venomExecProps venomExecProofs venomExecSemantics
  venomInst venomWf venomWfProps venomFnInstsProofs finite_map list

(* Edge PHIs always read from the predecessor snapshot. *)
Theorem m2v_sccp_resolve_phi:
  !p ops. OPTION_MAP SND (FIND (\(l,v). l = p) (sccp_phi_pairs ops)) =
    resolve_phi p ops
Proof
  recInduct resolve_phi_ind >> simp[resolve_phi_def, sccp_phi_pairs_def, FIND_thm] >>
  rw[]
QED

Theorem m2v_sccp_eval_phi_resolve:
  i.inst_outputs = [z] /\ resolve_phi p i.inst_operands = SOME op ==>
  sccp_eval_phi_for_edge p vs i = SOME (z,const_eval_operand vs op)
Proof
  strip_tac >> simp[sccp_eval_phi_for_edge_def] >>
  qspec_then `p` (qspec_then `i.inst_operands` mp_tac) m2v_sccp_resolve_phi >>
  Cases_on `FIND (\(l,v). l = p) (sccp_phi_pairs i.inst_operands)` >> simp[] >>
  rename1 `FIND _ _ = SOME pair` >> PairCases_on `pair` >> simp[]
QED

Theorem m2v_sccp_edge_phis_metadata:
  !is lat.
  (sccp_eval_phis_for_edge p vs is lat).sl_executable = lat.sl_executable /\
  (sccp_eval_phis_for_edge p vs is lat).sl_targets = lat.sl_targets
Proof
  Induct >- simp[sccp_eval_phis_for_edge_def] >>
  simp[sccp_eval_phis_cons] >>
  Cases_on `h.inst_opcode = PHI` >> simp[] >>
  Cases_on `sccp_eval_phi_for_edge p vs h` >> simp[] >>
  rename1 `sccp_eval_phi_for_edge _ _ _ = SOME pair` >>
  PairCases_on `pair` >> simp[]
QED

Theorem m2v_sccp_edge_phis_free:
  !is lat. EVERY (\i. i.inst_opcode <> PHI) is ==>
  sccp_eval_phis_for_edge p vs is lat = lat
Proof
  Induct >- simp[sccp_eval_phis_for_edge_def] >>
  simp[sccp_eval_phis_cons]
QED

Theorem m2v_sccp_edge_phis_frame:
  (!i. MEM i is /\ i.inst_opcode = PHI ==> ~MEM z i.inst_outputs) ==>
  const_lookup (sccp_eval_phis_for_edge p vs is lat).sl_vals z =
  const_lookup lat.sl_vals z
Proof
  simp[const_lookup_def, sccp_eval_phis_preserves_non_phi]
QED

Theorem m2v_sccp_edge_phis_write:
  !is lat. ALL_DISTINCT (FLAT (MAP instruction_inst_outputs is)) /\
  MEM i is /\ i.inst_opcode = PHI /\ i.inst_outputs = [z] /\
  sccp_eval_phi_for_edge p vs i = SOME (z,c) ==>
  const_lookup (sccp_eval_phis_for_edge p vs is lat).sl_vals z = c
Proof
  Induct >> simp[sccp_eval_phis_cons, ALL_DISTINCT_APPEND] >>
  rpt gen_tac >> strip_tac
  >- (gvs[] >>
      `!j. MEM j is /\ j.inst_opcode = PHI ==> ~MEM z j.inst_outputs` by
        (fs[MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
      drule m2v_sccp_edge_phis_frame >> disch_then (rewrite_tac o single) >>
      simp[const_lookup_def, FLOOKUP_UPDATE]) >>
  first_x_assum irule >> simp[]
QED

Theorem m2v_mssa_edge_block_no_phi:
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
  lookup_block h fn.fn_blocks = SOME bb ==>
  EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions /\
  collect_phis bb.bb_instructions = []
Proof
  strip_tac >>
  `EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions` by
    (fs[EVERY_MEM] >>
     metis_tac[lookup_block_MEM, venomFnInstsProofsTheory.MEM_fn_insts]) >>
  simp[] >> Cases_on `bb.bb_instructions` >> gvs[collect_phis_def]
QED

Theorem m2v_mssa_edge_inserted_site:
  current_wf_phi_context s fn renamed s' A H events /\
  entry_block fn = SOME eb /\ lookup_block h fn.fn_blocks = SOME old /\
  lookup_block h renamed = SOME new /\ current_actual_inserted fn x h ==>
  ?q. current_wf_inserted_phi_at A renamed h q x
Proof
  strip_tac >> drule_all current_wf_phi_context_block_opcodes >> strip_tac >>
  `old.bb_label = h` by metis_tac[lookup_block_label] >>
  `current_wf_precleanup_certificate s fn renamed s' A H events` by
    fs[current_wf_phi_context_def] >>
  drule_all current_wf_precleanup_insertion_lookup >> strip_tac >>
  `LENGTH pre' = LENGTH pre` by
    (`current_block_annotations old pre' = current_block_annotations old pre` by
        metis_tac[] >>
     pop_assum (mp_tac o Q.AP_TERM `LENGTH`) >>
     simp[current_block_annotations_def, current_inserted_annotations_def]) >>
  `?q. q < LENGTH pre' /\ MEM x (EL q pre').inst_outputs` by
    metis_tac[MEM_EL] >>
  `?id w. EL q pre' = build_phi_inst_supply id w
    (case ALOOKUP (current_pred_map fn) old.bb_label of SOME ps => ps | NONE => [])` by
    (fs[EVERY_MEM] >> metis_tac[EL_MEM]) >>
  `LENGTH new.bb_instructions = LENGTH pre + LENGTH old.bb_instructions` by
    metis_tac[LENGTH_MAP, LENGTH_APPEND] >>
  `(EL q new.bb_instructions).inst_opcode = PHI` by
    (qpat_x_assum `MAP instruction_inst_opcode _ = _`
      (mp_tac o Q.AP_TERM `\xs. EL q xs`) >>
     simp[EL_MAP, EL_APPEND_EQN] >>
     qpat_x_assum `EVERY (\i. i.inst_opcode = PHI) pre`
       (mp_tac o REWRITE_RULE [EVERY_EL]) >> simp[]) >>
  qexists_tac `q` >> simp[current_wf_inserted_phi_at_def] >>
  qpat_x_assum `A h = current_block_annotations old pre` kall_tac >>
  fs[current_block_annotations_def, current_inserted_annotations_def,
     EL_APPEND_EQN, EL_MAP, makeSsaDefsTheory.build_phi_inst_supply_def]
QED

Theorem m2v_mssa_edge_local_carrier:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
  lookup_block h fn.fn_blocks = SOME old /\ lookup_block h renamed = SOME new /\
  lookup_block p fn.fn_blocks = SOME pred /\ fn_cfg_edge fn p h /\
  current_collapsed_carrier fn A renamed h x z ==>
  FLOOKUP (current_cut_sg fn A renamed H events p
    (LENGTH pred.bb_instructions)) z = SOME x /\
  !ni. MEM ni new.bb_instructions ==> ~MEM z ni.inst_outputs
Proof
  strip_tac >> fs[current_collapsed_carrier_def] >>
  `old' = old /\ new' = new` by metis_tac[optionTheory.SOME_11] >> gvs[] >>
  conj_tac >- (irule current_cut_collapsed_inserted_edge_lookup >> metis_tac[]) >>
  `q < LENGTH new.bb_instructions /\ (EL q new.bb_instructions).inst_opcode = PHI` by
    (fs[current_wf_inserted_phi_at_def] >> metis_tac[optionTheory.SOME_11]) >>
  drule_all current_wf_phi_occurrence_cleanup_cases >> strip_tac
  >- fs[instruction_component_equality] >>
  qpat_x_assum `simplify_current_phi _ = _` mp_tac >>
  asm_rewrite_tac[] >> simp[instruction_component_equality] >> strip_tac
  >- metis_tac[current_wf_external_output_disjoint] >>
  fs[current_wf_original_phi_at_def] >>
  `old' = old` by metis_tac[optionTheory.SOME_11] >> gvs[] >>
  drule_all m2v_mssa_edge_block_no_phi >>
  simp[EVERY_EL] >> metis_tac[]
QED

Theorem m2v_mssa_edge_entry_origin:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  MEM ev events /\ current_event_entry_env ev x <> CurrentDefault x ==>
  ?dev k. MEM dev events /\
    current_wf_output_at A H dev k (current_event_entry_env ev x) /\
    current_token_label (current_event_entry_env ev x) = SOME (current_event_label dev) /\
    current_event_label dev <> current_event_label ev /\
    fn_dominates fn (current_event_label dev) (current_event_label ev)
Proof
  strip_tac >>
  `current_wf_precleanup_certificate s fn renamed s' A H events /\
   wf_function fn /\ all_reachable fn /\
   ir_supply_covers_fn s fn /\ ir_supply_inst_ok s` by
    fs[current_wf_phi_context_def] >>
  drule_all current_wf_precleanup_names >> strip_tac >>
  `current_event_trace A H ev` by fs[EVERY_MEM] >>
  drule_all current_wf_precleanup_structural >> strip_tac >>
  `!dev k j. MEM dev events /\ k < LENGTH (A (current_event_label dev)) /\
    j < LENGTH (EL k (A (current_event_label dev))) ==>
    current_wf_output_at A H dev k
      (FST (EL j (EL k (A (current_event_label dev)))))` by
    metis_tac[current_wf_precleanup_output_sites] >>
  drule_all makeSsaCurrentEntryProvenanceTheory.current_wf_nondefault_entry_output >>
  strip_tac >> qexistsl_tac [`dev`, `k`] >> simp[] >>
  `?v. MEM (current_event_entry_env ev x,v) (FLAT (A (current_event_label dev)))` by
    (fs[current_wf_output_at_def] >> metis_tac[MEM_FLAT, EL_MEM, pairTheory.PAIR]) >>
  drule_all current_wf_precleanup_annotation_lookup >> strip_tac >>
  drule_all current_wf_precleanup_insertion_lookup >> strip_tac >>
  irule EQ_TRANS >> qexists_tac `SOME old.bb_label` >>
  reverse conj_tac >- metis_tac[lookup_block_label] >>
  irule current_block_annotations_label >> simp[MEM_MAP] >> metis_tac[pairTheory.FST]
QED

Theorem m2v_mssa_edge_inherited_nonwrite:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  lookup_block h fn.fn_blocks = SOME old /\ lookup_block h renamed = SOME new /\
  MEM ev events /\ current_event_label ev = h /\
  current_event_entry_env ev x <> CurrentDefault x /\
  (current_token_name H (current_event_entry_env ev x) = SOME z \/
   ?d. current_event_entry_env ev x = CurrentInserted x d /\
       current_collapsed_carrier fn A renamed d x z) ==>
  !ni. MEM ni new.bb_instructions ==> ~MEM z ni.inst_outputs
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all m2v_mssa_edge_entry_origin >> strip_tac >>
  qpat_x_assum `_ \/ _` strip_assume_tac
  >- (`current_wf_precleanup_certificate s fn renamed s' A H events /\
       wf_function fn /\ all_reachable fn` by fs[current_wf_phi_context_def] >>
      drule_all current_wf_precleanup_output >> strip_tac >>
      metis_tac[lookup_block_label, lookup_block_MEM, EL_MEM,
        current_wf_external_output_disjoint]) >>
  fs[current_token_label_def, current_collapsed_carrier_def] >>
  `q < LENGTH new'.bb_instructions /\
   (EL q new'.bb_instructions).inst_opcode = PHI` by
    (fs[current_wf_inserted_phi_at_def] >> metis_tac[optionTheory.SOME_11]) >>
  `d <> h /\ fn_dominates fn d h` by metis_tac[] >>
  metis_tac[current_wf_inherited_collapsed_source_external]
QED

Theorem m2v_mssa_edge_inherited_lookup:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  lookup_block h fn.fn_blocks = SOME old /\ lookup_block h renamed = SOME new /\
  lookup_block p fn.fn_blocks = SOME pred /\ fn_cfg_edge fn p h /\
  collect_phis old.bb_instructions = [] /\ current_demand fn x h 0 /\
  MEM ev events /\ current_event_label ev = h /\ ~current_actual_inserted fn x h /\
  (current_token_name H (current_event_entry_env ev x) = SOME z \/
   ?d. current_event_entry_env ev x = CurrentInserted x d /\
       current_collapsed_carrier fn A renamed d x z) ==>
  FLOOKUP (current_cut_sg fn A renamed H events p
    (LENGTH pred.bb_instructions)) z = SOME x /\
  !ni. MEM ni new.bb_instructions ==> ~MEM z ni.inst_outputs
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `current_wf_precleanup_certificate s fn renamed s' A H events /\
   wf_function fn /\ all_reachable fn` by fs[current_wf_phi_context_def] >>
  `MEM p (MAP (\bb. bb.bb_label) fn.fn_blocks)` by
    (simp[MEM_MAP] >> metis_tac[lookup_block_MEM, lookup_block_label]) >>
  `?pb. MEM pb renamed /\ pb.bb_label = p` by
    metis_tac[current_wf_precleanup_labels, MEM_MAP] >>
  drule_all current_wf_precleanup_coverage >> strip_tac >>
  `current_demand fn x p (LENGTH pred.bb_instructions)` by
    (irule current_demand_edge_no_phi_defs >> simp[] >>
     qexistsl_tac [`old`, `h`] >> simp[]) >>
  `current_phi_cut_clear fn x h` by
    (rw[current_phi_cut_clear_def] >> metis_tac[optionTheory.SOME_11, LENGTH_NIL]) >>
  `current_demand fn x h (LENGTH (collect_phis old.bb_instructions))` by simp[] >>
  `current_event_exit_env ev' x = current_event_entry_env ev x` by
    metis_tac[current_cut_clear_edge_env] >>
  conj_tac >- (irule current_cut_sg_exit_lookup >> metis_tac[]) >>
  `current_event_entry_env ev x <> CurrentDefault x` by
    (qpat_assum `_ = current_event_entry_env ev x` (rewrite_tac o single o SYM) >>
     irule current_wf_precleanup_exit_nondefault >>
     fs[current_wf_phi_context_def] >> metis_tac[]) >>
  metis_tac[m2v_mssa_edge_inherited_nonwrite]
QED

Theorem m2v_mssa_edge_written_name:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  EVERY (\i. i.inst_opcode <> PHI) old.bb_instructions /\ fn_cfg_edge fn p h /\
  lookup_block h fn.fn_blocks = SOME old /\ lookup_block h renamed = SOME new /\
  lookup_block p fn.fn_blocks = SOME pred /\ current_actual_inserted fn x h /\
  current_token_name H (CurrentInserted x h) = SOME z ==>
  ?i n. MEM i new.bb_instructions /\ i.inst_opcode = PHI /\
     i.inst_outputs = [z] /\ resolve_phi p i.inst_operands = SOME (Var n) /\
     FLOOKUP (current_cut_sg fn A renamed H events p
       (LENGTH pred.bb_instructions)) n = SOME x
Proof
  strip_tac >> drule_all m2v_mssa_edge_inserted_site >> strip_tac >>
  drule_all current_wf_inserted_phi_output >> strip_tac >>
  `!di. MEM di old.bb_instructions /\ di.inst_opcode = PHI ==>
    ~MEM x di.inst_outputs` by (fs[EVERY_MEM] >> metis_tac[]) >>
  drule_all current_cut_inserted_phi_edge_resolution >>
  Cases_on `resolve_phi p (EL q new.bb_instructions).inst_operands` >>
  simp[optionTheory.OPTREL_def] >>
  rename1 `resolve_phi _ _ = SOME op` >> Cases_on `op` >>
  simp[op_rename_def] >> strip_tac >>
  `q < LENGTH new.bb_instructions /\ (EL q new.bb_instructions).inst_opcode = PHI` by
    (fs[current_wf_inserted_phi_at_def] >> metis_tac[optionTheory.SOME_11]) >>
  qexists_tac `EL q new.bb_instructions` >> fs[EL_MEM]
QED

(* A tracked name is either assigned by its inserted PHI on this edge or
   inherited from the predecessor. A collapsed carrier remains inherited even
   when the presort block still has the PHI for the carrier's source variable. *)
Theorem m2v_mssa_edge_cut_name:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\ fn_cfg_edge fn p h /\
  lookup_block h fn.fn_blocks = SOME old /\ lookup_block h renamed = SOME new /\
  lookup_block p fn.fn_blocks = SOME pred /\
  FLOOKUP (current_cut_sg fn A renamed H events h 0) z = SOME x ==>
  (?i n. MEM i new.bb_instructions /\ i.inst_opcode = PHI /\
     i.inst_outputs = [z] /\ resolve_phi p i.inst_operands = SOME (Var n) /\
     FLOOKUP (current_cut_sg fn A renamed H events p
       (LENGTH pred.bb_instructions)) n = SOME x) \/
  (FLOOKUP (current_cut_sg fn A renamed H events p
     (LENGTH pred.bb_instructions)) z = SOME x /\
   !ni. MEM ni new.bb_instructions ==> ~MEM z ni.inst_outputs)
Proof
  strip_tac >>
  `EVERY (\i. i.inst_opcode <> PHI) old.bb_instructions /\
   collect_phis old.bb_instructions = []` by
    metis_tac[m2v_mssa_edge_block_no_phi] >>
  `?pre. A h = current_block_annotations old pre /\
         (!v. current_actual_inserted fn v old.bb_label <=>
              ?i. MEM i pre /\ MEM v i.inst_outputs)` by
    (`current_wf_precleanup_certificate s fn renamed s' A H events` by
       fs[current_wf_phi_context_def] >>
     metis_tac[current_wf_precleanup_insertion_lookup]) >>
  `FLOOKUP (current_cut_sg fn A renamed H events h
    (LENGTH (collect_phis old.bb_instructions))) z = SOME x` by simp[] >>
  drule_all current_cut_phi_lookup_origin >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `ev` (qx_choose_then `rs` (qx_choose_then `E`
      (map_every assume_tac o CONJUNCTS))))) >>
  `old.bb_label = h` by metis_tac[lookup_block_label] >>
  `E x = if current_actual_inserted fn x h then CurrentInserted x h
         else current_event_entry_env ev x` by
    (`current_source_cut A ev (LENGTH pre + 0) rs E` by (fs[] >> (bossLib.gvs [])) >>
     `0 <= LENGTH old.bb_instructions` by simp[] >>
     `current_original_scan x old.bb_label 0 (TAKE 0 old.bb_instructions)
       (if (?i. MEM i pre /\ MEM x i.inst_outputs) then CurrentInserted x old.bb_label
        else current_event_entry_env ev x) = E x` by
       metis_tac[current_wf_source_cut_original_scan] >>
     fs[current_original_scan_def] >> metis_tac[]) >>
  qpat_x_assum `_ \/ ((_ /\ _) \/ _)` kall_tac >>
  `current_demand fn x h 0` by gvs[] >>
  Cases_on `current_actual_inserted fn x h` >> fs[] >>
  metis_tac[m2v_mssa_edge_written_name, m2v_mssa_edge_local_carrier,
    m2v_mssa_edge_inherited_lookup]
QED

Theorem m2v_mssa_sccp_edge_entry:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\ fn_cfg_edge fn p h /\
  lookup_block h fn.fn_blocks = SOME old /\ lookup_block h renamed = SOME new /\
  lookup_block p fn.fn_blocks = SOME pred /\
  a.sl_executable /\ b.sl_executable /\
  FLOOKUP a.sl_targets h <> NONE /\ FLOOKUP b.sl_targets h <> NONE /\
  (!n x. FLOOKUP (current_cut_sg fn A renamed H events p
      (LENGTH pred.bb_instructions)) n = SOME x /\
    const_lookup a.sl_vals x <> CL_Top /\ const_lookup a.sl_vals x <> CL_Bottom ==>
    const_lookup a.sl_vals x = const_lookup b.sl_vals n) ==>
  let a' = sccp_edge_transfer fn p h a in
  let b' = sccp_edge_transfer (fn with fn_blocks := renamed) p h b in
    a'.sl_executable /\ b'.sl_executable /\
    a'.sl_targets = FEMPTY /\ b'.sl_targets = FEMPTY /\
    !z x. FLOOKUP (current_cut_sg fn A renamed H events h 0) z = SOME x /\
      const_lookup a'.sl_vals x <> CL_Top /\ const_lookup a'.sl_vals x <> CL_Bottom ==>
      const_lookup a'.sl_vals x = const_lookup b'.sl_vals z
Proof
  strip_tac >>
  `EVERY (\i. i.inst_opcode <> PHI) old.bb_instructions` by
    metis_tac[m2v_mssa_edge_block_no_phi] >>
  simp[sccp_edge_transfer_def, m2v_sccp_edge_phis_free, m2v_sccp_edge_phis_metadata] >>
  rpt strip_tac >> drule_all m2v_mssa_edge_cut_name >> strip_tac
  >- (`ALL_DISTINCT (FLAT (MAP instruction_inst_outputs new.bb_instructions))` by
        (`ssa_form (fn with fn_blocks := renamed)` by
           metis_tac[current_wf_phi_context_ssa_form] >>
         `MEM new (fn with fn_blocks := renamed).fn_blocks` by
           (simp[] >> metis_tac[lookup_block_MEM]) >>
         metis_tac[ssa_form_block_outputs_distinct]) >>
      `sccp_eval_phi_for_edge p b.sl_vals i = SOME (z,const_lookup b.sl_vals n)` by
        (drule_all m2v_sccp_eval_phi_resolve >> simp[const_eval_operand_def]) >>
      `const_lookup (sccp_eval_phis_for_edge p b.sl_vals new.bb_instructions
                      (b with sl_targets := FEMPTY)).sl_vals z = const_lookup b.sl_vals n` by
        (irule m2v_sccp_edge_phis_write >> metis_tac[]) >>
      metis_tac[]) >>
  `!i. MEM i new.bb_instructions /\ i.inst_opcode = PHI ==> ~MEM z i.inst_outputs` by
    metis_tac[] >>
  drule m2v_sccp_edge_phis_frame >> disch_then (rewrite_tac o single) >>
  simp[] >> metis_tac[]
QED
