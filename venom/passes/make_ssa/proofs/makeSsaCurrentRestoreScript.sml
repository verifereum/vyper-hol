Theory makeSsaCurrentRestore
Ancestors
  makeSsaCurrentPlacementDefs
  makeSsaPresortNamedCertificate makeSsaOrder makeSsaCurrentWfSsa makeSsaCurrentSingleNonphiDef makeSsaCurrentSourceCuts
  makeSsaCurrentCleanupShape makeSsaCurrentLockstepShape makeSsaCurrentCertificate
  makeSsaCurrentCarrierOwner makeSsaCurrentHistoryOwner makeSsaCurrentCfg
  makeSsaCurrentPlacementCut makeSsaCurrentOrigin makeSsaDefs
  fmpRestoreEraseProps fmpRestoreCheck o1PassContract venomExecProps
  venomInst venomWf unitShapeDefs list

Theorem current_restore_source_opcodes[local]:
  current_wf_phi_context s fn renamed s' A H events /\
  entry_block fn = SOME eb /\ lookup_block l fn.fn_blocks = SOME old /\
  lookup_block l renamed = SOME new /\ A l = current_block_annotations old pre /\
  EVERY (\i. i.inst_opcode = PHI) pre ==>
  MAP instruction_inst_opcode new.bb_instructions =
    MAP instruction_inst_opcode (pre ++ old.bb_instructions)
Proof
  strip_tac >> drule_all current_wf_phi_context_block_opcodes >> strip_tac >>
  `LENGTH (current_block_annotations old pre) =
    LENGTH (current_block_annotations old pre')` by metis_tac[] >>
  `LENGTH pre = LENGTH pre'` by
    fs[current_block_annotations_def, current_inserted_annotations_def] >>
  `MAP instruction_inst_opcode pre = MAP instruction_inst_opcode pre'` by
    (simp[MAP_EQ_EVERY2, LIST_REL_EL_EQN] >> fs[EVERY_EL] >> metis_tac[]) >>
  fs[MAP_APPEND]
QED

Theorem current_restore_cleanup[local]:
  current_wf_phi_context s fn renamed s' A H events /\
  entry_block fn = SOME eb /\ MEM bb renamed /\
  op <> PHI /\ op <> NOP /\ op <> ASSIGN ==>
  ((!i. MEM i bb.bb_instructions /\ i.inst_opcode = op ==>
       ?j. MEM j (simplify_current_phi_block bb).bb_instructions /\
           current_inst_no_id j = current_inst_no_id i) /\
   (!j. MEM j (simplify_current_phi_block bb).bb_instructions /\ j.inst_opcode = op ==>
       ?i. MEM i bb.bb_instructions /\
           current_inst_no_id j = current_inst_no_id i))
Proof
  strip_tac >> drule_all current_wf_phi_context_cleanup_split >> strip_tac >>
  fs[MEM_APPEND, EVERY_MEM] >>
  `!j. MEM j pre' ==> j.inst_opcode <> op` by
    (rpt strip_tac >>
     qpat_x_assum `!i'. MEM i' pre' ==> _` drule >> strip_tac >>
     `i.inst_opcode = PHI` by metis_tac[] >>
     drule simplify_current_phi_opcodes >>
     fs[current_inst_no_id_def, instruction_component_equality] >>
     metis_tac[]) >>
  fs[LIST_REL_EL_EQN, MEM_EL] >> metis_tac[]
QED

Theorem current_restore_annotation_outputs[local]:
  k < LENGTH (current_block_annotations old pre) /\
  MEM (tok,u) (EL k (current_block_annotations old pre)) ==>
  k < LENGTH (pre ++ old.bb_instructions) /\
  MEM u (EL k (pre ++ old.bb_instructions)).inst_outputs
Proof
  mp_tac (Q.INST [`new` |-> `old with bb_instructions := pre ++ old.bb_instructions`]
    current_block_annotations_owners) >>
  simp[LIST_REL_EL_EQN] >> rpt strip_tac >>
  first_x_assum (qspec_then `k` mp_tac) >> simp[] >>
  disch_then (SUBST1_TAC o SYM) >> simp[MEM_MAP] >>
  qexists_tac `(tok,u)` >> simp[]
QED

Theorem current_restore_alloc_output[local]:
  current_wf_phi_context s fn renamed s' A H events /\
  entry_block fn = SOME eb /\ MEM ev events /\
  current_wf_output_at A H ev k tok /\
  current_token_name H tok = SOME v /\ current_wf_token_owner fn tok u /\
  FILTER (\i. MEM u i.inst_outputs) (fn_insts fn) = [alloc] /\
  alloc.inst_opcode = DALLOCA /\ alloc.inst_outputs = [u] ==>
  ?bb di. MEM bb renamed /\ MEM di bb.bb_instructions /\
    di.inst_opcode = DALLOCA /\ MEM v di.inst_outputs
Proof
  strip_tac >>
  `current_wf_precleanup_certificate s fn renamed s' A H events /\
   wf_function fn /\ all_reachable fn /\ fn_inst_wf fn /\
   fn_defs_reach_uses fn /\ first_block_no_preds fn` by fs[current_wf_phi_context_def] >>
  drule_all current_wf_precleanup_output >> strip_tac >>
  `MEM bb renamed /\ bb.bb_label = current_event_label ev` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  drule_all current_wf_phi_context_lookup >> strip_tac >>
  drule_all current_wf_precleanup_insertion_lookup >> strip_tac >>
  fs[current_wf_output_at_def] >>
  qabbrev_tac `w = SND (EL j (EL k (A (current_event_label ev))))` >>
  `MEM (tok,w) (EL k (A (current_event_label ev)))` by
    (simp[MEM_EL] >> qexists_tac `j` >>
     Cases_on `EL j (EL k (A (current_event_label ev)))` >>
     fs[Abbr `w`]) >>
  `MEM (tok,w) (FLAT (A (current_event_label ev)))` by
    (simp[MEM_FLAT] >> metis_tac[EL_MEM]) >>
  `w = u` by
    metis_tac[current_history_precleanup_annotation_token_owner,
              current_wf_token_owner_functional] >>
  `k < LENGTH (pre ++ old.bb_instructions) /\
    MEM u (EL k (pre ++ old.bb_instructions)).inst_outputs` by
    metis_tac[current_restore_annotation_outputs] >>
  `LENGTH (FILTER (\i. MEM u i.inst_outputs) (fn_insts fn)) <= 1` by
    (asm_rewrite_tac[LENGTH] >> decide_tac) >>
  `MEM alloc (fn_insts fn)` by
    (qpat_x_assum `FILTER _ (fn_insts fn) = [alloc]`
      (mp_tac o Q.AP_TERM `MEM alloc`) >> simp[MEM_FILTER]) >>
  `?db. MEM db fn.fn_blocks /\ MEM alloc db.bb_instructions` by
    metis_tac[fn_insts_def, MEM_fn_insts_blocks_iff] >>
  `!l. ~current_actual_inserted fn u l` by
    (match_mp_tac (Q.INST [`db` |-> `db`, `di` |-> `alloc`, `entry` |-> `eb`]
       current_single_nonphi_def_not_inserted) >> simp[]) >>
  `LENGTH pre <= k` by
    (Cases_on `k < LENGTH pre` >> simp[] >>
     `MEM (EL k pre) pre` by metis_tac[EL_MEM] >>
     fs[EL_APPEND_EQN] >> metis_tac[]) >>
  `k - LENGTH pre < LENGTH old.bb_instructions` by (fs[] >> decide_tac) >>
  `MEM (EL (k - LENGTH pre) old.bb_instructions) (fn_insts fn)` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >>
     metis_tac[lookup_block_MEM, EL_MEM]) >>
  `EL (k - LENGTH pre) old.bb_instructions = alloc` by
    (qpat_x_assum `FILTER _ (fn_insts fn) = [alloc]`
      (mp_tac o Q.AP_TERM `MEM (EL (k - LENGTH (pre:instruction list)) old.bb_instructions)`) >>
     fs[MEM_FILTER, EL_APPEND_EQN]) >>
  `EVERY (\i. i.inst_opcode = PHI) pre` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     qpat_x_assum `EVERY _ pre` (drule o BETA_RULE o REWRITE_RULE [EVERY_MEM]) >>
     strip_tac >> simp[build_phi_inst_supply_def]) >>
  `MAP instruction_inst_opcode bb.bb_instructions =
    MAP instruction_inst_opcode (pre ++ old.bb_instructions)` by
    (irule current_restore_source_opcodes >> simp[] >>
     qexistsl_tac [`A`, `H`, `eb`, `events`, `fn`, `bb.bb_label`,
       `renamed`, `s`, `s'`] >> asm_rewrite_tac[]) >>
  `(EL k bb.bb_instructions).inst_opcode = DALLOCA` by
    (qpat_x_assum `MAP instruction_inst_opcode _ = _` (mp_tac o Q.AP_TERM `EL k`) >>
     simp[EL_MAP, EL_APPEND_EQN]) >>
  qexistsl_tac [`bb`, `EL k bb.bb_instructions`] >>
  metis_tac[EL_MEM]
QED

Theorem current_restore_precleanup_alloc[local]:
  current_wf_phi_context s fn renamed s' A H events /\
  entry_block fn = SOME eb /\ pre_fmp_syntax_ok fn /\
  MEM bb renamed /\ MEM inst bb.bb_instructions /\
  inst.inst_opcode = SETFMP /\ MEM (Var v) inst.inst_operands ==>
  ?b d. MEM b renamed /\ MEM d b.bb_instructions /\
    d.inst_opcode = DALLOCA /\ MEM v d.inst_outputs
Proof
  strip_tac >>
  `current_wf_precleanup_certificate s fn renamed s' A H events /\
   wf_function fn /\ all_reachable fn /\ fn_inst_wf fn /\
   fn_defs_reach_uses fn /\ fn_phi_operands_single_def fn /\
   first_block_no_preds fn /\ first_block_no_phi fn /\
   ir_supply_covers_fn s fn /\ ir_supply_inst_ok s` by fs[current_wf_phi_context_def] >>
  `inst.inst_opcode <> PHI` by simp[] >>
  drule_all current_wf_precleanup_ordinary_cut >> strip_tac >>
  drule_all current_wf_phi_context_lookup >> strip_tac >>
  `MAP instruction_inst_opcode bb.bb_instructions =
      MAP instruction_inst_opcode (pre ++ old.bb_instructions)` by
    metis_tac[current_restore_source_opcodes] >>
  `(EL i old.bb_instructions).inst_opcode = SETFMP` by
    (qpat_x_assum `MAP instruction_inst_opcode _ = _`
       (mp_tac o Q.AP_TERM `EL (LENGTH (pre:instruction list) + i)`) >>
     simp[EL_MAP, EL_APPEND_EQN]) >>
  `MEM (EL i old.bb_instructions) (fn_insts fn)` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >>
     metis_tac[lookup_block_MEM, EL_MEM]) >>
  drule_all pre_fmp_syntax_ok_restore >>
  disch_then (qx_choose_then `srcv` strip_assume_tac) >>
  `srcv = u` by fs[] >>
  drule_all current_wf_ordinary_demand >> strip_tac >>
  `current_token_name H (E u) = SOME v` by
    (drule_all current_wf_precleanup_cut_name >> simp[]) >>
  `LENGTH (collect_phis old.bb_instructions) <= i` by
    metis_tac[livenessTransferProofsTheory.current_wf_nonphi_after_collect] >>
  `i <= LENGTH old.bb_instructions` by decide_tac >>
  `MEM (E u,u,v) H` by metis_tac[current_carrier_cut_token_owned_name] >>
  `current_wf_token_owner fn (E u) u` by
    metis_tac[current_history_precleanup_token_owner] >>
  drule current_wf_precleanup_structural >> strip_tac >>
  `!dev k j. MEM dev events /\ k < LENGTH (A (current_event_label dev)) /\
     j < LENGTH (EL k (A (current_event_label dev))) ==>
     current_wf_output_at A H dev k (FST (EL j (EL k (A (current_event_label dev)))))` by
    metis_tac[current_wf_precleanup_output_sites] >>
  drule_all current_wf_demanded_source_cut_output >> strip_tac >>
  irule current_restore_alloc_output >> goal_assum (drule_at Any) >>
  metis_tac[]
QED

Theorem make_ssa_current_fn_restore_alloc:
  make_ssa_precondition fn /\ wf_function fn /\ fn_inst_wf fn /\
  first_block_no_preds fn /\ first_block_no_phi fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (fn',s') /\ pre_fmp_syntax_ok fn /\
  MEM inst (fn_insts fn') /\ inst.inst_opcode = SETFMP /\
  MEM (Var v) inst.inst_operands ==>
  ?d. MEM d (fn_insts fn') /\ d.inst_opcode = DALLOCA /\ MEM v d.inst_outputs
Proof
  strip_tac >>
  `?eb. entry_block fn = SOME eb` by
    (Cases_on `fn.fn_blocks` >> fs[wf_function_def, fn_has_entry_def, entry_block_def]) >>
  `all_reachable fn` by fs[make_ssa_precondition_def] >>
  drule_all make_ssa_presort_named_certificate >> strip_tac >>
  drule (iffLR current_wf_precleanup_certificate_stages) >> strip_tac >>
  `current_wf_phi_context s fn renamed s' A H events` by
    (irule current_wf_phi_context_intro >> fs[make_ssa_precondition_def] >> metis_tac[]) >>
  `!b op. MEM b renamed /\ (op = SETFMP \/ op = DALLOCA) ==>
    ((!i. MEM i b.bb_instructions /\ i.inst_opcode = op ==>
       ?j. MEM j (simplify_current_phi_block b).bb_instructions /\
           current_inst_no_id j = current_inst_no_id i) /\
     (!j. MEM j (simplify_current_phi_block b).bb_instructions /\ j.inst_opcode = op ==>
       ?i. MEM i b.bb_instructions /\
           current_inst_no_id j = current_inst_no_id i))` by
    (rpt gen_tac >> strip_tac >>
     irule current_restore_cleanup >> simp[] >> metis_tac[]) >>
  `(!ins. MEM ins (fn_insts fn') /\ ins.inst_opcode = SETFMP ==>
      ?bb i. MEM bb renamed /\ MEM i bb.bb_instructions /\
        current_inst_no_id ins = current_inst_no_id i) /\
   (!b di. MEM b renamed /\ MEM di b.bb_instructions /\ di.inst_opcode = DALLOCA ==>
      ?d. MEM d (fn_insts fn') /\ current_inst_no_id d = current_inst_no_id di)` by
    (Cases_on `blocks_have_leading_phi fn.fn_blocks` >>
     Cases_on `blocks_have_leading_phi renamed` >>
     simp[fn_insts_def, make_ssa_order_blocks_insts_mem] >>
     fs[simplify_current_phis_if_def, simplify_current_phis_def,
        MEM_fn_insts_blocks_iff, MEM_MAP] >>
     metis_tac[]) >>
  `?b i. MEM b renamed /\ MEM i b.bb_instructions /\
      i.inst_opcode = SETFMP /\ MEM (Var v) i.inst_operands` by
    (fs[current_inst_no_id_def, instruction_component_equality] >>
     metis_tac[]) >>
  drule_all current_restore_precleanup_alloc >> strip_tac >>
  fs[current_inst_no_id_def, instruction_component_equality] >> metis_tac[]
QED
