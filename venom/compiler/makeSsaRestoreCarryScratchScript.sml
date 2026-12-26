Theory makeSsaRestoreCarryScratch
Ancestors
  o2FnRowCheck
  o2PassContract o1PassContract o2ScfgDjumpInvariantDefs
  fmpRestoreCheck venomWeakSsaDefs callLayoutDefs
  loweringCallBudgetHistory functionInlinerRestoreContract pointerConfinedDefs
  makeSsaCurrentSingleNonphiDef makeSsaCurrentWfSsa makeSsaCurrentCutTransport
  makeSsaCurrentCarrierOwner makeSsaCurrentHistoryOwner makeSsaRfAllocation
  makeSsaCurrentAllocation makeSsaCurrentPlacementCut makeSsaCurrentTraceCertificate
  makeSsaCurrentCertificate makeSsaCurrentEdgeTrace makeSsaCurrentTokens
  makeSsaCurrentPlacementDefs venomState
  makeSsaPresortNamedCertificate makeSsaDefs makeSsaOrder
  o1ContractMakeSsaPtrOk o1ContractMakeSsaReplay
  venomWf venomInst venomExecProps unitShapeDefs irSupply
  passSharedDefs livenessTransferProofs makeSsaCurrentCleanupShape
  makeSsaOriginCleanup o1MakeSsaFormats simplifyCfgStruct cfgTransformProps
  makeSsaPresortBlockShape makeSsaPresortShape makeSsaOrderDecodeWindow
  makeSsaCurrentLockstepShape venomExecProofs venomInstructionPositionProps
  list pred_set rich_list passSharedProps venomInstIdsProps o1MakeSsaStructuralShape
  allocaRemapSSA makeSsaCurrentRestore fmpRestoreEraseProps
  functionInlinerRestoreDiscipline relation makeSsaCurrentTreeTrace makeSsaCurrentProps
  extendRestoreGeometry fmpStepContract o2PositionAlignmentScratch o2RestoreInterfaceScratch

fun nb tm = rhs (concl (QCONV (REDEPTH_CONV BETA_CONV) tm));

val phi_region = ``\(b0:basic_block) a mids bk r b j.
  if b0 = bk then b = b0 /\ a < j /\ j <= r
  else (b = b0 /\ a < j) \/ MEM b mids \/ (b = bk /\ j <= r)``;

val phi_clean = ``\fn v (i:instruction).
  ~MEM v i.inst_outputs /\
  ~MEM i.inst_opcode
    [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
     INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; MEMTOP] /\
  (i.inst_opcode = PHI ==>
   !w. w IN pointer_derived_vars fn {v} ==> ~MEM (Var w) i.inst_operands)``;

val phi_window = nb ``\fn b0 a mids bk r v.
  MEM b0 fn.fn_blocks /\ MEM bk fn.fn_blocks /\ EVERY (\b. MEM b fn.fn_blocks) mids /\
  a < LENGTH b0.bb_instructions /\ r < LENGTH bk.bb_instructions /\
  (EL a b0.bb_instructions).inst_opcode = DALLOCA /\
  (EL a b0.bb_instructions).inst_outputs = [v] /\
  (EL r bk.bb_instructions).inst_opcode = SETFMP /\
  (EL r bk.bb_instructions).inst_operands = [Var v] /\
  ~MEM bk mids /\ ~MEM b0 mids /\
  (b0 = bk ==> a < r) /\
  (!b j. j < LENGTH b.bb_instructions /\
     ^phi_region b0 a mids bk r b j /\ ~(b = bk /\ j = r) ==>
     ^phi_clean fn v (EL j b.bb_instructions)) /\
  (!b j. j < LENGTH b.bb_instructions /\
     ^phi_region b0 a mids bk r b j /\ (b0 = bk \/ b = bk) ==>
     ~MEM (EL j b.bb_instructions).inst_opcode [JMP; JNZ; DJMP]) /\
  (b0 <> bk ==>
    ~MEM (HD fn.fn_blocks) (bk::mids) /\
    !b j lbl. MEM b fn.fn_blocks /\ j < LENGTH b.bb_instructions /\
      MEM (EL j b.bb_instructions).inst_opcode [JMP; JNZ; DJMP] /\
      MEM lbl (extend_window_targets (EL j b.bb_instructions)) ==>
      (lbl IN (bk.bb_label INSERT set (MAP (\b. b.bb_label) mids)) <=>
       ^phi_region b0 a mids bk r b j))``;

val o2_restore_discipline = nb ``\fn.
  !closing r. MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
      (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
    ?opening a mids v.
      ^phi_window fn opening a mids closing r v /\
      inl_restore_confined fn opening a mids closing r /\
      inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {v})``;

fun restore_carry pass js hyps = ``
  MEM j ^js /\
  ctx_pass_stage rpolicy ^pass view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv j) C.ctx_functions /\
  ^hyps /\
  EVERY ^o2_restore_discipline C.ctx_functions ==>
  EVERY ^o2_restore_discipline C'.ctx_functions``;

(* The carry statement is retained as a term until the proof checks. *)
val make_ssa_o2_restore_discipline_statement =
  (restore_carry ``CFP_Simple VP_MakeSSA`` ``[1; 9]`` ``
    EVERY make_ssa_precondition C.ctx_functions /\
    !fn b0 a mids bk r v w.
      MEM fn C.ctx_functions /\ ^phi_window fn b0 a mids bk r v /\
      w IN pointer_derived_vars fn {v} ==>
      (?di. MEM di (fn_insts fn) /\ di.inst_opcode <> PHI /\
            MEM w di.inst_outputs) /\
      LENGTH (FILTER (\i. MEM w i.inst_outputs) (fn_insts fn)) <= 1``);

Triviality mssa_source_derived_writer:
  (!w. w IN pointer_derived_vars fn {root} ==>
       (?di. MEM di (fn_insts fn) /\ di.inst_opcode <> PHI /\ MEM w di.inst_outputs) /\
       LENGTH (FILTER (\i. MEM w i.inst_outputs) (fn_insts fn)) <= 1) /\
  w IN pointer_derived_vars fn {root} /\ MEM i (fn_insts fn) /\ MEM w i.inst_outputs ==>
  i.inst_opcode <> PHI
Proof
  strip_tac >> first_x_assum (drule_then strip_assume_tac) >>
  `MEM di (FILTER (\i. MEM w i.inst_outputs) (fn_insts fn)) /\
   MEM i (FILTER (\i. MEM w i.inst_outputs) (fn_insts fn))` by simp[MEM_FILTER] >>
  Cases_on `FILTER (\i. MEM w i.inst_outputs) (fn_insts fn)` >> gvs[] >>
  Cases_on `t` >> gvs[]
QED

Triviality mssa_source_derived_not_inserted:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  (!w. w IN pointer_derived_vars fn {root} ==>
       (?di. MEM di (fn_insts fn) /\ di.inst_opcode <> PHI /\ MEM w di.inst_outputs) /\
       LENGTH (FILTER (\i. MEM w i.inst_outputs) (fn_insts fn)) <= 1) /\
  w IN pointer_derived_vars fn {root} ==>
  !l. ~current_actual_inserted fn w l
Proof
  strip_tac >> first_x_assum (drule_then strip_assume_tac) >>
  fs[fn_insts_def, MEM_fn_insts_blocks_iff, current_wf_phi_context_def] >>
  irule current_single_nonphi_def_not_inserted >> metis_tac[GSYM fn_insts_def]
QED

Triviality mssa_token_name_owner:
  current_wf_precleanup_certificate s fn renamed s' A H events /\
  current_history_valid V H /\ current_wf_token_owner fn tok v /\
  current_token_name H tok = SOME n /\ MEM v V /\ MEM (t,u,n) H ==> u = v
Proof
  strip_tac >> Cases_on `?w. tok = CurrentDefault w`
  >- (gvs[current_wf_token_owner_def,current_history_valid_def,EVERY_MEM] >>
      first_x_assum (qspec_then `(t,u,n)` mp_tac) >> simp[]) >>
  `MEM (tok,v,n) H` by metis_tac[current_history_owned_name_member] >>
  metis_tac[current_history_name_unique]
QED

Triviality mssa_phi_slot_var:
  MEM (Var n) (current_phi_slots slots) ==> ?p. MEM (p,n) slots
Proof
  simp[GSYM MEM_operand_vars_eq_Var,current_phi_slots_vars,MEM_MAP] >>
  metis_tac[pairTheory.PAIR]
QED

Triviality mssa_original_phi_operand_owner:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  lookup_block h fn.fn_blocks = SOME old /\ lookup_block h renamed = SOME new /\
  current_wf_original_phi_at fn A renamed h k q slots /\
  MEM (Var n) (EL q new.bb_instructions).inst_operands ==>
  ?t v. MEM (t,v,n) H /\ MEM (Var v) (EL k old.bb_instructions).inst_operands /\
        k < LENGTH old.bb_instructions /\ (EL k old.bb_instructions).inst_opcode = PHI
Proof
  strip_tac >> drule_all current_wf_original_phi_shape >> strip_tac >>
  `?p. MEM (p,n) pairs` by metis_tac[mssa_phi_slot_var] >>
  `?i. i < LENGTH pairs /\ EL i pairs = (p,n)` by metis_tac[MEM_EL] >>
  `i < LENGTH slots /\ FST (EL i slots) = p` by
    (conj_tac >- metis_tac[LENGTH_MAP] >>
     qpat_assum `MAP FST pairs = MAP FST slots` (mp_tac o Q.AP_TERM `EL i`) >>
     simp[EL_MAP] >> metis_tac[LENGTH_MAP,EL_MAP]) >>
  Cases_on `EL i slots` >> gvs[] >>
  drule_all current_wf_original_phi_pair >> strip_tac >>
  fs[current_wf_phi_context_def,current_wf_original_phi_at_def] >>
  `MEM (current_event_exit_env ev r,r,n) H` by
    metis_tac[current_history_owned_name_member,optionTheory.SOME_11,pairTheory.PAIR_EQ] >>
  qexistsl_tac [`current_event_exit_env ev r`,`r`] >> gvs[] >>
  qpat_assum `(EL k old.bb_instructions).inst_operands = _` (mp_tac o AP_TERM ``operand_vars``) >>
  simp[GSYM MEM_operand_vars_eq_Var,current_phi_slots_vars] >>
  strip_tac >> simp[MEM_MAP] >> metis_tac[EL_MEM,pairTheory.SND]
QED

Triviality mssa_inserted_phi_operand_owner:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  lookup_block h fn.fn_blocks = SOME old /\ lookup_block h renamed = SOME new /\
  current_wf_inserted_phi_at A renamed h q v /\
  MEM (Var n) (EL q new.bb_instructions).inst_operands /\ MEM (t,u,n) H ==>
  u = v /\ current_actual_inserted fn v h
Proof
  strip_tac >> drule_all current_wf_inserted_phi_prefix >> strip_tac >> simp[] >>
  drule_all current_wf_inserted_phi_slots >> strip_tac >>
  `?p i. i < LENGTH pairs /\ EL i pairs = (p,n)` by metis_tac[mssa_phi_slot_var,MEM_EL] >>
  drule_all current_wf_inserted_phi_pair >> strip_tac >>
  `current_wf_precleanup_certificate s fn renamed s' A H events /\
   wf_function fn /\ all_reachable fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s`
    by fs[current_wf_phi_context_def] >>
  `?pred. lookup_block p fn.fn_blocks = SOME pred` by
    (fs[fn_cfg_edge_def,wf_function_def,fn_labels_def] >> metis_tac[MEM_lookup_block]) >>
  `current_wf_token_owner fn (current_event_exit_env ev v) v` by
    metis_tac[current_wf_precleanup_exit_owner] >>
  drule_all current_wf_precleanup_names >> strip_tac >>
  `ins' = ins` by metis_tac[pairTheory.PAIR_EQ] >> gvs[] >>
  `MEM v (FLAT (MAP block_ir_vars ins))` by
    (simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
     qexists_tac `old with bb_instructions := pre ++ old.bb_instructions` >>
     conj_tac >- metis_tac[lookup_block_MEM] >>
     simp[block_ir_vars_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
     disj1_tac >> qexists_tac `EL q pre` >>
     fs[inst_ir_vars_def] >> metis_tac[EL_MEM]) >>
  metis_tac[mssa_token_name_owner]
QED

Theorem mssa_precleanup_phi_no_derived_owner:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  (!w. w IN pointer_derived_vars fn {root} ==>
       (?di. MEM di (fn_insts fn) /\ di.inst_opcode <> PHI /\ MEM w di.inst_outputs) /\
       LENGTH (FILTER (\i. MEM w i.inst_outputs) (fn_insts fn)) <= 1) /\
  MEM new renamed /\ MEM j new.bb_instructions /\ j.inst_opcode = PHI /\
  MEM (t,v,n) H /\ v IN pointer_derived_vars fn {root} ==>
  ~MEM (Var n) j.inst_operands
Proof
  strip_tac >> strip_tac >> drule_all current_wf_phi_context_lookup >> strip_tac >>
  qpat_x_assum `MEM j new.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  gvs[] >> drule_all current_wf_phi_occurrence_provenance >> strip_tac
  >- (drule_all mssa_inserted_phi_operand_owner >> strip_tac >> gvs[] >>
      metis_tac[mssa_source_derived_not_inserted]) >>
  drule_all mssa_original_phi_operand_owner >> strip_tac >>
  `current_wf_precleanup_certificate s fn renamed s' A H events /\
   wf_function fn /\ all_reachable fn /\ ir_supply_covers_fn s fn /\
   ir_supply_inst_ok s /\ fn_inst_wf fn` by fs[current_wf_phi_context_def] >>
  drule_all current_wf_precleanup_names >> strip_tac >>
  `v' = v` by metis_tac[current_history_name_unique] >> gvs[] >>
  `MEM (EL k old.bb_instructions) (fn_insts fn)` by
    (simp[fn_insts_def,MEM_fn_insts_blocks_iff] >> metis_tac[lookup_block_MEM,EL_MEM]) >>
  `(EL k old.bb_instructions).inst_outputs <> []` by
    (`inst_wf (EL k old.bb_instructions)` by
       (fs[fn_inst_wf_def,EVERY_MEM] >> metis_tac[lookup_block_MEM,EL_MEM]) >>
     qpat_x_assum `inst_wf _` mp_tac >> simp[inst_wf_def] >> Cases_on `(EL k old.bb_instructions).inst_outputs` >> simp[]) >>
  Cases_on `(EL k old.bb_instructions).inst_outputs` >> gvs[] >>
  `h IN pointer_derived_vars fn {root}` by
    (irule mssa_derived_closed >> qexistsl_tac [`EL k old.bb_instructions`,`v`] >>
     simp[is_pointer_preserving_op_def]) >>
  metis_tac[mssa_source_derived_writer,MEM]
QED

Triviality mssa_precleanup_slot_id:
  current_wf_precleanup_certificate s fn renamed s' A H events /\ wf_function fn /\
  lookup_block h fn.fn_blocks = SOME old /\ lookup_block h renamed = SOME bb /\
  A h = current_block_annotations old pre /\ i < LENGTH old.bb_instructions ==>
  (EL (LENGTH pre + i) bb.bb_instructions).inst_id = (EL i old.bb_instructions).inst_id
Proof
  strip_tac >> drule_all current_wf_precleanup_insertion_lookup >> strip_tac >>
  qpat_x_assum `current_wf_precleanup_certificate _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [current_wf_precleanup_certificate_def]) >>
  `ins' = ins` by metis_tac[pairTheory.PAIR_EQ] >> gvs[] >>
  `ALL_DISTINCT (MAP basic_block_bb_label ins)` by
    (drule add_phi_nodes_supply_labels >>
     disch_then (SUBST1_TAC o PURE_REWRITE_RULE [ETA_THM]) >>
     qpat_assum `wf_function fn` (mp_tac o REWRITE_RULE [wf_function_def,fn_labels_def,ETA_THM]) >>
     simp[]) >>
  drule (cj 1 current_tree_trace_projection) >> strip_tac >>
  drule_all rename_current_blocks_lookup_signatures >> strip_tac >> gvs[] >>
  rename1 `lookup_block h renamed = SOME bb` >>
  `LENGTH (current_block_annotations old pre) =
   LENGTH (current_block_annotations old pre')` by metis_tac[] >>
  `LENGTH pre = LENGTH pre'` by fs[current_block_annotations_def,current_inserted_annotations_def] >>
  `LENGTH pre + i < LENGTH bb.bb_instructions` by
    (qpat_assum `MAP _ bb.bb_instructions = _` (mp_tac o Q.AP_TERM `LENGTH`) >>
     simp[] >> decide_tac) >>
  qpat_x_assum `MAP _ bb.bb_instructions = _`
    (mp_tac o Q.AP_TERM `EL (LENGTH (pre:instruction list) + i)`) >>
  simp[EL_MAP,EL_APPEND_EQN]
QED

Triviality mssa_precleanup_ordinary_names:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  MEM bb renamed /\ MEM inst bb.bb_instructions /\ inst.inst_opcode <> PHI /\
  MEM (Var n) inst.inst_operands ==>
  ?src u tok. MEM src (fn_insts fn) /\ src.inst_opcode = inst.inst_opcode /\
    src.inst_id = inst.inst_id /\
    MEM (Var u) src.inst_operands /\ MEM (tok,u,n) H /\
    LIST_REL (\v w. ?t. MEM (t,v,w) H) src.inst_outputs inst.inst_outputs
Proof
  strip_tac >>
  `current_wf_precleanup_certificate s fn renamed s' A H events /\
   wf_function fn /\ all_reachable fn /\ ir_supply_covers_fn s fn /\
   ir_supply_inst_ok s` by fs[current_wf_phi_context_def] >>
  drule_all current_wf_precleanup_ordinary_cut >> strip_tac >>
  drule_all current_wf_phi_context_lookup >> strip_tac >> gvs[] >>
  drule_all current_wf_ordinary_demand >> strip_tac >>
  `current_token_name H (E u) = SOME (latest_current_name rs u)` by
    metis_tac[current_wf_precleanup_cut_name] >>
  `LENGTH (collect_phis old.bb_instructions) <= i` by metis_tac[current_wf_nonphi_after_collect] >>
  `MEM (E u,u,latest_current_name rs u) H` by
    (irule current_carrier_cut_token_owned_name >> fs[arithmeticTheory.ADD_COMM] >>
     metis_tac[arithmeticTheory.LESS_IMP_LESS_OR_EQ]) >>
  drule_all current_transport_precleanup_output_names >>
  simp[arithmeticTheory.ADD_COMM] >> strip_tac >>
  drule_all current_wf_phi_context_block_opcodes >> strip_tac >>
  `LENGTH (current_block_annotations old pre) =
   LENGTH (current_block_annotations old pre')` by metis_tac[] >>
  `LENGTH pre = LENGTH pre'` by fs[current_block_annotations_def,current_inserted_annotations_def] >>
  `MEM (EL i old.bb_instructions) (fn_insts fn)` by
    (simp[fn_insts_def,MEM_fn_insts_blocks_iff] >> metis_tac[lookup_block_MEM,EL_MEM]) >>
  `(EL (LENGTH pre + i) bb.bb_instructions).inst_id = (EL i old.bb_instructions).inst_id` by
    (irule mssa_precleanup_slot_id >> metis_tac[]) >>
  qexistsl_tac [`EL i old.bb_instructions`,`u`,`E u`] >> gvs[] >>
  qpat_x_assum `MAP instruction_inst_opcode _ = _`
    (mp_tac o Q.AP_TERM `EL (i + LENGTH (pre':instruction list))`) >>
  simp[EL_MAP,EL_APPEND_EQN]
QED

Triviality mssa_simplified_phi_operand:
  i.inst_opcode = PHI /\ MEM (Var n) (simplify_current_phi i).inst_operands ==>
  MEM (Var n) i.inst_operands /\
  ((simplify_current_phi i).inst_opcode = PHI \/
   (simplify_current_phi i).inst_opcode = ASSIGN)
Proof
  simp[simplify_current_phi_def,keep_current_phi_vars_def] >>
  IF_CASES_TAC >> simp[] >> simp[simplify_current_phi_raw_def] >> strip_tac >>
  Cases_on `current_phi_output i.inst_outputs` >> gvs[] >>
  Cases_on `current_phi_values (remove_current_phi_self x i.inst_operands)` >> gvs[] >>
  Cases_on `x'` >> gvs[] >> IF_CASES_TAC >> gvs[] >>
  metis_tac[origin_remove_self_member,origin_phi_values_member,MEM]
QED

Triviality mssa_cleanup_operand_source:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  MEM bb renamed /\ MEM j (simplify_current_phi_block bb).bb_instructions /\
  MEM (Var n) j.inst_operands ==>
  ?i. MEM i bb.bb_instructions /\ MEM (Var n) i.inst_operands /\
      (i.inst_opcode = PHI /\ MEM j.inst_opcode [PHI; ASSIGN] \/
       i = j)
Proof
  strip_tac >> drule_all current_wf_phi_context_cleanup_split >> strip_tac >>
  fs[MEM_APPEND]
  >- (qpat_x_assum `!i'. MEM i' pre' ==> _` drule >> strip_tac >>
      `i.inst_opcode = PHI` by fs[EVERY_MEM] >>
      `j.inst_opcode = (simplify_current_phi i).inst_opcode /\
        j.inst_operands = (simplify_current_phi i).inst_operands` by
        (qpat_x_assum `current_inst_no_id j = _` mp_tac >>
         simp[current_inst_no_id_def,instruction_component_equality]) >>
      `MEM (Var n) (simplify_current_phi i).inst_operands` by fs[] >>
      drule_all mssa_simplified_phi_operand >> strip_tac >>
      qexists_tac `i` >> simp[]) >>
  qpat_x_assum `MEM j tail'` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `j = EL k tail'` >>
  `k < LENGTH tail` by metis_tac[LIST_REL_LENGTH] >>
  `(EL k tail).inst_id = j.inst_id` by
    (mp_tac (Q.INST [`bb` |-> `bb`] simplify_current_phi_block_ids) >>
     disch_then (mp_tac o Q.AP_TERM `EL (LENGTH (pre:instruction list) + k)` o REWRITE_RULE [block_ir_inst_ids_def]) >>
     simp[EL_MAP,EL_APPEND_EQN]) >>
  qexists_tac `EL k tail` >> simp[EL_MEM] >>
  `current_inst_no_id (EL k tail) = current_inst_no_id j` by
    (fs[LIST_REL_EL_EQN] >> metis_tac[]) >>
  fs[current_inst_no_id_def,instruction_component_equality]
QED

Triviality mssa_ordered_operand_source:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  g.fn_blocks = MAP make_ssa_order_block (simplify_current_phis_if enabled renamed) /\
  MEM j (fn_insts g) /\ MEM (Var n) j.inst_operands ==>
  ?bb i. MEM bb renamed /\ MEM i bb.bb_instructions /\ MEM (Var n) i.inst_operands /\
      (i.inst_opcode = PHI /\ MEM j.inst_opcode [PHI; ASSIGN] \/
       i = j)
Proof
  strip_tac >>
  qpat_x_assum `MEM j (fn_insts g)` mp_tac >> rewrite_tac[fn_insts_def] >>
  qpat_x_assum `g.fn_blocks = _` (fn th => rewrite_tac[th]) >>
  simp[make_ssa_order_blocks_insts_mem] >>
  Cases_on `enabled /\ blocks_have_leading_phi renamed`
  >- (fs[simplify_current_phis_if_def,simplify_current_phis_def,MEM_fn_insts_blocks_iff,MEM_MAP] >>
      rpt strip_tac >> gvs[] >> qexists_tac `y` >> simp[] >>
      drule_all mssa_cleanup_operand_source >> simp[]) >>
  fs[simplify_current_phis_if_def,simplify_current_phis_def,MEM_fn_insts_blocks_iff] >>
  rpt strip_tac >> metis_tac[]
QED

Theorem mssa_ordered_derived_no_phi:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  g.fn_blocks = MAP make_ssa_order_block (simplify_current_phis_if enabled renamed) /\
  (!w. w IN pointer_derived_vars fn {root} ==>
       (?di. MEM di (fn_insts fn) /\ di.inst_opcode <> PHI /\ MEM w di.inst_outputs) /\
       LENGTH (FILTER (\i. MEM w i.inst_outputs) (fn_insts fn)) <= 1) /\
  MEM (tok,root,root') H ==>
  (!n. n IN pointer_derived_vars g {root'} ==>
    ?t v. MEM (t,v,n) H /\ v IN pointer_derived_vars fn {root}) /\
  (!j n. MEM j (fn_insts g) /\ j.inst_opcode = PHI /\
         n IN pointer_derived_vars g {root'} ==> ~MEM (Var n) j.inst_operands)
Proof
  strip_tac >>
  `current_wf_precleanup_certificate s fn renamed s' A H events /\
   wf_function fn /\ all_reachable fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s`
    by fs[current_wf_phi_context_def] >>
  drule_all current_wf_precleanup_names >> strip_tac >>
  `!n. n IN pointer_derived_vars g {root'} ==>
      ?t v. MEM (t,v,n) H /\ v IN pointer_derived_vars fn {root}` by
    (`pointer_derived_vars g {root'} SUBSET
        {n | ?t v. MEM (t,v,n) H /\ v IN pointer_derived_vars fn {root}}` suffices_by
       simp[SUBSET_DEF] >>
     irule mssa_derived_least >> simp[SUBSET_DEF] >>
     reverse conj_tac >- (qexistsl_tac [`tok`,`root`] >> simp[mssa_derived_initial]) >>
     rpt strip_tac >>
     `?bb i. MEM bb renamed /\ MEM i bb.bb_instructions /\ MEM (Var u) i.inst_operands /\
       (i.inst_opcode = PHI \/ i.inst_opcode = inst.inst_opcode /\ i.inst_outputs = inst.inst_outputs)` by
       metis_tac[mssa_ordered_operand_source]
     >- metis_tac[mssa_precleanup_phi_no_derived_owner] >>
     `i.inst_opcode <> PHI` by metis_tac[mssa_precleanup_phi_no_derived_owner] >>
     `?src orig tok0. MEM src (fn_insts fn) /\ src.inst_opcode = i.inst_opcode /\
       MEM (Var orig) src.inst_operands /\ MEM (tok0,orig,u) H /\
       LIST_REL (\v w. ?t. MEM (t,v,w) H) src.inst_outputs i.inst_outputs` by
       metis_tac[mssa_precleanup_ordinary_names] >>
     `orig = v'` by metis_tac[current_history_name_unique] >> gvs[] >>
     drule_all LIST_REL_MEM_IMP_R >> simp[] >> strip_tac >>
     rename1 `MEM (name_token,w,v) H` >>
     qexistsl_tac [`name_token`,`w`] >> simp[] >>
     irule mssa_derived_closed >> metis_tac[]) >>
  simp[] >> rpt strip_tac >>
  `?bb i. MEM bb renamed /\ MEM i bb.bb_instructions /\ MEM (Var n) i.inst_operands /\
      (i.inst_opcode = PHI \/ i.inst_opcode = j.inst_opcode /\ i.inst_outputs = j.inst_outputs)` by
    metis_tac[mssa_ordered_operand_source] >>
  metis_tac[mssa_precleanup_phi_no_derived_owner]
QED

Triviality mssa_setfmp_has_var:
  (!k. MEM k (fn_insts g) ==> mssa_inst_origin orig fn k) /\
  ^(nb ``^o2_restore_discipline fn``) /\
  MEM j (fn_insts g) /\ j.inst_opcode = SETFMP ==>
  ?n. j.inst_operands = [Var n]
Proof
  strip_tac >> first_x_assum drule >> simp[mssa_inst_origin_def] >> strip_tac >>
  fs[fn_insts_def,MEM_fn_insts_blocks_iff] >>
  rename1 `MEM inst old.bb_instructions` >>
  qpat_x_assum `MEM inst old.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `inst = EL k old.bb_instructions` >>
  qpat_x_assum `!closing r. _` (qspecl_then [`old`,`k`] mp_tac) >> gvs[] >>
  strip_tac >>
  Cases_on `j.inst_operands` >> gvs[] >>
  rename1 `j.inst_operands = [op]` >> Cases_on `op` >> gvs[]
QED

Triviality mssa_restore_source_window_owner:
  make_ssa_precondition fn /\ wf_function fn /\ fn_inst_wf fn /\
  first_block_no_preds fn /\ first_block_no_phi fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (g,s') /\
  ^(nb ``^o2_restore_discipline fn``) /\
  (!b0 a mids bk r v w. ^(nb ``^phi_window fn b0 a mids bk r v``) /\
       w IN pointer_derived_vars fn {v} ==>
       (?di. MEM di (fn_insts fn) /\ di.inst_opcode <> PHI /\ MEM w di.inst_outputs) /\
       LENGTH (FILTER (\i. MEM w i.inst_outputs) (fn_insts fn)) <= 1) /\
  MEM j (fn_insts g) /\ j.inst_opcode = SETFMP ==>
  ?b0 a mids bk r v n.
    j.inst_operands = [Var n] /\ ^(nb ``^phi_window fn b0 a mids bk r v``) /\
    inl_restore_confined fn b0 a mids bk r /\
    inl_restore_redefined_before_use fn bk r (pointer_derived_vars fn {v}) /\
    (!j' u. MEM j' (fn_insts g) /\ j'.inst_opcode = PHI /\
            u IN pointer_derived_vars g {n} ==> ~MEM (Var u) j'.inst_operands) /\
    (EL r bk.bb_instructions).inst_id = j.inst_id /\
    ?eb renamed A H events tok.
      entry_block fn = SOME eb /\ current_wf_phi_context s fn renamed s' A H events /\
      g.fn_blocks = MAP make_ssa_order_block
        (simplify_current_phis_if (blocks_have_leading_phi fn.fn_blocks) renamed) /\
      MEM (tok,v,n) H
Proof
  strip_tac >>
  drule_all mssa_origin >> strip_tac >>
  drule_all mssa_setfmp_has_var >> strip_tac >>
  `MEM (Var n) j.inst_operands` by simp[] >>
  `?eb. entry_block fn = SOME eb` by
    (Cases_on `fn.fn_blocks` >> fs[wf_function_def,fn_has_entry_def,entry_block_def]) >>
  `all_reachable fn` by fs[make_ssa_precondition_def] >>
  drule_all make_ssa_presort_named_certificate >> strip_tac >>
  drule (iffLR current_wf_precleanup_certificate_stages) >> strip_tac >>
  `current_wf_phi_context s fn renamed s' A H events` by
    (irule current_wf_phi_context_intro >> fs[make_ssa_precondition_def] >> metis_tac[]) >>
  `g.fn_blocks = MAP make_ssa_order_block
     (simplify_current_phis_if (blocks_have_leading_phi fn.fn_blocks) renamed)` by gvs[] >>
  drule_all mssa_ordered_operand_source >> strip_tac >> gvs[] >>
  rename1 `restore.inst_opcode = SETFMP` >>
  `restore.inst_opcode <> PHI /\ MEM (Var n) restore.inst_operands` by simp[] >>
  drule_all mssa_precleanup_ordinary_names >> strip_tac >>
  `?bk r. MEM bk fn.fn_blocks /\ r < LENGTH bk.bb_instructions /\
    EL r bk.bb_instructions = src` by
    (fs[fn_insts_def,MEM_fn_insts_blocks_iff] >> metis_tac[MEM_EL]) >>
  qpat_x_assum `!closing r. _ ==> ?opening a mids v. _`
    (qspecl_then [`bk`,`r`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `opening` (qx_choose_then `a` (qx_choose_then `mids`
    (qx_choose_then `v` (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)))))) >>
  qexistsl_tac [`opening`,`a`,`mids`,`bk`,`r`,`v`] >> ASM_REWRITE_TAC[] >>
  `u = v` by
    (qpat_assum `MEM opening fn.fn_blocks /\ EVERY _ mids /\ _`
       (MAP_EVERY assume_tac o CONJUNCTS) >>
     qpat_assum `EL r bk.bb_instructions = src` (SUBST_ALL_TAC o SYM) >> fs[]) >>
  `!w. w IN pointer_derived_vars fn {v} ==>
       (?di. MEM di (fn_insts fn) /\ di.inst_opcode <> PHI /\ MEM w di.inst_outputs) /\
       LENGTH (FILTER (\i. MEM w i.inst_outputs) (fn_insts fn)) <= 1` by
    (qpat_x_assum `!b0 a mids bk r v w. _`
       (qspecl_then [`opening`,`a`,`mids`,`bk`,`r`,`v`] mp_tac) >> ASM_REWRITE_TAC[]) >>
  mp_tac (Q.INST [`fn` |-> `fn`, `root` |-> `v`, `root'` |-> `n`, `tok` |-> `tok`,
    `enabled` |-> `blocks_have_leading_phi fn.fn_blocks`,
    `g` |-> `fn with fn_blocks := MAP make_ssa_order_block
      (simplify_current_phis_if (blocks_have_leading_phi fn.fn_blocks) renamed)`]
    mssa_ordered_derived_no_phi) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  strip_tac >> simp[] >>
  qexistsl_tac [`renamed`,`A`,`H`,`events`,`tok`] >> simp[] >> metis_tac[]
QED

Theorem mssa_restore_source_window_no_phi:
  make_ssa_precondition fn /\ wf_function fn /\ fn_inst_wf fn /\
  first_block_no_preds fn /\ first_block_no_phi fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (g,s') /\
  ^(nb ``^o2_restore_discipline fn``) /\
  (!b0 a mids bk r v w. ^(nb ``^phi_window fn b0 a mids bk r v``) /\
       w IN pointer_derived_vars fn {v} ==>
       (?di. MEM di (fn_insts fn) /\ di.inst_opcode <> PHI /\ MEM w di.inst_outputs) /\
       LENGTH (FILTER (\i. MEM w i.inst_outputs) (fn_insts fn)) <= 1) /\
  MEM j (fn_insts g) /\ j.inst_opcode = SETFMP ==>
  ?b0 a mids bk r v n.
    j.inst_operands = [Var n] /\ ^(nb ``^phi_window fn b0 a mids bk r v``) /\
    inl_restore_confined fn b0 a mids bk r /\
    inl_restore_redefined_before_use fn bk r (pointer_derived_vars fn {v}) /\
    (!j' u. MEM j' (fn_insts g) /\ j'.inst_opcode = PHI /\
            u IN pointer_derived_vars g {n} ==> ~MEM (Var u) j'.inst_operands)
Proof
  strip_tac >> drule_all mssa_restore_source_window_owner >>
  disch_then (Q.X_CHOOSE_THEN `b0` (Q.X_CHOOSE_THEN `a` (Q.X_CHOOSE_THEN `mids`
    (Q.X_CHOOSE_THEN `bk` (Q.X_CHOOSE_THEN `r` (Q.X_CHOOSE_THEN `v`
      (Q.X_CHOOSE_THEN `n` (MAP_EVERY assume_tac o CONJUNCTS)))))))) >>
  qexistsl_tac [`b0`,`a`,`mids`,`bk`,`r`,`v`,`n`] >> ASM_REWRITE_TAC[]
QED

Triviality mssa_cleanup_window_parts:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  lookup_block h fn.fn_blocks = SOME old /\ lookup_block h renamed = SOME bb ==>
  ?prefix tail.
    (if enabled then simplify_current_phi_block bb else bb).bb_instructions = prefix ++ tail /\
    EVERY (\i. MEM i.inst_opcode [PHI; ASSIGN; NOP]) prefix /\
    !P. ~P PHI ==> FILTER P (MAP instruction_inst_opcode tail) =
                   FILTER P (MAP instruction_inst_opcode old.bb_instructions)
Proof
  strip_tac >> `MEM bb renamed` by metis_tac[lookup_block_MEM] >>
  drule_all current_wf_phi_context_cleanup_split >> strip_tac >>
  drule_all current_wf_phi_context_block_opcodes >> strip_tac >>
  `MAP instruction_inst_opcode tail' = MAP instruction_inst_opcode tail` by
    (qpat_x_assum `LIST_REL _ tail tail'` mp_tac >>
     simp[LIST_REL_EL_EQN, MAP_EQ_EVERY2, EL_MAP, current_inst_no_id_def,
          instruction_component_equality] >> metis_tac[]) >>
  `!P. ~P PHI ==> FILTER P (MAP instruction_inst_opcode tail) =
     FILTER P (MAP instruction_inst_opcode old.bb_instructions)` by
    (gen_tac >> strip_tac >>
     `!xs. EVERY (\i. i.inst_opcode = PHI) xs ==>
          FILTER P (MAP instruction_inst_opcode xs) = []` by
       (simp[FILTER_EQ_NIL,EVERY_MAP,EVERY_MEM] >> metis_tac[]) >>
     qpat_x_assum `MAP instruction_inst_opcode bb.bb_instructions = _`
       (mp_tac o Q.AP_TERM `FILTER (P:opcode -> bool)`) >>
     simp[MAP_APPEND,FILTER_APPEND_DISTRIB]) >>
  `!i'. MEM i' pre' ==> MEM i'.inst_opcode [PHI; ASSIGN; NOP]` by
    (rpt strip_tac >>
     qpat_x_assum `!i'. MEM i' pre' ==> _` drule >> strip_tac >>
     `i.inst_opcode = PHI` by fs[EVERY_MEM] >>
     drule simplify_current_phi_classification >>
     qpat_x_assum `current_inst_no_id i' = _` mp_tac >>
     simp[current_inst_no_id_def,instruction_component_equality] >>
     strip_tac >> fs[]) >>
  Cases_on `enabled`
  >- (qexistsl_tac [`pre'`,`tail'`] >> simp[EVERY_MEM]) >>
  qexistsl_tac [`pre`,`tail`] >> fs[EVERY_MEM]
QED

Triviality mssa_filtered_terminal_suffix:
  bb_well_formed b ==>
  FILTER (\op. ~is_pseudo op /\ ~is_terminator op) (MAP instruction_inst_opcode b.bb_instructions) ++
  FILTER is_terminator (MAP instruction_inst_opcode b.bb_instructions) =
  FILTER (\op. ~is_pseudo op) (MAP instruction_inst_opcode b.bb_instructions)
Proof
  strip_tac >> drule bb_well_formed_front_nonterminators >> strip_tac >>
  `b.bb_instructions <> [] /\ is_terminator (LAST b.bb_instructions).inst_opcode`
    by fs[bb_well_formed_def] >>
  `!op. is_terminator op ==> ~is_pseudo op` by
    (Cases >> simp[is_pseudo_def,is_terminator_def]) >>
  `!op. MEM op (MAP instruction_inst_opcode (FRONT b.bb_instructions)) ==>
         ~is_terminator op` by (simp[MEM_MAP] >> fs[EVERY_MEM] >> metis_tac[]) >>
  once_rewrite_tac[GSYM (MATCH_MP APPEND_FRONT_LAST (ASSUME ``b.bb_instructions <> []``))] >>
  `FILTER is_terminator (MAP instruction_inst_opcode (FRONT b.bb_instructions)) = []` by
    simp[FILTER_EQ_NIL,EVERY_MEM] >>
  simp[MAP_APPEND,FILTER_APPEND_DISTRIB,FILTER_EQ]
QED

Theorem mssa_ordered_window_opcodes:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  lookup_block h fn.fn_blocks = SOME old /\ lookup_block h renamed = SOME bb ==>
  ?pre.
    EVERY (\op. is_pseudo op \/ MEM op [ASSIGN; NOP]) pre /\
    MAP instruction_inst_opcode
      (make_ssa_order_block (if enabled then simplify_current_phi_block bb else bb)).bb_instructions =
      pre ++ FILTER (\op. ~is_pseudo op) (MAP instruction_inst_opcode old.bb_instructions)
Proof
  strip_tac >> drule_all mssa_cleanup_window_parts >>
  disch_then (qspec_then `enabled` strip_assume_tac) >>
  `wf_function fn` by fs[current_wf_phi_context_def] >>
  `bb_well_formed old` by metis_tac[wf_function_def,lookup_block_MEM] >>
  drule mssa_filtered_terminal_suffix >> strip_tac >>
  qexists_tac `FILTER is_pseudo (MAP instruction_inst_opcode (prefix ++ tail)) ++
    FILTER (\op. ~is_pseudo op /\ ~is_terminator op) (MAP instruction_inst_opcode prefix)` >>
  `FILTER is_terminator (MAP instruction_inst_opcode prefix) = []` by
    (fs[FILTER_EQ_NIL,MEM_MAP,EVERY_MEM] >>
     metis_tac[is_terminator_def]) >>
  simp[make_ssa_order_block_def,MAP_APPEND,FILTER_APPEND_DISTRIB] >>
  simp[GSYM (SIMP_RULE (srw_ss()) [combinTheory.o_DEF] FILTER_MAP)] >>
  conj_tac
  >- (fs[EVERY_MEM,MEM_FILTER,MEM_MAP] >> rpt strip_tac >> gvs[] >>
      qpat_x_assum `!i. MEM i prefix ==> _` drule >> strip_tac >> fs[is_pseudo_def]) >>
  qpat_assum `!P. ~P PHI ==> _`
    (qspecl_then [`\op. ~is_pseudo op /\ ~is_terminator op`] mp_tac) >>
  qpat_assum `!P. ~P PHI ==> _` (qspec_then `is_terminator` mp_tac) >>
  simp[is_pseudo_def,is_terminator_def,MAP_APPEND,FILTER_APPEND_DISTRIB,APPEND_ASSOC]
QED

Triviality mssa_filter_cut_at:
  !P xs i. i < LENGTH xs /\ P (EL i xs) ==>
    FILTER P xs = FILTER P (TAKE i xs) ++ EL i xs :: FILTER P (DROP (SUC i) xs)
Proof
  gen_tac >> Induct >> Cases_on `i` >> simp[] >>
  Cases_on `P h` >> simp[] >> first_x_assum (qspec_then `n` mp_tac) >> simp[]
QED

Triviality mssa_filter_cut_back:
  !P xs j. j < LENGTH (FILTER P xs) ==>
  ?i. i < LENGTH xs /\ P (EL i xs) /\
      j = LENGTH (FILTER P (TAKE i xs)) /\ EL j (FILTER P xs) = EL i xs
Proof
  gen_tac >> Induct >> simp[] >> gen_tac >> Cases_on `P h` >> simp[]
  >- (Cases_on `j` >> simp[] >- (qexists_tac `0` >> simp[]) >>
      strip_tac >> first_x_assum drule >> strip_tac >>
      qexists_tac `SUC i` >> simp[]) >>
  rpt strip_tac >> first_x_assum drule >> strip_tac >>
  qexists_tac `SUC i` >> simp[]
QED

val mssa_kept_before = nb ``\xs i.
  LENGTH (FILTER (\op. ~is_pseudo op) (TAKE i (MAP instruction_inst_opcode xs)))``;

Theorem mssa_ordered_window_indices:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  lookup_block h fn.fn_blocks = SOME old /\ lookup_block h renamed = SOME bb /\
  out = make_ssa_order_block (if enabled then simplify_current_phi_block bb else bb) ==>
  ?pre:opcode list.
    (!i. i < LENGTH old.bb_instructions /\ ~is_pseudo (EL i old.bb_instructions).inst_opcode ==>
      LENGTH pre + ^mssa_kept_before old.bb_instructions i < LENGTH out.bb_instructions /\
      (EL (LENGTH pre + ^mssa_kept_before old.bb_instructions i) out.bb_instructions).inst_opcode =
        (EL i old.bb_instructions).inst_opcode) /\
    (!j. j < LENGTH out.bb_instructions ==>
      (j < LENGTH pre /\ (is_pseudo (EL j out.bb_instructions).inst_opcode \/
                          MEM (EL j out.bb_instructions).inst_opcode [ASSIGN; NOP])) \/
      (?i. i < LENGTH old.bb_instructions /\ ~is_pseudo (EL i old.bb_instructions).inst_opcode /\
           j = LENGTH pre + ^mssa_kept_before old.bb_instructions i /\
           (EL j out.bb_instructions).inst_opcode = (EL i old.bb_instructions).inst_opcode))
Proof
  strip_tac >>
  drule_all mssa_ordered_window_opcodes >> disch_then (qspec_then `enabled` strip_assume_tac) >>
  `MAP instruction_inst_opcode out.bb_instructions =
   pre ++ FILTER (\op. ~is_pseudo op) (MAP instruction_inst_opcode old.bb_instructions)` by simp[] >>
  qpat_x_assum `out = _` kall_tac >>
  qexists_tac `pre` >> conj_tac
  >- (gen_tac >> strip_tac >>
      mp_tac (Q.ISPECL [`\op. ~is_pseudo op`, `MAP instruction_inst_opcode old.bb_instructions`,
          `i:num`] mssa_filter_cut_at) >>
      simp[EL_MAP] >> strip_tac >>
      qpat_assum `MAP instruction_inst_opcode out.bb_instructions = _` (mp_tac o AP_TERM ``LENGTH : opcode list -> num``) >>
      simp[] >> strip_tac >>
      `LENGTH (pre:opcode list) + ^mssa_kept_before old.bb_instructions i < LENGTH out.bb_instructions`
        by (simp[] >> decide_tac) >>
      qpat_x_assum `MAP instruction_inst_opcode out.bb_instructions = _`
        (mp_tac o Q.AP_TERM `EL (LENGTH (pre:opcode list) + ^mssa_kept_before old.bb_instructions i)`) >>
      simp[EL_MAP,EL_APPEND_EQN]) >>
  rpt strip_tac >>
  Cases_on `j < LENGTH (pre:opcode list)`
  >- (disj1_tac >> simp[] >>
      `(EL j out.bb_instructions).inst_opcode = EL j pre` by
        (qpat_x_assum `MAP instruction_inst_opcode out.bb_instructions = _` (mp_tac o Q.AP_TERM `EL j`) >>
         simp[EL_MAP,EL_APPEND_EQN]) >>
      fs[EVERY_EL]) >>
  disj2_tac >>
  `j - LENGTH (pre:opcode list) <
    LENGTH (FILTER (\op. ~is_pseudo op) (MAP instruction_inst_opcode old.bb_instructions))` by
    (qpat_assum `MAP instruction_inst_opcode out.bb_instructions = _` (mp_tac o AP_TERM ``LENGTH : opcode list -> num``) >>
     simp[] >> decide_tac) >>
  drule mssa_filter_cut_back >> simp[EL_MAP] >> strip_tac >>
  `~is_pseudo (EL i old.bb_instructions).inst_opcode` by
    (qpat_x_assum `~is_pseudo (EL i (MAP instruction_inst_opcode old.bb_instructions))` mp_tac >>
     asm_simp_tac bool_ss [EL_MAP]) >>
  qexists_tac `i` >> simp[] >>
  qpat_x_assum `MAP instruction_inst_opcode out.bb_instructions = _` (mp_tac o Q.AP_TERM `EL j`) >>
  simp[EL_MAP,EL_APPEND_EQN]
QED

Theorem mssa_filter_cut_order:
  !P xs i j. i < j /\ j <= LENGTH xs /\ P (EL i xs) ==>
    LENGTH (FILTER P (TAKE i xs)) < LENGTH (FILTER P (TAKE j xs))
Proof
  rpt strip_tac >>
  `i < LENGTH (TAKE j xs) /\ P (EL i (TAKE j xs))` by simp[EL_TAKE] >>
  drule mssa_filter_cut_at >>
  disch_then (qspec_then `P` mp_tac) >> simp[] >>
  disch_then (mp_tac o Q.AP_TERM `LENGTH`) >>
  simp[EL_TAKE,TAKE_TAKE_MIN,arithmeticTheory.MIN_DEF]
QED

Theorem mssa_stage_restore_source_window_no_phi:
  MEM row [1; 9] /\
  ctx_pass_stage policy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv row) C.ctx_functions /\
  EVERY make_ssa_precondition C.ctx_functions /\
  (!fn b0 a mids bk r v w.
    MEM fn C.ctx_functions /\ ^(nb ``^phi_window fn b0 a mids bk r v``) /\
    w IN pointer_derived_vars fn {v} ==>
    (?di. MEM di (fn_insts fn) /\ di.inst_opcode <> PHI /\ MEM w di.inst_outputs) /\
    LENGTH (FILTER (\i. MEM w i.inst_outputs) (fn_insts fn)) <= 1) /\
  EVERY ^o2_restore_discipline C.ctx_functions /\
  MEM g C'.ctx_functions /\ MEM j (fn_insts g) /\ j.inst_opcode = SETFMP ==>
  ?fn b0 a mids bk r v n.
    MEM fn C.ctx_functions /\ j.inst_operands = [Var n] /\
    ^(nb ``^phi_window fn b0 a mids bk r v``) /\
    inl_restore_confined fn b0 a mids bk r /\
    inl_restore_redefined_before_use fn bk r (pointer_derived_vars fn {v}) /\
    (!j' u. MEM j' (fn_insts g) /\ j'.inst_opcode = PHI /\
            u IN pointer_derived_vars g {n} ==> ~MEM (Var u) j'.inst_operands)
Proof
  strip_tac >> drule make_ssa_stage_functions >> strip_tac >>
  drule_all LIST_REL_MEM_IMP_R >> simp[] >> strip_tac >>
  rename1 `make_ssa_current_fn s fn = (g,s')` >>
  qexists_tac `fn` >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\ first_block_no_phi fn` by
    (qpat_x_assum `o1_ctx_shape_at ShapeO2 C`
       (mp_tac o REWRITE_RULE [o1_ctx_shape_at_def,EVERY_MEM]) >>
     strip_tac >> qpat_x_assum `!f. MEM f C.ctx_functions ==> o1_fn_shape_at ShapeO2 C f`
       (qspec_then `fn` mp_tac) >> simp[o1_fn_shape_at_def]) >>
  `make_ssa_precondition fn /\ ^(nb ``^o2_restore_discipline fn``)` by
    (conj_tac
     >- (qpat_x_assum `EVERY make_ssa_precondition _` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
         disch_then drule >> simp[]) >>
     qpat_x_assum `EVERY (\fn. !closing r. _) _` (mp_tac o ONCE_REWRITE_RULE [EVERY_MEM]) >>
     disch_then (qspec_then `fn` mp_tac) >> BETA_TAC >> ASM_REWRITE_TAC[]) >>
  mp_tac (Q.INST [`s` |-> `s`, `s'` |-> `s'`, `fn` |-> `fn`, `g` |-> `g`, `j` |-> `j`]
    mssa_restore_source_window_no_phi) >>
  ASM_REWRITE_TAC[] >>
  qpat_x_assum `!fn b0 a mids bk r v w. _` (qspec_then `fn` mp_tac) >>
  ASM_REWRITE_TAC[] >> disch_then (fn a => disch_then (mp_tac o C MP a)) >> simp[]
QED

Theorem mssa_ordered_window_slices:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  lookup_block h fn.fn_blocks = SOME old /\ lookup_block h renamed = SOME bb /\
  out = make_ssa_order_block (if enabled then simplify_current_phi_block bb else bb) ==>
  ?cursor.
    (!i. i < LENGTH old.bb_instructions /\ ~is_pseudo (EL i old.bb_instructions).inst_opcode ==>
      cursor i < LENGTH out.bb_instructions /\
      (EL (cursor i) out.bb_instructions).inst_opcode = (EL i old.bb_instructions).inst_opcode) /\
    (!i k. i < k /\ k < LENGTH old.bb_instructions /\
           ~is_pseudo (EL i old.bb_instructions).inst_opcode ==> cursor i < cursor k) /\
    (!P a r. a < LENGTH old.bb_instructions /\ r < LENGTH old.bb_instructions /\
         ~is_pseudo (EL a old.bb_instructions).inst_opcode /\
         ~is_pseudo (EL r old.bb_instructions).inst_opcode /\
         (!i. i < LENGTH old.bb_instructions /\ a < i /\ i <= r ==>
           P (EL i old.bb_instructions).inst_opcode) ==>
      !j. cursor a < j /\ j <= cursor r /\ j < LENGTH out.bb_instructions ==>
        P (EL j out.bb_instructions).inst_opcode)
Proof
  strip_tac >>
  drule_all mssa_ordered_window_indices >> strip_tac >>
  `!i k. i < k /\ k < LENGTH old.bb_instructions /\
      ~is_pseudo (EL i old.bb_instructions).inst_opcode ==>
      ^mssa_kept_before old.bb_instructions i < ^mssa_kept_before old.bb_instructions k` by
    (rpt strip_tac >> BETA_TAC >>
     irule (BETA_RULE (Q.ISPEC `\op. ~is_pseudo op` mssa_filter_cut_order)) >>
     simp[EL_MAP]) >>
  qpat_x_assum `out = _` kall_tac >> RULE_ASSUM_TAC BETA_RULE >>
  qexists_tac `\i. LENGTH (pre:opcode list) + ^mssa_kept_before old.bb_instructions i` >>
  BETA_TAC >> ASM_REWRITE_TAC[arithmeticTheory.LT_ADD_LCANCEL] >> rpt strip_tac >>
  qpat_x_assum `!j. j < LENGTH out.bb_instructions ==> _` (qspec_then `j` mp_tac) >>
  ASM_REWRITE_TAC[] >>
  disch_then (DISJ_CASES_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) strip_assume_tac)
  >- decide_tac >>
  `a < i` by
    (Cases_on `i < a`
     >- (qpat_assum `!i k. i < k /\ _ ==> _` (qspecl_then [`i`,`a`] mp_tac) >>
         impl_tac >- ASM_REWRITE_TAC[] >> strip_tac >> decide_tac) >>
     Cases_on `i = a` >> gvs[] >> decide_tac) >>
  `i <= r` by
    (CCONTR_TAC >> `r < i` by decide_tac >>
     qpat_x_assum `!i k. i < k /\ _ ==> _` (qspecl_then [`r`,`i`] mp_tac) >>
     impl_tac >- ASM_REWRITE_TAC[] >> strip_tac >> decide_tac) >>
  qpat_x_assum `!i. i < LENGTH old.bb_instructions /\ a < i /\ _ ==> _` drule_all >>
  simp[]
QED

Theorem mssa_restore_run_windows_same_block:
  make_ssa_precondition fn /\ wf_function fn /\ fn_inst_wf fn /\
  first_block_no_preds fn /\ first_block_no_phi fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (g,s') /\ lookup_block h fn.fn_blocks = SOME old ==>
  ?out cursor.
    MEM out g.fn_blocks /\ out.bb_label = h /\
    (!i. i < LENGTH old.bb_instructions /\ ~is_pseudo (EL i old.bb_instructions).inst_opcode ==>
      cursor i < LENGTH out.bb_instructions /\
      (EL (cursor i) out.bb_instructions).inst_opcode = (EL i old.bb_instructions).inst_opcode) /\
    (!i k. i < k /\ k < LENGTH old.bb_instructions /\
           ~is_pseudo (EL i old.bb_instructions).inst_opcode ==> cursor i < cursor k) /\
    (!P a r. a < LENGTH old.bb_instructions /\ r < LENGTH old.bb_instructions /\
         ~is_pseudo (EL a old.bb_instructions).inst_opcode /\
         ~is_pseudo (EL r old.bb_instructions).inst_opcode /\
         (!i. i < LENGTH old.bb_instructions /\ a < i /\ i <= r ==>
           P (EL i old.bb_instructions).inst_opcode) ==>
      !j. cursor a < j /\ j <= cursor r /\ j < LENGTH out.bb_instructions ==>
        P (EL j out.bb_instructions).inst_opcode)
Proof
  strip_tac >>
  `?eb. entry_block fn = SOME eb` by
    (Cases_on `fn.fn_blocks` >> fs[wf_function_def,fn_has_entry_def,entry_block_def]) >>
  `all_reachable fn` by fs[make_ssa_precondition_def] >>
  drule_all make_ssa_presort_named_certificate >> strip_tac >>
  drule (iffLR current_wf_precleanup_certificate_stages) >> strip_tac >>
  `current_wf_phi_context s fn renamed s' A H events` by
    (irule current_wf_phi_context_intro >> fs[make_ssa_precondition_def] >> metis_tac[]) >>
  `g.fn_blocks = MAP make_ssa_order_block
     (simplify_current_phis_if (blocks_have_leading_phi fn.fn_blocks) renamed)` by gvs[] >>
  drule current_wf_precleanup_labels >> strip_tac >>
  `MEM h (MAP (\bb. bb.bb_label) fn.fn_blocks)` by
    (simp[MEM_MAP] >> metis_tac[lookup_block_MEM,lookup_block_label]) >>
  `?bb. lookup_block h renamed = SOME bb` by
    (Cases_on `lookup_block h renamed` >> simp[] >>
     fs[lookup_block_NONE] >>
     qpat_x_assum `MAP _ renamed = _` SUBST_ALL_TAC >> fs[]) >>
  qabbrev_tac `enabled = blocks_have_leading_phi fn.fn_blocks` >>
  qabbrev_tac `out = make_ssa_order_block (if enabled then simplify_current_phi_block bb else bb)` >>
  `out.bb_label = h` by
    (simp[Abbr `out`,make_ssa_order_block_label] >> Cases_on `enabled` >>
     simp[simplify_current_phi_block_def] >> metis_tac[lookup_block_label]) >>
  `MEM out g.fn_blocks` by
    (qpat_x_assum `g.fn_blocks = _` (fn th => rewrite_tac[th]) >>
     simp[MEM_MAP] >> qexists_tac `if enabled then simplify_current_phi_block bb else bb` >>
     conj_tac
     >- simp[Abbr `out`] >>
     irule lookup_block_MEM >> qexists_tac `h` >> simp[current_cleanup_if_lookup]) >>
  qexists_tac `out` >> ASM_REWRITE_TAC[] >>
  irule (Q.INST [`out` |-> `out`] mssa_ordered_window_slices) >>
  qexistsl_tac [`A`,`H`,`bb`,`eb`,`enabled`,`events`,`fn`,`h`,`renamed`,`s`,`s'`] >>
  simp[Abbr `out`]
QED

Theorem position_filter_relation:
  !R (P:'a -> bool) (Q:'b -> bool) xs ys.
    LIST_REL R xs ys /\ (!x y. R x y ==> (P x <=> Q y)) ==>
    LIST_REL R (FILTER P xs) (FILTER Q ys)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `LIST_REL _ _ _` mp_tac >> map_every qid_spec_tac [`ys`, `xs`] >>
  Induct >> Cases_on `ys` >> simp[] >>
  rpt strip_tac >> rename1 `R x y` >>
  `P x <=> Q y` by metis_tac[] >> Cases_on `Q y` >> fs[]
QED

val mssa_ordinary = ``\i:instruction. ~is_pseudo i.inst_opcode``;
val mssa_same_slot = ``\x y:instruction. x.inst_opcode = y.inst_opcode /\ x.inst_id = y.inst_id``;

Theorem mssa_sorted_block_slots:
  current_structural_certificate s fn fn0 s' A H events /\ wf_function fn /\
  lookup_block h fn.fn_blocks = SOME old ==>
  ?pre tail out.
    lookup_block h (MAP make_ssa_order_block fn0.fn_blocks) = SOME out /\
    out.bb_instructions = pre ++ tail /\
    EVERY (\i. is_pseudo i.inst_opcode \/ MEM i.inst_opcode [ASSIGN; NOP]) pre /\
    LIST_REL ^mssa_same_slot (FILTER ^mssa_ordinary old.bb_instructions) tail
Proof
  strip_tac >>
  drule_all make_ssa_presort_block_shape >> strip_tac >>
  rename1 `lookup_block h fn0.fn_blocks = SOME mid` >>
  `bb_well_formed mid` by
    (drule current_structural_certificate_blocks_well_formed >>
     fs[wf_function_def,EVERY_MEM] >> metis_tac[lookup_block_MEM]) >>
  qabbrev_tac `xs = old.bb_instructions` >>
  qabbrev_tac `ys = mid.bb_instructions` >>
  qabbrev_tac `p = phi_prefix_length xs` >>
  qabbrev_tac `q = p + (LENGTH ys - LENGTH xs)` >>
  `p <= LENGTH xs` by simp[Abbr `p`,phi_prefix_length_le] >>
  `q <= LENGTH ys` by (simp[Abbr `q`] >> decide_tac) >>
  `LIST_REL ^mssa_same_slot (DROP p xs) (DROP q ys)` by
    (simp[LIST_REL_EL_EQN,LENGTH_DROP] >> conj_tac
     >- (fs[Abbr `q`] >> decide_tac) >>
     rpt strip_tac >>
     `n + p < LENGTH xs /\ n + q < LENGTH ys` by
       (fs[Abbr `q`] >> decide_tac) >>
     qpat_x_assum `!k. _ ==> _ /\ _ /\ _` (qspec_then `n+p` mp_tac) >>
     simp[EL_DROP] >> strip_tac >>
     `n + q = n + p + (LENGTH ys - LENGTH xs)` by (fs[Abbr `q`] >> decide_tac) >>
     fs[]) >>
  `FILTER ^mssa_ordinary (TAKE p xs) = []` by
    (simp[FILTER_EQ_NIL,EVERY_EL,EL_TAKE,LENGTH_TAKE_EQ,Abbr `p`] >>
     metis_tac[phi_prefix_length_el_phi,EVAL ``is_pseudo PHI``]) >>
  `EVERY (\i. is_pseudo i.inst_opcode \/ MEM i.inst_opcode [ASSIGN; NOP]) (TAKE q ys)` by
    (simp[EVERY_EL,EL_TAKE,LENGTH_TAKE_EQ] >> rpt strip_tac >>
     Cases_on `n < phi_prefix_length ys`
     >- (disj1_tac >> metis_tac[phi_prefix_length_el_phi,EVAL ``is_pseudo PHI``]) >>
     fs[Abbr `q`]) >>
  qexistsl_tac [`FILTER (\i. is_pseudo i.inst_opcode) ys ++ FILTER ^mssa_ordinary (TAKE q ys)`,
                `FILTER ^mssa_ordinary (DROP q ys)`, `make_ssa_order_block mid`] >>
  `lookup_block h (MAP make_ssa_order_block fn0.fn_blocks) = SOME (make_ssa_order_block mid)` by
    metis_tac[lookup_block_map_relation,make_ssa_order_block_label] >>
  drule make_ssa_order_two_filters >> fs[] >> strip_tac >>
  conj_tac
  >- (once_rewrite_tac[GSYM APPEND_ASSOC] >> simp[GSYM FILTER_APPEND_DISTRIB,TAKE_DROP]) >>
  conj_tac >- fs[EVERY_MEM,MEM_FILTER] >>
  `FILTER ^mssa_ordinary xs = FILTER ^mssa_ordinary (DROP p xs)` by
    (`TAKE p xs ++ DROP p xs = xs` by simp[] >>
     pop_assum (mp_tac o AP_TERM ``FILTER ^mssa_ordinary``) >>
     simp[FILTER_APPEND_DISTRIB]) >>
  ASM_REWRITE_TAC[] >> irule position_filter_relation >> simp[]
QED


val mssa_slot = ``\pre xs i. LENGTH (pre:instruction list) +
    LENGTH (FILTER ^mssa_ordinary (TAKE i xs))``;

Theorem mssa_sorted_block_slot_indices:
  out.bb_instructions = pre ++ tail /\
  LIST_REL ^mssa_same_slot (FILTER ^mssa_ordinary old.bb_instructions) tail ==>
  (!i. i < LENGTH old.bb_instructions /\ ^mssa_ordinary (EL i old.bb_instructions) ==>
       ^mssa_slot pre old.bb_instructions i < LENGTH out.bb_instructions /\
       ^mssa_same_slot (EL i old.bb_instructions)
         (EL (^mssa_slot pre old.bb_instructions i) out.bb_instructions)) /\
  (!j. LENGTH pre <= j /\ j < LENGTH out.bb_instructions ==>
       ?i. i < LENGTH old.bb_instructions /\ ^mssa_ordinary (EL i old.bb_instructions) /\
           j = ^mssa_slot pre old.bb_instructions i /\
           ^mssa_same_slot (EL i old.bb_instructions) (EL j out.bb_instructions))
Proof
  simp[LIST_REL_EL_EQN,EL_APPEND_EQN] >> strip_tac >> conj_tac
  >- (gen_tac >> strip_tac >>
      mp_tac (Q.ISPECL [`old.bb_instructions`,`^mssa_ordinary`,`i:num`] filter_take_lt) >>
      mp_tac (Q.ISPECL [`old.bb_instructions`,`^mssa_ordinary`,`i:num`] filter_take_el) >>
      simp[] >> metis_tac[]) >>
  rpt strip_tac >>
  `j - LENGTH (pre:instruction list) < LENGTH (FILTER ^mssa_ordinary old.bb_instructions)` by decide_tac >>
  mp_tac (Q.ISPECL [`^mssa_ordinary`,`old.bb_instructions`,`j - LENGTH (pre:instruction list)`]
            mssa_filter_cut_back) >> simp[] >> strip_tac >>
  qexists_tac `i` >> simp[] >>
  `j = LENGTH (pre:instruction list) + (j - LENGTH pre)` by decide_tac >>
  metis_tac[]
QED

Theorem mssa_run_block_slots:
  wf_function fn /\ all_reachable fn /\ entry_block fn = SOME eb /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (g,s') /\ lookup_block h fn.fn_blocks = SOME old ==>
  ?pre tail out. lookup_block h g.fn_blocks = SOME out /\
    out.bb_instructions = pre ++ tail /\
    EVERY (\i. is_pseudo i.inst_opcode \/ MEM i.inst_opcode [ASSIGN; NOP]) pre /\
    LIST_REL ^mssa_same_slot (FILTER ^mssa_ordinary old.bb_instructions) tail
Proof
  strip_tac >> drule_all make_ssa_presort_named_certificate >> strip_tac >>
  drule_all mssa_sorted_block_slots >> strip_tac >>
  qexistsl_tac [`pre`,`tail`,`out`] >> simp[]
QED


Triviality mssa_ordinary_operand_map:
  wf_function fn /\ MEM src (fn_insts fn) /\ ^mssa_same_slot src dst /\
  ~MEM dst.inst_opcode [PHI; ASSIGN; NOP] /\ mssa_inst_origin orig fn dst ==>
  MAP orig dst.inst_outputs = src.inst_outputs /\
  MAP (\op. case op of Var u => Var (orig u) | _ => op) dst.inst_operands =
    src.inst_operands
Proof
  simp[mssa_inst_origin_def] >> strip_tac >>
  `src = inst` by metis_tac[wf_function_def,fn_inst_ids_distinct_inj] >> simp[]
QED

Theorem mssa_restore_slot_endpoints:
  make_ssa_precondition fn /\ wf_function fn /\ fn_inst_wf fn /\
  first_block_no_preds fn /\ first_block_no_phi fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (g,s') /\ pre_fmp_syntax_ok fn /\
  MEM b0 fn.fn_blocks /\ MEM bk fn.fn_blocks /\ MEM b0' g.fn_blocks /\ MEM bk' g.fn_blocks /\
  a < LENGTH b0.bb_instructions /\ r < LENGTH bk.bb_instructions /\
  a' < LENGTH b0'.bb_instructions /\ r' < LENGTH bk'.bb_instructions /\
  ^mssa_same_slot (EL a b0.bb_instructions) (EL a' b0'.bb_instructions) /\
  ^mssa_same_slot (EL r bk.bb_instructions) (EL r' bk'.bb_instructions) /\
  (EL a b0.bb_instructions).inst_opcode = DALLOCA /\
  (EL a b0.bb_instructions).inst_outputs = [v] /\
  (EL r bk.bb_instructions).inst_opcode = SETFMP /\
  (EL r bk.bb_instructions).inst_operands = [Var v] ==>
  ?n. (EL r' bk'.bb_instructions).inst_operands = [Var n] /\
      (EL a' b0'.bb_instructions).inst_outputs = [n]
Proof
  strip_tac >>
  qabbrev_tac `a0 = EL a b0.bb_instructions` >>
  qabbrev_tac `r0 = EL r bk.bb_instructions` >>
  qabbrev_tac `a1 = EL a' b0'.bb_instructions` >>
  qabbrev_tac `r1 = EL r' bk'.bb_instructions` >>
  `MEM a0 (fn_insts fn) /\ MEM r0 (fn_insts fn) /\
   MEM a1 (fn_insts g) /\ MEM r1 (fn_insts g)` by
    (unabbrev_all_tac >> metis_tac[EL_MEM,mem_fn_insts_intro]) >>
  drule_all mssa_origin >> strip_tac >>
  `mssa_inst_origin orig fn a1 /\ mssa_inst_origin orig fn r1` by simp[] >>
  mp_tac (Q.INST [`src` |-> `r0`, `dst` |-> `r1`, `orig` |-> `orig`]
    mssa_ordinary_operand_map) >> RULE_ASSUM_TAC BETA_RULE >>
  `r1.inst_opcode = SETFMP /\ a1.inst_opcode = DALLOCA /\ a0.inst_id = a1.inst_id` by metis_tac[] >>
  simp[] >> strip_tac >>
  `?n. r1.inst_operands = [Var n] /\ orig n = v` by
    (Cases_on `r1.inst_operands` >> gvs[] >> rename1 `r1.inst_operands = [op]` >>
     Cases_on `op` >> fs[]) >>
  `MEM (Var n) r1.inst_operands` by simp[] >>
  drule_all make_ssa_current_fn_restore_alloc >> strip_tac >>
  `mssa_inst_origin orig fn d` by simp[] >>
  `?src. MEM src (fn_insts fn) /\ d.inst_id = src.inst_id /\
         MAP orig d.inst_outputs = src.inst_outputs` by
    (qpat_x_assum `mssa_inst_origin orig fn d` (mp_tac o REWRITE_RULE [mssa_inst_origin_def]) >> simp[] >>
     metis_tac[]) >>
  `MEM v src.inst_outputs` by (qpat_assum `MAP orig d.inst_outputs = src.inst_outputs` (SUBST1_TAC o SYM) >>
     simp[MEM_MAP] >> qexists_tac `n` >> simp[]) >>
  mp_tac (Q.INST [`i` |-> `r0`] pre_fmp_syntax_ok_restore) >> simp[] >> strip_tac >>
  `src = a0` by
    (Cases_on `op` >> gvs[] >>
     qpat_assum `FILTER _ (fn_insts fn) = [_]` (mp_tac o AP_TERM ``MEM (src:instruction)``) >>
     qpat_assum `FILTER _ (fn_insts fn) = [_]` (mp_tac o AP_TERM ``MEM (a0:instruction)``) >>
     simp[MEM_FILTER] >> metis_tac[]) >>
  `fn_inst_ids_distinct g` by metis_tac[make_ssa_current_fn_wf_function,wf_function_def] >>
  `d = a1` by metis_tac[fn_inst_ids_distinct_inj] >>
  mp_tac (Q.INST [`src` |-> `a0`, `dst` |-> `a1`, `orig` |-> `orig`]
    mssa_ordinary_operand_map) >> simp[] >> strip_tac >>
  fs[]
QED


Theorem mssa_restore_source_cursor:
  wf_function fn /\ all_reachable fn /\ entry_block fn = SOME eb /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (g,s') /\
  lookup_block h g.fn_blocks = SOME out /\ j < LENGTH out.bb_instructions /\
  (EL j out.bb_instructions).inst_opcode = SETFMP ==>
  ?old i pre tail.
    lookup_block h fn.fn_blocks = SOME old /\
    out.bb_instructions = pre ++ tail /\
    LIST_REL ^mssa_same_slot (FILTER ^mssa_ordinary old.bb_instructions) tail /\
    i < LENGTH old.bb_instructions /\ j = ^mssa_slot pre old.bb_instructions i /\
    (EL i old.bb_instructions).inst_opcode = SETFMP /\
    (EL i old.bb_instructions).inst_id = (EL j out.bb_instructions).inst_id
Proof
  strip_tac >> drule_all make_ssa_current_fn_lookup_block_rev >> strip_tac >>
  drule_all mssa_run_block_slots >> strip_tac >> gvs[] >>
  `LENGTH (pre:instruction list) <= j` by
    (CCONTR_TAC >> `j < LENGTH (pre:instruction list)` by decide_tac >>
     fs[EL_APPEND_EQN,EVERY_EL] >>
     qpat_x_assum `!n. n < LENGTH pre ==> _` (qspec_then `j` mp_tac) >> simp[is_pseudo_def]) >>
  drule_all mssa_sorted_block_slot_indices >> strip_tac >>
  qpat_x_assum `!j. _ ==> _` (qspec_then `j` mp_tac) >> simp[] >>
  rpt strip_tac >> qexistsl_tac [`i`,`pre`,`tail`] >> simp[]
QED

Theorem restore_unwritten_interval_pullback:
  inl_restore_unwritten_interval tgt v' lo' hi' /\
  lo <= hi /\ hi <= LENGTH src.bb_instructions /\
  lo' <= cursor lo /\ cursor hi <= hi' /\
  (!i j. i <= j /\ j <= LENGTH src.bb_instructions ==> cursor i <= cursor j) /\
  (!i. i < LENGTH src.bb_instructions /\ MEM v (EL i src.bb_instructions).inst_outputs ==>
       cursor i < cursor (SUC i) /\ MEM v' (EL (cursor i) tgt.bb_instructions).inst_outputs) ==>
  inl_restore_unwritten_interval src v lo hi
Proof
  simp[inl_restore_unwritten_interval_def] >> strip_tac >> rpt strip_tac >>
  rename1 `lo <= k` >>
  `SUC k <= hi /\ k < LENGTH src.bb_instructions /\ k <= LENGTH src.bb_instructions` by decide_tac >>
  `cursor lo <= cursor k /\ cursor (SUC k) <= cursor hi` by
    metis_tac[] >>
  `cursor k < cursor (SUC k) /\ MEM v' (EL (cursor k) tgt.bb_instructions).inst_outputs` by metis_tac[] >>
  `lo' <= cursor k /\ cursor k < hi'` by decide_tac >>
  metis_tac[]
QED

Theorem restore_unwritten_jumps_pullback:
  RTC (inl_restore_unwritten_jump g n) start last /\
  (!src dst k. (src,k) = start \/ k = 0 ==>
    inl_restore_unwritten_jump g n (src,k) (dst,0) ==>
    inl_restore_unwritten_jump fn v
      (if (src,k) = start then start' else (src,0)) (dst,0)) /\
  SND start <> 0 ==>
  RTC (inl_restore_unwritten_jump fn v) start'
    (if last = start then start' else last)
Proof
  strip_tac >>
  `!x y. inl_restore_unwritten_jump g n x y ==> SND y = 0` by
    (PairCases >> simp[inl_restore_unwritten_jump_def] >> rpt strip_tac >> gvs[]) >>
  mp_tac (Q.ISPECL [`inl_restore_unwritten_jump g n`,
    `\p. (p = start \/ SND p = 0) /\
         RTC (inl_restore_unwritten_jump fn v) start' (if p = start then start' else p)`,
    `start:string # num`] RTC_ALT_RIGHT_INDUCT) >>
  simp[RTC_REFL] >> impl_tac >- (
    rpt gen_tac >> PairCases_on `y` >> PairCases_on `z` >> simp[] >> strip_tac >>
    `z1 = 0` by metis_tac[pairTheory.SND] >>
    `(z0,0) <> start` by metis_tac[pairTheory.SND] >>
    Cases_on `(y0,y1) = start` >> gvs[] >> metis_tac[RTC_RULES_RIGHT1]) >>
  metis_tac[]
QED

Triviality restore_path_by_writers:
  wf_function fn /\ wf_function g /\
  lookup_block h g.fn_blocks = SOME target /\ lookup_block h fn.fn_blocks = SOME source /\
  j' < LENGTH target.bb_instructions /\ j < LENGTH source.bb_instructions /\
  j' = cursor h j /\
  (!l out. lookup_block l g.fn_blocks = SOME out ==>
    ?old. lookup_block l fn.fn_blocks = SOME old /\
      cursor l (LENGTH old.bb_instructions) = LENGTH out.bb_instructions /\
      (!dst. MEM dst (extend_window_targets (LAST out.bb_instructions)) ==>
             MEM dst (extend_window_targets (LAST old.bb_instructions))) /\
      (!i. i < LENGTH old.bb_instructions /\ MEM v (EL i old.bb_instructions).inst_outputs ==>
           MEM n (EL (cursor l i) out.bb_instructions).inst_outputs /\
           cursor l i < LENGTH out.bb_instructions /\
           (l = h /\ i < j ==> cursor l i < j') /\
           (l = c /\ r < i ==> r' < cursor l i))) /\
  (!old. lookup_block c fn.fn_blocks = SOME old ==>
    SUC r < LENGTH old.bb_instructions /\
    (h = c /\ j <= r ==> j' <= r')) /\
  RTC (inl_restore_unwritten_edge g n) (c,SUC r') (h,j') ==>
  RTC (inl_restore_unwritten_edge fn v) (c,SUC r) (h,j)
Proof
  strip_tac >>
  `EVERY bb_well_formed g.fn_blocks /\ EVERY bb_well_formed fn.fn_blocks` by fs[wf_function_def,EVERY_MEM] >>
  drule_all inl_restore_unwritten_path_to_jumps >> simp[] >>
  disch_then (Q.X_CHOOSE_THEN `lo` (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
  `RTC (inl_restore_unwritten_jump fn v) (c,SUC r)
     (if (h,lo) = (c,SUC r') then (c,SUC r) else (h,lo))` by
    (mp_tac (Q.INST [`start` |-> `(c,SUC r')`, `last` |-> `(h,lo)`,
       `start'` |-> `(c,SUC r)`, `g` |-> `g`, `n` |-> `n`, `fn` |-> `fn`, `v` |-> `v`]
       restore_unwritten_jumps_pullback) >>
     impl_tac >- (
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- (
     rpt gen_tac >> disch_tac >>
     disch_then (strip_assume_tac o REWRITE_RULE [inl_restore_unwritten_jump_def]) >>
     qpat_x_assum `!l out. _` (qspecl_then [`src`,`bb`] mp_tac) >> simp[] >> strip_tac >>
     qabbrev_tac `i = if (src,k:num) = (c,SUC r') then SUC r else 0` >>
     `i < LENGTH old.bb_instructions` by
       (Cases_on `(src,k:num) = (c,SUC r')`
        >- (fs[Abbr `i`] >>
            qpat_x_assum `!old. lookup_block c fn.fn_blocks = SOME old ==> _`
              (qspec_then `old` mp_tac) >> simp[])
        >- (`k = 0` by metis_tac[] >> simp[Abbr `i`] >>
            `bb_well_formed old` by metis_tac[lookup_block_MEM,EVERY_MEM] >>
            Cases_on `old.bb_instructions` >> fs[bb_well_formed_def])) >>
     `inl_restore_unwritten_interval old v i (LENGTH old.bb_instructions)` by
       (fs[inl_restore_unwritten_interval_def] >> rpt strip_tac >>
        rename1 `MEM v (EL p old.bb_instructions).inst_outputs` >>
        `k <= cursor src p` by
          (Cases_on `(src,k:num) = (c,SUC r')` >> gvs[Abbr `i`] >>
           metis_tac[arithmeticTheory.LESS_EQ]) >>
        metis_tac[]) >>
     Cases_on `(src,k:num) = (c,SUC r')` >> gvs[Abbr `i`,inl_restore_unwritten_jump_def]) >>
     simp[]) >> simp[]) >>
  `lo <> 0 ==> lo = SUC r' /\ h = c` by
    (qpat_assum `RTC (inl_restore_unwritten_jump g n) _ _`
       (mp_tac o ONCE_REWRITE_RULE [RTC_CASES2]) >>
     simp[NoAsms,pairTheory.EXISTS_PROD,inl_restore_unwritten_jump_def] >>
     strip_tac >> gvs[]) >>
  qabbrev_tac `k = if lo = 0 then 0 else SUC r` >>
  `RTC (inl_restore_unwritten_jump fn v) (c,SUC r) (h,k)` by
    (Cases_on `lo = 0` >> fs[Abbr `k`] >> res_tac >> fs[]) >>
  `inl_restore_unwritten_interval target n lo j'` by
    fs[inl_restore_unwritten_interval_def,arithmeticTheory.LESS_IMP_LESS_OR_EQ] >>
  `k <= j` by
    (Cases_on `lo = 0` >- simp[Abbr `k`] >>
     `lo = SUC r' /\ h = c` by metis_tac[] >>
     `lookup_block c fn.fn_blocks = SOME source /\ lookup_block c g.fn_blocks = SOME target` by metis_tac[] >>
     qpat_x_assum `!old. lookup_block c fn.fn_blocks = SOME old ==> _`
       (qspec_then `source` mp_tac) >> simp[] >> strip_tac >>
     simp[Abbr `k`] >>
     fs[inl_restore_unwritten_interval_def] >> decide_tac) >>
  `inl_restore_unwritten_interval source v k j` by
    (qpat_x_assum `!l out. _` (qspecl_then [`h`,`target`] mp_tac) >> simp[] >> strip_tac >>
     fs[inl_restore_unwritten_interval_def] >> rpt strip_tac >>
     rename1 `MEM v (EL p source.bb_instructions).inst_outputs` >>
     `lo <= cursor h p` by
       (Cases_on `lo = 0` >> gvs[Abbr `k`] >>
        first_x_assum (qspec_then `p` mp_tac) >> simp[] >> decide_tac) >>
     first_x_assum (qspec_then `p` mp_tac) >> simp[] >> metis_tac[arithmeticTheory.LESS_TRANS]) >>
  `bb_well_formed source` by metis_tac[lookup_block_MEM,EVERY_MEM] >>
  metis_tac[inl_restore_unwritten_interval_path,inl_restore_unwritten_jumps_path,RTC_TRANSITIVE,transitive_def]
QED

Theorem restore_unwritten_path_pullback_targets:
  wf_function fn /\ wf_function g /\
  lookup_block h g.fn_blocks = SOME target /\ lookup_block h fn.fn_blocks = SOME source /\
  j' < LENGTH target.bb_instructions /\ j < LENGTH source.bb_instructions /\
  j' = cursor h j /\
  (!l out. lookup_block l g.fn_blocks = SOME out ==>
    ?old. lookup_block l fn.fn_blocks = SOME old /\
      cursor l (LENGTH old.bb_instructions) = LENGTH out.bb_instructions /\
      (!dst. MEM dst (extend_window_targets (LAST out.bb_instructions)) ==>
             MEM dst (extend_window_targets (LAST old.bb_instructions))) /\
      (!i k. i <= k /\ k <= LENGTH old.bb_instructions ==> cursor l i <= cursor l k) /\
      (!i. i < LENGTH old.bb_instructions /\ MEM v (EL i old.bb_instructions).inst_outputs ==>
           cursor l i < cursor l (SUC i) /\ MEM n (EL (cursor l i) out.bb_instructions).inst_outputs)) /\
  (!old. lookup_block c fn.fn_blocks = SOME old ==>
    SUC r < LENGTH old.bb_instructions /\ cursor c r = r' /\
    SUC r' <= cursor c (SUC r)) /\
  RTC (inl_restore_unwritten_edge g n) (c,SUC r') (h,j') ==>
  RTC (inl_restore_unwritten_edge fn v) (c,SUC r) (h,j)
Proof
  strip_tac >>
  mp_tac (Q.INST [`fn` |-> `fn`, `g` |-> `g`, `target` |-> `target`,
    `source` |-> `source`, `cursor` |-> `cursor`, `h` |-> `h`, `j` |-> `j`,
    `j'` |-> `j'`, `c` |-> `c`, `r` |-> `r`, `r'` |-> `r'`, `v` |-> `v`,
    `n` |-> `n`] restore_path_by_writers) >>
  asm_rewrite_tac[] >> impl_tac >- (conj_tac
  >- (rpt gen_tac >> strip_tac >> qpat_x_assum `!l out. _` drule >>
      strip_tac >> qexists_tac `old` >> simp[] >>
      rpt gen_tac >> strip_tac >>
      `cursor l i < cursor l (SUC i) /\ MEM n (EL (cursor l i) out.bb_instructions).inst_outputs`
        by metis_tac[] >>
      simp[] >> rpt strip_tac >> gvs[] >>
      qpat_x_assum `!i k. _` (fn th =>
        MAP_EVERY (fn args => assume_tac (Q.SPECL args th))
          [[`SUC i`,`LENGTH old.bb_instructions`],[`SUC i`,`j`],[`SUC r`,`i`]]) >>
      imp_res_tac (iffLR arithmeticTheory.LESS_EQ) >>
      res_tac >> fs[] >> decide_tac)
  >> rpt strip_tac >> gvs[] >>
  qpat_x_assum `!l out. _` (qspecl_then [`c`,`target`] mp_tac) >>
  simp[] >> rpt strip_tac >> metis_tac[]) >> simp[]
QED

(* The same along partition_alignment, at a position that reads v.  The cursor
   keeps the order from a writer of v on, but where the partition swaps the
   two, and prefix_reader_clear speaks for that case.  The closing position
   splits its block as its cursor splits the result's.  STATED, NOT PROVED. *)
Theorem restore_unwritten_path_pullback_partition:
  wf_function fn /\ wf_function g /\
  lookup_block h g.fn_blocks = SOME target /\ lookup_block h fn.fn_blocks = SOME source /\
  j' < LENGTH target.bb_instructions /\ j < LENGTH source.bb_instructions /\
  j' = cursor h j /\
  (!l out. lookup_block l g.fn_blocks = SOME out ==>
    ?old. lookup_block l fn.fn_blocks = SOME old /\
      cursor l (LENGTH old.bb_instructions) = LENGTH out.bb_instructions /\
      (!dst. MEM dst (extend_window_targets (LAST out.bb_instructions)) ==>
             MEM dst (extend_window_targets (LAST old.bb_instructions))) /\
      (!i. i < LENGTH old.bb_instructions /\ MEM v (EL i old.bb_instructions).inst_outputs ==>
           MEM n (EL (cursor l i) out.bb_instructions).inst_outputs /\
           !k. i < k /\ k <= LENGTH old.bb_instructions /\ ~prefix_crossed moved l old i k ==>
               cursor l i < cursor l k)) /\
  (!old. lookup_block c fn.fn_blocks = SOME old ==>
    SUC r < LENGTH old.bb_instructions /\ cursor c r = r' /\
    !i. i <= LENGTH old.bb_instructions ==> (r < i <=> r' < cursor c i)) /\
  prefix_reader_clear moved v h source j /\
  MEM (Var v) (EL j source.bb_instructions).inst_operands /\
  RTC (inl_restore_unwritten_edge g n) (c,SUC r') (h,j') ==>
  RTC (inl_restore_unwritten_edge fn v) (c,SUC r) (h,j)
Proof
  strip_tac >>
  mp_tac (Q.INST [`fn` |-> `fn`, `g` |-> `g`, `target` |-> `target`,
    `source` |-> `source`, `cursor` |-> `cursor`, `h` |-> `h`, `j` |-> `j`,
    `j'` |-> `j'`, `c` |-> `c`, `r` |-> `r`, `r'` |-> `r'`, `v` |-> `v`,
    `n` |-> `n`] restore_path_by_writers) >>
  asm_rewrite_tac[] >> impl_tac >- (conj_tac
  >- (rpt gen_tac >> strip_tac >> qpat_x_assum `!l out. _` drule >>
      strip_tac >> qexists_tac `old` >> simp[] >>
      rpt gen_tac >> strip_tac >>
      first_x_assum (qspec_then `i` mp_tac) >> simp[] >> strip_tac >>
      rpt conj_tac >> rpt strip_tac >> gvs[]
      >- (first_x_assum (qspec_then `LENGTH old.bb_instructions` mp_tac) >>
          simp[prefix_crossed_def])
      >- (`~prefix_crossed moved h old i j` by metis_tac[prefix_reader_clear_def] >>
          metis_tac[arithmeticTheory.LESS_IMP_LESS_OR_EQ])
      >> qpat_x_assum `!old. lookup_block c _ = _ ==> _` (qspec_then `old` mp_tac) >>
         simp[] >> metis_tac[arithmeticTheory.LESS_IMP_LESS_OR_EQ])
  >> rpt strip_tac >> gvs[] >> res_tac >> gvs[] >>
  `j <= LENGTH old.bb_instructions` by decide_tac >>
  metis_tac[arithmeticTheory.NOT_LESS]) >> simp[]
QED

Theorem restore_unwritten_path_pullback:
  wf_function fn /\ wf_function g /\
  lookup_block h g.fn_blocks = SOME target /\ lookup_block h fn.fn_blocks = SOME source /\
  j' < LENGTH target.bb_instructions /\ j < LENGTH source.bb_instructions /\
  j' = cursor h j /\
  (!l out. lookup_block l g.fn_blocks = SOME out ==>
    ?old. lookup_block l fn.fn_blocks = SOME old /\
      cursor l (LENGTH old.bb_instructions) = LENGTH out.bb_instructions /\
      extend_window_targets (LAST old.bb_instructions) =
        extend_window_targets (LAST out.bb_instructions) /\
      (!i k. i <= k /\ k <= LENGTH old.bb_instructions ==> cursor l i <= cursor l k) /\
      (!i. i < LENGTH old.bb_instructions /\ MEM v (EL i old.bb_instructions).inst_outputs ==>
           cursor l i < cursor l (SUC i) /\ MEM n (EL (cursor l i) out.bb_instructions).inst_outputs)) /\
  (!old. lookup_block c fn.fn_blocks = SOME old ==>
    SUC r < LENGTH old.bb_instructions /\ cursor c r = r' /\
    SUC r' <= cursor c (SUC r)) /\
  RTC (inl_restore_unwritten_edge g n) (c,SUC r') (h,j') ==>
  RTC (inl_restore_unwritten_edge fn v) (c,SUC r) (h,j)
Proof
  strip_tac >>
  mp_tac (Q.INST [`fn` |-> `fn`, `g` |-> `g`, `target` |-> `target`,
    `source` |-> `source`, `cursor` |-> `cursor`, `h` |-> `h`, `j` |-> `j`,
    `j'` |-> `j'`, `c` |-> `c`, `r` |-> `r`, `r'` |-> `r'`, `v` |-> `v`,
    `n` |-> `n`] restore_unwritten_path_pullback_targets) >>
  asm_rewrite_tac[] >> impl_tac >- metis_tac[] >> simp[]
QED

Triviality mssa_derived_read_slot:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  g.fn_blocks = MAP make_ssa_order_block (simplify_current_phis_if enabled renamed) /\
  (!w. w IN pointer_derived_vars fn {root} ==>
       (?di. MEM di (fn_insts fn) /\ di.inst_opcode <> PHI /\ MEM w di.inst_outputs) /\
       LENGTH (FILTER (\i. MEM w i.inst_outputs) (fn_insts fn)) <= 1) /\
  MEM (t,v,n) H /\ v IN pointer_derived_vars fn {root} /\
  MEM j (fn_insts g) /\ MEM (Var n) j.inst_operands ==>
  ?src. MEM src (fn_insts fn) /\ ^mssa_same_slot src j /\
        MEM (Var v) src.inst_operands /\
        LIST_REL (\u m. ?tok. MEM (tok,u,m) H) src.inst_outputs j.inst_outputs
Proof
  strip_tac >>
  `current_wf_precleanup_certificate s fn renamed s' A H events /\
   wf_function fn /\ all_reachable fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s`
    by fs[current_wf_phi_context_def] >>
  drule_all current_wf_precleanup_names >> strip_tac >>
  drule_all mssa_ordered_operand_source >> strip_tac
  >- metis_tac[mssa_precleanup_phi_no_derived_owner] >>
  `j.inst_opcode <> PHI` by metis_tac[mssa_precleanup_phi_no_derived_owner] >>
  gvs[] >> drule_all mssa_precleanup_ordinary_names >> strip_tac >>
  qexists_tac `src` >> simp[] >> metis_tac[current_history_name_unique]
QED

Triviality nonphi_pointer_op_ordinary:
  !op. op <> PHI /\ is_pointer_preserving_op op ==> ~is_pseudo op
Proof
  Cases >> simp[is_pointer_preserving_op_def,is_pseudo_def]
QED

Theorem mssa_derived_writer_slot:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  g.fn_blocks = MAP make_ssa_order_block (simplify_current_phis_if enabled renamed) /\
  (!w. w IN pointer_derived_vars fn {root} ==>
       (?di. MEM di (fn_insts fn) /\ di.inst_opcode <> PHI /\ MEM w di.inst_outputs) /\
       LENGTH (FILTER (\i. MEM w i.inst_outputs) (fn_insts fn)) <= 1) /\
  MEM (tok,root,root') H /\ MEM (t,v,n) H /\ n IN pointer_derived_vars g {root'} /\
  MEM alloc (fn_insts fn) /\ MEM alloc' (fn_insts g) /\ ^mssa_same_slot alloc alloc' /\
  alloc.inst_opcode = DALLOCA /\ alloc.inst_outputs = [root] /\ alloc'.inst_outputs = [root'] ==>
  ?dst. MEM dst (fn_insts g) /\ MEM n dst.inst_outputs /\ ^mssa_ordinary dst /\
        !src. MEM src (fn_insts fn) /\ MEM v src.inst_outputs ==> ^mssa_same_slot src dst
Proof
  strip_tac >>
  `current_wf_precleanup_certificate s fn renamed s' A H events /\
   wf_function fn /\ all_reachable fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s`
    by fs[current_wf_phi_context_def] >>
  drule_all current_wf_precleanup_names >> strip_tac >>
  drule_all mssa_ordered_derived_no_phi >> strip_tac >>
  `v IN pointer_derived_vars fn {root}` by metis_tac[current_history_name_unique] >>
  `?src dst. MEM src (fn_insts fn) /\ MEM v src.inst_outputs /\
             MEM dst (fn_insts g) /\ MEM n dst.inst_outputs /\ ^mssa_same_slot src dst /\
             ^mssa_ordinary dst` by
    (mp_tac (Q.INST [`roots` |-> `{root'}`, `fn` |-> `g`, `v` |-> `n`] mssa_derived_producer) >>
     simp[] >> strip_tac
     >- (`v = root` by metis_tac[current_history_name_unique] >>
         qexistsl_tac [`alloc`,`alloc'`] >> fs[is_pseudo_def]) >>
     rename1 `MEM (Var u) inst.inst_operands` >>
     `?t w. MEM (t,w,u) H /\ w IN pointer_derived_vars fn {root}` by metis_tac[] >>
     drule_all mssa_derived_read_slot >> strip_tac >>
     drule_all LIST_REL_MEM_IMP_R >> simp[] >> strip_tac >>
     qexistsl_tac [`src`,`inst`] >> simp[] >>
     conj_tac >- metis_tac[current_history_name_unique] >>
     `inst.inst_opcode <> PHI` by metis_tac[] >>
     metis_tac[nonphi_pointer_op_ordinary]) >>
  qexists_tac `dst` >> fs[] >> rpt strip_tac >>
  `LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)) <= 1` by metis_tac[] >>
  `MEM src (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)) /\
   MEM src' (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn))` by simp[MEM_FILTER] >>
  Cases_on `FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)` >> gvs[] >>
  Cases_on `t'` >> gvs[]
QED

val mssa_code_slots = nb ``\fn g prefixes.
  !h out. lookup_block h g.fn_blocks = SOME out ==>
   ?old tail. lookup_block h fn.fn_blocks = SOME old /\
     out.bb_instructions = prefixes h ++ tail /\
     EVERY (\i. is_pseudo i.inst_opcode \/ MEM i.inst_opcode [ASSIGN; NOP]) (prefixes h) /\
     LIST_REL ^mssa_same_slot (FILTER ^mssa_ordinary old.bb_instructions) tail``;

val mssa_code_cursor = nb ``\fn prefixes h.
  ^mssa_slot (prefixes h) (THE (lookup_block h fn.fn_blocks)).bb_instructions``;

Theorem mssa_code_slots_exists:
  wf_function fn /\ all_reachable fn /\ entry_block fn = SOME eb /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (g,s') ==>
  ?prefixes. ^mssa_code_slots fn g prefixes
Proof
  strip_tac >> BETA_TAC >> simp[GSYM SKOLEM_THM] >> rpt strip_tac >>
  Cases_on `lookup_block h g.fn_blocks` >> simp[] >>
  rename1 `lookup_block h g.fn_blocks = SOME out` >>
  drule_all make_ssa_current_fn_lookup_block_rev >> strip_tac >>
  drule_all mssa_run_block_slots >> strip_tac >>
  qexists_tac `pre` >> gvs[] >> metis_tac[]
QED

Triviality terminal_is_ordinary:
  !op. is_terminator op ==> ~is_pseudo op /\ ~MEM op [PHI; ASSIGN; NOP]
Proof
  Cases >> simp[is_terminator_def,is_pseudo_def]
QED

Triviality restore_rename_labels:
  !xs. MAP get_label (MAP (\op. case op of Var u => Var (orig u) | _ => op) xs) =
       MAP get_label xs
Proof
  Induct >> simp[] >> Cases_on `h` >> simp[get_label_def]
QED

Theorem mssa_paired_terminal_targets:
  wf_function fn /\ bb_well_formed old /\ bb_well_formed out /\
  MEM old fn.fn_blocks /\ mssa_inst_origin orig fn (LAST out.bb_instructions) /\
  ^mssa_same_slot (LAST old.bb_instructions) (LAST out.bb_instructions) ==>
  extend_window_targets (LAST old.bb_instructions) =
  extend_window_targets (LAST out.bb_instructions)
Proof
  strip_tac >>
  `MEM (LAST old.bb_instructions) (fn_insts fn) /\
   ~MEM (LAST out.bb_instructions).inst_opcode [PHI; ASSIGN; NOP]` by
    (fs[bb_well_formed_def] >> metis_tac[LAST_MEM,mem_fn_insts_intro,SIMP_RULE (srw_ss()) [] terminal_is_ordinary]) >>
  drule_all mssa_ordinary_operand_map >> strip_tac >>
  qabbrev_tac `i = LAST old.bb_instructions` >>
  qabbrev_tac `j = LAST out.bb_instructions` >>
  `i.inst_opcode = j.inst_opcode` by fs[] >>
  `MAP get_label i.inst_operands = MAP get_label j.inst_operands /\
   MAP get_label (DROP 1 i.inst_operands) = MAP get_label (DROP 1 j.inst_operands)` by
    (qpat_x_assum `MAP _ j.inst_operands = i.inst_operands` (SUBST1_TAC o SYM) >>
     simp[NoAsms,restore_rename_labels,GSYM MAP_DROP]) >>
  Cases_on `j.inst_opcode` >>
  simp[extend_window_targets_def,get_successors_def,is_terminator_def]
QED

Theorem mssa_restore_unwritten_path:
  wf_function fn /\ wf_function g /\ ^mssa_code_slots fn g prefixes /\
  (!i. MEM i (fn_insts g) ==> mssa_inst_origin orig fn i) /\
  lookup_block c fn.fn_blocks = SOME close /\ r < LENGTH close.bb_instructions /\
  (EL r close.bb_instructions).inst_opcode = SETFMP /\
  r' = ^mssa_code_cursor fn prefixes c r /\
  lookup_block h fn.fn_blocks = SOME source /\ lookup_block h g.fn_blocks = SOME target /\
  j < LENGTH source.bb_instructions /\ j' < LENGTH target.bb_instructions /\
  j' = ^mssa_code_cursor fn prefixes h j /\
  MEM dst (fn_insts g) /\ MEM n dst.inst_outputs /\ ^mssa_ordinary dst /\
  (!i. MEM i (fn_insts fn) /\ MEM v i.inst_outputs ==> ^mssa_same_slot i dst) /\
  RTC (inl_restore_unwritten_edge g n) (c,SUC r') (h,j') ==>
  RTC (inl_restore_unwritten_edge fn v) (c,SUC r) (h,j)
Proof
  strip_tac >>
  mp_tac (Q.INST [`cursor` |-> `^mssa_code_cursor fn prefixes`]
    restore_unwritten_path_pullback) >> RULE_ASSUM_TAC BETA_RULE >>
  impl_tac >- (simp[] >> conj_tac
  >- (rpt strip_tac >> qpat_x_assum `!h out. _` (qspecl_then [`l`,`out`] mp_tac) >>
      simp[] >> strip_tac >> qexists_tac `old` >> simp[] >>
      `MEM old fn.fn_blocks /\ MEM out g.fn_blocks` by metis_tac[lookup_block_MEM] >>
      `bb_well_formed old /\ bb_well_formed out` by metis_tac[wf_function_def] >>
      drule_all (BETA_RULE mssa_sorted_block_slot_indices) >> strip_tac >>
      imp_res_tac LIST_REL_LENGTH >>
      simp[TAKE_LENGTH_ID,make_ssa_filter_count_mono] >>
      conj_tac
      >- (`?k. k < LENGTH old.bb_instructions /\ EL k old.bb_instructions = LAST old.bb_instructions`
            by metis_tac[bb_well_formed_def,LAST_MEM,MEM_EL] >>
          `is_terminator (EL k old.bb_instructions).inst_opcode` by
            metis_tac[REWRITE_RULE [bb_well_formed_def] (ASSUME ``bb_well_formed old``)] >>
          `~is_pseudo (EL k old.bb_instructions).inst_opcode` by metis_tac[terminal_is_ordinary] >>
          qpat_x_assum `!i. i < LENGTH old.bb_instructions /\ _ ==> _ < LENGTH out.bb_instructions /\ _`
            (qspec_then `k` mp_tac) >> simp[] >> strip_tac >>
          `EL (^mssa_slot (prefixes l) old.bb_instructions k) out.bb_instructions = LAST out.bb_instructions` by
            (irule bb_well_formed_terminator_last >> simp[EL_MEM] >> metis_tac[]) >>
          mp_tac (Q.INST [`old` |-> `old`,`out` |-> `out`] mssa_paired_terminal_targets) >>
          simp[] >> metis_tac[mem_fn_insts_intro,LAST_MEM,bb_well_formed_def]) >>
      rpt strip_tac >>
      `MEM (EL i old.bb_instructions) (fn_insts fn)` by metis_tac[mem_fn_insts_intro,EL_MEM] >>
      `^mssa_same_slot (EL i old.bb_instructions) dst` by metis_tac[] >>
      `^mssa_ordinary (EL i old.bb_instructions)` by fs[] >>
      qpat_x_assum `!i. i < LENGTH old.bb_instructions /\ _ ==> _ < LENGTH out.bb_instructions /\ _`
        (qspec_then `i` mp_tac) >> simp[] >> strip_tac >>
      `MEM (EL (^mssa_slot (prefixes l) old.bb_instructions i) out.bb_instructions) (fn_insts g)` by
        (irule mem_fn_insts_intro >> qexists_tac `out` >> simp[EL_MEM]) >>
      `EL (^mssa_slot (prefixes l) old.bb_instructions i) out.bb_instructions = dst` by
        (RULE_ASSUM_TAC BETA_RULE >> BETA_TAC >>
         match_mp_tac (Q.SPEC `g` fn_inst_ids_distinct_inj) >>
         metis_tac[REWRITE_RULE [wf_function_def] (ASSUME ``wf_function g``)]) >>
      RULE_ASSUM_TAC BETA_RULE >>
      simp[] >> mp_tac (Q.ISPECL [`old.bb_instructions`,`^mssa_ordinary`,`i:num`] filter_take_keep) >>
      simp[] >> metis_tac[]) >>
  conj_tac
  >- (`bb_well_formed close` by metis_tac[wf_function_def,lookup_block_MEM] >>
      `EL r close.bb_instructions <> LAST close.bb_instructions` by
        (strip_tac >> `is_terminator (LAST close.bb_instructions).inst_opcode` by fs[bb_well_formed_def] >>
         metis_tac[SIMP_CONV (srw_ss()) [is_terminator_def] ``is_terminator SETFMP``]) >>
      CCONTR_TAC >> `r = PRE (LENGTH close.bb_instructions)` by decide_tac >>
      `close.bb_instructions <> []` by fs[bb_well_formed_def] >>
      metis_tac[LAST_EL]) >>
  mp_tac (Q.ISPECL [`close.bb_instructions`,`^mssa_ordinary`,`r:num`] filter_take_keep) >>
  simp[is_pseudo_def]) >> simp[]
QED

Theorem restore_window_region_at_rank:
  (oa = oc <=> ta = tc) /\ (ob = oa <=> tb = ta) /\
  (ob = oc <=> tb = tc) /\ (MEM ob om <=> MEM tb tm) /\
  (ob = oa ==> (a < i <=> a' < j)) /\
  (ob = oc ==> (i <= r <=> j <= r')) ==>
  (^(nb ``^phi_region oa a om oc r ob i``) <=>
   ^(nb ``^phi_region ta a' tm tc r' tb j``))
Proof
  rw[] >> metis_tac[]
QED

Triviality restore_window_prefix_safe:
  !op. is_pseudo op \/ MEM op [ASSIGN; NOP] ==>
    ~MEM op [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
             INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; MEMTOP] /\
    ~MEM op [JMP; JNZ; DJMP]
Proof
  Cases >> simp[is_pseudo_def]
QED

Theorem restore_window_geometry_insert:
  ^(nb ``^phi_window fn oa a om oc r v``) /\
  MEM ta g.fn_blocks /\ MEM tc g.fn_blocks /\ EVERY (\b. MEM b g.fn_blocks) tm /\
  a' < LENGTH ta.bb_instructions /\ r' < LENGTH tc.bb_instructions /\
  (EL a' ta.bb_instructions).inst_opcode = DALLOCA /\
  (EL a' ta.bb_instructions).inst_outputs = [n] /\
  (EL r' tc.bb_instructions).inst_opcode = SETFMP /\
  (EL r' tc.bb_instructions).inst_operands = [Var n] /\
  ~MEM tc tm /\ ~MEM ta tm /\ (ta = tc ==> a' < r') /\
  (ta = tc <=> oa = oc) /\
  (ta <> tc ==> ~MEM (HD g.fn_blocks) (tc::tm)) /\
  tc.bb_label = oc.bb_label /\ MAP (\b. b.bb_label) tm = MAP (\b. b.bb_label) om /\
  (!b j. MEM b g.fn_blocks /\ j < LENGTH b.bb_instructions /\
       (b <> ta \/ j <> a') ==> ~MEM n (EL j b.bb_instructions).inst_outputs) /\
  (!b j w. MEM b g.fn_blocks /\ j < LENGTH b.bb_instructions /\
      (EL j b.bb_instructions).inst_opcode = PHI /\ w IN pointer_derived_vars g {n} ==>
      ~MEM (Var w) (EL j b.bb_instructions).inst_operands) /\
  (!b j. MEM b g.fn_blocks /\ j < LENGTH b.bb_instructions ==>
    ~MEM (EL j b.bb_instructions).inst_opcode
      [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
       INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; MEMTOP; JMP; JNZ; DJMP] \/
    ?d i. MEM d fn.fn_blocks /\ i < LENGTH d.bb_instructions /\
      (d = oc <=> b = tc) /\ (d = oc /\ i = r <=> b = tc /\ j = r') /\
      (^(nb ``^phi_region oa a om oc r d i``) <=> ^(nb ``^phi_region ta a' tm tc r' b j``)) /\
      if MEM (EL j b.bb_instructions).inst_opcode [JMP; JNZ; DJMP] then
        MEM (EL i d.bb_instructions).inst_opcode [JMP; JNZ; DJMP] /\
        !dst. MEM dst (extend_window_targets (EL j b.bb_instructions)) ==>
              MEM dst (extend_window_targets (EL i d.bb_instructions))
      else (EL i d.bb_instructions).inst_opcode = (EL j b.bb_instructions).inst_opcode) ==>
  ^(nb ``^phi_window g ta a' tm tc r' n``)
Proof
  strip_tac >>
  `!b j. ^(nb ``^phi_region ta a' tm tc r' b j``) ==>
    MEM b g.fn_blocks /\ (b <> ta \/ j <> a')` by
    (rpt gen_tac >> IF_CASES_TAC >> strip_tac >>
     fs[EVERY_MEM] >> metis_tac[numLib.DECIDE ``!i:num k. i < k ==> i <> k``]) >>
  asm_rewrite_tac[] >>
  conj_tac >- (
    rpt gen_tac >> strip_tac >>
    `MEM b g.fn_blocks` by metis_tac[] >>
    conj_tac >- metis_tac[] >>
    conj_tac >- (
      qpat_assum `!b j. MEM b g.fn_blocks /\ j < LENGTH b.bb_instructions ==> _`
        (qspecl_then [`b`,`j`] mp_tac) >>
      impl_tac >- simp[] >> disch_then (DISJ_CASES_THEN2 ASSUME_TAC strip_assume_tac)
      >- (pop_assum mp_tac >> simp[MEM]) >>
      Cases_on `MEM (EL j b.bb_instructions).inst_opcode [JMP; JNZ; DJMP]`
      >- (pop_assum mp_tac >> simp[MEM] >> strip_tac >> gvs[]) >>
      fs[] >>
      qpat_x_assum `!b j. _ ==> ~MEM v _ /\ _`
        (qspecl_then [`d`,`i`] mp_tac) >>
      impl_tac >- metis_tac[] >> metis_tac[]) >>
    metis_tac[]) >>
  conj_tac >- (
    rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
    `MEM b g.fn_blocks` by metis_tac[] >>
    qpat_assum `!b j. MEM b g.fn_blocks /\ j < LENGTH b.bb_instructions ==> _`
      (qspecl_then [`b`,`j`] mp_tac) >>
    impl_tac >- simp[] >> disch_then (DISJ_CASES_THEN2 ASSUME_TAC strip_assume_tac)
    >- (pop_assum mp_tac >> simp[MEM]) >>
    Cases_on `MEM (EL j b.bb_instructions).inst_opcode [JMP; JNZ; DJMP]`
    >> asm_rewrite_tac[] >>
    qpat_x_assum `if _ then _ else _` mp_tac >> asm_rewrite_tac[] >> strip_tac >>
    qpat_x_assum `!b j. _ ==> ~MEM _ [JMP; JNZ; DJMP]`
      (qspecl_then [`d`,`i`] mp_tac) >>
    impl_tac >- metis_tac[] >> metis_tac[]) >>
  strip_tac >> asm_simp_tac bool_ss [] >> rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `MEM (EL j b.bb_instructions).inst_opcode [JMP; JNZ; DJMP]` by simp[] >>
  qpat_assum `!b j. MEM b g.fn_blocks /\ j < LENGTH b.bb_instructions ==> _`
    (qspecl_then [`b`,`j`] mp_tac) >>
  impl_tac >- simp[] >> disch_then (DISJ_CASES_THEN2 ASSUME_TAC strip_assume_tac)
  >- (pop_assum mp_tac >> pop_assum mp_tac >> simp[MEM]) >>
  qpat_x_assum `if _ then _ else _` mp_tac >> asm_rewrite_tac[] >> strip_tac >>
  qpat_x_assum `oa <> oc ==> _` mp_tac >>
  impl_tac >- metis_tac[] >> strip_tac >>
  first_x_assum (qspecl_then [`d`,`i`,`lbl`] mp_tac) >>
  impl_tac >- metis_tac[] >> fs[] >> metis_tac[]
QED

Theorem restore_window_geometry:
  ^(nb ``^phi_window fn oa a om oc r v``) /\
  MEM ta g.fn_blocks /\ MEM tc g.fn_blocks /\ EVERY (\b. MEM b g.fn_blocks) tm /\
  a' < LENGTH ta.bb_instructions /\ r' < LENGTH tc.bb_instructions /\
  (EL a' ta.bb_instructions).inst_opcode = DALLOCA /\
  (EL a' ta.bb_instructions).inst_outputs = [n] /\
  (EL r' tc.bb_instructions).inst_opcode = SETFMP /\
  (EL r' tc.bb_instructions).inst_operands = [Var n] /\
  ~MEM tc tm /\ ~MEM ta tm /\ (ta = tc ==> a' < r') /\
  (ta = tc <=> oa = oc) /\
  (ta <> tc ==> ~MEM (HD g.fn_blocks) (tc::tm)) /\
  tc.bb_label = oc.bb_label /\ MAP (\b. b.bb_label) tm = MAP (\b. b.bb_label) om /\
  (!b j. MEM b g.fn_blocks /\ j < LENGTH b.bb_instructions /\
       (b <> ta \/ j <> a') ==> ~MEM n (EL j b.bb_instructions).inst_outputs) /\
  (!b j w. MEM b g.fn_blocks /\ j < LENGTH b.bb_instructions /\
      (EL j b.bb_instructions).inst_opcode = PHI /\ w IN pointer_derived_vars g {n} ==>
      ~MEM (Var w) (EL j b.bb_instructions).inst_operands) /\
  (!b j. MEM b g.fn_blocks /\ j < LENGTH b.bb_instructions ==>
    (is_pseudo (EL j b.bb_instructions).inst_opcode \/
     MEM (EL j b.bb_instructions).inst_opcode [ASSIGN; NOP]) \/
    ?d i. MEM d fn.fn_blocks /\ i < LENGTH d.bb_instructions /\
      (EL i d.bb_instructions).inst_opcode = (EL j b.bb_instructions).inst_opcode /\
      (d = oc <=> b = tc) /\ (d = oc /\ i = r <=> b = tc /\ j = r') /\
      (^(nb ``^phi_region oa a om oc r d i``) <=> ^(nb ``^phi_region ta a' tm tc r' b j``)) /\
      (MEM (EL j b.bb_instructions).inst_opcode [JMP; JNZ; DJMP] ==>
       extend_window_targets (EL i d.bb_instructions) = extend_window_targets (EL j b.bb_instructions))) ==>
  ^(nb ``^phi_window g ta a' tm tc r' n``)
Proof
  strip_tac >>
  match_mp_tac (BETA_RULE restore_window_geometry_insert) >>
  asm_rewrite_tac[] >> rpt gen_tac >> strip_tac >>
  qpat_assum `!b j. MEM b g.fn_blocks /\ j < LENGTH b.bb_instructions ==> _`
    (qspecl_then [`b`, `j`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> disch_then (DISJ_CASES_THEN2 ASSUME_TAC strip_assume_tac)
  >- (drule restore_window_prefix_safe >> simp[MEM]) >>
  disj2_tac >> qexistsl_tac [`d`, `i`] >> asm_rewrite_tac[] >>
  Cases_on `MEM (EL j b.bb_instructions).inst_opcode [JMP; JNZ; DJMP]` >> fs[]
QED


Theorem restore_filtered_rank_order:
  !xs (P:'a -> bool) i k. i < LENGTH xs /\ k < LENGTH xs /\ P (EL i xs) /\ P (EL k xs) ==>
  (LENGTH (FILTER P (TAKE i xs)) < LENGTH (FILTER P (TAKE k xs)) <=> i < k)
Proof
  rpt strip_tac >> eq_tac >- (
    CCONTR_TAC >> `k <= i` by decide_tac >>
    `LENGTH (FILTER P (TAKE k xs)) <= LENGTH (FILTER P (TAKE i xs))`
      by metis_tac[make_ssa_filter_count_mono] >> decide_tac) >>
  strip_tac >> irule mssa_filter_cut_order >> simp[]
QED

Triviality restore_aligned_blocks:
  wf_function fn /\ wf_function g /\ fn_labels g = fn_labels fn ==>
  g.fn_blocks = MAP (\b. THE (lookup_block b.bb_label g.fn_blocks)) fn.fn_blocks
Proof
  strip_tac >> simp[LIST_EQ_REWRITE, EL_MAP] >>
  `LENGTH g.fn_blocks = LENGTH fn.fn_blocks` by
    metis_tac[fn_labels_def,LENGTH_MAP] >>
  simp[] >> rpt strip_tac >>
  `(EL x g.fn_blocks).bb_label = (EL x fn.fn_blocks).bb_label` by
    (qpat_x_assum `fn_labels g = fn_labels fn` (mp_tac o Q.AP_TERM `EL x`) >>
     simp[fn_labels_def,EL_MAP]) >>
  simp[EL_MAP] >> metis_tac[wf_lookup_block,EL_MEM,optionTheory.THE_DEF]
QED

Triviality restore_slot_at:
  wf_function g /\ ^mssa_code_slots fn g prefixes /\
  lookup_block h g.fn_blocks = SOME b /\ j < LENGTH b.bb_instructions ==>
  (is_pseudo (EL j b.bb_instructions).inst_opcode \/
    MEM (EL j b.bb_instructions).inst_opcode [ASSIGN; NOP]) \/
  ?d i. lookup_block h fn.fn_blocks = SOME d /\ i < LENGTH d.bb_instructions /\
        ^mssa_ordinary (EL i d.bb_instructions) /\
        j = ^mssa_code_cursor fn prefixes h i /\
        ^mssa_same_slot (EL i d.bb_instructions) (EL j b.bb_instructions)
Proof
  strip_tac >> RULE_ASSUM_TAC BETA_RULE >> BETA_TAC >>
  qpat_x_assum `!h out. _` (qspecl_then [`h`,`b`] mp_tac) >>
  simp[] >> strip_tac >> Cases_on `j < LENGTH (prefixes h : instruction list)`
  >- (fs[EVERY_EL,EL_APPEND_EQN] >> metis_tac[]) >>
  drule_all (BETA_RULE mssa_sorted_block_slot_indices) >> strip_tac >>
  qpat_x_assum `!j. _ ==> ?i. _` (qspec_then `j` mp_tac) >>
  simp[]
QED

Triviality restore_slot_forward:
  ^mssa_code_slots fn g prefixes /\
  lookup_block h g.fn_blocks = SOME b /\ lookup_block h fn.fn_blocks = SOME d /\
  i < LENGTH d.bb_instructions /\ ^mssa_ordinary (EL i d.bb_instructions) ==>
  ^mssa_code_cursor fn prefixes h i < LENGTH b.bb_instructions /\
  ^mssa_same_slot (EL i d.bb_instructions)
    (EL (^mssa_code_cursor fn prefixes h i) b.bb_instructions)
Proof
  strip_tac >> RULE_ASSUM_TAC BETA_RULE >> BETA_TAC >>
  qpat_x_assum `!h out. _` (qspecl_then [`h`,`b`] mp_tac) >>
  simp[] >> strip_tac >>
  drule_all (BETA_RULE mssa_sorted_block_slot_indices) >>
  metis_tac[]
QED


Theorem restore_aligned_block_map:
  wf_function fn /\ wf_function g /\ fn_labels g = fn_labels fn /\
  B = (\b. THE (lookup_block b.bb_label g.fn_blocks)) ==>
  g.fn_blocks = MAP B fn.fn_blocks /\
  (!b. MEM b fn.fn_blocks ==> lookup_block b.bb_label g.fn_blocks = SOME (B b) /\
      (B b).bb_label = b.bb_label /\ MEM (B b) g.fn_blocks) /\
  (!b d. MEM b fn.fn_blocks /\ MEM d fn.fn_blocks ==> (B b = B d <=> b = d)) /\
  HD g.fn_blocks = B (HD fn.fn_blocks)
Proof
  strip_tac >> gvs[] >> drule_all restore_aligned_blocks >> strip_tac >>
  `!b. MEM b fn.fn_blocks ==> IS_SOME (lookup_block b.bb_label g.fn_blocks)` by
    (fs[fn_labels_def] >> drule lookup_block_labels_agree >> metis_tac[wf_lookup_block,optionTheory.IS_SOME_DEF]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- (rpt strip_tac >> res_tac >>
    Cases_on `lookup_block b.bb_label g.fn_blocks` >>
    fs[] >> metis_tac[lookup_block_label,lookup_block_MEM]) >>
  conj_tac >- (rpt strip_tac >> eq_tac >> simp[] >> strip_tac >>
    `b.bb_label = d.bb_label` by metis_tac[optionTheory.IS_SOME_EXISTS,optionTheory.THE_DEF,lookup_block_label] >>
    metis_tac[wf_lookup_block,optionTheory.SOME_11]) >>
  `fn.fn_blocks <> []` by fs[wf_function_def,fn_has_entry_def] >>
  qpat_x_assum `g.fn_blocks = MAP _ _` (mp_tac o Q.AP_TERM `HD`) >>
  Cases_on `fn.fn_blocks` >> fs[]
QED

Theorem mssa_aligned_restore_window:
  wf_function fn /\ wf_function g /\ ssa_form g /\ fn_labels g = fn_labels fn /\
  (!i. MEM i (fn_insts g) ==> mssa_inst_origin orig fn i) /\
  ^mssa_code_slots fn g prefixes /\ ^(nb ``^phi_window fn oa a om oc r v``) /\
  B = (\b. THE (lookup_block b.bb_label g.fn_blocks)) /\
  a' = (^mssa_code_cursor fn prefixes) (basic_block_bb_label oa) a /\
  r' = (^mssa_code_cursor fn prefixes) (basic_block_bb_label oc) r /\
  (EL a' (B oa).bb_instructions).inst_outputs = [n] /\
  (EL r' (B oc).bb_instructions).inst_operands = [Var n] /\
  (!i u. MEM i (fn_insts g) /\ i.inst_opcode = PHI /\
         u IN pointer_derived_vars g {n} ==> ~MEM (Var u) i.inst_operands) ==>
  ^(nb ``^phi_window g ((B:basic_block->basic_block) oa) a' (MAP B om) (B oc) r' n``)
Proof
  disch_then (fn th => assume_tac (CONJUNCT1 (funpow 6 CONJUNCT2 th)) >> strip_assume_tac th) >>
  RULE_ASSUM_TAC BETA_RULE >> drule_all restore_aligned_block_map >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `B = _` (K ALL_TAC) >> qpat_x_assum `g.fn_blocks = MAP B _` (K ALL_TAC) >>
  `lookup_block oa.bb_label fn.fn_blocks = SOME oa /\
   lookup_block oc.bb_label fn.fn_blocks = SOME oc` by metis_tac[wf_lookup_block] >>
  `^mssa_ordinary (EL a oa.bb_instructions) /\ ^mssa_ordinary (EL r oc.bb_instructions)`
    by simp[is_pseudo_def] >>
  `lookup_block oa.bb_label g.fn_blocks = SOME (B oa) /\
   lookup_block oc.bb_label g.fn_blocks = SOME (B oc)` by metis_tac[] >>
  mp_tac (Q.INST [`h` |-> `oa.bb_label`,`i` |-> `a`,`b` |-> `(B:basic_block->basic_block) oa`,`d` |-> `oa`]
    (BETA_RULE restore_slot_forward)) >> impl_tac >- simp[is_pseudo_def] >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) [ASSUME ``lookup_block oa.bb_label fn.fn_blocks = SOME oa``]) >>
  mp_tac (Q.INST [`h` |-> `oc.bb_label`,`i` |-> `r`,`b` |-> `(B:basic_block->basic_block) oc`,`d` |-> `oc`]
    (BETA_RULE restore_slot_forward)) >> impl_tac >- simp[is_pseudo_def] >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) [ASSUME ``lookup_block oc.bb_label fn.fn_blocks = SOME oc``]) >>
  mp_tac (Q.INST [`ta` |-> `(B:basic_block->basic_block) oa`,`tc` |-> `(B:basic_block->basic_block) oc`,`tm` |-> `MAP (B:basic_block->basic_block) om`]
    restore_window_geometry) >>
  impl_tac >- (
    conj_tac >- first_assum ACCEPT_TAC >>
    `MAP (\b. b.bb_label) (MAP B om) = MAP (\b. b.bb_label) om` by
      (simp[Once LIST_EQ_REWRITE,EL_MAP] >> fs[EVERY_EL] >> metis_tac[]) >>
    `~MEM (B oc) (MAP B om) /\ ~MEM (B oa) (MAP B om) /\
     EVERY (\b. MEM b g.fn_blocks) (MAP B om)` by
      (fs[MEM_MAP,EVERY_MEM,EVERY_MAP] >> metis_tac[]) >>
    `B oa = B oc <=> oa = oc` by metis_tac[] >>
    `oa <> oc ==> ~MEM (HD g.fn_blocks) (B oc::MAP B om)` by
      (`MEM (HD fn.fn_blocks) fn.fn_blocks` by (Cases_on `fn.fn_blocks` >> fs[wf_function_def,fn_has_entry_def]) >>
       fs[MEM_MAP,EVERY_MEM] >> metis_tac[]) >>
    fs[] >> rpt conj_tac
    >- (strip_tac >> gvs[] >>
        mp_tac (Q.ISPECL [`oa.bb_instructions`,`^mssa_ordinary`,`a:num`,`r:num`] restore_filtered_rank_order) >>
        simp[] >> metis_tac[])
    >- (rpt strip_tac >>
        `EL j b.bb_instructions = EL a' (B oa).bb_instructions` by
          (match_mp_tac (Q.SPECL [`g`,`EL j b.bb_instructions`,
             `EL a' (B oa).bb_instructions`,`n`] ssa_unique_output) >>
           simp[] >> metis_tac[EL_MEM,mem_fn_insts_intro]) >>
        fs[] >> metis_tac[fn_inst_ids_distinct_position_unique,wf_function_def])
    >- metis_tac[EL_MEM,mem_fn_insts_intro] >>
    rpt gen_tac >> strip_tac >>
    `lookup_block b.bb_label g.fn_blocks = SOME b` by metis_tac[wf_lookup_block] >>
    mp_tac (Q.INST [`h` |-> `b.bb_label`] (BETA_RULE restore_slot_at)) >>
    impl_tac >- simp[] >> disch_then (DISJ_CASES_THEN2 ASSUME_TAC strip_assume_tac)
    >- fs[] >>
    `MEM d fn.fn_blocks /\ B d = b` by metis_tac[lookup_block_MEM,lookup_block_label,optionTheory.SOME_11] >>
    DISJ2_TAC >> qexistsl_tac [`d`,`i`] >> simp[] >>
    `(d = oa <=> b = B oa) /\ (d = oc <=> b = B oc) /\ (MEM d om <=> MEM b (MAP B om))`
      by (fs[MEM_MAP,EVERY_MEM] >> metis_tac[]) >>
    `d = oa ==> (a < i <=> a' < j)` by
      (mp_tac (Q.ISPECL [`d.bb_instructions`,`^mssa_ordinary`,`a:num`,`i:num`]
         restore_filtered_rank_order) >> strip_tac >> strip_tac >> gvs[] >> metis_tac[]) >>
    `d = oc ==> (r < i <=> r' < j) /\ (i < r <=> j < r')` by
      (mp_tac (Q.ISPECL [`d.bb_instructions`,`^mssa_ordinary`,`r:num`,`i:num`]
         restore_filtered_rank_order) >>
       mp_tac (Q.ISPECL [`d.bb_instructions`,`^mssa_ordinary`,`i:num`,`r:num`]
         restore_filtered_rank_order) >> rpt strip_tac >> gvs[] >> metis_tac[]) >>
    rpt conj_tac
    >- (Cases_on `d = oc` >> fs[] >> decide_tac)
    >- (qpat_x_assum `d = oc ==> _` mp_tac >>
        Cases_on `d = oc` >> fs[] >> decide_tac)
    >- (mp_tac (Q.INST [`ob` |-> `d`,`tb` |-> `b`,
           `ta` |-> `(B:basic_block->basic_block) oa`,`tc` |-> `(B:basic_block->basic_block) oc`,
           `tm` |-> `MAP (B:basic_block->basic_block) om`] restore_window_region_at_rank) >>
        impl_tac >- (simp[] >> strip_tac >> `d = oc` by metis_tac[] >>
          qpat_x_assum `d = oc ==> _` (mp_tac o C MP (ASSUME ``(d:basic_block) = oc``)) >>
          simp[] >> decide_tac) >> Cases_on `oa = oc` >> fs[]) >>
    disch_tac >>
    `bb_well_formed d /\ bb_well_formed b` by metis_tac[wf_function_def] >>
    `is_terminator (EL i d.bb_instructions).inst_opcode /\
     is_terminator (EL j b.bb_instructions).inst_opcode` by (fs[is_terminator_def] >> metis_tac[]) >>
    `EL i d.bb_instructions = LAST d.bb_instructions /\
     EL j b.bb_instructions = LAST b.bb_instructions` by metis_tac[bb_well_formed_terminator_last, EL_MEM] >>
    `mssa_inst_origin orig fn (LAST b.bb_instructions)` by
      metis_tac[mem_fn_insts_intro,EL_MEM] >>
    mp_tac (Q.INST [`old` |-> `d`,`out` |-> `b`] (BETA_RULE mssa_paired_terminal_targets)) >>
    impl_tac >- metis_tac[] >>
    qpat_assum `lookup_block b.bb_label fn.fn_blocks = SOME d` (fn th =>
      qpat_x_assum `j = _` (SUBST_ALL_TAC o REWRITE_RULE [th,optionTheory.THE_DEF])) >>
    metis_tac[]) >>
  simp[]
QED

Theorem restore_interior_as_positions:
  MEM i (inl_restore_interior opening a mids closing r) <=>
  ?bb k. k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = i /\
    inl_restore_inside opening a mids closing r bb k
Proof
  `!xs n. MEM i (TAKE n xs) <=>
    ?k. k < LENGTH xs /\ EL k xs = i /\ k < n` by
    (gen_tac >> gen_tac >> simp[Once MEM_EL, LENGTH_TAKE_EQ] >>
     `!k. k < (if n <= LENGTH xs then n else LENGTH xs) <=> k < LENGTH xs /\ k < n` by
       (gen_tac >> IF_CASES_TAC >> decide_tac) >>
     metis_tac[EL_TAKE]) >>
  `!xs lo. MEM i (DROP lo xs) <=>
    ?k. k < LENGTH xs /\ EL k xs = i /\ lo <= k` by
    (simp[MEM_DROP] >> rpt gen_tac >> eq_tac >> rpt strip_tac
     >- (qexists_tac `m + lo` >> simp[]) >>
     qexists_tac `k - lo` >>
     `k - lo + lo = k` by decide_tac >> simp[]) >>
  Cases_on `opening = closing` >>
  simp[inl_restore_interior_def, inl_restore_inside_def, MEM_APPEND, MEM_FLAT,
       MEM_MAP, PULL_EXISTS] >>
  eq_tac >> rpt strip_tac
  >- (`k + SUC a < LENGTH closing.bb_instructions` by decide_tac >>
      qexists_tac `k + SUC a` >>
      fs[EL_DROP] >> decide_tac)
  >- (qexists_tac `k - SUC a` >>
      `k - SUC a + SUC a = k` by decide_tac >> simp[EL_DROP] >> decide_tac)
  >- (qexistsl_tac [`opening`, `k`] >> simp[] >> decide_tac)
  >- metis_tac[MEM_EL]
  >- metis_tac[]
  >- (disj1_tac >> disj1_tac >> qexists_tac `k` >> fs[])
  >- metis_tac[MEM_EL]
  >- metis_tac[]
QED

Theorem restore_interior_position:
  wf_function fn /\ MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
  EVERY (\b. MEM b fn.fn_blocks) mids /\
  MEM bb fn.fn_blocks /\ k < LENGTH bb.bb_instructions ==>
  (MEM (EL k bb.bb_instructions) (inl_restore_interior opening a mids closing r) <=>
   inl_restore_inside opening a mids closing r bb k)
Proof
  simp[restore_interior_as_positions] >> strip_tac >> eq_tac
  >- (rpt strip_tac >>
      `MEM bb' fn.fn_blocks` by
        (qpat_x_assum `inl_restore_inside _ _ _ _ _ _ _` mp_tac >>
         Cases_on `opening = closing` >> fs[inl_restore_inside_def, EVERY_MEM] >>
         metis_tac[]) >>
      metis_tac[fn_inst_ids_distinct_position_unique, wf_function_def]) >>
  metis_tac[]
QED

(* The two remaining transfers use the same source window, name history and cursors. *)
val mssa_window_pair = nb ``\fn g prefixes B oa a om oc r v ta a' tm tc r' n.
  wf_function fn /\ wf_function g /\ fn_inst_wf fn /\
  ^mssa_code_slots fn g prefixes /\
  (!b. MEM b fn.fn_blocks ==>
    lookup_block b.bb_label fn.fn_blocks = SOME b /\
    lookup_block b.bb_label g.fn_blocks = SOME (B b)) /\
  ta = B oa /\ tc = B oc /\ tm = MAP B om /\
  a' = ^mssa_code_cursor fn prefixes (basic_block_bb_label oa) a /\
  r' = ^mssa_code_cursor fn prefixes (basic_block_bb_label oc) r /\
  ^phi_window fn oa a om oc r v /\ ^phi_window g ta a' tm tc r' n``;

val mssa_window_names = nb ``\s fn renamed s' A H events eb enabled g tok v n.
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  g.fn_blocks = MAP make_ssa_order_block (simplify_current_phis_if enabled renamed) /\
  (!w. w IN pointer_derived_vars fn {v} ==>
       (?di. MEM di (fn_insts fn) /\ di.inst_opcode <> PHI /\ MEM w di.inst_outputs) /\
       LENGTH (FILTER (\i. MEM w i.inst_outputs) (fn_insts fn)) <= 1) /\ MEM (tok,v,n) H``;

val mssa_restore_confined_statement = nb ``
  !fn g prefixes B oa a om oc r v ta a' tm tc r' n s renamed s' A H events eb enabled tok.
  ^mssa_window_pair fn g prefixes B oa a om oc r v ta a' tm tc r' n /\
  ^mssa_window_names s fn renamed s' A H events eb enabled g tok v n /\
  inl_restore_confined fn oa a om oc r ==>
  inl_restore_confined g ta a' tm tc r'``;

val mssa_restore_redefined_statement = nb ``
  !fn g prefixes B oa a om oc r v ta a' tm tc r' n s renamed s' A H events eb enabled tok orig.
  ^mssa_window_pair fn g prefixes B oa a om oc r v ta a' tm tc r' n /\
  ^mssa_window_names s fn renamed s' A H events eb enabled g tok v n /\
  (!i. MEM i (fn_insts g) ==> mssa_inst_origin orig fn i) /\
  inl_restore_redefined_before_use fn oc r (pointer_derived_vars fn {v}) ==>
  inl_restore_redefined_before_use g tc r' (pointer_derived_vars g {n})``;

Theorem make_ssa_restore_assembly:
  ^mssa_restore_confined_statement /\ ^mssa_restore_redefined_statement ==>
  (^make_ssa_o2_restore_discipline_statement)
Proof
  disch_then (CONJUNCTS_THEN2 (markerLib.ASSUME_NAMED_TAC "confined") (markerLib.ASSUME_NAMED_TAC "redefined")) >>
  strip_tac >> PURE_REWRITE_TAC[EVERY_MEM] >> BETA_TAC >> rpt strip_tac >>
  rename1 `MEM g C'.ctx_functions` >>
  drule make_ssa_stage_functions >> strip_tac >>
  drule_all LIST_REL_MEM_IMP_R >> BETA_TAC >> strip_tac >>
  rename1 `make_ssa_current_fn s fn = (g,s')` >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\ first_block_no_phi fn /\
   make_ssa_precondition fn /\ ^(nb ``^o2_restore_discipline fn``)` by
    (fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >> metis_tac[]) >>
  `pre_fmp_syntax_ok fn` by
    (qpat_assum `EVERY (o2_fn_row_djmp_inv j) _` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     disch_then (qspec_then `fn` mp_tac) >>
     fs[o2_fn_row_djmp_inv_def,o2_fn_row_def] >> decide_tac) >>
  `MEM (EL r closing.bb_instructions) (fn_insts g)` by
    (irule mem_fn_insts_intro >> qexists_tac `closing` >> simp[EL_MEM]) >>
  drule_all make_ssa_current_fn_wf_function >> strip_tac >>
  drule_all mssa_origin >> strip_tac >>
  drule_all mssa_wf_ssa >> strip_tac >>
  `fn_labels g = fn_labels fn` by (drule make_ssa_current_fn_labels >> simp[fn_labels_def]) >>
  mp_tac (Q.INST [`j` |-> `EL r closing.bb_instructions`] mssa_restore_source_window_owner) >>
  impl_tac >- (ASM_REWRITE_TAC[] >>
    map_every qx_gen_tac [`b0`,`a`,`mids`,`bk`,`old_end`,`v`,`w`] >> strip_tac >>
    qpat_assum `!fn b0 a mids bk r v w. _`
      (qspecl_then [`fn`,`b0`,`a`,`mids`,`bk`,`old_end`,`v`,`w`] (mp_tac o BETA_RULE)) >> ASM_REWRITE_TAC[]) >>
  disch_then (Q.X_CHOOSE_THEN `oa` (Q.X_CHOOSE_THEN `a` (Q.X_CHOOSE_THEN `om`
    (Q.X_CHOOSE_THEN `oc` (Q.X_CHOOSE_THEN `old_end` (Q.X_CHOOSE_THEN `v` (Q.X_CHOOSE_THEN `n`
      (fn th => assume_tac (CONJUNCT1 (CONJUNCT2 th)) >> strip_assume_tac th)))))))) >>
  `all_reachable fn` by fs[make_ssa_precondition_def] >>
  drule_all mssa_code_slots_exists >> strip_tac >> RULE_ASSUM_TAC BETA_RULE >>
  qabbrev_tac `B = \b:basic_block. THE (lookup_block b.bb_label g.fn_blocks)` >>
  mp_tac restore_aligned_block_map >> impl_tac >- simp[Abbr `B`] >> strip_tac >>
  qpat_x_assum `g.fn_blocks = MAP B _` (K ALL_TAC) >>
  `!b. MEM b fn.fn_blocks ==> lookup_block b.bb_label fn.fn_blocks = SOME b /\
    lookup_block b.bb_label g.fn_blocks = SOME (B b)` by
    (rpt strip_tac >- simp[wf_lookup_block] >>
     qpat_assum `!b. MEM b fn.fn_blocks ==> _ /\ _ /\ _` drule >> simp[]) >>
  qpat_assum `!b. MEM b fn.fn_blocks ==> _ /\ _ /\ _`
    (fn th => MAP_EVERY (strip_assume_tac o MATCH_MP th)
      [ASSUME ``MEM oa fn.fn_blocks``, ASSUME ``MEM oc fn.fn_blocks``]) >>
  mp_tac (Q.INST [`h` |-> `oa.bb_label`, `i` |-> `a`, `d` |-> `oa`,
    `b` |-> `(B:basic_block->basic_block) oa`] (BETA_RULE restore_slot_forward)) >>
  impl_tac >- simp[wf_lookup_block,is_pseudo_def] >>
  strip_tac >>
  mp_tac (Q.INST [`h` |-> `oc.bb_label`, `i` |-> `old_end`, `d` |-> `oc`,
    `b` |-> `(B:basic_block->basic_block) oc`] (BETA_RULE restore_slot_forward)) >>
  impl_tac >- simp[wf_lookup_block,is_pseudo_def] >>
  strip_tac >>
  qabbrev_tac `^(nb ``a' = ^mssa_code_cursor fn prefixes (basic_block_bb_label oa) a``)` >>
  qabbrev_tac `^(nb ``r' = ^mssa_code_cursor fn prefixes (basic_block_bb_label oc) old_end``)` >>
  `closing = B oc /\ r = r'` by
    (mp_tac (Q.INST [`fn` |-> `g`, `bb` |-> `closing`, `cb` |-> `(B:basic_block->basic_block) oc`,
       `i` |-> `r`, `j` |-> `r'`] fn_inst_ids_distinct_position_unique) >>
     `fn_inst_ids_distinct g` by fs[wf_function_def] >>
     qpat_assum `(EL old_end oc.bb_instructions).inst_id = (EL r closing.bb_instructions).inst_id`
       (fn owner => qpat_assum `(EL old_end oc.bb_instructions).inst_id = (EL r' (B oc).bb_instructions).inst_id`
         (assume_tac o TRANS (SYM owner))) >> ASM_REWRITE_TAC[]) >>
  qpat_x_assum `closing = B oc` SUBST_ALL_TAC >> qpat_x_assum `r = r'` SUBST_ALL_TAC >>
  `(EL a' (B oa).bb_instructions).inst_outputs = [n]` by
    (mp_tac (Q.INST [`b0` |-> `oa`, `bk` |-> `oc`, `r` |-> `old_end`,
       `b0'` |-> `(B:basic_block->basic_block) oa`, `bk'` |-> `(B:basic_block->basic_block) oc`]
       (BETA_RULE mssa_restore_slot_endpoints)) >> simp[] >>
     qpat_assum `(EL a oa.bb_instructions).inst_opcode = (EL a' (B oa).bb_instructions).inst_opcode`
       (fn th => assume_tac (TRANS (SYM th) (ASSUME ``(EL a oa.bb_instructions).inst_opcode = DALLOCA``))) >>
     ASM_REWRITE_TAC[]) >>
  `ssa_form g` by fs[wf_ssa_def] >>
  mp_tac (Q.INST [`r` |-> `old_end`] (BETA_RULE mssa_aligned_restore_window)) >>
  impl_tac >- (RULE_ASSUM_TAC (PURE_REWRITE_RULE [markerTheory.Abbrev_def]) >>
    rpt (FIRST [first_assum ACCEPT_TAC, conj_tac])) >>
  disch_then assume_tac >>
  `!w. w IN pointer_derived_vars fn {v} ==>
       (?di. MEM di (fn_insts fn) /\ di.inst_opcode <> PHI /\ MEM w di.inst_outputs) /\
       LENGTH (FILTER (\i. MEM w i.inst_outputs) (fn_insts fn)) <= 1` by
    (gen_tac >> strip_tac >> qpat_assum `!fn b0 a mids bk r v w. _`
       (qspecl_then [`fn`,`oa`,`a`,`om`,`oc`,`old_end`,`v`,`w`] (mp_tac o BETA_RULE)) >>
     impl_tac >- rpt (FIRST [first_assum ACCEPT_TAC, conj_tac]) >> disch_then ACCEPT_TAC) >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qexistsl_tac [`B oa`,`a'`,`MAP B om`,`n`] >> conj_tac
  >- (qpat_assum `^(nb ``^phi_window g ((B:basic_block->basic_block) oa) a' (MAP B om) (B oc) r' n``)`
        (ACCEPT_TAC o BETA_RULE o PURE_REWRITE_RULE [EVERY_MEM])) >>
  conj_tac
  >- (markerLib.LABEL_X_ASSUM "confined" (qspecl_then [`fn`,`g`,`prefixes`,`B`,`oa`,`a`,`om`,`oc`,`old_end`,`v`,
        `B oa`,`a'`,`MAP B om`,`B oc`,`r'`,`n`,`s`,`renamed`,`s'`,`A`,`H`,`events`,`eb`,
        `blocks_have_leading_phi fn.fn_blocks`,`tok`] (mp_tac o BETA_RULE)) >>
      impl_tac >- rpt (FIRST [first_assum ACCEPT_TAC, conj_tac, REFL_TAC]) >> disch_then ACCEPT_TAC) >>
  markerLib.LABEL_X_ASSUM "redefined" (qspecl_then [`fn`,`g`,`prefixes`,`B`,`oa`,`a`,`om`,`oc`,`old_end`,`v`,
    `B oa`,`a'`,`MAP B om`,`B oc`,`r'`,`n`,`s`,`renamed`,`s'`,`A`,`H`,`events`,`eb`,
    `blocks_have_leading_phi fn.fn_blocks`,`tok`,`orig`] (mp_tac o BETA_RULE)) >>
  impl_tac >- rpt (FIRST [first_assum ACCEPT_TAC, conj_tac, REFL_TAC]) >> disch_then ACCEPT_TAC
QED
Theorem restore_inside_at_rank:
  (oa = oc <=> ta = tc) /\ (ob = oa <=> tb = ta) /\
  (ob = oc <=> tb = tc) /\ (MEM ob om <=> MEM tb tm) /\
  (ob = oa ==> (a < i <=> a' < j)) /\
  (ob = oc ==> (i < r <=> j < r')) ==>
  (inl_restore_inside oa a om oc r ob i <=> inl_restore_inside ta a' tm tc r' tb j)
Proof
  rw[inl_restore_inside_def] >> metis_tac[]
QED

Theorem mssa_restore_read_position:
  ^mssa_window_pair fn g prefixes B oa a om oc r v ta a' tm tc r' n /\
  ^mssa_window_names s fn renamed s' A H events eb enabled g tok v n /\
  MEM bb g.fn_blocks /\ k < LENGTH bb.bb_instructions /\
  w IN pointer_derived_vars g {n} /\ MEM (Var w) (EL k bb.bb_instructions).inst_operands ==>
  ?ob i u t. MEM ob fn.fn_blocks /\ i < LENGTH ob.bb_instructions /\
    MEM (Var u) (EL i ob.bb_instructions).inst_operands /\
    u IN pointer_derived_vars fn {v} /\ MEM (t,u,w) H /\
    ^mssa_ordinary (EL i ob.bb_instructions) /\ bb = B ob /\
    k = ^mssa_code_cursor fn prefixes (basic_block_bb_label ob) i
Proof
  BETA_TAC >> strip_tac >>
  qabbrev_tac `reader = EL k bb.bb_instructions` >>
  `MEM reader (fn_insts g)` by (irule mem_fn_insts_intro >> qexists_tac `bb` >> simp[Abbr `reader`,EL_MEM]) >>
  mp_tac (Q.INST [`root` |-> `v`, `root'` |-> `n`] mssa_ordered_derived_no_phi) >>
  impl_tac >- ASM_REWRITE_TAC[] >> strip_tac >>
  qpat_x_assum `!n. n IN pointer_derived_vars g {n'} ==> _` (qspec_then `w` mp_tac) >>
  ASM_REWRITE_TAC[] >> strip_tac >> rename1 `MEM (time,u,w) H` >>
  mp_tac (Q.INST [`root` |-> `v`, `v` |-> `u`, `n` |-> `w`, `j` |-> `reader`, `t` |-> `time`]
    (BETA_RULE mssa_derived_read_slot)) >> impl_tac >- ASM_REWRITE_TAC[] >> strip_tac >>
  qpat_x_assum `MEM src (fn_insts fn)` (strip_assume_tac o REWRITE_RULE [fn_insts_def,MEM_fn_insts_blocks_iff]) >>
  rename1 `MEM src ob.bb_instructions` >>
  qpat_x_assum `MEM src ob.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `src = EL i ob.bb_instructions` >>
  `inst_wf src` by metis_tac[fn_inst_wf_def,EL_MEM] >>
  `reader.inst_opcode <> PHI` by (strip_tac >>
    qpat_assum `!j n. MEM j (fn_insts g) /\ _ ==> _` (qspecl_then [`reader`,`w`] mp_tac) >> simp[]) >>
  `~is_pseudo src.inst_opcode` by
    (`src.inst_opcode <> PHI` by metis_tac[] >>
     ASM_REWRITE_TAC[is_pseudo_param_or_phi,is_param_opcode_iff] >> strip_tac >>
     `?idx. src.inst_operands = [Lit idx]` by
       (qpat_x_assum `inst_wf src` mp_tac >> simp[inst_wf_def] >>
        POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >> fs[]) >>
  qpat_assum `!b. MEM b fn.fn_blocks ==> _ /\ _`
    (strip_assume_tac o C MATCH_MP (ASSUME ``MEM ob fn.fn_blocks``)) >>
  mp_tac (Q.INST [`h` |-> `ob.bb_label`, `d` |-> `ob`, `b` |-> `(B:basic_block->basic_block) ob`]
    (BETA_RULE restore_slot_forward)) >> impl_tac >-
      (qpat_assum `src = EL i ob.bb_instructions`
         (fn th => assume_tac (SUBS [th] (ASSUME ``~is_pseudo src.inst_opcode``))) >>
       rpt (FIRST [first_assum ACCEPT_TAC, conj_tac])) >>
  strip_tac >> qpat_x_assum `src = EL i ob.bb_instructions` SUBST_ALL_TAC >>
  qexistsl_tac [`ob`,`i`,`u`,`time`] >> simp[] >>
  `MEM (B ob) g.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `fn_inst_ids_distinct g` by fs[wf_function_def] >>
  mp_tac (Q.INST [`fn` |-> `g`, `cb` |-> `(B:basic_block->basic_block) ob`, `i` |-> `k`,
    `j` |-> `^(nb ``^mssa_code_cursor fn prefixes (basic_block_bb_label ob) i``)`]
    fn_inst_ids_distinct_position_unique) >>
  impl_tac >- fs[Abbr `reader`] >> simp[]
QED


Theorem restore_confined_reader_position:
  wf_function fn /\ MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
  EVERY (\b. MEM b fn.fn_blocks) mids /\ r < LENGTH closing.bb_instructions /\
  inl_restore_confined fn opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [v] /\
  MEM bb fn.fn_blocks /\ k < LENGTH bb.bb_instructions /\
  x IN pointer_derived_vars fn {v} /\ MEM (Var x) (EL k bb.bb_instructions).inst_operands ==>
  (bb = closing /\ k = r) \/ inl_restore_inside opening a mids closing r bb k
Proof
  strip_tac >>
  `MEM (EL k bb.bb_instructions) (fn_insts fn)` by
    (irule mem_fn_insts_intro >> qexists_tac `bb` >> simp[EL_MEM]) >>
  qpat_x_assum `inl_restore_confined fn opening a mids closing r`
    (strip_assume_tac o REWRITE_RULE [inl_restore_confined_def]) >>
  qpat_x_assum `!i w. _ ==> _` (qspecl_then [`EL k bb.bb_instructions`,`x`] mp_tac) >>
  gvs[] >> strip_tac >- (DISJ1_TAC >>
    metis_tac[fn_inst_ids_distinct_position_unique,wf_function_def]) >>
  DISJ2_TAC >> metis_tac[restore_interior_position]
QED

Theorem restore_lookup_map_inj:
  (!b. MEM b fn.fn_blocks ==> lookup_block b.bb_label fn.fn_blocks = SOME b /\
    lookup_block b.bb_label g.fn_blocks = SOME (B b)) /\
  MEM b fn.fn_blocks /\ MEM d fn.fn_blocks ==>
  (B b = B d <=> b = d)
Proof
  strip_tac >> eq_tac >> simp[] >> strip_tac >>
  qpat_x_assum `!b. MEM b fn.fn_blocks ==> _` (fn th =>
    MAP_EVERY (strip_assume_tac o MATCH_MP th)
      [ASSUME ``MEM b fn.fn_blocks``, ASSUME ``MEM d fn.fn_blocks``]) >>
  `b.bb_label = d.bb_label` by metis_tac[lookup_block_label] >>
  metis_tac[optionTheory.SOME_11]
QED

(* The two order facts of position_alignment over a block map B: a source
   position and its paired position lie on the same side of the window's ends.
   STATED, NOT PROVED. *)
Theorem partition_alignment_restore_interior:
  wf_function fn /\ partition_alignment rewrite inserted c moved dropped D fn g /\
  (!b. MEM b fn.fn_blocks ==> lookup_block b.bb_label g.fn_blocks = SOME (B b)) /\
  MEM oa fn.fn_blocks /\ MEM oc fn.fn_blocks /\ EVERY (\b. MEM b fn.fn_blocks) om /\
  a < LENGTH oa.bb_instructions /\ r < LENGTH oc.bb_instructions /\
  (!k. ~prefix_crossed moved oa.bb_label oa a k /\
       ~prefix_crossed moved oa.bb_label oa k a) /\
  (!k. ~prefix_crossed moved oc.bb_label oc r k /\
       ~prefix_crossed moved oc.bb_label oc k r) /\
  ~dropped oa.bb_label a /\ ~dropped oc.bb_label r /\
  MEM d fn.fn_blocks /\ i < LENGTH d.bb_instructions /\ ~dropped d.bb_label i ==>
  (d = oa <=> B d = B oa) /\ (d = oc <=> B d = B oc) /\
  (MEM d om <=> ?y. B d = B y /\ MEM y om) /\
  (d = oa ==> (a < i <=> c oa.bb_label a < c d.bb_label i)) /\
  (d = oc ==> (i < r <=> c d.bb_label i < c oc.bb_label r))
Proof
  strip_tac >>
  `!b e. MEM b fn.fn_blocks /\ MEM e fn.fn_blocks ==> (B b = B e <=> b = e)` by
    metis_tac[lookup_block_label, wf_lookup_block, optionTheory.SOME_11] >>
  `!p q. p < LENGTH d.bb_instructions /\ q < LENGTH d.bb_instructions /\
      ~dropped d.bb_label p /\ ~dropped d.bb_label q /\
      ~prefix_crossed moved d.bb_label d p q /\ ~prefix_crossed moved d.bb_label d q p ==>
      (p < q <=> c d.bb_label p < c d.bb_label q)` by
    (qpat_assum `partition_alignment _ _ _ _ _ _ _ _`
       (qspecl_then [`d.bb_label`,`d`,`B d`] mp_tac o REWRITE_RULE [partition_alignment_def]) >>
     impl_tac >- metis_tac[wf_lookup_block] >> strip_tac >>
     rpt gen_tac >> strip_tac >> eq_tac >> strip_tac >- metis_tac[] >>
     Cases_on `p = q` >> fs[] >> metis_tac[arithmeticTheory.LESS_CASES, arithmeticTheory.LESS_OR_EQ, arithmeticTheory.LESS_ANTISYM]) >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem position_alignment_restore_interior:
  wf_function fn /\ position_alignment rewrite inserted c D fn g /\
  (!b. MEM b fn.fn_blocks ==> lookup_block b.bb_label g.fn_blocks = SOME (B b)) /\
  MEM oa fn.fn_blocks /\ MEM oc fn.fn_blocks /\ EVERY (\b. MEM b fn.fn_blocks) om /\
  a < LENGTH oa.bb_instructions /\ r < LENGTH oc.bb_instructions /\
  MEM d fn.fn_blocks /\ i < LENGTH d.bb_instructions ==>
  (d = oa <=> B d = B oa) /\ (d = oc <=> B d = B oc) /\
  (MEM d om <=> ?y. B d = B y /\ MEM y om) /\
  (d = oa ==> (a < i <=> c oa.bb_label a < c d.bb_label i)) /\
  (d = oc ==> (i < r <=> c d.bb_label i < c oc.bb_label r))
Proof
  rewrite_tac[position_alignment_partition] >> strip_tac >>
  mp_tac (Q.INST [`moved` |-> `\l i. F`, `dropped` |-> `\l i. F`] partition_alignment_restore_interior) >>
  simp[prefix_crossed_def] >> metis_tac[arithmeticTheory.LESS_OR_EQ,arithmeticTheory.LESS_EQ]
QED

(* The block and window premises of restore_unwritten_path_pullback, with the
   pairing as the cursor.  The pairing at a block's end and at its last
   instruction, and the two things the rewrite keeps, are hypotheses:
   position_alignment does not give them.  STATED, NOT PROVED. *)
Theorem partition_alignment_path_premises_targets:
  wf_function fn /\ fn_labels g = fn_labels fn /\
  partition_alignment rewrite inserted cursor moved dropped D fn g /\
  (!l b t. lookup_block l fn.fn_blocks = SOME b /\ lookup_block l g.fn_blocks = SOME t ==>
     cursor l (LENGTH b.bb_instructions) = LENGTH t.bb_instructions /\
     cursor l (LENGTH b.bb_instructions - 1) = LENGTH t.bb_instructions - 1 /\
     ~dropped l (LENGTH b.bb_instructions - 1) /\
     (!i k. i < k /\ k < LENGTH b.bb_instructions /\
            (dropped l i \/ dropped l k) /\ ~prefix_crossed moved l b i k ==>
            cursor l i <= cursor l k /\
            (~dropped l i ==> cursor l i < cursor l k)) /\
     (!i. i < LENGTH b.bb_instructions /\ dropped l i ==>
          ~MEM v (EL i b.bb_instructions).inst_outputs)) /\
  (!i j. rewrite D i j ==> j.inst_outputs = i.inst_outputs) /\
  (!i j. rewrite D i j /\ is_terminator i.inst_opcode ==> T1 i j) /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  (EL r closing.bb_instructions).inst_opcode = SETFMP /\
  ~dropped closing.bb_label r /\
  r' = cursor closing.bb_label r ==>
  (!l out. lookup_block l g.fn_blocks = SOME out ==>
    ?old. lookup_block l fn.fn_blocks = SOME old /\
      cursor l (LENGTH old.bb_instructions) = LENGTH out.bb_instructions /\
      T1 (LAST old.bb_instructions) (LAST out.bb_instructions) /\
      (!i k. i < k /\ k <= LENGTH old.bb_instructions /\
             ~dropped l i /\ ~prefix_crossed moved l old i k ==>
             cursor l i < cursor l k) /\
      (!i. i < LENGTH old.bb_instructions /\ MEM v (EL i old.bb_instructions).inst_outputs ==>
           MEM v (EL (cursor l i) out.bb_instructions).inst_outputs)) /\
  (!old. lookup_block closing.bb_label fn.fn_blocks = SOME old ==>
    SUC r < LENGTH old.bb_instructions /\ cursor closing.bb_label r = r' /\
    !i. i <= LENGTH old.bb_instructions ==> (r < i <=> r' < cursor closing.bb_label i))
Proof
  strip_tac >>
  `!l. IS_SOME (lookup_block l g.fn_blocks) <=> IS_SOME (lookup_block l fn.fn_blocks)` by
    metis_tac[fn_labels_def, lookup_block_labels_agree] >>
  conj_tac
  >- (rpt strip_tac >> `?old. lookup_block l fn.fn_blocks = SOME old` by metis_tac[optionTheory.IS_SOME_EXISTS] >>
      pop_assum strip_assume_tac >> qexists_tac `old` >>
      `cursor l (LENGTH old.bb_instructions) = LENGTH out.bb_instructions /\
       cursor l (LENGTH old.bb_instructions - 1) = LENGTH out.bb_instructions - 1` by metis_tac[] >>
      qpat_assum `partition_alignment _ _ _ _ _ _ _ _`
        (qspecl_then [`l`,`old`,`out`] mp_tac o REWRITE_RULE [partition_alignment_def]) >>
      impl_tac >- ASM_REWRITE_TAC[] >> strip_tac >>
      `!i k. i < k /\ k <= LENGTH old.bb_instructions /\ ~dropped l i /\
             ~prefix_crossed moved l old i k ==> cursor l i < cursor l k` by
        (rpt strip_tac >> Cases_on `k = LENGTH old.bb_instructions`
         >- metis_tac[arithmeticTheory.LESS_OR_EQ] >>
         `k < LENGTH old.bb_instructions` by decide_tac >>
         Cases_on `dropped l k` >> metis_tac[]) >>
      ASM_REWRITE_TAC[] >> conj_tac
      >- (`old.bb_instructions <> [] /\ is_terminator (LAST old.bb_instructions).inst_opcode` by
            metis_tac[lookup_block_MEM, wf_function_def, EVERY_MEM, bb_well_formed_def] >>
          `LENGTH old.bb_instructions - 1 < LENGTH old.bb_instructions` by
            (qpat_assum `old.bb_instructions <> []` mp_tac >> PURE_REWRITE_TAC[GSYM LENGTH_NIL] >> decide_tac) >>
          `~dropped l (LENGTH old.bb_instructions - 1)` by metis_tac[] >>
          qpat_assum `!i. i < LENGTH old.bb_instructions /\ ~dropped l i ==> _`
            (qspec_then `LENGTH old.bb_instructions - 1` mp_tac) >>
          impl_tac >- simp[] >> strip_tac >>
          metis_tac[LENGTH_NIL, prim_recTheory.NOT_LESS_0, LAST_EL, arithmeticTheory.PRE_SUB1]) >>
      rpt strip_tac >> metis_tac[]) >>
  rpt strip_tac >> `old = closing` by metis_tac[wf_lookup_block, optionTheory.SOME_11] >>
  qpat_x_assum `old = closing` SUBST_ALL_TAC >>
  `SUC r < LENGTH closing.bb_instructions` by
    (CCONTR_TAC >> `r = PRE (LENGTH closing.bb_instructions)` by decide_tac >>
     `bb_well_formed closing` by metis_tac[wf_function_def, EVERY_MEM] >>
     metis_tac[bb_well_formed_def, LAST_EL, SIMP_CONV (srw_ss()) [is_terminator_def] ``is_terminator SETFMP``]) >>
  `?t. lookup_block closing.bb_label g.fn_blocks = SOME t` by metis_tac[optionTheory.IS_SOME_EXISTS] >>
  pop_assum strip_assume_tac >>
  qpat_assum `partition_alignment _ _ _ _ _ _ _ _`
    (qspecl_then [`closing.bb_label`,`closing`,`t`] mp_tac o REWRITE_RULE [partition_alignment_def]) >>
  impl_tac >- metis_tac[lookup_block_label, lookup_block_MEM] >>
  qpat_x_assum `!l b t. _` (qspecl_then [`closing.bb_label`,`closing`,`t`] mp_tac) >>
  impl_tac >- metis_tac[wf_lookup_block] >> strip_tac >>
  simp[] >> rpt strip_tac >> Cases_on `i = LENGTH closing.bb_instructions`
  >- (gvs[] >> metis_tac[arithmeticTheory.LESS_TRANS,prim_recTheory.LESS_SUC_REFL]) >>
  `i < LENGTH closing.bb_instructions` by decide_tac >>
  `!k. ~prefix_crossed moved closing.bb_label closing r k /\
       ~prefix_crossed moved closing.bb_label closing k r` by
    simp[prefix_crossed_def,is_pseudo_def] >>
  Cases_on `i = r` >> gvs[] >>
  qpat_x_assum `!i j. i < j /\ _ /\ ~dropped _ _ /\ _ ==> _`
    (fn th => map_every (fn p => assume_tac (Q.SPECL p th)) [[`i`,`r`],[`r`,`i`]]) >>
  qpat_x_assum `!i k. i < k /\ _ /\ (_ \/ _) /\ _ ==> _`
    (fn th => map_every (fn p => assume_tac (Q.SPECL p th)) [[`i`,`r`],[`r`,`i`]]) >>
  `r < LENGTH closing.bb_instructions` by decide_tac >>
  Cases_on `dropped closing.bb_label i` >> Cases_on `r < i` >> Cases_on `i < r` >>
  gvs[prefix_crossed_def,is_pseudo_def] >> decide_tac
QED

Theorem position_alignment_path_premises_targets:
  wf_function fn /\ fn_labels g = fn_labels fn /\
  position_alignment rewrite inserted cursor D fn g /\
  (!l b t. lookup_block l fn.fn_blocks = SOME b /\ lookup_block l g.fn_blocks = SOME t ==>
     cursor l (LENGTH b.bb_instructions) = LENGTH t.bb_instructions /\
     cursor l (LENGTH b.bb_instructions - 1) = LENGTH t.bb_instructions - 1) /\
  (!i j. rewrite D i j ==> j.inst_outputs = i.inst_outputs) /\
  (!i j. rewrite D i j /\ is_terminator i.inst_opcode ==> T1 i j) /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  (EL r closing.bb_instructions).inst_opcode = SETFMP /\
  r' = cursor closing.bb_label r ==>
  (!l out. lookup_block l g.fn_blocks = SOME out ==>
    ?old. lookup_block l fn.fn_blocks = SOME old /\
      cursor l (LENGTH old.bb_instructions) = LENGTH out.bb_instructions /\
      T1 (LAST old.bb_instructions) (LAST out.bb_instructions) /\
      (!i k. i <= k /\ k <= LENGTH old.bb_instructions ==> cursor l i <= cursor l k) /\
      (!i. i < LENGTH old.bb_instructions /\ MEM v (EL i old.bb_instructions).inst_outputs ==>
           cursor l i < cursor l (SUC i) /\ MEM v (EL (cursor l i) out.bb_instructions).inst_outputs)) /\
  (!old. lookup_block closing.bb_label fn.fn_blocks = SOME old ==>
    SUC r < LENGTH old.bb_instructions /\ cursor closing.bb_label r = r' /\
    SUC r' <= cursor closing.bb_label (SUC r))
Proof
  rewrite_tac[position_alignment_partition] >> strip_tac >>
  mp_tac (Q.INST [`moved` |-> `\l i. F`, `dropped` |-> `\l i. F`] partition_alignment_path_premises_targets) >>
  simp[prefix_crossed_def] >> strip_tac >> conj_tac
  >- (rpt strip_tac >> first_x_assum (qspecl_then [`l`,`out`] mp_tac) >>
      simp[] >> strip_tac >> qexists_tac `old` >> simp[] >>
      metis_tac[arithmeticTheory.LESS_OR_EQ,prim_recTheory.LESS_SUC_REFL,arithmeticTheory.LESS_EQ]) >>
  rpt strip_tac >> res_tac >> fs[] >>
  metis_tac[arithmeticTheory.LESS_EQ,prim_recTheory.LESS_SUC_REFL,arithmeticTheory.LESS_IMP_LESS_OR_EQ]
QED

(* position_alignment_path_premises_targets along partition_alignment where
   nothing is moved: the premises of restore_unwritten_path_pullback_targets,
   the pairing as its cursor.  STATED, NOT PROVED. *)
Theorem partition_alignment_path_premises_unmoved:
  wf_function fn /\ fn_labels g = fn_labels fn /\
  partition_alignment rewrite inserted cursor (\l i. F) dropped D fn g /\
  (!l b t. lookup_block l fn.fn_blocks = SOME b /\ lookup_block l g.fn_blocks = SOME t ==>
     cursor l (LENGTH b.bb_instructions) = LENGTH t.bb_instructions /\
     cursor l (LENGTH b.bb_instructions - 1) = LENGTH t.bb_instructions - 1 /\
     ~dropped l (LENGTH b.bb_instructions - 1) /\
     !i k. i < k /\ k < LENGTH b.bb_instructions /\ (dropped l i \/ dropped l k) ==>
           cursor l i <= cursor l k /\
           (~dropped l i ==> cursor l i < cursor l k)) /\
  (!l b i. lookup_block l fn.fn_blocks = SOME b /\ i < LENGTH b.bb_instructions /\
           dropped l i ==>
           ~MEM v (EL i b.bb_instructions).inst_outputs) /\
  (!i j. rewrite D i j ==> j.inst_outputs = i.inst_outputs) /\
  (!i j. rewrite D i j /\ is_terminator i.inst_opcode ==> T1 i j) /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  (EL r closing.bb_instructions).inst_opcode = SETFMP /\
  ~dropped closing.bb_label r /\
  r' = cursor closing.bb_label r ==>
  (!l out. lookup_block l g.fn_blocks = SOME out ==>
    ?old. lookup_block l fn.fn_blocks = SOME old /\
      cursor l (LENGTH old.bb_instructions) = LENGTH out.bb_instructions /\
      T1 (LAST old.bb_instructions) (LAST out.bb_instructions) /\
      (!i k. i <= k /\ k <= LENGTH old.bb_instructions ==> cursor l i <= cursor l k) /\
      (!i. i < LENGTH old.bb_instructions /\ MEM v (EL i old.bb_instructions).inst_outputs ==>
           cursor l i < cursor l (SUC i) /\ MEM v (EL (cursor l i) out.bb_instructions).inst_outputs)) /\
  (!old. lookup_block closing.bb_label fn.fn_blocks = SOME old ==>
    SUC r < LENGTH old.bb_instructions /\ cursor closing.bb_label r = r' /\
    SUC r' <= cursor closing.bb_label (SUC r))
Proof
  strip_tac >>
  `!l. IS_SOME (lookup_block l g.fn_blocks) <=> IS_SOME (lookup_block l fn.fn_blocks)` by
    metis_tac[fn_labels_def, lookup_block_labels_agree] >>
  `!l old out. lookup_block l fn.fn_blocks = SOME old /\ lookup_block l g.fn_blocks = SOME out ==>
     (!i k. i < k /\ k < LENGTH old.bb_instructions ==>
            cursor l i <= cursor l k /\ (~dropped l i ==> cursor l i < cursor l k)) /\
     (!i. i < LENGTH old.bb_instructions /\ ~dropped l i ==>
          cursor l i < LENGTH out.bb_instructions /\
          rewrite D (EL i old.bb_instructions) (EL (cursor l i) out.bb_instructions))` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `partition_alignment _ _ _ _ _ _ _ _`
       (qspecl_then [`l`, `old`, `out`] mp_tac o REWRITE_RULE [partition_alignment_def]) >>
     simp[prefix_crossed_def] >> strip_tac >>
     rpt gen_tac >> strip_tac >>
     Cases_on `dropped l i \/ dropped l k` >> metis_tac[arithmeticTheory.LESS_IMP_LESS_OR_EQ]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `?old. lookup_block l fn.fn_blocks = SOME old` by metis_tac[optionTheory.IS_SOME_EXISTS] >>
      pop_assum strip_assume_tac >> qexists_tac `old` >>
      qpat_assum `!l old out. _ ==> (!i k. _) /\ _`
        (qspecl_then [`l`, `old`, `out`] mp_tac) >>
      impl_tac >- asm_rewrite_tac[] >> strip_tac >>
      `old.bb_instructions <> [] /\ is_terminator (LAST old.bb_instructions).inst_opcode` by
        metis_tac[lookup_block_MEM, wf_function_def, EVERY_MEM, bb_well_formed_def] >>
      `LENGTH old.bb_instructions - 1 < LENGTH old.bb_instructions` by
        (qpat_assum `old.bb_instructions <> []` mp_tac >> PURE_REWRITE_TAC[GSYM LENGTH_NIL] >> decide_tac) >>
      `cursor l (LENGTH old.bb_instructions) = LENGTH out.bb_instructions /\
       cursor l (LENGTH old.bb_instructions - 1) = LENGTH out.bb_instructions - 1 /\
       ~dropped l (LENGTH old.bb_instructions - 1)` by metis_tac[] >>
      `rewrite D (LAST old.bb_instructions) (LAST out.bb_instructions) /\
       LENGTH out.bb_instructions - 1 < LENGTH out.bb_instructions` by
        (`cursor l (LENGTH old.bb_instructions - 1) < LENGTH out.bb_instructions /\
          rewrite D (EL (LENGTH old.bb_instructions - 1) old.bb_instructions)
                    (EL (cursor l (LENGTH old.bb_instructions - 1)) out.bb_instructions)` by metis_tac[] >>
         `out.bb_instructions <> []` by (strip_tac >> fs[]) >>
         fs[LAST_EL, arithmeticTheory.PRE_SUB1] >> metis_tac[]) >>
      `!i. i < LENGTH old.bb_instructions ==> cursor l i < LENGTH out.bb_instructions` by
        (rpt strip_tac >>
         reverse (Cases_on `i = LENGTH old.bb_instructions - 1`) >> fs[] >>
         `i < LENGTH old.bb_instructions - 1` by decide_tac >>
         `cursor l i <= cursor l (LENGTH old.bb_instructions - 1)` by
           (qpat_assum `!i k. i < k /\ _ ==> cursor l i <= cursor l k /\ _`
              (qspecl_then [`i`, `LENGTH old.bb_instructions - 1`] mp_tac) >> simp[]) >>
         fs[] >> decide_tac) >>
      asm_rewrite_tac[] >> rpt conj_tac
      >- metis_tac[]
      >- (rpt strip_tac >> Cases_on `i = k` >> simp[] >>
          Cases_on `k = LENGTH old.bb_instructions` >> fs[] >>
          metis_tac[arithmeticTheory.LESS_OR_EQ]) >>
      rpt gen_tac >> strip_tac >>
      `~dropped l i` by metis_tac[] >>
      conj_tac >- (Cases_on `SUC i = LENGTH old.bb_instructions` >> fs[] >>
                   metis_tac[arithmeticTheory.LESS_OR_EQ, prim_recTheory.LESS_SUC_REFL]) >>
      metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  `old = closing` by metis_tac[wf_lookup_block, optionTheory.SOME_11] >>
  qpat_x_assum `old = closing` SUBST_ALL_TAC >>
  `SUC r < LENGTH closing.bb_instructions` by
    (CCONTR_TAC >> `r = PRE (LENGTH closing.bb_instructions)` by decide_tac >>
     `bb_well_formed closing` by metis_tac[wf_function_def, EVERY_MEM] >>
     metis_tac[bb_well_formed_def,LAST_EL,REWRITE_CONV [is_terminator_def] ``is_terminator SETFMP``]) >>
  `?out. lookup_block closing.bb_label g.fn_blocks = SOME out` by
    metis_tac[optionTheory.IS_SOME_EXISTS] >>
  pop_assum strip_assume_tac >> asm_rewrite_tac[] >>
  qpat_assum `!l old out. _ ==> (!i k. _) /\ _`
    (qspecl_then [`closing.bb_label`, `closing`, `out`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `cursor closing.bb_label r < cursor closing.bb_label (SUC r)` by
    metis_tac[prim_recTheory.LESS_SUC_REFL] >>
  fs[] >> decide_tac
QED

(* ===== Restore carries for a pass that inserts instructions ===== *)

(* No kept source position of the block b, labelled l, is paired with a result
   position from k up to the one paired with i: an inserted run before i. *)
val inserted_run = ``\cursor dropped (l:string) (b:basic_block) k i.
  !m n. k <= m /\ m < cursor l i /\ n < LENGTH b.bb_instructions /\ ~dropped l n ==>
        cursor l n <> m``;

(* A name of D that an inserted instruction reads is read in the source by the
   instruction paired with the next kept position of its block. *)
val inserted_reader = nb ``\cursor dropped D fn g.
  !l b t k w.
    lookup_block l fn.fn_blocks = SOME b /\ lookup_block l g.fn_blocks = SOME t /\
    k < LENGTH t.bb_instructions /\
    (!n. n < LENGTH b.bb_instructions /\ ~dropped l n ==> cursor l n <> k) /\
    w IN D /\ MEM (Var w) (EL k t.bb_instructions).inst_operands ==>
    ?i. i < LENGTH b.bb_instructions /\ ~dropped l i /\ k < cursor l i /\
        ^inserted_run cursor dropped l b k i /\
        MEM (Var w) (EL i b.bb_instructions).inst_operands``;

(* Along an inserted run no name of D is written, up to the kept position the
   run stands before.  By inl_restore_unwritten_interval_path.
   STATED, NOT PROVED. *)
Theorem restore_inserted_path:
  wf_function g /\
  partition_alignment rewrite inserted cursor moved dropped D fn g /\
  (!i w. inserted D i /\ w IN D ==> ~MEM w i.inst_outputs) /\
  lookup_block l fn.fn_blocks = SOME b /\ lookup_block l g.fn_blocks = SOME t /\
  i < LENGTH b.bb_instructions /\ ~dropped l i /\ k <= cursor l i /\
  ^(nb ``^inserted_run cursor dropped l b k i``) /\ w IN D ==>
  RTC (inl_restore_unwritten_edge g w) (l,k) (l,cursor l i)
Proof
  strip_tac >>
  qpat_assum `partition_alignment _ _ _ _ _ _ _ _`
    (qspecl_then [`l`, `b`, `t`] mp_tac o REWRITE_RULE [partition_alignment_def]) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  irule inl_restore_unwritten_interval_path >>
  qexists_tac `t` >> asm_rewrite_tac[] >>
  `cursor l i < LENGTH t.bb_instructions` by metis_tac[] >>
  `bb_well_formed t` by metis_tac[wf_function_def, EVERY_MEM, lookup_block_MEM] >>
  simp[inl_restore_unwritten_interval_def] >>
  rpt strip_tac >> rename1 `k <= m` >>
  `inserted D (EL m t.bb_instructions)` by metis_tac[arithmeticTheory.LESS_TRANS] >>
  metis_tac[]
QED

(* An inserted run before the closing position, or before a kept position inside
   the window, is inside: the opening position is a kept one, so it is not in
   the run.  By inl_restore_inside_by_label.  STATED, NOT PROVED. *)
Theorem restore_inserted_inside:
  wf_function g /\ MEM ta g.fn_blocks /\ MEM tc g.fn_blocks /\
  EVERY (\b. MEM b g.fn_blocks) tm /\ MEM t g.fn_blocks /\
  (ta = tc ==> a' < r') /\
  (t = ta ==> ?n. n < LENGTH b.bb_instructions /\ ~dropped t.bb_label n /\
                  a' = cursor t.bb_label n) /\
  k < cursor t.bb_label i /\
  ^(nb ``^inserted_run cursor dropped t.bb_label b k i``) /\
  (t = tc /\ cursor t.bb_label i = r' \/
   inl_restore_inside ta a' tm tc r' t (cursor t.bb_label i)) ==>
  inl_restore_inside ta a' tm tc r' t k
Proof
  strip_tac >>
  `!x y. MEM x g.fn_blocks /\ MEM y g.fn_blocks ==> (x.bb_label = y.bb_label <=> x = y)`
    by metis_tac[wf_lookup_block, optionTheory.SOME_11] >>
  `ALL_DISTINCT (fn_labels g)` by fs[wf_function_def] >>
  `!q. inl_restore_inside ta a' tm tc r' t q <=>
        if ta = tc then t = ta /\ a' < q /\ q < r'
        else (t = ta /\ a' < q) \/ MEM t tm \/ (t = tc /\ q < r')` by
    (gen_tac >>
     mp_tac (Q.INST [`fn` |-> `g`, `opening` |-> `ta`, `j` |-> `a'`,
       `mids` |-> `tm`, `closing` |-> `tc`, `r` |-> `r'`, `bb` |-> `t`,
       `k` |-> `q`] inl_restore_inside_by_label) >>
     asm_rewrite_tac[] >>
     `(t.bb_label IN set (MAP (\b. b.bb_label) tm)) <=> MEM t tm` by
       (fs[EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
     metis_tac[]) >>
  `t = ta /\ a' < cursor t.bb_label i ==> a' < k` by
    (strip_tac >> CCONTR_TAC >>
     `k <= a'` by decide_tac >>
     qpat_x_assum `t = ta ==> ?n. _` drule >> strip_tac >>
     metis_tac[]) >>
  Cases_on `ta = tc` >> fs[] >> rpt strip_tac >>
  metis_tac[arithmeticTheory.LESS_TRANS]
QED

(* Confinement for a pass that inserts instructions, drops some and moves none.
   Suppliers: the pass's alignment text for the pairing, its two reader
   conditions and the kept ends; restore_window_geometry_insert for the result's
   window; partition_alignment_pointer_subset for the last hypothesis.
   STATED, NOT PROVED. *)
Theorem restore_confined_insert:
  wf_function fn /\ wf_function g /\ ^(nb ``^phi_window fn oa a om oc r v``) /\
  ^(nb ``^phi_window g ((B:basic_block -> basic_block) oa) a' (MAP B om) (B oc) r' v``) /\
  inl_restore_confined fn oa a om oc r /\
  fn_labels g = fn_labels fn /\ B = (\b. THE (lookup_block b.bb_label g.fn_blocks)) /\
  partition_alignment rewrite inserted cursor (\l i. F) dropped
    (pointer_derived_vars fn {v}) fn g /\
  a' = cursor oa.bb_label a /\ r' = cursor oc.bb_label r /\
  ~dropped oa.bb_label a /\ ~dropped oc.bb_label r /\
  (!i j w. rewrite (pointer_derived_vars fn {v}) i j /\
           w IN pointer_derived_vars fn {v} /\ MEM (Var w) j.inst_operands ==>
           MEM (Var w) i.inst_operands) /\
  ^(nb ``^inserted_reader cursor dropped (pointer_derived_vars fn {v}) fn g``) /\
  pointer_derived_vars g {v} SUBSET pointer_derived_vars fn {v} ==>
  inl_restore_confined g (B oa) a' (MAP B om) (B oc) r'
Proof
  strip_tac >>
  drule_all restore_aligned_block_map >> strip_tac >>
  qpat_x_assum `B = _` kall_tac >>
  qpat_x_assum `inl_restore_confined fn _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_restore_confined_at_positions]) >>
  qpat_assum `(EL a oa.bb_instructions).inst_outputs = [v]`
    (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th, listTheory.CONS_11])) >>
  PURE_REWRITE_TAC[inl_restore_confined_at_positions] >>
  qexists_tac `v` >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >> rename1 `k < LENGTH t.bb_instructions` >>
  rename1 `w IN pointer_derived_vars g {v}` >>
  `w IN pointer_derived_vars fn {v}` by metis_tac[SUBSET_DEF] >>
  `?b. MEM b fn.fn_blocks /\ t = B b` by metis_tac[MEM_MAP] >>
  pop_assum strip_assume_tac >>
  qpat_x_assum `t = B b` SUBST_ALL_TAC >>
  `lookup_block b.bb_label fn.fn_blocks = SOME b /\
   lookup_block b.bb_label g.fn_blocks = SOME (B b) /\
   (B b).bb_label = b.bb_label` by metis_tac[wf_lookup_block] >>
  qpat_assum `partition_alignment _ _ _ _ _ _ _ _`
    (qspecl_then [`b.bb_label`, `b`, `B b`] mp_tac o REWRITE_RULE [partition_alignment_def]) >>
  impl_tac >- asm_rewrite_tac[] >> BETA_TAC >> strip_tac >>
  SUBGOAL_THEN
    ``?i. i < LENGTH b.bb_instructions /\ ~dropped b.bb_label i /\
       MEM (Var w) (EL i b.bb_instructions).inst_operands /\
       (k = cursor b.bb_label i \/
        k < cursor b.bb_label i /\ ^(nb ``^inserted_run cursor dropped b.bb_label b k i``))``
    (Q.X_CHOOSE_THEN `i` (MAP_EVERY assume_tac o CONJUNCTS))
  >- (Cases_on `?n. n < LENGTH b.bb_instructions /\ ~dropped b.bb_label n /\
                   cursor b.bb_label n = k`
     >- (pop_assum strip_assume_tac >> qexists_tac `n` >> metis_tac[]) >>
     qpat_assum `!l b t k w. _ ==> ?i. _`
       (qspecl_then [`b.bb_label`, `b`, `B b`, `k`, `w`] mp_tac) >>
     impl_tac >- metis_tac[] >> metis_tac[]) >>
  `cursor b.bb_label i < LENGTH (B b).bb_instructions` by metis_tac[] >>
  `inl_restore_inside oa a om oc r b i <=>
   inl_restore_inside (B oa) a' (MAP B om) (B oc) r' (B b) (cursor b.bb_label i)` by
    (mp_tac (Q.INST [`c` |-> `cursor`, `D` |-> `pointer_derived_vars fn {v}`,
       `moved` |-> `\l i. F`, `d` |-> `b`] partition_alignment_restore_interior) >>
     asm_rewrite_tac[prefix_crossed_def] >> strip_tac >>
     irule restore_inside_at_rank >>
     PURE_REWRITE_TAC[MEM_MAP] >> metis_tac[]) >>
  SUBGOAL_THEN ``b = oc /\ (i:num) = r \/
   inl_restore_inside ((B:basic_block -> basic_block) oa) a' (MAP B om) (B oc) r' (B b) (cursor b.bb_label i)`` assume_tac
  >- (qpat_assum `!b k w. _ ==> EL k _ = EL r _ \/ _`
       (qspecl_then [`b`, `i`, `w`] mp_tac) >>
     impl_tac >- metis_tac[] >>
     `MEM (EL i b.bb_instructions) (inl_restore_interior oa a om oc r) <=>
      inl_restore_inside oa a om oc r b i` by metis_tac[restore_interior_position] >>
     disch_then (DISJ_CASES_THEN ASSUME_TAC)
     >- (disj1_tac >>
         match_mp_tac (Q.INST [`bb` |-> `b`, `cb` |-> `oc`, `j` |-> `r`]
           fn_inst_ids_distinct_position_unique) >>
         fs[wf_function_def]) >>
     metis_tac[]) >>
  Cases_on `k = cursor b.bb_label i /\ b = oc /\ i = r`
  >- (disj1_tac >> fs[]) >>
  disj2_tac >>
  `MEM (EL k (B b).bb_instructions) (inl_restore_interior (B oa) a' (MAP B om) (B oc) r') <=>
   inl_restore_inside (B oa) a' (MAP B om) (B oc) r' (B b) k` by
    metis_tac[restore_interior_position] >>
  qpat_assum `_ <=> inl_restore_inside (B oa) a' (MAP B om) (B oc) r' (B b) k`
    (fn th => REWRITE_TAC [th]) >>
  Cases_on `k = cursor b.bb_label i` >- metis_tac[] >>
  match_mp_tac (Q.INST [`ta` |-> `B oa`, `tc` |-> `B oc`, `tm` |-> `MAP B om`,
    `t` |-> `B b`] restore_inserted_inside) >>
  asm_rewrite_tac[] >>
  conj_tac
  >- (strip_tac >> qexists_tac `a` >> metis_tac[]) >>
  metis_tac[]
QED

(* Redefinition before use for the same passes.  The end facts and the clause on
   dropped positions are the ones partition_alignment_path_premises_unmoved asks
   of its cursor.  The other suppliers are restore_confined_insert's.
   STATED, NOT PROVED. *)
Theorem restore_redefined_insert:
  wf_function fn /\ wf_function g /\ fn_labels g = fn_labels fn /\
  B = (\b. THE (lookup_block b.bb_label g.fn_blocks)) /\
  partition_alignment rewrite inserted cursor (\l i. F) dropped
    (pointer_derived_vars fn {v}) fn g /\
  (!l b t. lookup_block l fn.fn_blocks = SOME b /\ lookup_block l g.fn_blocks = SOME t ==>
     cursor l (LENGTH b.bb_instructions) = LENGTH t.bb_instructions /\
     cursor l (LENGTH b.bb_instructions - 1) = LENGTH t.bb_instructions - 1 /\
     ~dropped l (LENGTH b.bb_instructions - 1) /\
     !i k. i < k /\ k < LENGTH b.bb_instructions /\ (dropped l i \/ dropped l k) ==>
           cursor l i <= cursor l k /\
           (~dropped l i ==> cursor l i < cursor l k)) /\
  (!l b i w. lookup_block l fn.fn_blocks = SOME b /\ i < LENGTH b.bb_instructions /\
             dropped l i /\ w IN pointer_derived_vars fn {v} ==>
             ~MEM w (EL i b.bb_instructions).inst_outputs) /\
  (!i j. rewrite (pointer_derived_vars fn {v}) i j ==> j.inst_outputs = i.inst_outputs) /\
  (!i j dst. rewrite (pointer_derived_vars fn {v}) i j /\ is_terminator i.inst_opcode /\
             MEM dst (extend_window_targets j) ==> MEM dst (extend_window_targets i)) /\
  (!i j w. rewrite (pointer_derived_vars fn {v}) i j /\
           w IN pointer_derived_vars fn {v} /\ MEM (Var w) j.inst_operands ==>
           MEM (Var w) i.inst_operands) /\
  (!i w. inserted (pointer_derived_vars fn {v}) i /\ w IN pointer_derived_vars fn {v} ==>
         ~MEM w i.inst_outputs) /\
  ^(nb ``^inserted_reader cursor dropped (pointer_derived_vars fn {v}) fn g``) /\
  MEM oc fn.fn_blocks /\ r < LENGTH oc.bb_instructions /\
  (EL r oc.bb_instructions).inst_opcode = SETFMP /\
  r' = cursor oc.bb_label r /\ ~dropped oc.bb_label r /\
  inl_restore_redefined_before_use fn oc r (pointer_derived_vars fn {v}) /\
  pointer_derived_vars g {v} SUBSET pointer_derived_vars fn {v} ==>
  inl_restore_redefined_before_use g (B oc) r' (pointer_derived_vars g {v})
Proof
  strip_tac >>
  drule_all restore_aligned_block_map >> strip_tac >>
  qpat_x_assum `B = _` kall_tac >>
  qpat_x_assum `inl_restore_redefined_before_use fn _ _ _`
    (assume_tac o REWRITE_RULE [inl_restore_redefined_before_use_at_positions]) >>
  PURE_REWRITE_TAC[inl_restore_redefined_before_use_at_positions] >>
  rpt gen_tac >> strip_tac >> rename1 `lookup_block l g.fn_blocks = SOME t` >>
  rename1 `w IN pointer_derived_vars g {v}` >>
  strip_tac >>
  `w IN pointer_derived_vars fn {v}` by metis_tac[SUBSET_DEF] >>
  `?b. lookup_block l fn.fn_blocks = SOME b` by
    metis_tac[fn_labels_def, lookup_block_labels_agree, optionTheory.IS_SOME_EXISTS] >>
  pop_assum strip_assume_tac >>
  qpat_assum `partition_alignment _ _ _ _ _ _ _ _`
    (qspecl_then [`l`, `b`, `t`] mp_tac o REWRITE_RULE [partition_alignment_def]) >>
  impl_tac >- asm_rewrite_tac[] >> BETA_TAC >> strip_tac >>
  `?i. i < LENGTH b.bb_instructions /\ ~dropped l i /\
       MEM (Var w) (EL i b.bb_instructions).inst_operands /\
       k <= cursor l i /\ ^(nb ``^inserted_run cursor dropped l b k i``)` by
    (Cases_on `?n. n < LENGTH b.bb_instructions /\ ~dropped l n /\ cursor l n = k`
     >- (pop_assum strip_assume_tac >> qexists_tac `n` >>
         asm_rewrite_tac[arithmeticTheory.LESS_EQ_REFL] >> conj_tac >- metis_tac[] >>
         rpt gen_tac >> strip_tac >> decide_tac) >>
     qpat_assum `!l b t k w. _ ==> ?i. _`
       (qspecl_then [`l`, `b`, `t`, `k`, `w`] mp_tac) >>
     impl_tac >- metis_tac[] >> metis_tac[arithmeticTheory.LESS_IMP_LESS_OR_EQ]) >>
  pop_assum strip_assume_tac >>
  `RTC (inl_restore_unwritten_edge g w) (l,k) (l,cursor l i)`
    by (match_mp_tac (Q.INST [`D` |-> `pointer_derived_vars fn {v}`,
          `moved` |-> `\l i. F`] restore_inserted_path) >> asm_rewrite_tac[]) >>
  `RTC (inl_restore_unwritten_edge g w) (oc.bb_label,SUC r') (l,cursor l i)` by
    (`(B oc).bb_label = oc.bb_label` by metis_tac[] >>
     metis_tac[RTC_TRANSITIVE, transitive_def]) >>
  mp_tac (BETA_RULE (Q.INST [
    `T1` |-> `\i j. !dst. MEM dst (extend_window_targets j) ==>
                                MEM dst (extend_window_targets i)`,
    `D` |-> `pointer_derived_vars fn {v}`, `closing` |-> `oc`, `v` |-> `w`]
    partition_alignment_path_premises_unmoved)) >>
  impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >> strip_tac >>
  `cursor l i < LENGTH t.bb_instructions` by metis_tac[] >>
  `RTC (inl_restore_unwritten_edge fn w) (oc.bb_label,SUC r) (l,i)` by
    (match_mp_tac (Q.INST [`j'` |-> `cursor l i`, `j` |-> `i`,
       `h` |-> `l`, `source` |-> `b`, `target` |-> `t`, `c` |-> `oc.bb_label`,
       `n` |-> `w`, `v` |-> `w`] restore_unwritten_path_pullback_targets) >>
     asm_rewrite_tac[]) >>
  metis_tac[]
QED

Theorem position_alignment_path_premises:
  wf_function fn /\ fn_labels g = fn_labels fn /\
  position_alignment rewrite inserted cursor D fn g /\
  (!l b t. lookup_block l fn.fn_blocks = SOME b /\ lookup_block l g.fn_blocks = SOME t ==>
     cursor l (LENGTH b.bb_instructions) = LENGTH t.bb_instructions /\
     cursor l (LENGTH b.bb_instructions - 1) = LENGTH t.bb_instructions - 1) /\
  (!i j. rewrite D i j ==> j.inst_outputs = i.inst_outputs) /\
  (!i j. rewrite D i j /\ is_terminator i.inst_opcode ==>
     extend_window_targets i = extend_window_targets j) /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  (EL r closing.bb_instructions).inst_opcode = SETFMP /\
  r' = cursor closing.bb_label r ==>
  (!l out. lookup_block l g.fn_blocks = SOME out ==>
    ?old. lookup_block l fn.fn_blocks = SOME old /\
      cursor l (LENGTH old.bb_instructions) = LENGTH out.bb_instructions /\
      extend_window_targets (LAST old.bb_instructions) =
        extend_window_targets (LAST out.bb_instructions) /\
      (!i k. i <= k /\ k <= LENGTH old.bb_instructions ==> cursor l i <= cursor l k) /\
      (!i. i < LENGTH old.bb_instructions /\ MEM v (EL i old.bb_instructions).inst_outputs ==>
           cursor l i < cursor l (SUC i) /\ MEM v (EL (cursor l i) out.bb_instructions).inst_outputs)) /\
  (!old. lookup_block closing.bb_label fn.fn_blocks = SOME old ==>
    SUC r < LENGTH old.bb_instructions /\ cursor closing.bb_label r = r' /\
    SUC r' <= cursor closing.bb_label (SUC r))
Proof
  mp_tac (Q.INST [`T1` |-> `\i j. extend_window_targets i = extend_window_targets j`]
    position_alignment_path_premises_targets) >>
  BETA_TAC >> DISCH_THEN ACCEPT_TAC
QED

Theorem mssa_restore_confined:
  ^mssa_restore_confined_statement
Proof
  rpt gen_tac >> disch_then (fn th => assume_tac (CONJUNCT1 th) >>
    assume_tac (CONJUNCT1 (CONJUNCT2 th)) >> strip_assume_tac th) >>
  PURE_REWRITE_TAC[inl_restore_confined_def] >> qexists_tac `n` >>
  conj_tac >- first_assum ACCEPT_TAC >> rpt strip_tac >> rename1 `MEM (Var w) i.inst_operands` >>
  qpat_x_assum `MEM i (fn_insts g)` (strip_assume_tac o REWRITE_RULE [fn_insts_def,MEM_fn_insts_blocks_iff]) >>
  rename1 `MEM i bb.bb_instructions` >>
  qpat_x_assum `MEM i bb.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `i = EL k bb.bb_instructions` >> qpat_x_assum `i = EL k bb.bb_instructions` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`w` |-> `w`] (BETA_RULE mssa_restore_read_position)) >>
  impl_tac >- rpt (FIRST [first_assum ACCEPT_TAC, conj_tac]) >> strip_tac >>
  rename1 `MEM (Var u) (EL j ob.bb_instructions).inst_operands` >>
  mp_tac (Q.INST [`opening` |-> `oa`, `closing` |-> `oc`, `mids` |-> `om`, `bb` |-> `ob`,
    `k` |-> `j`, `x` |-> `u`] restore_confined_reader_position) >>
  impl_tac >- rpt (FIRST [first_assum ACCEPT_TAC, conj_tac]) >>
  disch_then (DISJ_CASES_THEN2 strip_assume_tac assume_tac) >- ASM_REWRITE_TAC[] >>
  `!b. MEM b fn.fn_blocks ==> lookup_block b.bb_label fn.fn_blocks = SOME b` by simp[wf_lookup_block] >>
  `!b p q. MEM b fn.fn_blocks /\ p < LENGTH b.bb_instructions /\ q < LENGTH b.bb_instructions /\
       ~is_pseudo (EL p b.bb_instructions).inst_opcode /\ ~is_pseudo (EL q b.bb_instructions).inst_opcode ==>
       (^(nb ``^mssa_code_cursor fn prefixes (basic_block_bb_label b) p <
               ^mssa_code_cursor fn prefixes (basic_block_bb_label b) q``) <=> p < q)` by
    (rpt strip_tac >> simp[] >> irule restore_filtered_rank_order >> simp[]) >>
  `inl_restore_inside ta a' tm tc r' bb k` by
    (mp_tac (Q.INST [`i` |-> `j`, `j` |-> `k`, `tb` |-> `bb`]
       (INST_TYPE [alpha |-> ``:basic_block``, beta |-> ``:basic_block``] restore_inside_at_rank)) >>
     impl_tac >- (
       `!b d. MEM b fn.fn_blocks /\ MEM d fn.fn_blocks ==> (B b = B d <=> b = d)`
         by (rpt strip_tac >> irule restore_lookup_map_inj >> qexistsl_tac [`fn`,`g`] >> simp[]) >>
       ASM_SIMP_TAC (srw_ss()) [] >> rpt conj_tac
       >- (qpat_assum `EVERY _ om` (strip_assume_tac o REWRITE_RULE [EVERY_MEM]) >>
           simp[MEM_MAP] >> metis_tac[]) >>
       disch_then SUBST_ALL_TAC
       >- (qpat_x_assum `!b p q. _ ==> (_ < _ <=> p < q)` (qspecl_then [`oa`,`a`,`j`] mp_tac) >> simp[is_pseudo_def,EQ_SYM_EQ]) >>
       qpat_x_assum `!b p q. _ ==> (_ < _ <=> p < q)` (qspecl_then [`oc`,`j`,`r`] mp_tac) >> simp[is_pseudo_def,EQ_SYM_EQ]) >>
     ASM_REWRITE_TAC[]) >>
  DISJ2_TAC >> mp_tac (Q.INST [`fn` |-> `g`, `opening` |-> `ta`, `a` |-> `a'`, `mids` |-> `tm`,
    `closing` |-> `tc`, `r` |-> `r'`] restore_interior_position) >>
  impl_tac >- rpt (FIRST [first_assum ACCEPT_TAC, conj_tac]) >> ASM_REWRITE_TAC[]
QED

Theorem mssa_restore_redefined:
  ^mssa_restore_redefined_statement
Proof
  rpt gen_tac >> disch_then (fn th => assume_tac (CONJUNCT1 th) >>
    assume_tac (CONJUNCT1 (CONJUNCT2 th)) >> strip_assume_tac th) >>
  PURE_REWRITE_TAC[inl_restore_redefined_before_use_def] >> rpt strip_tac >>
  rename1 `RTC (inl_restore_unwritten_edge g w) (tc.bb_label,SUC r') (lbl,k)` >>
  qpat_x_assum `get_instruction bb k = SOME inst`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [get_instruction_def,AllCaseEqs()]) >>
  qpat_x_assum `EL k bb.bb_instructions = inst` (SUBST_ALL_TAC o SYM) >>
  `MEM bb g.fn_blocks` by metis_tac[lookup_block_MEM] >>
  mp_tac (BETA_RULE mssa_restore_read_position) >>
  impl_tac >- rpt (FIRST [first_assum ACCEPT_TAC, conj_tac]) >> strip_tac >>
  rename1 `MEM (Var u) (EL j ob.bb_instructions).inst_operands` >>
  mp_tac (Q.INST [`h` |-> `oa.bb_label`, `i` |-> `a`, `b` |-> `ta`, `d` |-> `oa`]
    (BETA_RULE restore_slot_forward)) >>
  impl_tac >- simp[wf_lookup_block,is_pseudo_def] >>
  qpat_assum `^(nb ``a' = ^mssa_code_cursor fn prefixes (basic_block_bb_label oa) a``)`
    (fn th => disch_then (strip_assume_tac o ONCE_REWRITE_RULE [SYM th])) >>
  `MEM (EL a oa.bb_instructions) (fn_insts fn) /\ MEM (EL a' ta.bb_instructions) (fn_insts g)`
    by metis_tac[EL_MEM,mem_fn_insts_intro] >>
  mp_tac (Q.INST [`root` |-> `v`, `root'` |-> `n`, `v` |-> `u`, `n` |-> `w`,
    `alloc` |-> `EL a oa.bb_instructions`, `alloc'` |-> `EL a' ta.bb_instructions`]
      (BETA_RULE mssa_derived_writer_slot)) >>
  impl_tac >- rpt (FIRST [first_assum ACCEPT_TAC, conj_tac]) >> strip_tac >>
  `tc.bb_label = oc.bb_label /\ lbl = ob.bb_label` by metis_tac[lookup_block_label] >>
  mp_tac (Q.INST [`c` |-> `oc.bb_label`, `close` |-> `oc`, `h` |-> `ob.bb_label`,
    `source` |-> `ob`, `target` |-> `bb`, `j'` |-> `k`, `n` |-> `w`, `v` |-> `u`]
      (BETA_RULE mssa_restore_unwritten_path)) >>
  impl_tac >- (qpat_x_assum `RTC (inl_restore_unwritten_edge g w) _ _` mp_tac >>
    simp[wf_lookup_block]) >> strip_tac >>
  qpat_x_assum `inl_restore_redefined_before_use fn oc r _`
    (qspecl_then [`u`,`ob.bb_label`,`j`,`ob`,`EL j ob.bb_instructions`] mp_tac o
      REWRITE_RULE [inl_restore_redefined_before_use_def]) >>
  simp[get_instruction_def,wf_lookup_block]
QED

Theorem make_ssa_o2_restore_discipline:
  ^make_ssa_o2_restore_discipline_statement
Proof
  MATCH_ACCEPT_TAC (MATCH_MP make_ssa_restore_assembly
    (CONJ mssa_restore_confined mssa_restore_redefined))
QED
