Theory o2RunStagesScratch
Ancestors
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

Definition o2_fn_row_def:
  o2_fn_row (k : num) fn <=>
    (* R1 opcode absence, every row *)
    EVERY (\inst. inst.inst_opcode <> MEMTOP) (fn_insts fn) /\
    (* R2 pre-SSA input of the first SimplifyCFG and MakeSSA *)
    (k <= 1 ==> EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn)) /\
    (* R3 parameter instructions only in the entry block, up to the
       SimplifyCFG at position 13 *)
    (k <= 12 ==>
       EVERY (\bb. no_param_insts bb.bb_instructions) (TL fn.fn_blocks)) /\
    (* R4 pre-FMP syntax up to FmpLowering's input *)
    (k <= 37 ==> pre_fmp_syntax_ok fn) /\
    (* R5 definite assignment: row zero, and MakeSSA's three inputs *)
    (MEM k [0; 1; 9; 38] ==> fn_defs_reach_uses fn) /\
    (* R6 PHI input facts at the second and third MakeSSA inputs *)
    (MEM k [9; 38] ==>
       fn_phi_operands_single_def fn /\ fn_phis_cover_preds fn /\
       fn_phi_outputs_single_def fn /\
       (!bb inst. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
          inst.inst_opcode = PHI ==>
          ALL_DISTINCT (MAP FST (phi_pairs inst.inst_operands)) /\
          !l v. MEM (l,v) (phi_pairs inst.inst_operands) ==>
            fn_cfg_edge fn l bb.bb_label)) /\
    (* R7 every block reachable, where a reader asks it *)
    ((1 <= k /\ k <= 4) \/ (7 <= k /\ k <= 9) \/ (13 <= k /\ k <= 18) \/
     (23 <= k /\ k <= 38) \/ (42 <= k /\ k <= 57) ==> all_reachable fn) /\
    (* R8 full SSA *)
    (2 <= k /\ k <= 59 /\ ~MEM k [6; 9; 12; 20; 21; 22; 38; 41] ==>
       wf_ssa fn) /\
    (* R9 weak SSA after each SCCP until the next SimplifyCFG *)
    (MEM k [6; 12; 20; 21; 22; 41] ==> ssa_weak fn) /\
    (* R10 pseudo-instructions first in every block *)
    (k = 2 \/ (10 <= k /\ k <= 17) \/ (39 <= k /\ k <= 58) ==>
       fn_pseudos_prefix fn) /\
    (* R11 no ALLOCA after ConcretizeMemLoc, up to SingleUseExpansion *)
    (37 <= k ==>
       EVERY (\inst. inst.inst_opcode <> ALLOCA) (fn_insts fn)) /\
    (* R12 canonical parameter prefix from FmpLowering to FmpPrune *)
    (38 <= k /\ k <= 55 ==> canonical_param_prefix fn) /\
    (* R13 no ADD with a label second, up to AlgebraicOptimization's last input *)
    (k <= 47 ==>
       EVERY (\inst. inst.inst_opcode = ADD ==>
                ~?op l. inst.inst_operands = [op; Label l]) (fn_insts fn)) /\
    (k <= 8 ==> EVERY (\v. ~isPREFIX "alloca_" v) (fn_ir_vars fn))
End

Definition o2_fn_row_djmp_inv_def:
  o2_fn_row_djmp_inv k fn <=>
    o2_fn_row k fn /\ (k <= 41 ==> scfg_djmp_inv (k <= 16) fn)
End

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

Triviality mssa_precleanup_ordinary_names:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  MEM bb renamed /\ MEM inst bb.bb_instructions /\ inst.inst_opcode <> PHI /\
  MEM (Var n) inst.inst_operands ==>
  ?src u tok. MEM src (fn_insts fn) /\ src.inst_opcode = inst.inst_opcode /\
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
       i.inst_opcode = j.inst_opcode /\ i.inst_outputs = j.inst_outputs)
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
  drule_all LIST_REL_MEM_IMP_R >> simp[] >> strip_tac >>
  qexists_tac `x` >> simp[] >>
  qpat_x_assum `current_inst_no_id _ = current_inst_no_id j` mp_tac >>
  simp[current_inst_no_id_def,instruction_component_equality] >> strip_tac >> fs[]
QED

Triviality mssa_ordered_operand_source:
  current_wf_phi_context s fn renamed s' A H events /\ entry_block fn = SOME eb /\
  g.fn_blocks = MAP make_ssa_order_block (simplify_current_phis_if enabled renamed) /\
  MEM j (fn_insts g) /\ MEM (Var n) j.inst_operands ==>
  ?bb i. MEM bb renamed /\ MEM i bb.bb_instructions /\ MEM (Var n) i.inst_operands /\
      (i.inst_opcode = PHI /\ MEM j.inst_opcode [PHI; ASSIGN] \/
       i.inst_opcode = j.inst_opcode /\ i.inst_outputs = j.inst_outputs)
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
  `i.inst_opcode <> PHI` by simp[] >>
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
  rpt strip_tac >>
  mp_tac (Q.INST [`fn` |-> `fn`, `root` |-> `v`, `root'` |-> `n`, `tok` |-> `tok`,
    `enabled` |-> `blocks_have_leading_phi fn.fn_blocks`,
    `g` |-> `fn with fn_blocks := MAP make_ssa_order_block
      (simplify_current_phis_if (blocks_have_leading_phi fn.fn_blocks) renamed)`]
    mssa_ordered_derived_no_phi) >>
  impl_tac >- (simp[] >> metis_tac[]) >> metis_tac[]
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
