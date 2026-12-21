Theory o2RunStagesScratch
Ancestors
  o2PassContract o1PassContract o2ScfgDjumpInvariantDefs
  fmpRestoreCheck venomWeakSsaDefs callLayoutDefs
  loweringCallBudgetHistory functionInlinerRestoreContract pointerConfinedDefs
  makeSsaCurrentSingleNonphiDef makeSsaCurrentWfSsa makeSsaCurrentCutTransport
  makeSsaCurrentCarrierOwner makeSsaCurrentHistoryOwner makeSsaRfAllocation
  makeSsaCurrentAllocation makeSsaCurrentPlacementCut makeSsaCurrentTraceCertificate
  makeSsaCurrentCertificate makeSsaCurrentEdgeTrace makeSsaCurrentTokens
  makeSsaPresortNamedCertificate makeSsaDefs makeSsaOrder
  o1ContractMakeSsaPtrOk o1ContractMakeSsaReplay
  venomWf venomInst venomExecProps unitShapeDefs irSupply
  passSharedDefs livenessTransferProofs makeSsaCurrentCleanupShape
  makeSsaOriginCleanup list pred_set rich_list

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
      (i.inst_opcode = PHI \/
       i.inst_opcode = j.inst_opcode /\ i.inst_outputs = j.inst_outputs)
Proof
  strip_tac >> drule_all current_wf_phi_context_cleanup_split >> strip_tac >>
  fs[MEM_APPEND]
  >- (qpat_x_assum `!i'. MEM i' pre' ==> _` drule >> strip_tac >>
      `i.inst_opcode = PHI` by fs[EVERY_MEM] >>
      `MEM (Var n) (simplify_current_phi i).inst_operands` by
        (qpat_x_assum `current_inst_no_id j = _` mp_tac >>
         simp[current_inst_no_id_def,instruction_component_equality] >> strip_tac >> fs[]) >>
      qexists_tac `i` >> simp[] >> metis_tac[mssa_simplified_phi_operand]) >>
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
      (i.inst_opcode = PHI \/
       i.inst_opcode = j.inst_opcode /\ i.inst_outputs = j.inst_outputs)
Proof
  strip_tac >>
  qpat_x_assum `MEM j (fn_insts g)` mp_tac >> rewrite_tac[fn_insts_def] >>
  qpat_x_assum `g.fn_blocks = _` (fn th => rewrite_tac[th]) >>
  simp[make_ssa_order_blocks_insts_mem] >>
  Cases_on `enabled` >> Cases_on `blocks_have_leading_phi renamed` >>
  fs[simplify_current_phis_if_def,simplify_current_phis_def,MEM_fn_insts_blocks_iff,MEM_MAP] >>
  rpt strip_tac >> fs[] >> metis_tac[mssa_cleanup_operand_source]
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
