Theory concretizePtrPairedPrefixProbe
Ancestors
  concretizePtrPairedPrefix concretizePtrPairedFields concretizePtrStructuralTranscript
  concretizePtrStructuralTrace concretizePtrActivationChronology concretizePtrActivationBirths
  concretizePtrValueTransport concretizePtrOpaqueRetpc
  concretizePtrValueSelection concretizePtrAffineTransport concretizePtrRequestHistory
  concretizePtrTaintContent
  concretizePtrOwnedAssignPrefix concretizePtrSharedFields
  concretizePtrChronologicalHistory concretizePtrRuntimeTotality
  concretizePtrLayoutOutput staticLayoutCompletionProofs staticLayoutAllocatorProofs
  concretizeMemLocDefs
  concretizePtrDeletedGapHistory concretizePtrSourceOwnership
  concretizePtrLedgerAlignment concretizeStepStructure
  venomExecProofs o1PassContract unitTransformDefs
  contextCodegenRel ptrDiscipline venomExecSemantics lowerDloadDefs
  venomState list rich_list finite_map words passSharedDefs

(* The raw total relation cannot represent arbitrary root parameters. *)
Theorem ptr_args_empty_tags_params_empty:
  ptr_args_transport births positions [] masks xs ys ==> xs = []
Proof
  simp[ptr_args_transport_def]
QED

Theorem ptr_paired_root_params:
  a.po_state.vs_params = at.po_state.vs_params ==>
  ptr_paired_params positions a at
    (tokens,registry,births,[],TG,saved,entries)
Proof
  simp[concretizePtrPairedFieldsTheory.ptr_paired_params_def]
QED

Theorem ptr_run_state_ok_params_unrestricted:
  o1_run_state_ok vs ==> o1_run_state_ok (vs with vs_params := params)
Proof
  simp[o1_run_state_ok_def, o1_initial_state_ok_def, code_layout_valid_def]
QED

Theorem ptr_paired_root_param_prov:
  inst.inst_opcode = PARAM ==> out_prov [] TG inst s' = NONE
Proof
  strip_tac >> simp[out_prov_def] >>
  Cases_on `inst.inst_operands` >> simp[] >>
  Cases_on `h` >> simp[] >> Cases_on `t` >> simp[]
QED

Theorem ptr_paired_root_param_transport:
  ptr_vars_transport births positions TG tn s t /\
  s.vs_params = t.vs_params /\
  inst.inst_opcode = PARAM /\ inst.inst_operands = [Lit idx] /\
  inst.inst_outputs = [out] /\ w2n idx < LENGTH s.vs_params ==>
  ?s' t'. step_inst fuel C inst s = OK s' /\
    step_inst fuel Ct inst t = OK t' /\
    ptr_vars_transport births positions (step_prov [] TG inst s')
      (step_taint inst s s' tn) s' t'
Proof
  strip_tac >>
  `w2n idx < LENGTH t.vs_params` by metis_tac[] >>
  qexistsl_tac [`update_var out (EL (w2n idx) s.vs_params) s`,
               `update_var out (EL (w2n idx) t.vs_params) t`] >>
  drule_all ptr_param_step >> disch_then (fn th => simp[th]) >>
  simp[step_prov_def, out_prov_def] >>
  irule ptr_vars_transport_update >> rpt (goal_assum (drule_at Any)) >>
  simp[step_taint_def, out_taint_def, eval_operand_def,
    ptr_value_transport_scalar_empty] >>
  qexists_tac `{}` >> simp[ptr_value_transport_scalar_empty]
QED

(* Administrative gaps leave runtime parameters unchanged, for either branch
   of the repaired parameter relation. *)

(* A missing layout entry can delete an ALLOCA, not only a source NOP.
   This tests the proposed initial cursor interface, not the task theorem. *)
Theorem ptr_paired_root_missing_alloca:
  i.inst_opcode = ALLOCA /\ i.inst_outputs = [out] /\
  t.inst_opcode = STOP ==>
  ptr_ledger_block_alignment FEMPTY [i;t] [mk_nop_inst i;t] [0;1]
Proof
  strip_tac >>
  `COUNT_LIST 2 = [0;1]` by EVAL_TAC >>
  simp[concretizePtrPrefixLedgerTheory.ptr_ledger_block_alignment_def,
    concretize_positions_missing, concretize_positions_unchanged]
QED

(* Production completion fills even dead source ALLOCAs. The layout witness,
   rather than the unconstrained paired-code relation, carries coverage. *)
Theorem ptr_paired_production_coverage:
  fn.fn_eom = NONE /\
  concretize_function_fuel_in_context fuel ctx reserved fn = SOME fn' ==>
  ?layout.
    fn' = (if ctx.ctx_entry = SOME fn.fn_name then
             (apply_context_concretize_layout ctx layout fn) with
               fn_bb_eom := concretize_entry_block_ends fuel ctx reserved layout fn
           else apply_context_concretize_layout ctx layout fn) /\
    !inst. MEM inst (fn_insts fn) /\ inst.inst_opcode = ALLOCA ==>
      IS_SOME (FLOOKUP layout.cl_positions (Allocation inst.inst_id))
Proof
  strip_tac >> drule_all ptr_fresh_layout_representation >>
  disch_then (qx_choose_then `items` (qx_choose_then `layout` strip_assume_tac)) >>
  qexists_tac `layout` >> conj_tac >- (first_assum ACCEPT_TAC) >>
  rpt strip_tac >> drule_all static_alloca_items_ALLOCA_exact >> strip_tac >>
  Cases_on `fn_needs_liveness_allocation fn \/ imported_mems_used ctx fn <> []`
  >- (gvs[] >> drule_all (cj 2 complete_alloc_positions_with_imports_success) >>
      strip_tac >> drule ptr_mk_layout_positions >> strip_tac >>
      simp[optionTheory.IS_SOME_EXISTS] >> metis_tac[]) >>
  gvs[] >> drule (cj 2 complete_alloc_positions_success) >> strip_tac >>
  drule ptr_mk_layout_positions >> strip_tac >>
  simp[optionTheory.IS_SOME_EXISTS] >> metis_tac[]
QED

Theorem ptr_paired_covered_gap:
  ptr_ledger_block_alignment positions src tgt indices /\
  EVERY inst_wf src /\
  (!inst. MEM inst src /\ inst.inst_opcode = ALLOCA ==>
    IS_SOME (FLOOKUP positions (Allocation inst.inst_id))) /\
  j < LENGTH indices /\ i < EL j indices /\
  (j = 0 \/ EL (j-1) indices < i) ==>
  (EL i src).inst_opcode = NOP
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `LENGTH tgt = LENGTH indices /\ EL j indices < LENGTH src` by
    metis_tac[ptr_ledger_alignment_cursor] >>
  `i < LENGTH src` by decide_tac >>
  `MEM (EL i src) src` by simp[EL_MEM] >>
  `inst_wf (EL i src)` by gvs[EVERY_MEM] >>
  `(concretize_inst_with_positions positions (EL i src)).inst_opcode = NOP`
    by metis_tac[ptr_ledger_alignment_gap] >>
  Cases_on `(EL i src).inst_opcode = ALLOCA`
  >- (`IS_SOME (FLOOKUP positions (Allocation (EL i src).inst_id))` by
        metis_tac[] >>
      `LENGTH (EL i src).inst_outputs = 1` by
        gvs[venomWfTheory.inst_wf_def] >>
      Cases_on `(EL i src).inst_outputs` >> gvs[] >>
      Cases_on `FLOOKUP positions (Allocation (EL i src).inst_id)` >>
      gvs[concretize_inst_with_positions_def, mk_assign_inst_def] >>
      metis_tac[optionTheory.IS_SOME_DEF]) >>
  gvs[concretize_positions_unchanged]
QED

(* Setup copies the final runtime argument into the return-PC token even
   when that argument is an ordinary relocated pointer. *)
Theorem ptr_paired_call_last_arg_obstruction:
  ~NULL f.fn_blocks ==>
  ptr_args_transport (FEMPTY |+ ((0,0),(1,1)))
    (FEMPTY |+ (Allocation 0,(2,1))) [SOME (0,0)] [{}]
    [1w] [2w] /\
  ?cs ct. setup_callee f [1w] s = SOME cs /\
    setup_callee f [2w] s = SOME ct /\ ~ptr_shared_fields cs ct
Proof
  strip_tac >> conj_tac
  >- (simp[ptr_args_transport_def, ptr_value_transport_def, FLOOKUP_UPDATE] >>
      wordsLib.WORD_DECIDE_TAC) >>
  simp[setup_callee_def, ptr_shared_fields_def]
QED

Theorem ptr_paired_prefix_normalize:
  ptr_paired_prefix R lp positions lo vs0 C Ct
    h a ht at done tokens registry births PT TG saved entries H calls ws /\
  fn_inst_wf a.po_fn ==>
  ?bb n delta snapshots.
    lookup_block a.po_state.vs_current_bb a.po_fn.fn_blocks = SOME bb /\
    LENGTH delta = n /\ LENGTH snapshots = n /\
    ptr_paired_prefix R lp positions lo vs0 C Ct
      (h ++ delta) (ptr_gap_scan bb n a) ht at done tokens registry births PT
      TG saved entries (H ++ snapshots) calls ws /\
    (ptr_gap_scan bb n a).po_state.vs_inst_idx = at.po_state.vs_inst_idx /\
    at.po_inst = concretize_inst_with_positions (lp a.po_fn)
      (ptr_gap_scan bb n a).po_inst /\
    (ptr_gap_scan bb n a).po_prov = a.po_prov /\
    (ptr_gap_scan bb n a).po_taint = a.po_taint
Proof
  strip_tac >> drule ptr_paired_prefix_endpoint >> strip_tac >>
  drule ptr_paired_cursor_image >> strip_tac >>
  `?bb. lookup_block a.po_state.vs_current_bb a.po_fn.fn_blocks = SOME bb` by
    fs[ptr_paired_cursor_def] >>
  qexistsl_tac [`bb`, `0`, `[]`, `[]`] >>
  simp[ptr_gap_scan_def, ptr_gap_tag_scan_def]
QED

