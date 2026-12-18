Theory cseTransformProps
Ancestors cseDefs availExprDefs passSimulationProps venomInst venomExecSemantics
  venomEffects venomWf venomWfProps passTransform passSharedDefs indexedLists list

Theorem cse_lookup_replay_source:
 (cse_lookup key st inst = SOME src ⇒
  src.inst_id ≠ inst.inst_id ∧
  ∃xs. FLOOKUP st.as_exprs key = SOME xs ∧ MEM src xs) ∧
 (cse_lookup_same_bb key st ids inst = SOME local_src ⇒
  local_src.inst_id ≠ inst.inst_id ∧
  ∃xs. FLOOKUP st.as_exprs key = SOME xs ∧ MEM local_src xs)
Proof
 conj_tac
 >- (simp[cse_lookup_def, avail_get_source_def, AllCaseEqs()] >>
     rpt strip_tac >> gvs[]) >>
 simp[cse_lookup_same_bb_def, AllCaseEqs()] >> rpt strip_tac >>
 gvs[listTheory.FILTER_EQ_CONS] >> simp[listTheory.MEM_APPEND]
QED

Theorem cse_inst_replay_cases:
 cse_inst cutoff ids dfg snapshot inst = inst ∨
 (¬is_terminator inst.inst_opcode ∧ inst.inst_opcode ≠ PHI ∧
  ∃key st src xs. snapshot = SOME (key, st) ∧
    FLOOKUP st.as_exprs key = SOME xs ∧ MEM src xs ∧
    src.inst_id ≠ inst.inst_id ∧
    ((∃x y. inst.inst_outputs = [x] ∧ src.inst_outputs = [y] ∧
       cse_inst cutoff ids dfg snapshot inst = mk_assign_inst inst (Var y)) ∨
     (inst.inst_outputs = [] ∧
      cse_inst cutoff ids dfg snapshot inst = mk_nop_inst inst)))
Proof
 Cases_on `snapshot` >- simp[cse_inst_def] >>
 PairCases_on `x` >> rename1 `SOME (key,st)` >>
 Cases_on `inst.inst_opcode = PHI` >- simp[cse_inst_def, cse_skip_opcode_def] >>
 Cases_on `is_terminator inst.inst_opcode` >- simp[cse_inst_def] >>
 simp[cse_inst_def] >> rpt (IF_CASES_TAC >> simp[]) >>
 rpt (CASE_TAC >> gvs[]) >> metis_tac[cse_lookup_replay_source]
QED

Theorem cse_inst_control_shape:
 (inst.inst_opcode = PHI ⇒ cse_inst cutoff ids dfg snapshot inst = inst) ∧
 ((cse_inst cutoff ids dfg snapshot inst).inst_opcode = PHI ⇔ inst.inst_opcode = PHI) ∧
 (is_terminator (cse_inst cutoff ids dfg snapshot inst).inst_opcode ⇔
  is_terminator inst.inst_opcode)
Proof
 Cases_on `inst.inst_opcode = PHI` >- simp[cse_inst_def, cse_skip_opcode_def] >>
 Cases_on `is_terminator inst.inst_opcode` >- simp[cse_inst_def] >>
 mp_tac (SPEC_ALL cse_inst_replay_cases) >> strip_tac >>
 gvs[mk_assign_inst_def, mk_nop_inst_def, is_terminator_def]
QED

Theorem cse_inst_terminator[local]:
 is_terminator inst.inst_opcode ⇒ cse_inst cutoff ids dfg snapshot inst = inst
Proof
 simp[cse_inst_def]
QED

Theorem cse_inst_props:
 (cse_inst cutoff ids dfg snapshot inst).inst_id = inst.inst_id ∧
 (cse_inst cutoff ids dfg snapshot inst).inst_outputs = inst.inst_outputs ∧
 (¬is_terminator inst.inst_opcode ⇒
  ¬is_terminator (cse_inst cutoff ids dfg snapshot inst).inst_opcode) ∧
 ((cse_inst cutoff ids dfg snapshot inst).inst_opcode = PHI ⇔ inst.inst_opcode = PHI) ∧
 (inst_wf inst ⇒ inst_wf (cse_inst cutoff ids dfg snapshot inst)) ∧
 (¬is_alloca_op inst.inst_opcode ⇒
  ¬is_alloca_op (cse_inst cutoff ids dfg snapshot inst).inst_opcode)
Proof
 mp_tac (SPEC_ALL cse_inst_replay_cases) >> strip_tac >>
 gvs[mk_assign_inst_def, mk_nop_inst_def, is_terminator_def,
     inst_wf_def, is_alloca_op_def]
QED

Theorem cse_block_label[simp]:
 (cse_block_transform cutoff dfg result bb).bb_label = bb.bb_label
Proof
 simp[cse_block_transform_def]
QED

Theorem cse_block_transform_succs:
 (cse_block_transform cutoff dfg result bb).bb_label = bb.bb_label ∧
 bb_succs (cse_block_transform cutoff dfg result bb) = bb_succs bb
Proof
 simp[cse_block_transform_def] >> ONCE_REWRITE_TAC[GSYM MAPi_EQ_MAP] >>
 irule mapi_transform_bb_succs >> simp[cse_inst_terminator, cse_inst_props]
QED

Theorem cse_single_pass_preserves_wf_function:
 wf_function fn ⇒ wf_function (cse_single_pass cutoff fn)
Proof
 Cases_on `avail_analyze fn` >> simp[cse_single_pass_def] >>
 qspecl_then [`λbb idx inst.
   cse_inst cutoff (set (MAP (λi. i.inst_id) bb.bb_instructions))
     (dfg_build_function fn)
     (OPTION_BIND (avail_result_key x inst) (λkey.
        OPTION_MAP ($, key) (FLOOKUP x.aw_snapshots inst.inst_id))) inst`, `fn`] mp_tac
   mapi_transform_preserves_wf_bb >>
 simp[cse_inst_terminator, cse_inst_props,
      GSYM (SIMP_RULE (srw_ss()) [LET_THM] cse_block_transform_def)] >>
 CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]
QED

Theorem cse_single_pass_preserves_ssa_form:
 ssa_form fn ⇒ ssa_form (cse_single_pass cutoff fn)
Proof
 Cases_on `avail_analyze fn` >> simp[cse_single_pass_def] >>
 simp[ssa_form_def, fn_insts_def, fn_insts_blocks_flat, function_map_transform_def] >>
 `MAP (λi. i.inst_outputs)
    (FLAT (MAP (λbb. bb.bb_instructions)
      (MAP (cse_block_transform cutoff (dfg_build_function fn) x) fn.fn_blocks))) =
  MAP (λi. i.inst_outputs) (FLAT (MAP (λbb. bb.bb_instructions) fn.fn_blocks))` suffices_by simp[] >>
 Q.SPEC_TAC (`fn.fn_blocks`, `bbs`) >> Induct >>
 gvs[cse_block_transform_def, LET_THM, MAP_MAP_o, combinTheory.o_DEF, cse_inst_props]
QED

Theorem cse_single_pass_preserves_fn_inst_wf:
 fn_inst_wf fn ⇒ fn_inst_wf (cse_single_pass cutoff fn)
Proof
 Cases_on `avail_analyze fn` >> simp[cse_single_pass_def] >>
 rw[fn_inst_wf_def, function_map_transform_def, cse_block_transform_def, LET_THM, MEM_MAP] >>
 gvs[MEM_MAP] >>
 irule (cj 5 (SPEC_ALL cse_inst_props)) >> metis_tac[]
QED

Theorem cse_single_pass_preserves_no_alloca:
 EVERY (λi. ¬is_alloca_op i.inst_opcode) (fn_insts fn) ⇒
 EVERY (λi. ¬is_alloca_op i.inst_opcode) (fn_insts (cse_single_pass cutoff fn))
Proof
 Cases_on `avail_analyze fn` >> simp[cse_single_pass_def] >>
 rw[EVERY_MEM, fn_insts_def, fn_insts_blocks_flat, MEM_FLAT, MEM_MAP,
    function_map_transform_def, cse_block_transform_def, LET_THM] >>
 gvs[MEM_MAP] >>
 irule (cj 6 (SPEC_ALL cse_inst_props)) >> metis_tac[]
QED

Theorem cse_inst_preserves_no_dynamic_alloca[local]:
 inst.inst_opcode ≠ DALLOCA ∧ inst.inst_opcode ≠ BUMP ⇒
 (cse_inst cutoff ids dfg snapshot inst).inst_opcode ≠ DALLOCA ∧
 (cse_inst cutoff ids dfg snapshot inst).inst_opcode ≠ BUMP
Proof
 mp_tac (SPEC_ALL cse_inst_replay_cases) >> strip_tac >>
 gvs[mk_assign_inst_def, mk_nop_inst_def]
QED

Theorem cse_single_pass_preserves_no_dynamic_alloca:
 (∀inst. MEM inst (fn_insts fn) ⇒
         inst.inst_opcode ≠ DALLOCA ∧ inst.inst_opcode ≠ BUMP) ⇒
 ∀inst. MEM inst (fn_insts (cse_single_pass cutoff fn)) ⇒
        inst.inst_opcode ≠ DALLOCA ∧ inst.inst_opcode ≠ BUMP
Proof
 Cases_on `avail_analyze fn` >> simp[cse_single_pass_def] >>
 rw[fn_insts_def, fn_insts_blocks_flat, MEM_FLAT, MEM_MAP,
    function_map_transform_def, cse_block_transform_def, LET_THM] >>
 gvs[MEM_MAP] >> metis_tac[cse_inst_preserves_no_dynamic_alloca]
QED

Theorem cse_block_lookup:
 lookup_block l (function_map_transform (cse_block_transform cutoff dfg result) fn).fn_blocks =
 OPTION_MAP (cse_block_transform cutoff dfg result) (lookup_block l fn.fn_blocks)
Proof
 simp[function_map_transform_def, lookup_block_map]
QED

Theorem cse_block_instruction:
 get_instruction bb idx = SOME inst ⇒
 ∃j. get_instruction (cse_block_transform cutoff dfg result bb) idx = SOME j ∧
     is_terminator j.inst_opcode = is_terminator inst.inst_opcode
Proof
 simp[get_instruction_def, cse_block_transform_def, listTheory.EL_MAP,
      cse_inst_control_shape, AllCaseEqs()]
QED

Theorem cse_phi_observations[local]:
 ∀insts transform.
 (∀inst. (inst.inst_opcode = PHI ⇒ transform inst = inst) ∧
   ((transform inst).inst_opcode = PHI ⇔ inst.inst_opcode = PHI)) ⇒
 phi_prefix_length (MAP transform insts) = phi_prefix_length insts ∧
 ∀s. eval_phis s (MAP transform insts) = eval_phis s insts
Proof
 Induct >> simp[phi_prefix_length_def, eval_phis_def] >>
 rpt strip_tac >> Cases_on `h.inst_opcode = PHI` >>
 gvs[phi_prefix_length_def, eval_phis_def]
QED

Theorem cse_block_phi:
 phi_prefix_length (cse_block_transform cutoff dfg result bb).bb_instructions =
   phi_prefix_length bb.bb_instructions ∧
 ∀s. eval_phis s (cse_block_transform cutoff dfg result bb).bb_instructions =
   eval_phis s bb.bb_instructions
Proof
 simp[cse_block_transform_def] >> irule cse_phi_observations >>
 simp[cse_inst_control_shape]
QED
