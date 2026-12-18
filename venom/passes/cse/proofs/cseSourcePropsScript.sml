Theory cseSourceProps
Ancestors dfAnalyzeDefs dfAnalyzeProofs dfOverwriteProofs worklistWfProofs
          availOverwriteProofs availExprDefs venomWfProps venomExecProps cseCanonProps availExprProofs
          venomWf venomInstIdsProps dfAnalyzeOptDefs worklistDefs

Theorem df_fold_forward_transfer_cong:
 !is idx a im.
 (!i v. MEM i is ==> tr i v = U i v) ==>
 df_fold_forward tr lbl is idx a im = df_fold_forward U lbl is idx a im
Proof
 Induct >> simp[df_fold_forward_def] >> rpt strip_tac >>
 first_x_assum irule >> metis_tac[]
QED

Theorem df_fold_backward_transfer_cong:
 !is idx a im.
 (!i v. MEM i is ==> tr i v = U i v) ==>
 df_fold_backward tr lbl is idx a im = df_fold_backward U lbl is idx a im
Proof
 Induct >> simp[df_fold_backward_def] >> rpt strip_tac >>
 `df_fold_backward tr lbl is (idx + 1) a im =
  df_fold_backward U lbl is (idx + 1) a im` by
   (first_x_assum irule >> metis_tac[]) >>
 simp[] >> pairarg_tac >> simp[]
QED

Theorem df_fold_block_transfer_cong:
 (!i v. MEM i is ==> tr i v = U i v) ==>
 df_fold_block dir tr lbl is a = df_fold_block dir U lbl is a
Proof
 strip_tac >> Cases_on `dir` >> simp[df_fold_block_def] >>
 metis_tac[df_fold_forward_transfer_cong, df_fold_backward_transfer_cong]
QED

Theorem df_function_instrs_transfer_cong:
 (!i a. MEM i (fn_insts fn) ==> tr ctx i a = ur ctx i a) ==>
 df_fold_block dir (tr ctx) lbl
   (case lookup_block lbl fn.fn_blocks of NONE => [] | SOME bb => bb.bb_instructions) v =
 df_fold_block dir (ur ctx) lbl
   (case lookup_block lbl fn.fn_blocks of NONE => [] | SOME bb => bb.bb_instructions) v
Proof
 strip_tac >> irule df_fold_block_transfer_cong >>
 Cases_on `lookup_block lbl fn.fn_blocks` >> simp[] >> rpt strip_tac >>
 first_x_assum irule >> simp[venomInstTheory.fn_insts_def] >>
 irule venomInstTheory.fmp_fn_insts_blocks_intro >>
 metis_tac[venomExecPropsTheory.lookup_block_MEM]
QED

Theorem df_process_block_transfer_cong:
 (!i a. MEM i (fn_insts fn) ==> tr ctx i a = ur ctx i a) ==>
 df_process_block_with iteration dir bottom join tr edge ctx entry cfg fn.fn_blocks =
 df_process_block_with iteration dir bottom join ur edge ctx entry cfg fn.fn_blocks
Proof
 strip_tac >> drule df_function_instrs_transfer_cong >> strip_tac >>
 simp[FUN_EQ_THM, df_process_block_with_def]
QED

Theorem df_populate_inst_transfer_cong:
 (!i a. MEM i (fn_insts fn) ==> tr ctx i a = ur ctx i a) ==>
 df_populate_inst_with iteration dir bottom join tr edge ctx entry cfg fn.fn_blocks lbls st =
 df_populate_inst_with iteration dir bottom join ur edge ctx entry cfg fn.fn_blocks lbls st
Proof
 strip_tac >> drule df_function_instrs_transfer_cong >> strip_tac >>
 simp[df_populate_inst_with_def]
QED

Theorem df_analyze_transfer_cong:
 (!i a. MEM i (fn_insts fn) ==> tr ctx i a = ur ctx i a) ==>
 df_analyze_with iteration dir bottom join tr edge ctx entry fn =
 df_analyze_with iteration dir bottom join ur edge ctx entry fn
Proof
 strip_tac >>
 drule df_process_block_transfer_cong >> strip_tac >>
 drule df_populate_inst_transfer_cong >> strip_tac >>
 simp[df_analyze_with_def]
QED

Definition cse_sources_valid_def[local]:
  cse_sources_valid ctx fn ae ⇔
    ∀key xs src. FLOOKUP ae key = SOME xs ∧ MEM src xs ⇒
      MEM src (fn_insts fn) ∧ ¬is_pseudo src.inst_opcode ∧
      src.inst_opcode ≠ ASSIGN ∧ ¬is_terminator src.inst_opcode ∧
      LENGTH src.inst_outputs ≤ 1 ∧ ¬avail_nonidempotent src.inst_opcode ∧
      ¬avail_self_conflict ctx src ∧ ∃args. key = ExprOp src.inst_opcode args
End

Definition cse_stored_sources_valid_def[local]:
  cse_stored_sources_valid ctx fn st ⇔
    (∀lbl table. FLOOKUP st.aw_outputs lbl = SOME table ⇒
       cse_sources_valid ctx fn table) ∧
    (∀id snapshot. FLOOKUP st.aw_snapshots id = SOME snapshot ⇒
       cse_sources_valid ctx fn snapshot.as_exprs) ∧
    (∀tok. tok ∈ FDOM st.aw_keys ⇒ tok < st.aw_next) ∧
    (∀id tok. FLOOKUP st.aw_reps id = SOME tok ⇒ tok ∈ FDOM st.aw_keys) ∧
    (∀src key. MEM src (fn_insts fn) ∧ avail_result_key st src = SOME key ⇒
       ∃args. key = ExprOp src.inst_opcode args)
End

Theorem avail_key_opcode[local]:
  ∃args. avail_key dfg reps inst = ExprOp inst.inst_opcode args
Proof
  simp[avail_key_def, canon_expr_def] >> rpt (IF_CASES_TAC >> simp[])
QED

Theorem cse_transfer_result_key_opcode[local]:
  ¬is_pseudo inst.inst_opcode ∧ inst.inst_opcode ≠ ASSIGN ∧
  ¬is_terminator inst.inst_opcode ∧ LENGTH inst.inst_outputs ≤ 1 ∧
  cse_sources_valid ctx fn ae ∧ cse_stored_sources_valid ctx fn st ∧
  avail_transfer_inst ctx (ae,st) inst = (out,st') ∧ avail_result_key st' inst = SOME chosen ⇒
  ∃args. chosen = ExprOp inst.inst_opcode args
Proof
  strip_tac >>
  `∃args. avail_key ctx.ac_dfg st.aw_reps inst = ExprOp inst.inst_opcode args`
    by simp[avail_key_opcode] >>
  `avail_result_key st' inst =
    case OPTION_BIND (avail_get_source ae (avail_key ctx.ac_dfg st.aw_reps inst))
                     (avail_result_key st) of
       NONE => SOME (avail_key ctx.ac_dfg st.aw_reps inst)
     | SOME previous => SOME previous` by
    metis_tac[avail_transfer_inst_result_key] >>
  Cases_on `avail_get_source ae (avail_key ctx.ac_dfg st.aw_reps inst)` >> gvs[] >>
  rename1 `avail_get_source _ _ = SOME src` >>
  Cases_on `avail_result_key st src` >> gvs[] >>
  `∃xs. FLOOKUP ae (avail_key ctx.ac_dfg st.aw_reps inst) = SOME xs ∧ MEM src xs` by
    (gvs[avail_get_source_def, AllCaseEqs()] >> metis_tac[listTheory.MEM]) >>
  gvs[cse_sources_valid_def, cse_stored_sources_valid_def] >>
  metis_tac[avail_expr_distinct, avail_expr_11, optionTheory.SOME_11]
QED

Theorem cse_sources_valid_transfer[local]:
  wf_function fn ∧ MEM inst (fn_insts fn) ∧ cse_sources_valid ctx fn ae ∧
  cse_stored_sources_valid ctx fn st ∧ avail_transfer_inst ctx (ae,st) inst = (table,st') ⇒
  cse_sources_valid ctx fn table ∧ cse_stored_sources_valid ctx fn st'
Proof
  strip_tac >> conj_tac
  >- (simp[cse_sources_valid_def] >> rpt gen_tac >> strip_tac >>
      drule avail_transfer_inst_sources >>
      disch_then (qspecl_then [`src`, `key`] mp_tac) >>
      Cases_on `is_pseudo inst.inst_opcode ∨ inst.inst_opcode = ASSIGN ∨
                is_terminator inst.inst_opcode` >> simp[] >> strip_tac
      >- metis_tac[cse_sources_valid_def]
      >- metis_tac[cse_sources_valid_def, avail_remove_conflicts_lookup_subset] >>
      `∃args. key = ExprOp inst.inst_opcode args` by
        metis_tac[cse_transfer_result_key_opcode] >>
      gvs[]) >>
  `st'.aw_outputs = st.aw_outputs` by
    metis_tac[avail_transfer_inst_boundaries, pairTheory.SND] >>
  `∀tok. tok ∈ FDOM st'.aw_keys ⇒ tok < st'.aw_next` by
    metis_tac[cse_stored_sources_valid_def, avail_transfer_inst_key_extension] >>
  `∀id tok. FLOOKUP st'.aw_reps id = SOME tok ⇒ tok ∈ FDOM st'.aw_keys` by
    metis_tac[cse_stored_sources_valid_def, avail_transfer_inst_reps_have_keys] >>
  simp[cse_stored_sources_valid_def] >> rpt conj_tac
  >- metis_tac[cse_stored_sources_valid_def]
  >- (
  rpt strip_tac >>
  `FLOOKUP st'.aw_snapshots id =
    if id = inst.inst_id ∧ ¬is_pseudo inst.inst_opcode ∧
       inst.inst_opcode ≠ ASSIGN ∧ ¬is_terminator inst.inst_opcode ∧
       LENGTH inst.inst_outputs ≤ 1
    then SOME <|as_exprs := ae; as_reps := st.aw_reps|>
    else FLOOKUP st.aw_snapshots id` by
    (mp_tac (Q.INST [`id` |-> `id`] avail_transfer_snapshot_lookup) >> simp[]) >>
  pop_assum mp_tac >> IF_CASES_TAC >> gvs[] >> metis_tac[cse_stored_sources_valid_def])
  >- metis_tac[] >>
  rpt gen_tac >> strip_tac >> Cases_on `src.inst_id = inst.inst_id`
  >- (`src = inst` by metis_tac[wf_function_def, fn_inst_ids_distinct_inj] >> gvs[] >>
      Cases_on `is_pseudo inst.inst_opcode ∨ inst.inst_opcode = ASSIGN ∨
                is_terminator inst.inst_opcode`
      >- metis_tac[avail_transfer_inst_skip_pair, pairTheory.PAIR_EQ, cse_stored_sources_valid_def] >>
      Cases_on `LENGTH inst.inst_outputs > 1`
      >- (gvs[avail_transfer_inst_def] >> metis_tac[cse_stored_sources_valid_def]) >>
      `LENGTH inst.inst_outputs ≤ 1` by decide_tac >>
      gvs[] >> drule_all cse_transfer_result_key_opcode >> simp[]) >>
  metis_tac[avail_transfer_inst_other_key, cse_stored_sources_valid_def]
QED

Theorem cse_sources_valid_fold[local]:
  ∀insts ae st table st'.
    wf_function fn ∧ EVERY (λinst. MEM inst (fn_insts fn)) insts ∧ cse_sources_valid ctx fn ae ∧
    cse_stored_sources_valid ctx fn st ∧
    FOLDL (avail_transfer_inst ctx) (ae,st) insts = (table,st') ⇒
    cse_sources_valid ctx fn table ∧ cse_stored_sources_valid ctx fn st'
Proof
  Induct >> simp[] >> rpt gen_tac >>
  Cases_on `avail_transfer_inst ctx (ae,st) h` >> rpt strip_tac >>
  drule_all cse_sources_valid_transfer >> strip_tac >>
  first_x_assum drule_all >> simp[]
QED

Theorem cse_sources_valid_input[local]:
  cse_stored_sources_valid ctx fn st ⇒ cse_sources_valid ctx fn (avail_block_input cfg entry st lbl)
Proof
  strip_tac >> simp[cse_sources_valid_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `entry = SOME lbl` >- gvs[avail_block_input_def, avail_empty_def] >>
  Cases_on `cfg_preds_of cfg lbl`
  >- gvs[avail_block_input_def, avail_empty_def] >>
  `MEM h (cfg_preds_of cfg lbl)` by simp[] >>
  `∃ys. FLOOKUP (avail_block_output st h) key = SOME ys ∧ MEM src ys` by
    metis_tac[avail_block_input_source] >>
  Cases_on `FLOOKUP st.aw_outputs h` >>
  gvs[cse_stored_sources_valid_def, avail_block_output_def, avail_empty_def] >>
  metis_tac[cse_sources_valid_def]
QED

Theorem cse_sources_valid_process[local]:
  wf_function fn ∧ cse_stored_sources_valid ctx fn st ⇒
  cse_stored_sources_valid ctx fn (avail_process_block ctx cfg entry fn.fn_blocks lbl st)
Proof
  strip_tac >> simp[avail_process_block_def] >> IF_CASES_TAC >> simp[] >>
  Cases_on `lookup_block lbl fn.fn_blocks` >> simp[] >> pairarg_tac >>
  rename1 `lookup_block lbl fn.fn_blocks = SOME bb` >>
  `EVERY (λinst. MEM inst (fn_insts fn)) bb.bb_instructions` by
    (simp[listTheory.EVERY_MEM, venomInstTheory.fn_insts_def] >> rpt strip_tac >>
     irule venomInstTheory.fmp_fn_insts_blocks_intro >>
     metis_tac[venomExecPropsTheory.lookup_block_MEM]) >>
  `cse_sources_valid ctx fn (avail_block_input cfg entry st lbl)` by
    metis_tac[cse_sources_valid_input] >>
  drule_all cse_sources_valid_fold >> strip_tac >>
  gvs[cse_stored_sources_valid_def, finite_mapTheory.FLOOKUP_UPDATE] >> conj_tac
  >- (rpt gen_tac >> IF_CASES_TAC >> simp[] >> metis_tac[]) >>
  gvs[avail_result_key_def] >> metis_tac[]
QED

Theorem cse_analyze_stored_sources[local]:
  wf_function fn ∧ avail_analyze fn = SOME result ⇒
  cse_stored_sources_valid
    <|ac_dfg := dfg_build_function fn; ac_bp := bp_analyze (cfg_analyze fn) fn|> fn result
Proof
  strip_tac >>
  qabbrev_tac `ctx = <|ac_dfg := dfg_build_function fn;
                      ac_bp := bp_analyze (cfg_analyze fn) fn|>` >>
  irule avail_analyze_invariant >> qexists_tac `fn` >> simp[] >>
  conj_tac >- simp[cse_stored_sources_valid_def, avail_result_key_def] >>
  simp[Abbr `ctx`, cse_sources_valid_process]
QED

Theorem cse_avail_source_provenance:
  wf_function fn ∧ avail_analyze fn = SOME result ∧
  FLOOKUP result.aw_snapshots id = SOME snapshot ∧
  FLOOKUP snapshot.as_exprs key = SOME xs ∧ MEM src xs ⇒
    MEM src (fn_insts fn) ∧ ¬is_pseudo src.inst_opcode ∧
    src.inst_opcode ≠ ASSIGN ∧ ¬is_terminator src.inst_opcode ∧
    LENGTH src.inst_outputs ≤ 1 ∧ ¬avail_nonidempotent src.inst_opcode ∧
    ¬avail_self_conflict
      <|ac_dfg := dfg_build_function fn; ac_bp := bp_analyze (cfg_analyze fn) fn|> src ∧
    ∃args. key = ExprOp src.inst_opcode args
Proof
  strip_tac >>
  drule_all cse_analyze_stored_sources >> simp[] >>
  simp[cse_stored_sources_valid_def, cse_sources_valid_def] >> metis_tac[]
QED

Theorem cse_avail_result_key_opcode:
  wf_function fn ∧ avail_analyze fn = SOME result ∧ MEM inst (fn_insts fn) ∧
  avail_result_key result inst = SOME key ⇒ ∃args. key = ExprOp inst.inst_opcode args
Proof
  strip_tac >> drule_all cse_analyze_stored_sources >> simp[] >>
  simp[cse_stored_sources_valid_def] >> metis_tac[]
QED
