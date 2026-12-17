Theory cseSourceProps
Ancestors dfAnalyzeDefs dfAnalyzeProofs dfOverwriteProofs worklistWfProofs
          availOverwriteProofs availExprDefs venomWfProps venomExecProps cseCanonProps availExprProofs
          dfAnalyzeOptDefs worklistDefs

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
      ¬avail_self_conflict ctx src
End

Definition cse_stored_sources_valid_def[local]:
  cse_stored_sources_valid ctx fn st ⇔
    (∀lbl table. FLOOKUP st.aw_outputs lbl = SOME table ⇒
       cse_sources_valid ctx fn table) ∧
    (∀id snapshot. FLOOKUP st.aw_snapshots id = SOME snapshot ⇒
       cse_sources_valid ctx fn snapshot.as_exprs)
End

Theorem cse_sources_valid_transfer[local]:
  MEM inst (fn_insts fn) ∧ cse_sources_valid ctx fn ae ∧
  cse_stored_sources_valid ctx fn st ∧ avail_transfer_inst ctx (ae,st) inst = (table,st') ⇒
  cse_sources_valid ctx fn table ∧ cse_stored_sources_valid ctx fn st'
Proof
  strip_tac >> conj_tac
  >- (simp[cse_sources_valid_def] >> rpt gen_tac >> strip_tac >>
      drule avail_transfer_inst_sources >>
      disch_then (qspecl_then [`src`, `key`] mp_tac) >>
      Cases_on `is_pseudo inst.inst_opcode ∨ inst.inst_opcode = ASSIGN ∨
                is_terminator inst.inst_opcode` >> simp[] >> strip_tac >>
      gvs[cse_sources_valid_def] >>
      metis_tac[avail_remove_conflicts_lookup_subset]) >>
  `st'.aw_outputs = st.aw_outputs` by
    metis_tac[avail_transfer_inst_boundaries, pairTheory.SND] >>
  fs[cse_stored_sources_valid_def] >> conj_tac
  >- metis_tac[] >>
  rpt strip_tac >>
  `FLOOKUP st'.aw_snapshots id =
    if id = inst.inst_id ∧ ¬is_pseudo inst.inst_opcode ∧
       inst.inst_opcode ≠ ASSIGN ∧ ¬is_terminator inst.inst_opcode ∧
       LENGTH inst.inst_outputs ≤ 1
    then SOME <|as_exprs := ae; as_reps := st.aw_reps|>
    else FLOOKUP st.aw_snapshots id` by
    (mp_tac (Q.INST [`id` |-> `id`] avail_transfer_snapshot_lookup) >> simp[]) >>
  pop_assum mp_tac >> IF_CASES_TAC >> gvs[] >> metis_tac[]
QED

Theorem cse_sources_valid_fold[local]:
  ∀insts ae st table st'.
    EVERY (λinst. MEM inst (fn_insts fn)) insts ∧ cse_sources_valid ctx fn ae ∧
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
  cse_stored_sources_valid ctx fn st ⇒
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
  metis_tac[]
QED

Theorem cse_avail_source_provenance:
  avail_analyze fn = SOME result ∧
  FLOOKUP result.aw_snapshots id = SOME snapshot ∧
  FLOOKUP snapshot.as_exprs key = SOME xs ∧ MEM src xs ⇒
    MEM src (fn_insts fn) ∧ ¬is_pseudo src.inst_opcode ∧
    src.inst_opcode ≠ ASSIGN ∧ ¬is_terminator src.inst_opcode ∧
    LENGTH src.inst_outputs ≤ 1 ∧ ¬avail_nonidempotent src.inst_opcode ∧
    ¬avail_self_conflict
      <|ac_dfg := dfg_build_function fn; ac_bp := bp_analyze (cfg_analyze fn) fn|> src
Proof
  strip_tac >>
  qabbrev_tac `ctx = <|ac_dfg := dfg_build_function fn;
                      ac_bp := bp_analyze (cfg_analyze fn) fn|>` >>
  `cse_stored_sources_valid ctx fn result` suffices_by
    (simp[cse_stored_sources_valid_def, cse_sources_valid_def] >> metis_tac[]) >>
  fs[avail_analyze_def, wl_iterate_opt_def, GSYM markerTheory.Abbrev_def] >>
  rename1 `OWHILE _ _ _ = SOME final` >>
  PairCases_on `final` >> gvs[] >>
  qmatch_asmsub_abbrev_tac `OWHILE guard advance init = SOME _` >>
  mp_tac (WhileTheory.OWHILE_INV_IND
    |> INST_TYPE [alpha |-> ``:string list # avail_work_state``]
    |> Q.INST [`P` |-> `λp. cse_stored_sources_valid ctx fn (SND p)`]) >>
  disch_then (qspecl_then [`guard`, `advance`, `init`] mp_tac) >>
  impl_tac
  >- (conj_tac >- simp[Abbr `init`, cse_stored_sources_valid_def] >>
      Cases >> Cases_on `q` >> simp[Abbr `advance`, wl_step_def] >>
      rw[] >> gvs[] >> irule cse_sources_valid_process >> simp[Abbr `ctx`]) >>
  disch_then (qspec_then `(final0,final1)` mp_tac) >> simp[]
QED
