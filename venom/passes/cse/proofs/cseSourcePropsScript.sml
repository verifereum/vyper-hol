Theory cseSourceProps
Ancestors dfAnalyzeDefs dfAnalyzeProofs dfOverwriteProofs worklistWfProofs
          availOverwriteProofs availExprDefs venomWfProps venomExecProps cseCanonProps availExprProofs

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

(* This guard changes no transfer actually invoked by this function's analysis. *)
Definition cse_guarded_avail_transfer_def:
 cse_guarded_avail_transfer fn d inst a =
   if MEM inst (fn_insts fn) then avail_transfer_opt d inst a else a
End

Theorem cse_guarded_avail_analyze:
 df_analyze_with iteration dir bottom join (cse_guarded_avail_transfer fn) edge d entry fn =
 df_analyze_with iteration dir bottom join avail_transfer_opt edge d entry fn
Proof
 irule df_analyze_transfer_cong >> simp[cse_guarded_avail_transfer_def]
QED

Theorem df_process_boundary_bilateral:
 !iteration dir bottom join transfer edge ctx entry cfg bbs lbl st P.
 P bottom /\
 (case entry of NONE => T | SOME (l,v) => P v) /\
 (case iteration.di_missing_neighbor of NONE => T | SOME v => P v) /\
 (!a b. P a /\ P b ==> P (join a b)) /\
 (!i a. P a ==> P (transfer ctx i a)) /\
 (!src dst a. P a ==> P (edge ctx src dst a)) /\
 (!k v. FLOOKUP st.ds_boundary k = SOME v ==> P v) ==>
 !k v. FLOOKUP (df_process_block_with iteration dir bottom join transfer edge ctx entry cfg bbs lbl st).ds_boundary k = SOME v ==> P v
Proof
 rpt gen_tac >> strip_tac >>
 `P (df_joined_val_with iteration dir bottom join edge ctx entry cfg st lbl)` by
   (irule df_joined_val_with_P >> metis_tac[]) >>
 simp_tac std_ss [df_process_block_with_def, LET_THM] >>
 pairarg_tac >> gvs[] >>
 drule_all df_fold_block_P >> strip_tac >>
 IF_CASES_TAC >> simp[] >> rpt strip_tac >>
 gvs[finite_mapTheory.FLOOKUP_UPDATE, AllCaseEqs()] >>
 `!l. P (df_boundary bottom st l)` by
   (gen_tac >> simp[df_boundary_def] >>
    Cases_on `FLOOKUP st.ds_boundary l` >> simp[] >> metis_tac[]) >>
 metis_tac[]
QED

Definition df_values_valid_def:
 df_values_valid P st <=>
   (!k v. FLOOKUP st.ds_boundary k = SOME v ==> P v) /\
   (!k v. FLOOKUP st.ds_inst k = SOME v ==> P v)
End

Theorem df_process_values_valid:
 P bottom /\ (case entry of NONE => T | SOME (l,v) => P v) /\
 (case iteration.di_missing_neighbor of NONE => T | SOME v => P v) /\
 (!a b. P a /\ P b ==> P (join a b)) /\
 (!i a. P a ==> P (transfer ctx i a)) /\
 (!src dst a. P a ==> P (edge ctx src dst a)) /\
 df_values_valid P st ==>
 df_values_valid P (df_process_block_with iteration dir bottom join transfer edge ctx entry cfg bbs lbl st)
Proof
 simp[df_values_valid_def] >> strip_tac >> conj_tac
 >- (match_mp_tac df_process_boundary_bilateral >> metis_tac[]) >>
 simp_tac std_ss [df_process_block_with_def, LET_THM] >>
 pairarg_tac >> simp[] >> IF_CASES_TAC >> simp[] >> metis_tac[]
QED

Theorem df_populate_values_valid:
 P bottom /\ (case entry of NONE => T | SOME (l,v) => P v) /\
 (case iteration.di_missing_neighbor of NONE => T | SOME v => P v) /\
 (!a b. P a /\ P b ==> P (join a b)) /\
 (!i a. P a ==> P (transfer ctx i a)) /\
 (!src dst a. P a ==> P (edge ctx src dst a)) /\
 df_values_valid P st ==>
 df_values_valid P (df_populate_inst_with iteration dir bottom join transfer edge ctx entry cfg bbs lbls st)
Proof
 simp[df_values_valid_def] >> strip_tac >> reverse conj_tac
 >- (match_mp_tac populate_inst_with_P >> metis_tac[]) >>
 simp[df_populate_inst_with_boundary] >> first_assum ACCEPT_TAC
QED

Theorem df_analyze_with_values_valid:
 P bottom /\ (case entry of NONE => T | SOME (l,v) => P v) /\
 (case iteration.di_missing_neighbor of NONE => T | SOME v => P v) /\
 (!a b. P a /\ P b ==> P (join a b)) /\
 (!i a. P a ==> P (transfer ctx i a)) /\
 (!src dst a. P a ==> P (edge ctx src dst a)) /\
 cfg = cfg_analyze fn /\
 initial = init_df_state bottom (fn_labels fn) /\
 process = df_process_block_with iteration dir bottom join transfer edge ctx
   entry cfg fn.fn_blocks /\
 changed = (λlbl old new. df_boundary bottom new lbl <> df_boundary bottom old lbl) /\
 deps = (case dir of Forward => cfg_succs_of cfg | Backward => cfg_preds_of cfg) /\
 initial_queue =
   (if iteration.di_entry_only then
      case fn_entry_label fn of NONE => [] | SOME lbl => [lbl]
    else case dir of Forward => cfg.cfg_dfs_pre | Backward => cfg.cfg_dfs_post) /\
 (?n. FST (FUNPOW (wl_step changed process deps) n (initial_queue,initial)) = []) ==>
 (!lbl idx. P (df_at bottom
    (df_analyze_with iteration dir bottom join transfer edge ctx entry fn) lbl idx)) /\
 (!lbl. P (df_boundary bottom
    (df_analyze_with iteration dir bottom join transfer edge ctx entry fn) lbl))
Proof
 strip_tac >>
 `df_values_valid P (df_analyze_with iteration dir bottom join transfer edge ctx entry fn)`
   suffices_by
    (simp[df_values_valid_def, df_at_def, df_boundary_def] >>
     rpt strip_tac >> CASE_TAC >> simp[] >> metis_tac[]) >>
 simp_tac bool_ss [df_analyze_with_def, LET_THM] >>
 simp[GSYM venomInstTheory.fn_labels_def] >>
 match_mp_tac df_populate_values_valid >>
 simp[] >>
 `df_values_valid P (SND (wl_iterate changed process deps initial_queue initial))`
   suffices_by fs[] >>
 qspecl_then [`changed`, `process`, `deps`, `initial_queue`, `initial`,
              `λp. df_values_valid P (SND p)`]
   mp_tac wl_iterate_exit_invariant >>
 impl_tac
 >- (conj_tac >- metis_tac[] >>
     conj_tac
     >- (simp[df_values_valid_def, init_df_state_def] >>
         metis_tac[foldl_fempty_val]) >>
     rpt strip_tac >>
     Cases_on `p` >> Cases_on `q` >> gvs[worklistDefsTheory.wl_step_def] >>
     IF_CASES_TAC >> simp[] >>
     irule df_process_values_valid >> metis_tac[]) >>
 simp[]
QED

Definition cse_sources_valid_def:
 cse_sources_valid fn a <=>
  !e src. (?xs. FLOOKUP (avail_unwrap a) e = SOME xs /\ MEM src xs) ==>
    MEM src (fn_insts fn) /\
    avail_source_birth (dfg_build_function fn) e src src
End

Theorem cse_sources_valid_bottom:
 cse_sources_valid fn NONE /\ cse_sources_valid fn (SOME avail_empty)
Proof
 simp[cse_sources_valid_def, avail_unwrap_def, avail_empty_def]
QED

Theorem cse_sources_valid_meet:
 !a b. cse_sources_valid fn a /\ cse_sources_valid fn b ==>
 cse_sources_valid fn (avail_meet_opt a b)
Proof
 Cases >> Cases >>
 simp[avail_meet_opt_def, cse_sources_valid_def, avail_unwrap_def,
      avail_meet_two_source_member] >> metis_tac[]
QED

Theorem cse_sources_valid_transfer:
 !i a. cse_sources_valid fn a ==>
 cse_sources_valid fn (cse_guarded_avail_transfer fn (dfg_build_function fn) i a)
Proof
 rpt gen_tac >> simp[cse_guarded_avail_transfer_def] >>
 IF_CASES_TAC >> simp[] >>
 Cases_on `a` >>
 simp[cse_sources_valid_def, avail_transfer_opt_def, avail_unwrap_def,
      avail_empty_def, avail_transfer_inst_source_member,
      avail_source_birth_def] >>
 rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem cse_avail_analyze_sources_valid:
 !fn. wf_function fn ==>
 (!lbl idx. cse_sources_valid fn (df_at NONE (avail_analyze fn) lbl idx)) /\
 (!lbl. cse_sources_valid fn (df_boundary NONE (avail_analyze fn) lbl))
Proof
 gen_tac >> disch_tac >>
 simp_tac bool_ss [avail_analyze_def, LET_THM,
                   GSYM cse_guarded_avail_analyze] >>
 irule df_analyze_with_values_valid >>
 simp[cse_sources_valid_bottom, cse_sources_valid_meet,
      cse_sources_valid_transfer, avail_edge_transfer_def] >>
 reverse conj_tac
 >- (Cases_on `fn_entry_label fn` >> simp[cse_sources_valid_bottom]) >>
 `df_process_block_with
   <|di_missing_neighbor := SOME (SOME avail_empty); di_overwrite := T;
     di_entry_only := T|> Forward NONE avail_meet_opt
   (cse_guarded_avail_transfer fn) avail_edge_transfer (dfg_build_function fn)
   (OPTION_MAP (λl. (l,SOME avail_empty)) (fn_entry_label fn))
   (cfg_analyze fn) fn.fn_blocks = avail_overwrite_process fn` by
   (simp[avail_overwrite_process_def] >> irule df_process_block_transfer_cong >>
    simp[cse_guarded_avail_transfer_def]) >>
 simp[avail_overwrite_terminates]
QED

Theorem cse_avail_source_provenance:
 !fn lbl idx e xs src.
 wf_function fn /\
 FLOOKUP (avail_unwrap (df_at NONE (avail_analyze fn) lbl idx)) e = SOME xs /\
 MEM src xs ==>
 MEM src (fn_insts fn) /\
 avail_source_birth (dfg_build_function fn) e src src
Proof
 rpt strip_tac >> drule cse_avail_analyze_sources_valid >>
 simp[cse_sources_valid_def] >> metis_tac[]
QED

Theorem cse_avail_get_source_provenance:
 !fn lbl idx e src.
 wf_function fn /\
 avail_get_source (avail_unwrap (df_at NONE (avail_analyze fn) lbl idx)) e = SOME src ==>
 MEM src (fn_insts fn) /\
 avail_source_birth (dfg_build_function fn) e src src
Proof
 rpt gen_tac >> simp[avail_get_source_def, AllCaseEqs()] >>
 rpt strip_tac >> gvs[] >>
 metis_tac[cse_avail_source_provenance, listTheory.MEM]
QED
