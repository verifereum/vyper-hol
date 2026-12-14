Theory asmOptOutputLocalJumps
Ancestors
  asmOptimizer asmWf asmIR list rich_list pair

(* Keep the pushes visible so the normalized subsequence also tracks references. *)
Overload out_mask[local] = ``\b i. case i of
    AsmOp _ => AsmOp ""
  | AsmPushLabel _ => if b then AsmOp "" else i
  | _ => i``
Overload out_shell_f[local] = rhs (concl (SIMP_CONV (srw_ss()) [] ``MAP (out_mask F)``))
Overload out_keep[local] = ``\i. case i of
    AsmLabel _ => T | _ => is_data_inst i``

Overload out_views[local] = ``\p q.
  sublist (out_shell_f q) (out_shell_f p) /\
  FILTER out_keep q = FILTER out_keep p``

Triviality merge_iszero_pairs_output_views:
  !p. out_views p (FST (merge_iszero_pairs p))
Proof
  `!p. let q = FST (merge_iszero_pairs p) in out_views p q` suffices_by simp[] >>
  recInduct merge_iszero_pairs_ind >>
  rpt conj_tac >> simp[Once merge_iszero_pairs_def, ELIM_UNCURRY, sublist_refl] >>
  rpt gen_tac >> strip_tac >> IF_CASES_TAC
  >- (gvs[is_data_inst_def] >> irule sublist_trans >>
      qexists_tac `out_shell_f (x::rest)` >>
      simp[GSYM sublist_cons] >>
      ntac 2 (irule sublist_cons_include) >> simp[sublist_refl]) >>
  gvs[GSYM sublist_cons]
QED

Triviality merge_iszero_jumpi_output_views:
  !p. out_views p (FST (merge_iszero_jumpi p))
Proof
  `!p. let q = FST (merge_iszero_jumpi p) in out_views p q` suffices_by simp[] >>
  recInduct merge_iszero_jumpi_ind >>
  rpt conj_tac >> simp[Once merge_iszero_jumpi_def, ELIM_UNCURRY, sublist_refl] >>
  rpt gen_tac >> strip_tac >> IF_CASES_TAC
  >- (gvs[is_data_inst_def] >> ntac 2 (irule sublist_cons_include) >> simp[]) >>
  gvs[GSYM sublist_cons]
QED

Theorem merge_iszero_output_views:
  !p. out_views p (FST (merge_iszero p))
Proof
  simp[merge_iszero_def, ELIM_UNCURRY] >> gen_tac >>
  qspec_then `p` strip_assume_tac (SIMP_RULE (srw_ss()) [] merge_iszero_pairs_output_views) >>
  qspec_then `FST (merge_iszero_pairs p)` strip_assume_tac
    (SIMP_RULE (srw_ss()) [] merge_iszero_jumpi_output_views) >>
  simp[] >> metis_tac[sublist_trans]
QED

Triviality jump_to_next_keep:
  asm_jump_to_next a b c ==> ~out_keep a /\ ~out_keep b
Proof
  Cases_on `a` >> Cases_on `c` >> simp[asm_jump_to_next_def, is_data_inst_def] >>
  disch_tac >> gvs[is_data_inst_def]
QED

Theorem prune_inefficient_jumps_output_views:
  !p. out_views p (FST (prune_inefficient_jumps p))
Proof
  `!p. let q = FST (prune_inefficient_jumps p) in out_views p q` suffices_by simp[] >>
  recInduct prune_inefficient_jumps_ind >>
  rpt conj_tac >> simp[Once prune_inefficient_jumps_def, ELIM_UNCURRY, sublist_refl] >>
  rpt gen_tac >> strip_tac >> IF_CASES_TAC
  >- (drule_then strip_assume_tac jump_to_next_keep >>
      gvs[] >> ntac 2 (irule sublist_cons_include) >> simp[]) >>
  gvs[GSYM sublist_cons]
QED

(* The rewrite replaces two opcodes and drops the first label push from
   the masked window. Only that push needs a separate filter check. *)
Triviality jumpi_over_jump_mask:
  asm_jumpi_over_jump a b c d e ==>
    b = AsmOp "JUMPI" /\ d = AsmOp "JUMP" /\ ~out_keep a
Proof
  Cases_on `a` >> Cases_on `e` >> simp[asm_jumpi_over_jump_def, is_data_inst_def]
QED

Theorem optimize_inefficient_jumps_output_views:
  !p. out_views p (FST (optimize_inefficient_jumps p))
Proof
  `!p. let q = FST (optimize_inefficient_jumps p) in out_views p q` suffices_by simp[] >>
  recInduct optimize_inefficient_jumps_ind >>
  rpt conj_tac >> simp[Once optimize_inefficient_jumps_def, ELIM_UNCURRY, sublist_refl] >>
  rpt gen_tac >> strip_tac >> IF_CASES_TAC
  >- (drule_then strip_assume_tac jumpi_over_jump_mask >>
      gvs[is_data_inst_def] >> irule sublist_cons_include >> simp[]) >>
  gvs[GSYM sublist_cons]
QED
