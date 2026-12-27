Theory basePtrConvergenceOrbit
Ancestors
  basePtrConvergenceTransfer basePtrConvergenceOrder basePtrDefs
  basePtrProofs allocaRemapSSA venomWf venomInst finite_map list pred_set dfIterateProofs arithmetic
  venomFnInstsProofs dfgCorrectnessProof

Theorem inst_output_member:
  inst_output i = SOME out ==> MEM out i.inst_outputs
Proof
  simp[inst_output_def, AllCaseEqs()] >> strip_tac >> simp[]
QED

Theorem ssa_unique_writers:
  ssa_form fn ==> bp_unique_writers (fn_insts fn)
Proof
  simp[bp_unique_writers_def] >>
  metis_tac[allocaRemapSSATheory.ssa_unique_output, bp_inst_output_member]
QED

Definition bp_vars_def:
  bp_vars insts = set (FLAT (MAP (\i. i.inst_outputs) insts))
End

Definition bp_allocs_def:
  bp_allocs insts = IMAGE (\i. Allocation i.inst_id) (set insts)
End

Definition bp_inv_def:
  bp_inv insts r <=>
    bp_map_wf (bp_vars insts) (bp_allocs insts) r /\ bp_history insts r
End

Theorem bp_inv_empty[simp]:
  bp_inv insts FEMPTY
Proof
  simp[bp_inv_def, bp_history_def, bp_get_ptrs_def]
QED

Theorem bp_inst_support:
  MEM i insts ==>
  (!out. bp_inst_output i = SOME out ==> out IN bp_vars insts) /\
  Allocation i.inst_id IN bp_allocs insts
Proof
  simp[bp_vars_def, bp_allocs_def, MEM_FLAT, MEM_MAP] >>
  metis_tac[bp_inst_output_member]
QED

Theorem bp_inv_handle:
  MEM i insts /\ bp_map_wf (bp_vars insts) (bp_allocs insts) r ==>
  bp_map_wf (bp_vars insts) (bp_allocs insts) (SND (bp_handle_inst r i)) /\
  bp_map_le r (SND (bp_handle_inst r i))
Proof
  strip_tac >> irule bp_handle_inst_wf >> metis_tac[bp_inst_support]
QED

Theorem bp_inv_block:
  !is r. EVERY (\i. MEM i insts) is /\ bp_map_wf (bp_vars insts) (bp_allocs insts) r ==>
    bp_map_wf (bp_vars insts) (bp_allocs insts) (SND (bp_process_block r is)) /\
    bp_map_le r (SND (bp_process_block r is))
Proof
  Induct >- simp[bp_process_block_def] >> rpt gen_tac >> simp[] >> strip_tac >>
  drule_all bp_inv_handle >> strip_tac >>
  first_x_assum (qspec_then `SND (bp_handle_inst r h)` mp_tac) >> simp[] >>
  strip_tac >>
  Cases_on `bp_handle_inst r h` >> rename1 `bp_handle_inst r h = (c,r1)` >>
  Cases_on `bp_process_block r1 is` >>
  gvs[bp_process_block_def] >> metis_tac[bp_map_le_trans]
QED

Theorem bp_find_some_mem:
  !ls P x. FIND P ls = SOME x ==> MEM x ls /\ P x
Proof
  Induct >> simp[FIND_thm] >> rpt gen_tac >>
  Cases_on `P h` >> simp[] >> strip_tac >> gvs[] >> metis_tac[]
QED

Theorem bp_inv_pass_aux:
  !order r. bp_map_wf (bp_vars (fn_insts fn)) (bp_allocs (fn_insts fn)) r ==>
    bp_map_wf (bp_vars (fn_insts fn)) (bp_allocs (fn_insts fn)) (SND (bp_one_pass_aux fn r order)) /\
    bp_map_le r (SND (bp_one_pass_aux fn r order))
Proof
  Induct >- simp[bp_one_pass_aux_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `FIND (\bb. bb.bb_label = h) fn.fn_blocks` >>
  simp[bp_one_pass_aux_def] >>
  rename1 `FIND _ _ = SOME bb` >>
  `MEM bb fn.fn_blocks` by metis_tac[bp_find_some_mem] >>
  `EVERY (\i. MEM i (fn_insts fn)) bb.bb_instructions` by
    (simp[EVERY_MEM, fn_insts_def] >> metis_tac[venomFnInstsProofsTheory.mem_fn_insts_blocks]) >>
  drule_all bp_inv_block >> strip_tac >>
  first_x_assum (qspec_then `SND (bp_process_block r bb.bb_instructions)` mp_tac) >>
  simp[] >> strip_tac >>
  Cases_on `bp_process_block r bb.bb_instructions` >>
  rename1 `bp_process_block r bb.bb_instructions = (c,r1)` >>
  Cases_on `bp_one_pass_aux fn r1 order` >>
  gvs[] >> metis_tac[bp_map_le_trans]
QED

Theorem bp_one_pass_inv:
  bp_map_wf (bp_vars (fn_insts fn)) (bp_allocs (fn_insts fn)) r ==>
  bp_map_wf (bp_vars (fn_insts fn)) (bp_allocs (fn_insts fn)) (SND (bp_one_pass fn order r))
Proof
  simp[bp_one_pass_def] >> metis_tac[bp_inv_pass_aux]
QED

Theorem bp_one_pass_growth:
  bp_map_wf (bp_vars (fn_insts fn)) (bp_allocs (fn_insts fn)) r ==>
  bp_map_le r (SND (bp_one_pass fn order r))
Proof
  simp[bp_one_pass_def] >> metis_tac[bp_inv_pass_aux]
QED

Theorem bp_inv_rank_bound:
  bp_map_wf (bp_vars insts) (bp_allocs insts) r ==>
  bp_map_rank r <= CARD (bp_vars insts) * (1 + 2 * CARD (bp_allocs insts))
Proof
  strip_tac >> irule bp_map_rank_bound >>
  gvs[bp_vars_def, bp_allocs_def]
QED

Theorem bp_pass_iterate_fixpoint:
  SND (bp_one_pass fn order
    (df_iterate (\r. SND (bp_one_pass fn order r)) FEMPTY)) =
    df_iterate (\r. SND (bp_one_pass fn order r)) FEMPTY
Proof
  ho_match_mp_tac df_iterate_fixpoint_orbit >>
  qexistsl_tac [`bp_map_rank`,
    `CARD (bp_vars (fn_insts fn)) * (1 + 2 * CARD (bp_allocs (fn_insts fn)))`,
    `bp_map_wf (bp_vars (fn_insts fn)) (bp_allocs (fn_insts fn))`] >>
  simp[] >> rpt conj_tac >> rpt strip_tac
  >- (rewrite_tac[GREATER_DEF] >> irule bp_map_rank_strict >> metis_tac[bp_one_pass_growth])
  >- (drule bp_inv_rank_bound >> simp[])
  >> metis_tac[bp_one_pass_inv]
QED

Theorem bp_pass_iterate_orbit:
  ?n. df_iterate (\r. SND (bp_one_pass fn order r)) FEMPTY =
      FUNPOW (\r. SND (bp_one_pass fn order r)) n FEMPTY
Proof
  `bp_map_wf (bp_vars (fn_insts fn)) (bp_allocs (fn_insts fn))
      (df_iterate (\r. SND (bp_one_pass fn order r)) FEMPTY) /\
   ?n. df_iterate (\r. SND (bp_one_pass fn order r)) FEMPTY =
       FUNPOW (\r. SND (bp_one_pass fn order r)) n FEMPTY` suffices_by metis_tac[] >>
  qspecl_then [`\r. SND (bp_one_pass fn order r)`, `bp_map_rank`,
    `CARD (bp_vars (fn_insts fn)) * (1 + 2 * CARD (bp_allocs (fn_insts fn)))`,
    `\r. bp_map_wf (bp_vars (fn_insts fn)) (bp_allocs (fn_insts fn)) r /\
         ?n. r = FUNPOW (\r. SND (bp_one_pass fn order r)) n FEMPTY`]
    mp_tac df_iterate_invariant >>
  disch_then (qspec_then `FEMPTY` mp_tac) >>
  impl_tac >- (simp[] >> rpt conj_tac
  >- (rpt strip_tac >> rewrite_tac[GREATER_DEF] >> irule bp_map_rank_strict >>
      metis_tac[bp_one_pass_growth])
  >- (qexists_tac `0` >> simp[])
  >- (rpt strip_tac >> drule bp_inv_rank_bound >> simp[])
  >> rpt strip_tac
  >- metis_tac[bp_one_pass_inv]
  >> qexists_tac `SUC n` >> simp[FUNPOW_SUC]) >> simp[]
QED

Theorem bp_ptr_from_op_root_in_dfg:
  MAP (\i. i.inst_id) (fn_insts fn) =
    MAP (\i. i.inst_id) (fn_insts base_fn) /\
  bp_ptr_from_op (bp_analyze cfg base_fn) op = SOME p /\
  ptr_base p = Allocation aid ==>
  ?inst. dfg_get_inst_by_id (dfg_build_function fn) aid = SOME inst
Proof
  strip_tac >>
  `bp_map_wf (bp_vars (fn_insts base_fn)) (bp_allocs (fn_insts base_fn))
    (bp_analyze cfg base_fn)` by
    (simp[bp_analyze_def] >>
     qspecl_then [`base_fn`, `cfg.cfg_dfs_pre`] strip_assume_tac
       (GENL [``fn : ir_function``, ``order : string list``] bp_pass_iterate_orbit) >>
     simp[] >>
     qid_spec_tac `n` >> Induct >- simp[bp_map_wf_def, bp_get_ptrs_def] >>
     simp[FUNPOW_SUC, bp_one_pass_inv]) >>
  `Allocation aid IN bp_allocs (fn_insts base_fn)` by
    (Cases_on `op` >> gvs[bp_ptr_from_op_def, AllCaseEqs()] >>
     rename1 `bp_get_ptrs (bp_analyze cfg base_fn) v = [p]` >>
     fs[bp_map_wf_def] >>
     qpat_x_assum `!v. ALL_DISTINCT _ /\ _` (qspec_then `v` mp_tac) >> simp[]) >>
  `MEM aid (MAP (\i. i.inst_id) (fn_insts fn))` by
    (qpat_x_assum `MAP _ _ = MAP _ _` SUBST1_TAC >>
     gvs[bp_allocs_def, MEM_MAP] >> metis_tac[]) >>
  fs[MEM_MAP] >> gvs[] >> drule dfg_build_function_ids_complete >> simp[]
QED
