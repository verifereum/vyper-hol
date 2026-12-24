Theory cfgReachEmit
Ancestors
  cfgTransform cfgDefs cfgHelpers venomInst dfHelperDefs finite_map list
(* These definitions repeat fn_succ and reachable for emission only. *)

Definition fn_succ_lookup_def:
  fn_succ_lookup fn a b =
    case lookup_block a fn.fn_blocks of
      NONE => F
    | SOME bb => MEM b (bb_succs bb)
End

Definition reachable_dfs_def:
  reachable_dfs fn label =
    case fn_entry_label fn of
      NONE => F
    | SOME entry =>
        let succs = FOLDR (\bb m. m |+ (bb.bb_label, bb_succs bb))
                         FEMPTY fn.fn_blocks in
        MEM label (SND (dfs_pre_walk succs [] entry))
End

Theorem fn_succ_lookup_equation:
  fn_succ fn a b = fn_succ_lookup fn a b
Proof
  rw[fn_succ_def, fn_succ_lookup_def] >>
  Cases_on `lookup_block a fn.fn_blocks` >> simp[]
QED

Triviality first_block_successors:
  fmap_lookup_list
    (FOLDR (\bb m. m |+ (bb.bb_label, bb_succs bb)) FEMPTY bbs) label =
  (case lookup_block label bbs of
     NONE => []
   | SOME bb => bb_succs bb)
Proof
  Induct_on `bbs` >>
  simp[lookup_block_def, FIND_thm, fmap_lookup_list_def, FLOOKUP_UPDATE] >>
  rw[] >> gvs[fmap_lookup_list_def, lookup_block_def]
QED

Theorem reachable_dfs_equation:
  reachable fn label = reachable_dfs fn label
Proof
  simp[reachable_def, reachable_dfs_def] >>
  Cases_on `fn_entry_label fn` >> simp[] >>
  `fn_succ fn = (\a b. MEM b (fmap_lookup_list
    (FOLDR (\bb m. m |+ (bb.bb_label, bb_succs bb)) FEMPTY fn.fn_blocks) a))`
    by (simp[FUN_EQ_THM, fn_succ_lookup_equation, fn_succ_lookup_def,
             first_block_successors] >> rpt gen_tac >> CASE_TAC >> simp[]) >>
  pop_assum SUBST1_TAC >>
  metis_tac[dfs_pre_walk_complete, dfs_pre_walk_sound_thm]
QED
