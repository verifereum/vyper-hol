Theory extendRestoreGeometry
Ancestors
  simplifyCfgMergePaths venomInst arithmetic list rich_list pred_set

val _ = numLib.temp_prefer_num ()

Definition inl_restore_interior_def:
  inl_restore_interior opening a mids closing r =
    if opening = closing then
      TAKE (r - SUC a) (DROP (SUC a) opening.bb_instructions)
    else
      DROP (SUC a) opening.bb_instructions ++
      FLAT (MAP (\bb. bb.bb_instructions) mids) ++
      TAKE r closing.bb_instructions
End

Definition inl_restore_cfg_region_def:
  inl_restore_cfg_region bbs opening mids closing <=>
    let targets = closing.bb_label INSERT set (MAP (\bb. bb.bb_label) mids) in
    opening.bb_label NOTIN targets /\ ~MEM (HD bbs) (closing::mids) /\
    EVERY (\l. l IN targets) (bb_succs opening) /\
    EVERY (\bb. EVERY (\l. l IN targets) (bb_succs bb)) mids /\
    (!bb. MEM bb bbs /\ ~MEM bb (opening::mids) ==>
      EVERY (\l. l NOTIN targets) (bb_succs bb))
End

Definition inl_restore_inside_def:
  inl_restore_inside opening a mids closing r bb k <=>
    if opening = closing then bb = opening /\ a < k /\ k < r
    else (bb = opening /\ a < k) \/ MEM bb mids \/ (bb = closing /\ k < r)
End

Definition inl_restore_chain_label_def:
  inl_restore_chain_label a b l = if l = b then a else l
End

Definition inl_restore_chain_block_def:
  inl_restore_chain_block a b bb =
    scfg_chain_block a b (if bb.bb_label = b.bb_label then a else bb)
End

Definition inl_restore_chain_index_def:
  inl_restore_chain_index a b bb k =
    if bb.bb_label = b.bb_label then LENGTH (FRONT a.bb_instructions) + k else k
End

Definition inl_restore_chain_mids_def:
  inl_restore_chain_mids a b opening mids closing =
    FILTER (\bb. bb.bb_label <> (inl_restore_chain_block a b opening).bb_label /\
                 bb.bb_label <> (inl_restore_chain_block a b closing).bb_label)
      (MAP (inl_restore_chain_block a b) mids)
End
