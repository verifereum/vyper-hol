Theory simplifyCfgMapInvariant
Ancestors
  simplifyCfgInvariant

val try_bypass_preserves_map_predicate = ``
  (!f lm a b g lm'.
    Q f lm /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
    lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
    do_merge_jump f a b lm = SOME (g,lm') ==> Q g lm') ==>
  !succs f lm a.
    Q f lm /\ lookup_block a.bb_label f.fn_blocks = SOME a ==>
    Q (FST (try_bypass f lm a succs)) (FST (SND (try_bypass f lm a succs)))``

val collapse_dfs_preserves_map_predicate_joint = ``
  (!f lm a b g lm'.
    Q f lm /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
    lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
    do_merge_jump f a b lm = SOME (g,lm') ==> Q g lm') /\
  (!f lm lbl next a b.
    Q f lm /\ lookup_block lbl f.fn_blocks = SOME a /\
    lookup_block next f.fn_blocks = SOME b /\ can_merge_blocks f a b ==>
    Q (f with fn_blocks := update_succ_phi_labels next lbl
      (replace_block lbl (merge_blocks a b) (remove_block next f.fn_blocks))
      (bb_succs (merge_blocks a b))) ((b.bb_label,lbl)::lm)) ==>
  (!f lm vis lbl. Q f lm ==>
    Q (FST (collapse_dfs f lm vis lbl)) (FST (SND (collapse_dfs f lm vis lbl)))) /\
  (!f lm vis succs. Q f lm ==>
    Q (FST (collapse_dfs_succs f lm vis succs))
      (FST (SND (collapse_dfs_succs f lm vis succs))))``
