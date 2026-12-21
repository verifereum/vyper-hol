Theory o2WalkBlockCfg
Ancestors
  venomInst venomWf list pred_set

Theorem walk_block_relation_cfg:
  LIST_REL R src.fn_blocks dst.fn_blocks /\
  (!b b'. R b b' ==> b'.bb_label = b.bb_label /\
                     set (bb_succs b') = set (bb_succs b)) ==>
  fn_cfg_edge dst = fn_cfg_edge src
Proof
  strip_tac >>
  simp[FUN_EQ_THM, fn_cfg_edge_def] >>
  rpt gen_tac >> eq_tac >> strip_tac
  >- (drule_all LIST_REL_MEM_IMP_R >> metis_tac[]) >>
  drule_all LIST_REL_MEM_IMP >> metis_tac[]
QED
