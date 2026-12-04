Theory functionInlinerSiteReplayResumeMaps
Ancestors
  functionInlinerSiteRun functionInlinerSiteRel o1LowerDloadRelocationKernel
  o1LowerDloadJointRelation o1LowerDloadJointPop o1LowerDloadOccurrence finite_map pred_set

Theorem inl_replay_memory_submap:
  inl_site_memory_agree sites dyn lo mask sm tm /\
  sites0 SUBMAP sites /\ dyn0 SUBMAP dyn ==>
  inl_site_memory_agree sites0 dyn0 lo mask sm tm
Proof
  simp[inl_site_memory_agree_def, ld_memory_agree_def] >>
  metis_tac[FLOOKUP_SUBMAP]
QED

(* A flattened return restores the source caller's FMP but keeps the target
   FMP. Retain the source bounds from the saved snapshot and the target
   bounds from the live map. *)
