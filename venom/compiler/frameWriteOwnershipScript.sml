Theory frameWriteOwnership
Ancestors
  concretizeLayoutCutSafe o1SafeUpto o1SafeUptoOf concretizePtrRow
  frameReadOwnership frameActivationSeparation frameDemandOwnership
  frameJointDemand frameJointTransition ptrDiscipline memLocDefs
  finite_map list pred_set arithmetic

Theorem access_ok_write_site:
  access_ok lo G fn inst s /\ ~in_revert_forward fn s /\ lo <= byte /\
  byte IN range_bytes (source_memory_write_ranges inst s) ==>
  ?ops v b sz. mem_write_ops inst = SOME ops /\ ops.iao_ofst = Var v /\
    FLOOKUP G v = SOME (b,sz) /\ b <= byte /\ byte < b + sz
Proof
  simp[access_ok_def, range_bytes_def] >> rpt strip_tac >>
  `len <> 0 /\ lo < off + len` by decide_tac >> gvs[] >>
  qpat_x_assum `!off len. MEM (off,len) (source_memory_write_ranges inst s) /\ _ ==> _`
    (qspecl_then [`off`,`len`] mp_tac) >> simp[] >>
  strip_tac >> qexistsl_tac [`ops`,`v`,`b`,`sz`] >> simp[]
QED

Theorem joint_writes_source_subset:
  joint_transition C
    (JointConfig stk PG G tn fn inst s oms om hs h) ev q' ==>
  joint_writes (JointConfig stk PG G tn fn inst s oms om hs h) ev SUBSET
    range_bytes (source_memory_write_ranges inst s)
Proof
  strip_tac >> drule joint_transition_label_cases >> strip_tac >>
  gvs[joint_writes_def]
  >- simp[step_writes_source_subset]
  >- simp[step_writes_source_subset] >>
  gvs[joint_transition_return] >> simp[step_writes_source_subset]
QED

Theorem joint_write_owner_identity_upto:
  joint_config_reachable vs0 C
    (JointConfig stk PG G tn fn inst s oms om hs h) /\
  vs0.vs_allocas = FEMPTY /\ (ctx_has_dalloca C ==> ptr_discipline_upto_of F fn_concretize_ptr_ok lo ncut C vs0 /\ gas_cut ncut vs0 s) /\
  joint_transition C
    (JointConfig stk PG G tn fn inst s oms om hs h) ev q' /\
  access_ok lo G fn inst s /\ ~in_revert_forward fn s /\
  lo <= byte /\
  byte IN joint_writes (JointConfig stk PG G tn fn inst s oms om hs h) ev /\
  activation_cache (JointConfig stk PG G tn fn inst s oms om hs h)
    d owner aid (b,sz) /\ b <= byte /\ byte < b + sz ==>
  ?ops v. mem_write_ops inst = SOME ops /\ ops.iao_ofst = Var v /\
    FLOOKUP G v = SOME (b,sz)
Proof
  strip_tac >>
  `byte IN range_bytes (source_memory_write_ranges inst s)` by
    (drule joint_writes_source_subset >> simp[SUBSET_DEF] >> metis_tac[]) >>
  drule_all access_ok_write_site >> strip_tac >>
  rename1 `FLOOKUP G v = SOME (b0,sz0)` >>
  `ctx_has_dalloca C ==> FST (b0,sz0) < w2n vs0.vs_initial_fmp` by
    (strip_tac >> `ptr_discipline_upto_of F fn_concretize_ptr_ok lo ncut C vs0 /\ gas_cut ncut vs0 s` by metis_tac[] >>
     drule_all joint_config_cache_below_upto >> simp[] >> decide_tac) >>
  drule_all joint_provenance_activation_owner_upto >> strip_tac >>
  `d = d' /\ owner = owner' /\ aid = aid' /\ b = b0 /\ sz = sz0` by
    (irule joint_activation_cache_byte_unique >>
     (conj_tac >- (qexists_tac `byte` >> simp[])) >>
     goal_assum (drule_at (Pat `joint_config_reachable _ _ _`)) >>
     simp[]) >>
  gvs[] >> metis_tac[]
QED

Theorem joint_write_owner_identity:
  joint_config_reachable vs0 C
    (JointConfig stk PG G tn fn inst s oms om hs h) /\
  vs0.vs_allocas = FEMPTY /\ (ctx_has_dalloca C ==> ptr_discipline F lo C vs0) /\
  joint_transition C
    (JointConfig stk PG G tn fn inst s oms om hs h) ev q' /\
  access_ok lo G fn inst s /\ ~in_revert_forward fn s /\
  lo <= byte /\
  byte IN joint_writes (JointConfig stk PG G tn fn inst s oms om hs h) ev /\
  activation_cache (JointConfig stk PG G tn fn inst s oms om hs h)
    d owner aid (b,sz) /\ b <= byte /\ byte < b + sz ==>
  ?ops v. mem_write_ops inst = SOME ops /\ ops.iao_ofst = Var v /\
    FLOOKUP G v = SOME (b,sz)
Proof
  metis_tac[joint_write_owner_identity_upto, ptr_discipline_upto_whole, gas_cut_whole,
    ptr_discipline_upto_implies_of,
    MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] ptr_discipline_upto_of_mono)
      (Q.GENL [`P`,`fn`] fn_ptr_ok_concretize_ptr_ok)]
QED
