Theory functionInlinerSiteReachSavedLedger
Ancestors
  functionInlinerSiteReachCalls functionInlinerSiteReachSync
  functionInlinerSiteRun o1LowerDloadOccurrence o1LowerDloadJointRelation
  finite_map pred_set list

(* One entry per real target frame, including the coframe (if any) that
   shares its activation. Maps in an entry belong to the time of its call. *)
Definition inl_reach_saved_ledger_def:
  (inl_reach_saved_ledger vs C C' lo D site stk U susp tstk sites dyn [] <=>
    stk = [] /\ U = [] /\ susp = [] /\ tstk = []) /\
  (inl_reach_saved_ledger vs C C' lo D site stk U susp tstk sites dyn
     ((p,q,v)::L) <=>
    inl_reach_aligned vs C C' lo D site p q v /\
    p.rc_inst.inst_opcode = INVOKE /\ wf_function p.rc_fn /\
    (v.rw_frame.if_fn = site.site_caller /\ v.rw_coframes = [] ==>
      ~(v.rw_frame.if_state.vs_current_bb = site.site_block.bb_label /\
        v.rw_frame.if_state.vs_inst_idx = site.site_index)) /\
    q.rc_inst.inst_outputs = MAP v.rw_frame.if_var p.rc_inst.inst_outputs /\
    ALL_DISTINCT p.rc_inst.inst_outputs /\ INJ v.rw_frame.if_var UNIV UNIV /\
    (!g x k. MEM g v.rw_coframes /\ MEM x p.rc_inst.inst_outputs /\
             k IN FDOM g.if_state.vs_vars ==> g.if_var k <> v.rw_frame.if_var x) /\
    stk = inl_reach_call_frame p::p.rc_stack /\
    U = inl_reach_call_occ v::v.rw_occ_stack /\
    susp = (v.rw_frame,v.rw_coframes,v.rw_activation)::v.rw_suspended /\
    tstk = inl_reach_call_frame q::q.rc_stack /\
    v.rw_sites = DRESTRICT sites {id | MEM (FST id) (MAP (\u. u.of_owner) U)} /\
    v.rw_dyn SUBMAP dyn /\
    inl_reach_saved_ledger vs C C' lo D site
      (DROP (LENGTH v.rw_coframes) p.rc_stack)
      (DROP (LENGTH v.rw_coframes) v.rw_occ_stack)
      v.rw_suspended q.rc_stack v.rw_sites v.rw_dyn L)
Termination
  WF_REL_TAC `measure (\(vs,C,C',lo,D,site,stk,U,susp,tstk,sites,dyn,L). LENGTH L)` >>
  simp[]
End

Theorem inl_reach_aligned_site_owners[local]:
  inl_reach_aligned vs C C' lo D site s t w ==>
  ~MEM w.rw_owner (MAP (\u. u.of_owner) w.rw_occ_stack) /\
  (!id. id IN FDOM w.rw_sites ==>
    MEM (FST id) (w.rw_owner::MAP (\u. u.of_owner) w.rw_occ_stack))
Proof
  simp[inl_reach_aligned_def, inl_site_boundary_def,
       occurrence_annotation_ok_def, ld_joint_erasure_def] >> metis_tac[]
QED

Theorem inl_reach_return_site_projection[local]:
  inl_reach_aligned vs C C' lo D site s t w ==>
  DRESTRICT w.rw_sites {id | MEM (FST id) (MAP (\u. u.of_owner) w.rw_occ_stack)} =
  DRESTRICT w.rw_sites {id | FST id <> w.rw_owner}
Proof
  disch_then (strip_assume_tac o MATCH_MP inl_reach_aligned_site_owners) >>
  simp[FLOOKUP_EXT, FUN_EQ_THM, FLOOKUP_DRESTRICT] >> gen_tac >>
  Cases_on `FLOOKUP w.rw_sites x` >> simp[] >>
  `x IN FDOM w.rw_sites` by fs[flookup_thm] >>
  first_x_assum (drule_then mp_tac) >> simp[] >> metis_tac[]
QED

Theorem inl_reach_saved_ledger_push:
  inl_reach_aligned vs C C' lo D site p q v /\
  p.rc_inst.inst_opcode = INVOKE /\ wf_function p.rc_fn /\
  (v.rw_frame.if_fn = site.site_caller /\ v.rw_coframes = [] ==>
    ~(v.rw_frame.if_state.vs_current_bb = site.site_block.bb_label /\
      v.rw_frame.if_state.vs_inst_idx = site.site_index)) /\
  q.rc_inst.inst_outputs = MAP v.rw_frame.if_var p.rc_inst.inst_outputs /\
  ALL_DISTINCT p.rc_inst.inst_outputs /\ INJ v.rw_frame.if_var UNIV UNIV /\
  (!g x k. MEM g v.rw_coframes /\ MEM x p.rc_inst.inst_outputs /\
           k IN FDOM g.if_state.vs_vars ==> g.if_var k <> v.rw_frame.if_var x) /\
  inl_reach_saved_ledger vs C C' lo D site
    (DROP (LENGTH v.rw_coframes) p.rc_stack)
    (DROP (LENGTH v.rw_coframes) v.rw_occ_stack)
    v.rw_suspended q.rc_stack v.rw_sites v.rw_dyn L ==>
  inl_reach_saved_ledger vs C C' lo D site
    (inl_reach_call_frame p::p.rc_stack) (inl_reach_call_occ v::v.rw_occ_stack)
    ((v.rw_frame,v.rw_coframes,v.rw_activation)::v.rw_suspended)
    (inl_reach_call_frame q::q.rc_stack) v.rw_sites v.rw_dyn ((p,q,v)::L)
Proof
  strip_tac >> drule_then strip_assume_tac inl_reach_aligned_site_owners >>
  `DRESTRICT v.rw_sites {id | MEM (FST id)
      (MAP (\u. u.of_owner) (inl_reach_call_occ v::v.rw_occ_stack))} = v.rw_sites` by
    (simp[inl_reach_call_occ_def, FLOOKUP_EXT, FUN_EQ_THM, FLOOKUP_DRESTRICT] >>
     gen_tac >> Cases_on `x IN FDOM v.rw_sites`
     >- (first_x_assum (drule_then mp_tac) >> simp[]) >>
     `FLOOKUP v.rw_sites x = NONE` by fs[flookup_thm] >> simp[]) >>
  rw[Once inl_reach_saved_ledger_def, SUBMAP_REFL] >> metis_tac[]
QED

Theorem inl_reach_saved_ledger_child[local]:
  inl_reach_aligned vs C C' lo D site s t w /\ w.rw_coframes = [] /\
  w.rw_suspended = (f,fs,a)::susp ==>
  inl_target_call C' a w.rw_activation
Proof
  strip_tac >> fs[inl_reach_aligned_def, inl_site_boundary_def] >>
  fs[Once inl_saved_activations_def]
QED

(* Read the original caller boundary at its original maps. The only
   information needed from the child is the call link and the surviving map. *)
Theorem inl_reach_saved_ledger_restore[local]:
  inl_reach_aligned vs C C' lo D site p q v /\
  p.rc_inst.inst_opcode = INVOKE /\ wf_function p.rc_fn /\
  (v.rw_frame.if_fn = site.site_caller /\ v.rw_coframes = [] ==>
    ~(v.rw_frame.if_state.vs_current_bb = site.site_block.bb_label /\
      v.rw_frame.if_state.vs_inst_idx = site.site_index)) /\
  q.rc_inst.inst_outputs = MAP v.rw_frame.if_var p.rc_inst.inst_outputs /\
  ALL_DISTINCT p.rc_inst.inst_outputs /\ INJ v.rw_frame.if_var UNIV UNIV /\
  (!g x k. MEM g v.rw_coframes /\ MEM x p.rc_inst.inst_outputs /\
           k IN FDOM g.if_state.vs_vars ==> g.if_var k <> v.rw_frame.if_var x) /\
  s.rc_stack = inl_reach_call_frame p::p.rc_stack /\
  t.rc_stack = inl_reach_call_frame q::q.rc_stack /\
  w.rw_occ_stack = inl_reach_call_occ v::v.rw_occ_stack /\
  w.rw_suspended = (v.rw_frame,v.rw_coframes,v.rw_activation)::v.rw_suspended /\
  inl_target_call C' v.rw_activation w.rw_activation /\
  DRESTRICT w.rw_sites {id | FST id <> w.rw_owner} = v.rw_sites /\
  v.rw_dyn SUBMAP w.rw_dyn ==>
  inl_reach_return_snapshot vs C C' lo D site s t w
    (inl_reach_call_frame q) q.rc_stack (inl_reach_call_frame p) p.rc_stack
    (inl_reach_call_occ v) v.rw_occ_stack
    v.rw_frame v.rw_coframes v.rw_activation v.rw_suspended v.rw_dyn
Proof
  simp[inl_reach_aligned_def, inl_site_boundary_def, inl_reach_active_def] >> strip_tac >>
  simp[inl_reach_return_snapshot_def, LET_THM, inl_reach_call_frame_def,
       inl_reach_call_occ_def, inl_saved_frame_def] >>
  Cases_on `v.rw_coframes` >> fs[]
  >- metis_tac[] >>
  rename1 `v.rw_coframes = g::gs` >> Cases_on `gs` >> fs[] >>
  gvs[inl_saved_frame_def] >> metis_tac[]
QED

Theorem inl_reach_saved_ledger_snapshot:
  inl_reach_aligned vs C C' lo D site s t w /\ w.rw_coframes = [] /\
  inl_reach_saved_ledger vs C C' lo D site s.rc_stack w.rw_occ_stack
    w.rw_suspended t.rc_stack w.rw_sites w.rw_dyn L /\
  t.rc_stack = tf::tstk ==>
  ?p q v L0. L = (p,q,v)::L0 /\ tf = inl_reach_call_frame q /\ tstk = q.rc_stack /\
    v.rw_sites = DRESTRICT w.rw_sites {id | FST id <> w.rw_owner} /\
    inl_reach_return_snapshot vs C C' lo D site s t w tf tstk
      (inl_reach_call_frame p) p.rc_stack (inl_reach_call_occ v) v.rw_occ_stack
      v.rw_frame v.rw_coframes v.rw_activation v.rw_suspended v.rw_dyn /\
    inl_reach_saved_ledger vs C C' lo D site
      (DROP (LENGTH v.rw_coframes) p.rc_stack)
      (DROP (LENGTH v.rw_coframes) v.rw_occ_stack)
      v.rw_suspended q.rc_stack v.rw_sites v.rw_dyn L0
Proof
  strip_tac >> Cases_on `L` >- fs[inl_reach_saved_ledger_def] >>
  rename1 `h::L0` >> PairCases_on `h` >> rename1 `(p,q,v)::L0` >>
  qhdtm_x_assum `inl_reach_saved_ledger`
    (strip_assume_tac o REWRITE_RULE [inl_reach_saved_ledger_def]) >>
  `v.rw_sites = DRESTRICT w.rw_sites {id | FST id <> w.rw_owner}` by
    metis_tac[inl_reach_return_site_projection] >>
  `inl_target_call C' v.rw_activation w.rw_activation` by
    metis_tac[inl_reach_saved_ledger_child] >>
  `tf = inl_reach_call_frame q /\ tstk = q.rc_stack` by metis_tac[CONS_11] >>
  qpat_x_assum `tf = _` SUBST_ALL_TAC >> qpat_x_assum `tstk = _` SUBST_ALL_TAC >>
  qexistsl_tac [`p`,`q`,`v`,`L0`] >> rpt conj_tac >>
  (REFL_TAC ORELSE first_assum ACCEPT_TAC ORELSE
   (irule inl_reach_saved_ledger_restore >> metis_tac[]))
QED
