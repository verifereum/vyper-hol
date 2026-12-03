Theory functionInlinerSiteReplayResume
Ancestors
  functionInlinerSiteRun functionInlinerSiteReplayResumeMaps
  o1LowerDloadJointRelation o1LowerDloadOccurrence finite_map pred_set list

(* Keep the already proved call-time boundary, not just its register
   projection. The top snapshot uses exactly the older static owners and a
   dynamic submap. This is indexed by the real source stack: a flattened call
   contributes a snapshot even though it doesn't push a target activation. *)
Definition inl_replay_resume_def:
  (inl_replay_resume vs C C' lo D site active fs suspended [] U sites dyn <=>
     U = [] /\ fs = [] /\ suspended = []) /\
  (inl_replay_resume vs C C' lo D site active fs suspended (cf::stk) U sites dyn <=>
     ?u Us before k B oms om hs h f0 fs0 a0 ss0 sites0 dyn0.
       U = u::Us /\ before.t_var = cf.cf_tvar /\
       sites0 = DRESTRICT sites {id | MEM (FST id) (MAP (\u. u.of_owner) U)} /\
       dyn0 SUBMAP dyn /\
       inl_site_boundary vs C C' lo D site
         (JointConfig stk cf.cf_params cf.cf_prov before cf.cf_fn cf.cf_inst cf.cf_state oms om hs h)
         k u.of_owner Us B u.of_params u.of_prov f0 fs0 a0 ss0 sites0 dyn0 /\
       (if fs = [] then suspended = (f0,fs0,a0)::ss0 /\
            a0.ia_inst.inst_outputs = MAP f0.if_var cf.cf_inst.inst_outputs /\
            ~(fs0 = [] /\ f0.if_fn = site.site_caller /\
              f0.if_state.vs_current_bb = site.site_block.bb_label /\
              f0.if_state.vs_inst_idx = site.site_index)
        else fs = [f0] /\ fs0 = [] /\ suspended = ss0 /\
             active.ia_fn = a0.ia_fn /\ active.ia_entry = a0.ia_entry) /\
       inl_replay_resume vs C C' lo D site a0 fs0 ss0 stk Us sites0 dyn0)
End

Theorem inl_replay_resume_advance:
  inl_replay_resume vs C C' lo D site a fs ss stk U sites dyn /\
  a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
  DRESTRICT sites' {id | MEM (FST id) (MAP (\u. u.of_owner) U)} =
  DRESTRICT sites {id | MEM (FST id) (MAP (\u. u.of_owner) U)} /\
  dyn SUBMAP dyn' ==>
  inl_replay_resume vs C C' lo D site a' fs ss stk U sites' dyn'
Proof
  Cases_on `stk` >> simp[inl_replay_resume_def] >>
  disch_then (fn th => MAP_EVERY strip_assume_tac (CONJUNCTS th)) >>
  `dyn0 SUBMAP dyn'` by metis_tac[SUBMAP_TRANS] >>
  qpat_assum `DRESTRICT sites' _ = _` (fn th => PURE_REWRITE_TAC [th]) >>
  qexistsl_tac [`u`, `Us`, `before`, `k`, `B`, `oms`, `om`, `hs`, `h'`,
                `f0`, `fs0`, `a0`, `ss0`, `dyn0`] >>
  Cases_on `fs = []` >> gvs[]
QED

Theorem inl_replay_resume_push:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a ss sites dyn /\
  inl_replay_resume vs C C' lo D site a fs ss stk U sites dyn /\
  (!id. id IN FDOM sites ==> MEM (FST id) (owner::MAP (\u. u.of_owner) U)) /\
  (if fs' = [] then ss' = (f,fs,a)::ss /\
      a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
      ~(fs = [] /\ f.if_fn = site.site_caller /\
        f.if_state.vs_current_bb = site.site_block.bb_label /\
        f.if_state.vs_inst_idx = site.site_index)
   else fs' = [f] /\ fs = [] /\ ss' = ss /\ a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry) ==>
  inl_replay_resume vs C C' lo D site a' fs' ss'
    (<|cf_fn := fn; cf_inst := i; cf_state := s; cf_params := PG;
       cf_prov := G; cf_tvar := tn.t_var|> :: stk)
    (<|of_owner := owner; of_prov := H; of_params := HP|> :: U) sites dyn
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `DRESTRICT sites {id | MEM (FST id) (owner::MAP (\u. u.of_owner) U)} = sites` by
    (CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [GSYM DRESTRICT_FDOM])) >>
     fs[Once DRESTRICT_EQ_DRESTRICT, EXTENSION] >> metis_tac[]) >>
  simp[Once inl_replay_resume_def] >>
  qexistsl_tac [`tn`, `n`, `B`, `oms`, `om`, `hs`, `h`, `f`, `fs`, `a`, `ss`, `dyn`] >>
  fs[]
QED

Theorem inl_replay_resume_ordinary:
  inl_replay_resume vs C C' lo D site a fs ss stk U sites dyn /\
  a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
  ld_joint_erasure sites B /\
  ld_joint_erasure sites' (occurrence_sites_step owner B i post) /\
  ~MEM owner (MAP (\u. u.of_owner) U) /\ sites SUBMAP sites' /\ dyn SUBMAP dyn' ==>
  inl_replay_resume vs C C' lo D site a' fs ss stk U sites' dyn'
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qabbrev_tac `keep = {id:num # num | MEM (FST id) (MAP (\u. u.of_owner) U)}` >>
  `!id. id IN keep ==> FST id <> owner` by (simp[Abbr`keep`] >> metis_tac[]) >>
  `DRESTRICT sites' keep = DRESTRICT sites keep` by (drule_all inl_replay_saved_sites_advance >> simp[]) >>
  qunabbrev_tac `keep` >>
  drule_all inl_replay_resume_advance >> simp[]
QED

Definition inl_joint_resume_def:
  inl_joint_resume vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    U active fs suspended sites dyn <=>
  inl_replay_resume vs C C' lo D site active fs suspended stk U sites dyn
End

Theorem inl_replay_resume_push_retained:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a ss sites dyn /\
  inl_replay_resume vs C C' lo D site a fs ss stk U sites dyn /\
  (!id. id IN FDOM sites ==> MEM (FST id) (owner::MAP (\u. u.of_owner) U)) /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
  ~(fs = [] /\ f.if_fn = site.site_caller /\
    f.if_state.vs_current_bb = site.site_block.bb_label /\
    f.if_state.vs_inst_idx = site.site_index) ==>
  inl_replay_resume vs C C' lo D site b [] ((f,fs,a)::ss)
    (<|cf_fn := fn; cf_inst := i; cf_state := s; cf_params := PG;
       cf_prov := G; cf_tvar := tn.t_var|> :: stk)
    (<|of_owner := owner; of_prov := H; of_params := HP|> :: U) sites dyn
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  irule inl_replay_resume_push >> simp[MEM] >>
  goal_assum (first_assum o mp_then Any mp_tac) >> simp[] >>
  metis_tac[]
QED

Theorem inl_replay_resume_push_flat:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f [] a ss sites dyn /\
  inl_replay_resume vs C C' lo D site a [] ss stk U sites dyn /\
  (!id. id IN FDOM sites ==> MEM (FST id) (owner::MAP (\u. u.of_owner) U)) /\
  a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry ==>
  inl_replay_resume vs C C' lo D site a' [f] ss
    (<|cf_fn := fn; cf_inst := i; cf_state := s; cf_params := PG;
       cf_prov := G; cf_tvar := tn.t_var|> :: stk)
    (<|of_owner := owner; of_prov := H; of_params := HP|> :: U) sites dyn
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  irule inl_replay_resume_push >> simp[MEM] >>
  goal_assum (first_assum o mp_then Any mp_tac) >> simp[] >>
  metis_tac[]
QED
