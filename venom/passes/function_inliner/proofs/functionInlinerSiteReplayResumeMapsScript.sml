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
Theorem inl_replay_geometry_resume:
  dyn0 SUBMAP dyn /\ inl_dynamic_geometry fl dyn0 saved ts /\
  inl_dynamic_geometry fl dyn s t /\
  s'.vs_fmp = saved.vs_fmp /\ t'.vs_fmp = t.vs_fmp ==>
  inl_dynamic_geometry fl dyn0 s' t'
Proof
  simp[inl_dynamic_geometry_def] >> metis_tac[FLOOKUP_SUBMAP]
QED

(* After a pop, excluding the dead owner and keeping just the suspended
   owners are the same restriction on the live static map. *)
Theorem inl_replay_pop_sites:
  ld_joint_erasure sites B /\ occurrence_annotation_ok fl n owner U B HP H stk PG G s ==>
  DRESTRICT sites {id | FST id <> owner} =
  DRESTRICT sites {id | MEM (FST id) (MAP (\u. u.of_owner) U)}
Proof
  simp[ld_joint_erasure_def, occurrence_annotation_ok_def, DRESTRICT_EQ_DRESTRICT] >>
  strip_tac >> simp[EXTENSION] >> metis_tac[]
QED

Theorem inl_replay_pop_static:
  ld_joint_erasure sites B /\
  ld_joint_geometry sites (FEMPTY : (num # num) |-> (num # num)) lo (owner::owners) /\
  (has_dyn ==> ld_dyn_floor_ok fl lo sites (FEMPTY : (num # num) |-> (num # num))) ==>
  let sites' = DRESTRICT sites {id | FST id <> owner} in
    ld_joint_erasure sites' (DRESTRICT B {id | FST id <> owner}) /\
    ld_joint_geometry sites' (FEMPTY : (num # num) |-> (num # num)) lo owners /\
    (has_dyn ==> ld_dyn_floor_ok fl lo sites' (FEMPTY : (num # num) |-> (num # num)))
Proof
  simp[LET_THM] >> strip_tac >>
  conj_tac >- (irule ld_joint_erasure_restrict >> simp[]) >>
  conj_tac >- (drule ld_joint_geometry_drop_owner >> simp[]) >>
  fs[ld_dyn_floor_ok_def, FLOOKUP_DRESTRICT, AllCaseEqs()] >> metis_tac[]
QED

(* An advancing step cannot alter the saved-owner view of the static map.
   The occurrence update identifies the owner even when the proof of the
   effect exposes only an abstract SUBMAP on the relocated sites. *)
Theorem inl_replay_saved_sites_advance:
  ld_joint_erasure sites B /\
  ld_joint_erasure sites' (occurrence_sites_step owner B i post) /\
  sites SUBMAP sites' /\ (!id. id IN keep ==> FST id <> (owner:num)) ==>
  DRESTRICT sites' keep = DRESTRICT sites keep
Proof
  simp[ld_joint_erasure_def, DRESTRICT_EQ_DRESTRICT_SAME] >> strip_tac >>
  `DRESTRICT (occurrence_sites_step owner B i post) keep = DRESTRICT B keep` by
    (simp[occurrence_sites_step_def] >> IF_CASES_TAC >> simp[] >>
     Cases_on `FLOOKUP post.vs_allocas i.inst_id` >> simp[] >>
     `~((owner,i.inst_id) IN keep)` by (strip_tac >> first_x_assum drule >> simp[]) >> simp[]) >>
  conj_asm1_tac >-
    (qpat_x_assum `DRESTRICT _ _ = DRESTRICT _ _`
       (mp_tac o Q.AP_TERM `FDOM`) >> simp[FDOM_DRESTRICT, INTER_COMM]) >>
  fs[EXTENSION, SUBMAP_DEF] >> metis_tac[]
QED
