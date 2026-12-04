(* Map algebra for transporting the exact saved caller packet. *)
Theory functionInlinerSiteFitHistoryMaps
Ancestors
  functionInlinerSiteRun o1LowerDloadJointRelation o1LowerDloadJointPop
  o1LowerDloadOccurrence finite_map pred_set list

(* Even when an allocation adds a key, it cannot add one for a saved owner. *)
Theorem inl_fit_saved_static_advance:
  ld_joint_erasure sites B /\
  ld_joint_erasure sites' (occurrence_sites_step owner B i post) /\
  sites SUBMAP sites' /\ ~MEM owner (MAP (\u. u.of_owner) U) ==>
  DRESTRICT sites' {id | MEM (FST id) (MAP (\u. u.of_owner) U)} =
  DRESTRICT sites {id | MEM (FST id) (MAP (\u. u.of_owner) U)}
Proof
  simp[ld_joint_erasure_def, DRESTRICT_EQ_DRESTRICT_SAME] >> strip_tac >>
  conj_asm1_tac
  >- (simp[EXTENSION] >> Cases >> simp[] >>
      rename1 `MEM a (MAP _ U) /\ _ <=> _` >>
      Cases_on `MEM a (MAP (\u. u.of_owner) U)` >> simp[] >>
      `a <> owner` by metis_tac[] >>
      imp_res_tac occurrence_sites_step_other_owner >> metis_tac[flookup_thm]) >>
  fs[EXTENSION, SUBMAP_DEF] >> metis_tac[]
QED

(* The occurrence return deletes the departing owner. By support and
   distinctness this is exactly the restriction saved by caller history. *)
Theorem inl_fit_saved_static_pop:
  ld_joint_erasure sites B /\
  occurrence_annotation_ok fl n owner U B HP H stk PG G s /\
  ld_joint_geometry sites (FEMPTY : (num # num) |-> (num # num)) lo
    (owner::MAP (\u. u.of_owner) U) /\
  (has_dyn ==> ld_dyn_floor_ok fl lo sites (FEMPTY : (num # num) |-> (num # num))) ==>
  (DRESTRICT sites {id | MEM (FST id) (MAP (\u. u.of_owner) U)}) = DRESTRICT sites {id | FST id <> owner} /\
    ld_joint_erasure (DRESTRICT sites {id | MEM (FST id) (MAP (\u. u.of_owner) U)}) (DRESTRICT B {id
      | FST id <> owner}) /\
    ld_joint_geometry (DRESTRICT sites {id | MEM (FST id) (MAP (\u. u.of_owner) U)}) (FEMPTY : (num
      # num) |-> (num # num)) lo
      (MAP (\u. u.of_owner) U) /\
    (has_dyn ==> ld_dyn_floor_ok fl lo (DRESTRICT sites {id | MEM (FST id) (MAP (\u. u.of_owner)
      U)}) (FEMPTY : (num # num) |-> (num # num)))
Proof
  simp[LET_THM] >> strip_tac >>
  conj_asm1_tac
  >- (fs[ld_joint_erasure_def, occurrence_annotation_ok_def,
         DRESTRICT_EQ_DRESTRICT, EXTENSION] >> metis_tac[]) >>
  simp[] >> conj_tac >- (irule ld_joint_erasure_restrict >> simp[]) >>
  conj_tac >- (drule ld_joint_geometry_drop_owner >> simp[]) >>
  fs[ld_dyn_floor_ok_def, FLOOKUP_DRESTRICT, AllCaseEqs()] >> metis_tac[]
QED
