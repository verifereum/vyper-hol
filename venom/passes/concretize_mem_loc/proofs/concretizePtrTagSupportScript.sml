Theory concretizePtrTagSupport
Ancestors
  concretizePtrSourceOwnership concretizePtrChronologicalHistory
  ptrDiscipline o1FrameLockstep[qualified] finite_map list option

Theorem ptr_op_prov_tag_support[local]:
  (!v. IS_SOME (FLOOKUP TG v) ==> IS_SOME (FLOOKUP G v)) ==>
  !op. IS_SOME (op_prov TG op) ==> IS_SOME (op_prov G op)
Proof
  strip_tac >> gen_tac >> Cases_on `op` >> simp[op_prov_def]
QED

Theorem first_prov_present[local]:
  !ops. MEM (Var u) ops /\ FLOOKUP G u = SOME site ==>
    ?site'. first_prov G ops = SOME site'
Proof
  Induct >> simp[first_prov_def] >> rpt strip_tac >>
  Cases_on `op_prov G h` >> gvs[op_prov_def] >> metis_tac[]
QED

Theorem ptr_first_prov_tag_support[local]:
  (!v. IS_SOME (FLOOKUP TG v) ==> IS_SOME (FLOOKUP G v)) ==>
  IS_SOME (first_prov TG ops) ==> IS_SOME (first_prov G ops)
Proof
  simp[IS_SOME_EXISTS] >> metis_tac[first_prov_origin, first_prov_present]
QED

Theorem ptr_set_prov_tag_support[local]:
  (!v. IS_SOME (FLOOKUP TG v) ==> IS_SOME (FLOOKUP G v)) /\
  (IS_SOME p ==> IS_SOME q) ==>
  !v. IS_SOME (FLOOKUP (set_prov TG outs p) v) ==>
      IS_SOME (FLOOKUP (set_prov G outs q) v)
Proof
  rw[o1FrameLockstepTheory.FLOOKUP_set_prov] >>
  Cases_on `MEM v outs` >> Cases_on `outs = [v]` >> gvs[]
QED

Theorem ptr_tagged_step_tag_support[local]:
  (!v. IS_SOME (FLOOKUP TG v) ==> IS_SOME (FLOOKUP G v)) /\
  (!k. k < LENGTH PT /\ IS_SOME (EL k PT) ==>
       k < LENGTH PG /\ IS_SOME (EL k PG)) ==>
  !v. IS_SOME (FLOOKUP (ptr_tagged_step token PT TG inst s) v) ==>
      IS_SOME (FLOOKUP (step_prov PG G inst s) v)
Proof
  strip_tac >>
  Cases_on `inst.inst_opcode = ALLOCA`
  >- (simp[ptr_tagged_step_def, step_prov_def, out_prov_def] >>
      match_mp_tac ptr_set_prov_tag_support >> simp[] >>
      Cases_on `FLOOKUP s.vs_allocas inst.inst_id` >> simp[]) >>
  Cases_on `inst.inst_opcode = DALLOCA`
  >- (simp[ptr_tagged_step_def, step_prov_def] >>
      match_mp_tac ptr_set_prov_tag_support >> simp[]) >>
  simp[ptr_tagged_step_def, step_prov_def] >>
  match_mp_tac ptr_set_prov_tag_support >> simp[out_prov_def] >>
  Cases_on `inst.inst_opcode = PARAM`
  >- (simp[] >> BasicProvers.every_case_tac >> gvs[] >>
      metis_tac[IS_SOME_EQ_NOT_NONE]) >>
  simp[] >> IF_CASES_TAC >> simp[] >>
  match_mp_tac ptr_first_prov_tag_support >> simp[]
QED

Theorem ptr_entry_prov_tag_support[local]:
  (!v. IS_SOME (FLOOKUP TG v) ==> IS_SOME (FLOOKUP G v)) ==>
  !v. IS_SOME (FLOOKUP (entry_prov fn s TG) v) ==>
      IS_SOME (FLOOKUP (entry_prov fn s G) v)
Proof
  strip_tac >> gen_tac >> simp[entry_prov_def] >>
  CASE_TAC >> simp[o1FrameLockstepTheory.FLOOKUP_phis_prov] >>
  CASE_TAC >> simp[] >> metis_tac[ptr_op_prov_tag_support]
QED

Theorem ptr_tagged_chrono_step_tag_support[local]:
  !C token a b PT TG saved PT' TG' saved'.
  ptr_tagged_chrono_step C token a b PT TG saved PT' TG' saved' ==>
  (!v. IS_SOME (FLOOKUP TG v) ==> IS_SOME (FLOOKUP a.po_prov v)) /\
  (!k. k < LENGTH PT /\ IS_SOME (EL k PT) ==>
       k < LENGTH a.po_params /\ IS_SOME (EL k a.po_params)) /\
  LIST_REL (\(RPT,RTG) f.
    (!v. IS_SOME (FLOOKUP RTG v) ==> IS_SOME (FLOOKUP f.cf_prov v)) /\
    (!k. k < LENGTH RPT /\ IS_SOME (EL k RPT) ==>
         k < LENGTH f.cf_params /\ IS_SOME (EL k f.cf_params))) saved a.po_stack ==>
  (!v. IS_SOME (FLOOKUP TG' v) ==> IS_SOME (FLOOKUP b.po_prov v)) /\
  (!k. k < LENGTH PT' /\ IS_SOME (EL k PT') ==>
       k < LENGTH b.po_params /\ IS_SOME (EL k b.po_params)) /\
  LIST_REL (\(RPT,RTG) f.
    (!v. IS_SOME (FLOOKUP RTG v) ==> IS_SOME (FLOOKUP f.cf_prov v)) /\
    (!k. k < LENGTH RPT /\ IS_SOME (EL k RPT) ==>
         k < LENGTH f.cf_params /\ IS_SOME (EL k f.cf_params))) saved' b.po_stack
Proof
  ho_match_mp_tac ptr_tagged_chrono_step_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >>
  simp[ptr_observe_def] >> disch_then (MAP_EVERY assume_tac o CONJUNCTS)
  >- (simp[] >> match_mp_tac ptr_tagged_step_tag_support >> simp[])
  >- (simp[] >> match_mp_tac ptr_entry_prov_tag_support >> simp[])
  >- (simp[EL_MAP] >> rpt strip_tac >>
      qpat_x_assum `IS_SOME (EL k (MAP _ ops))` mp_tac >> simp[EL_MAP] >>
      drule ptr_op_prov_tag_support >>
      disch_then (qspec_then `EL k ops` mp_tac) >> simp[]) >>
  gvs[FLOOKUP_DRESTRICT] >> rw[] >> simp[]
QED

Theorem ptr_source_ownership_tag_support:
  !vs0 C h a tokens registry births PT TG saved.
    ptr_source_ownership vs0 C h a tokens registry births PT TG saved ==>
    (!v. IS_SOME (FLOOKUP TG v) ==> IS_SOME (FLOOKUP a.po_prov v)) /\
    (!k. k < LENGTH PT /\ IS_SOME (EL k PT) ==>
         k < LENGTH a.po_params /\ IS_SOME (EL k a.po_params)) /\
    LIST_REL (\(RPT,RTG) f.
      (!v. IS_SOME (FLOOKUP RTG v) ==> IS_SOME (FLOOKUP f.cf_prov v)) /\
      (!k. k < LENGTH RPT /\ IS_SOME (EL k RPT) ==>
           k < LENGTH f.cf_params /\ IS_SOME (EL k f.cf_params))) saved a.po_stack
Proof
  ho_match_mp_tac ptr_source_ownership_ind >> simp[] >>
  rpt gen_tac >> strip_tac >> drule ptr_tagged_chrono_step_tag_support >> simp[]
QED
