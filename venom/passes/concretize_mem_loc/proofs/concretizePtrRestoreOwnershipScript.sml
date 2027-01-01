Theory concretizePtrRestoreOwnership
Ancestors
  ptrStaticDiscipline
  concretizePtrRow
  concretizePtrSourceOwnership concretizePtrChronologicalHistory
  runtimeProvenanceSources contextActiveInstProps
  livenessTransferProofs unitLabelMapIdentity frameOriginReachable frameOriginUpdates
  ptrDiscipline venomState venomInst venomWf memLocDefs finite_map list

Theorem ptr_tagged_step_definition[local]:
  MEM inst (fn_insts fn) /\
  (!v tag. FLOOKUP TG v = SOME tag ==>
    ?i. MEM i (fn_insts fn) /\ i.inst_opcode <> DALLOCA /\ MEM v i.inst_outputs) /\
  FLOOKUP (ptr_tagged_step token PT TG inst s) v = SOME tag ==>
  ?i. MEM i (fn_insts fn) /\ i.inst_opcode <> DALLOCA /\ MEM v i.inst_outputs
Proof
  simp[ptr_tagged_step_def, step_prov_def] >>
  rpt IF_CASES_TAC >> strip_tac >>
  drule runtimeProvenanceSourcesTheory.set_prov_source >> strip_tac >>
  gvs[] >> qexists_tac `inst` >> simp[]
QED

Theorem ptr_entry_prov_definition[local]:
  (!v tag. FLOOKUP TG v = SOME tag ==>
    ?i. MEM i (fn_insts fn) /\ i.inst_opcode <> DALLOCA /\ MEM v i.inst_outputs) /\
  FLOOKUP (entry_prov fn s TG) v = SOME tag ==>
  ?i. MEM i (fn_insts fn) /\ i.inst_opcode <> DALLOCA /\ MEM v i.inst_outputs
Proof
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >>
  simp[entry_prov_def] >> strip_tac
  >- (drule runtimeProvenanceSourcesTheory.phis_prov_source >> strip_tac
      >- metis_tac[] >>
      qexists_tac `inst` >> simp[fn_insts_MEM] >> qexists_tac `x` >>
      metis_tac[livenessTransferProofsTheory.lookup_block_mem]) >>
  metis_tac[]
QED

Theorem ptr_tagged_chrono_step_definition[local]:
  !C token a b PT TG saved PT' TG' saved'.
  ptr_tagged_chrono_step C token a b PT TG saved PT' TG' saved' ==>
  ((!v tag. FLOOKUP TG v = SOME tag ==>
     ?i. MEM i (fn_insts a.po_fn) /\ i.inst_opcode <> DALLOCA /\ MEM v i.inst_outputs) /\
   LIST_REL (\f tags. !v tag. FLOOKUP (SND tags) v = SOME tag ==>
     ?i. MEM i (fn_insts f.cf_fn) /\ i.inst_opcode <> DALLOCA /\ MEM v i.inst_outputs)
     a.po_stack saved) ==>
  (!v tag. FLOOKUP TG' v = SOME tag ==>
    ?i. MEM i (fn_insts b.po_fn) /\ i.inst_opcode <> DALLOCA /\ MEM v i.inst_outputs) /\
  LIST_REL (\f tags. !v tag. FLOOKUP (SND tags) v = SOME tag ==>
    ?i. MEM i (fn_insts f.cf_fn) /\ i.inst_opcode <> DALLOCA /\ MEM v i.inst_outputs)
    b.po_stack saved'
Proof
  ho_match_mp_tac ptr_tagged_chrono_step_ind >> simp[ptr_observe_def] >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> strip_tac
  >- (rpt strip_tac >> irule ptr_tagged_step_definition >>
      rpt (goal_assum (drule_at Any)) >>
      metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts])
  >- (rpt strip_tac >> irule ptr_entry_prov_definition >>
      rpt (goal_assum (drule_at Any))) >>
  fs[FLOOKUP_DRESTRICT] >> metis_tac[]
QED

Theorem ptr_source_ownership_tag_definition[local]:
  !vs0 C h a tokens registry births PT TG saved.
  ptr_source_ownership vs0 C h a tokens registry births PT TG saved ==>
  (!v tag. FLOOKUP TG v = SOME tag ==>
    ?i. MEM i (fn_insts a.po_fn) /\ i.inst_opcode <> DALLOCA /\ MEM v i.inst_outputs) /\
  LIST_REL (\f tags. !v tag. FLOOKUP (SND tags) v = SOME tag ==>
    ?i. MEM i (fn_insts f.cf_fn) /\ i.inst_opcode <> DALLOCA /\ MEM v i.inst_outputs)
    a.po_stack saved
Proof
  ho_match_mp_tac ptr_source_ownership_ind >> simp[] >>
  rpt strip_tac >> drule_all ptr_tagged_chrono_step_definition >> metis_tac[]
QED

Theorem ptr_source_ownership_dalloca_untagged:
  ptr_source_ownership vs0 C h a tokens registry births PT TG saved /\
  FILTER (\i. MEM v i.inst_outputs) (fn_insts a.po_fn) = [d] /\
  d.inst_opcode = DALLOCA ==>
  FLOOKUP TG v = NONE
Proof
  strip_tac >> Cases_on `FLOOKUP TG v` >> simp[] >>
  drule ptr_source_ownership_tag_definition >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  `MEM i (FILTER (\i. MEM v i.inst_outputs) (fn_insts a.po_fn))`
    by simp[MEM_FILTER] >>
  qpat_x_assum `MEM i (FILTER _ _)` mp_tac >>
  asm_rewrite_tac[] >> simp[] >> strip_tac >> gvs[]
QED
Theorem origin_phis_nondynamic_definition[local]:
  !is.
    EVERY (\i. MEM i (fn_insts fn)) is /\
    (!v tag site. FLOOKUP om v = SOME (tag,site) /\ tag <> OriginDynamic ==>
      ?i. MEM i (fn_insts fn) /\ i.inst_opcode <> DALLOCA /\ MEM v i.inst_outputs) /\
    FLOOKUP (origin_phis prev om is) v = SOME (tag,site) /\ tag <> OriginDynamic ==>
    ?i. MEM i (fn_insts fn) /\ i.inst_opcode <> DALLOCA /\ MEM v i.inst_outputs
Proof
  Induct >> simp[origin_phis_def] >> gen_tac >>
  Cases_on `h.inst_opcode = PHI` >> simp[origin_set_lookup] >>
  rpt IF_CASES_TAC >> simp[] >> strip_tac >> qexists_tac `h` >> simp[]
QED

Theorem origin_entry_nondynamic_definition[local]:
  (!v tag site. FLOOKUP om v = SOME (tag,site) /\ tag <> OriginDynamic ==>
    ?i. MEM i (fn_insts fn) /\ i.inst_opcode <> DALLOCA /\ MEM v i.inst_outputs) /\
  FLOOKUP (origin_entry fn s om) v = SOME (tag,site) /\ tag <> OriginDynamic ==>
  ?i. MEM i (fn_insts fn) /\ i.inst_opcode <> DALLOCA /\ MEM v i.inst_outputs
Proof
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >>
  simp[origin_entry_def] >> strip_tac
  >- (`EVERY (\i. MEM i (fn_insts fn)) x.bb_instructions` by
        (simp[EVERY_MEM, fn_insts_MEM] >> rpt strip_tac >> qexists_tac `x` >>
         simp[] >> metis_tac[livenessTransferProofsTheory.lookup_block_mem]) >>
      drule_all origin_phis_nondynamic_definition >> simp[]) >>
  metis_tac[]
QED

Theorem origin_step_nondynamic_definition[local]:
  MEM inst (fn_insts fn) /\
  (!v tag site. FLOOKUP om v = SOME (tag,site) /\ tag <> OriginDynamic ==>
    ?i. MEM i (fn_insts fn) /\ i.inst_opcode <> DALLOCA /\ MEM v i.inst_outputs) /\
  FLOOKUP (origin_step PG om inst s) v = SOME (tag,site) /\ tag <> OriginDynamic ==>
  ?i. MEM i (fn_insts fn) /\ i.inst_opcode <> DALLOCA /\ MEM v i.inst_outputs
Proof
  strip_tac >> drule origin_step_lookup >> strip_tac >- metis_tac[] >>
  Cases_on `inst.inst_opcode = DALLOCA` >> gvs[origin_out_dalloca] >>
  qexists_tac `inst` >> simp[]
QED

Theorem origin_reachable_nondynamic_definition[local]:
  !vs0 C stk PG G tn fn inst s oms om.
  origin_frame_reachable vs0 C stk PG G tn fn inst s oms om ==>
  (!v tag site. FLOOKUP om v = SOME (tag,site) /\ tag <> OriginDynamic ==>
    ?i. MEM i (fn_insts fn) /\ i.inst_opcode <> DALLOCA /\ MEM v i.inst_outputs) /\
  LIST_REL (\f m. !v tag site. FLOOKUP m v = SOME (tag,site) /\ tag <> OriginDynamic ==>
    ?i. MEM i (fn_insts f.cf_fn) /\ i.inst_opcode <> DALLOCA /\ MEM v i.inst_outputs) stk oms
Proof
  ho_match_mp_tac origin_frame_reachable_ind >> rpt conj_tac >>
  simp[FLOOKUP_DRESTRICT] >> rpt strip_tac
  >- (irule origin_step_nondynamic_definition >> rpt (goal_assum (drule_at Any)) >>
      metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts])
  >- (irule origin_entry_nondynamic_definition >> rpt (goal_assum (drule_at Any))) >>
  metis_tac[]
QED

Theorem origin_reachable_dalloca_definition:
  origin_frame_reachable vs0 C stk PG G tn fn inst s oms om /\
  FILTER (\i. MEM v i.inst_outputs) (fn_insts fn) = [d] /\
  d.inst_opcode = DALLOCA /\ FLOOKUP om v = SOME (tag,site) ==>
  tag = OriginDynamic
Proof
  strip_tac >> spose_not_then assume_tac >>
  drule origin_reachable_nondynamic_definition >> strip_tac >>
  qpat_x_assum `!u k loc. FLOOKUP om u = SOME (k,loc) /\ _ ==> _`
    (qspecl_then [`v`, `tag`, `site`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  `MEM i (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn))`
    by simp[MEM_FILTER] >>
  qpat_x_assum `MEM i (FILTER _ _)` mp_tac >>
  asm_rewrite_tac[] >> simp[] >> strip_tac >> gvs[]
QED
Theorem concretize_restore_syntax:
  fn_concretize_ptr_ok P fn /\ MEM i (fn_insts fn) /\ i.inst_opcode = SETFMP ==>
  pre_fmp_syntax_ok fn
Proof
  simp[fn_concretize_ptr_ok_def, fn_static_o2_ptr_ok_def] >> strip_tac >>
  qpat_x_assum `!j. MEM j (fn_insts fn) ==> _` (qspec_then `i` mp_tac) >> simp[]
QED
