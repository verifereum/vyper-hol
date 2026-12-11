(* The seed is inserted at the same PHI cutoff in the raw and walked code. *)
Theory fmpStageCoverMemSeedPhi
Ancestors
  fmpStageControl fmpStageControlSeedPhi fmpStageControlWalk
  fmpRestoreErasePlan fmpRestoreErase fmpLowerIndexedProps
  fmpStepRewriteOrigin fmpLowerDefs fmpReclaimDefs fmpAnalysisDefs
  venomWf venomInst venomExecSemantics venomExecProofs list finite_map arithmetic

Theorem fmp_cover_walk_phi_prefix[local]:
  !xs k s restores code leftover s'.
    fmp_lower_indexed infos ctx runner lbl k s restores xs = SOME (code,leftover,s') /\
    (!j base. j < phi_prefix_length xs ==> ~MEM ((lbl,k+j),base) restores) ==>
    TAKE (phi_prefix_length xs) code = TAKE (phi_prefix_length xs) xs /\
    phi_prefix_length code = phi_prefix_length xs
Proof
  Induct >- simp[fmp_lower_indexed_def, phi_prefix_length_def] >>
  rpt gen_tac >> simp[fmp_lower_indexed_cons] >> strip_tac >> gvs[] >>
  Cases_on `h.inst_opcode = PHI`
  >- (`bases = []` by
        (drule fmp_select_point_restores_once >> strip_tac >>
         qpat_x_assum `!j base. j < phi_prefix_length (h::xs) ==> _`
           (qspec_then `0` mp_tac) >>
         simp[phi_prefix_length_def] >>
         Cases_on `bases` >> gvs[] >> metis_tac[]) >>
      gvs[fmp_emit_restores_def] >>
      drule fmp_lower_inst_phi >> simp[] >> strip_tac >> gvs[] >>
      simp[phi_prefix_length_def] >>
      first_x_assum drule >> (impl_tac >-
        (map_every qx_gen_tac [`j`,`target`] >> strip_tac >> strip_tac >>
         drule fmp_select_point_restores_once >> strip_tac >>
         `SUC j + k = j + SUC k` by decide_tac >>
         `MEM ((lbl,SUC j + k),target) restores` by metis_tac[] >>
         qpat_x_assum `!j base. j < phi_prefix_length (h::xs) ==> _`
           (qspecl_then [`SUC j`,`target`] mp_tac) >>
         simp[phi_prefix_length_def])) >> simp[]) >>
  drule fmp_lower_inst_phi >> simp[] >> strip_tac >>
  `head <> []` by
    (drule fmp_control_inst_length >> Cases_on `head` >> simp[] >>
     Cases_on `h.inst_opcode = DALLOCA` >> simp[]) >>
  drule fmp_emit_restores_not_phi >> strip_tac >>
  Cases_on `prefix` >> gvs[phi_prefix_length_def] >>
  Cases_on `head` >> gvs[phi_prefix_length_def]
QED

Theorem fmp_cover_erase_take_phi[local]:
  !xs j. j <= phi_prefix_length xs ==>
    TAKE j (FILTER (\x. x.inst_opcode <> SETFMP) xs) = TAKE j xs /\
    fmp_erased_index xs j = j
Proof
  Induct >- simp[phi_prefix_length_def, fmp_erased_index_def] >>
  gen_tac >> Cases >> simp[phi_prefix_length_def, fmp_erased_index_def] >>
  Cases_on `h.inst_opcode = PHI` >> simp[] >>
  strip_tac >> first_x_assum drule >> simp[fmp_erased_index_def]
QED

Theorem fmp_cover_phi_plan_absent[local]:
  lookup_block lbl fn.fn_blocks = SOME bb /\ j < phi_prefix_length bb.bb_instructions ==>
  FLOOKUP (fmp_stage_plan infos ctx fn) (lbl,j) = NONE
Proof
  strip_tac >> Cases_on `FLOOKUP (fmp_stage_plan infos ctx fn) (lbl,j)` >> simp[] >>
  `(lbl,j) IN FDOM (fmp_stage_plan infos ctx fn)` by fs[FLOOKUP_DEF] >>
  drule_all fmp_stage_plan_point >> strip_tac >>
  `(EL j bb.bb_instructions).inst_opcode = PHI` by metis_tac[phi_prefix_length_el_phi] >>
  fs[fmp_is_reclaim_point_def, fmp_callee_info_def, fmp_invoke_target_def]
QED

Theorem fmp_cover_seed_phi_prefix:
  lookup_block lbl fn.fn_blocks = SOME bb /\
  erase_dalloca_restores infos fn = strip_dalloca_restores fn /\
  wf_function (strip_dalloca_restores fn) /\
  analyze_fmp_reclaims infos (strip_ctx_dalloca_restores ctx)
    (strip_dalloca_restores fn) = SOME plan /\
  fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels /\
  MEM lbl labels /\
  fmp_lower_indexed infos (strip_ctx_dalloca_restores ctx) runner lbl 0 s rs
    (FILTER (\x. x.inst_opcode <> SETFMP) bb.bb_instructions) = SOME (code,left,s') /\
  (!j b. MEM ((lbl,j),b) rs <=> FLOOKUP plan (lbl,j) = SOME b) ==>
  TAKE (phi_prefix_length bb.bb_instructions) code =
    TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions /\
  phi_prefix_length code = phi_prefix_length bb.bb_instructions /\
  (!j. j < phi_prefix_length bb.bb_instructions ==>
       FLOOKUP (fmp_stage_plan infos ctx fn) (lbl,j) = NONE)
Proof
  strip_tac >>
  `!j. j < phi_prefix_length bb.bb_instructions ==>
       FLOOKUP (fmp_stage_plan infos ctx fn) (lbl,j) = NONE` by
    metis_tac[fmp_cover_phi_plan_absent] >>
  drule_all fmp_control_seed_phi_strip >> strip_tac >>
  drule fmp_cover_walk_phi_prefix >> simp[] >> (impl_tac >-
    (map_every qx_gen_tac [`j`,`target`] >> strip_tac >>
     `j < LENGTH bb.bb_instructions` by
       (irule LESS_LESS_EQ_TRANS >> qexists_tac `phi_prefix_length bb.bb_instructions` >>
        simp[phi_prefix_length_le]) >>
     `(EL j bb.bb_instructions).inst_opcode = PHI` by metis_tac[phi_prefix_length_el_phi] >>
     `j <= phi_prefix_length bb.bb_instructions` by decide_tac >>
     `fmp_erased_index bb.bb_instructions j = j` by simp[fmp_cover_erase_take_phi] >>
     `FLOOKUP (fmp_stage_plan infos ctx fn) (lbl,j) = NONE` by simp[] >>
     drule_all fmp_stage_plan_lookup >> disch_then (qspec_then `j` mp_tac) >> simp[])) >>
  simp[fmp_cover_erase_take_phi]
QED
