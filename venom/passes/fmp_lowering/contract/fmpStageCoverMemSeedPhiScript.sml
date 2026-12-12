(* The seed is inserted at the same PHI cutoff in the raw and walked code. *)
Theory fmpStageCoverMemSeedPhi
Ancestors
  fmpStageControlSeedPhi fmpStageControlWalk fmpRestoreErasePlan fmpRestoreErase
  fmpLowerIndexedProps fmpLowerSequenceExec fmpStepTraversal fmpStepReclaim
  fmpStepRewriteOrigin fmpLowerDefs fmpAnalysisDefs makeSsaCurrentLockstepShape
  venomWf venomInst venomExecSemantics venomExecProofs list finite_map arithmetic

(* Calculate the isolated all-PHI segment, without inspecting its suffix. *)
Theorem fmp_cover_walk_all_phi[local]:
  !xs k s restores code leftover s'.
    fmp_lower_indexed infos ctx runner lbl k s restores xs = SOME (code,leftover,s') /\
    EVERY (\i. i.inst_opcode = PHI) xs /\
    (!j base. j < LENGTH xs ==> ~MEM ((lbl,k+j),base) restores) ==>
    code = xs /\ leftover = restores
Proof
  Induct >- simp[fmp_lower_indexed_def] >>
  rpt gen_tac >> simp[] >> strip_tac >>
  `fmp_select_point_restores (lbl,k) restores = ([],restores)` by
    (irule fmp_select_point_restores_absent >>
     qpat_x_assum `!j base. j < SUC _ ==> _` (qspec_then `0` mp_tac) >> simp[]) >>
  fs[fmp_lower_indexed_cons, fmp_emit_restores_def] >> gvs[] >>
  drule fmp_lower_inst_phi >> simp[] >> strip_tac >> gvs[] >>
  first_x_assum drule >> simp[] >>
  impl_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_x_assum `!j base. j < SUC _ ==> _`
        (qspec_then `SUC j` mp_tac) >> simp[ADD_CLAUSES]) >>
  simp[]
QED

Theorem fmp_cover_walk_zero_phi[local]:
  fmp_lower_indexed infos ctx runner lbl k s restores xs = SOME (code,leftover,s') /\
  phi_prefix_length xs = 0 ==> phi_prefix_length code = 0
Proof
  Cases_on `xs` >- simp[fmp_lower_indexed_def, phi_prefix_length_def] >>
  simp[fmp_lower_indexed_cons, phi_prefix_length_def] >>
  strip_tac >> gvs[] >>
  `h.inst_opcode <> PHI` by (strip_tac >> gvs[]) >>
  drule fmp_emit_restores_not_phi >> strip_tac >>
  Cases_on `prefix` >> gvs[phi_prefix_length_def] >>
  drule fmp_lower_inst_phi >> simp[] >> strip_tac >>
  drule fmp_control_inst_length >>
  Cases_on `head` >> simp[phi_prefix_length_def] >>
  Cases_on `h.inst_opcode = DALLOCA` >> gvs[phi_prefix_length_def]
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
  strip_tac >> drule_all fmp_control_seed_phi_strip >> strip_tac >>
  qabbrev_tac `raw = bb.bb_instructions` >>
  qabbrev_tac `kept = FILTER (\i. i.inst_opcode <> SETFMP) raw` >>
  qabbrev_tac `p = phi_prefix_length raw` >>
  `!j. j < p ==> FLOOKUP plan (lbl,j) = NONE` by
    (gen_tac >> strip_tac >> Cases_on `FLOOKUP plan (lbl,j)` >> simp[] >>
     `(EL j kept).inst_opcode = PHI` by metis_tac[phi_prefix_length_el_phi] >>
     drule_all analyze_fmp_reclaims_position >>
     simp[fmp_strip_lookup_block] >> metis_tac[fmp_reclaim_point_not_prefix]) >>
  `!j. j < p ==> FLOOKUP (fmp_stage_plan infos ctx fn) (lbl,j) = NONE` by
    (gen_tac >> strip_tac >>
     `p <= LENGTH raw` by simp[Abbr `p`, phi_prefix_length_le] >>
     `j < LENGTH raw /\ j <= p` by decide_tac >>
     `(EL j raw).inst_opcode = PHI` by metis_tac[phi_prefix_length_el_phi] >>
     `fmp_erased_index raw j = j` by gvs[fmp_cover_erase_take_phi] >>
     drule_all fmp_stage_plan_lookup >> disch_then (qspec_then `j` mp_tac) >> simp[Abbr `raw`]) >>
  qabbrev_tac `pre = TAKE p kept` >>
  qabbrev_tac `post = DROP p kept` >>
  `p <= LENGTH kept` by metis_tac[phi_prefix_length_le] >>
  `LENGTH pre = p` by simp[Abbr `pre`] >>
  `EVERY (\i. i.inst_opcode = PHI) pre` by
    (simp[Abbr `pre`, EVERY_EL, EL_TAKE] >> metis_tac[phi_prefix_length_el_phi]) >>
  `!j base. j < LENGTH pre ==> ~MEM ((lbl,0+j),base) rs` by simp[] >>
  `phi_prefix_length post = 0` by
    (simp[Abbr `post`] >>
     qpat_assum `phi_prefix_length kept = p` (once_rewrite_tac o single o GSYM) >>
     simp[phi_prefix_length_drop]) >>
  `fmp_lower_indexed infos (strip_ctx_dalloca_restores ctx) runner lbl 0 s rs (pre ++ post) =
   SOME (code,left,s')` by simp[Abbr `pre`, Abbr `post`] >>
  drule fmp_lower_indexed_append >> strip_tac >>
  drule_all fmp_cover_walk_all_phi >> disch_then (CONJUNCTS_THEN SUBST_ALL_TAC) >>
  drule_all fmp_cover_walk_zero_phi >> strip_tac >>
  `TAKE p code = pre /\ phi_prefix_length code = p` by
    simp[TAKE_APPEND1, phi_prefix_length_prepend] >>
  `pre = TAKE p raw` by simp[Abbr `pre`, Abbr `kept`, Abbr `p`, fmp_cover_erase_take_phi] >>
  metis_tac[]
QED
