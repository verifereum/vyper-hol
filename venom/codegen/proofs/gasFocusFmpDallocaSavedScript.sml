(* The allocation extends the site map above every suspended frame. *)
Theory gasFocusFmpDallocaSaved
Ancestors fmpStageFmpStepsDallocaSaved[qualified]
  gasFocusFmpCutSites fmpStageRel fmpStageRelWithMarks o1LowerDloadRelocationKernel
  o1PassContract o1SafeUpto lowerDloadPtrRawReachable unitTransformDefs
  venomState venomInst finite_map list pair words

Triviality dalloca_saved_fmp_bound:
  !stk ts hi. fmp_saved_rel C' sm fmp0 raw0 stk ts /\
      fmp_frame_base raw0 stk <= hi ==>
      EVERY (\f. w2n f.cf_state.vs_fmp <= hi) stk
Proof
  Induct >> simp[] >> map_every qx_gen_tac [`saved`, `ts`, `hi`] >>
  namedCases_on `ts` ["", "point rest"] >> simp[fmp_saved_rel_def] >>
  PairCases_on `point` >>
  simp[fmp_saved_rel_def, fmp_frame_base_def] >> rpt strip_tac >>
  first_x_assum irule >> conj_tac
  >- (fs[fmp_frame_rel_def] >> decide_tac) >>
  qexists_tac `rest` >> simp[]
QED

Theorem focus_fmp_dalloca_saved_upto:
  o1_ctx_shape C /\ EVERY (o1_fn_row 3) C.ctx_functions /\
  raw0 = w2n vs.vs_fmp /\
  (!fn inst s. raw_reachable vs C fn inst s /\ gas_cut n vs s ==>
               dalloca_no_wrap inst s) /\
  frame_reachable vs C stk PG G tn fn inst s /\ gas_cut n vs s /\
  inst.inst_opcode = DALLOCA /\
  fmp_stage_rel_with_marks D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts ==>
  fmp_saved_rel_with_marks C'
    (if z = 0 then sm else sm |+ ((w2n s.vs_fmp,z),(lo,inst.inst_id)))
    fmp0 raw0 stk ts
Proof
  strip_tac >> drule_then assume_tac fmp_stage_rel_with_marks_imp >>
  Cases_on `z = 0` >> simp[]
  >- gvs[fmp_stage_rel_with_marks_def] >>
  gvs[fmp_stage_rel_def, fmp_stage_rel_with_marks_def] >>
  `EVERY (\f. w2n f.cf_state.vs_fmp <= w2n s.vs_fmp) stk` by
    (drule dalloca_saved_fmp_bound >> simp[] >> fs[fmp_frame_rel_def]) >>
  irule (SIMP_RULE bool_ss [COND_CLAUSES]
    (Q.INST [`marked` |-> `T`] fmpStageFmpStepsDallocaSavedTheory.fmp_dalloca_saved_extend_core)) >>
  simp[] >>
  conj_tac
  >- (rpt gen_tac >> Cases_on `k` >> Cases_on `v` >> strip_tac >>
      simp[FLOOKUP_UPDATE] >> IF_CASES_TAC >> gvs[] >>
      gvs[fmp_sites_ok_def] >>
      qpat_x_assum `!b z c id. FLOOKUP sm _ = _ ==> _` drule >>
      simp[] >> decide_tac) >>
  qpat_x_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[fmp_frame_rel_def] >> rpt strip_tac >> simp[]
QED
