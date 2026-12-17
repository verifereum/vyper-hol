Theory functionInlinerGuardedAgree
Ancestors
  functionInlinerSiteGuard ptrDisciplineAgree ctxLookupAgree
  functionInlinerSiteInv venomExecSemantics venomInst venomState finite_map words

Theorem inliner_allocation_fits_agree_back[local]:
  (ctx_has_dalloca C ==> ctx_has_dalloca E) /\
  inliner_allocation_fits vs E inst s ==>
  inliner_allocation_fits vs C inst s
Proof
  simp[inliner_allocation_fits_def] >> metis_tac[]
QED

val guarded_agree_step_tac =
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule guarded_frame_reachable_plain >> strip_tac >>
  drule_all frame_reachable_ctx_agree_back >> strip_tac >>
  drule_all inliner_allocation_fits_agree_back >> strip_tac;

Theorem guarded_frame_reachable_replay[local]:
  !vs E stk PG G tn fn inst s.
    guarded_frame_reachable vs E stk PG G tn fn inst s ==>
    !R C. ctx_agree R C E /\ E.ctx_entry = C.ctx_entry /\
      (!entry. C.ctx_entry = SOME entry ==> R entry) /\
      (ctx_has_dalloca C ==> ctx_has_dalloca E) ==>
      guarded_frame_reachable vs C stk PG G tn fn inst s
Proof
  ho_match_mp_tac guarded_frame_reachable_strongind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      irule guarded_frame_reachable_entry >> metis_tac[ctx_agree_def])
  >- (guarded_agree_step_tac >>
      irule guarded_frame_reachable_next >> metis_tac[])
  >- (guarded_agree_step_tac >>
      irule guarded_frame_reachable_block >> metis_tac[])
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      drule guarded_frame_reachable_plain >> strip_tac >>
      `ctx_agree R E C` by metis_tac[ctx_agree_sym] >>
      qspecl_then [`R`, `E`, `C`, `vs`] mp_tac frame_reachable_ctx_agree >>
      (impl_tac >- metis_tac[]) >>
      disch_then drule >> strip_tac >>
      drule_all ctx_agree_selected_calls >> strip_tac >>
      drule_all fn_calls_within_active >> strip_tac >>
      drule_all inliner_allocation_fits_agree_back >> strip_tac >>
      irule guarded_frame_reachable_call >> metis_tac[ctx_agree_invoke])
  >> guarded_agree_step_tac >>
  irule guarded_frame_reachable_ret >> metis_tac[]
QED

Theorem guarded_frame_reachable_ctx_agree_back:
  ctx_agree R C E /\ E.ctx_entry = C.ctx_entry /\
  (!entry. C.ctx_entry = SOME entry ==> R entry) /\
  (ctx_has_dalloca C ==> ctx_has_dalloca E) /\
  guarded_frame_reachable vs E stk PG G tn fn inst s ==>
  guarded_frame_reachable vs C stk PG G tn fn inst s /\
  (!fuel. active_inst fn inst s ==>
     step_inst fuel E inst s = step_inst fuel C inst s)
Proof
  strip_tac >> conj_tac
  >- (drule guarded_frame_reachable_replay >> disch_then irule >> metis_tac[]) >>
  drule guarded_frame_reachable_plain >> strip_tac >>
  drule_all frame_reachable_ctx_agree_back >> simp[]
QED

Theorem inliner_checked_reachable_ctx_agree_back:
  ctx_agree R C E /\ E.ctx_entry = C.ctx_entry /\
  (!entry. C.ctx_entry = SOME entry ==> R entry) /\
  (ctx_has_dalloca E <=> ctx_has_dalloca C) /\
  inliner_checked_reachable vs E stk PG G tn fn inst s ==>
  inliner_checked_reachable vs C stk PG G tn fn inst s /\
  (!fuel. active_inst fn inst s ==>
     step_inst fuel E inst s = step_inst fuel C inst s)
Proof
  strip_tac >>
  `!i s. inliner_allocation_fits vs E i s <=> inliner_allocation_fits vs C i s` by
    simp[inliner_allocation_fits_def] >>
  `!s. inliner_headroom_at E s <=> inliner_headroom_at C s` by
    simp[inliner_headroom_at_def] >>
  fs[inliner_checked_reachable_def] >>
  drule_all frame_reachable_while_ctx_agree_back >> simp[]
QED
