Theory functionInlinerSiteGuardedTaint
Ancestors
  functionInlinerSiteReach functionInlinerSiteGuardedOffsets functionInlinerSiteShape
  functionInlinerSiteGuard functionInlinerSiteRel functionInlinerSiteInv
  functionInlinerDefs functionInlinerContract o1PassContract contextRawReachable fcgDefs
  o1ContractLowerDloadTaint lowerDloadRequestObservation o1LowerDloadShared
  ptrDiscipline venomWf venomState list pred_set

(* Widen the shared-state agreement masks to the source dead sets. *)
Theorem guarded_shared_storage_taint[local]:
  dead_wf D /\ s.vs_call_ctx.cc_address = t.vs_call_ctx.cc_address /\
  ld_shared_agree D s.vs_call_ctx.cc_address tn s t /\
  tn.t_stor SUBSET D.d_stor s.vs_call_ctx.cc_address
    (s.vs_accounts s.vs_call_ctx.cc_address).storage /\
  tn.t_trans SUBSET D.d_trans s.vs_call_ctx.cc_address
    (s.vs_transient s.vs_call_ctx.cc_address) /\
  tt.t_stor SUBSET tn.t_stor /\ tt.t_trans SUBSET tn.t_trans ==>
  tt.t_stor SUBSET D.d_stor t.vs_call_ctx.cc_address
    (t.vs_accounts t.vs_call_ctx.cc_address).storage /\
  tt.t_trans SUBSET D.d_trans t.vs_call_ctx.cc_address
    (t.vs_transient t.vs_call_ctx.cc_address)
Proof
  strip_tac >> conj_tac
  >- (drule_all ld_shared_accounts_observe >> simp[accounts_agree_except_def] >>
      strip_tac >> irule dead_stor_taint_transport >> goal_assum drule >>
      simp[] >> metis_tac[]) >>
  drule_all ld_shared_transient_observe >> simp[transient_agree_except_def] >>
  strip_tac >> irule dead_trans_taint_transport >> goal_assum drule >>
  simp[] >> metis_tac[]
QED

Theorem guarded_final_obs_taint[local]:
  dead_wf D /\ inliner_guarded_taint D C vs /\
  inliner_guarded_final_taint vs C s tn R /\
  s.vs_call_ctx.cc_address = t.vs_call_ctx.cc_address /\
  ld_shared_agree D s.vs_call_ctx.cc_address tn s t /\
  LENGTH s.vs_returndata = LENGTH t.vs_returndata /\
  (!i. i < LENGTH s.vs_returndata /\ i NOTIN R ==>
       EL i s.vs_returndata = EL i t.vs_returndata) /\
  tt.t_stor SUBSET tn.t_stor /\ tt.t_trans SUBSET tn.t_trans /\
  tt.t_imm SUBSET tn.t_imm /\ Rt SUBSET R ==>
  tt.t_stor SUBSET D.d_stor t.vs_call_ctx.cc_address
    (t.vs_accounts t.vs_call_ctx.cc_address).storage /\
  tt.t_trans SUBSET D.d_trans t.vs_call_ctx.cc_address
    (t.vs_transient t.vs_call_ctx.cc_address) /\
  tt.t_imm SUBSET D.d_imm t.vs_immutables /\ Rt SUBSET D.d_ret t.vs_returndata
Proof
  strip_tac >>
  qpat_x_assum `inliner_guarded_taint _ _ _`
    (drule_then strip_assume_tac o CONJUNCT2 o REWRITE_RULE [inliner_guarded_taint_def]) >>
  drule_all guarded_shared_storage_taint >> strip_tac >> asm_rewrite_tac[] >>
  conj_tac
  >- (drule_all ld_shared_immutables_observe >> strip_tac >>
      irule dead_imm_taint_transport >> goal_assum drule >> metis_tac[]) >>
  irule dead_ret_taint_transport >> goal_assum drule >>
  fs[SUBSET_DEF] >> metis_tac[]
QED

Theorem guarded_request_outside_window[local]:
  EVERY wf_function C.ctx_functions /\
  guarded_frame_reachable vs C stk PG G tn fn inst s /\
  inst.inst_opcode <> INVOKE /\ step_inst fuel C inst s = OK s' /\
  LENGTH s.vs_requests < LENGTH s'.vs_requests ==>
  ~inliner_cut_safe_window fn s
Proof
  strip_tac >> strip_tac >>
  drule_then strip_assume_tac guarded_frame_reachable_members >>
  `ALL_DISTINCT (fn_labels fn)` by
    (qpat_x_assum `EVERY wf_function _` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     disch_then drule >> simp[wf_function_def]) >>
  drule_all inliner_cut_safe_window_active_opcode >> strip_tac >>
  drule_all ld_request_growth_external >> simp[]
QED

Theorem inline_site_guarded_taint_transport:
  !D C vs reach callee site_id ist fns ist' lo.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist /\
    fixed_region_reserved lo C /\ inliner_guarded_access lo C vs ==>
    inliner_guarded_taint D (C with ctx_functions := fns) vs
Proof
  rpt gen_tac >> strip_tac >>
  `inliner_guarded_taint D C vs` by fs[inliner_guarded_site_inv_def] >>
  `EVERY wf_function (C with ctx_functions := fns).ctx_functions` by
    (simp[] >> qpat_assum `inliner_guarded_site_inv _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [inliner_guarded_site_inv_def]) >>
     drule_all inline_at_site_structure_fresh >>
     disch_then (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)) >>
  `(C with ctx_functions := fns) = (C with ctx_functions := fns)` by REFL_TAC >>
  drule_all inline_site_reach_back >>
  disch_then (CONJUNCTS_THEN2 (mk_asm "request_back") (mk_asm "halt_back")) >>
  rewrite_tac[inliner_guarded_taint_def] >> conj_tac
  >- (map_every qx_gen_tac [`tstk`, `tPG`, `tG`, `ttn`, `tfn`, `ti`, `t`, `fuel`, `z`] >>
      strip_tac >>
      drule_then assume_tac inliner_checked_reachable_guarded >>
      `~inliner_cut_safe_window tfn t` by
        (irule guarded_request_outside_window >> goal_assum drule >> metis_tac[]) >>
      asm_x "request_back" (drule_all_then strip_assume_tac) >>
      qpat_x_assum `!fuel t'. ti.inst_opcode <> INVOKE /\ _ ==> _`
        (drule_all_then strip_assume_tac) >>
      (* The source taint bound is at s, not the result of its OK step. *)
      qpat_assum `inliner_guarded_taint _ _ _`
        (drule_all_then strip_assume_tac o CONJUNCT1 o
         REWRITE_RULE [inliner_guarded_taint_def]) >>
      `s.vs_call_ctx.cc_address = t.vs_call_ctx.cc_address /\
       ld_shared_agree D s.vs_call_ctx.cc_address tn s t` by
        (qpat_assum `frame.if_state = s` (SUBST1_TAC o SYM) >>
         qpat_x_assum `inl_R _ _ _ _ _ _ _ _`
           (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
         qpat_assum `frame.if_state.vs_call_ctx = t.vs_call_ctx` (SUBST1_TAC o SYM) >>
         simp[]) >>
      drule_all guarded_shared_storage_taint >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  asm_x "halt_back" (drule_then strip_assume_tac) >>
  drule_all guarded_final_obs_taint >> simp[]
QED
