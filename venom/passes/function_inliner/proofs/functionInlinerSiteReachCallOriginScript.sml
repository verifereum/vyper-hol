Theory functionInlinerSiteReachCallOrigin
Ancestors
  o1LowerDloadOccurrence ptrDiscipline lowerDloadPtrRawReachable contextCodegenRel
  functionInlinerSiteGuard list
  venomExecSemantics venomExecProofs venomInstProofs o1LowerDloadJointRestore venomState

(* Every suspended caller in a guarded prefix has a guarded call-site
   witness with exactly the saved variable taint. *)

Theorem inl_reach_guarded_saved_calls:
  !vs C stk PG G tn fn i s.
    guarded_frame_reachable vs C stk PG G tn fn i s ==>
    !before cf after. stk = before ++ cf::after ==>
      ?tn0. guarded_frame_reachable vs C after cf.cf_params cf.cf_prov tn0
               cf.cf_fn cf.cf_inst cf.cf_state /\ tn0.t_var = cf.cf_tvar
Proof
  ho_match_mp_tac guarded_frame_reachable_strongind >> simp[] >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >> disch_tac
  >- (Cases_on `before` >> gvs[] >> metis_tac[])
  >> first_x_assum (qspecl_then [`f::before`, `cf`, `after`] mp_tac) >> simp[]
QED
