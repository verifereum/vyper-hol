Theory functionInlinerResultTransport
Ancestors
  o2FunctionInlinerContract
  functionInlinerSiteRun functionInlinerContract o1PassContract
  ptrDiscipline passSimulationDefs unitTransformDefs stateEquivProps
  venomExecSemantics venomState

(* The two observations compose independently: the masked simulation need
   not use the same fuel witness as the exact Revert transport. *)
Theorem inliner_result_transport_laws_at:
  !D vs. dead_wf D ==>
    (!A. inliner_shape_ok_at shape A ==>
      (ctx_sim D A A vs vs /\
        (!fuel s. run_context fuel A vs = Abort Revert_abort s ==>
          ?fuel' t. run_context fuel' A vs = Abort Revert_abort t /\
                    t.vs_returndata = s.vs_returndata))) /\
    (!A B F.
      (ctx_sim D A B vs vs /\
        (!fuel s. run_context fuel A vs = Abort Revert_abort s ==>
          ?fuel' t. run_context fuel' B vs = Abort Revert_abort t /\
                    t.vs_returndata = s.vs_returndata)) /\
      (ctx_sim D B F vs vs /\
        (!fuel s. run_context fuel B vs = Abort Revert_abort s ==>
          ?fuel' t. run_context fuel' F vs = Abort Revert_abort t /\
                    t.vs_returndata = s.vs_returndata)) ==>
      (ctx_sim D A F vs vs /\
        (!fuel s. run_context fuel A vs = Abort Revert_abort s ==>
          ?fuel' t. run_context fuel' F vs = Abort Revert_abort t /\
                    t.vs_returndata = s.vs_returndata)))
Proof
  simp[LET_THM] >> rpt gen_tac >> disch_tac >> conj_tac
  >- (rpt strip_tac
      >- (rw[ctx_sim_def] >> qexists_tac `fuel` >>
          irule unit_result_rel_dead_result_rel >>
          `(?post. run_context fuel A vs = Halt post) \/
           (?tag post. run_context fuel A vs = Abort tag post)` by
            metis_tac[inl_context_result_cases_at] >>
          gvs[unit_result_rel_def, observable_equiv_refl]) >>
      map_every qexists_tac [`fuel`, `s`] >> simp[]) >>
  rpt strip_tac
  >- (fs[ctx_sim_def] >> rpt strip_tac >>
      qpat_x_assum `!n. terminates (run_context n A vs) ==> _`
        (qspec_then `fuel` mp_tac) >> simp[] >>
      disch_then (qx_choose_then `mid` assume_tac) >>
      `terminates (run_context mid B vs)` by
        metis_tac[dead_result_rel_terminates] >>
      qpat_x_assum `!n. terminates (run_context n B vs) ==> _`
        (qspec_then `mid` mp_tac) >> simp[] >>
      disch_then (qx_choose_then `last` assume_tac) >>
      qexists_tac `last` >> irule dead_result_rel_trans >>
      conj_tac >- simp[] >>
      qexists_tac `run_context mid B vs` >> simp[]) >>
  qpat_x_assum `!n u. run_context n A vs = Abort Revert_abort u ==> _`
    (qspecl_then [`fuel`, `s`] mp_tac) >> simp[] >>
  disch_then (qx_choose_then `mid` (qx_choose_then `post` strip_assume_tac)) >>
  qpat_x_assum `!n u. run_context n B vs = Abort Revert_abort u ==> _`
    (qspecl_then [`mid`, `post`] mp_tac) >> simp[]
QED

Theorem inliner_result_transport_laws:
  !D vs. dead_wf D ==>
    (!A. inliner_shape_ok A ==>
      (ctx_sim D A A vs vs /\
        (!fuel s. run_context fuel A vs = Abort Revert_abort s ==>
          ?fuel' t. run_context fuel' A vs = Abort Revert_abort t /\
                    t.vs_returndata = s.vs_returndata))) /\
    (!A B F.
      (ctx_sim D A B vs vs /\
        (!fuel s. run_context fuel A vs = Abort Revert_abort s ==>
          ?fuel' t. run_context fuel' B vs = Abort Revert_abort t /\
                    t.vs_returndata = s.vs_returndata)) /\
      (ctx_sim D B F vs vs /\
        (!fuel s. run_context fuel B vs = Abort Revert_abort s ==>
          ?fuel' t. run_context fuel' F vs = Abort Revert_abort t /\
                    t.vs_returndata = s.vs_returndata)) ==>
      (ctx_sim D A F vs vs /\
        (!fuel s. run_context fuel A vs = Abort Revert_abort s ==>
          ?fuel' t. run_context fuel' F vs = Abort Revert_abort t /\
                    t.vs_returndata = s.vs_returndata)))
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inliner_result_transport_laws_at))
QED
