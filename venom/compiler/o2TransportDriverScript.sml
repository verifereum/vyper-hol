Theory o2TransportDriver
Ancestors
  o2FramePullbackTrial ptrDiscipline decodeAbortDefs contextCodegenRel venomState venomInst list

Definition alloc_bound_ok_def:
  alloc_bound_ok s t <=>
    t.vs_fmp = s.vs_fmp /\ t.vs_initial_fmp = s.vs_initial_fmp /\
    t.vs_alloca_next <= s.vs_alloca_next /\
    (!lo. allocas_from lo s ==> allocas_from lo t) /\
    (allocas_below_fmp s ==> allocas_below_fmp t)
End

Definition pullback_or_stopped_def:
  pullback_or_stopped Q vs C B stk' PG' G' tn' fn' j t <=>
    pullback_at Q vs C
      (\stk PG G tn fn i s stk' PG' G' tn' fn' j t.
         B stk PG G tn fn i s stk' PG' G' tn' fn' j t /\ ~decode_stop G tn fn s)
      stk' PG' G' tn' fn' j t \/
    decode_stop G' tn' fn' t /\
    ?stk PG G tn fn i s.
      frame_reachable_while Q vs C stk PG G tn fn i s /\ alloc_bound_ok s t
End

Definition stop_transfer_prefix_def:
  stop_transfer_prefix Q vs C paired deleted B <=>
    !stk PG G tn fn i s stk' PG' G' tn' fn' j t bb k.
      frame_reachable_while Q vs C stk PG G tn fn i s /\
      decode_stop G tn fn s /\ active_inst fn' j t /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      s.vs_inst_idx <= k /\ k < LENGTH bb.bb_instructions /\
      paired (EL k bb.bb_instructions) j /\
      (!p. s.vs_inst_idx <= p /\ p < k ==> deleted fn (EL p bb.bb_instructions)) /\
      B stk PG G tn fn i s stk' PG' G' tn' fn' j t ==>
      decode_stop G' tn' fn' t
End

Theorem frame_pullback_rel:
  pullback_cases Q' vs' C' R ==>
  !stk' PG' G' tn' fn' j t.
    frame_reachable_while Q' vs' C' stk' PG' G' tn' fn' j t ==>
    R stk' PG' G' tn' fn' j t
Proof
  strip_tac >>
  mp_tac (Q.SPEC
    `\R0 s0 K stk ps gs ta func i s.
       R0 = Q' /\ s0 = vs' /\ K = C' ==> R stk ps gs ta func i s`
    frame_reachable_while_ind) >>
  BETA_TAC >> impl_tac
  >- (fs[pullback_cases_def, pullback_return_case_def] >>
      rpt conj_tac >> rpt gen_tac >> strip_tac >> rpt strip_tac >> gvs[] >>
      metis_tac[]) >>
  disch_then (qspecl_then [`Q'`, `vs'`, `C'`] mp_tac) >> simp[]
QED
