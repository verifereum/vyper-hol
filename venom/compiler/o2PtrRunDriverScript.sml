Theory o2PtrRunDriver
Ancestors
  ptrDiscipline contextCodegenRel decodeAbortDefs venomExecSemantics
  venomState venomInst finite_map list

Definition pullback_at_def:
  pullback_at Q vs C B stk' PG' G' tn' target j t <=>
    ?stk PG G tn func i s.
      frame_reachable_while Q vs C stk PG G tn func i s /\
      B stk PG G tn func i s stk' PG' G' tn' target j t
End

Definition pullback_return_case_def:
  pullback_return_case Q ctx R <=>
  (!f stk PG G tn fn rinst s ret s_end s' inst' fuel.
     R (f::stk) PG G tn fn rinst s /\
     active_inst fn rinst s /\ Q G tn fn rinst s /\
     step_inst fuel ctx rinst s = IntRet ret s_end /\
     bind_outputs f.cf_inst.inst_outputs ret.iret_values
       (adopt_return_fmp ret (merge_callee_state f.cf_state s_end)) =
       SOME s' /\
     active_inst f.cf_fn inst'
       (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) ==>
     R stk f.cf_params
       (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
       (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
       f.cf_fn inst' (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx))
End

Definition pullback_cases_def:
  pullback_cases Q vs0 ctx R <=>
  (!name fn lbl inst s1.
     ctx.ctx_entry = SOME name /\
     lookup_function name ctx.ctx_functions = SOME fn /\
     fn_entry_label fn = SOME lbl /\
     enters_block fn
       (vs0 with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                    vs_inst_idx := 0 |>) s1 /\
     active_inst fn inst s1 ==>
     R [] [] FEMPTY entry_taint fn inst s1) /\
  (!stk PG G tn fn inst inst' s s' fuel.
     R stk PG G tn fn inst s /\
     active_inst fn inst s /\ Q G tn fn inst s /\
     ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
     step_inst fuel ctx inst s = OK s' /\
     active_inst fn inst' (s' with vs_inst_idx := SUC s.vs_inst_idx) ==>
     R stk PG (step_prov PG G inst s')
       (step_taint inst s s' tn) fn inst'
       (s' with vs_inst_idx := SUC s.vs_inst_idx)) /\
  (!stk PG G tn fn inst inst' s s' s1 fuel.
     R stk PG G tn fn inst s /\
     active_inst fn inst s /\ Q G tn fn inst s /\
     is_terminator inst.inst_opcode /\ step_inst fuel ctx inst s = OK s' /\
     ~s'.vs_halted /\ enters_block fn s' s1 /\ active_inst fn inst' s1 ==>
     R stk PG (entry_prov fn s' G)
       (entry_taint_vars fn s' tn) fn inst' s1) /\
  (!stk PG G tn caller inv s nm ops callee args cs s1 inst.
     R stk PG G tn caller inv s /\
     active_inst caller inv s /\ Q G tn caller inv s /\
     inv.inst_opcode = INVOKE /\ decode_invoke inv = SOME (nm, ops) /\
     lookup_function nm ctx.ctx_functions = SOME callee /\
     eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
     enters_block callee cs s1 /\ active_inst callee inst s1 ==>
     R
       (<| cf_fn := caller; cf_inst := inv; cf_state := s;
           cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |> :: stk)
       (MAP (op_prov G) ops) FEMPTY (tn with t_var := FEMPTY) callee inst s1) /\
  pullback_return_case Q ctx R
End

Theorem frame_pullback_from_cases:
  pullback_cases Q' vs' C' (pullback_at Q vs C B) ==>
  !stk' PG' G' tn' target j t.
    frame_reachable_while Q' vs' C' stk' PG' G' tn' target j t ==>
    pullback_at Q vs C B stk' PG' G' tn' target j t
Proof
  strip_tac >>
  mp_tac (Q.SPEC
    `\R s0 K stk ps gs ta func i s.
       R = Q' /\ s0 = vs' /\ K = C' ==>
       pullback_at Q vs C B stk ps gs ta func i s` frame_reachable_while_ind) >>
  BETA_TAC >> impl_tac
  >- (fs[pullback_cases_def, pullback_return_case_def] >>
      rpt conj_tac >> rpt gen_tac >> strip_tac >> rpt strip_tac >> gvs[] >>
      metis_tac[]) >>
  disch_then (qspecl_then [`Q'`, `vs'`, `C'`] mp_tac) >> simp[]
QED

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

Definition ptr_run_ok_def:
  ptr_run_ok (lo:num) ctx vs <=>
    lo <= vs.vs_alloca_next /\
    !stk PG G tn fn inst s.
      frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
        vs ctx stk PG G tn fn inst s ==>
      (ptr_state_ok lo G tn fn inst s \/ decode_stop G tn fn s) /\
      allocas_from lo s /\
      (ctx_has_dalloca ctx ==> allocas_below_fmp s)
End

Definition pulls_back_def:
  pulls_back vs vs' C C' B <=>
    !stk PG G tn fn i s.
      frame_reachable_while (\G tn fn i s. ~decode_stop G tn fn s)
        vs' C' stk PG G tn fn i s ==>
      pullback_or_stopped (\G tn fn i s. ~decode_stop G tn fn s)
        vs C B stk PG G tn fn i s
End

Definition boundary_run_ok_def:
  boundary_run_ok lo vs C B <=>
    !stk PG G tn fn i s stk' PG' G' tn' fn' j t.
      frame_reachable_while (\G tn fn i s. ~decode_stop G tn fn s)
        vs C stk PG G tn fn i s /\
      B stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
      ~decode_stop G tn fn s /\ ptr_state_ok lo G tn fn i s ==>
      (ptr_state_ok lo G' tn' fn' j t \/ decode_stop G' tn' fn' t) /\
      alloc_bound_ok s t
End

Theorem driver_ptr_run_carry:
  lo <= vs'.vs_alloca_next /\ ptr_run_ok lo C vs /\
  (ctx_has_dalloca C' ==> ctx_has_dalloca C) /\
  boundary_run_ok lo vs C B /\ pulls_back vs vs' C C' B ==>
  ptr_run_ok lo C' vs'
Proof
  simp[ptr_run_ok_def, boundary_run_ok_def, pulls_back_def, alloc_bound_ok_def] >>
  qabbrev_tac `Q = \G tn fn (inst:instruction) s. ~decode_stop G tn fn s` >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum drule >>
  simp[pullback_or_stopped_def, pullback_at_def, alloc_bound_ok_def] >>
  strip_tac >> metis_tac[]
QED

Definition pulls_back_plain_def:
  pulls_back_plain vs vs' C C' B <=>
    !stk PG G tn fn i s.
      frame_reachable_while (\G tn fn i s. ~decode_stop G tn fn s)
        vs' C' stk PG G tn fn i s ==>
      pullback_at (\G tn fn i s. ~decode_stop G tn fn s)
        vs C B stk PG G tn fn i s
End

Definition boundary_union_ok_def:
  boundary_union_ok lo vs C B <=>
    !stk PG G tn fn i s stk' PG' G' tn' fn' j t.
      frame_reachable_while (\G tn fn i s. ~decode_stop G tn fn s)
        vs C stk PG G tn fn i s /\
      B stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
      (ptr_state_ok lo G tn fn i s \/ decode_stop G tn fn s) ==>
      (ptr_state_ok lo G' tn' fn' j t \/ decode_stop G' tn' fn' t) /\
      alloc_bound_ok s t
End

Theorem driver_ptr_run_carry_plain:
  lo <= vs'.vs_alloca_next /\ ptr_run_ok lo C vs /\
  (ctx_has_dalloca C' ==> ctx_has_dalloca C) /\
  boundary_union_ok lo vs C B /\ pulls_back_plain vs vs' C C' B ==>
  ptr_run_ok lo C' vs'
Proof
  simp[ptr_run_ok_def, boundary_union_ok_def, pulls_back_plain_def,
       alloc_bound_ok_def] >>
  qabbrev_tac `Q = \G tn fn (inst:instruction) s. ~decode_stop G tn fn s` >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum drule >> simp[pullback_at_def] >>
  strip_tac >> metis_tac[]
QED
