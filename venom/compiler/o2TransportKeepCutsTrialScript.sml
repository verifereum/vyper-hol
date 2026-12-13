Theory o2TransportKeepCutsTrial
Ancestors
  o2TransportKeepTrial o2FramePullbackTrial ptrDiscipline contextCodegenRel
  venomExecSemantics venomState venomInst stateFrame list finite_map pred_set words

Definition caller_at_keep_def:
  caller_at_keep src = if src then keep_caller else
    keep_caller with fn_blocks :=
      [<|bb_label := "entry"; bb_instructions :=
        [mk_inst 1 INVOKE [Label "callee"; Lit 0w] ["result"];
         mk_inst 2 ASSERT [Var "result"] []; mk_inst 3 STOP [] []]|>]
End

Definition context_at_keep_def:
  context_at_keep src = if src then keep_source else keep_target
End

Definition start_at_keep_def:
  start_at_keep src = if src then keep_witness else keep_initial
End

Definition invoke_site_def:
  invoke_site = mk_inst 1 INVOKE [Label "callee"; Lit 0w] ["result"]
End

Definition at_invoke_def:
  at_invoke src =
    if src then (update_var "dead" 99w keep_initial) with vs_inst_idx := 1
    else keep_initial
End

Definition at_callee_def:
  at_callee = THE (setup_callee keep_callee [0w] keep_initial)
End

Definition after_retpc_def:
  after_retpc = (update_var "pc" 0w at_callee) with vs_inst_idx := 1
End

Definition at_return_def:
  at_return =
    (update_var "live" 7w after_retpc) with
       <|vs_inst_idx := 2; vs_gas_readings := []|>
End

Definition keep_saved_frame_def:
  keep_saved_frame src =
    <|cf_fn := caller_at_keep src; cf_inst := invoke_site;
      cf_state := at_invoke src; cf_params := []; cf_prov := FEMPTY;
      cf_tvar := if src then FEMPTY |+ ("dead",{}) else FEMPTY|>
End

Definition after_return_def:
  after_return src =
    (update_var "result" 7w (merge_callee_state (at_invoke src) at_return))
      with vs_inst_idx := if src then 2 else 1
End

val () = computeLib.temp_set_EVAL_skip boolSyntax.conditional (SOME 1);
val () = computeLib.add_funs
  [active_inst_def, enters_block_def, eval_phis_def, phi_prefix_length_def,
   FLOOKUP_UPDATE, FLOOKUP_EMPTY, DRESTRICT_FEMPTY,
   SIMP_RULE (srw_ss()) [] (Q.SPEC `FEMPTY` DRESTRICT_FUPDATE)];

Triviality reset_entry_taint[simp]:
  entry_taint with t_var := FEMPTY = entry_taint
Proof
  simp[entry_taint_def]
QED

Triviality source_entry:
  frame_reachable_while (\_ _ _ _ _. T) keep_witness keep_source
    [] [] FEMPTY entry_taint keep_caller (mk_inst 0 GAS [] ["dead"]) keep_witness
Proof
  irule (Q.INST [`name` |-> `"entry"`, `lbl` |-> `"entry"`]
          (SPEC_ALL frame_reachable_while_entry)) >>
  simp[active_inst_def, enters_block_def] >> EVAL_TAC >> simp[eval_phis_def, phi_prefix_length_def]
QED

Theorem keep_invoke_reachable:
  !src. frame_reachable_while (\_ _ _ _ _. T) (start_at_keep src) (context_at_keep src)
    [] [] FEMPTY ((entry_taint) with t_var := (keep_saved_frame src).cf_tvar)
    (caller_at_keep src) invoke_site (at_invoke src)
Proof
  Cases
  >~ [`start_at_keep F`] >- (simp[start_at_keep_def, context_at_keep_def, caller_at_keep_def,
           at_invoke_def, keep_saved_frame_def] >>
      irule (Q.INST [`name` |-> `"entry"`, `lbl` |-> `"entry"`]
              (SPEC_ALL frame_reachable_while_entry)) >>
      simp[keep_target_code, active_inst_def, enters_block_def] >> EVAL_TAC >> simp[eval_phis_def, phi_prefix_length_def]) >>
  simp[start_at_keep_def, context_at_keep_def, caller_at_keep_def,
       at_invoke_def, keep_saved_frame_def] >>
  mp_tac (Q.SPECL [`\_ _ _ _ _. T`,`keep_witness`,`keep_source`,`[]`,`[]`,
                   `FEMPTY`,`entry_taint`,`keep_caller`,`mk_inst 0 GAS [] ["dead"]`,
                   `invoke_site`,`keep_witness`,`update_var "dead" 99w keep_initial`,`0`]
           frame_reachable_while_next) >>
  impl_tac >- (simp[source_entry, keep_gas_deleted_step] >> EVAL_TAC >> simp[eval_phis_def, phi_prefix_length_def]) >>
  EVAL_TAC >> simp[GSPEC_F, GSYM arithmeticTheory.NOT_LESS]
QED

Theorem keep_callee_reachable:
  !src. frame_reachable_while (\_ _ _ _ _. T) (start_at_keep src) (context_at_keep src)
    [keep_saved_frame src] [NONE] FEMPTY entry_taint
    keep_callee (mk_inst 4 RETPC_PARAM [Lit 0w] ["pc"]) at_callee
Proof
  gen_tac >>
  mp_tac (Q.SPECL [`\_ _ _ _ _. T`,`start_at_keep src`,`context_at_keep src`,
    `[]`,`[]`,`FEMPTY`,`entry_taint with t_var := (keep_saved_frame src).cf_tvar`,
    `caller_at_keep src`,`invoke_site`,`at_invoke src`,`"callee"`,`[Lit 0w]`,
    `keep_callee`,`[0w]`,`at_callee`,`at_callee`,
    `mk_inst 4 RETPC_PARAM [Lit 0w] ["pc"]`] frame_reachable_while_call) >>
  impl_tac >- (simp[keep_invoke_reachable] >> Cases_on `src` >> simp[context_at_keep_def, keep_target_code] >> EVAL_TAC >> simp[eval_phis_def, phi_prefix_length_def]) >>
  simp[keep_saved_frame_def, entry_taint_def, op_prov_def]
QED

Triviality keep_param_reachable:
  !src. frame_reachable_while (\_ _ _ _ _. T) (start_at_keep src) (context_at_keep src)
    [keep_saved_frame src] [NONE] FEMPTY
    (entry_taint with t_var := FEMPTY |+ ("pc",{}))
    keep_callee (mk_inst 5 GAS [] ["live"]) after_retpc
Proof
  gen_tac >>
  mp_tac (Q.SPECL [`\_ _ _ _ _. T`,`start_at_keep src`,`context_at_keep src`,
    `[keep_saved_frame src]`,`[NONE]`,`FEMPTY`,`entry_taint`,`keep_callee`,
    `mk_inst 4 RETPC_PARAM [Lit 0w] ["pc"]`,`mk_inst 5 GAS [] ["live"]`,
    `at_callee`,`update_var "pc" 0w at_callee`,`0`] frame_reachable_while_next) >>
  impl_tac >- (simp[keep_callee_reachable, step_inst_non_invoke] >> EVAL_TAC >> simp[eval_phis_def, phi_prefix_length_def]) >>
  EVAL_TAC >> simp[GSPEC_F, GSYM arithmeticTheory.NOT_LESS]
QED

Theorem keep_ret_reachable:
  !src. frame_reachable_while (\_ _ _ _ _. T) (start_at_keep src) (context_at_keep src)
    [keep_saved_frame src] [NONE] FEMPTY
    (entry_taint with t_var := FEMPTY |+ ("pc",{}) |+ ("live",{}))
    keep_callee (mk_inst 6 RET [Var "live"; Var "pc"] []) at_return
Proof
  gen_tac >>
  mp_tac (Q.SPECL [`\_ _ _ _ _. T`,`start_at_keep src`,`context_at_keep src`,
    `[keep_saved_frame src]`,`[NONE]`,`FEMPTY`,
    `entry_taint with t_var := FEMPTY |+ ("pc",{})`,`keep_callee`,
    `mk_inst 5 GAS [] ["live"]`,`mk_inst 6 RET [Var "live"; Var "pc"] []`,
    `after_retpc`,`at_return with vs_inst_idx := 1`,`0`] frame_reachable_while_next) >>
  impl_tac >- (simp[keep_param_reachable, step_inst_non_invoke] >> EVAL_TAC >> simp[eval_phis_def, phi_prefix_length_def]) >>
  EVAL_TAC >> simp[GSPEC_F, GSYM arithmeticTheory.NOT_LESS]
QED

Theorem keep_caller_resume_reachable:
  !src. frame_reachable_while (\_ _ _ _ _. T) (start_at_keep src) (context_at_keep src)
    [] [] FEMPTY (entry_taint with t_var := (keep_saved_frame src).cf_tvar)
    (caller_at_keep src) (mk_inst 2 ASSERT [Var "result"] []) (after_return src)
Proof
  gen_tac >>
  qabbrev_tac `ret = THE (case step_inst 0 (context_at_keep src)
      (mk_inst 6 RET [Var "live"; Var "pc"] []) at_return of
       IntRet r s => SOME r | _ => NONE)` >>
  mp_tac (Q.SPECL [`\_ _ _ _ _. T`,`start_at_keep src`,`context_at_keep src`,
    `keep_saved_frame src`,`[]`,`[NONE]`,`FEMPTY`,
    `entry_taint with t_var := FEMPTY |+ ("pc",{}) |+ ("live",{})`,`keep_callee`,
    `mk_inst 6 RET [Var "live"; Var "pc"] []`,`at_return`,`ret`,`at_return`,
    `after_return src with vs_inst_idx := (at_invoke src).vs_inst_idx`,
    `mk_inst 2 ASSERT [Var "result"] []`,`0`] frame_reachable_while_ret) >>
  impl_tac >- (simp[keep_ret_reachable, Abbr `ret`, step_inst_non_invoke] >> Cases_on `src` >> EVAL_TAC >> simp[eval_phis_def, phi_prefix_length_def]) >>
  Cases_on `src` >> EVAL_TAC >> simp[GSPEC_F, GSYM arithmeticTheory.NOT_LESS, DRESTRICT_FUPDATE]
QED

Theorem keep_call_pairs:
  keep_frame_agrees ["dead"] (at_invoke T) (at_invoke F) /\
  keep_frame_agrees ["dead"] at_callee at_callee /\
  keep_frame_agrees ["dead"] at_return at_return /\
  keep_frame_agrees ["dead"] (after_return T) (after_return F)
Proof
  simp[keep_frame_agrees_def, keep_gas_frame_def, execution_frame_def,
       at_invoke_def, after_return_def, lookup_var_def, update_var_def,
       FLOOKUP_UPDATE, merge_callee_state_def] >>
  EVAL_TAC >> simp[eval_phis_def, phi_prefix_length_def]
QED

Definition keep_ghosts_agree_def:
  keep_ghosts_agree eliminated G tn G' tn' <=>
    DRESTRICT G (COMPL (set eliminated)) = DRESTRICT G' (COMPL (set eliminated)) /\
    (tn with t_var := DRESTRICT tn.t_var (COMPL (set eliminated))) =
      (tn' with t_var := DRESTRICT tn'.t_var (COMPL (set eliminated)))
End

Definition keep_case_pair_def:
  keep_case_pair eliminated paired_inst stk PG G tn fn i s stk' PG' G' tn' fn' j t <=>
    fn.fn_name = fn'.fn_name /\ paired_inst i j /\ PG = PG' /\
    keep_ghosts_agree eliminated G tn G' tn' /\ keep_frame_agrees eliminated s t /\
    LIST_REL
      (\f f'. f.cf_fn.fn_name = f'.cf_fn.fn_name /\
        paired_inst f.cf_inst f'.cf_inst /\ f.cf_params = f'.cf_params /\
        keep_ghosts_agree eliminated f.cf_prov (entry_taint with t_var := f.cf_tvar)
          f'.cf_prov (entry_taint with t_var := f'.cf_tvar) /\
        keep_frame_agrees eliminated f.cf_state f'.cf_state) stk stk'
End

Theorem keep_gas_pullback_cut:
  pullback_at (\_ _ _ _ _. T) keep_witness keep_source (keep_case_pair ["dead"] $=)
    [] [] FEMPTY entry_taint (caller_at_keep F) (mk_inst 2 ASSERT [Var "result"] [])
    (after_return F)
Proof
  simp[pullback_at_def] >>
  qexistsl_tac [`[]`,`[]`,`FEMPTY`,`entry_taint with t_var := (keep_saved_frame T).cf_tvar`,
               `caller_at_keep T`,`mk_inst 2 ASSERT [Var "result"] []`,`after_return T`] >>
  conj_tac
  >- (mp_tac (Q.SPEC `T` keep_caller_resume_reachable) >>
      simp[start_at_keep_def, context_at_keep_def]) >>
  simp[keep_case_pair_def, keep_ghosts_agree_def, keep_call_pairs, keep_saved_frame_def,
       caller_at_keep_def, keep_caller_def, mk_raw_function_def, DRESTRICT_FUPDATE, entry_taint_def]
QED

Theorem keep_entry_pullback_cut:
  pullback_at (\_ _ _ _ _. T) keep_witness keep_source (keep_case_pair ["dead"] $=)
    [] [] FEMPTY entry_taint (caller_at_keep F) invoke_site (at_invoke F)
Proof
  simp[pullback_at_def] >>
  qexistsl_tac [`[]`,`[]`,`FEMPTY`,`entry_taint with t_var := (keep_saved_frame T).cf_tvar`,
    `caller_at_keep T`,`invoke_site`,`at_invoke T`] >>
  conj_tac
  >- (mp_tac (Q.SPEC `T` keep_invoke_reachable) >>
      simp[start_at_keep_def, context_at_keep_def]) >>
  simp[keep_case_pair_def, keep_ghosts_agree_def, keep_call_pairs, keep_saved_frame_def,
       caller_at_keep_def, keep_caller_def, mk_raw_function_def, DRESTRICT_FUPDATE, entry_taint_def]
QED

Triviality keep_callee_boundary:
  keep_ghosts_agree ["dead"] G tn G tn /\ keep_frame_agrees ["dead"] s s /\
  keep_frame_agrees ["dead"] (at_invoke T) (at_invoke F) ==>
  keep_case_pair ["dead"] $= [keep_saved_frame T] [NONE] G tn keep_callee i s
    [keep_saved_frame F] [NONE] G tn keep_callee i s
Proof
  simp[keep_case_pair_def, keep_ghosts_agree_def, keep_saved_frame_def,
       caller_at_keep_def, keep_caller_def, mk_raw_function_def, DRESTRICT_FUPDATE]
QED

Theorem keep_callee_pullback_cuts:
  pullback_at (\_ _ _ _ _. T) keep_witness keep_source (keep_case_pair ["dead"] $=)
    [keep_saved_frame F] [NONE] FEMPTY entry_taint
    keep_callee (mk_inst 4 RETPC_PARAM [Lit 0w] ["pc"]) at_callee /\
  pullback_at (\_ _ _ _ _. T) keep_witness keep_source (keep_case_pair ["dead"] $=)
    [keep_saved_frame F] [NONE] FEMPTY (entry_taint with t_var := FEMPTY |+ ("pc",{}))
    keep_callee (mk_inst 5 GAS [] ["live"]) after_retpc /\
  pullback_at (\_ _ _ _ _. T) keep_witness keep_source (keep_case_pair ["dead"] $=)
    [keep_saved_frame F] [NONE] FEMPTY
    (entry_taint with t_var := FEMPTY |+ ("pc",{}) |+ ("live",{}))
    keep_callee (mk_inst 6 RET [Var "live"; Var "pc"] []) at_return
Proof
  simp[pullback_at_def] >> rpt conj_tac
  >- (qexistsl_tac [`[keep_saved_frame T]`,`[NONE]`,`FEMPTY`,`entry_taint`,
       `keep_callee`,`mk_inst 4 RETPC_PARAM [Lit 0w] ["pc"]`,`at_callee`] >>
      mp_tac (Q.SPEC `T` keep_callee_reachable) >>
      simp[start_at_keep_def, context_at_keep_def, keep_callee_boundary, keep_call_pairs,
           keep_ghosts_agree_def])
  >- (qexistsl_tac [`[keep_saved_frame T]`,`[NONE]`,`FEMPTY`,
      `entry_taint with t_var := FEMPTY |+ ("pc",{})`,
      `keep_callee`,`mk_inst 5 GAS [] ["live"]`,`after_retpc`] >>
      mp_tac (Q.SPEC `T` keep_param_reachable) >>
      simp[start_at_keep_def, context_at_keep_def, keep_callee_boundary, keep_call_pairs,
           keep_frame_agrees_def, keep_ghosts_agree_def]) >>
  qexistsl_tac [`[keep_saved_frame T]`,`[NONE]`,`FEMPTY`,
      `entry_taint with t_var := FEMPTY |+ ("pc",{}) |+ ("live",{})`,
      `keep_callee`,`mk_inst 6 RET [Var "live"; Var "pc"] []`,`at_return`] >>
  mp_tac (Q.SPEC `T` keep_ret_reachable) >>
  simp[start_at_keep_def, context_at_keep_def, keep_callee_boundary, keep_call_pairs,
       keep_ghosts_agree_def]
QED
