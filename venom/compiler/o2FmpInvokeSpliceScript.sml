Theory o2FmpInvokeSplice
Ancestors
  fmpStageFocus o2FmpSplice o2FmpCallEntry o2FmpInvokeMatch o2FmpInvokeFrontier o2FmpLoweringHandoffDefs
  o2MiddleStretchDefs o1PassLift passSimulationDefs
  o1LowerDloadShared fmpStageRel fmpStageRunnerFacts
  fmpLowerSequenceExec fmpWfDefs o2FmpLoweringHandoffProps contextActiveInstProps
  fmpStageFmpStepsCallArgs fmpStageFmpStepsCallMatch fcgBridge fcgDefs callLayoutDefs
  frameReachableGasReplay gasCount removeUnusedGasProofs rich_list
  gasOracleReplay ptrDiscipline venomExecSemantics venomState venomInst
  venomWf venomOperandProps venomFnScheduleRunner list finite_map option
  o1PassContract o2FmpSourceSites fmpStageReclaimSound words

Theorem fmp_invoke_setup_result[local]:
  i.inst_opcode = INVOKE /\ decode_invoke i = SOME (nm,ops) /\
  lookup_function nm X.ctx_functions = SOME g /\
  eval_operands ops s = SOME args /\ setup_callee g args s = SOME cs ==>
  !k. step_inst k X i s = invoke_result i.inst_outputs s (run_blocks k X g cs)
Proof
  simp[Once step_inst_def, invoke_result_def]
QED

Theorem fmp_invoke_result_terminates[local]:
  terminates (invoke_result outs s r) ==> terminates r
Proof
  Cases_on `r` >> simp[invoke_result_def, terminates_def]
QED

Theorem fmp_runs_rel_invoke[local]:
  runs_rel R run_src run_src' /\
  (!k l. R (run_src k) (run_src' l) /\
          (terminates (invoke_result outs s (run_src k)) \/
           terminates (invoke_result outs' t (run_src' l))) ==>
     terminates (invoke_result outs s (run_src k)) /\
     terminates (invoke_result outs' t (run_src' l)) /\
     Rout (invoke_result outs s (run_src k)) (invoke_result outs' t (run_src' l))) ==>
  runs_rel Rout (\k. invoke_result outs s (run_src k))
             (\l. invoke_result outs' t (run_src' l))
Proof
  simp[runs_rel_def] >> metis_tac[fmp_invoke_result_terminates]
QED

Theorem fmp_invoke_result_return_terminates[local]:
  terminates (invoke_result outs s (IntRet ir se)) <=>
  LENGTH outs = LENGTH ir.iret_values
Proof
  simp[invoke_result_def, bind_outputs_def] >> IF_CASES_TAC >>
  simp[terminates_def]
QED

Theorem fmp_focus_invoke_result[local]:
  EVERY wf_function X.ctx_functions /\ wf_function g /\ pre_fmp_syntax_ok g /\
  run_blocks k X g cs = r /\
  fmp_stretch_res D X vr eom sm fl (f::stk) g r r' /\
  f.cf_state = s /\ f.cf_fn = fn /\ f.cf_inst = ivk /\
  f.cf_params = PG /\ f.cf_prov = G /\ f.cf_tvar = tn.t_var /\
  fmp_stretch_floor sm raw0 lo eom (f::stk) s.vs_fmp fl /\
  wf_function fn /\ ssa_form fn /\ pre_fmp_syntax_ok fn /\
  frame_reachable vr X stk PG G tn fn ivk s /\
  active_inst fn ivk s /\ ivk.inst_opcode = INVOKE /\
  active_inst fn' ivk' t /\ ivk'.inst_outputs = ivk.inst_outputs /\
  fmp_focus_rel_at infos ctx runner seed D sm fmp0 raw0 eom (fmp_frame_base raw0 stk) elo lo T
    fn fn' PG G tn (s with vs_gas_readings := t.vs_gas_readings) t fl /\
  (terminates (invoke_result ivk.inst_outputs s r) \/
   terminates (invoke_result ivk'.inst_outputs t r')) ==>
  terminates (invoke_result ivk.inst_outputs s r) /\
  terminates (invoke_result ivk'.inst_outputs t r') /\
  case (invoke_result ivk.inst_outputs s r, invoke_result ivk'.inst_outputs t r') of
    (OK s1, OK t1) =>
      ?stk1 tn1 next.
        stack_gas_variant stk stk1 /\
        active_inst fn next (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
        frame_reachable vr X stk1 PG
          (DRESTRICT G (COMPL (set ivk.inst_outputs))) tn1 fn next
          (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
        fmp_focus_rel_at infos ctx runner seed D sm fmp0 raw0 eom (fmp_frame_base raw0 stk1) elo lo F
          fn fn' PG (DRESTRICT G (COMPL (set ivk.inst_outputs)))
          tn1 (s1 with vs_inst_idx := SUC s.vs_inst_idx)
          (t1 with vs_inst_idx := SUC t.vs_inst_idx) fl /\
        fmp_stretch_floor sm raw0 lo eom (f::stk1) s1.vs_fmp fl
  | (Halt se, Halt te) => dead_result_rel D (Halt se) (Halt te)
  | (Abort ab se, Abort ab' te) =>
      ab' = ab /\ se.vs_returndata = te.vs_returndata /\
      LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
  | _ => F
Proof
  Cases_on `r` >> Cases_on `r'` >>
  PURE_REWRITE_TAC [fmp_invoke_result_return_terminates] >>
  simp[invoke_result_def, fmp_stretch_res_def, terminates_def] >>
  strip_tac >> simp[] >>
  `LENGTH ivk.inst_outputs = LENGTH i.iret_values` by metis_tac[] >>
  `?s1. bind_outputs ivk.inst_outputs i.iret_values
         (adopt_return_fmp i (merge_callee_state s v)) = SOME s1` by
    simp[bind_outputs_def] >>
  `fmp_stretch_res D X vr eom sm fl (f::stk) g (IntRet i v) (IntRet i' v')` by
    (simp[fmp_stretch_res_def] >> metis_tac[]) >>
  drule_all fmp_splice_return_focus >> strip_tac >>
  gvs[] >> metis_tac[fmp_stack_gas_variant_base]
QED

Theorem fmp_stretch_res_stack_variant[local]:
  stack_gas_variant stk stk' ==>
  (fmp_stretch_res D X vr eom sm fl stk g r r' <=>
   fmp_stretch_res D X vr eom sm fl stk' g r r')
Proof
  strip_tac >> drule fmp_stack_gas_variant_equiv >> strip_tac >>
  Cases_on `r` >> Cases_on `r'` >> simp[fmp_stretch_res_def]
QED

Theorem fmp_return_gas_prefix[local]:
  DROP n (p ++ rs) = DROP c rs ==>
  ?pre. gas_prefix n (p ++ rs) = p ++ pre /\
    (DROP c rs <> [] ==> pre = gas_prefix c rs) /\
    (DROP c rs = [] ==> ?m. pre = rs ++ REPLICATE m 0w)
Proof
  strip_tac >>
  `LENGTH p <= n` by
    (qpat_assum `DROP _ _ = _` (mp_tac o Q.AP_TERM `LENGTH`) >>
     simp[LENGTH_DROP] >> decide_tac) >>
  qabbrev_tac `a = n - LENGTH p` >>
  `n = LENGTH p + a` by (simp[Abbr `a`] >> decide_tac) >>
  qpat_x_assum `n = _` SUBST_ALL_TAC >>
  qexists_tac `gas_prefix a rs` >>
  conj_tac >-
    (rewrite_tac[gas_prefix_add] >>
     simp[gas_prefix_def, TAKE_APPEND, DROP_APPEND, arithmeticTheory.SUB_EQ_0]) >>
  fs[DROP_APPEND, DROP_LENGTH_TOO_LONG, arithmeticTheory.ADD_SUB2] >>
  conj_tac
  >- (strip_tac >> `a = c` suffices_by simp[] >>
      qpat_assum `DROP a rs = DROP c rs` (mp_tac o Q.AP_TERM `LENGTH`) >>
      fs[LENGTH_DROP, DROP_EQ_NIL] >> decide_tac) >>
  strip_tac >>
  `LENGTH rs <= a` by metis_tac[DROP_EQ_NIL] >>
  qabbrev_tac `m = a - LENGTH rs` >>
  `a = LENGTH rs + m` by (simp[Abbr `m`] >> decide_tac) >>
  qpat_x_assum `a = _` SUBST_ALL_TAC >>
  qexists_tac `m` >>
  rewrite_tac[gas_prefix_add] >>
  simp[gas_prefix_def, TAKE_APPEND, TAKE_LENGTH_ID_rwt, arithmeticTheory.SUB_EQ_0]
QED

Theorem fmp_invoke_replay[local]:
  step_inst k X ivk (s with vs_gas_readings := rs) = OK s1 /\
  s1.vs_gas_readings = t1.vs_gas_readings /\
  stack_gas_variant stk stk1 /\
  frame_reachable (fmp_src_root vs' fmp (p ++ rs)) X stk1 PG G tn fn next
    (s1 with vs_inst_idx := SUC s.vs_inst_idx) ==>
  ?pre.
    (s1.vs_gas_readings <> [] ==>
     !k' s1'. step_inst k' X ivk (s with vs_gas_readings := rs) = OK s1' ==>
       pre = gas_prefix
         (gas_count_step k' X ivk (s with vs_gas_readings := rs)) rs) /\
    (s1.vs_gas_readings = [] ==>
     t1.vs_gas_readings = [] /\ ?m. pre = rs ++ REPLICATE m 0w) /\
    !zs. ?stk_zs. stack_gas_variant stk stk_zs /\
      frame_reachable (fmp_src_root vs' fmp (p ++ pre ++ zs)) X stk_zs PG G
        tn fn next
        (s1 with <|vs_inst_idx := SUC s.vs_inst_idx; vs_gas_readings := zs|>)
Proof
  strip_tac >>
  `?n. s1.vs_gas_readings = DROP n (p ++ rs) /\
    !ys. gas_prefix n ys = gas_prefix n (p ++ rs) ==>
      ?stk_y. stack_gas_variant stk1 stk_y /\
        frame_reachable (fmp_src_root vs' fmp ys) X stk_y PG G tn fn next
          (s1 with <|vs_inst_idx := SUC s.vs_inst_idx; vs_gas_readings := DROP n ys|>)` by
    (drule frame_reachable_gas_replay >>
     simp[fmp_src_root_def, stack_gas_variant_def]) >>
  qabbrev_tac `c = gas_count_step k X ivk (s with vs_gas_readings := rs)` >>
  `s1.vs_gas_readings = DROP c rs` by
    (mp_tac (Q.SPECL [`k`, `X`, `ivk`, `s with vs_gas_readings := rs`]
      (CONJUNCT1 gas_count_suffix)) >> simp[gas_count_suffix_def, Abbr `c`]) >>
  `DROP n (p ++ rs) = DROP c rs` by metis_tac[] >>
  drule fmp_return_gas_prefix >> strip_tac >>
  qexists_tac `pre` >> rpt conj_tac
  >- (strip_tac >> rpt gen_tac >> strip_tac >>
      `gas_count_step k' X ivk (s with vs_gas_readings := rs) = c` by
        (unabbrev_all_tac >> Cases_on `k <= k'` >>
         metis_tac[CONJUNCT1 gas_count_fuel_mono, arithmeticTheory.NOT_LESS_EQUAL,
                   arithmeticTheory.LESS_IMP_LESS_OR_EQ, exec_result_distinct]) >>
      metis_tac[])
  >- metis_tac[] >>
  qx_gen_tac `zs` >>
  qpat_assum `!ys. gas_prefix n ys = _ ==> _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [remove_unused_gas_prefix_append] o
     Q.SPEC `gas_prefix n (p ++ rs) ++ zs`) >>
  qexists_tac `stk_y` >>
  fs[] >> metis_tac[fmp_stack_gas_variant_equiv]
QED

Theorem fmp_stretch_invoke_splice_sites:
  lookup_function fn.fn_name X.ctx_functions = SOME fn /\
  lookup_function fn.fn_name X'.ctx_functions = SOME fn' /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp fn out /\
  out.fpo_function = fn' /\ fmp_lowering_view X' fn observed /\
  fmp_stretch_callees X X' vs' fmp eom fn /\
  active_inst fn ivk s /\ active_inst fn' ivk' t /\
  ivk.inst_opcode = INVOKE /\
  decode_invoke ivk = SOME (nm,ops) /\
  X.ctx_entry <> SOME nm /\ ~s.vs_halted /\
  eval_operands ops s = SOME args /\
  f = <| cf_fn := fn; cf_inst := ivk; cf_state := s; cf_params := PG;
         cf_prov := G; cf_tvar := tn.t_var |> /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  fmp_stretch_floor sm raw0 lo eom (f::stk) s.vs_fmp fl /\
  (!seed. fl = SOME seed ==> fmp0 <= seed) /\
  (~fn_is_context_entry X fn ==>
     ?h rest. stk = h::rest /\
       fmp_frontier_rel (case fl of NONE => fmp0 | SOME seed => seed)
         raw0 elo h.cf_state.vs_fmp /\
       (fmp_sig_flag (\sig. sig.fms_has_fmp_param) fn' ==> fl <> NONE)) /\
  (fn_is_context_entry X fn ==>
     stk = [] /\
     case fl of
       NONE =>
         fmp_stage_entry_phase infos observed.cu_context fn s.vs_current_bb s.vs_inst_idx <>
           FmpAfterUse
     | SOME n =>
         n = seed /\
         fmp_stage_entry_phase infos observed.cu_context fn s.vs_current_bb s.vs_inst_idx =
           FmpAfterUse /\
         fmp_entry_floor_witness infos observed.cu_context runner fn fn' fmp0
           s.vs_current_bb seed) /\
  (!zs. ?stk_zs. stack_gas_variant stk stk_zs /\
     frame_reachable (fmp_src_root vs' fmp (p ++ zs)) X stk_zs PG G tn
       fn ivk (s with vs_gas_readings := zs)) ==>
  ?rs. (t.vs_gas_readings = [] ==> rs = []) /\
    !D. fmp_stretch_root D X X' vs' fmp eom /\
        fmp_focus_rel_at infos observed.cu_context runner seed D sm fmp0 raw0 eom (fmp_frame_base raw0 stk) elo lo T
          fn fn' PG G tn
          (s with vs_gas_readings := t.vs_gas_readings) t fl ==>
      runs_rel
        (\r r'. case (r,r') of
          (OK s1, OK t1) =>
            ?stk1 tn1 next.
              stack_gas_variant stk stk1 /\
              active_inst fn next (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
              frame_reachable (fmp_src_root vs' fmp (p ++ rs)) X stk1 PG
                (DRESTRICT G (COMPL (set ivk.inst_outputs))) tn1 fn next
                (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
              fmp_focus_rel_at infos observed.cu_context runner seed D sm fmp0 raw0 eom (fmp_frame_base raw0 stk1) elo lo F
                fn fn' PG (DRESTRICT G (COMPL (set ivk.inst_outputs)))
                tn1 (s1 with vs_inst_idx := SUC s.vs_inst_idx)
                (t1 with vs_inst_idx := SUC t.vs_inst_idx) fl /\
              fmp_stretch_floor sm raw0 lo eom (f::stk1) s1.vs_fmp fl /\
              (source_frame_sites raw0 stk PG G fn s ==>
               source_frame_sites raw0 stk PG (DRESTRICT G (COMPL (set ivk.inst_outputs)))
                 fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)) /\
              (?pre.
                (s1.vs_gas_readings <> [] ==>
                 !k s1'. step_inst k X ivk (s with vs_gas_readings := rs) = OK s1' ==>
                   pre = gas_prefix
                     (gas_count_step k X ivk (s with vs_gas_readings := rs)) rs) /\
                (s1.vs_gas_readings = [] ==>
                 t1.vs_gas_readings = [] /\ ?m. pre = rs ++ REPLICATE m 0w) /\
                !zs. ?stk_zs. stack_gas_variant stk stk_zs /\
                  frame_reachable (fmp_src_root vs' fmp (p ++ pre ++ zs)) X stk_zs PG
                    (DRESTRICT G (COMPL (set ivk.inst_outputs))) tn1 fn next
                    (s1 with <|vs_inst_idx := SUC s.vs_inst_idx; vs_gas_readings := zs|>))
        | (Halt se, Halt te) => dead_result_rel D r r'
        | (Abort ab se, Abort ab' te) =>
            ab' = ab /\ se.vs_returndata = te.vs_returndata /\
            LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
        | _ => F)
        (\k. step_inst k X ivk (s with vs_gas_readings := rs))
        (\k. step_inst k X' ivk' t)
Proof
  strip_tac >>
  qpat_x_assum `fmp0 = _` SUBST_ALL_TAC >>
  qpat_x_assum `raw0 = _` SUBST_ALL_TAC >>
  reverse (Cases_on `?D. fmp_stretch_root D X X' vs' fmp eom /\
    fmp_focus_rel_at infos observed.cu_context runner seed D sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom
      (fmp_frame_base (w2n fmp) stk) elo lo T fn fn' PG G tn
      (s with vs_gas_readings := t.vs_gas_readings) t fl`)
  >- (qexists_tac `[]` >> metis_tac[]) >>
  qpat_x_assum `?D. _` strip_assume_tac >>
  qpat_assum `!zs. ?stk_zs. stack_gas_variant stk stk_zs /\ _`
    (qspec_then `s.vs_gas_readings` strip_assume_tac) >>
  fs[] >>
  drule_all fmp_stretch_source_call_facts >> strip_tac >>
  `fmp_frame_rel_at infos observed.cu_context runner seed sm
    (w2n vs'.vs_initial_fmp) (w2n fmp) (fmp_frame_base (w2n fmp) stk)
    elo lo T fn fn' PG G tn.t_var s t` by
    fs[fmp_focus_rel_at_def,
       SRULE [] (Q.INST [`gt` |-> `t.vs_gas_readings`] fmp_frame_rel_at_readings)] >>
  `fmp_frame_rel sm (w2n vs'.vs_initial_fmp) (w2n fmp) (fmp_frame_base (w2n fmp) stk)
     elo lo T fn fn' PG G tn.t_var s t /\
   fmp_stage_lowered infos observed.cu_context runner fn fn'` by
    (conj_tac >- metis_tac[fmp_frame_rel_at_iff] >> fs[fmp_frame_rel_at_def]) >>
  drule_all fmp_focus_call_match >>
  disch_then (qx_choosel_then [`g'`, `sig`, `extra`]
    (map_every assume_tac o CONJUNCTS)) >>
  drule_all fmp_focus_invoke_arguments >> strip_tac >>
  `observed.cu_context.ctx_entry = X.ctx_entry` by
    fs[fmp_lowering_view_def, fmp_stretch_root_def] >>
  `fn_inst_ids_distinct fn'` by
    metis_tac[fmp_frame_call_lowered_ids] >>
  `ALL_DISTINCT (fn_labels fn')` by
    metis_tac[fmp_stage_lowered_shape, wf_function_def] >>
  drule_all call_frame_witness >>
  disch_then (qx_choosel_then [`fi`, `fc`, `fr`] (assume_tac o el 2 o CONJUNCTS)) >>
  `sig.fms_has_fmp_param ==> ?v. decode_invoke ivk' = SOME (nm,ops ++ [Var v])` by
    metis_tac[] >>
  qabbrev_tac `floor = case fl of NONE => w2n vs'.vs_initial_fmp | SOME seed => seed` >>
  `fmp_sites_ok sm floor (w2n fmp) lo s.vs_fmp` by
    (Cases_on `fl` >> fs[Abbr `floor`, fmp_stretch_floor_def] >>
     simp[fmp_sites_ok_def, FLOOKUP_EMPTY]) >>
  `w2n vs'.vs_initial_fmp <= w2n fmp` by
    fs[fmp_stretch_root_def, fmp_variant_room_def] >>
  `?cut. fmp_frontier_rel floor (w2n fmp) cut s.vs_fmp /\
         fmp_sites_ok sm floor (w2n fmp) cut s.vs_fmp /\
         (sig.fms_has_fmp_param ==> cut = lo /\ fl <> NONE)` by
    (Cases_on `fn_is_context_entry X fn`
     >- (qpat_x_assum `fn_is_context_entry X fn ==> _` (drule_then strip_assume_tac) >>
         `fn_is_context_entry observed.cu_context fn` by fs[fn_is_context_entry_def] >>
         fs[fmp_frame_base_def] >>
         mp_tac (Q.INST [`ctx` |-> `observed.cu_context`, `fmp0` |-> `w2n vs'.vs_initial_fmp`,
           `inst` |-> `ivk`, `inst'` |-> `ivk'`,
           `has_runner` |-> `sig.fms_has_fmp_param`, `tv` |-> `tn.t_var`,
           `raw0` |-> `w2n (fmp:bytes32)`] fmp_entry_invoke_cut) >>
         Cases_on `fl` >> fs[Abbr `floor`, fmp_stretch_floor_def] >>
         simp[fmp_sites_ok_def, FLOOKUP_EMPTY]) >>
     qpat_x_assum `~fn_is_context_entry X fn ==> _` (drule_then strip_assume_tac) >>
     `~fn_is_context_entry observed.cu_context fn` by fs[fn_is_context_entry_def] >>
     fs[fmp_frame_base_def] >>
     mp_tac (Q.INST [`obs_infos` |-> `infos`, `obs_ctx` |-> `observed.cu_context`,
       `obs_runner` |-> `runner`, `fmp0` |-> `w2n vs'.vs_initial_fmp`,
       `raw0` |-> `w2n (fmp:bytes32)`, `entry_raw` |-> `h.cf_state.vs_fmp`,
       `tv` |-> `tn.t_var`, `inst` |-> `ivk`, `inst'` |-> `ivk'`,
       `has_runner` |-> `sig.fms_has_fmp_param`, `fn'` |-> `fn'`]
       fmp_internal_invoke_cut) >>
     Cases_on `fl` >> fs[Abbr `floor`]) >>
  `fmp_stretch_floor sm (w2n fmp) cut eom (f::stk) s.vs_fmp fl` by
    (Cases_on `fl` >> fs[Abbr `floor`, fmp_stretch_floor_def, fmp_frontier_rel_def]) >>
  `?argv. eval_operands extra t = SOME argv /\
      (fmp_sig_flag (\sig. sig.fms_has_fmp_param) g' ==>
        argv = [n2w cut] /\ fl <> NONE)` by
    (qpat_x_assum `_ \/ _` strip_assume_tac >>
     gvs[fmp_sig_flag_def, eval_operands_def, eval_operand_def]) >>
  `eval_operands (ops ++ extra) t = SOME (ys ++ argv)` by
    simp[eval_operands_append] >>
  `MEM nm (fn_invoke_targets fn)` by
    (fs[fn_invoke_targets_def, fcg_scan_function_def, mem_get_invoke_targets,
        decode_invoke_def, AllCaseEqs()] >>
     metis_tac[active_inst_mem_fn_insts]) >>
  drule_all fmp_lowering_view_callee_blocks >> strip_tac >>
  `?cs ct. setup_callee g args s = SOME cs /\
           setup_callee g' (ys ++ argv) t = SOME ct` by
    fs[setup_callee_def, wf_function_def, fn_has_entry_def, NULL_EQ] >>
  `~fn_is_context_entry X g` by
    metis_tac[fn_is_context_entry_def, fmpAnalysisPropsTheory.lookup_function_name] >>
  `LENGTH args = LENGTH (fn_user_param_insts g)` by simp[] >>
  mp_tac (Q.INST [`gs` |-> `p ++ s.vs_gas_readings`, `zs` |-> `argv`,
    `ctx` |-> `observed.cu_context`,
    `fmp0` |-> `w2n vs'.vs_initial_fmp`, `raw0` |-> `w2n fmp`,
    `eb` |-> `fmp_frame_base (w2n fmp) stk`] fmp_call_stretch_entry) >>
  impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
  qpat_assum `fmp_callee_summary _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_callee_summary_def, fmp_stretch_fn_rel_def]) >>
  qpat_x_assum `!gs sm lo stk PG G tn p fl ei s t. _`
    (qspecl_then [`p ++ s.vs_gas_readings`, `sm`, `cut`,
      `f::stk`, `MAP (op_prov G) ops`, `FEMPTY`, `tn with t_var := FEMPTY`,
      `p`, `fl`, `ei`, `cs`, `ct`] strip_assume_tac) >>
  qexists_tac `rs` >>
  `ct.vs_gas_readings = t.vs_gas_readings` by metis_tac[gas_setup_callee_readings] >>
  simp[] >>
  qx_gen_tac `D1` >> strip_tac >>
  `fmp_stretch_entry D1 X (fmp_src_root vs' fmp (p ++ s.vs_gas_readings))
     vs' fmp eom sm cut (f::stk) (MAP (op_prov G) ops) FEMPTY
     (tn with t_var := FEMPTY) p fl g g' ei cs ct` by metis_tac[] >>
  qpat_x_assum `!D. _ ==> runs_rel _ _ _`
    (qspec_then `D1` mp_tac) >> simp[] >> strip_tac >>
  qabbrev_tac `src = s with vs_gas_readings := rs` >>
  `setup_callee g args src = SOME (cs with vs_gas_readings := rs) /\
    eval_operands ops src = SOME args` by simp[Abbr `src`, gas_setup_callee] >>
  qpat_assum `ivk.inst_opcode = INVOKE` (fn th =>
    drule_all_then strip_assume_tac (MATCH_MP
      (REWRITE_RULE [GSYM AND_IMP_INTRO] fmp_invoke_setup_result) th)) >>
  qpat_assum `ivk'.inst_opcode = INVOKE` (fn th =>
    drule_all_then strip_assume_tac (MATCH_MP
      (REWRITE_RULE [GSYM AND_IMP_INTRO] fmp_invoke_setup_result) th)) >>
  asm_rewrite_tac[] >>
  irule (BETA_RULE (Q.INST [
    `run_src` |-> `\k. run_blocks k X g (cs with vs_gas_readings := rs)`,
    `run_src'` |-> `\k. run_blocks k X' g' ct`] fmp_runs_rel_invoke)) >>
  goal_assum (drule_at Any) >>
  map_every qx_gen_tac [`ks`, `kt`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!zs. ?stk_zs. stack_gas_variant stk stk_zs /\ _`
    (qspec_then `rs` strip_assume_tac) >>
  rename1 `frame_reachable _ X skrr PG G tn fn ivk (s with vs_gas_readings := rs)` >>
  qabbrev_tac `src_frame = f with cf_state := src` >>
  `stack_gas_variant (f::stk) (src_frame::skrr)` by
    fs[Abbr `src_frame`, Abbr `src`, stack_gas_variant_def] >>
  qabbrev_tac `vr = fmp_src_root vs' fmp (p ++ rs)` >>
  qabbrev_tac `source_res = run_blocks ks X g (cs with vs_gas_readings := rs)` >>
  qabbrev_tac `target_res = run_blocks kt X' g' ct` >>
  `fmp_stretch_res D1 X vr eom sm fl (src_frame::skrr) g source_res target_res` by
    metis_tac[fmp_stretch_res_stack_variant] >>
  `fmp_frame_base (w2n fmp) skrr = fmp_frame_base (w2n fmp) stk` by
    metis_tac[fmp_stack_gas_variant_base] >>
  `fmp_stretch_floor sm (w2n fmp) lo eom (src_frame::skrr) src.vs_fmp fl` by
    (`src.vs_fmp = s.vs_fmp` by simp[Abbr `src`] >>
     metis_tac[fmp_stack_gas_variant_floor]) >>
  `fmp_focus_rel_at infos observed.cu_context runner seed D1 sm (w2n vs'.vs_initial_fmp) (w2n fmp) eom
    (fmp_frame_base (w2n fmp) skrr) elo lo T fn fn' PG G tn
    (src with vs_gas_readings := t.vs_gas_readings) t fl` by
    simp[Abbr `src`] >>
  drule fmp_stretch_root_wf >> strip_tac >>
  `active_inst fn ivk src` by simp[Abbr `src`, contextCodegenRelTheory.active_inst_def] >>
  `frame_reachable vr X skrr PG G tn fn ivk src` by fs[Abbr `src`] >>
  `src_frame.cf_state = src /\ src_frame.cf_fn = fn /\ src_frame.cf_inst = ivk /\
    src_frame.cf_params = PG /\ src_frame.cf_prov = G /\ src_frame.cf_tvar = tn.t_var` by
    simp[Abbr `src_frame`] >>
  `run_blocks ks X g (cs with vs_gas_readings := rs) = source_res` by
    simp[Abbr `source_res`] >>
  mp_tac (Q.INST [`k` |-> `ks`, `f` |-> `src_frame`, `stk` |-> `skrr`,
    `r` |-> `source_res`, `r'` |-> `target_res`, `s` |-> `src`, `D` |-> `D1`,
    `ctx` |-> `observed.cu_context`,
    `cs` |-> `cs with vs_gas_readings := rs`,
    `fmp0` |-> `w2n vs'.vs_initial_fmp`, `raw0` |-> `w2n (fmp:bytes32)`]
    fmp_focus_invoke_result) >>
  impl_tac >- fs[] >>
  simp[] >>
  Cases_on `invoke_result ivk.inst_outputs src source_res` >>
  Cases_on `invoke_result ivk.inst_outputs t target_res` >>
  simp[Abbr `src`] >> rpt strip_tac >>
  qexistsl_tac [`stk1`, `tn1`, `next`] >> simp[] >>
  conj_tac >- metis_tac[fmp_stack_gas_variant_equiv] >>
  conj_tac >-
    (`stack_gas_variant (f::stk1) (src_frame::stk1)` by
       simp[Abbr `src_frame`, stack_gas_variant_def,
            REWRITE_RULE [stack_gas_variant_def] fmp_stack_gas_variant_refl] >>
     metis_tac[fmp_stack_gas_variant_floor]) >>
  conj_tac
  >- (strip_tac >>
      `MEM fn X.ctx_functions` by metis_tac[lookup_function_MEM] >>
      `source_frame_sites (w2n fmp) stk PG G fn (s with vs_gas_readings := rs)` by simp[] >>
      `active_inst fn ivk (s with vs_gas_readings := rs)` by
        simp[contextCodegenRelTheory.active_inst_def] >>
      drule_all fmp_stretch_invoke_result_sites >> simp[]) >>
  rename1 `invoke_result ivk.inst_outputs (s with vs_gas_readings := rs) source_res = OK s1` >>
  rename1 `invoke_result ivk.inst_outputs t target_res = OK t1` >>
  `step_inst ks X ivk (s with vs_gas_readings := rs) = OK s1` by
    (qpat_assum `!k. step_inst k X ivk (s with vs_gas_readings := rs) = _`
       (qspec_then `ks` mp_tac) >> simp[]) >>
  `s1.vs_gas_readings = t1.vs_gas_readings` by
    fs[fmp_focus_rel_at_def, ld_shared_agree_def] >>
  mp_tac (Q.INST [`k` |-> `ks`, `tn` |-> `tn1`,
    `G` |-> `DRESTRICT G (COMPL (set ivk.inst_outputs))`] fmp_invoke_replay) >>
  impl_tac >- (fs[Abbr `vr`] >> metis_tac[fmp_stack_gas_variant_equiv]) >>
  simp[]
QED


Theorem fmp_runs_rel_project[local]:
  runs_rel R f g /\ (!r r'. R r r' ==> R' r r') ==> runs_rel R' f g
Proof
  simp[runs_rel_def] >> metis_tac[]
QED

Theorem fmp_stretch_invoke_splice:
  lookup_function fn.fn_name X.ctx_functions = SOME fn /\
  lookup_function fn.fn_name X'.ctx_functions = SOME fn' /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp fn out /\
  out.fpo_function = fn' /\ fmp_lowering_view X' fn observed /\
  fmp_stretch_callees X X' vs' fmp eom fn /\
  active_inst fn ivk s /\ active_inst fn' ivk' t /\
  ivk.inst_opcode = INVOKE /\
  decode_invoke ivk = SOME (nm,ops) /\
  X.ctx_entry <> SOME nm /\ ~s.vs_halted /\
  eval_operands ops s = SOME args /\
  f = <| cf_fn := fn; cf_inst := ivk; cf_state := s; cf_params := PG;
         cf_prov := G; cf_tvar := tn.t_var |> /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  fmp_stretch_floor sm raw0 lo eom (f::stk) s.vs_fmp fl /\
  (!seed. fl = SOME seed ==> fmp0 <= seed) /\
  (~fn_is_context_entry X fn ==>
     ?h rest. stk = h::rest /\
       fmp_frontier_rel (case fl of NONE => fmp0 | SOME seed => seed)
         raw0 elo h.cf_state.vs_fmp /\
       (fmp_sig_flag (\sig. sig.fms_has_fmp_param) fn' ==> fl <> NONE)) /\
  (fn_is_context_entry X fn ==>
     stk = [] /\
     case fl of
       NONE =>
         fmp_stage_entry_phase infos observed.cu_context fn s.vs_current_bb s.vs_inst_idx <>
           FmpAfterUse
     | SOME n =>
         n = seed /\
         fmp_stage_entry_phase infos observed.cu_context fn s.vs_current_bb s.vs_inst_idx =
           FmpAfterUse /\
         fmp_entry_floor_witness infos observed.cu_context runner fn fn' fmp0
           s.vs_current_bb seed) /\
  (!zs. ?stk_zs. stack_gas_variant stk stk_zs /\
     frame_reachable (fmp_src_root vs' fmp (p ++ zs)) X stk_zs PG G tn
       fn ivk (s with vs_gas_readings := zs)) ==>
  ?rs. (t.vs_gas_readings = [] ==> rs = []) /\
    !D. fmp_stretch_root D X X' vs' fmp eom /\
        fmp_focus_rel_at infos observed.cu_context runner seed D sm fmp0 raw0 eom (fmp_frame_base raw0 stk) elo lo T
          fn fn' PG G tn
          (s with vs_gas_readings := t.vs_gas_readings) t fl ==>
      runs_rel
        (\r r'. case (r,r') of
          (OK s1, OK t1) =>
            ?stk1 tn1 next.
              stack_gas_variant stk stk1 /\
              active_inst fn next (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
              frame_reachable (fmp_src_root vs' fmp (p ++ rs)) X stk1 PG
                (DRESTRICT G (COMPL (set ivk.inst_outputs))) tn1 fn next
                (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
              fmp_focus_rel_at infos observed.cu_context runner seed D sm fmp0 raw0 eom (fmp_frame_base raw0 stk1) elo lo F
                fn fn' PG (DRESTRICT G (COMPL (set ivk.inst_outputs)))
                tn1 (s1 with vs_inst_idx := SUC s.vs_inst_idx)
                (t1 with vs_inst_idx := SUC t.vs_inst_idx) fl /\
              fmp_stretch_floor sm raw0 lo eom (f::stk1) s1.vs_fmp fl /\
              (?pre.
                (s1.vs_gas_readings <> [] ==>
                 !k s1'. step_inst k X ivk (s with vs_gas_readings := rs) = OK s1' ==>
                   pre = gas_prefix
                     (gas_count_step k X ivk (s with vs_gas_readings := rs)) rs) /\
                (s1.vs_gas_readings = [] ==>
                 t1.vs_gas_readings = [] /\ ?m. pre = rs ++ REPLICATE m 0w) /\
                !zs. ?stk_zs. stack_gas_variant stk stk_zs /\
                  frame_reachable (fmp_src_root vs' fmp (p ++ pre ++ zs)) X stk_zs PG
                    (DRESTRICT G (COMPL (set ivk.inst_outputs))) tn1 fn next
                    (s1 with <|vs_inst_idx := SUC s.vs_inst_idx; vs_gas_readings := zs|>))
        | (Halt se, Halt te) => dead_result_rel D r r'
        | (Abort ab se, Abort ab' te) =>
            ab' = ab /\ se.vs_returndata = te.vs_returndata /\
            LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
        | _ => F)
        (\k. step_inst k X ivk (s with vs_gas_readings := rs))
        (\k. step_inst k X' ivk' t)
Proof
  strip_tac >>
  drule_all fmp_stretch_invoke_splice_sites >> strip_tac >>
  qexists_tac `rs` >> simp[] >>
  qx_gen_tac `D1` >> strip_tac >>
  irule fmp_runs_rel_project >>
  qpat_assum `!D. _ ==> runs_rel _ _ _` (qspec_then `D1` mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (irule_at Any) >>
  Cases >> Cases >> simp[] >> metis_tac[]
QED
