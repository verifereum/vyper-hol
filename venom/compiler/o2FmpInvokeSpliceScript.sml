Theory o2FmpInvokeSplice
Ancestors
  o2RunStackEvents midRu45Invoke midRu45Scope midRu45Padding gasEventPadding gasEvents gasEventsFuel
  ctxLookupAgree ctxLookupAgreeHelpers o1LowerDloadStackFunctions stateEquiv contextCodegenRel dftGasToListReachBoundary
  fmpStageFocus o2FmpSplice o2FmpCallEntry o2FmpInvokeMatch o2FmpInvokeFrontier o2FmpLoweringHandoffDefs
  o2MiddleStretchDefs o1PassLift passSimulationDefs frameContinuationReplay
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

Theorem fmp_callee_event_scope[local]:
  callee_first names X.ctx_functions /\ MEM fn X.ctx_functions /\
  MEM nm (fn_invoke_targets fn) /\
  lookup_function nm X.ctx_functions = SOME g ==>
  EVERY (\e. FST e <> fn.fn_name) (gas_events_blocks fuel X g cs)
Proof
  strip_tac >>
  `g.fn_name = nm` by metis_tac[lookup_function_selected_name] >>
  `list_precedes nm fn.fn_name names` by metis_tac[callee_first_def] >>
  `!h. list_precedes h fn.fn_name names ==>
    !f. lookup_function h X.ctx_functions = SOME f ==>
    fn_calls_within (\n. list_precedes n fn.fn_name names) f` by
    (rpt strip_tac >>
     `MEM f X.ctx_functions /\ f.fn_name = h` by
       metis_tac[lookup_function_MEM, lookup_function_selected_name] >>
     simp[fn_calls_within_def, EVERY_MEM, inst_calls_within_def] >>
     rpt strip_tac >>
     rename1 `decode_invoke j = SOME (callee,operands)` >>
     `MEM callee (fn_invoke_targets f)` by metis_tac[fmp_invoke_targets_member] >>
     metis_tac[callee_first_def, ld_list_precedes_trans]) >>
  `ctx_agree (\n. list_precedes n fn.fn_name names) X X` by
    (simp[ctx_agree_def] >> metis_tac[]) >>
  mp_tac (Q.SPECL [`fuel`, `X`, `g`, `cs`,
     `\n. list_precedes n fn.fn_name names`] (CONJUNCT2 (CONJUNCT2 gas_events_closed_scope))) >>
  impl_tac >- metis_tac[] >>
  simp[EVERY_MEM] >> metis_tac[ld_list_precedes_irrefl]
QED

Theorem fmp_pad_del_scope[local]:
  !es S T. EVERY (\e. FST e <> nm) es ==>
    (gas_event_pad (\e. FST e <> nm /\ Del e) es S T <=>
     gas_event_pad Del es S T)
Proof
  Induct >> simp[gas_event_pad_def] >> rpt strip_tac >>
  Cases_on `Del h` >> simp[gas_event_pad_def]
QED

Theorem fmp_pad_target_prefix[local]:
  !es S T T'. gas_prefix (LENGTH (FILTER (\e. ~del e) es)) T =
               gas_prefix (LENGTH (FILTER (\e. ~del e) es)) T' ==>
    (gas_event_pad del es S T <=> gas_event_pad del es S T')
Proof
  Induct >> simp[gas_event_pad_def] >>
  map_every qx_gen_tac [`h`, `src`, `tgt`, `tgt'`] >>
  Cases_on `del h` >> simp[gas_event_pad_def] >>
  Cases_on `tgt` >> Cases_on `tgt'` >>
  simp[gas_prefix_suc, SIMP_RULE (srw_ss()) [] (Q.INST [`n` |-> `0`] gas_prefix_suc)] >>
  metis_tac[]
QED

Theorem fmp_callee_temp_readings[local]:
  fmp_stretch_fn_rel del X X' vs' fmp eom g g' /\
  fmp_stretch_root D X X' vs' fmp eom gs /\
  fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
    sm lo stk PG G tn p fl g g' ei cs ct /\
  (!fuel. gas_event_pad del (gas_events_blocks fuel X g cs)
           cs.vs_gas_readings ct.vs_gas_readings) ==>
  ?ts. runs_rel
    (fmp_stretch_res D X (fmp_src_root vs' fmp (p ++ cs.vs_gas_readings))
       eom sm fl stk g)
    (\fuel. run_blocks fuel X g cs)
    (\fuel. run_blocks fuel X' g' (ct with vs_gas_readings := ts)) /\
  (!fuel fuel'.
     ((?ir u. run_blocks fuel X g cs = IntRet ir u) \/
      (?u. run_blocks fuel X g cs = Halt u)) /\
     ((?ir u. run_blocks fuel' X' g' (ct with vs_gas_readings := ts) = IntRet ir u) \/
      (?u. run_blocks fuel' X' g' (ct with vs_gas_readings := ts) = Halt u)) ==>
     gas_events_blocks fuel' X' g' (ct with vs_gas_readings := ts) =
       FILTER (\e. ~del e) (gas_events_blocks fuel X g cs)) /\
  (!fuel. ?fuel' extra.
    gas_events_blocks fuel' X' g' (ct with vs_gas_readings := ts) =
      FILTER (\e. ~del e) (gas_events_blocks fuel X g cs) ++ extra) /\
  (!fuel. gas_prefix (LENGTH (gas_events_blocks fuel X' g' (ct with vs_gas_readings := ts)))
                  ct.vs_gas_readings =
          gas_prefix (LENGTH (gas_events_blocks fuel X' g' (ct with vs_gas_readings := ts))) ts)
Proof
  strip_tac >>
  qabbrev_tac `normal = \r. (?ir u. r = IntRet ir u) \/ (?u. r = Halt u)` >>
  Cases_on `?fuel. normal (run_blocks fuel X g cs)`
  >- (pop_assum (qx_choose_then `k0` assume_tac) >>
      qabbrev_tac `es = gas_events_blocks k0 X g cs` >>
      qabbrev_tac `m = LENGTH (FILTER (\e. ~del e) es)` >>
      qabbrev_tac `ts = gas_prefix m ct.vs_gas_readings ++ DROP (LENGTH es) cs.vs_gas_readings` >>
      `gas_prefix m ts = gas_prefix m ct.vs_gas_readings /\
       DROP m ts = DROP (LENGTH es) cs.vs_gas_readings` by
        simp[Abbr `ts`, remove_unused_gas_prefix_append] >>
      `!fuel. isPREFIX (gas_events_blocks fuel X g cs) es /\
          (normal (run_blocks fuel X g cs) ==> gas_events_blocks fuel X g cs = es)` by
        (gen_tac >> Cases_on `fuel <= k0`
         >- (mp_tac (Q.SPECL [`fuel`,`X`,`g`,`cs`,`k0`] (CONJUNCT2 (CONJUNCT2 gas_events_fuel_extension))) >>
             simp[Abbr `es`, IS_PREFIX_APPEND, Abbr `normal`] >>
             Cases_on `run_blocks fuel X g cs` >> simp[] >> metis_tac[]) >>
         `k0 <= fuel` by decide_tac >>
         mp_tac (Q.SPECL [`k0`,`X`,`g`,`cs`,`fuel`] (CONJUNCT2 (CONJUNCT2 gas_events_fuel_extension))) >>
         Cases_on `run_blocks k0 X g cs` >> fs[Abbr `es`, Abbr `normal`, IS_PREFIX_APPEND]) >>
      `!fuel. gas_event_pad del (gas_events_blocks fuel X g cs) cs.vs_gas_readings ts` by
        (gen_tac >>
         `LENGTH (FILTER (\e. ~del e) (gas_events_blocks fuel X g cs)) <= m` by
           (qpat_assum `!fuel. isPREFIX _ _ /\ _` (qspec_then `fuel` strip_assume_tac) >>
            fs[IS_PREFIX_APPEND] >> simp[Abbr `m`, FILTER_APPEND]) >>
         `gas_prefix (LENGTH (FILTER (\e. ~del e) (gas_events_blocks fuel X g cs))) ts =
          gas_prefix (LENGTH (FILTER (\e. ~del e) (gas_events_blocks fuel X g cs))) ct.vs_gas_readings` by
           metis_tac[remove_unused_gas_prefix_agree_mono] >>
         metis_tac[fmp_pad_target_prefix]) >>
      `fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
         sm lo stk PG G tn p fl g g' ei cs (ct with vs_gas_readings := ts)` by
        (fs[fmp_stretch_entry_def, fn_entry_state_def, ld_shared_agree_def] >> gvs[]) >>
      `!fuel. normal (run_blocks fuel X g cs) ==>
         DROP (gas_count_blocks fuel X g cs) cs.vs_gas_readings =
         DROP (LENGTH (FILTER (\e. ~del e) (gas_events_blocks fuel X g cs))) ts` by
        (gen_tac >> strip_tac >> fs[GSYM gas_events_length, Abbr `m`]) >>
      qpat_x_assum `fmp_stretch_fn_rel _ _ _ _ _ _ _ _`
        (mp_tac o BETA_RULE o REWRITE_RULE [fmp_stretch_fn_rel_def, LET_THM]) >>
      disch_then (qspecl_then [`gs`,`sm`,`lo`,`stk`,`PG`,`G`,`tn`,`p`,`fl`,`ei`,`cs`,
          `ct with vs_gas_readings := ts`,`D`] mp_tac) >>
      impl_tac >- (fs[Abbr `normal`] >> metis_tac[]) >> strip_tac >>
      qexists_tac `ts` >> conj_tac >- first_assum (ACCEPT_TAC o BETA_RULE) >>
      conj_tac >- first_assum (ACCEPT_TAC o BETA_RULE) >>
      conj_tac >- first_assum (ACCEPT_TAC o BETA_RULE) >>
      `normal (run_blocks k0 X' g' (ct with vs_gas_readings := ts))` by
        (qpat_assum `runs_rel _ _ _` (mp_tac o Q.SPEC `k0` o CONJUNCT1 o SRULE [runs_rel_def]) >>
         Cases_on `run_blocks k0 X g cs` >> Cases_on `run_blocks k0 X' g' (ct with vs_gas_readings := ts)` >>
         fs[Abbr `normal`, terminates_def, fmp_stretch_res_def]) >>
      `gas_events_blocks k0 X' g' (ct with vs_gas_readings := ts) =
       FILTER (\e. ~del e) es` by fs[Abbr `normal`, Abbr `es`] >>
      gen_tac >> irule remove_unused_gas_prefix_agree_mono >> qexists_tac `m` >>
      simp[] >>
      Cases_on `fuel <= k0`
      >- (mp_tac (Q.SPECL [`fuel`,`X'`,`g'`,`ct with vs_gas_readings := ts`,`k0`]
            (CONJUNCT2 (CONJUNCT2 gas_events_fuel_extension))) >>
          simp[] >> strip_tac >>
          `LENGTH (gas_events_blocks k0 X' g' (ct with vs_gas_readings := ts)) = m` by simp[Abbr `m`] >>
          fs[Abbr `m`]) >>
      `k0 <= fuel` by decide_tac >>
      mp_tac (Q.SPECL [`k0`,`X'`,`g'`,`ct with vs_gas_readings := ts`,`fuel`]
        (CONJUNCT2 (CONJUNCT2 gas_events_fuel_extension))) >>
      Cases_on `run_blocks k0 X' g' (ct with vs_gas_readings := ts)` >>
      fs[Abbr `m`, Abbr `normal`]) >>
  qexists_tac `ct.vs_gas_readings` >> simp[] >>
  fs[fmp_stretch_fn_rel_def, Abbr `normal`] >> metis_tac[]
QED

Theorem fmp_invoke_replay_result[local]:
  lift_result (\u v. v = u with vs_gas_readings := gs)
    (\u v. v = u with vs_gas_readings := gs) (\u v. v = u with vs_gas_readings := gs) r q ==>
  lift_result (\u v. v = u with vs_gas_readings := gs)
    (\u v. v = u with vs_gas_readings := gs) (\u v. v = u with vs_gas_readings := gs)
    (invoke_result outs t r) (invoke_result outs t q)
Proof
  Cases_on `r` >> Cases_on `q` >> simp[lift_result_def, invoke_result_def] >>
  strip_tac >> gvs[] >>
  `merge_callee_state t (v with vs_gas_readings := gs) =
   (merge_callee_state t v with vs_gas_readings := gs)` by simp[merge_callee_state_def] >>
  simp[gas_adopt_return, gas_bind_outputs] >>
  Cases_on `bind_outputs outs i.iret_values (adopt_return_fmp i (merge_callee_state t v))` >>
  simp[lift_result_def]
QED

Theorem fmp_filter_del_scope[local]:
  !es. EVERY (\e. FST e <> nm) es ==>
    FILTER (\e. ~(FST e <> nm /\ Del e)) es = FILTER (\e. ~Del e) es
Proof
  Induct >> simp[] >> rpt strip_tac >> Cases_on `Del h` >> simp[]
QED

Theorem fmp_invoke_ok_internal[local]:
  invoke_result outs s r = OK u ==> ?ir v. r = IntRet ir v
Proof
  Cases_on `r` >> simp[invoke_result_def]
QED

Theorem fmp_invoke_normal[local]:
  ((?u. invoke_result outs s r = OK u) \/ (?u. invoke_result outs s r = Halt u)) ==>
  (?ir v. r = IntRet ir v) \/ (?v. r = Halt v)
Proof
  Cases_on `r` >> simp[invoke_result_def] >> Cases_on `bind_outputs outs i.iret_values (adopt_return_fmp i (merge_callee_state s v))` >> simp[]
QED

Theorem fmp_lift_normal[local]:
  lift_result R1 R2 R3 r q /\ ((?ir u. q = IntRet ir u) \/ (?u. q = Halt u)) ==>
  (?ir u. r = IntRet ir u) \/ (?u. r = Halt u)
Proof
  Cases_on `r` >> Cases_on `q` >> simp[lift_result_def]
QED

Theorem fmp_stretch_invoke_splice_sites_events:
  lookup_function fn.fn_name X.ctx_functions = SOME fn /\
  lookup_function fn.fn_name X'.ctx_functions = SOME fn' /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp fn out /\
  out.fpo_function = fn' /\ fmp_lowering_view X' fn observed /\
  fmp_stretch_callees Del X X' vs' fmp eom fn /\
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
       fn ivk (s with vs_gas_readings := zs)) /\
  (gs = p ++ s.vs_gas_readings \/
   s.vs_gas_readings = [] /\ isPREFIX gs p /\
   EVERY ($= 0w) (DROP (LENGTH gs) p)) /\
  (!fuel. gas_event_pad (\e. FST e <> fn.fn_name /\ Del e)
            (frame_events_rest fuel X fn s)
            s.vs_gas_readings t.vs_gas_readings) ==>
    !D. fmp_stretch_root D X X' vs' fmp eom gs /\
        fmp_focus_rel_at infos observed.cu_context runner seed D sm fmp0 raw0 eom (fmp_frame_base raw0 stk) elo lo T
          fn fn' PG G tn
          (s with vs_gas_readings := t.vs_gas_readings) t fl ==>
      runs_rel
        (\r r'. case (r,r') of
          (OK s1, OK t1) =>
            ?stk1 tn1 next ns nt.
              stack_gas_variant stk stk1 /\
              active_inst fn next (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
              frame_reachable (fmp_src_root vs' fmp (p ++ s.vs_gas_readings)) X stk1 PG
                (DRESTRICT G (COMPL (set ivk.inst_outputs))) tn1 fn next
                (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
              fmp_focus_rel_at infos observed.cu_context runner seed D sm fmp0 raw0 eom (fmp_frame_base raw0 stk1) elo lo F
                fn fn' PG (DRESTRICT G (COMPL (set ivk.inst_outputs)))
                tn1 (s1 with <| vs_inst_idx := SUC s.vs_inst_idx;
                               vs_gas_readings := t1.vs_gas_readings |>)
                (t1 with vs_inst_idx := SUC t.vs_inst_idx) fl /\
              fmp_stretch_floor sm raw0 lo eom (f::stk1) s1.vs_fmp fl /\
              (source_frame_sites raw0 stk PG G fn s ==>
               source_frame_sites raw0 stk PG (DRESTRICT G (COMPL (set ivk.inst_outputs)))
                 fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)) /\
              s1.vs_gas_readings = DROP ns s.vs_gas_readings /\
              t1.vs_gas_readings = DROP nt t.vs_gas_readings /\
              (!fuel. gas_event_pad (\e. FST e <> fn.fn_name /\ Del e)
                 (frame_events_rest fuel X fn (s1 with vs_inst_idx := SUC s.vs_inst_idx))
                 s1.vs_gas_readings t1.vs_gas_readings) /\
              (?pre.
                (s1.vs_gas_readings <> [] ==>
                 !k s1'. step_inst k X ivk s = OK s1' ==>
                   pre = gas_prefix (gas_count_step k X ivk s) s.vs_gas_readings) /\
                (s1.vs_gas_readings = [] ==>
                 ?m. pre = s.vs_gas_readings ++ REPLICATE m 0w) /\
                !zs. ?stk_zs. stack_gas_variant stk stk_zs /\
                  frame_reachable (fmp_src_root vs' fmp (p ++ pre ++ zs)) X stk_zs PG
                    (DRESTRICT G (COMPL (set ivk.inst_outputs))) tn1 fn next
                    (s1 with <|vs_inst_idx := SUC s.vs_inst_idx; vs_gas_readings := zs|>))
        | (Halt se, Halt te) => dead_result_rel D r r'
        | (Abort ab se, Abort ab' te) =>
            ab' = ab /\ se.vs_returndata = te.vs_returndata /\
            LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
        | _ => F)
        (\k. step_inst k X ivk s)
        (\k. step_inst k X' ivk' t) /\
      (!ks kt.
        ((?u. step_inst ks X ivk s = OK u) \/ (?u. step_inst ks X ivk s = Halt u)) /\
        ((?u. step_inst kt X' ivk' t = OK u) \/ (?u. step_inst kt X' ivk' t = Halt u)) ==>
        gas_events_step kt X' fn'.fn_name ivk' t =
          FILTER (\e. ~(FST e <> fn.fn_name /\ Del e))
            (gas_events_step ks X fn.fn_name ivk s)) /\
      (!ks. ?kt extra. gas_events_step kt X' fn'.fn_name ivk' t =
          FILTER (\e. ~(FST e <> fn.fn_name /\ Del e))
            (gas_events_step ks X fn.fn_name ivk s) ++ extra)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `fmp0 = _` SUBST_ALL_TAC >>
  qpat_x_assum `raw0 = _` SUBST_ALL_TAC >>
  qx_gen_tac `D1` >> strip_tac >>
  qpat_assum `!zs. ?stk_zs. stack_gas_variant stk stk_zs /\ _`
    (qspec_then `s.vs_gas_readings` (strip_assume_tac o SIMP_RULE (srw_ss()) [])) >>
  `?stk1. stack_gas_variant stk stk1 /\
     frame_reachable (fmp_src_root vs' fmp gs) X stk1 PG G tn fn ivk s` by
    (mp_tac (Q.INST [`root` |-> `fmp_src_root vs' fmp []`, `C` |-> `X`,
       `zs0` |-> `s.vs_gas_readings`, `gf` |-> `gs`, `i` |-> `ivk`] frame_reachable_at_filling) >>
     fs[fmp_src_root_def, stack_gas_variant_def] >> metis_tac[]) >>
  `?ss. stack_gas_variant stk_zs ss /\
       frame_reachable (fmp_src_root vs' fmp gs) X ss PG G tn fn ivk
          (s with vs_gas_readings := s.vs_gas_readings)` by
    (simp[] >> metis_tac[fmp_stack_gas_variant_equiv]) >>
  mp_tac (Q.INST [`D` |-> `D1`, `gf` |-> `gs`, `gs` |-> `p ++ s.vs_gas_readings`,
     `stk` |-> `stk_zs`, `inst` |-> `ivk`, `zs0` |-> `s.vs_gas_readings`] fmp_stretch_source_call_facts) >>
  impl_tac >- (fs[] >> metis_tac[]) >> strip_tac >>
  `fmp_frame_rel_at infos observed.cu_context runner seed sm
    (w2n vs'.vs_initial_fmp) (w2n fmp) (fmp_frame_base (w2n fmp) stk)
    elo lo T fn fn' PG G tn.t_var s t` by
    fs[fmp_focus_rel_at_def,
       SRULE [] (Q.INST [`gt` |-> `t.vs_gas_readings`] fmp_frame_rel_at_readings)] >>
  `fmp_frame_rel sm (w2n vs'.vs_initial_fmp) (w2n fmp) (fmp_frame_base (w2n fmp) stk)
     elo lo T fn fn' PG G tn.t_var s t /\
   fmp_stage_lowered infos observed.cu_context runner fn fn'` by
    (conj_tac >- metis_tac[fmp_frame_rel_at_iff] >> fs[fmp_frame_rel_at_def]) >>
  mp_tac (Q.INST [`i` |-> `ivk`, `j` |-> `ivk'`, `tv` |-> `tn.t_var`,
     `fmp0` |-> `w2n vs'.vs_initial_fmp`, `raw0` |-> `w2n (fmp:bytes32)`,
     `eb` |-> `fmp_frame_base (w2n fmp) stk`] fmp_focus_call_match) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `g'` (qx_choose_then `sig` (qx_choose_then `extra`
    (map_every assume_tac o CONJUNCTS)))) >>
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
    metis_tac[fmp_invoke_targets_member, active_inst_mem_fn_insts] >>
  drule_all fmp_lowering_view_callee_blocks >> strip_tac >>
  `?cs ct. setup_callee g args s = SOME cs /\
           setup_callee g' (ys ++ argv) t = SOME ct` by
    fs[setup_callee_def, wf_function_def, fn_has_entry_def, NULL_EQ] >>
  `~fn_is_context_entry X g` by
    metis_tac[fn_is_context_entry_def, fmpAnalysisPropsTheory.lookup_function_name] >>
  `LENGTH args = LENGTH (fn_user_param_insts g)` by simp[] >>
  mp_tac (Q.INST [`gs` |-> `gs`, `zs` |-> `argv`,
    `ctx` |-> `observed.cu_context`,
    `fmp0` |-> `w2n vs'.vs_initial_fmp`, `raw0` |-> `w2n fmp`,
    `eb` |-> `fmp_frame_base (w2n fmp) stk`] fmp_call_stretch_entry) >>
  impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
  `cs.vs_gas_readings = s.vs_gas_readings /\ ct.vs_gas_readings = t.vs_gas_readings` by
    metis_tac[gas_setup_callee_readings] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  `!fuel. gas_events_step fuel X fn.fn_name ivk s = gas_events_blocks fuel X g cs` by
    simp[gas_events_step_def] >>
  `!fuel. EVERY (\e. FST e <> fn.fn_name) (gas_events_blocks fuel X g cs)` by
    (gen_tac >> irule fmp_callee_event_scope >>
     fs[fmp_stretch_root_def, fmp_stage_input_def] >>
     metis_tac[lookup_function_MEM]) >>
  `!fuel. gas_event_pad Del (gas_events_blocks fuel X g cs) cs.vs_gas_readings ct.vs_gas_readings` by
    (gen_tac >>
     `isPREFIX (gas_events_step fuel X fn.fn_name ivk s) (frame_events_rest fuel X fn s)` by
        metis_tac[frame_head_prefix] >>
     `gas_event_pad (\e. FST e <> fn.fn_name /\ Del e) (gas_events_blocks fuel X g cs)
        s.vs_gas_readings t.vs_gas_readings` by metis_tac[gas_event_pad_prefix] >>
     metis_tac[fmp_pad_del_scope]) >>
  `fmp_stretch_fn_rel Del X X' vs' fmp eom g g'` by fs[fmp_callee_summary_def] >>
  `fmp_stretch_entry D1 X (fmp_src_root vs' fmp gs) vs' fmp eom sm cut (f::stk)
      (MAP (op_prov G) ops) FEMPTY (tn with t_var := FEMPTY) p fl g g' ei cs ct` by metis_tac[] >>
  drule_all fmp_callee_temp_readings >> strip_tac >>
  qpat_assum `ivk.inst_opcode = INVOKE` (fn th =>
    drule_all_then strip_assume_tac (MATCH_MP
      (REWRITE_RULE [GSYM AND_IMP_INTRO] fmp_invoke_setup_result) th)) >>
  qpat_assum `ivk'.inst_opcode = INVOKE` (fn th =>
    drule_all_then strip_assume_tac (MATCH_MP
      (REWRITE_RULE [GSYM AND_IMP_INTRO] fmp_invoke_setup_result) th)) >>
  qabbrev_tac `ct0 = ct with vs_gas_readings := ts` >>
  `!k. gas_events_blocks k X' g' ct0 = gas_events_blocks k X' g' ct /\
      lift_result
        (\u v. v = u with vs_gas_readings := DROP (LENGTH (gas_events_blocks k X' g' ct0)) ct.vs_gas_readings)
        (\u v. v = u with vs_gas_readings := DROP (LENGTH (gas_events_blocks k X' g' ct0)) ct.vs_gas_readings)
        (\u v. v = u with vs_gas_readings := DROP (LENGTH (gas_events_blocks k X' g' ct0)) ct.vs_gas_readings)
        (run_blocks k X' g' ct0) (run_blocks k X' g' ct)` by
    (gen_tac >> mp_tac (Q.INST [`s` |-> `ct0`, `fuel` |-> `k`, `C` |-> `X'`,
         `fn` |-> `g'`, `gs` |-> `ct.vs_gas_readings`] gas_blocks_prefix_result) >>
     impl_tac >- (qpat_assum `!fuel. gas_prefix _ _ = _` (qspec_then `k` mp_tac) >>
       simp[Abbr `ct0`]) >>
     `ct with vs_gas_readings := t.vs_gas_readings = ct` by (qpat_assum `ct.vs_gas_readings = t.vs_gas_readings` (fn th => PURE_REWRITE_TAC [GSYM th]) >> simp[]) >>
     simp[Abbr `ct0`] >> metis_tac[]) >>
  `!k. gas_events_step k X' fn'.fn_name ivk' t = gas_events_blocks k X' g' ct` by
    simp[gas_events_step_def] >>
  `!fuel. FILTER (\e. ~(FST e <> fn.fn_name /\ Del e))
       (gas_events_step fuel X fn.fn_name ivk s) =
       FILTER (\e. ~Del e) (gas_events_blocks fuel X g cs)` by
    metis_tac[fmp_filter_del_scope] >>
  reverse conj_tac
  >- (conj_tac
      >- (rpt gen_tac >> strip_tac >>
          `(?ir u. run_blocks ks X g cs = IntRet ir u) \/
           (?u. run_blocks ks X g cs = Halt u)` by
            (qpat_assum `!k. step_inst k X ivk s = _` (qspec_then `ks` assume_tac) >>
             metis_tac[fmp_invoke_normal]) >>
          `(?ir u. run_blocks kt X' g' ct0 = IntRet ir u) \/
           (?u. run_blocks kt X' g' ct0 = Halt u)` by
            (qpat_assum `!k. step_inst k X' ivk' t = _` (qspec_then `kt` assume_tac) >>
             qpat_assum `!k. gas_events_blocks k X' g' ct0 = _ /\ _` (qspec_then `kt` strip_assume_tac) >>
             qpat_assum `lift_result _ _ _ (run_blocks kt X' g' ct0) _`
               (irule o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] fmp_lift_normal)) >>
             metis_tac[fmp_invoke_normal]) >>
          metis_tac[]) >>
      gen_tac >> qpat_assum `!fuel. ?fuel' extra. gas_events_blocks _ _ _ _ = _`
        (qspec_then `ks` strip_assume_tac) >>
      metis_tac[]) >>
  qpat_x_assum `!k. gas_events_step k X' fn'.fn_name ivk' t = _` kall_tac >>
  qpat_x_assum `!fuel. FILTER _ (gas_events_step fuel X fn.fn_name ivk s) = _` kall_tac >>
  qpat_x_assum `!fuel. ?fuel' extra. gas_events_blocks _ _ _ _ = _` kall_tac >>
  `!k. lift_result
        (\u v. v = u with vs_gas_readings := DROP (LENGTH (gas_events_blocks k X' g' ct0)) ct.vs_gas_readings)
        (\u v. v = u with vs_gas_readings := DROP (LENGTH (gas_events_blocks k X' g' ct0)) ct.vs_gas_readings)
        (\u v. v = u with vs_gas_readings := DROP (LENGTH (gas_events_blocks k X' g' ct0)) ct.vs_gas_readings)
        (invoke_result ivk.inst_outputs t (run_blocks k X' g' ct0))
        (invoke_result ivk.inst_outputs t (run_blocks k X' g' ct))` by
    metis_tac[fmp_invoke_replay_result] >>
  `!k. terminates (invoke_result ivk.inst_outputs t (run_blocks k X' g' ct)) <=>
         terminates (invoke_result ivk.inst_outputs t (run_blocks k X' g' ct0))` by
    (gen_tac >> qpat_assum `!k. lift_result _ _ _ _ _` (qspec_then `k` mp_tac) >>
     Cases_on `invoke_result ivk.inst_outputs t (run_blocks k X' g' ct0)` >>
     Cases_on `invoke_result ivk.inst_outputs t (run_blocks k X' g' ct)` >>
     simp[lift_result_def, terminates_def]) >>
  qabbrev_tac `vr = fmp_src_root vs' fmp (p ++ s.vs_gas_readings)` >>
  `stack_gas_variant (f::stk) (f::stk_zs)` by fs[stack_gas_variant_def] >>
  `fmp_frame_base (w2n fmp) stk_zs = fmp_frame_base (w2n fmp) stk` by
    metis_tac[fmp_stack_gas_variant_base] >>
  `fmp_stretch_floor sm (w2n fmp) lo eom (f::stk_zs) s.vs_fmp fl` by
    metis_tac[fmp_stack_gas_variant_floor] >>
  `EVERY wf_function X.ctx_functions` by metis_tac[fmp_stretch_root_wf] >>
  qmatch_goalsub_abbrev_tac `runs_rel Link _ _` >>
  `!ks kt. fmp_stretch_res D1 X vr eom sm fl (f::stk) g
        (run_blocks ks X g cs) (run_blocks kt X' g' ct0) /\
       (terminates (step_inst ks X ivk s) \/ terminates (step_inst kt X' ivk' t)) ==>
       terminates (step_inst ks X ivk s) /\ terminates (step_inst kt X' ivk' t) /\
       Link (step_inst ks X ivk s) (step_inst kt X' ivk' t)` by
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     qabbrev_tac `source_res = run_blocks ks X g cs` >>
     qabbrev_tac `target0 = run_blocks kt X' g' ct0` >>
     qabbrev_tac `target_res = run_blocks kt X' g' ct` >>
     `fmp_stretch_res D1 X vr eom sm fl (f::stk_zs) g source_res target0` by
       metis_tac[fmp_stretch_res_stack_variant] >>
     mp_tac (Q.INST [`k` |-> `ks`, `stk` |-> `stk_zs`, `r` |-> `source_res`,
       `r'` |-> `target0`, `D` |-> `D1`, `ctx` |-> `observed.cu_context`,
       `fmp0` |-> `w2n vs'.vs_initial_fmp`, `raw0` |-> `w2n (fmp:bytes32)`]
        fmp_focus_invoke_result) >>
     impl_tac >- (simp[Abbr `source_res`, Abbr `vr`] >> metis_tac[]) >>
     disch_then assume_tac >>
     `step_inst ks X ivk s = invoke_result ivk.inst_outputs s source_res /\
      step_inst kt X' ivk' t = invoke_result ivk.inst_outputs t target_res` by
       simp[Abbr `source_res`, Abbr `target_res`] >>
     qabbrev_tac `nc_tgt = LENGTH (gas_events_blocks kt X' g' ct0)` >>
     `lift_result (\u v. v = u with vs_gas_readings := DROP nc_tgt ct.vs_gas_readings)
        (\u v. v = u with vs_gas_readings := DROP nc_tgt ct.vs_gas_readings)
        (\u v. v = u with vs_gas_readings := DROP nc_tgt ct.vs_gas_readings)
        (invoke_result ivk.inst_outputs t target0) (invoke_result ivk.inst_outputs t target_res)` by
       (qpat_assum `!k. lift_result _ _ _ _ _` (qspec_then `kt` mp_tac) >>
        simp[Abbr `target0`, Abbr `target_res`, Abbr `nc_tgt`]) >>
     qpat_x_assum `terminates (invoke_result _ _ source_res) /\ _` mp_tac >>
     qpat_x_assum `lift_result _ _ _ (invoke_result _ _ target0) _` mp_tac >>
     Cases_on `invoke_result ivk.inst_outputs s source_res` >>
     simp[terminates_def] >>
     Cases_on `invoke_result ivk.inst_outputs t target0` >>
     simp[terminates_def] >>
     Cases_on `invoke_result ivk.inst_outputs t target_res` >>
     simp[lift_result_def, Abbr `Link`, terminates_def, dead_result_rel_def] >>
     disch_then SUBST_ALL_TAC >>
     disch_then (qx_choosel_then [`stkn`,`tnn`,`next`] (map_every assume_tac o CONJUNCTS)) >>
     rename1 `invoke_result ivk.inst_outputs s source_res = OK s1` >>
     rename1 `invoke_result ivk.inst_outputs t target0 = OK t0` >>
     qabbrev_tac `nc_src = LENGTH (gas_events_step ks X fn.fn_name ivk s)` >>
     `step_inst ks X ivk s = OK s1` by simp[] >>
     `s1.vs_gas_readings = DROP nc_src s.vs_gas_readings` by
       (mp_tac (Q.SPECL [`ks`,`X`,`ivk`,`s`] (CONJUNCT1 gas_count_suffix)) >>
        simp[gas_count_suffix_def, Abbr `nc_src`, gas_events_length]) >>
     `(?ir u. source_res = IntRet ir u) /\ (?ir u. target0 = IntRet ir u)` by
       metis_tac[fmp_invoke_ok_internal] >>
     `gas_events_blocks kt X' g' ct0 = FILTER (\e. ~Del e) (gas_events_blocks ks X g cs)` by
       (qpat_assum `!fuel fuel'. _ ==> gas_events_blocks _ _ _ _ = _`
         (qspecl_then [`ks`,`kt`] mp_tac) >> simp[Abbr `ct0`] >>
        fs[Abbr `source_res`, Abbr `target0`, Abbr `ct0`]) >>
     `nc_tgt = LENGTH (FILTER (\e. ~(FST e <> fn.fn_name /\ Del e))
                     (gas_events_step ks X fn.fn_name ivk s))` by
       (mp_tac (Q.INST [`nm` |-> `fn.fn_name`]
          (Q.ISPEC `gas_events_blocks ks X g cs` fmp_filter_del_scope)) >>
        simp[Abbr `nc_tgt`] >>
        qpat_assum `!fuel. EVERY _ _` (qspec_then `ks` assume_tac) >> simp[]) >>
     qexistsl_tac [`stkn`,`tnn`,`next`,`nc_src`,`nc_tgt`] >>
     simp[] >> rpt conj_tac
     >- metis_tac[fmp_stack_gas_variant_equiv]
     >- (qpat_assum `fmp_focus_rel_at _ _ _ _ _ _ _ _ _ _ _ _ F _ _ _ _ _ _ _ _`
          (mp_tac o REWRITE_RULE [fmp_focus_rel_at_def]) >>
         `!u j zs. (u with <|vs_inst_idx := j; vs_gas_readings := zs|>) =
            (u with vs_inst_idx := j) with vs_gas_readings := zs` by
           simp[venom_state_component_equality] >>
         asm_rewrite_tac[] >>
         simp[fmp_focus_rel_at_def, ld_shared_agree_def, fmp_frame_rel_at_readings])
     >- (strip_tac >> `MEM fn X.ctx_functions` by metis_tac[lookup_function_MEM] >>
         drule_all fmp_stretch_invoke_result_sites >> simp[])
     >- (gen_tac >> mp_tac (Q.SPECL [`fn`,`ivk`,`s`] active_inst_lookup_distinct) >>
         impl_tac >- simp[] >> disch_then (qx_choose_then `bb` strip_assume_tac) >>
         `~is_terminator ivk.inst_opcode` by simp[is_terminator_def] >>
         `step_inst (MAX fuel ks) X ivk s = OK s1 /\
          gas_events_step (MAX fuel ks) X fn.fn_name ivk s = gas_events_step ks X fn.fn_name ivk s` by
           (mp_tac (Q.SPECL [`ks`,`X`,`fn.fn_name`,`ivk`,`s`,`MAX fuel ks`]
              (CONJUNCT1 gas_events_fuel_extension)) >> simp[]) >>
         `frame_events_rest (MAX fuel ks) X fn s =
           gas_events_step ks X fn.fn_name ivk s ++
           frame_events_rest (MAX fuel ks) X fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)` by
          (mp_tac (Q.INST [`n` |-> `MAX fuel ks`,`ctx` |-> `X`,`func` |-> `fn`,
             `inst` |-> `ivk`,`bb` |-> `bb`,`s` |-> `s`,`u` |-> `s1`] gas_events_current_nonterminator) >>
           simp[frame_events_rest_def]) >>
         qpat_assum `frame_events_rest (MAX fuel ks) X fn s = _` (fn eq =>
           qpat_assum `!fuel. gas_event_pad (\e. FST e <> fn.fn_name /\ Del e) _ _ _`
            (strip_assume_tac o REWRITE_RULE [eq, gas_event_pad_append] o Q.SPEC `MAX fuel ks`)) >>
         irule gas_event_pad_prefix >>
         qexists_tac `frame_events_rest (MAX fuel ks) X fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)` >>
         conj_tac
         >- (mp_tac (Q.INST [`n` |-> `fuel`,`m` |-> `MAX fuel ks`,`ctx` |-> `X`,`func` |-> `fn`,
             `s` |-> `s1 with vs_inst_idx := SUC s.vs_inst_idx`] gas_events_current_fuel_prefix) >>
             simp[frame_events_rest_def, IS_PREFIX_APPEND]) >>
         qpat_assum `gas_event_pad _ (frame_events_rest (MAX fuel ks) X fn _) _ _` mp_tac >>
         qpat_assum `!fuel. gas_events_step fuel X fn.fn_name ivk s = _` (fn th =>
           simp_tac (srw_ss()) [th, Abbr `nc_src`])) >>
     mp_tac (Q.INST [`k` |-> `ks`,`tn` |-> `tnn`,`s1` |-> `s1`,`t1` |-> `s1`,
       `G` |-> `DRESTRICT G (COMPL (set ivk.inst_outputs))`, `rs` |-> `s.vs_gas_readings`,
       `stk1` |-> `stkn`] fmp_invoke_replay) >>
     impl_tac >- (simp[Abbr `vr`] >> metis_tac[fmp_stack_gas_variant_equiv]) >> simp[]) >>
  qpat_assum `cs.vs_gas_readings = s.vs_gas_readings` (fn eq =>
    qpat_x_assum `runs_rel _ _ _`
      (strip_assume_tac o BETA_RULE o REWRITE_RULE [runs_rel_def, eq])) >>
  PURE_REWRITE_TAC [runs_rel_def, BETA_THM] >> BETA_TAC >> conj_tac
  >- (qx_gen_tac `fuel` >> strip_tac >>
      `terminates (run_blocks fuel X g cs)` by
        (irule fmp_invoke_result_terminates >>
         qexistsl_tac [`ivk.inst_outputs`,`s`] >>
         qpat_assum `!k. step_inst k X ivk s = _` (qspec_then `fuel` (fn th => rewrite_tac[GSYM th])) >> simp[]) >>
      qpat_assum `!fuel. terminates (run_blocks fuel X g cs) ==> _`
        (qspec_then `fuel` (drule_then strip_assume_tac)) >>
      qpat_assum `!ks kt. fmp_stretch_res _ _ _ _ _ _ _ _ _ _ /\ _ ==> _`
        (qspecl_then [`fuel`,`fuel`] mp_tac) >>
      impl_tac >- (simp[] >> metis_tac[]) >> simp[]) >>
  qx_gen_tac `fuel'` >> strip_tac >>
  `terminates (invoke_result ivk.inst_outputs t (run_blocks fuel' X' g' ct0))` by metis_tac[] >>
  `terminates (run_blocks fuel' X' g' ct0)` by metis_tac[fmp_invoke_result_terminates] >>
  qpat_assum `!fuel'. terminates (run_blocks fuel' X' g' _) ==> _`
    (qspec_then `fuel'` (drule_then (qx_choose_then `k` strip_assume_tac))) >>
  qexists_tac `k` >>
  qpat_assum `!ks kt. fmp_stretch_res _ _ _ _ _ _ _ _ _ _ /\ _ ==> _`
    (qspecl_then [`k`,`fuel'`] mp_tac) >> simp[Abbr `vr`]
QED

Theorem fmp_stretch_invoke_splice_sites:
  lookup_function fn.fn_name X.ctx_functions = SOME fn /\
  lookup_function fn.fn_name X'.ctx_functions = SOME fn' /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp fn out /\
  out.fpo_function = fn' /\ fmp_lowering_view X' fn observed /\
  fmp_stretch_callees Del X X' vs' fmp eom fn /\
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
       fn ivk (s with vs_gas_readings := zs)) /\
  (gs = p ++ s.vs_gas_readings \/
   s.vs_gas_readings = [] /\ isPREFIX gs p /\
   EVERY ($= 0w) (DROP (LENGTH gs) p)) /\
  (!fuel. gas_event_pad (\e. FST e <> fn.fn_name /\ Del e)
            (frame_events_rest fuel X fn s)
            s.vs_gas_readings t.vs_gas_readings) ==>
    !D. fmp_stretch_root D X X' vs' fmp eom gs /\
        fmp_focus_rel_at infos observed.cu_context runner seed D sm fmp0 raw0 eom (fmp_frame_base raw0 stk) elo lo T
          fn fn' PG G tn
          (s with vs_gas_readings := t.vs_gas_readings) t fl ==>
      runs_rel
        (\r r'. case (r,r') of
          (OK s1, OK t1) =>
            ?stk1 tn1 next ns nt.
              stack_gas_variant stk stk1 /\
              active_inst fn next (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
              frame_reachable (fmp_src_root vs' fmp (p ++ s.vs_gas_readings)) X stk1 PG
                (DRESTRICT G (COMPL (set ivk.inst_outputs))) tn1 fn next
                (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
              fmp_focus_rel_at infos observed.cu_context runner seed D sm fmp0 raw0 eom (fmp_frame_base raw0 stk1) elo lo F
                fn fn' PG (DRESTRICT G (COMPL (set ivk.inst_outputs)))
                tn1 (s1 with <| vs_inst_idx := SUC s.vs_inst_idx;
                               vs_gas_readings := t1.vs_gas_readings |>)
                (t1 with vs_inst_idx := SUC t.vs_inst_idx) fl /\
              fmp_stretch_floor sm raw0 lo eom (f::stk1) s1.vs_fmp fl /\
              (source_frame_sites raw0 stk PG G fn s ==>
               source_frame_sites raw0 stk PG (DRESTRICT G (COMPL (set ivk.inst_outputs)))
                 fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)) /\
              s1.vs_gas_readings = DROP ns s.vs_gas_readings /\
              t1.vs_gas_readings = DROP nt t.vs_gas_readings /\
              (!fuel. gas_event_pad (\e. FST e <> fn.fn_name /\ Del e)
                 (frame_events_rest fuel X fn (s1 with vs_inst_idx := SUC s.vs_inst_idx))
                 s1.vs_gas_readings t1.vs_gas_readings) /\
              (?pre.
                (s1.vs_gas_readings <> [] ==>
                 !k s1'. step_inst k X ivk s = OK s1' ==>
                   pre = gas_prefix (gas_count_step k X ivk s) s.vs_gas_readings) /\
                (s1.vs_gas_readings = [] ==>
                 ?m. pre = s.vs_gas_readings ++ REPLICATE m 0w) /\
                !zs. ?stk_zs. stack_gas_variant stk stk_zs /\
                  frame_reachable (fmp_src_root vs' fmp (p ++ pre ++ zs)) X stk_zs PG
                    (DRESTRICT G (COMPL (set ivk.inst_outputs))) tn1 fn next
                    (s1 with <|vs_inst_idx := SUC s.vs_inst_idx; vs_gas_readings := zs|>))
        | (Halt se, Halt te) => dead_result_rel D r r'
        | (Abort ab se, Abort ab' te) =>
            ab' = ab /\ se.vs_returndata = te.vs_returndata /\
            LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
        | _ => F)
        (\k. step_inst k X ivk s)
        (\k. step_inst k X' ivk' t)
Proof
  strip_tac >> mp_tac fmp_stretch_invoke_splice_sites_events >> simp[]
QED


Theorem fmp_stretch_invoke_splice:
  lookup_function fn.fn_name X.ctx_functions = SOME fn /\
  lookup_function fn.fn_name X'.ctx_functions = SOME fn' /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp fn out /\
  out.fpo_function = fn' /\ fmp_lowering_view X' fn observed /\
  fmp_stretch_callees Del X X' vs' fmp eom fn /\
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
       fn ivk (s with vs_gas_readings := zs)) /\
  (gs = p ++ s.vs_gas_readings \/
   s.vs_gas_readings = [] /\ isPREFIX gs p /\
   EVERY ($= 0w) (DROP (LENGTH gs) p)) /\
  (!fuel. gas_event_pad (\e. FST e <> fn.fn_name /\ Del e)
            (frame_events_rest fuel X fn s)
            s.vs_gas_readings t.vs_gas_readings) ==>
    !D. fmp_stretch_root D X X' vs' fmp eom gs /\
        fmp_focus_rel_at infos observed.cu_context runner seed D sm fmp0 raw0 eom (fmp_frame_base raw0 stk) elo lo T
          fn fn' PG G tn
          (s with vs_gas_readings := t.vs_gas_readings) t fl ==>
      runs_rel
        (\r r'. case (r,r') of
          (OK s1, OK t1) =>
            ?stk1 tn1 next ns nt.
              stack_gas_variant stk stk1 /\
              active_inst fn next (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
              frame_reachable (fmp_src_root vs' fmp (p ++ s.vs_gas_readings)) X stk1 PG
                (DRESTRICT G (COMPL (set ivk.inst_outputs))) tn1 fn next
                (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
              fmp_focus_rel_at infos observed.cu_context runner seed D sm fmp0 raw0 eom (fmp_frame_base raw0 stk1) elo lo F
                fn fn' PG (DRESTRICT G (COMPL (set ivk.inst_outputs)))
                tn1 (s1 with <| vs_inst_idx := SUC s.vs_inst_idx;
                               vs_gas_readings := t1.vs_gas_readings |>)
                (t1 with vs_inst_idx := SUC t.vs_inst_idx) fl /\
              fmp_stretch_floor sm raw0 lo eom (f::stk1) s1.vs_fmp fl /\
              s1.vs_gas_readings = DROP ns s.vs_gas_readings /\
              t1.vs_gas_readings = DROP nt t.vs_gas_readings /\
              (!fuel. gas_event_pad (\e. FST e <> fn.fn_name /\ Del e)
                 (frame_events_rest fuel X fn (s1 with vs_inst_idx := SUC s.vs_inst_idx))
                 s1.vs_gas_readings t1.vs_gas_readings) /\
              (?pre.
                (s1.vs_gas_readings <> [] ==>
                 !k s1'. step_inst k X ivk s = OK s1' ==>
                   pre = gas_prefix (gas_count_step k X ivk s) s.vs_gas_readings) /\
                (s1.vs_gas_readings = [] ==>
                 ?m. pre = s.vs_gas_readings ++ REPLICATE m 0w) /\
                !zs. ?stk_zs. stack_gas_variant stk stk_zs /\
                  frame_reachable (fmp_src_root vs' fmp (p ++ pre ++ zs)) X stk_zs PG
                    (DRESTRICT G (COMPL (set ivk.inst_outputs))) tn1 fn next
                    (s1 with <|vs_inst_idx := SUC s.vs_inst_idx; vs_gas_readings := zs|>))
        | (Halt se, Halt te) => dead_result_rel D r r'
        | (Abort ab se, Abort ab' te) =>
            ab' = ab /\ se.vs_returndata = te.vs_returndata /\
            LIST_REL (request_agree_except D) se.vs_requests te.vs_requests
        | _ => F)
        (\k. step_inst k X ivk s)
        (\k. step_inst k X' ivk' t)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac fmp_stretch_invoke_splice_sites >> impl_tac >- (asm_rewrite_tac[]) >> strip_tac >>
  qx_gen_tac `D1` >> strip_tac >>
  irule runs_rel_strengthen >>
  qpat_assum `!D. _ ==> runs_rel _ _ _` (qspec_then `D1` mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (irule_at Any) >>
  qx_genl_tac [`ks`, `kt`] >> BETA_TAC >>
  Cases_on `step_inst ks X ivk s` >>
  Cases_on `step_inst kt X' ivk' t` >> simp[] >> metis_tac[]
QED
