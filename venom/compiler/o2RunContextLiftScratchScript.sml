Theory o2RunContextLiftScratch
Ancestors
  ptrDiscipline decodeStopReach contextCodegenRel contextCodegenRelProps
  venomExecSemantics venomInstProofs venomExecProofs venomExecProps venomState
  venomInst o1PassLift o1PassContract stateFrame stateEquivProps
  list finite_map option passSimulationDefs ptrSafeRun reachableFnSim unitTransformDefs stateEquiv
Libs
  o2RunStageTermsLib

open o2RunStageTermsLib

Theorem lift_source_run_reach[local]:
  (!fuel ctx inst s. !vs0 stk PG G tn fn.
    frame_reachable retaint vs0 ctx stk PG G tn fn inst s /\ active_inst fn inst s ==>
    (!t next. ~is_terminator inst.inst_opcode /\
      step_inst fuel ctx inst s = OK t /\
      active_inst fn next (t with vs_inst_idx := SUC s.vs_inst_idx) ==>
      ?PG' G' tn'. frame_reachable retaint vs0 ctx stk PG' G' tn' fn next
        (t with vs_inst_idx := SUC s.vs_inst_idx)) /\
    (!ret t. step_inst fuel ctx inst s = IntRet ret t ==>
      ?PG' G' tn' ri u n. frame_reachable retaint vs0 ctx stk PG' G' tn' fn ri u /\
        active_inst fn ri u /\ step_inst n ctx ri u = IntRet ret t)) /\
  (!fuel ctx bb s. !vs0 stk PG G tn fn inst.
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME inst /\
    frame_reachable retaint vs0 ctx stk PG G tn fn inst s ==>
    (!t s1 next. exec_block fuel ctx bb s = OK t /\ ~t.vs_halted /\
      enters_block fn t s1 /\ active_inst fn next s1 ==>
      ?PG' G' tn'. frame_reachable retaint vs0 ctx stk PG' G' tn' fn next s1) /\
    (!ret t. exec_block fuel ctx bb s = IntRet ret t ==>
      ?PG' G' tn' ri u n. frame_reachable retaint vs0 ctx stk PG' G' tn' fn ri u /\
        active_inst fn ri u /\ step_inst n ctx ri u = IntRet ret t)) /\
  (!fuel ctx fn s. !vs0 stk.
    (!s1 inst. enters_block fn s s1 /\ active_inst fn inst s1 ==>
      ?PG G tn. frame_reachable retaint vs0 ctx stk PG G tn fn inst s1) ==>
    !ret t. run_blocks fuel ctx fn s = IntRet ret t ==>
      ?PG' G' tn' ri u n. frame_reachable retaint vs0 ctx stk PG' G' tn' fn ri u /\
        active_inst fn ri u /\ step_inst n ctx ri u = IntRet ret t)
Proof
  ho_match_mp_tac run_defs_ind >> rpt conj_tac
  >- suspend "step"
  >- suspend "block"
  >> suspend "run"
QED

Resume lift_source_run_reach[step]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- suspend "invoke" >>
  conj_tac
  >- (rpt strip_tac >> metis_tac[frame_reachable_next]) >>
  rpt strip_tac >> metis_tac[]
QED

Resume lift_source_run_reach[invoke]:
  conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
      once_rewrite_tac[step_inst_def] >> simp[] >> strip_tac >>
      gvs[AllCaseEqs()] >>
      first_x_assum (qspecl_then [`vs0`,
        `<| cf_fn := fn; cf_inst := inst; cf_state := s;
            cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |> :: stk`] mp_tac) >>
      (impl_tac >- (rpt strip_tac >> metis_tac[frame_reachable_call])) >>
      strip_tac >> drule frame_reachable_ret >> simp[] >>
      disch_then drule >> disch_then drule >>
      disch_then (qspec_then `next` mp_tac) >> simp[] >> metis_tac[]) >>
  rpt strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = IntRet _ _` mp_tac >>
  once_rewrite_tac[step_inst_def] >> simp[] >>
  strip_tac >> gvs[AllCaseEqs()]
QED

Resume lift_source_run_reach[block]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `active_inst fn inst s` by (irule lookup_instruction_active >> simp[]) >>
  conj_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `exec_block _ _ _ _ = _` mp_tac >>
  once_rewrite_tac[exec_block_def] >> simp[] >>
  Cases_on `step_inst fuel ctx inst s` >> simp[] >> strip_tac >> gvs[]
  >>~- ([`step_inst fuel ctx inst s = OK u`], suspend "block_ok")
  >> qpat_x_assum `!inst s''. _` kall_tac >> metis_tac[]
QED
Resume lift_source_run_reach[block_ok]:
  markerLib.RESUME_TAC >> rpt strip_tac >>
  rename1 `step_inst fuel ctx inst s = OK u` >>
  Cases_on `is_terminator inst.inst_opcode` >> gvs[]
  >>~- ([`(if u.vs_halted then Halt u else OK u) = IntRet ret t`],
    Cases_on `u.vs_halted` >> gvs[])
  >>~- ([`(if u.vs_halted then Halt u else OK u) = OK t`],
    Cases_on `u.vs_halted` >> gvs[] >> metis_tac[frame_reachable_block]) >>
  (Cases_on `get_instruction bb (SUC s.vs_inst_idx)`
   >- (qpat_x_assum `exec_block _ _ _ _ = _` mp_tac >>
       once_rewrite_tac[exec_block_def] >> simp[])) >>
  rename1 `get_instruction bb (SUC s.vs_inst_idx) = SOME ni` >>
  drule_all venomInstProofsTheory.step_preserves_control_flow >> strip_tac >>
  `active_inst fn ni (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (irule lookup_instruction_active >> simp[]) >>
  `?PG1 G1 tn1. frame_reachable retaint vs0 ctx stk PG1 G1 tn1 fn ni
      (u with vs_inst_idx := SUC s.vs_inst_idx)` by metis_tac[] >>
  metis_tac[]
QED
Resume lift_source_run_reach[run]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `run_blocks _ _ _ _ = _` mp_tac >>
  once_rewrite_tac[run_blocks_def] >>
  Cases_on `fuel` >> simp[] >> strip_tac >> gvs[AllCaseEqs()] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs >>
  gvs[] >>
  rename1 `eval_phis s bb.bb_instructions = OK sp` >>
  `enters_block fn s (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
    (simp[enters_block_def] >> metis_tac[]) >>
  drule eval_phis_preserves_current_bb >> strip_tac >>
  (Cases_on `get_instruction bb (phi_prefix_length bb.bb_instructions)`
   >- (qpat_x_assum `exec_block _ _ _ _ = _` mp_tac >>
       once_rewrite_tac[exec_block_def] >> simp[])) >>
  rename1 `get_instruction bb (phi_prefix_length bb.bb_instructions) = SOME head` >>
  `active_inst fn head (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
    (irule lookup_instruction_active >> simp[]) >>
  `?PG G tn. frame_reachable retaint vs0 ctx stk PG G tn fn head
      (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by metis_tac[]
  >>~- ([`run_blocks n ctx fn s'' = IntRet ret t`],
    `!s1 inst. enters_block fn s'' s1 /\ active_inst fn inst s1 ==>
       ?PG G tn. frame_reachable retaint vs0 ctx stk PG G tn fn inst s1` by
      (rpt strip_tac >> metis_tac[]) >> metis_tac[]) >>
  metis_tac[]
QED
Finalise lift_source_run_reach[local]

fun lift_same_cursor s t = ``
  ^t.vs_vars = ^s.vs_vars /\ ^t.vs_current_bb = ^s.vs_current_bb /\
  ^t.vs_inst_idx = ^s.vs_inst_idx /\ ^t.vs_prev_bb = ^s.vs_prev_bb``;

fun lift_step_result r r' = ``
  case (^r, ^r') of
    (OK u, OK v) => Q u v /\ ^(lift_same_cursor ``u:venom_state`` ``v:venom_state``)
  | _ => ^(res_rel r r')``;

fun lift_output_fold s =
  ``FOLDL (\st (x,v). update_var x v st) ^s pairs``;

Theorem lift_fold_same_cursor[local]:
  !s t. ^(lift_same_cursor ``s:venom_state`` ``t:venom_state``) ==>
  ^(lift_same_cursor (lift_output_fold ``s:venom_state``) (lift_output_fold ``t:venom_state``))
Proof
  Induct_on `pairs` >> simp[] >>
  rpt gen_tac >> PairCases_on `h` >> strip_tac >>
  first_x_assum irule >> simp[venomStateTheory.update_var_def]
QED

Theorem lift_bind_same_cursor[local]:
  ^(lift_same_cursor ``s:venom_state`` ``t:venom_state``) /\
  bind_outputs outs vals s = SOME u ==>
  ?v. bind_outputs outs vals t = SOME v /\ ^(lift_same_cursor ``u:venom_state`` ``v:venom_state``)
Proof
  simp[bind_outputs_def, AllCaseEqs()] >> metis_tac[lift_fold_same_cursor]
QED

Theorem lift_result_trans[local]:
  (!u v w. Q u v /\ Q v w ==> Q u w) /\
  ^(res_rel ``x:exec_result`` ``y:exec_result``) /\
  ^(res_rel ``y:exec_result`` ``z:exec_result``) ==>
  ^(res_rel ``x:exec_result`` ``z:exec_result``)
Proof
  Cases_on `x` >> Cases_on `y` >> Cases_on `z` >> simp[] >>
  metis_tac[]
QED

Theorem lift_result_terminates[local]:
  ^(res_rel ``x:exec_result`` ``y:exec_result``) ==> terminates y
Proof
  Cases_on `x` >> Cases_on `y` >> simp[terminates_def]
QED

(* Raw execution and the function-pair step use the same caller. Only a
   callee return can change the state at which the caller resumes. *)
val lift_same_caller_return = ``
  (!outs ret t e e' u v.
     Q e e' /\
     bind_outputs outs ret.iret_values
       (adopt_return_fmp ret (merge_callee_state t e)) = SOME u /\
     bind_outputs outs ret.iret_values
       (adopt_return_fmp ret (merge_callee_state t e')) = SOME v ==>
     Q u v)``;

Theorem lift_invoke_result[local]:
  ^lift_same_caller_return /\
  ^(res_rel ``r:exec_result`` ``r':exec_result``) /\
  terminates (invoke_result outs s r) ==>
  ^(lift_step_result ``invoke_result outs s r`` ``invoke_result outs s r'``)
Proof
  Cases_on `r` >> Cases_on `r'` >>
  simp[invoke_result_def, terminates_def] >>
  rpt strip_tac >> gvs[] >>
  rename1 `Q e e'` >>
  rename1 `bind_outputs outs ret.iret_values (adopt_return_fmp ret (merge_callee_state s e))` >>
  Cases_on `bind_outputs outs ret.iret_values
             (adopt_return_fmp ret (merge_callee_state s e))`
  >- gvs[terminates_def] >>
  `^(lift_same_cursor
       ``adopt_return_fmp ret (merge_callee_state s e)``
       ``adopt_return_fmp ret (merge_callee_state s e')``)` by
    (Cases_on `ret.iret_adopt_fmp` >> simp[adopt_return_fmp_def, merge_callee_state_def]) >>
  drule_all lift_bind_same_cursor >>
  disch_then (qx_choose_then `v` strip_assume_tac) >>
  simp[] >> metis_tac[]
QED

fun lift_entry_reach f t = ``
  !entered at_inst. enters_block ^f ^t entered /\ active_inst ^f at_inst entered ==>
    ?stk PG G tn. frame_reachable retaint vs C stk PG G tn ^f at_inst entered``;

fun lift_call_agree n m = ``
  !nm f cs. lookup_function nm C.ctx_functions = SOME f /\
    E f cs /\ fn_entry_state f cs /\ ^(lift_entry_reach ``f:ir_function`` ``cs:venom_state``) /\
    terminates (run_blocks ^n C f cs) ==>
    ?g. lookup_function nm C'.ctx_functions = SOME g /\ fn_entry_label g = fn_entry_label f /\
      ^(res_rel ``run_blocks ^n C f cs`` ``run_blocks ^m C' g cs``)``;

Theorem lift_step_agree[local]:
  ^(lift_call_agree ``n:num`` ``m:num``) /\
  ^(lift_cover ``E:ir_function -> venom_state -> bool``) /\
  ^lift_same_caller_return /\ (!s. Q s s) /\
  frame_reachable retaint vs C stk PG G tn f i s /\ active_inst f i s /\
  terminates (step_inst n C i s) ==>
  ^(lift_step_result ``step_inst n C i s`` ``step_inst m C' i s``)
Proof
  strip_tac >>
  Cases_on `i.inst_opcode = INVOKE`
  >- suspend "invoke" >>
  gvs[step_inst_non_invoke] >>
  Cases_on `step_inst_base i s` >> gvs[terminates_def]
QED

Resume lift_step_agree[invoke]:
  drule_all (SIMP_RULE bool_ss []
    (Q.INST [`r` |-> `step_inst k C i s`] ld_terminating_invoke_inversion)) >>
  disch_then (qx_choose_then `callee_name` (qx_choose_then `ops`
    (qx_choose_then `callee` (qx_choose_then `args`
      (qx_choose_then `cs` (fn th => MAP_EVERY assume_tac
        (List.take (CONJUNCTS th, 5)))))))) >>
  `E callee cs` by metis_tac[frame_reachable_unguarded] >>
  `fn_entry_state callee cs` by metis_tac[setup_callee_fn_entry_state] >>
  `^(lift_entry_reach ``callee:ir_function`` ``cs:venom_state``)` by
    (rpt strip_tac >> metis_tac[frame_reachable_call]) >>
  qpat_assum `!nm f cs. lookup_function nm C.ctx_functions = SOME f /\ _ ==> _`
    (qspecl_then [`callee_name`, `callee`, `cs`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `g` strip_assume_tac) >>
  `setup_callee g args s = SOME cs` by metis_tac[setup_callee_entry_label] >>
  `step_inst n C i s = invoke_result i.inst_outputs s (run_blocks n C callee cs)` by
    simp[Once step_inst_def, invoke_result_def] >>
  `step_inst m C' i s = invoke_result i.inst_outputs s (run_blocks m C' g cs)` by
    simp[Once step_inst_def, invoke_result_def] >>
  `terminates (invoke_result i.inst_outputs s (run_blocks n C callee cs))` by
    metis_tac[] >>
  asm_rewrite_tac[] >> irule lift_invoke_result >> asm_rewrite_tac[]
QED
Finalise lift_step_agree[local]

fun lift_block_agree n m = ``
  !f s. MEM f C.ctx_functions /\ ^(lift_entry_reach ``f:ir_function`` ``s:venom_state``) /\
    terminates (run_blocks ^n C f s) ==>
    ^(res_rel ``run_blocks ^n C f s`` ``run_blocks ^m C' f s``)``;

fun lift_frame_congr m = ``
  !fn t t'.
    MEM fn C.ctx_functions /\ Q t t' /\ ^(lift_same_cursor ``t:venom_state`` ``t':venom_state``) /\
    terminates (frame_run ^m C' fn t) ==>
    ^(res_rel ``frame_run ^m C' fn t`` ``frame_run ^m C' fn t'``)``;

val lift_equal_cursor_updates = ``
  !s s' x b i p. Q s s' ==>
     Q (s with <|vs_vars := x; vs_current_bb := b; vs_inst_idx := i; vs_prev_bb := p|>)
       (s' with <|vs_vars := x; vs_current_bb := b; vs_inst_idx := i; vs_prev_bb := p|>)``;

(* Within a block both contexts read the same instruction stream. A jump
   uses the comparison at lesser block fuel, and an INVOKE uses the
   comparison at lesser call fuel. *)
Theorem lift_block_run[local]:
  ^(lift_block_agree ``n:num`` ``m:num``) /\
  ^(lift_call_agree ``n:num`` ``m:num``) /\
  ^(lift_cover ``E:ir_function -> venom_state -> bool``) /\
  ^lift_same_caller_return /\ ^(lift_frame_congr ``m:num``) /\
  ^lift_equal_cursor_updates /\ (!s. Q s s) /\
  (!u v w. Q u v /\ Q v w ==> Q u w) /\ MEM f C.ctx_functions ==>
  !s. lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
      (!i. active_inst f i s ==> ?stk PG G tn. frame_reachable retaint vs C stk PG G tn f i s) /\
      terminates (block_run n C f bb s) ==>
      ^(res_rel ``block_run n C f bb s`` ``block_run m C' f bb s``)
Proof
  strip_tac >>
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt strip_tac >>
  Cases_on `get_instruction bb s.vs_inst_idx`
  >- (`block_run n C f bb s = Error "block not terminated"` by
        simp[block_run_def, Once exec_block_def] >>
      gvs[terminates_def]) >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  `active_inst f i s` by metis_tac[lookup_instruction_active] >>
  `?stk PG G tn. frame_reachable retaint vs C stk PG G tn f i s` by metis_tac[] >>
  `terminates (step_inst n C i s)` by metis_tac[block_run_head, terminates_not_error] >>
  Cases_on `is_terminator i.inst_opcode`
  >- suspend "jump" >>
  `^(lift_step_result ``step_inst n C i s`` ``step_inst m C' i s``)` by
    (irule lift_step_agree >> asm_rewrite_tac[] >>
     qexistsl_tac [`E`, `G`, `PG`, `f`, `retaint`, `stk`, `tn`, `vs`] >>
     asm_rewrite_tac[]) >>
  qpat_x_assum `^(lift_step_result ``step_inst n C i s`` ``step_inst m C' i s``)` mp_tac >>
  Cases_on `step_inst n C i s` >> Cases_on `step_inst m C' i s` >>
  simp[] >> strip_tac
  >- suspend "next" >>
  `exec_block n C bb s = step_inst n C i s` by simp[Once exec_block_def] >>
  `exec_block m C' bb s = step_inst m C' i s` by simp[Once exec_block_def] >>
  simp[block_run_def]
QED

Resume lift_block_run[jump]:
  `i.inst_opcode <> INVOKE` by (strip_tac >> gvs[is_terminator_def]) >>
  `step_inst m C' i s = step_inst n C i s` by simp[step_inst_non_invoke] >>
  Cases_on `step_inst n C i s`
  >- suspend "jump_ok"
  >>~- ([`step_inst n C i s = Error _`],
    qpat_x_assum `terminates (Error _)` mp_tac >> simp[terminates_def]) >>
  `exec_block n C bb s = step_inst n C i s` by simp[Once exec_block_def] >>
  `exec_block m C' bb s = step_inst m C' i s` by simp[Once exec_block_def] >>
  simp[block_run_def]
QED

Resume lift_block_run[jump_ok]:
  rename1 `step_inst n C i s = OK u` >>
  Cases_on `u.vs_halted`
  >- (`exec_block n C bb s = Halt u` by simp[Once exec_block_def] >>
      `exec_block m C' bb s = Halt u` by simp[Once exec_block_def] >>
      simp[block_run_def]) >>
  `block_run n C f bb s = run_blocks n C f u /\
   block_run m C' f bb s = run_blocks m C' f u` by
    metis_tac[block_run_terminator] >>
  `^(lift_entry_reach ``f:ir_function`` ``u:venom_state``)` by
    (rpt strip_tac >>
     qexistsl_tac [`stk`, `PG`, `entry_prov f u G`, `entry_taint_vars f u tn`] >>
     irule frame_reachable_block >> asm_rewrite_tac[] >>
     qexistsl_tac [`n`, `i`, `s`] >> asm_rewrite_tac[]) >>
  qpat_assum `^(lift_block_agree ``n:num`` ``m:num``)`
    (qspecl_then [`f`, `u`] mp_tac) >>
  fs[]
QED

Resume lift_block_run[next]:
  rename1 `Q u dst` >>
  qabbrev_tac `u' = u with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `dst' = dst with vs_inst_idx := SUC s.vs_inst_idx` >>
  `(u with <|vs_vars := u.vs_vars; vs_current_bb := u.vs_current_bb;
              vs_inst_idx := SUC s.vs_inst_idx; vs_prev_bb := u.vs_prev_bb|>) = u'` by
    simp[Abbr `u'`, venomStateTheory.venom_state_component_equality] >>
  `(dst with <|vs_vars := u.vs_vars; vs_current_bb := u.vs_current_bb;
                vs_inst_idx := SUC s.vs_inst_idx; vs_prev_bb := u.vs_prev_bb|>) = dst'` by
    simp[Abbr `dst'`, venomStateTheory.venom_state_component_equality] >>
  `Q u' dst'` by
    (qpat_x_assum `!s s' x b i p. Q s s' ==> _`
       (qspecl_then [`u`, `dst`, `u.vs_vars`, `u.vs_current_bb`,
                     `SUC s.vs_inst_idx`, `u.vs_prev_bb`] mp_tac) >>
     asm_rewrite_tac[]) >>
  `^(lift_same_cursor ``u':venom_state`` ``dst':venom_state``)` by fs[Abbr `u'`, Abbr `dst'`] >>
  `u.vs_current_bb = s.vs_current_bb` by
    metis_tac[venomInstProofsTheory.step_preserves_control_flow] >>
  `lookup_block u'.vs_current_bb f.fn_blocks = SOME bb /\
   lookup_block dst'.vs_current_bb f.fn_blocks = SOME bb` by
    fs[Abbr `u'`, Abbr `dst'`] >>
  `block_run n C f bb s = block_run n C f bb u' /\
   block_run m C' f bb s = block_run m C' f bb dst'` by
    metis_tac[block_run_step, markerTheory.Abbrev_def] >>
  `LENGTH bb.bb_instructions - u'.vs_inst_idx <
    LENGTH bb.bb_instructions - s.vs_inst_idx` by
    fs[Abbr `u'`, get_instruction_def, AllCaseEqs()] >>
  `!j. active_inst f j u' ==> ?stk PG G tn. frame_reachable retaint vs C stk PG G tn f j u'` by
    (rpt strip_tac >>
     drule (cj 1 lift_source_run_reach) >> simp[] >>
     disch_then (qspec_then `n` (qspecl_then [`u`, `j`] mp_tac o CONJUNCT1)) >>
     simp[Abbr `u'`] >>
     disch_then (qx_choose_then `Pj` (qx_choose_then `Gj`
       (qx_choose_then `tj` assume_tac))) >>
     qexistsl_tac [`stk`, `Pj`, `Gj`, `tj`] >> asm_rewrite_tac[]) >>
  `^(res_rel ``block_run n C f bb u'`` ``block_run m C' f bb u'``)` by
    (qpat_x_assum `!y. _ < _ ==> _` (qspec_then `u'.vs_inst_idx` mp_tac) >>
     impl_tac >- metis_tac[] >>
     disch_then (qspec_then `u'` mp_tac) >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  `terminates (frame_run m C' f u')` by
    (simp[frame_run_def] >> metis_tac[lift_result_terminates]) >>
  `^(res_rel ``block_run m C' f bb u'`` ``block_run m C' f bb dst'``)` by
    (qpat_x_assum `!fn t t'. MEM fn C.ctx_functions /\ _ ==> _`
       (qspecl_then [`f`, `u'`, `dst'`] mp_tac) >>
     impl_tac >- asm_rewrite_tac[] >>
     simp[frame_run_def]) >>
  `^(res_rel ``block_run n C f bb u'`` ``block_run m C' f bb dst'``)` by
    (irule lift_result_trans >> asm_rewrite_tac[] >>
     qexists_tac `block_run m C' f bb u'` >> asm_rewrite_tac[]) >>
  qpat_x_assum `^(res_rel ``block_run n C f bb u'`` ``block_run m C' f bb dst'``)` mp_tac >>
  simp[]
QED
Finalise lift_block_run[local]

Theorem lift_terminating_block_entry[local]:
  terminates (run_blocks (SUC n) C f s) ==>
  ?u bb i. enters_block f s u /\ lookup_block u.vs_current_bb f.fn_blocks = SOME bb /\
           get_instruction bb u.vs_inst_idx = SOME i /\
           run_blocks (SUC n) C f s = block_run n C f bb u /\
           run_blocks (SUC m) C' f s = block_run m C' f bb u
Proof
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks`
  >- simp[run_blocks_unfold, terminates_def] >>
  rename1 `lookup_block s.vs_current_bb f.fn_blocks = SOME bb` >>
  qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs
  >>~- ([`eval_phis s bb.bb_instructions = Error _`],
    simp[run_blocks_unfold, run_block_def, terminates_def]) >>
  rename1 `eval_phis s bb.bb_instructions = OK sp` >>
  qabbrev_tac `u = sp with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  `run_blocks (SUC n) C f s = block_run n C f bb u /\
   run_blocks (SUC m) C' f s = block_run m C' f bb u` by
    metis_tac[run_blocks_block_run, markerTheory.Abbrev_def] >>
  strip_tac >>
  Cases_on `get_instruction bb u.vs_inst_idx`
  >- (`block_run n C f bb u = Error "block not terminated"` by
        simp[block_run_def, Once exec_block_def] >>
      qpat_x_assum `terminates (run_blocks (SUC n) C f s)` mp_tac >>
      simp[terminates_def]) >>
  rename1 `get_instruction bb u.vs_inst_idx = SOME head_inst` >>
  qexistsl_tac [`u`, `bb`, `head_inst`] >>
  asm_rewrite_tac[] >>
  simp[Abbr `u`, enters_block_def] >>
  metis_tac[eval_phis_preserves_current_bb]
QED

val lift_function_pair = ``
  \fn fn'. fn'.fn_name = fn.fn_name /\ fn_entry_label fn' = fn_entry_label fn /\
    !s fuel. E fn s /\ fn_entry_state fn s /\ terminates (run_blocks fuel C' fn s) ==>
      ^(res_rel ``run_blocks fuel C' fn s`` ``run_blocks (fm (fuel:num)) C' fn' s``)``;

Theorem lift_run_blocks_with_calls[local]:
  ^(lift_hyps (res_rel ``run_blocks fuel C' fn s`` ``run_blocks (fm (fuel:num)) C' fn' s``)) /\
  (!n. n <= fm n) ==>
  !n. ^(lift_block_agree ``n:num`` ``lift_fuel fm n``) /\
      ^(lift_call_agree ``n:num`` ``lift_fuel fm n``)
Proof
  strip_tac >>
  `^lift_same_caller_return` by
    (rpt strip_tac >>
     qpat_x_assum `!outs ret t t' e e' r r'. Q t t' /\ _ ==> _`
       (qspecl_then [`outs`, `ret`, `t`, `t`, `e`, `e'`, `u`, `v`] mp_tac) >>
     asm_rewrite_tac[]) >>
  Induct_on `n`
  >- (conj_tac >> simp[Once run_blocks_def, terminates_def]) >>
  qpat_x_assum
    `^(lift_block_agree ``n:num`` ``lift_fuel fm n``) /\
     ^(lift_call_agree ``n:num`` ``lift_fuel fm n``)` strip_assume_tac >>
  `^(lift_block_agree ``SUC n`` ``SUC (lift_fuel fm n)``)` by
    (rpt gen_tac >> strip_tac >>
     drule (Q.INST [`m` |-> `lift_fuel fm n`] lift_terminating_block_entry) >>
     disch_then (qspecl_then [`fm`, `C'`] (qx_choose_then `u`
       (qx_choose_then `bb` (qx_choose_then `head_inst` strip_assume_tac)))) >>
     `^(lift_frame_congr ``lift_fuel fm n``)` by
       (rpt gen_tac >> strip_tac >>
        qpat_x_assum `!fn t t' fuel. (MEM fn _ \/ _) /\ _ ==> _`
          (qspecl_then [`fn`, `t`, `t'`, `lift_fuel fm n`] mp_tac) >>
        asm_rewrite_tac[]) >>
     `!i. active_inst f i u ==> ?stk PG G tn. frame_reachable retaint vs C stk PG G tn f i u` by
       (gen_tac >> qpat_x_assum `^(lift_entry_reach ``f:ir_function`` ``s:venom_state``)`
         (qspecl_then [`u`, `i`] mp_tac) >> asm_rewrite_tac[]) >>
     `terminates (block_run n C f bb u)` by metis_tac[] >>
     asm_rewrite_tac[] >> irule lift_block_run >> asm_rewrite_tac[] >>
     qexistsl_tac [`E`, `retaint`, `vs`] >> asm_rewrite_tac[]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_x_assum `^(lift_block_agree ``SUC n`` ``SUC (lift_fuel fm n)``)`
        (qspecl_then [`f`, `s`] mp_tac) >>
      impl_tac >- asm_rewrite_tac[] >>
      strip_tac >>
      `run_blocks (lift_fuel fm (SUC n)) C' f s =
       run_blocks (SUC (lift_fuel fm n)) C' f s` by
        (irule run_blocks_terminates_mono >> simp[lift_fuel_def] >>
         qpat_assum `^(res_rel ``run_blocks (SUC n) C f s``
                          ``run_blocks (SUC (lift_fuel fm n)) C' f s``)`
           (ACCEPT_TAC o MATCH_MP lift_result_terminates)) >>
      asm_rewrite_tac[]) >>
  rpt gen_tac >> strip_tac >>
  `MEM f C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `^(res_rel ``run_blocks (SUC n) C f cs``
             ``run_blocks (SUC (lift_fuel fm n)) C' f cs``)` by
    (qpat_x_assum `^(lift_block_agree ``SUC n`` ``SUC (lift_fuel fm n)``)`
       (qspecl_then [`f`, `cs`] mp_tac) >> asm_rewrite_tac[]) >>
  `terminates (run_blocks (SUC (lift_fuel fm n)) C' f cs)` by
    qpat_assum `^(res_rel ``run_blocks (SUC n) C f cs``
                          ``run_blocks (SUC (lift_fuel fm n)) C' f cs``)`
      (ACCEPT_TAC o MATCH_MP lift_result_terminates) >>
  `OPTREL ^lift_function_pair (lookup_function nm C.ctx_functions)
                                (lookup_function nm C'.ctx_functions)` by
    (irule list_rel_lookup_function >> simp[]) >>
  qpat_x_assum `OPTREL _ _ _` mp_tac >>
  Cases_on `lookup_function nm C'.ctx_functions` >>
  asm_rewrite_tac[optionTheory.OPTREL_THM] >> BETA_TAC >>
  strip_tac >>
  rename1 `fn_entry_label g = fn_entry_label f` >>
  qexists_tac `g` >> asm_rewrite_tac[lift_fuel_def] >>
  irule lift_result_trans >> asm_rewrite_tac[] >>
  qexists_tac `run_blocks (SUC (lift_fuel fm n)) C' f cs` >>
  asm_rewrite_tac[] >>
  qpat_x_assum `!s fuel. E f s /\ _ ==> _`
    (qspecl_then [`cs`, `SUC (lift_fuel fm n)`] mp_tac) >>
  asm_rewrite_tac[]
QED

(* The same lift keeping Q at every result, as fn_bisim_fuel_run_context_frame
   does for equal frames; run_context_lift_general follows from it by the
   Halt conjunct of the antecedents.  It is meant to supply the revert_in
   clause of le_run_stage and cse_run_stage, at fm = I (lift_fuel_I), and
   of any later instance; each needs its Q to fix vs_returndata.
   rta_run_stage needs no Q of its own: with its per-function slot as
   fn_bisim_fuel I, the landed fn_bisim_fuel_run_context_frame and
   frame_result_rel_revert_payload give its clause. *)
Theorem run_context_lift_general_frame:
  ^(lift_hyps (res_rel ``run_blocks fuel C' fn s`` ``run_blocks (fm (fuel:num)) C' fn' s``)) /\
  (!n. n <= fm n) ==>
  ^(res_rel ``run_context fuel C vs`` ``run_context (lift_fuel fm fuel) C' vs``)
Proof
  strip_tac >>
  `^(lift_call_agree ``fuel:num`` ``lift_fuel fm fuel``)` by
    (mp_tac lift_run_blocks_with_calls >>
     impl_tac >- asm_rewrite_tac[] >>
     disch_then (qspec_then `fuel` (ACCEPT_TAC o CONJUNCT2))) >>
  Cases_on `C.ctx_entry`
  >- (qpat_x_assum `terminates (run_context fuel C vs)` mp_tac >>
      simp[run_context_def, terminates_def]) >>
  rename1 `C.ctx_entry = SOME name` >>
  Cases_on `lookup_function name C.ctx_functions`
  >- (qpat_x_assum `terminates (run_context fuel C vs)` mp_tac >>
      simp[run_context_def, terminates_def]) >>
  rename1 `lookup_function name C.ctx_functions = SOME f` >>
  Cases_on `fn_entry_label f`
  >- (qpat_x_assum `terminates (run_context fuel C vs)` mp_tac >>
      simp[run_context_def, run_function_def, terminates_def]) >>
  rename1 `fn_entry_label f = SOME lbl` >>
  qabbrev_tac
    `cs = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  `E f cs` by
    (qpat_x_assum `!name fn lbl. _ ==> E fn
      (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)`
      (qspecl_then [`name`, `f`, `lbl`] mp_tac) >> simp[Abbr `cs`]) >>
  `fn_entry_state f cs` by
    (simp[Abbr `cs`] >> irule context_fn_entry_state >> asm_rewrite_tac[]) >>
  `^(lift_entry_reach ``f:ir_function`` ``cs:venom_state``)` by
    (simp[Abbr `cs`] >> rpt strip_tac >>
     qexistsl_tac [`[]`, `[]`, `FEMPTY`, `entry_taint`] >>
     irule frame_reachable_entry >> rpt conj_tac
     >- (qexists_tac `name` >> asm_rewrite_tac[])
     >- first_assum ACCEPT_TAC >>
     qexists_tac `lbl` >> asm_rewrite_tac[]) >>
  `run_context fuel C vs = run_blocks fuel C f cs` by
    simp[run_context_def, run_function_def, Abbr `cs`] >>
  qpat_x_assum `^(lift_call_agree ``fuel:num`` ``lift_fuel fm fuel``)`
    (qspecl_then [`name`, `f`, `cs`] mp_tac) >>
  impl_tac >- (asm_rewrite_tac[] >>
               qpat_x_assum `terminates (run_context fuel C vs)` mp_tac >>
               asm_rewrite_tac[]) >>
  disch_then (qx_choose_then `g` strip_assume_tac) >>
  `run_context (lift_fuel fm fuel) C' vs = run_blocks (lift_fuel fm fuel) C' g cs` by
    simp[run_context_def, run_function_def, Abbr `cs`] >>
  asm_rewrite_tac[]
QED

(* The lift at a fuel map fm.  The landed fn_bisim_fuel_run_context is the
   instance Q = (\s s'. execution_frame s' = execution_frame s),
   E = (\fn s. T): fn_bisim_fuel fm at ctx := C' is the per-function
   relation (res_rel at that Q is frame_result_rel_def); the coverage is
   trivial; equal frames with equal variables and position are equal
   states, which gives the congruence, the update and transitivity;
   setup_callee and the return merge keep equal frames, the return taking
   from the callee's end state only fields the frame keeps; and
   dead_result_rel holds at equal Halt frames. *)
Theorem run_context_lift_general:
  ^(lift_hyps (res_rel ``run_blocks fuel C' fn s`` ``run_blocks (fm (fuel:num)) C' fn' s``)) /\
  (!n. n <= fm n) ==>
  dead_result_rel D (run_context fuel C vs)
    (run_context (lift_fuel fm fuel) C' vs)
Proof
  strip_tac >> mp_tac run_context_lift_general_frame >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `!fuel v t. run_context fuel C vs <> IntRet v t`
    (qspec_then `fuel` mp_tac) >>
  Cases_on `run_context fuel C vs` >>
  Cases_on `run_context (lift_fuel fm fuel) C' vs` >>
  simp[] >>
  simp[dead_result_rel_def]
QED

Theorem frame_run_not_ok:
  frame_run n C fn t <> OK u
Proof
  simp[frame_run_def, block_run_def] >>
  Cases_on `lookup_block t.vs_current_bb fn.fn_blocks` >> simp[] >>
  Cases_on `exec_block n C x t` >> simp[] >>
  IF_CASES_TAC >> simp[run_blocks_not_OK]
QED

(* The landed frame bisimulation supplies the generalized lift's premises. *)
fun frame_instance t =
  subst [``Q:venom_state -> venom_state -> bool`` |->
           ``\(s:venom_state) t. execution_frame t = execution_frame s``,
         ``E:ir_function -> venom_state -> bool`` |->
           ``\(fn:ir_function) (s:venom_state). T``] t;

Theorem run_context_lift_frame_hyps:
  LIST_REL (fn_bisim_fuel fm) C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\
  (!fuel v t. run_context fuel C vs <> IntRet v t) /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  terminates (run_context fuel C vs) ==>
  ^(frame_instance (lift_hyps
     (res_rel ``run_blocks fuel C' fn s`` ``run_blocks (fm (fuel:num)) C' fn' s``)))
Proof
  PURE_REWRITE_TAC [BETA_THM, GSYM frame_result_rel_def] >>
  strip_tac >> ASM_REWRITE_TAC [] >> simp[] >> rpt conj_tac
  >- (irule LIST_REL_mono >> goal_assum (drule_at Any) >>
      simp[fn_bisim_fuel_def] >> rpt strip_tac >>
      first_x_assum drule_all >> strip_tac >>
      Cases_on `run_blocks fuel' C' x s` >>
      Cases_on `run_blocks (fm fuel') C' y s` >>
      gvs[frame_result_rel_def])
  >- (rpt strip_tac >>
      rename1 `terminates (frame_run n C' fn t)` >>
      `t' = t` by
        simp[execution_frame_def, venomStateTheory.venom_state_component_equality] >>
      gvs[] >> Cases_on `frame_run n C' fn t` >>
      gvs[frame_result_rel_def, terminates_def, frame_run_not_ok])
  >- (rpt strip_tac >>
      `execution_frame t' = execution_frame t` by
        simp[execution_frame_def, venomStateTheory.venom_state_component_equality] >>
      `setup_callee fn args t' = setup_callee fn args t` by
        (irule setup_callee_execution_frame >> asm_rewrite_tac[]) >>
      gvs[])
  >- (rpt strip_tac >>
      `execution_frame e' = execution_frame e` by
        simp[execution_frame_def, venomStateTheory.venom_state_component_equality] >>
      `t' = t` by
        simp[execution_frame_def, venomStateTheory.venom_state_component_equality] >>
      `merge_callee_state t e' = merge_callee_state t e` by
        (irule execution_frame_merge_callee >> asm_rewrite_tac[]) >>
      gvs[]) >>
  rpt strip_tac >> irule unit_result_rel_dead_result_rel >>
  simp[unit_result_rel_def, observable_equiv_def]
QED
