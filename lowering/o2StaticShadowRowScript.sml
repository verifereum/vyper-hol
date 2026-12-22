(*
 * Scratch statements: the static row's step 4 (a static run and its
 * non-static shadow agree visit by visit until a static-write abort, a
 * fact of the Venom semantics) with its GAS-event corollary, and step 3
 * (the entry rows hold at the shadow of a static entry whose run is free
 * of static-write aborts).  Every Theorem whose proof is `cheat` is a
 * statement only.
 *)
Theory o2StaticShadowRow
Ancestors
  o2StaticStageLift staticShadowDefs staticWriteExit gasEvents
  dftGasFromListTraceDefs contextRawReachable ptrDiscipline unitMemInv
  memSafeRun unitTransformDefs lowerDloadDefs venomWf venomExecSemantics
  venomState rich_list staticShadowEntry staticShadowFrame staticShadowRun
  venomInstProofs venomExecProofs staticShadowBase opcodeClass venomCallOracleDefs
  extCallOracle staticShadowReachable requestCutAbortBound requestCutNativeAbortVisit
  dftGasFromListTraceLift dftGasFromListOpenTrace dftGasFromListLookup dftGasFromListLocator
  lowerDloadPtrRawReachable jointRequestCut calleeTransport ptrSafeRun
  readWindowTransport[qualified] dftFinitePacketReachability[qualified]
  oracleExecProps[qualified] passSharedFrame[qualified]
Libs
  stepInstBaseLib

(* Same result constructor, the same abort kind, internal return and
   error, and static_shadow_rel on the states.  An abbreviation, not a
   constant. *)
Overload static_shadow_kind_exact = ``\r r'.
  case r of
    OK s => ?sh. r' = OK sh /\ static_shadow_rel s sh
  | IntRet ir s => ?sh. r' = IntRet ir sh /\ static_shadow_rel s sh
  | Halt s => ?sh. r' = Halt sh /\ static_shadow_rel s sh
  | Abort a s => ?sh. r' = Abort a sh /\ static_shadow_rel s sh
  | Error e => r' = Error e``

(* static_shadow_kind_exact, and both runs have consumed the same number
   of outcomes since s and sh.  An abbreviation, not a constant. *)
Overload static_shadow_run_agree = ``\s sh r r'.
  case r of
    OK s' => ?sh'. r' = OK sh' /\ static_shadow_rel s' sh' /\
      ?k. s'.vs_outcomes = DROP k s.vs_outcomes /\
          sh'.vs_outcomes = DROP k sh.vs_outcomes
  | IntRet ir s' => ?sh'. r' = IntRet ir sh' /\ static_shadow_rel s' sh' /\
      ?k. s'.vs_outcomes = DROP k s.vs_outcomes /\
          sh'.vs_outcomes = DROP k sh.vs_outcomes
  | Halt s' => ?sh'. r' = Halt sh' /\ static_shadow_rel s' sh' /\
      ?k. s'.vs_outcomes = DROP k s.vs_outcomes /\
          sh'.vs_outcomes = DROP k sh.vs_outcomes
  | Abort a s' => ?sh'. r' = Abort a sh' /\ static_shadow_rel s' sh' /\
      ?k. s'.vs_outcomes = DROP k s.vs_outcomes /\
          sh'.vs_outcomes = DROP k sh.vs_outcomes
  | Error e => r' = Error e``

(* The static run's visits are the first visits of the shadow's, with the
   same key, function and instruction and related states. *)
Overload static_shadow_visits_equal = ``LIST_REL
  (\((e,f,i,t):list_visit) (e',f',i',t').
       e = e' /\ f = f' /\ i = i' /\ static_shadow_rel t t')``

Overload static_shadow_visit_prefix = ``\(vs:list_visit list) vs'.
  ?pre rest. vs' = pre ++ rest /\
    static_shadow_visits_equal vs pre``

(* ===== Step 4: the dichotomy ===== *)

(* Before a block can continue, it needs the whole preceding visit list. *)
Overload static_shadow_abort = ``\located C r vh.
  ?i t key fn th. r = Abort ExHalt_abort (halt_state (set_returndata [] t)) /\
        static_write_instruction i t /\
        (located ==> ?f bb. MEM f C.ctx_functions /\
           lookup_block t.vs_current_bb f.fn_blocks = SOME bb /\
           get_instruction bb t.vs_inst_idx = SOME i) /\
        MEM (key,fn,i,th) vh /\ static_shadow_rel t th``

Overload static_shadow_execution = ``\located C s sh r rh vs vh.
  (static_shadow_abort located C r vh /\ static_shadow_visit_prefix vs vh) \/
  (static_shadow_run_agree s sh r rh /\ static_shadow_visits_equal vs vh)``

Theorem static_shadow_bind_outcomes[local]:
  bind_outputs outs vals s = SOME t ==> t.vs_outcomes = s.vs_outcomes
Proof
  `!xs st. (FOLDL (\q (out,v). update_var out v q) st xs).vs_outcomes =
           st.vs_outcomes` by (Induct >> simp[] >> Cases_on `h` >> simp[update_var_def]) >>
  simp[bind_outputs_def, AllCaseEqs()] >> strip_tac >> gvs[]
QED

Theorem static_shadow_invoke_return_agree[local]:
  s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\ static_shadow_rel t th /\
  t.vs_outcomes = DROP k s.vs_outcomes /\ th.vs_outcomes = DROP k sh.vs_outcomes ==>
  static_shadow_run_agree s sh
    (case bind_outputs outs ir.iret_values (adopt_return_fmp ir (merge_callee_state s t)) of
       NONE => Error "invoke: return arity mismatch" | SOME u => OK u)
    (case bind_outputs outs ir.iret_values (adopt_return_fmp ir (merge_callee_state sh th)) of
       NONE => Error "invoke: return arity mismatch" | SOME uh => OK uh)
Proof
  strip_tac >>
  qabbrev_tac `u = adopt_return_fmp ir (merge_callee_state s t)` >>
  qabbrev_tac `uh = adopt_return_fmp ir (merge_callee_state sh th)` >>
  `static_shadow_rel u uh` by
    (simp[Abbr `u`, Abbr `uh`] >>
     irule static_shadow_rel_adopt_return >> irule static_shadow_rel_merge_callee >> simp[]) >>
  `u.vs_call_ctx.cc_static /\ u.vs_outcomes = t.vs_outcomes /\
   uh.vs_outcomes = th.vs_outcomes` by
    (Cases_on `ir.iret_adopt_fmp` >>
     simp[Abbr `u`, Abbr `uh`, adopt_return_fmp_def, merge_callee_state_def]) >>
  Cases_on `bind_outputs outs ir.iret_values u`
  >- (qpat_x_assum `bind_outputs _ _ u = NONE` mp_tac >>
      simp[bind_outputs_def] >> IF_CASES_TAC >> simp[]) >>
  drule_all static_shadow_bind_outputs >> strip_tac >> simp[] >>
  imp_res_tac static_shadow_bind_outcomes >> metis_tac[]
QED

Theorem static_shadow_invoke_execution[local]:
  inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (nm,ops) /\
  lookup_function nm C.ctx_functions = SOME callee /\
  eval_operands ops s = SOME args /\ eval_operands ops sh = SOME args /\
  setup_callee callee args s = SOME c /\ setup_callee callee args sh = SOME ch /\
  s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\
  static_shadow_execution located C c ch (run_blocks fuel C callee c) (run_blocks fuel C callee ch)
    (trace_blocks ((d,inst.inst_id)::p) d fuel C callee c)
    (trace_blocks ((d,inst.inst_id)::p) d fuel C callee ch) ==>
  static_shadow_execution located C s sh (step_inst fuel C inst s) (step_inst fuel C inst sh)
    (((p,d,inst.inst_id),fn,inst,s)::trace_step p d fuel C fn inst s)
    (((p,d,inst.inst_id),fn,inst,sh)::trace_step p d fuel C fn inst sh)
Proof
  strip_tac
  >- (once_rewrite_tac[step_inst_def] >> simp[cj 1 trace_defs] >>
      disj1_tac >> conj_tac
      >- (rename1 `MEM (key,callee_fn,i,th) _` >>
          qexistsl_tac [`i`, `t`, `key`, `callee_fn`, `th`] >> fs[listTheory.MEM_APPEND]) >>
      qexistsl_tac [`((p,d,inst.inst_id),fn,inst,sh)::pre`, `rest`] >> simp[]) >>
  `c.vs_outcomes = s.vs_outcomes /\ ch.vs_outcomes = sh.vs_outcomes` by
    (Cases_on `NULL callee.fn_blocks` >> gvs[setup_callee_def]) >>
  once_rewrite_tac[step_inst_def] >> simp[cj 1 trace_defs] >>
  Cases_on `run_blocks fuel C callee c` >> fs[]
  >- (qexists_tac `k` >> simp[])
  >- (disj2_tac >> qexists_tac `k` >> simp[]) >>
  disj2_tac >> simp[] >>
  irule static_shadow_invoke_return_agree >> simp[] >> qexists_tac `k` >> simp[]
QED

Theorem static_shadow_agree_chain[local]:
  static_shadow_run_agree s sh (OK t) (OK th) /\
  static_shadow_run_agree t th r rh ==> static_shadow_run_agree s sh r rh
Proof
  Cases_on `r` >> simp[] >> rpt strip_tac >> simp[] >>
  qexists_tac `k' + k` >> simp[DROP_DROP_T]
QED

Overload shadow_continue = ``\r f. case r of
  OK v => f v | Halt v => Halt v | Abort a v => Abort a v
  | IntRet ir v => IntRet ir v | Error e => Error e``

Overload shadow_visit_continue = ``\r f. case r of OK v => f v | _ => []``

Theorem static_shadow_sequence[local]:
  static_shadow_execution located C s sh r rh vs vh /\
  (!t th. r = OK t /\ rh = OK th /\ static_shadow_rel t th ==>
    static_shadow_execution located C t th (next t) (next_h th) (visits t) (visits_h th)) ==>
  static_shadow_execution located C s sh (shadow_continue r next) (shadow_continue rh next_h)
    (vs ++ shadow_visit_continue r visits) (vh ++ shadow_visit_continue rh visits_h)
Proof
  strip_tac
  >- (qpat_x_assum `r = Abort _ _` SUBST_ALL_TAC >>
      simp[] >> disj1_tac >> conj_tac
      >- (qexistsl_tac [`i`, `t`, `key`, `fn`, `th`] >> fs[listTheory.MEM_APPEND]) >>
      qexistsl_tac [`pre`, `rest ++ shadow_visit_continue rh visits_h`] >> simp[]) >>
  Cases_on `r` >> fs[]
  >- (rename1 `rh = OK th` >> rename1 `static_shadow_rel t th` >>
      qpat_x_assum `!th. _` (qspec_then `th` mp_tac) >> simp[] >> strip_tac
      >- (disj1_tac >> conj_tac >- metis_tac[listTheory.MEM_APPEND] >>
          qexistsl_tac [`vh ++ pre`, `rest`] >> simp[listTheory.LIST_REL_APPEND_suff]) >>
      disj2_tac >> conj_tac
      >- (irule static_shadow_agree_chain >> qexistsl_tac [`t`, `th`] >>
          simp[] >> qexists_tac `k` >> simp[]) >>
      irule listTheory.LIST_REL_APPEND_suff >> simp[])
  >- (qexists_tac `k` >> simp[])
  >- (disj2_tac >> simp[] >> qexists_tac `k` >> simp[]) >>
  qexists_tac `k` >> simp[]
QED

Theorem static_shadow_phi_error[local]:
  static_shadow_rel s sh /\ eval_phis s insts = Error e ==> eval_phis sh insts = Error e
Proof
  strip_tac >>
  `sh.vs_prev_bb = s.vs_prev_bb` by
    fs[static_shadow_rel_def, static_shadow_def, venom_state_component_equality] >>
  `!op. eval_operand op sh = eval_operand op s` by simp[static_shadow_rel_eval_operand] >>
  `!i. eval_one_phi sh i = eval_one_phi s i` by simp[eval_one_phi_def] >>
  qpat_x_assum `eval_phis s _ = Error _` mp_tac >> Induct_on `insts` >> simp[eval_phis_def] >>
  Cases_on `h.inst_opcode = PHI` >> simp[] >>
  Cases_on `eval_one_phi s h` >> simp[] >>
  rename1 `eval_one_phi s h = SOME out_val` >> PairCases_on `out_val` >> simp[] >>
  Cases_on `eval_phis s insts` >> fs[] >> simp[]
QED

Theorem static_shadow_execution_mutual[local]:
  (!C fuel inst s sh key fn.
    inst.inst_opcode <> INVOKE /\ s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\
    (located ==> ?f bb. MEM f C.ctx_functions /\
       lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
       get_instruction bb s.vs_inst_idx = SOME inst) ==>
    static_shadow_execution located C s sh (step_inst fuel C inst s) (step_inst fuel C inst sh)
      [(key,fn,inst,s)] [(key,fn,inst,sh)]) ==>
  (!p d fuel C fn inst s sh.
    s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\
    (located ==> ?f bb. MEM f C.ctx_functions /\
       lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
       get_instruction bb s.vs_inst_idx = SOME inst) ==>
    static_shadow_execution located C s sh (step_inst fuel C inst s) (step_inst fuel C inst sh)
      (((p,d,inst.inst_id),fn,inst,s)::trace_step p d fuel C fn inst s)
      (((p,d,inst.inst_id),fn,inst,sh)::trace_step p d fuel C fn inst sh)) /\
  (!p d fuel C fn bb s sh.
    s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\
    (located ==> ?f. MEM f C.ctx_functions /\ lookup_block s.vs_current_bb f.fn_blocks = SOME bb) ==>
    static_shadow_execution located C s sh (exec_block fuel C bb s) (exec_block fuel C bb sh)
      (trace_block p d fuel C fn bb s) (trace_block p d fuel C fn bb sh)) /\
  (!p d fuel C fn s sh.
    s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\ (located ==> MEM fn C.ctx_functions) ==>
    static_shadow_execution located C s sh (run_blocks fuel C fn s) (run_blocks fuel C fn sh)
      (trace_blocks p d fuel C fn s) (trace_blocks p d fuel C fn sh))
Proof
  strip_tac >> ho_match_mp_tac trace_defs_ind >> rpt conj_tac
  >- suspend "step"
  >- suspend "block"
  >> suspend "run"
QED

Resume static_shadow_execution_mutual[step]:
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  Cases_on `inst.inst_opcode <> INVOKE`
  >- (asm_simp_tac bool_ss [trace_step_noninvoke] >>
      qpat_assum `!C fuel inst s sh key fn. _`
        (qspecl_then [`C`, `fuel`, `inst`, `s`, `sh`, `(p,d,inst.inst_id)`, `fn`] MATCH_MP_TAC) >>
      asm_rewrite_tac[]) >>
  `inst.inst_opcode = INVOKE` by fs[] >>
  Cases_on `decode_invoke inst` >- (once_rewrite_tac[step_inst_def] >> simp[cj 1 trace_defs]) >>
  rename1 `decode_invoke inst = SOME callee_args` >> PairCases_on `callee_args` >>
  rename1 `decode_invoke inst = SOME (nm,ops)` >>
  Cases_on `lookup_function nm C.ctx_functions`
  >- (once_rewrite_tac[step_inst_def] >> simp[cj 1 trace_defs]) >>
  rename1 `lookup_function nm C.ctx_functions = SOME callee` >>
  `eval_operands ops sh = eval_operands ops s` by simp[static_shadow_rel_eval_operands] >>
  Cases_on `eval_operands ops s` >- (once_rewrite_tac[step_inst_def] >> simp[cj 1 trace_defs]) >>
  rename1 `eval_operands ops s = SOME args` >>
  Cases_on `setup_callee callee args s`
  >- (`setup_callee callee args sh = NONE` by
        (Cases_on `NULL callee.fn_blocks` >> fs[setup_callee_def]) >>
      once_rewrite_tac[step_inst_def] >> simp[cj 1 trace_defs]) >>
  rename1 `setup_callee callee args s = SOME cs` >>
  drule_all static_shadow_setup_callee >> strip_tac >>
  rename1 `setup_callee callee args sh = SOME ch` >>
  `MEM callee C.ctx_functions` by metis_tac[venomInstTheory.lookup_function_MEM] >>
  qpat_x_assum `!pack n os f args st. _`
    (qspecl_then [`(nm,ops)`, `nm`, `ops`, `callee`, `args`, `cs`] mp_tac) >>
  simp[] >> disch_then (qspec_then `ch` mp_tac) >> simp[] >> disch_then assume_tac >>
  mp_tac (Q.INST [`nm` |-> `nm`, `ops` |-> `ops`, `callee` |-> `callee`,
    `args` |-> `args`, `c` |-> `cs`, `ch` |-> `ch`] static_shadow_invoke_execution) >> simp[]
QED

Resume static_shadow_execution_mutual[block]:
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  `sh.vs_inst_idx = s.vs_inst_idx` by
    fs[static_shadow_rel_def, static_shadow_def, venom_state_component_equality] >>
  Cases_on `get_instruction bb s.vs_inst_idx` >>
  once_rewrite_tac[exec_block_def, cj 2 trace_defs] >>
  asm_simp_tac bool_ss [optionTheory.option_case_def] >- simp[] >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  qabbrev_tac `next_block = \v.
    if is_terminator i.inst_opcode then if v.vs_halted then Halt v else OK v
    else exec_block fuel C bb (v with vs_inst_idx := SUC s.vs_inst_idx)` >>
  qabbrev_tac `next_visits = \v. if is_terminator i.inst_opcode then []
    else trace_block p d fuel C fn bb (v with vs_inst_idx := SUC s.vs_inst_idx)` >>
  mp_tac (Q.INST [`C` |-> `C`, `s` |-> `s`, `sh` |-> `sh`,
    `r` |-> `step_inst fuel C i s`, `rh` |-> `step_inst fuel C i sh`,
    `vs` |-> `((p,d,i.inst_id),fn,i,s)::trace_step p d fuel C fn i s`,
    `vh` |-> `((p,d,i.inst_id),fn,i,sh)::trace_step p d fuel C fn i sh`,
    `next` |-> `next_block`, `next_h` |-> `next_block`,
    `visits` |-> `next_visits`, `visits_h` |-> `next_visits`] static_shadow_sequence) >>
  impl_tac >-
    (conj_tac
     >- (qpat_x_assum `!inst. _`
           (qspec_then `i` mp_tac) >> simp[] >> disch_then (qspec_then `sh` mp_tac) >>
         simp[] >> impl_tac
         >- (Cases_on `located` >> fs[] >> qexistsl_tac [`f`, `bb`] >> simp[]) >>
         disch_then ACCEPT_TAC) >>
     rpt gen_tac >> strip_tac >>
     `th.vs_halted = t.vs_halted` by
       fs[static_shadow_rel_def, static_shadow_def, venom_state_component_equality] >>
     Cases_on `is_terminator i.inst_opcode`
     >- (Cases_on `t.vs_halted` >>
         simp[Abbr `next_block`, Abbr `next_visits`, static_write_abort_at_def] >>
         qexists_tac `0` >> simp[]) >>
     mp_tac (Q.SPECL [`fuel`, `C`, `i`, `s`, `t`] step_preserves_control_flow) >>
     simp[] >> strip_tac >>
     `t.vs_call_ctx.cc_static` by
       (mp_tac (Q.SPECL [`fuel`, `C`, `i`, `s`, `sh`] (cj 1 static_shadow_runs)) >>
        simp[static_shadow_result_rel_def]) >>
     qpat_x_assum `!inst t. _` (qspecl_then [`i`, `t`] mp_tac) >> simp[] >>
     disch_then (qspec_then `th with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >>
     simp[static_shadow_rel_updates, Abbr `next_block`, Abbr `next_visits`] >>
     disch_then ACCEPT_TAC) >>
  Cases_on `step_inst fuel C i s` >> Cases_on `step_inst fuel C i sh` >> simp[DISJ_ASSOC]
QED

Resume static_shadow_execution_mutual[run]:
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  `sh.vs_current_bb = s.vs_current_bb` by
    fs[static_shadow_rel_def, static_shadow_def, venom_state_component_equality] >>
  once_rewrite_tac[run_blocks_def, cj 3 trace_defs] >> simp[] >>
  Cases_on `fuel` >> simp[] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  reverse (qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs)
  >- (drule_all static_shadow_phi_error >> simp[]) >>
  mp_tac (Q.INST [`insts` |-> `bb.bb_instructions`] static_shadow_phis) >>
  simp[static_shadow_result_rel_def] >> strip_tac >>
  (rename1 `eval_phis s bb.bb_instructions = OK sp` >>
      rename1 `eval_phis sh bb.bb_instructions = OK sph` >>
      simp[] >>
      qabbrev_tac `bs = sp with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
      qabbrev_tac `bh = sph with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
      `bs.vs_outcomes = s.vs_outcomes /\ bh.vs_outcomes = sh.vs_outcomes /\
       bs.vs_current_bb = s.vs_current_bb` by
        (simp[Abbr `bs`, Abbr `bh`] >> imp_res_tac eval_phis_only_updates_vs_vars >>
         qpat_assum `sp = _` SUBST1_TAC >> qpat_assum `sph = _` SUBST1_TAC >> simp[]) >>
      `bs.vs_call_ctx.cc_static /\ static_shadow_rel bs bh` by
        simp[Abbr `bs`, Abbr `bh`, static_shadow_rel_updates] >>
      qabbrev_tac `next_run = \v. if v.vs_halted then Halt v else run_blocks n C fn v` >>
      qabbrev_tac `next_visits = \v. if v.vs_halted then [] else trace_blocks p (SUC d) n C fn v` >>
      mp_tac (Q.INST [`C` |-> `C`, `s` |-> `bs`, `sh` |-> `bh`,
        `r` |-> `exec_block n C bb bs`, `rh` |-> `exec_block n C bb bh`,
        `vs` |-> `trace_block p (SUC d) n C fn bb bs`,
        `vh` |-> `trace_block p (SUC d) n C fn bb bh`,
        `next` |-> `next_run`, `next_h` |-> `next_run`,
        `visits` |-> `next_visits`, `visits_h` |-> `next_visits`] static_shadow_sequence) >>
      impl_tac >-
        (conj_tac
         >- (qpat_x_assum `!n bb sp. _` (qspecl_then [`n`, `bb`, `sp`] mp_tac) >>
             simp[] >> disch_then (qspec_then `bh` mp_tac) >>
             fs[Abbr `bs`] >> impl_tac
             >- (strip_tac >> qexists_tac `fn` >> fs[]) >>
             disch_then ACCEPT_TAC) >>
         rpt gen_tac >> strip_tac >>
         `th.vs_halted = t.vs_halted` by
           fs[static_shadow_rel_def, static_shadow_def, venom_state_component_equality] >>
         Cases_on `t.vs_halted`
         >- (simp[Abbr `next_run`, Abbr `next_visits`, static_write_abort_at_def] >>
             qexists_tac `0` >> simp[]) >>
         `t.vs_call_ctx.cc_static` by
           (mp_tac (Q.SPECL [`n`, `C`, `bb`, `bs`, `bh`] (cj 2 static_shadow_runs)) >>
            simp[static_shadow_result_rel_def]) >>
         qpat_x_assum `!n bb sp t. _` (qspecl_then [`n`, `bb`, `sp`, `t`] mp_tac) >>
         fs[Abbr `bs`] >> disch_then (qspec_then `th` mp_tac) >>
         simp[Abbr `next_run`, Abbr `next_visits`]) >>
      Cases_on `exec_block n C bb bs` >> Cases_on `exec_block n C bb bh` >> simp[])
QED

Finalise static_shadow_execution_mutual

fun through_cases predicate =
  map (BETA_RULE o ISPEC predicate)
    (COND_RAND :: map TypeBase.case_rand_of
      [``:operand list``, ``:num option``, ``:num # num``, ``:operand``]);

Theorem static_shadow_base_error[local]:
  s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\
  step_inst_base inst s = Error e ==> step_inst_base inst sh = Error e
Proof
  strip_tac >>
  `!op. eval_operand op sh = eval_operand op s` by simp[static_shadow_rel_eval_operand] >>
  `!ops. eval_operands ops sh = eval_operands ops s` by simp[static_shadow_rel_eval_operands] >>
  `~sh.vs_call_ctx.cc_static /\ sh.vs_labels = s.vs_labels /\ sh.vs_params = s.vs_params /\
   sh.vs_returndata = s.vs_returndata /\ sh.vs_allocas = s.vs_allocas /\
   sh.vs_gas_readings = s.vs_gas_readings /\
   (sh.vs_outcomes = [] <=> s.vs_outcomes = [])` by
    fs[static_shadow_rel_def, static_shadow_def, venom_state_component_equality] >>
  Cases_on `inst.inst_opcode` >> with_opcode_clause fs >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [exec_pure1_def, exec_pure2_def, exec_pure3_def,
    exec_read0_def, exec_read1_def, exec_write2_def, exec_alloca_def, exec_gas_def]) >>
  PURE_REWRITE_TAC [exec_pure1_def, exec_pure2_def, exec_pure3_def,
    exec_read0_def, exec_read1_def, exec_write2_def, exec_alloca_def, exec_gas_def] >>
  qpat_x_assum `_ = Error _` mp_tac >>
  asm_simp_tac bool_ss (through_cases ``\r:exec_result. r = Error e`` @
    [pairTheory.pair_case_thm, exec_result_distinct, exec_result_11, LET_THM]) >>
  PURE_REWRITE_TAC [exec_ext_call_def, exec_delegatecall_def, exec_create_def] >>
  asm_simp_tac bool_ss (through_cases ``\r:exec_result. r = Error e`` @
    [pairTheory.pair_CASE_def, pairTheory.UNCURRY, exec_result_distinct,
     exec_result_11, LET_THM]) >>
  strip_tac >> rpt (BasicProvers.TOP_CASE_TAC >> fs[])
QED

Theorem static_shadow_base_abort[local]:
  s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\
  step_inst_base inst s = Abort a t ==>
  (a = ExHalt_abort /\ t = halt_state (set_returndata [] s) /\
   static_write_instruction inst s) \/
  (?th. step_inst_base inst sh = Abort a th /\ static_shadow_rel t th)
Proof
  strip_tac >>
  `!op. eval_operand op sh = eval_operand op s` by simp[static_shadow_rel_eval_operand] >>
  `!ops. eval_operands ops sh = eval_operands ops s` by simp[static_shadow_rel_eval_operands] >>
  `~sh.vs_call_ctx.cc_static /\ sh.vs_returndata = s.vs_returndata /\
   sh.vs_memory = s.vs_memory /\ (sh.vs_outcomes = [] <=> s.vs_outcomes = [])` by
    fs[static_shadow_rel_def, static_shadow_def, venom_state_component_equality] >>
  drule step_inst_base_abort_opcodes >> strip_tac >>
  qpat_x_assum `step_inst_base inst s = _` mp_tac >>
  Cases_on `eval_operands inst.inst_operands s` >>
  with_opcode_clause (fn clauses => simp(clauses @ [exec_write2_def])) >>
  asm_simp_tac bool_ss (TypeBase.case_eq_of ``:operand list`` ::
    [TypeBase.case_eq_of ``:num option``, TypeBase.case_eq_of ``:num # num``,
     COND_RAND |> ISPEC ``\r:exec_result. r = Abort a t`` |> BETA_RULE,
     exec_result_distinct, exec_result_11, LET_THM,
     exec_ext_call_abort_iff, exec_delegatecall_abort_iff, exec_create_abort_iff]) >>
  rpt strip_tac >> gvs[] >>
  gvs[static_write_instruction_def, eval_operands_def, revert_state_def,
      GSYM halt_state_def, static_shadow_rel_controls] >>
  gvs[AllCaseEqs()] >> Cases_on `value = 0w` >> gvs[static_shadow_rel_controls]
QED

Theorem static_shadow_base_kind[local]:
  s.vs_call_ctx.cc_static /\ static_shadow_rel s sh ==>
  (step_inst_base inst s = Abort ExHalt_abort (halt_state (set_returndata [] s)) /\
   static_write_instruction inst s) \/
  static_shadow_kind_exact (step_inst_base inst s) (step_inst_base inst sh)
Proof
  strip_tac >>
  mp_tac (Q.INST [`inst` |-> `inst`] static_shadow_base) >> simp[] >>
  Cases_on `step_inst_base inst s` >> simp[static_shadow_result_rel_def] >> rpt strip_tac
  >- metis_tac[]
  >- metis_tac[]
  >- (drule_all static_shadow_base_abort >> strip_tac >> simp[] >> metis_tac[])
  >- metis_tac[]
  >> drule_all static_shadow_base_error >> simp[]
QED

(* The CALL case, the hardest: a CALL with a nonzero value aborts the
   static run; any other CALL sends a request the shadow sends with
   cr_static cleared, and both runs take the same answer. *)
Theorem static_shadow_call_step_dichotomy:
  inst.inst_opcode = CALL /\
  s.vs_call_ctx.cc_static /\ static_shadow_rel s sh ==>
  (step_inst fuel C inst s =
     Abort ExHalt_abort (halt_state (set_returndata [] s)) /\
   static_write_instruction inst s) \/
  static_shadow_kind_exact (step_inst fuel C inst s) (step_inst fuel C inst sh)
Proof
  simp[step_inst_non_invoke] >> metis_tac[static_shadow_base_kind]
QED

Theorem static_shadow_pack_outcomes[local]:
  !pairs cursor s. (SND (SND (pack_dret_dynamic cursor pairs s))).vs_outcomes = s.vs_outcomes
Proof
  Induct >- simp[] >>
  rpt gen_tac >> PairCases_on `h` >>
  simp[Once pack_dret_dynamic_def, pairTheory.UNCURRY, mcopy_def, write_memory_with_expansion_def]
QED

Overload shadow_base_outcomes = ``\r saved next. case r of
  OK t => t.vs_outcomes = next | IntRet ir t => t.vs_outcomes = saved
  | Halt t => t.vs_outcomes = saved | Abort a t => t.vs_outcomes = saved | Error e => T``

val shadow_opcode_ss = bool_ss ++ simpLib.type_ssfrag ``:opcode``

Theorem static_shadow_base_outcomes[local]:
  shadow_base_outcomes (step_inst_base inst s) s.vs_outcomes
    (DROP (if MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]
           then 1 else 0) s.vs_outcomes)
Proof
  Cases_on `inst.inst_opcode` >>
  with_opcode_clause (fn clauses =>
    qpat_assum `inst.inst_opcode = _` (fn opcode =>
      PURE_ONCE_REWRITE_TAC (map (fn clause => MATCH_MP clause opcode) clauses))) >>
  simp_tac shadow_opcode_ss [listTheory.MEM, listTheory.DROP_0] >>
  PURE_REWRITE_TAC [exec_pure1_def, exec_pure2_def, exec_pure3_def,
    exec_read0_def, exec_read1_def, exec_write2_def, exec_alloca_def, exec_gas_def] >>
  asm_simp_tac bool_ss
    (through_cases ``\r. shadow_base_outcomes r s.vs_outcomes s.vs_outcomes`` @
     [exec_result_case_def, pairTheory.pair_CASE_def, LET_THM]) >>
  simp[update_var_def, jump_to_def, halt_state_def, revert_state_def, set_returndata_def,
    write_memory_with_expansion_def, mcopy_def, mstore_def, mstore8_def, istore_def,
    sstore_def, tstore_def] >>
  asm_simp_tac (srw_ss())
    (through_cases ``\r. shadow_base_outcomes r s.vs_outcomes (DROP 1 s.vs_outcomes)`` @
     [exec_ext_call_def, exec_delegatecall_def, exec_create_def, take_outcome_rest,
      LET_THM, pairTheory.UNCURRY_DEF, exec_result_case_def,
      update_var_def, halt_state_def, set_returndata_def]) >>
  asm_simp_tac bool_ss (map GSYM (through_cases ``\_:num. T``) @
    [pairTheory.UNCURRY, exec_result_case_def, venom_state_accfupds,
     static_shadow_pack_outcomes])
QED

Theorem static_shadow_base_run_agree[local]:
  static_shadow_kind_exact (step_inst_base inst s) (step_inst_base inst sh) ==>
  static_shadow_run_agree s sh (step_inst_base inst s) (step_inst_base inst sh)
Proof
  mp_tac (Q.INST [`inst` |-> `inst`, `s` |-> `sh`] static_shadow_base_outcomes) >>
  mp_tac (Q.INST [`inst` |-> `inst`, `s` |-> `s`] static_shadow_base_outcomes) >>
  Cases_on `step_inst_base inst s` >> simp[] >> rpt strip_tac >> simp[]
  >- (qexists_tac `if MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]
                   then 1 else 0` >> fs[])
  >> qexists_tac `0` >> fs[]
QED

Theorem static_shadow_primitive_execution[local]:
  !C fuel inst s sh key fn.
    inst.inst_opcode <> INVOKE /\ s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\
    (located ==> ?f bb. MEM f C.ctx_functions /\
       lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
       get_instruction bb s.vs_inst_idx = SOME inst) ==>
    static_shadow_execution located C s sh (step_inst fuel C inst s) (step_inst fuel C inst sh)
      [(key,fn,inst,s)] [(key,fn,inst,sh)]
Proof
  rpt gen_tac >> strip_tac >> simp[step_inst_non_invoke] >>
  mp_tac (Q.INST [`inst` |-> `inst`] static_shadow_base_kind) >> simp[] >> strip_tac
  >- (disj1_tac >> conj_tac
      >- (qexists_tac `s` >> simp[]) >>
      qexistsl_tac [`[(key,fn,inst,sh)]`, `[]`] >> simp[]) >>
  disj2_tac >> irule static_shadow_base_run_agree >> simp[]
QED

Theorem static_shadow_execution_prefix[local]:
  static_shadow_execution T C s sh r rh vs vh ==>
  ((?i t. static_write_abort_at C r i t) \/ static_shadow_run_agree s sh r rh) /\
  static_shadow_visit_prefix vs vh
Proof
  strip_tac
  >- (conj_tac
      >- (disj1_tac >> qexistsl_tac [`i`, `t`] >> fs[static_write_abort_at_def] >>
          qexistsl_tac [`f`, `bb`] >> simp[]) >>
      qexistsl_tac [`pre`, `rest`] >> simp[]) >>
  simp[] >> qexistsl_tac [`vh`, `[]`] >> simp[]
QED

Theorem static_shadow_visit_prefix_tail[local]:
  static_shadow_visit_prefix (v::vs) (h::vh) ==> static_shadow_visit_prefix vs vh
Proof
  rpt strip_tac >> Cases_on `pre` >> fs[] >> metis_tac[]
QED

(* A fact of the Venom semantics, for any context and state.  An abort is
   a static write at a located instruction of C, the run's own or a
   callee's through INVOKE; every other result is the shadow's, kind for
   kind, with the same outcomes consumed.  The static run's visits are a
   prefix of the shadow's. *)
Theorem static_shadow_dichotomy:
  (!p d fuel C fn inst s sh.
     s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\
     (?f bb. MEM f C.ctx_functions /\
             lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
             get_instruction bb s.vs_inst_idx = SOME inst) ==>
     ((?inst' reached.
         static_write_abort_at C (step_inst fuel C inst s) inst' reached) \/
      static_shadow_run_agree s sh (step_inst fuel C inst s)
                                   (step_inst fuel C inst sh)) /\
     static_shadow_visit_prefix (trace_step p d fuel C fn inst s)
                                (trace_step p d fuel C fn inst sh)) /\
  (!p d fuel C fn bb s sh.
     s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\
     (?f. MEM f C.ctx_functions /\
          lookup_block s.vs_current_bb f.fn_blocks = SOME bb) ==>
     ((?inst' reached.
         static_write_abort_at C (exec_block fuel C bb s) inst' reached) \/
      static_shadow_run_agree s sh (exec_block fuel C bb s)
                                   (exec_block fuel C bb sh)) /\
     static_shadow_visit_prefix (trace_block p d fuel C fn bb s)
                                (trace_block p d fuel C fn bb sh)) /\
  (!p d fuel C fn s sh.
     s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\
     MEM fn C.ctx_functions ==>
     ((?inst' reached.
         static_write_abort_at C (run_blocks fuel C fn s) inst' reached) \/
      static_shadow_run_agree s sh (run_blocks fuel C fn s)
                                   (run_blocks fuel C fn sh)) /\
     static_shadow_visit_prefix (trace_blocks p d fuel C fn s)
                                (trace_blocks p d fuel C fn sh))
Proof
  let val execution = MATCH_MP (Q.INST [`located` |-> `T`] static_shadow_execution_mutual)
                               (Q.INST [`located` |-> `T`] static_shadow_primitive_execution) in
    rpt conj_tac >> rpt gen_tac >> strip_tac
    >- (mp_tac (Q.SPECL [`p`, `d`, `fuel`, `C`, `fn`, `inst`, `s`, `sh`] (cj 1 execution)) >>
        impl_tac >- (simp[] >> qexistsl_tac [`f`, `bb`] >> simp[]) >>
        disch_then (CONJUNCTS_THEN2 ASSUME_TAC
          (ASSUME_TAC o MATCH_MP static_shadow_visit_prefix_tail) o
          MATCH_MP static_shadow_execution_prefix) >> asm_rewrite_tac[]) >>
    irule static_shadow_execution_prefix
    >- (irule (cj 2 execution) >> simp[] >> qexists_tac `f` >> simp[])
    >> irule (cj 3 execution) >> simp[]
  end
QED

Overload trace_gas_sites = ``\(visits:list_visit list).
  MAP (\(e,f,i,t). (f.fn_name, i.inst_id))
    (FILTER (\(e,f,i,t). i.inst_opcode = GAS) visits)``

Theorem gas_events_trace[local]:
  (!p d fuel C fn inst s.
     gas_events_step fuel C fn.fn_name inst s =
       (if inst.inst_opcode = GAS then [(fn.fn_name,inst.inst_id)] else []) ++
       trace_gas_sites (trace_step p d fuel C fn inst s)) /\
  (!p d fuel C fn bb s.
     gas_events_block fuel C fn.fn_name bb s =
       trace_gas_sites (trace_block p d fuel C fn bb s)) /\
  (!p d fuel C fn s.
     gas_events_blocks fuel C fn s =
       trace_gas_sites (trace_blocks p d fuel C fn s))
Proof
  ho_match_mp_tac trace_defs_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (simp[Once gas_events_defs, Once trace_defs] >>
      BasicProvers.every_case_tac >> gvs[])
  >- (simp[Once gas_events_defs, Once trace_defs] >>
      BasicProvers.every_case_tac >>
      gvs[listTheory.FILTER_APPEND_DISTRIB, listTheory.MAP_APPEND, COND_RAND]) >>
  simp[Once gas_events_defs, Once trace_defs] >>
  BasicProvers.every_case_tac >>
  gvs[listTheory.FILTER_APPEND_DISTRIB, listTheory.MAP_APPEND]
QED

Theorem static_shadow_trace_function_prefix:
  s.vs_call_ctx.cc_static /\ static_shadow_rel s sh ==>
  static_shadow_visit_prefix (trace_function fuel C fn s)
                             (trace_function fuel C fn sh)
Proof
  strip_tac >> Cases_on `fn_entry_label fn` >> simp[trace_function_def] >>
  let val execution =
    MATCH_MP (Q.INST [`located` |-> `F`] static_shadow_execution_mutual)
             (Q.INST [`located` |-> `F`] static_shadow_primitive_execution)
  in
    mp_tac (Q.SPECL [`[]`, `0`, `fuel`, `C`, `fn`,
      `s with <|vs_current_bb := x; vs_inst_idx := 0|>`,
      `sh with <|vs_current_bb := x; vs_inst_idx := 0|>`] (cj 3 execution)) >>
    simp[static_shadow_rel_updates] >> strip_tac
    >- (qexistsl_tac [`pre`, `rest`] >> simp[]) >>
    qexistsl_tac [`trace_blocks [] 0 fuel C fn
       (sh with <|vs_current_bb := x; vs_inst_idx := 0|>)`, `[]`] >> simp[]
  end
QED

(* A function's GAS events are its traced GAS visits, by owner and id. *)
Theorem gas_events_blocks_trace:
  gas_events_blocks fuel C fn s =
  MAP (\(e,f,i,t). (f.fn_name, i.inst_id))
    (FILTER (\(e,f,i,t). i.inst_opcode = GAS) (trace_blocks p d fuel C fn s))
Proof
  MATCH_ACCEPT_TAC (cj 3 gas_events_trace)
QED

Theorem shadow_visits_gas_sites[local]:
  !xs ys. static_shadow_visits_equal xs ys ==> trace_gas_sites xs = trace_gas_sites ys
Proof
  Induct >> simp[] >> rpt strip_tac >> PairCases_on `h` >> PairCases_on `y` >>
  gvs[COND_RAND]
QED

(* Corollary of the visit prefix: the static run's GAS events are the
   first GAS events of the shadow's. *)
Theorem static_shadow_gas_events_prefix:
  s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\ MEM fn C.ctx_functions ==>
  isPREFIX (gas_events_blocks fuel C fn s) (gas_events_blocks fuel C fn sh)
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`[]`,`0`,`fuel`,`C`,`fn`,`s`,`sh`] (cj 3 static_shadow_dichotomy)) >>
  simp[] >> strip_tac >> drule shadow_visits_gas_sites >> strip_tac >>
  simp[Q.INST [`p` |-> `[]`, `d` |-> `0`] gas_events_blocks_trace,
       listTheory.FILTER_APPEND_DISTRIB, listTheory.MAP_APPEND, IS_PREFIX_APPEND] >>
  qexists_tac `trace_gas_sites rest` >> simp[]
QED

(* The run-level use: a static entry free of static-write aborts runs as
   its shadow does, kind for kind. *)
Theorem static_write_free_shadow_run:
  vs.vs_call_ctx.cc_static /\ static_write_free C vs ==>
  static_shadow_run_agree vs (static_shadow vs) (run_context fuel C vs)
    (run_context fuel C (static_shadow vs))
Proof
  strip_tac >> fs[static_write_free_def, run_context_def, run_function_def] >>
  Cases_on `C.ctx_entry` >> gvs[] >>
  rename1 `C.ctx_entry = SOME nm` >>
  Cases_on `lookup_function nm C.ctx_functions` >> gvs[] >>
  rename1 `lookup_function nm C.ctx_functions = SOME fn` >>
  Cases_on `fn_entry_label fn` >> gvs[] >>
  rename1 `fn_entry_label fn = SOME lbl` >>
  drule venomInstTheory.lookup_function_MEM >> strip_tac >>
  qabbrev_tac `s = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  qabbrev_tac `sh = (static_shadow vs) with
     <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  `s.vs_call_ctx.cc_static /\ static_shadow_rel s sh` by
    simp[Abbr `s`, Abbr `sh`, static_shadow_rel_updates, static_shadow_rel_initial] >>
  mp_tac (Q.SPECL [`[]`,`0`,`fuel`,`C`,`fn`,`s`,`sh`] (cj 3 static_shadow_dichotomy)) >>
  simp[] >> strip_tac >>
  Cases_on `run_blocks fuel C fn s` >>
  fs[Abbr `s`, Abbr `sh`] >> qexists_tac `k` >> simp[]
QED

(* ===== Step 3: the entry converse ===== *)

Overload shadow_abort_visit = ``\vs a u.
  ?p d fn i t. MEM ((p,d,i.inst_id),fn,i,t) vs /\
               i.inst_opcode <> INVOKE /\ step_inst_base i t = Abort a u``

Theorem shadow_abort_visit_exists[local]:
  (!p d fuel C fn i s a u.
     i.inst_opcode = INVOKE /\ step_inst fuel C i s = Abort a u ==>
     shadow_abort_visit (trace_step p d fuel C fn i s) a u) /\
  (!p d fuel C fn bb s a u.
     exec_block fuel C bb s = Abort a u ==>
     shadow_abort_visit (trace_block p d fuel C fn bb s) a u) /\
  (!p d fuel C fn s a u.
     run_blocks fuel C fn s = Abort a u ==>
     shadow_abort_visit (trace_blocks p d fuel C fn s) a u)
Proof
  ho_match_mp_tac trace_defs_ind >> rpt conj_tac
  >- suspend "step"
  >- suspend "block"
  >> suspend "run"
QED

Resume shadow_abort_visit_exists[step]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  once_rewrite_tac[step_inst_def, cj 1 trace_defs] >> simp[] >>
  Cases_on `decode_invoke i` >> simp[] >>
  rename1 `decode_invoke i = SOME decoded` >> PairCases_on `decoded` >> simp[] >>
  Cases_on `lookup_function decoded0 C.ctx_functions` >> simp[] >>
  rename1 `lookup_function _ _ = SOME g` >>
  Cases_on `eval_operands decoded1 s` >> simp[] >>
  rename1 `eval_operands _ _ = SOME args` >>
  Cases_on `setup_callee g args s` >> simp[] >>
  rename1 `setup_callee _ _ _ = SOME cs` >>
  Cases_on `run_blocks fuel C g cs` >> simp[AllCaseEqs()] >>
  strip_tac >> first_x_assum drule_all >> simp[]
QED

Resume shadow_abort_visit_exists[block]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  once_rewrite_tac[exec_block_def, cj 2 trace_defs] >>
  Cases_on `get_instruction bb s.vs_inst_idx` >> simp[] >>
  rename1 `get_instruction _ _ = SOME i` >>
  Cases_on `step_inst fuel C i s` >> simp[listTheory.MEM_APPEND]
  >- (IF_CASES_TAC >> simp[AllCaseEqs()] >> strip_tac >>
      rename1 `step_inst _ _ _ _ = OK next` >>
      qpat_x_assum `!inst s''. _` (qspecl_then [`i`, `next`] mp_tac) >>
      simp[] >> strip_tac >> metis_tac[]) >>
  strip_tac >> Cases_on `i.inst_opcode = INVOKE`
  >- (qpat_x_assum `!i'. _` (qspec_then `i` mp_tac) >> simp[] >>
      strip_tac >> metis_tac[]) >>
  qexistsl_tac [`p`, `d`, `fn`, `i`, `s`] >> fs[step_inst_non_invoke]
QED

Resume shadow_abort_visit_exists[run]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  once_rewrite_tac[run_blocks_def, cj 3 trace_defs] >>
  Cases_on `fuel` >> simp[] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >>
  rename1 `lookup_block _ _ = SOME bb` >>
  reverse (qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs)
  >- simp[] >>
  rename1 `eval_phis _ _ = OK phi_state` >>
  Cases_on `exec_block n C bb
    (phi_state with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >>
  simp[listTheory.MEM_APPEND]
  >- (IF_CASES_TAC >> simp[] >> strip_tac >>
      rename1 `run_blocks n C fn next = Abort a u` >>
      qpat_x_assum `!fuel' bb' sp s''. _`
        (qspecl_then [`n`, `bb`, `phi_state`, `next`] mp_tac) >>
      simp[] >> strip_tac >> metis_tac[]) >>
  strip_tac >>
  qpat_x_assum `!fuel' bb' sp. _` (qspecl_then [`n`, `bb`, `phi_state`] mp_tac) >>
  simp[] >> strip_tac >> metis_tac[]
QED

Finalise shadow_abort_visit_exists

Theorem shadow_raw_reachable_abort[local]:
  EVERY wf_function C.ctx_functions /\ raw_reachable vs C fn i s /\
  step_inst k C i s = Abort a u ==> ?n. run_context n C vs = Abort a u
Proof
  strip_tac >> Cases_on `i.inst_opcode <> INVOKE`
  >- (drule_all raw_reachable_primitive_abort >> metis_tac[]) >>
  drule_all raw_reachable_trace >> strip_tac >>
  drule trace_context_cofinal >> strip_tac >>
  qpat_x_assum `!k b. _` (qspecl_then [`k`, `0`] strip_assume_tac) >>
  `shadow_abort_visit (trace_step p d k C fn i s) a u` by
    (irule (cj 1 shadow_abort_visit_exists) >> fs[]) >>
  pop_assum strip_assume_tac >>
  `MEM ((p',d',i'.inst_id),fn',i',t) (trace_context m C vs)` by
    (first_x_assum irule >> simp[open_trace_def, Once (cj 2 trace_defs), listTheory.MEM_APPEND]) >>
  drule_all native_trace_context_primitive_abort >> metis_tac[]
QED

Theorem shadow_reachable_agree[local]:
  s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\
  EVERY wf_function C.ctx_functions /\ raw_reachable vs C fn i s /\
  static_write_free C vs ==>
  static_shadow_run_agree s sh (step_inst k C i s) (step_inst k C i sh)
Proof
  strip_tac >>
  drule raw_reachable_members >> strip_tac >>
  `wf_function fn /\ active_inst fn i s` by
    (fs[listTheory.EVERY_MEM] >> metis_tac[raw_reachable_active]) >>
  drule_all wf_active_lookup >> strip_tac >>
  mp_tac (Q.SPECL [`[]`, `0`, `k`, `C`, `fn`, `i`, `s`, `sh`]
    (cj 1 static_shadow_dichotomy)) >>
  impl_tac >- (simp[] >> qexistsl_tac [`fn`, `bb`] >> simp[]) >>
  strip_tac >> simp[] >>
  qpat_assum `static_write_abort_at _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [static_write_abort_at_def]) >>
  drule_all shadow_raw_reachable_abort >> strip_tac >>
  fs[static_write_free_def] >>
  first_x_assum (qspecl_then [`n`, `inst'`, `reached`] mp_tac) >> simp[]
QED

Overload shadow_reached = ``\vs s sh.
  s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\
  ?k. s.vs_outcomes = DROP k vs.vs_outcomes /\
      sh.vs_outcomes = DROP k (static_shadow vs).vs_outcomes``

Theorem shadow_enters_block[local]:
  s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\ enters_block fn sh th ==>
  ?t. enters_block fn s t /\ t.vs_call_ctx.cc_static /\ static_shadow_rel t th
Proof
  simp[contextCodegenRelTheory.enters_block_def] >> strip_tac >>
  `sh.vs_current_bb = s.vs_current_bb` by
    fs[static_shadow_rel_def, static_shadow_def, venom_state_component_equality] >>
  reverse (qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs)
  >- (drule_all static_shadow_phi_error >> simp[]) >>
  drule_all static_shadow_phis >> disch_then (qspec_then `bb.bb_instructions` mp_tac) >>
  simp[static_shadow_result_rel_def] >> strip_tac >>
  rename1 `eval_phis s _ = OK phi_state` >>
  qexists_tac `phi_state with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  simp[static_shadow_rel_updates] >> metis_tac[]
QED

Theorem shadow_reached_entry[local]:
  vs.vs_call_ctx.cc_static /\
  enters_block fn ((static_shadow vs) with
    <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) sh ==>
  ?s. enters_block fn (vs with
    <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) s /\
    shadow_reached vs s sh
Proof
  strip_tac >>
  qabbrev_tac `s0 = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  qabbrev_tac `sh0 = (static_shadow vs) with <|vs_prev_bb := NONE;
      vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  `s0.vs_call_ctx.cc_static /\ static_shadow_rel s0 sh0` by
    simp[Abbr `s0`, Abbr `sh0`, static_shadow_rel_updates, static_shadow_rel_initial] >>
  drule_all shadow_enters_block >> strip_tac >> qexists_tac `t` >> simp[] >>
  imp_res_tac enters_block_oracle >> fs[Abbr `s0`, Abbr `sh0`] >>
  qexists_tac `0` >> simp[]
QED

Theorem shadow_reached_block[local]:
  s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\
  s.vs_outcomes = DROP k vs.vs_outcomes /\
  sh.vs_outcomes = DROP k (static_shadow vs).vs_outcomes /\ enters_block fn sh th ==>
  ?t. enters_block fn s t /\ shadow_reached vs t th
Proof
  strip_tac >> drule_all shadow_enters_block >> strip_tac >>
  qexists_tac `t` >> simp[] >>
  imp_res_tac enters_block_oracle >> qexists_tac `k` >> simp[]
QED

Theorem shadow_reached_callee[local]:
  s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\
  s.vs_outcomes = DROP k vs.vs_outcomes /\
  sh.vs_outcomes = DROP k (static_shadow vs).vs_outcomes /\ setup_callee fn args sh = SOME ch /\
  enters_block fn ch th ==>
  ?c t. setup_callee fn args s = SOME c /\ enters_block fn c t /\ shadow_reached vs t th
Proof
  strip_tac >>
  Cases_on `setup_callee fn args s`
  >- (Cases_on `NULL fn.fn_blocks` >> gvs[setup_callee_def]) >>
  drule_all static_shadow_setup_callee >> strip_tac >> gvs[] >>
  rename1 `setup_callee fn args s = SOME c` >>
  `shadow_reached vs c ch` by
    (imp_res_tac setup_callee_oracle >> simp[] >> qexists_tac `k` >> simp[]) >>
  drule_all shadow_reached_block >> metis_tac[]
QED

Theorem shadow_reached_ok[local]:
  s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\
  s.vs_outcomes = DROP k vs.vs_outcomes /\
  sh.vs_outcomes = DROP k (static_shadow vs).vs_outcomes /\ EVERY wf_function C.ctx_functions /\
  raw_reachable vs C fn i s /\ static_write_free C vs /\ step_inst fuel C i sh = OK th ==>
  ?t. step_inst fuel C i s = OK t /\ shadow_reached vs t th
Proof
  strip_tac >> drule_all shadow_reachable_agree >>
  disch_then (qspec_then `fuel` mp_tac) >>
  mp_tac (Q.SPECL [`fuel`, `C`, `i`, `s`, `sh`] (cj 1 static_shadow_runs)) >>
  Cases_on `step_inst fuel C i s` >> simp[static_shadow_result_rel_def] >>
  rpt strip_tac >> simp[] >> qexists_tac `k' + k` >> simp[DROP_DROP_T]
QED

Theorem shadow_reached_cursor[local]:
  static_shadow_rel s sh ==> sh.vs_inst_idx = s.vs_inst_idx /\ sh.vs_halted = s.vs_halted
Proof
  simp[static_shadow_rel_def, static_shadow_def, venom_state_component_equality]
QED

(* The same for raw reachability, by induction on the shadow's
   reachability; a static-write abort on the way would be a run's abort by
   raw_reachable_primitive_abort. *)
Theorem static_shadow_raw_reachable_converse:
  vs.vs_call_ctx.cc_static /\ static_write_free C vs /\
  EVERY wf_function C.ctx_functions /\
  raw_reachable (static_shadow vs) C fn inst sh ==>
  ?s. raw_reachable vs C fn inst s /\ static_shadow_rel s sh /\
      ?k. s.vs_outcomes = DROP k vs.vs_outcomes /\
          sh.vs_outcomes = DROP k (static_shadow vs).vs_outcomes
Proof
  qsuff_tac `!sh0 C fn inst sh.
    raw_reachable sh0 C fn inst sh ==>
    !vs. sh0 = static_shadow vs /\ vs.vs_call_ctx.cc_static /\
         static_write_free C vs /\ EVERY wf_function C.ctx_functions ==>
    ?s. raw_reachable vs C fn inst s /\ shadow_reached vs s sh`
  >- metis_tac[] >>
  ho_match_mp_tac raw_reachable_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >> gvs[] >>
      drule_all shadow_reached_entry >> strip_tac >>
      qexists_tac `s` >> conj_tac
      >- (irule raw_reachable_entry >> metis_tac[static_shadow_active_inst]) >>
      metis_tac[])
  >- (rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >> gvs[] >>
      qpat_x_assum `!vs'. _` (qspec_then `vs` mp_tac) >> simp[] >> strip_tac >>
      drule_all shadow_reached_ok >> strip_tac >>
      `sh.vs_inst_idx = s.vs_inst_idx` by metis_tac[shadow_reached_cursor] >>
      `static_shadow_rel (t with vs_inst_idx := SUC s.vs_inst_idx)
                         (s' with vs_inst_idx := SUC sh.vs_inst_idx)` by
        simp[static_shadow_rel_updates] >>
      qexists_tac `t with vs_inst_idx := SUC s.vs_inst_idx` >>
      conj_tac
      >- (irule raw_reachable_next >> metis_tac[static_shadow_active_inst]) >>
      simp[] >> qexists_tac `k'` >> simp[])
  >- (rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >> gvs[] >>
      qpat_x_assum `!vs'. _` (qspec_then `vs` mp_tac) >> simp[] >> strip_tac >>
      drule_all shadow_reached_ok >> strip_tac >>
      drule_all shadow_reached_block >> strip_tac >>
      qexists_tac `t'` >> conj_tac
      >- (irule raw_reachable_block >>
          metis_tac[shadow_reached_cursor, static_shadow_active_inst]) >>
      metis_tac[]) >>
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >> gvs[] >>
  qpat_x_assum `!vs'. _` (qspec_then `vs` mp_tac) >> simp[] >> strip_tac >>
  drule_all shadow_reached_callee >> strip_tac >>
  qexists_tac `t` >> conj_tac
  >- (irule raw_reachable_callee >>
      metis_tac[static_shadow_rel_eval_operands, static_shadow_active_inst]) >>
  metis_tac[]
QED

Theorem static_write_instruction_step[local]:
  static_write_instruction i s ==>
  step_inst fuel C i s = Abort ExHalt_abort (halt_state (set_returndata [] s))
Proof
  simp[static_write_instruction_def] >> rpt strip_tac >>
  fs[step_inst_non_invoke] >> with_opcode_clause simp >>
  drule logEmitSimTheory.eval_operands_length >> strip_tac >>
  gvs[listTheory.LENGTH_EQ_NUM_compute, eval_operands_def, AllCaseEqs()]
QED

Theorem static_shadow_write_op[local]:
  static_shadow_rel s sh ==> (static_write_op i sh <=> static_write_op i s)
Proof
  strip_tac >>
  `eval_operands i.inst_operands sh = eval_operands i.inst_operands s` by
    (irule static_shadow_rel_eval_operands >> simp[]) >>
  simp[static_write_op_def]
QED

Theorem static_write_free_shadow_no_write[local]:
  vs.vs_call_ctx.cc_static /\ EVERY wf_function C.ctx_functions /\
  static_write_free C vs ==> ~static_write_executed C (static_shadow vs)
Proof
  strip_tac >> CCONTR_TAC >> fs[static_write_executed_def] >>
  drule_all static_shadow_raw_reachable_converse >> strip_tac >>
  `s.vs_call_ctx.cc_static` by metis_tac[static_shadow_raw_reachable] >>
  `static_write_instruction inst s` by
    metis_tac[static_write_instruction_op, static_shadow_write_op] >>
  `inst.inst_opcode <> INVOKE` by fs[static_write_instruction_def] >>
  `step_inst 0 C inst s = Abort ExHalt_abort (halt_state (set_returndata [] s))` by
    simp[static_write_instruction_step] >>
  drule_all raw_reachable_primitive_abort >> strip_tac >>
  drule contextRawReachableTheory.raw_reachable_members >> strip_tac >>
  `wf_function fn /\ active_inst fn inst s` by
    (fs[listTheory.EVERY_MEM] >> metis_tac[contextRawReachableTheory.raw_reachable_active]) >>
  drule_all wf_active_lookup >> strip_tac >>
  fs[static_write_free_def] >>
  first_x_assum (qspecl_then [`n`, `inst`, `s`] mp_tac) >>
  simp[static_write_abort_at_def] >> metis_tac[]
QED

Theorem raw_reachable_entry_reset[local]:
  raw_reachable (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)
    C fn inst s ==> raw_reachable vs C fn inst s
Proof
  qsuff_tac `!entry C fn inst s. raw_reachable entry C fn inst s ==>
    !vs lbl. entry = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|> ==>
    raw_reachable vs C fn inst s` >- metis_tac[] >>
  ho_match_mp_tac raw_reachable_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> gvs[venom_state_fupdfupds]
  >- (irule raw_reachable_entry >> metis_tac[])
  >- (irule raw_reachable_next >> metis_tac[])
  >- (irule raw_reachable_block >> metis_tac[])
  >> irule raw_reachable_callee >> metis_tac[]
QED

Theorem static_shadow_no_write_agree[local]:
  vs.vs_call_ctx.cc_static /\ ~static_write_executed C (static_shadow vs) ==>
  static_shadow_run_agree vs (static_shadow vs) (run_context fuel C vs)
    (run_context fuel C (static_shadow vs))
Proof
  strip_tac >>
  Cases_on `C.ctx_entry` >> simp[run_context_def] >>
  rename1 `C.ctx_entry = SOME nm` >>
  Cases_on `lookup_function nm C.ctx_functions` >> simp[run_function_def] >>
  rename1 `lookup_function nm C.ctx_functions = SOME root` >>
  Cases_on `fn_entry_label root` >> simp[] >>
  rename1 `fn_entry_label root = SOME lbl` >>
  qabbrev_tac `entry = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  qabbrev_tac `shadow_entry = static_shadow vs with
    <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  `entry.vs_call_ctx.cc_static /\ static_shadow_rel entry shadow_entry /\
   MEM root C.ctx_functions` by
    (simp[Abbr `entry`, Abbr `shadow_entry`, static_shadow_rel_updates,
          static_shadow_rel_initial] >> metis_tac[venomInstTheory.lookup_function_MEM]) >>
  mp_tac (Q.SPECL [`[]`, `0`, `fuel`, `C`, `root`, `entry`, `shadow_entry`]
    (cj 3 (MATCH_MP (Q.INST [`located` |-> `F`] static_shadow_execution_mutual)
                    (Q.INST [`located` |-> `F`] static_shadow_primitive_execution)))) >>
  simp[] >> strip_tac
  >- (rename1 `MEM (key,fn,i,th) _` >>
      `raw_reachable shadow_entry C fn i th` by
        (irule dftFinitePacketReachabilityTheory.dft_packet_trace_raw_reachable >> simp[Abbr `shadow_entry`] >> metis_tac[]) >>
      `raw_reachable (static_shadow vs) C fn i th` by
        (irule raw_reachable_entry_reset >> qexists_tac `lbl` >> fs[Abbr `shadow_entry`]) >>
      `static_write_op i t` by metis_tac[static_write_instruction_op] >>
      `static_write_op i th` by metis_tac[static_shadow_write_op] >>
      fs[static_write_executed_def] >> metis_tac[]) >>
  `entry.vs_outcomes = vs.vs_outcomes /\
   shadow_entry.vs_outcomes = (static_shadow vs).vs_outcomes` by
    simp[Abbr `entry`, Abbr `shadow_entry`] >>
  Cases_on `run_blocks fuel C root entry` >> fs[] >> metis_tac[]
QED

(* Absence of static-write aborts excludes reached writes in the shadow.
   Without a reached write, the two runs agree kind for kind. *)
Theorem static_shadow_identification:
  vs.vs_call_ctx.cc_static ==>
  (EVERY wf_function C.ctx_functions /\ static_write_free C vs ==>
   ~static_write_executed C (static_shadow vs)) /\
  (~static_write_executed C (static_shadow vs) ==>
   !fuel. static_shadow_run_agree vs (static_shadow vs) (run_context fuel C vs)
            (run_context fuel C (static_shadow vs)))
Proof
  metis_tac[static_write_free_shadow_no_write, static_shadow_no_write_agree]
QED

Theorem shadow_static_ok_no_store[local]:
  s.vs_call_ctx.cc_static /\ step_inst fuel C i s = OK t ==>
  i.inst_opcode <> SSTORE /\ i.inst_opcode <> TSTORE
Proof
  strip_tac >> conj_tac >> strip_tac >> fs[step_inst_non_invoke] >>
  with_opcode_clause (fn clauses => fs(clauses @ [exec_write2_def, AllCaseEqs()])) >>
  rpt strip_tac >> gvs[eval_operands_def, AllCaseEqs()]
QED

Theorem shadow_step_ghost[local]:
  static_shadow_rel s sh /\ static_shadow_rel t th /\
  i.inst_opcode <> SSTORE /\ i.inst_opcode <> TSTORE /\
  tn.t_stor = {} /\ tn.t_trans = {} ==>
  step_prov PG G i t = step_prov PG G i th /\
  step_taint i s t tn = step_taint i sh th tn /\
  (step_taint i sh th tn).t_stor = {} /\ (step_taint i sh th tn).t_trans = {}
Proof
  strip_tac >>
  `!op. eval_operand op sh = eval_operand op s` by simp[static_shadow_rel_eval_operand] >>
  `!ops. eval_operands ops sh = eval_operands ops s` by simp[static_shadow_rel_eval_operands] >>
  `sh.vs_call_entry_fmp = s.vs_call_entry_fmp /\ sh.vs_fmp = s.vs_fmp /\
   sh.vs_allocas = s.vs_allocas /\ th.vs_returndata = t.vs_returndata /\
   th.vs_allocas = t.vs_allocas /\ th.vs_fmp = t.vs_fmp /\ th.vs_vars = t.vs_vars` by
    fs[static_shadow_rel_def, static_shadow_def, venom_state_component_equality] >>
  `source_memory_write_ranges i sh = source_memory_write_ranges i s` by
    simp[codegenRelTheory.source_memory_write_ranges_def,
         codegenRelTheory.fixed_source_write_range_def, codegenRelTheory.sized_source_write_range_def] >>
  simp[step_prov_def, out_prov_def, lookup_var_def, step_taint_def, mem_taint_def,
    step_writes_def, new_site_bytes_def, written_taint_def, out_taint_def, imm_taint_def,
    store_taint_def, adopt_reset_def] >> rpt IF_CASES_TAC >> simp[]
QED

Theorem shadow_block_ghost[local]:
  static_shadow_rel s sh ==>
  entry_prov fn s G = entry_prov fn sh G /\
  entry_taint_vars fn s tn = entry_taint_vars fn sh tn /\
  (entry_taint_vars fn sh tn).t_stor = tn.t_stor /\
  (entry_taint_vars fn sh tn).t_trans = tn.t_trans
Proof
  strip_tac >>
  `sh.vs_current_bb = s.vs_current_bb /\ sh.vs_prev_bb = s.vs_prev_bb` by
    fs[static_shadow_rel_def, static_shadow_def, venom_state_component_equality] >>
  simp[entry_prov_def, entry_taint_vars_def] >> CASE_TAC >> simp[]
QED

Theorem shadow_frame_raw[local]:
  EVERY wf_function C.ctx_functions /\ frame_reachable F vs C stk PG G tn fn i s ==>
  raw_reachable vs C fn i s
Proof
  strip_tac >> drule frame_reachable_raw_certificate_labels >>
  fs[listTheory.EVERY_MEM, wf_function_def]
QED

Theorem shadow_reached_intret[local]:
  s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\
  s.vs_outcomes = DROP k vs.vs_outcomes /\
  sh.vs_outcomes = DROP k (static_shadow vs).vs_outcomes /\
  EVERY wf_function C.ctx_functions /\ raw_reachable vs C fn i s /\
  static_write_free C vs /\ step_inst fuel C i sh = IntRet ret th ==>
  ?t. step_inst fuel C i s = IntRet ret t /\ shadow_reached vs t th
Proof
  strip_tac >> drule_all shadow_reachable_agree >>
  disch_then (qspec_then `fuel` mp_tac) >>
  mp_tac (Q.SPECL [`fuel`, `C`, `i`, `s`, `sh`] (cj 1 static_shadow_runs)) >>
  Cases_on `step_inst fuel C i s` >> simp[static_shadow_result_rel_def] >>
  rpt strip_tac >> simp[] >> qexists_tac `k' + k` >> simp[DROP_DROP_T]
QED

Theorem shadow_reached_return[local]:
  caller.vs_call_ctx.cc_static /\ static_shadow_rel caller caller_h /\
  t.vs_call_ctx.cc_static /\ static_shadow_rel t th /\
  t.vs_outcomes = DROP k vs.vs_outcomes /\ th.vs_outcomes = DROP k (static_shadow vs).vs_outcomes /\
  bind_outputs outs ret.iret_values (adopt_return_fmp ret (merge_callee_state caller_h th)) = SOME uh ==>
  ?u. bind_outputs outs ret.iret_values (adopt_return_fmp ret (merge_callee_state caller t)) = SOME u /\
      shadow_reached vs u uh
Proof
  strip_tac >>
  qabbrev_tac `m = adopt_return_fmp ret (merge_callee_state caller t)` >>
  qabbrev_tac `mh = adopt_return_fmp ret (merge_callee_state caller_h th)` >>
  `static_shadow_rel m mh /\ m.vs_call_ctx.cc_static /\
   m.vs_outcomes = t.vs_outcomes /\ mh.vs_outcomes = th.vs_outcomes` by
    (simp[Abbr `m`, Abbr `mh`, static_shadow_rel_adopt_return, static_shadow_rel_merge_callee] >>
     Cases_on `ret.iret_adopt_fmp` >> simp[adopt_return_fmp_def, merge_callee_state_def]) >>
  Cases_on `bind_outputs outs ret.iret_values m`
  >- (fs[bind_outputs_def, AllCaseEqs()]) >>
  drule_all static_shadow_bind_outputs >> strip_tac >> gvs[] >>
  imp_res_tac bind_outputs_oracle >> simp[] >> qexists_tac `k` >> simp[]
QED

Overload shadow_saved_frames = ``LIST_REL
  (\f0 f. f0 with cf_state := f.cf_state = f /\
          static_shadow_rel f0.cf_state f.cf_state /\ f0.cf_state.vs_call_ctx.cc_static)``

Theorem shadow_frame_step[local]:
  s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\
  s.vs_outcomes = DROP k vs.vs_outcomes /\
  sh.vs_outcomes = DROP k (static_shadow vs).vs_outcomes /\
  EVERY wf_function C.ctx_functions /\ frame_reachable F vs C stk PG G tn fn i s /\
  static_write_free C vs /\ step_inst fuel C i sh = OK th /\
  tn.t_stor = {} /\ tn.t_trans = {} ==>
  ?t. step_inst fuel C i s = OK t /\ shadow_reached vs t th /\
      step_prov PG G i t = step_prov PG G i th /\
      step_taint i s t tn = step_taint i sh th tn /\
      (step_taint i sh th tn).t_stor = {} /\ (step_taint i sh th tn).t_trans = {}
Proof
  strip_tac >> drule_all shadow_frame_raw >> strip_tac >>
  drule_all shadow_reached_ok >> strip_tac >>
  drule_all shadow_static_ok_no_store >> strip_tac >>
  mp_tac (Q.INST [`s` |-> `s`, `sh` |-> `sh`, `t` |-> `t`, `th` |-> `th`]
    shadow_step_ghost) >> simp[] >> strip_tac >>
  qexists_tac `k'` >> simp[]
QED

Theorem shadow_saved_frames_result[local]:
  shadow_saved_frames stk0 stk ==>
  LIST_REL (\f0 f. f0 with cf_state := f.cf_state = f /\
                   static_shadow_rel f0.cf_state f.cf_state) stk0 stk
Proof
  qid_spec_tac `stk` >> Induct_on `stk0` >> Cases >> simp[] >> metis_tac[]
QED

Theorem shadow_guarded_frame_reachable_induction:
  !Q sh0 C stk PG G tn fn inst sh.
    frame_reachable_while F Q sh0 C stk PG G tn fn inst sh ==>
    !vs. sh0 = static_shadow vs /\ vs.vs_call_ctx.cc_static /\
         static_write_free C vs /\ EVERY wf_function C.ctx_functions /\
         (!G tn fn i s sh. static_shadow_rel s sh ==> (Q G tn fn i s <=> Q G tn fn i sh)) ==>
    tn.t_stor = {} /\ tn.t_trans = {} /\
    ?stk0 s. frame_reachable_while F Q vs C stk0 PG G tn fn inst s /\
      shadow_reached vs s sh /\ shadow_saved_frames stk0 stk
Proof
  ho_match_mp_tac frame_reachable_while_ind >> rpt conj_tac
  >- suspend "entry"
  >- suspend "next"
  >- suspend "block"
  >- suspend "call"
  >> suspend "ret"
QED

Resume shadow_guarded_frame_reachable_induction[entry]:
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >> gvs[entry_taint_def] >>
  drule_all shadow_reached_entry >> strip_tac >>
  qexists_tac `s` >> simp[GSYM entry_taint_def] >>
  conj_tac
  >- (irule frame_reachable_while_entry >> metis_tac[static_shadow_active_inst]) >>
  qexists_tac `k` >> simp[]
QED

Resume shadow_guarded_frame_reachable_induction[next]:
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >> gvs[] >>
  qpat_x_assum `!vs'. _` (qspec_then `vs` mp_tac) >> simp[] >> strip_tac >>
  imp_res_tac decodeStopReachTheory.frame_reachable_while_unrestricted >>
  drule_all shadow_frame_step >> strip_tac >> simp[] >>
  `sh.vs_inst_idx = s.vs_inst_idx` by metis_tac[shadow_reached_cursor] >>
  `static_shadow_rel (t with vs_inst_idx := SUC s.vs_inst_idx)
                     (s' with vs_inst_idx := SUC sh.vs_inst_idx)` by
    simp[static_shadow_rel_updates] >>
  qexistsl_tac [`stk0`, `t with vs_inst_idx := SUC s.vs_inst_idx`] >>
  simp[] >> conj_tac
  >- (mp_tac (Q.SPECL [`F`, `Q`, `vs`, `C`, `stk0`, `PG`, `G`, `tn`, `fn`,
        `inst`, `inst'`, `s`, `t`, `fuel`] frame_reachable_while_next) >>
      simp[] >> metis_tac[static_shadow_active_inst]) >>
  qexists_tac `k'` >> simp[]
QED

Resume shadow_guarded_frame_reachable_induction[block]:
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >> gvs[] >>
  qpat_x_assum `!vs'. _` (qspec_then `vs` mp_tac) >> simp[] >> strip_tac >>
  imp_res_tac decodeStopReachTheory.frame_reachable_while_unrestricted >>
  drule_all shadow_frame_raw >> strip_tac >>
  drule_all shadow_reached_ok >> strip_tac >>
  drule_all shadow_reached_block >> strip_tac >>
  `entry_prov fn t G = entry_prov fn s' G /\
   entry_taint_vars fn t tn = entry_taint_vars fn s' tn /\
   (entry_taint_vars fn s' tn).t_stor = tn.t_stor /\
   (entry_taint_vars fn s' tn).t_trans = tn.t_trans` by metis_tac[shadow_block_ghost] >>
  simp[] >> qexistsl_tac [`stk0`, `t'`] >> simp[] >>
  conj_tac
  >- (mp_tac (Q.SPECL [`F`, `Q`, `vs`, `C`, `stk0`, `PG`, `G`, `tn`, `fn`,
        `inst`, `inst'`, `s`, `t`, `t'`, `fuel`] frame_reachable_while_block) >>
      simp[] >> metis_tac[shadow_reached_cursor, static_shadow_active_inst]) >>
  qexists_tac `k''` >> simp[]
QED

Resume shadow_guarded_frame_reachable_induction[call]:
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >> gvs[] >>
  qpat_x_assum `!vs'. _` (qspec_then `vs` mp_tac) >> simp[] >> strip_tac >>
  drule_all shadow_reached_callee >> strip_tac >>
  qexistsl_tac [`<|cf_fn := fn; cf_inst := inst; cf_state := s;
                   cf_params := PG; cf_prov := G; cf_tvar := tn.t_var|> :: stk0`, `t`] >>
  simp[] >> conj_tac
  >- (mp_tac (Q.SPECL [`F`, `Q`, `vs`, `C`, `stk0`, `PG`, `G`, `tn`, `fn`,
        `inst`, `s`, `nm`, `ops`, `fn'`, `args`, `c`, `t`, `inst'`] frame_reachable_while_call) >>
      simp[] >> metis_tac[static_shadow_rel_eval_operands, static_shadow_active_inst]) >>
  qexists_tac `k'` >> simp[]
QED

Resume shadow_guarded_frame_reachable_induction[ret]:
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >> gvs[] >>
  qpat_x_assum `!vs'. _` (qspec_then `vs` mp_tac) >> simp[] >> strip_tac >> gvs[] >>
  qmatch_asmsub_rename_tac `frame_reachable_while F Q vs C (saved::rest) PG G tn fn inst s` >>
  `saved.cf_fn = f.cf_fn /\ saved.cf_inst = f.cf_inst /\ saved.cf_params = f.cf_params /\
   saved.cf_prov = f.cf_prov /\ saved.cf_tvar = f.cf_tvar` by
    (qpat_assum `saved with cf_state := f.cf_state = f` mp_tac >>
     simp[call_frame_component_equality]) >>
  imp_res_tac decodeStopReachTheory.frame_reachable_while_unrestricted >>
  drule_all shadow_frame_raw >> strip_tac >>
  drule_all shadow_reached_intret >> strip_tac >>
  rename1 `step_inst fuel C inst s = IntRet ret returned` >>
  drule_all shadow_reached_return >> strip_tac >>
  `f.cf_state.vs_inst_idx = saved.cf_state.vs_inst_idx` by metis_tac[shadow_reached_cursor] >>
  `static_shadow_rel (u with vs_inst_idx := SUC saved.cf_state.vs_inst_idx)
                     (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx)` by
    simp[static_shadow_rel_updates] >>
  qexistsl_tac [`rest`, `u with vs_inst_idx := SUC saved.cf_state.vs_inst_idx`] >>
  simp[] >> conj_tac
  >- (mp_tac (Q.SPECL [`F`, `Q`, `vs`, `C`, `saved`, `rest`, `PG`, `G`, `tn`, `fn`,
        `inst`, `s`, `ret`, `returned`, `u`, `inst'`, `fuel`] frame_reachable_while_ret) >>
      simp[] >> metis_tac[static_shadow_active_inst]) >>
  qexists_tac `k''` >> simp[]
QED

Finalise shadow_guarded_frame_reachable_induction[local]

Theorem shadow_frame_reachable_induction[local]:
  !sh0 C stk PG G tn fn inst sh.
    frame_reachable F sh0 C stk PG G tn fn inst sh ==>
    !vs. sh0 = static_shadow vs /\ vs.vs_call_ctx.cc_static /\
         static_write_free C vs /\ EVERY wf_function C.ctx_functions ==>
    tn.t_stor = {} /\ tn.t_trans = {} /\
    ?stk0 s. frame_reachable F vs C stk0 PG G tn fn inst s /\
      shadow_reached vs s sh /\ shadow_saved_frames stk0 stk
Proof
  REWRITE_TAC [GSYM decodeStopReachTheory.frame_reachable_unguarded] >>
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  drule shadow_guarded_frame_reachable_induction >>
  disch_then (qspec_then `vs` mp_tac) >> simp[]
QED

(* Every frame-reachable shadow state is the shadow of a frame-reachable
   static state, with related saved frames, the same provenance and
   variable taint, the same outcomes consumed, and no more storage or
   transient taint: only the
   shadow can adopt a call's outcome, which clears those two. *)
Theorem static_shadow_frame_reachable_converse:
  vs.vs_call_ctx.cc_static /\ static_write_free C vs /\
  EVERY wf_function C.ctx_functions /\
  frame_reachable F (static_shadow vs) C stk PG G tn fn inst sh ==>
  ?stk0 tn0 s.
    frame_reachable F vs C stk0 PG G tn0 fn inst s /\ static_shadow_rel s sh /\
    (?k. s.vs_outcomes = DROP k vs.vs_outcomes /\
         sh.vs_outcomes = DROP k (static_shadow vs).vs_outcomes) /\
    LIST_REL (\f0 f. f0 with cf_state := f.cf_state = f /\
                     static_shadow_rel f0.cf_state f.cf_state) stk0 stk /\
    tn0.t_mem = tn.t_mem /\ tn0.t_var = tn.t_var /\ tn0.t_imm = tn.t_imm /\
    tn.t_stor SUBSET tn0.t_stor /\ tn.t_trans SUBSET tn0.t_trans
Proof
  strip_tac >> drule shadow_frame_reachable_induction >>
  disch_then (qspec_then `vs` mp_tac) >> simp[] >> strip_tac >>
  qexistsl_tac [`stk0`, `tn`, `s`] >> simp[shadow_saved_frames_result] >>
  qexists_tac `k` >> simp[]
QED

Theorem shadow_decode_step_frame[local]:
  (pure_decode_opcode i.inst_opcode \/
   MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) /\
  step_inst_base i s = OK t ==>
  step_inst_base i (s with <|vs_call_ctx := cc; vs_outcomes := os; vs_requests := rs|>) =
    OK (t with <|vs_call_ctx := cc; vs_outcomes := os; vs_requests := rs|>)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> Cases_on `i.inst_opcode = NOP`
  >- with_opcode_clause fs >>
  `!op. eval_operand op
    (s with <|vs_call_ctx := cc; vs_outcomes := os; vs_requests := rs|>) =
    eval_operand op s` by (Cases >> simp[eval_operand_def, lookup_var_def]) >>
  mp_tac (Q.INST [`i'` |-> `i`, `u` |-> `s`, `u1` |-> `t`,
    `t` |-> `s with <|vs_call_ctx := cc; vs_outcomes := os; vs_requests := rs|>`]
    readWindowTransportTheory.decode_window_step_operand_values) >>
  simp[listTheory.LIST_REL_EL_EQN, eval_operand_def, lookup_var_def] >>
  fs[] >> strip_tac >> gvs[update_var_def, venom_state_fupdcanon]
QED

Theorem shadow_pure_decode_frame[local]:
  pure_decode_run xs s ==>
  pure_decode_run xs (s with <|vs_call_ctx := cc; vs_outcomes := os; vs_requests := rs|>)
Proof
  qid_spec_tac `s` >> Induct_on `xs` >> simp[decodeAbortDefsTheory.pure_decode_run_def] >>
  rpt gen_tac >> disch_then DISJ_CASES_TAC
  >- (disj1_tac >> fs[decodeAbortDefsTheory.decode_fault_at_def] >>
      Cases_on `c` >> fs[eval_operand_def, lookup_var_def]) >>
  pop_assum (CONJUNCTS_THEN2 assume_tac (qx_choose_then `u` strip_assume_tac)) >>
  disj2_tac >> asm_rewrite_tac[] >>
  qexists_tac `u with <|vs_call_ctx := cc; vs_outcomes := os; vs_requests := rs|>` >>
  conj_tac >- metis_tac[shadow_decode_step_frame, listTheory.MEM] >>
  first_x_assum (qspec_then `u with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >>
  simp[venom_state_fupdcanon]
QED

Theorem shadow_decode_prefix_frame[local]:
  decode_abort_prefix_at bb s ==>
  decode_abort_prefix_at bb
    (s with <|vs_call_ctx := cc; vs_outcomes := os; vs_requests := rs|>)
Proof
  simp[decodeAbortDefsTheory.decode_abort_prefix_at_def] >> IF_CASES_TAC >> simp[] >>
  strip_tac >- (
    qexistsl_tac [`m`,
      `s' with <|vs_call_ctx := cc; vs_outcomes := os; vs_requests := rs|>`, `out`] >>
    asm_rewrite_tac[] >>
    conj_tac >- metis_tac[shadow_decode_step_frame, listTheory.MEM] >>
    gen_tac >> first_x_assum (qspec_then `v` mp_tac) >>
    disch_then (mp_tac o MATCH_MP shadow_pure_decode_frame) >>
    simp[update_var_def, venom_state_fupdcanon]) >>
  metis_tac[shadow_pure_decode_frame]
QED

Theorem shadow_decode_reloc_frame[local]:
  decode_prefix_reloc_ok G tn fn s ==>
  decode_prefix_reloc_ok G tn fn
    (s with <|vs_call_ctx := cc; vs_outcomes := os; vs_requests := rs|>)
Proof
  simp[decode_prefix_reloc_ok_def] >> strip_tac >> qexists_tac `bb` >> simp[] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `t.vs_call_ctx = cc` (SUBST_ALL_TAC o SYM) >>
  qpat_assum `!reloc t. _`
    (qspecl_then [`reloc`, `t with vs_call_ctx := s.vs_call_ctx`] mp_tac) >>
  simp[lookup_var_def] >>
  impl_tac >- (fs[lookup_var_def] >> metis_tac[]) >>
  IF_CASES_TAC >> simp[] >> strip_tac
  >- (qexistsl_tac [`m`, `t' with <|vs_call_ctx := t.vs_call_ctx;
        vs_outcomes := t.vs_outcomes; vs_requests := t.vs_requests|>`, `out`] >>
      asm_rewrite_tac[] >> conj_tac
      >- (mp_tac (Q.INST [`i` |-> `EL s.vs_inst_idx bb.bb_instructions`,
            `s` |-> `t with vs_call_ctx := s.vs_call_ctx`, `t` |-> `t'`,
            `cc` |-> `t.vs_call_ctx`, `os` |-> `t.vs_outcomes`,
            `rs` |-> `t.vs_requests`] shadow_decode_step_frame) >>
          simp[venom_state_fupdcanon] >> metis_tac[]) >>
      gen_tac >> mp_tac (Q.INST
        [`s` |-> `update_var out v t' with vs_inst_idx := SUC t.vs_inst_idx`,
         `xs` |-> `TAKE (m - s.vs_inst_idx) (DROP (SUC s.vs_inst_idx) bb.bb_instructions)`,
         `cc` |-> `t.vs_call_ctx`, `os` |-> `t.vs_outcomes`, `rs` |-> `t.vs_requests`]
        shadow_pure_decode_frame) >>
      simp[update_var_def, venom_state_fupdcanon] >>
      fs[update_var_def]) >>
  mp_tac (Q.INST [`s` |-> `t with vs_call_ctx := s.vs_call_ctx`,
    `xs` |-> `DROP s.vs_inst_idx bb.bb_instructions`,
    `cc` |-> `t.vs_call_ctx`, `os` |-> `t.vs_outcomes`, `rs` |-> `t.vs_requests`]
    shadow_pure_decode_frame) >>
  simp[venom_state_fupdcanon]
QED

Theorem shadow_decode_prefix_eq[local]:
  decode_abort_prefix_at bb (s with <|vs_call_ctx := cc; vs_outcomes := os; vs_requests := rs|>) <=>
  decode_abort_prefix_at bb s
Proof
  eq_tac >- (
    mp_tac (Q.INST [`s` |-> `s with <|vs_call_ctx := cc; vs_outcomes := os; vs_requests := rs|>`,
      `cc` |-> `s.vs_call_ctx`, `os` |-> `s.vs_outcomes`, `rs` |-> `s.vs_requests`]
      shadow_decode_prefix_frame) >> simp[venom_state_fupdcanon]) >>
  metis_tac[shadow_decode_prefix_frame]
QED

Theorem shadow_decode_reloc_eq[local]:
  decode_prefix_reloc_ok G tn fn (s with <|vs_call_ctx := cc; vs_outcomes := os; vs_requests := rs|>) <=>
  decode_prefix_reloc_ok G tn fn s
Proof
  eq_tac >- (
    mp_tac (Q.INST [`s` |-> `s with <|vs_call_ctx := cc; vs_outcomes := os; vs_requests := rs|>`,
      `cc` |-> `s.vs_call_ctx`, `os` |-> `s.vs_outcomes`, `rs` |-> `s.vs_requests`]
      shadow_decode_reloc_frame) >> simp[venom_state_fupdcanon]) >>
  metis_tac[shadow_decode_reloc_frame]
QED

Theorem shadow_decode_stop_frame[local]:
  static_shadow_rel s sh ==> (decode_stop G tn fn s <=> decode_stop G tn fn sh)
Proof
  simp[static_shadow_rel_normal_form] >> strip_tac >>
  simp[decode_stop_def, static_shadow_def, venom_state_fupdcanon,
       decodeAbortDefsTheory.in_decode_abort_prefix_def,
       shadow_decode_prefix_eq, shadow_decode_reloc_eq]
QED

(* The two decode conditions do not read the flag, nor what a shadow masks. *)
Theorem static_shadow_rel_decode:
  static_shadow_rel s sh ==>
  (decode_stop G tn fn sh <=> decode_stop G tn fn s) /\
  (decode_read_at fn inst sh <=> decode_read_at fn inst s)
Proof
  strip_tac >> conj_tac >- metis_tac[shadow_decode_stop_frame] >>
  fs[static_shadow_rel_normal_form] >>
  simp[decodeAbortDefsTheory.decode_read_at_def, static_shadow_def, venom_state_fupdcanon, shadow_decode_prefix_eq]
QED

Theorem static_shadow_rel_memory_ranges:
  static_shadow_rel s sh ==>
  source_memory_read_ranges inst sh = source_memory_read_ranges inst s /\
  source_memory_write_ranges inst sh = source_memory_write_ranges inst s
Proof
  strip_tac >>
  `!op. eval_operand op sh = eval_operand op s` by simp[static_shadow_rel_eval_operand] >>
  `!ops. eval_operands ops sh = eval_operands ops s` by simp[static_shadow_rel_eval_operands] >>
  `sh.vs_call_entry_fmp = s.vs_call_entry_fmp /\ sh.vs_fmp = s.vs_fmp /\
   sh.vs_allocas = s.vs_allocas` by
    fs[static_shadow_rel_def, static_shadow_def, venom_state_component_equality] >>
  simp[contextCodegenRelTheory.source_memory_read_ranges_def,
       contextCodegenRelTheory.dret_memory_read_ranges_def,
       contextCodegenRelTheory.memory_range_of_operands_def,
       codegenRelTheory.source_memory_write_ranges_def,
       codegenRelTheory.fixed_source_write_range_def, codegenRelTheory.sized_source_write_range_def]
QED

Theorem shadow_ptr_state[local]:
  static_shadow_rel s sh ==>
  (ptr_state_ok lo G tn fn inst sh <=> ptr_state_ok lo G tn fn inst s) /\
  (decode_stop G tn fn sh <=> decode_stop G tn fn s) /\
  (allocas_from lo sh <=> allocas_from lo s) /\
  (allocas_below_fmp sh <=> allocas_below_fmp s)
Proof
  strip_tac >> drule static_shadow_rel_memory_ranges >> strip_tac >>
  `!op. eval_operand op sh = eval_operand op s` by simp[static_shadow_rel_eval_operand] >>
  drule (iffLR static_shadow_rel_normal_form) >> strip_tac >>
  simp[ptr_state_ok_def, access_ok_def, taint_ok_def, static_shadow_def,
       contextCodegenRelTheory.in_revert_forward_def,
       allocas_from_def, allocas_below_fmp_def, GSYM static_shadow_rel_normal_form,
       GSYM shadow_decode_stop_frame]
QED

Theorem shadow_ptr_discipline[local]:
  vs.vs_call_ctx.cc_static /\ static_write_free C vs /\
  EVERY wf_function C.ctx_functions /\ ptr_discipline F lo C vs ==>
  ptr_discipline F lo C (static_shadow vs)
Proof
  rw[ptr_discipline_def] >- simp[static_shadow_def] >>
  qexists_tac `P` >> simp[] >> rpt strip_tac >>
  drule shadow_guarded_frame_reachable_induction >> disch_then (qspec_then `vs` mp_tac) >>
  simp[shadow_decode_stop_frame] >> strip_tac >>
  first_x_assum drule >> drule shadow_ptr_state >> simp[]
QED

Theorem shadow_mem_inv[local]:
  vs.vs_call_ctx.cc_static /\ static_write_free C vs /\
  EVERY wf_function C.ctx_functions /\ mem_inv M C vs /\
  (!fn i s sh. static_shadow_rel s sh /\ M C fn i s ==> N C fn i sh) ==>
  mem_inv N C (static_shadow vs)
Proof
  simp[mem_inv_raw_reachable] >> rpt strip_tac >>
  drule_all static_shadow_raw_reachable_converse >> metis_tac[]
QED

Theorem shadow_raw_mem[local]:
  static_shadow_rel s sh ==> (raw_mem_ok C fn inst sh <=> raw_mem_ok C fn inst s)
Proof
  strip_tac >> drule static_shadow_rel_memory_ranges >> strip_tac >>
  `!op. eval_operand op sh = eval_operand op s` by simp[static_shadow_rel_eval_operand] >>
  drule static_shadow_rel_decode >> strip_tac >>
  drule (iffLR static_shadow_rel_normal_form) >> strip_tac >>
  simp[raw_mem_ok_def, inst_mem_ok_in_fn_def, inst_mem_below_frontiers_def,
       dalloca_no_wrap_def, contextCodegenRelTheory.in_revert_forward_def,
       static_shadow_def]
QED

Theorem shadow_frame_reachable_exact[local]:
  vs.vs_call_ctx.cc_static /\ static_write_free C vs /\
  EVERY wf_function C.ctx_functions /\
  frame_reachable F (static_shadow vs) C stk PG G tn fn inst sh ==>
  tn.t_stor = {} /\ tn.t_trans = {} /\
  ?stk0 s. frame_reachable F vs C stk0 PG G tn fn inst s /\ shadow_reached vs s sh
Proof
  strip_tac >>
  drule shadow_frame_reachable_induction >> disch_then (qspec_then `vs` mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem shadow_final_taint[local]:
  vs.vs_call_ctx.cc_static /\ static_write_free C vs /\
  EVERY wf_function C.ctx_functions /\
  final_taint F (static_shadow vs) C th tn R ==>
  ?t. static_shadow_rel t th /\ final_taint F vs C t tn R
Proof
  rw[final_taint_def] >>
  drule_all shadow_frame_reachable_exact >> strip_tac >>
  rename1 `frame_reachable F (static_shadow vs) C stk PG G T0 fn inst sh` >>
  rename1 `frame_reachable F vs C stk0 PG G T0 fn inst s` >>
  rename1 `step_inst fuel C inst sh = Halt th` >>
  drule_all shadow_frame_raw >> strip_tac >>
  drule_all shadow_reachable_agree >> disch_then (qspec_then `fuel` mp_tac) >>
  Cases_on `step_inst fuel C inst s` >> simp[] >> strip_tac >> gvs[] >>
  rename1 `step_inst fuel C inst s = Halt t` >>
  `inst.inst_opcode <> SSTORE /\ inst.inst_opcode <> TSTORE` by
    (mp_tac (Q.SPECL [`fuel`,`C`,`inst`,`sh`] step_inst_non_invoke) >> simp[] >>
     disch_then (strip_assume_tac o MATCH_MP step_inst_base_halt_opcodes o SYM) >> simp[]) >>
  mp_tac (Q.INST [`i` |-> `inst`, `tn` |-> `T0`] shadow_step_ghost) >>
  simp[] >> strip_tac >>
  `!op. eval_operand op sh = eval_operand op s` by simp[static_shadow_rel_eval_operand] >>
  `active_inst fn inst s` by metis_tac[static_shadow_active_inst] >>
  qexists_tac `t` >> simp[] >>
  qexistsl_tac [`stk0`,`PG`,`G`,`T0`,`fn`,`inst`,`s`,`fuel`] >>
  simp[ret_taint_def]
QED

Theorem shadow_taint_within[local]:
  vs.vs_call_ctx.cc_static /\ static_write_free C vs /\
  EVERY wf_function C.ctx_functions /\ taint_within F D C vs ==>
  taint_within F D C (static_shadow vs)
Proof
  strip_tac >> simp[taint_within_def] >> conj_tac
  >- (rpt strip_tac >> drule_all shadow_frame_reachable_exact >> simp[]) >>
  rpt strip_tac >> drule_all shadow_final_taint >> strip_tac >>
  fs[taint_within_def] >> drule static_shadow_rel_fields >> strip_tac >>
  `s_h.vs_immutables = t.vs_immutables /\ s_h.vs_returndata = t.vs_returndata` by
    fs[static_shadow_rel_def, static_shadow_def, venom_state_component_equality] >>
  simp[] >> metis_tac[]
QED

(* The entry rows selected_raw_memory gives at a static entry hold at its
   shadow, where the cleared chain starts. *)
Theorem static_shadow_entry_rows:
  vs.vs_call_ctx.cc_static /\ static_write_free C vs /\
  EVERY wf_function C.ctx_functions /\
  raw_unit_memory_ok C vs /\ ptr_discipline F lo C vs /\ taint_within F D C vs /\
  mem_inv dload_offset_ok C vs /\ mem_inv dload_headroom_ok C vs ==>
  raw_unit_memory_ok C (static_shadow vs) /\
  ptr_discipline F lo C (static_shadow vs) /\
  taint_within F D C (static_shadow vs) /\
  mem_inv dload_offset_ok C (static_shadow vs) /\
  mem_inv dload_headroom_ok C (static_shadow vs)
Proof
  `!s. raw_unit_memory_ok C s <=> mem_inv raw_mem_ok C s` by
    simp[raw_unit_memory_ok_def, mem_inv_def, raw_mem_ok_def] >>
  pop_assum (fn th => simp[th]) >> strip_tac >> rpt conj_tac
  >- (irule shadow_mem_inv >> simp[] >> qexists_tac `raw_mem_ok` >>
      rpt strip_tac >> metis_tac[shadow_raw_mem])
  >- (irule shadow_ptr_discipline >> simp[])
  >- (irule shadow_taint_within >> simp[])
  >- (irule shadow_mem_inv >> simp[] >> qexists_tac `dload_offset_ok` >>
      rpt strip_tac >> simp[] >> rpt strip_tac >>
      `!op. eval_operand op sh = eval_operand op s` by simp[static_shadow_rel_eval_operand] >>
      fs[dload_offset_ok_def, static_shadow_rel_normal_form, static_shadow_def] >> first_assum ACCEPT_TAC)
  >- (irule shadow_mem_inv >> simp[] >> qexists_tac `dload_headroom_ok` >>
      simp[] >> rpt strip_tac >>
      fs[dload_headroom_ok_def, static_shadow_rel_normal_form, static_shadow_def])
QED

Theorem static_shadow_dload_in_section:
  vs.vs_call_ctx.cc_static /\ static_write_free C vs /\
  EVERY wf_function C.ctx_functions /\
  mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
    s.vs_code = vs.vs_code /\ s.vs_data_section = vs.vs_data_section) C vs ==>
  mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
    s.vs_code = vs.vs_code /\ s.vs_data_section = vs.vs_data_section)
    C (static_shadow vs)
Proof
  strip_tac >>
  irule shadow_mem_inv >> simp[] >>
  qexists_tac `\ctx fn inst s. inst_dload_in_section inst s /\
      s.vs_code = vs.vs_code /\ s.vs_data_section = vs.vs_data_section` >>
  simp[] >> rpt strip_tac >>
  `!op. eval_operand op sh = eval_operand op s` by simp[static_shadow_rel_eval_operand] >>
  fs[inst_dload_in_section_def, static_shadow_rel_normal_form, static_shadow_def] >>
  first_assum ACCEPT_TAC
QED

(* ===== The request flag, at one place ===== *)

Overload static_request_suffix = ``\(rs:call_request list) ts.
  ?new. ts = rs ++ new /\ EVERY (\rq. rq.cr_static) new``

Overload static_request_result = ``\rs r. case r of
  OK t => static_request_suffix rs t.vs_requests
  | IntRet ir t => static_request_suffix rs t.vs_requests
  | Halt t => static_request_suffix rs t.vs_requests
  | Abort a t => static_request_suffix rs t.vs_requests
  | Error e => T``

Theorem static_request_suffix_trans[local]:
  static_request_suffix a b /\ static_request_suffix b c ==>
  static_request_suffix a c
Proof
  strip_tac >> qexists_tac `new ++ new'` >> gvs[listTheory.EVERY_APPEND]
QED

Theorem static_requests_base_ok[local]:
  s.vs_call_ctx.cc_static /\ step_inst_base i s = OK t ==>
  static_request_suffix s.vs_requests t.vs_requests
Proof
  Cases_on `MEM i.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]`
  >- (fs[] >> strip_tac >> with_opcode_clause gvs >>
      gvs[exec_ext_call_def, exec_delegatecall_def, exec_create_def,
          exec_result_11, AllCaseEqs(), update_var_def, record_request_def,
          venom_call_request_def] >>
      rpt strip_tac >> gvs[eval_operands_def] >>
      metis_tac[listTheory.EVERY_DEF]) >>
  strip_tac >> fs[] >> drule_all oracleExecPropsTheory.step_inst_base_oracle >>
  strip_tac >> qexists_tac `[]` >> simp[]
QED

Theorem static_requests_base[local]:
  s.vs_call_ctx.cc_static /\ i.inst_opcode <> INVOKE ==>
  static_request_result s.vs_requests (step_inst fuel C i s)
Proof
  strip_tac >> simp[step_inst_non_invoke] >> Cases_on `step_inst_base i s` >> simp[]
  >- metis_tac[static_requests_base_ok]
  >- (drule step_inst_base_halt_opcodes >> strip_tac >>
      with_opcode_clause gvs >>
      gvs[AllCaseEqs(), halt_state_def, set_returndata_def] >> qexists_tac `[]` >> simp[])
  >- (drule passSharedFrameTheory.step_inst_base_abort_requests >>
      strip_tac >> qexists_tac `[]` >> simp[]) >>
  `step_inst fuel C i s = IntRet i' v` by simp[step_inst_non_invoke] >>
  drule step_inst_intret_requests >> strip_tac >> qexists_tac `[]` >> simp[]
QED

Theorem static_requests_run:
  (!fuel C inst s. s.vs_call_ctx.cc_static ==>
    static_request_result s.vs_requests (step_inst fuel C inst s)) /\
  (!fuel C bb s. s.vs_call_ctx.cc_static ==>
    static_request_result s.vs_requests (exec_block fuel C bb s)) /\
  (!fuel C fn s. s.vs_call_ctx.cc_static ==>
    static_request_result s.vs_requests (run_blocks fuel C fn s))
Proof
  ho_match_mp_tac run_defs_ind >> rpt conj_tac
  >- suspend "request_step"
  >- suspend "request_block"
  >> suspend "request_run"
QED

Resume static_requests_run[request_step]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- (once_rewrite_tac[step_inst_def] >> simp[] >>
      rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
      gvs[setup_callee_def, AllCaseEqs()] >>
      imp_res_tac bind_outputs_oracle >> gvs[]) >>
  irule static_requests_base >> simp[]
QED

Resume static_requests_run[request_block]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  once_rewrite_tac[exec_block_def] >>
  Cases_on `get_instruction bb s.vs_inst_idx` >> simp[] >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME inst` >>
  Cases_on `step_inst fuel C inst s` >> gvs[] >>
  rename1 `step_inst fuel C inst s = OK u` >>
  Cases_on `is_terminator inst.inst_opcode`
  >- (Cases_on `u.vs_halted` >> gvs[] >> metis_tac[]) >>
  imp_res_tac step_inst_ok_preserves_call_ctx >> gvs[] >>
  Cases_on `exec_block fuel C bb (u with vs_inst_idx := SUC s.vs_inst_idx)` >>
  gvs[] >> metis_tac[static_request_suffix_trans]
QED

Resume static_requests_run[request_run]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  once_rewrite_tac[run_blocks_def] >>
  Cases_on `fuel` >> simp[] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> gvs[] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  reverse (qspecl_then [`s`,`bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs)
  >- simp[] >>
  drule eval_phis_only_updates_vs_vars >> strip_tac >>
  rename1 `eval_phis s bb.bb_instructions = OK phi` >> simp[] >>
  `phi.vs_call_ctx = s.vs_call_ctx /\ phi.vs_requests = s.vs_requests` by
    (qpat_assum `phi = _` (fn th => ONCE_REWRITE_TAC [th]) >> simp[]) >>
  Cases_on `exec_block n C bb (phi with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >>
  gvs[] >>
  rename1 `exec_block n C bb _ = OK u` >>
  Cases_on `u.vs_halted` >- (gvs[] >> metis_tac[]) >>
  imp_res_tac exec_block_preserves_call_ctx >> gvs[] >>
  Cases_on `run_blocks n C fn u` >> gvs[] >> metis_tac[static_request_suffix_trans]
QED

Finalise static_requests_run[local]

(* A static run records only static requests: a call takes the frame's
   flag (venom_call_request), and a CREATE aborts at the static guard
   before it records one. *)
Theorem static_run_new_requests_static:
  vs.vs_call_ctx.cc_static /\
  (run_context fuel C vs = Halt t \/ ?a. run_context fuel C vs = Abort a t) ==>
  ?new. t.vs_requests = vs.vs_requests ++ new /\ EVERY (\rq. rq.cr_static) new
Proof
  strip_tac >> fs[run_context_def, run_function_def, AllCaseEqs()] >>
  mp_tac (Q.SPECL [`fuel`,`C`,`entry_fn`,
    `vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>`]
    (cj 3 static_requests_run)) >> simp[]
QED

(* So the static run's requests are the shadow's with the flag set back,
   and a request relation proved against the shadow's requests is read
   against the static run's here, once. *)
Theorem static_shadow_run_requests:
  vs.vs_call_ctx.cc_static /\
  (run_context fuel C vs = Halt t \/ ?a. run_context fuel C vs = Abort a t) /\
  static_shadow_rel t t' ==>
  t.vs_requests =
    vs.vs_requests ++
    MAP (\rq. rq with cr_static := T) (DROP (LENGTH vs.vs_requests) t'.vs_requests)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all static_run_new_requests_static >> strip_tac >>
  `!rs. MAP (\rq:call_request. rq with cr_static := T)
             (MAP (\rq. rq with cr_static := F) rs) =
         MAP (\rq. rq with cr_static := T) rs` by
    (Induct >> simp[call_request_fupdcanon]) >>
  `!rs. EVERY (\rq. rq.cr_static) rs ==> MAP (\rq. rq with cr_static := T) rs = rs` by
    (Induct >> simp[call_request_component_equality]) >>
  fs[static_shadow_rel_def, static_shadow_def, venom_state_component_equality, Excl "MAP_APPEND"] >>
  qpat_x_assum `MAP _ t'.vs_requests = _`
    (mp_tac o AP_TERM ``DROP (LENGTH vs.vs_requests):call_request list -> call_request list``) >>
  simp[GSYM listTheory.MAP_DROP, DROP_LENGTH_APPEND] >>
  disch_then (mp_tac o AP_TERM ``MAP (\rq:call_request. rq with cr_static := T)``) >>
  simp[]
QED
