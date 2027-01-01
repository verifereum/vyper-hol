(*
 * Scratch texts for the positions of the O2 gas stretch stage: the bridge
 * from one state in one context to mid_fn_rel, and the event half of its
 * premise from a per-pass certificate.
 *)
Theory o2StretchStageBridge
Ancestors
  o2MiddleStretchDefs midRu45Padding ctxLookupAgree gasEventPadding gasEvents
  gasCount o1PassLift venomExecSemantics venomInst venomState relation list
  ptrSafeRun frameFinitePrefix midAc49EventPrefix opcodeClass
  arithmetic rich_list stateEquiv gasOracleReplay
  o2MiddleStretch midRu45Close midAc49Complete gasEventsFuel fmpPruneSim
  stateFrame passSimulationDefs venomWf venomExecProofs

(* ===== The bridge ===== *)

Triviality bridge_mid_frame_trans:
  mid_frame_eq a b /\ mid_frame_eq b c ==> mid_frame_eq a c
Proof
  rw[mid_frame_eq_def] >>
  gvs[execution_frame_def,fmp_prune_normalize_def,venom_state_component_equality] >>
  metis_tac[]
QED

Triviality bridge_mid_res_trans:
  mid_res r u /\ mid_res u t ==> mid_res r t
Proof
  Cases_on `r` >> Cases_on `u` >> Cases_on `t` >>
  simp[mid_res_def] >> metis_tac[bridge_mid_frame_trans]
QED

Triviality bridge_run_events_stable:
  terminates (run_blocks k X f s) /\ terminates (run_blocks j X f s) ==>
  gas_events_blocks k X f s = gas_events_blocks j X f s
Proof
  strip_tac >>
  `(!e. run_blocks k X f s <> Error e) /\ (!e. run_blocks j X f s <> Error e)` by
    (Cases_on `run_blocks k X f s` >> Cases_on `run_blocks j X f s` >> fs[terminates_def]) >>
  `gas_events_blocks (MAX k j) X f s = gas_events_blocks k X f s` by
    (mp_tac (Q.SPECL [`k`,`X`,`f`,`s`,`MAX k j`] (cj 3 gas_events_fuel_extension)) >> simp[]) >>
  mp_tac (Q.SPECL [`j`,`X`,`f`,`s`,`MAX k j`] (cj 3 gas_events_fuel_extension)) >> simp[]
QED

(* Same-context runs from one entry state, restarted at the new function's
   entry label, against every replacement reading list that pads its events
   and agrees on the tail give the middle contract with nothing deleted
   between two contexts that agree on everything the new function can call.
   Event equality is asked at one fuel only: runs_rel and gas_events_fuel_extension
   carry it to any two fuels at which both runs exit normally. *)
Theorem mid_fn_rel_padded_bridge:
  (!s l rs.
     fn_entry_state f s /\ fn_entry_label f' = SOME l /\ Guard X f s /\
     (!fuel. gas_event_pad (\e. F) (gas_events_blocks fuel X f s)
               s.vs_gas_readings rs) /\
     (!fuel. ((?ir u. run_blocks fuel X f s = IntRet ir u) \/
              (?u. run_blocks fuel X f s = Halt u)) ==>
        DROP (gas_count_blocks fuel X f s) s.vs_gas_readings =
        DROP (gas_count_blocks fuel X f s) rs) ==>
     runs_rel mid_res (\fuel. run_blocks fuel X f s)
       (\fuel. run_blocks fuel X f'
                 (s with <| vs_current_bb := l; vs_gas_readings := rs |>)) /\
     (!fuel. ((?ir u. run_blocks fuel X f s = IntRet ir u) \/
              (?u. run_blocks fuel X f s = Halt u)) ==>
        gas_events_blocks fuel X f'
          (s with <| vs_current_bb := l; vs_gas_readings := rs |>) =
          gas_events_blocks fuel X f s) /\
     (!fuel. ?fuel' extra.
        gas_events_blocks fuel' X f'
          (s with <| vs_current_bb := l; vs_gas_readings := rs |>) =
          gas_events_blocks fuel X f s ++ extra)) /\
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f') /\
  EVERY (\h. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts h)) X.ctx_functions /\
  ctx_agree R X X' /\ fn_calls_within R f' ==>
  mid_fn_rel Guard (\e. F) X X' f f'
Proof
  strip_tac >> simp_tac (srw_ss()) [mid_fn_rel_def,LET_THM,(cj 3 gas_events_length)] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `fn_entry_label f' = SOME t.vs_current_bb` by fs[fn_entry_state_def] >>
  qpat_x_assum `!s l rs. _ ==> _` (qspecl_then [`s`,`t.vs_current_bb`,`t.vs_gas_readings`] mp_tac) >>
  impl_tac >- (simp[gas_events_length] >> metis_tac[]) >>
  qabbrev_tac `u = s with <| vs_current_bb := t.vs_current_bb; vs_gas_readings := t.vs_gas_readings |>` >>
  strip_tac >>
  `fn_entry_state f' u /\ u.vs_gas_readings = t.vs_gas_readings /\
   u.vs_params = t.vs_params /\ u.vs_return_pc_token = t.vs_return_pc_token` by
    fs[Abbr `u`,fn_entry_state_def] >>
  `mid_frame_eq (u with vs_gas_readings := t.vs_gas_readings) t` by
    fs[Abbr `u`,mid_frame_eq_def,fmp_prune_normalize_def,execution_frame_def] >>
  `le_padded_control {} u t` by
    (drule_all mid_ac49_entry_control >> simp[Abbr `u`]) >>
  `!fuel. run_blocks fuel X' f' t = run_blocks fuel X f' t /\
    gas_events_blocks fuel X' f' t = gas_events_blocks fuel X f' t` by
    metis_tac[run_defs_ctx_agree,gas_events_defs_ctx_agree] >>
  `!fuel. lift_result (le_padded_control {}) (padded_exec_equiv {}) (padded_exec_equiv {})
    (run_blocks fuel X f' u) (run_blocks fuel X f' t) /\
    ((!e. run_blocks fuel X f' u <> Error e) ==>
      gas_events_blocks fuel X f' t = gas_events_blocks fuel X f' u) /\
    (?k extra. gas_events_blocks k X f' t = gas_events_blocks fuel X f' u ++ extra)` by
    metis_tac[ru45_padded_run] >>
  `!fuel. (terminates (run_blocks fuel X f' u) <=> terminates (run_blocks fuel X f' t)) /\
     (terminates (run_blocks fuel X f' u) ==> mid_res (run_blocks fuel X f' u) (run_blocks fuel X f' t))` by
    (gen_tac >> irule mid_same_fuel_result >> simp[run_blocks_not_OK] >>
     metis_tac[]) >>
  simp[] >> rpt conj_tac
  >- (fs[runs_rel_def] >> metis_tac[bridge_mid_res_trans])
  >- (rpt gen_tac >> strip_tac >>
      `terminates (run_blocks fuel X f s) /\ terminates (run_blocks fuel' X f' t)` by
        fs[terminates_def] >>
      `terminates (run_blocks fuel X f' u)` by fs[runs_rel_def] >>
      `!e. run_blocks fuel X f' u <> Error e` by
        (Cases_on `run_blocks fuel X f' u` >> fs[terminates_def]) >>
      `gas_events_blocks fuel X f' t = gas_events_blocks fuel X f' u` by metis_tac[] >>
      `gas_events_blocks fuel X f' u = gas_events_blocks fuel X f s` by metis_tac[] >>
      `terminates (run_blocks fuel X f' t)` by metis_tac[] >>
      metis_tac[bridge_run_events_stable]) >>
  gen_tac >> qpat_x_assum `!fuel. ?fuel' extra. _` (qspec_then `fuel` strip_assume_tac) >>
  qpat_x_assum `!fuel. lift_result _ _ _ _ _ /\ _`
    (qspec_then `fuel'` (strip_assume_tac o CONJUNCT2 o CONJUNCT2)) >>
  qexistsl_tac [`k`,`extra ++ extra'`] >> simp[APPEND_ASSOC]
QED

(* ===== Events from a per-pass certificate ===== *)

(* A completed step of the block that is neither a GAS, nor a call, nor its
   terminator. *)
Definition quiet_step_def:
  quiet_step X bb v v' <=>
    ?i k w.
      get_instruction bb v.vs_inst_idx = SOME i /\
      ~is_terminator i.inst_opcode /\ ~MEM i.inst_opcode [GAS; INVOKE] /\
      step_inst k X i v = OK w /\
      v' = w with vs_inst_idx := SUC v.vs_inst_idx
End

(* The pass keeps every GAS with its id and its order: f' runs block for block
   with f, from Rb at a block's start and Rs inside it.  A quiet step of f is
   matched by quiet steps of f', none or many.  At a GAS, a call or a
   terminator of f, quiet steps take f' to the same: the same id at a GAS, the
   same callee entry state at a call, and the same kind of end. *)
Definition gas_kept_def:
  gas_kept X f f' Rb Rs <=>
    f'.fn_name = f.fn_name /\
    (!u v bb p.
       Rb u v /\ lookup_block u.vs_current_bb f.fn_blocks = SOME bb /\
       eval_phis u bb.bb_instructions = OK p ==>
       ?bb' q.
         lookup_block v.vs_current_bb f'.fn_blocks = SOME bb' /\
         eval_phis v bb'.bb_instructions = OK q /\
         Rs bb bb'
           (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)
           (q with vs_inst_idx := phi_prefix_length bb'.bb_instructions)) /\
    (!bb bb' u v u'.
       Rs bb bb' u v /\ quiet_step X bb u u' ==>
       ?v'. RTC (quiet_step X bb') v v' /\ Rs bb bb' u' v') /\
    !bb bb' u v i.
      Rs bb bb' u v /\ get_instruction bb u.vs_inst_idx = SOME i /\
      (is_terminator i.inst_opcode \/ MEM i.inst_opcode [GAS; INVOKE]) ==>
      ?v1 j.
        RTC (quiet_step X bb') v v1 /\
        get_instruction bb' v1.vs_inst_idx = SOME j /\
        (is_terminator j.inst_opcode <=> is_terminator i.inst_opcode) /\
        (i.inst_opcode = GAS ==> j.inst_opcode = GAS /\ j.inst_id = i.inst_id) /\
        (!nm ops callee args.
           i.inst_opcode = INVOKE /\ decode_invoke i = SOME (nm, ops) /\
           lookup_function nm X.ctx_functions = SOME callee /\
           eval_operands ops u = SOME args ==>
           j.inst_opcode = INVOKE /\
           ?ops' args'.
             decode_invoke j = SOME (nm, ops') /\
             eval_operands ops' v1 = SOME args' /\
             setup_callee callee args' v1 = setup_callee callee args u) /\
        !k.
          case step_inst k X i u of
            OK w =>
              ?w'. step_inst k X j v1 = OK w' /\
                   if is_terminator i.inst_opcode then
                     w'.vs_halted = w.vs_halted /\ (~w.vs_halted ==> Rb w w')
                   else
                     Rs bb bb' (w with vs_inst_idx := SUC u.vs_inst_idx)
                               (w' with vs_inst_idx := SUC v1.vs_inst_idx)
          | Halt _ => ?w'. step_inst k X j v1 = Halt w'
          | IntRet _ _ => ?ir w'. step_inst k X j v1 = IntRet ir w'
          | _ => T
End


Theorem quiet_step_at_fuel[local]:
  quiet_step X bb u v ==>
  ?i w. get_instruction bb u.vs_inst_idx = SOME i /\
        ~is_terminator i.inst_opcode /\ i.inst_opcode <> GAS /\
        i.inst_opcode <> INVOKE /\ step_inst k X i u = OK w /\
        v = w with vs_inst_idx := SUC u.vs_inst_idx
Proof
  rw[quiet_step_def] >>
  qexistsl_tac [`i`, `w`] >> simp[] >>
  metis_tac[step_inst_non_invoke_fuel]
QED

Theorem quiet_steps_replay[local]:
  !u v. RTC (quiet_step X bb) u v ==>
    exec_block k X bb u = exec_block k X bb v /\
    gas_events_block k X owner bb u = gas_events_block k X owner bb v /\
    (!es. finite_block_prefix X owner bb v es ==>
          finite_block_prefix X owner bb u es)
Proof
  ho_match_mp_tac RTC_INDUCT >> simp[] >> rpt strip_tac >>
  drule quiet_step_at_fuel >> disch_then (qspec_then `k` strip_assume_tac) >>
  gvs[] >>
  simp[Once exec_block_def, Once gas_events_block_def, gas_events_step_def] >>
  first_x_assum drule >> strip_tac >>
  drule_all_then mp_tac finite_prefix_next >> simp[gas_events_step_def]
QED

Theorem gas_kept_boundary_events[local]:
  (is_terminator j.inst_opcode <=> is_terminator i.inst_opcode) /\
  (i.inst_opcode = GAS ==> j.inst_opcode = GAS /\ j.inst_id = i.inst_id) /\
  (!nm ops callee args.
    i.inst_opcode = INVOKE /\ decode_invoke i = SOME (nm,ops) /\
    lookup_function nm X.ctx_functions = SOME callee /\
    eval_operands ops u = SOME args ==>
    j.inst_opcode = INVOKE /\
    ?ops' args'. decode_invoke j = SOME (nm,ops') /\
      eval_operands ops' v = SOME args' /\
      setup_callee callee args' v = setup_callee callee args u) /\
  (is_terminator i.inst_opcode \/ MEM i.inst_opcode [GAS; INVOKE]) /\
  (!e. step_inst k X i u <> Error e) ==>
  gas_events_step k X owner j v = gas_events_step k X owner i u
Proof
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  Cases_on `is_terminator i.inst_opcode`
  >- (`is_terminator j.inst_opcode` by metis_tac[] >>
      `j.inst_opcode <> GAS /\ j.inst_opcode <> INVOKE /\
       i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE` by
        (rpt conj_tac >> disch_tac >> fs[is_terminator_def]) >>
      simp[gas_events_step_def]) >>
  Cases_on `i.inst_opcode = GAS` >- gvs[gas_events_step_def, is_terminator_def] >>
  `i.inst_opcode = INVOKE` by fs[] >>
  Cases_on `decode_invoke i` >- fs[Once step_inst_def] >>
  rename1 `decode_invoke i = SOME call` >> PairCases_on `call` >>
  Cases_on `lookup_function call0 X.ctx_functions` >- fs[Once step_inst_def] >>
  rename1 `lookup_function call0 X.ctx_functions = SOME callee` >>
  Cases_on `eval_operands call1 u` >- fs[Once step_inst_def] >>
  rename1 `eval_operands call1 u = SOME args` >>
  first_x_assum (qspecl_then [`call0`, `call1`, `callee`, `args`] mp_tac) >>
  simp[] >> strip_tac >> simp[gas_events_step_def]
QED

Theorem gas_kept_exec_block[local]:
  gas_kept X f f' Rb Rs ==>
  !s t. Rs bb bb' s t ==>
    case exec_block k X bb s of
      OK u =>
        gas_events_block k X owner bb' t = gas_events_block k X owner bb s /\
        ?v. exec_block k X bb' t = OK v /\
            (v.vs_halted <=> u.vs_halted) /\ (~u.vs_halted ==> Rb u v)
    | Halt u =>
        gas_events_block k X owner bb' t = gas_events_block k X owner bb s /\
        ?v. exec_block k X bb' t = Halt v
    | IntRet ir u =>
        gas_events_block k X owner bb' t = gas_events_block k X owner bb s /\
        ?ir' v. exec_block k X bb' t = IntRet ir' v
    | _ => T
Proof
  simp[gas_kept_def] >> strip_tac >>
  completeInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt strip_tac >>
  Cases_on `get_instruction bb s.vs_inst_idx` >- simp[Once exec_block_def] >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  `LENGTH bb.bb_instructions - SUC s.vs_inst_idx <
    LENGTH bb.bb_instructions - s.vs_inst_idx` by (fs[get_instruction_def] >> decide_tac) >>
  Cases_on `is_terminator i.inst_opcode \/ i.inst_opcode = GAS \/ i.inst_opcode = INVOKE`
  >- suspend "boundary"
  >> suspend "quiet"
QED

Resume gas_kept_exec_block[boundary]:
  qpat_assum `!bb bb' u v i. Rs bb bb' u v /\ _ ==> _`
    (qspecl_then [`bb`, `bb'`, `s`, `t`, `i`] mp_tac) >>
  simp[] >> strip_tac >>
  rename1 `RTC (quiet_step X bb') t t1` >>
  rename1 `get_instruction bb' t1.vs_inst_idx = SOME j` >>
  drule quiet_steps_replay >> disch_then (qspecl_then [`owner`, `k`] strip_assume_tac) >>
  qpat_assum `!k. _` (qspec_then `k` mp_tac) >>
  qpat_assum `exec_block k X bb' t = _` SUBST1_TAC >>
  once_rewrite_tac[exec_block_def] >>
  Cases_on `step_inst k X i s` >> simp[] >> strip_tac >>
  `gas_events_step k X owner j t1 = gas_events_step k X owner i s` by
    (irule gas_kept_boundary_events >> gvs[]) >>
  qpat_assum `gas_events_block k X owner bb' t = _` SUBST1_TAC >>
  once_rewrite_tac[gas_events_block_def] >>
  simp[] >>
  rename1 `step_inst k X i s = OK u` >>
  Cases_on `is_terminator i.inst_opcode` >> gvs[]
  >- (Cases_on `u.vs_halted` >> gvs[] >> metis_tac[]) >>
  qpat_x_assum `!m. m < _ ==> _`
    (qspec_then `LENGTH bb.bb_instructions - SUC s.vs_inst_idx` mp_tac) >>
  simp[] >>
  rename1 `step_inst k X j t1 = OK v1` >>
  disch_then (qspecl_then [`bb`, `u with vs_inst_idx := SUC s.vs_inst_idx`] mp_tac) >>
  simp[] >> disch_then (qspec_then `v1 with vs_inst_idx := SUC t1.vs_inst_idx` mp_tac) >>
  simp[] >> Cases_on `exec_block k X bb (u with vs_inst_idx := SUC s.vs_inst_idx)` >>
  gvs[]
QED

Resume gas_kept_exec_block[quiet]:
  fs[] >>
  Cases_on `step_inst k X i s` >>
  simp[Once exec_block_def] >>
  `!vs. step_inst k X i s <> Halt vs` by
    metis_tac[step_inst_non_invoke, step_inst_base_no_halt] >>
  `!ir vs. step_inst k X i s <> IntRet ir vs` by
    metis_tac[step_inst_non_invoke, step_inst_base_no_intret] >>
  fs[] >>
  rename1 `step_inst k X i s = OK u` >>
  `quiet_step X bb s (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (simp[quiet_step_def] >> metis_tac[]) >>
  qpat_assum `!bb bb' u v u'. Rs bb bb' u v /\ _ ==> _`
    (qspecl_then [`bb`, `bb'`, `s`, `t`, `u with vs_inst_idx := SUC s.vs_inst_idx`] mp_tac) >>
  simp[] >> strip_tac >>
  rename1 `RTC (quiet_step X bb') t t1` >>
  drule quiet_steps_replay >> disch_then (qspecl_then [`owner`, `k`] strip_assume_tac) >>
  qpat_x_assum `!m. m < _ ==> _`
    (qspec_then `LENGTH bb.bb_instructions - SUC s.vs_inst_idx` mp_tac) >>
  simp[] >>
  disch_then (qspecl_then [`bb`, `u with vs_inst_idx := SUC s.vs_inst_idx`] mp_tac) >>
  simp[] >> disch_then (qspec_then `t1` mp_tac) >>
  drule gas_events_block_at >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) [gas_events_step_def]) >>
  Cases_on `exec_block k X bb (u with vs_inst_idx := SUC s.vs_inst_idx)` >> gvs[]
QED

Finalise gas_kept_exec_block

Theorem gas_kept_normal_events[local]:
  gas_kept X f f' Rb Rs ==>
  !k s t. Rb s t /\
    ((?ir u. run_blocks k X f s = IntRet ir u) \/
     (?u. run_blocks k X f s = Halt u)) ==>
    gas_events_blocks k X f' t = gas_events_blocks k X f s
Proof
  strip_tac >> Induct >- (once_rewrite_tac[run_blocks_def] >> simp[]) >>
  rpt gen_tac >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks` >- (once_rewrite_tac[run_blocks_def] >> simp[]) >>
  rename1 `lookup_block s.vs_current_bb f.fn_blocks = SOME bb` >>
  reverse (qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs)
  >- (once_rewrite_tac[run_blocks_def] >> simp[]) >>
  rename1 `eval_phis s bb.bb_instructions = OK p` >>
  DISCH_THEN (CONJUNCTS_THEN ASSUME_TAC) >>
  `f'.fn_name = f.fn_name /\
   ?bb' q. lookup_block t.vs_current_bb f'.fn_blocks = SOME bb' /\
           eval_phis t bb'.bb_instructions = OK q /\
           Rs bb bb' (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)
                     (q with vs_inst_idx := phi_prefix_length bb'.bb_instructions)` by
    (fs[gas_kept_def] >> metis_tac[]) >>
  drule (Q.INST [`bb` |-> `bb`, `bb'` |-> `bb'`,
                 `k` |-> `k`, `owner` |-> `f.fn_name`] gas_kept_exec_block) >>
  disch_then drule >> disch_then (qspec_then `k` mp_tac) >>
  once_rewrite_tac[gas_events_blocks_def] >>
  qpat_x_assum `(?ir u. _) \/ (?u. _)` mp_tac >>
  once_rewrite_tac[run_blocks_def] >>
  simp[] >>
  Cases_on `exec_block k X bb (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >>
  simp[] >> rpt strip_tac >> fs[]
  >>~- ([`exec_block k X bb _ = OK _`],
        rename1 `exec_block k X bb _ = OK post` >>
        Cases_on `post.vs_halted` >> gvs[] >> metis_tac[])
QED

Theorem gas_kept_finite_prefix[local]:
  gas_kept X f f' Rb Rs ==>
  (!C owner bb s es. finite_block_prefix C owner bb s es ==>
     C = X ==> !bb' t. Rs bb bb' s t ==> finite_block_prefix X owner bb' t es) /\
  (!C g s es. finite_run_prefix C g s es ==>
     C = X /\ g = f ==> !t. Rb s t ==> finite_run_prefix X f' t es)
Proof
  strip_tac >> ho_match_mp_tac finite_prefix_strongind >> rpt conj_tac
  >- suspend "gas"
  >- suspend "invoke"
  >- suspend "next"
  >- suspend "here"
  >> suspend "run_next"
QED

Resume gas_kept_finite_prefix[gas]:
  rpt strip_tac >> qpat_x_assum `C = X` SUBST_ALL_TAC >>
  qpat_assum `gas_kept X f f' Rb Rs` (strip_assume_tac o REWRITE_RULE[gas_kept_def]) >>
  qpat_x_assum `!bb bb' u v i. Rs bb bb' u v /\ get_instruction _ _ = SOME i /\ _ ==> _`
    (qspecl_then [`bb`, `bb'`, `s`, `t`, `i`] mp_tac) >>
  simp[] >> strip_tac >>
  drule quiet_steps_replay >> disch_then (qspecl_then [`owner`, `0`] strip_assume_tac) >>
  qpat_assum `!es. finite_block_prefix _ _ _ _ es ==> _` irule >>
  rename1 `get_instruction bb' v1.vs_inst_idx = SOME j` >>
  mp_tac (Q.SPECL [`X`, `owner`, `bb'`, `v1`, `j`] finite_prefix_gas) >> fs[]
QED

Resume gas_kept_finite_prefix[invoke]:
  rpt strip_tac >> qpat_x_assum `C = X` SUBST_ALL_TAC >>
  qpat_assum `gas_kept X f f' Rb Rs` (strip_assume_tac o REWRITE_RULE[gas_kept_def]) >>
  qpat_x_assum `!bb bb' u v i. Rs bb bb' u v /\ get_instruction _ _ = SOME i /\ _ ==> _`
    (qspecl_then [`bb`, `bb'`, `s`, `t`, `i`] mp_tac) >>
  simp[] >> strip_tac >>
  drule quiet_steps_replay >> disch_then (qspecl_then [`owner`, `0`] strip_assume_tac) >>
  qpat_assum `!es. finite_block_prefix _ _ _ _ es ==> _` irule >>
  rename1 `setup_callee g args s = SOME cs` >>
  rename1 `get_instruction bb' v1.vs_inst_idx = SOME j` >>
  mp_tac (Q.SPECL [`X`, `owner`, `bb'`, `v1`, `j`, `name`, `ops'`,
                   `g`, `args'`, `cs`, `es`] finite_prefix_invoke) >> fs[]
QED

Resume gas_kept_finite_prefix[next]:
  rpt strip_tac >> qpat_x_assum `C = X` SUBST_ALL_TAC >>
  qpat_assum `gas_kept X f f' Rb Rs` (strip_assume_tac o REWRITE_RULE[gas_kept_def]) >>
  Cases_on `i.inst_opcode = GAS \/ i.inst_opcode = INVOKE`
  >- suspend "next_observed"
  >> suspend "next_quiet"
QED

Resume gas_kept_finite_prefix[next_observed]:
  qpat_x_assum `!bb bb' u v i. Rs bb bb' u v /\ get_instruction _ _ = SOME i /\ _ ==> _`
    (qspecl_then [`bb`, `bb'`, `s`, `t`, `i`] mp_tac) >>
  simp[] >> strip_tac >>
  rename1 `RTC (quiet_step X bb') t t1` >>
  rename1 `get_instruction bb' t1.vs_inst_idx = SOME j` >>
  qpat_x_assum `!k. case step_inst k X i s of _ => _` (qspec_then `k` mp_tac) >>
  simp[] >> strip_tac >>
  `gas_events_step k X owner j t1 = gas_events_step k X owner i s` by
    (irule gas_kept_boundary_events >> gvs[]) >>
  drule quiet_steps_replay >> disch_then (qspecl_then [`owner`, `0`] strip_assume_tac) >>
  qpat_assum `!es. finite_block_prefix _ _ _ _ es ==> _` irule >>
  qpat_assum `gas_events_step k X owner j t1 = _` (SUBST1_TAC o SYM) >>
  irule finite_prefix_next >> metis_tac[]
QED

Resume gas_kept_finite_prefix[next_quiet]:
  `quiet_step X bb s (post with vs_inst_idx := SUC s.vs_inst_idx)` by
    (simp[quiet_step_def] >> metis_tac[]) >>
  qpat_x_assum `!bb bb' u v u'. Rs bb bb' u v /\ quiet_step _ _ _ _ ==> _`
    (qspecl_then [`bb`, `bb'`, `s`, `t`, `post with vs_inst_idx := SUC s.vs_inst_idx`] mp_tac) >>
  simp[] >> strip_tac >>
  drule quiet_steps_replay >> disch_then (qspecl_then [`owner`, `0`] strip_assume_tac) >>
  fs[gas_events_step_def] >> metis_tac[]
QED

Resume gas_kept_finite_prefix[here]:
  rpt strip_tac >> qpat_x_assum `C = X` SUBST_ALL_TAC >>
  qpat_x_assum `g = f` SUBST_ALL_TAC >>
  qpat_assum `gas_kept X f f' Rb Rs` (strip_assume_tac o REWRITE_RULE[gas_kept_def]) >>
  qpat_x_assum `!u v bb p. Rb u v /\ _ ==> _` (qspecl_then [`s`, `t`, `bb`, `phi`] mp_tac) >>
  simp[] >> strip_tac >>
  irule finite_prefix_run_here >> metis_tac[]
QED

Resume gas_kept_finite_prefix[run_next]:
  rpt strip_tac >> qpat_x_assum `C = X` SUBST_ALL_TAC >>
  qpat_x_assum `g = f` SUBST_ALL_TAC >>
  qpat_assum `gas_kept X f f' Rb Rs` (strip_assume_tac o REWRITE_RULE[gas_kept_def]) >>
  qpat_x_assum `!u v bb p. Rb u v /\ _ ==> _` (qspecl_then [`s`, `t`, `bb`, `phi`] mp_tac) >>
  simp[] >> strip_tac >>
  drule (Q.INST [`bb` |-> `bb`, `bb'` |-> `bb'`,
                 `k` |-> `k`, `owner` |-> `f.fn_name`] gas_kept_exec_block) >>
  disch_then drule >> disch_then (qspec_then `k` mp_tac) >> simp[] >> strip_tac >>
  qpat_assum `gas_events_block k X f.fn_name bb' _ = _` (SUBST1_TAC o SYM) >>
  qpat_assum `f'.fn_name = f.fn_name` (SUBST1_TAC o SYM) >>
  irule finite_prefix_run_next >> metis_tac[]
QED

Finalise gas_kept_finite_prefix

(* The two event clauses of mid_fn_rel_padded_bridge's premise.
   finite_prefix_gas_replay moves the source's prefix to the list rs
   first, so the certificate is used at one reading list on both sides;
   finite_prefix_padded_memory is the bridge's own.  The seven positions it
   serves: PhiElimination at 40 and 51, SCCP at 41, BranchOptimization at 46,
   AffineFolding at 47 and AssignElimination at 52 and 54. *)
Theorem gas_kept_events:
  gas_kept X f f' Rb Rs /\
  Rb (s with vs_gas_readings := rs)
     (s with <| vs_current_bb := l; vs_gas_readings := rs |>) /\
  (!fuel. gas_event_pad (\e. F) (gas_events_blocks fuel X f s)
            s.vs_gas_readings rs) ==>
  (!fuel. ((?ir u. run_blocks fuel X f s = IntRet ir u) \/
           (?u. run_blocks fuel X f s = Halt u)) ==>
     gas_events_blocks fuel X f'
       (s with <| vs_current_bb := l; vs_gas_readings := rs |>) =
       gas_events_blocks fuel X f s) /\
  (!fuel. ?fuel' extra.
     gas_events_blocks fuel' X f'
       (s with <| vs_current_bb := l; vs_gas_readings := rs |>) =
       gas_events_blocks fuel X f s ++ extra)
Proof
  strip_tac >> fs[gas_event_pad_no_deletions] >>
  conj_tac
  >- (gen_tac >> strip_tac >>
      `gas_events_blocks fuel X f (s with vs_gas_readings := rs) =
       gas_events_blocks fuel X f s /\
       ((?ir u. run_blocks fuel X f (s with vs_gas_readings := rs) = IntRet ir u) \/
        (?u. run_blocks fuel X f (s with vs_gas_readings := rs) = Halt u))` by
        (mp_tac (Q.INST [`fuel` |-> `fuel`, `C` |-> `X`, `fn` |-> `f`,
                         `s` |-> `s`, `gs` |-> `rs`] gas_blocks_prefix_result) >>
         impl_tac >- metis_tac[] >>
         Cases_on `run_blocks fuel X f (s with vs_gas_readings := rs)` >>
         fs[lift_result_def]) >>
      metis_tac[gas_kept_normal_events]) >>
  gen_tac >>
  qabbrev_tac `es = gas_events_blocks fuel X f s` >>
  Cases_on `es = []` >- (qexistsl_tac [`0`, `[]`] >> simp[Once gas_events_blocks_def]) >>
  `finite_run_prefix X f s es` by
    (mp_tac (Q.INST [`n` |-> `LENGTH (gas_events_blocks fuel X f s)`, `fuel` |-> `fuel`, `C` |-> `X`,
                     `fn` |-> `f`, `s` |-> `s`] gas_events_blocks_prefix) >>
     fs[Abbr `es`, TAKE_LENGTH_ID_rwt, LENGTH_NON_NIL]) >>
  `finite_run_prefix X f (s with vs_gas_readings := rs) es` by
    (irule (cj 2 finite_prefix_gas_replay) >> simp[Abbr `es`]) >>
  `finite_run_prefix X f' (s with <|vs_current_bb := l; vs_gas_readings := rs|>) es` by
    metis_tac[gas_kept_finite_prefix] >>
  drule finite_run_prefix_realizable >> metis_tac[arithmeticTheory.LESS_EQ_REFL]
QED
