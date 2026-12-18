Theory createObservationCallerChecks
Ancestors
  requestCutObservationLift requestCutStaticObservation requestCutAbortObservation
  requestCutFrontierObservation requestCutFrontierCover requestCutRetainedCodeEnd
  requestCutCfgCodeEnd requestCutReplaySuffix requestCutRetainedGuard createHaltDefs
  dftGasInvForwardActive dftGasToListReachBoundary dftGasFromListTraceDefs
  dftGasOracleDefs dftGasInvCrossingProbe dftRunRel dftDefs o1LabelFlowLateDft
  o1PassContract staticAbortDefs unitShapeDefs codegenSymRel codegenEntrySim
  contextCodegenRel frameJointTransition stateFrame venomEffects
  venomInst venomState venomWf finite_map list words arithmetic
  decodeAbortProps

fun var_named t n =
  case List.find (fn v => fst (dest_var v) = n) (free_vars t) of
      SOME v => v
    | NONE => raise Fail ("no free variable " ^ n);

fun subst_sub old new t =
  if aconv t old then new
  else if is_comb t then mk_comb (subst_sub old new (rator t), subst_sub old new (rand t))
  else if is_abs t then let val (v, b) = dest_abs t in mk_abs (v, subst_sub old new b) end
  else t;

fun changed old new = if aconv old new then raise Fail "text unchanged" else new;

(* The source visit u and the scheduled visit t differ by the creates the
   read crossed, either way. *)
val extra = ``extra:call_request list``;
fun moves u t = ``
  (^u.vs_requests = ^t.vs_requests ++ ^extra /\
   ^u.vs_outcomes = DROP (LENGTH ^extra) ^t.vs_outcomes) \/
  (^t.vs_requests = ^u.vs_requests ++ ^extra /\
   ^t.vs_outcomes = DROP (LENGTH ^extra) ^u.vs_outcomes)``;

(* The input run halts at an earlier create of the read's block. *)
fun halted base t =
  let
    val (initial, fn8, inst, orc, C7, p, d) =
      (var_named base "initial", var_named base "fn8", var_named base "inst",
       var_named base "orc", var_named base "C7", var_named base "p", var_named base "d")
  in ``
    ~^initial.vs_call_ctx.cc_static /\
    ?fn7 bb create s n.
      ^fn8 = dft_fn fn7 /\ s.vs_current_bb = ^t.vs_current_bb /\
      lookup_block s.vs_current_bb fn7.fn_blocks = SOME bb /\
      get_instruction bb (SUC s.vs_inst_idx + n) = SOME ^inst /\
      ev_reachable ^orc ^initial ^C7 ^p ^d fn7 create s /\
      MEM create.inst_opcode [CREATE; CREATE2] /\
      ev_step ^orc ^p ^d 0 ^C7 create s =
        Abort ExHalt_abort (halt_state (set_returndata [] s))``
  end;

val observation_or_static_write_text =
  let
    val base = (``
  LIST_REL (\fn fn'. fn' = dft_fn fn) C7.ctx_functions C8.ctx_functions /\
  LIST_REL dft_fn_rel C7.ctx_functions C8.ctx_functions /\
  C8.ctx_entry = C7.ctx_entry /\ o1_ctx_shape C7 /\
  ctx_labels_bound C7 initial.vs_labels /\ o1_initial_state_ok initial /\
  initial.vs_fmp = initial.vs_initial_fmp /\ code_layout_valid initial /\
  ev_reachable orc initial C8 p d fn8 inst t /\
  inv_memory_observation inst.inst_opcode /\ inst.inst_opcode <> DRET ==>
  (?fn7 u. ev_reachable orc initial C7 p d fn7 inst u /\ fn8 = dft_fn fn7 /\
    u.vs_current_bb = t.vs_current_bb /\ u.vs_initial_fmp = t.vs_initial_fmp /\
    u.vs_requests = t.vs_requests /\
    (!op. MEM op inst.inst_operands ==> eval_operand op u = eval_operand op t)) \/
  (in_static_abort_prefix fn8 t /\ ?fn7 op s.
    ev_reachable orc initial C7 p d fn7 op s /\
    static_abort_terminal_opcode op.inst_opcode /\ s.vs_call_ctx.cc_static /\
    IS_SOME (eval_operands op.inst_operands s))``)
    val (hyps, c) = dest_imp base
    val (arm1, arm2) = dest_disj c
    val t = var_named base "t"
    val u = mk_var ("u", type_of t)
    val arm1' = subst_sub ``^u.vs_requests = ^t.vs_requests``
                  (mk_exists (extra, moves u t)) arm1
  in
    mk_imp (hyps, list_mk_disj [changed arm1 arm1', arm2, halted base t])
  end;

val observation_crossed_requests_text =
  let
    val base = observation_or_static_write_text
    val (hyps, arms) = dest_imp base
    val (visit, others) = dest_disj arms
    val (static, halt) = dest_disj others
    val (nonstatic, witness) = dest_conj halt
    val (vars, steps) = strip_exists witness
    val [C7, C8, initial, orc, p, d, fn8, inst, t] =
      map (var_named base) ["C7", "C8", "initial", "orc", "p", "d", "fn8", "inst", "t"]
    val [fn7, bb, s] = map (var_named steps) ["fn7", "bb", "s"]
    val requests = ``
      !k. LENGTH ^t.vs_requests <= k /\ k < LENGTH ^s.vs_requests ==>
        ?y sy u7 m.
          ev_reachable ^orc ^initial ^C7 ^p ^d ^fn7 y sy /\
          sy.vs_current_bb = ^t.vs_current_bb /\
          get_instruction ^bb (SUC sy.vs_inst_idx + m) = SOME ^inst /\
          MEM y.inst_opcode [CREATE; CREATE2] /\
          LENGTH sy.vs_requests = k /\ ev_step ^orc ^p ^d 0 ^C7 y sy = OK u7 /\
          k < LENGTH u7.vs_requests``
    val halt' = mk_conj (nonstatic,
      list_mk_exists (vars, list_mk_conj (strip_conj steps @ [requests])))
  in
    list_mk_forall ([C7, C8, initial, orc, p, d, fn8, inst, t],
      mk_imp (hyps, list_mk_disj [visit, static, halt']))
  end;

val native_observation_or_static_write_text =
  let
    val base = (``
  LIST_REL (\fn fn'. fn' = dft_fn fn) C7.ctx_functions C8.ctx_functions /\
  LIST_REL dft_fn_rel C7.ctx_functions C8.ctx_functions /\
  C8.ctx_entry = C7.ctx_entry /\ o1_ctx_shape C7 /\
  ctx_labels_bound C7 initial.vs_labels /\ o1_initial_state_ok initial /\
  initial.vs_fmp = initial.vs_initial_fmp /\ code_layout_valid initial /\
  ev_reachable orc initial C8 p d fn8 inst
    (t with vs_gas_readings := initial.vs_gas_readings) /\
  inv_memory_observation inst.inst_opcode /\ inst.inst_opcode <> DRET /\
  ~in_revert_forward fn8 t /\
  (!fn7 u. ev_reachable orc initial C7 p d fn7 inst u ==>
    ?ws. raw_reachable v7 C7 fn7 inst (u with vs_gas_readings := ws)) ==>
  (?fn7 u ws. raw_reachable v7 C7 fn7 inst (u with vs_gas_readings := ws) /\
    ~in_revert_forward fn7 u /\
    fn8 = dft_fn fn7 /\ u.vs_current_bb = t.vs_current_bb /\
    ev_reachable orc initial C7 p d fn7 inst u) \/
  (in_static_abort_prefix fn8 t /\ ?fn7 op s.
    ev_reachable orc initial C7 p d fn7 op s /\
    static_abort_terminal_opcode op.inst_opcode /\ s.vs_call_ctx.cc_static /\
    IS_SOME (eval_operands op.inst_operands s))``)
    val (hyps, c) = dest_imp base
  in
    mk_imp (hyps, mk_disj (c, halted base (var_named base "t")))
  end;

fun retained_text base =
  let
    val (u, t, inst) = (var_named base "u", var_named base "t", var_named base "inst")
    (* A memory writer crosses no create. *)
    val writer = ``Eff_MEMORY IN write_effects ^inst.inst_opcode ==> ^extra = []``
  in
    changed base (subst_sub ``^u.vs_requests = ^t.vs_requests``
                    (mk_exists (extra, mk_conj (writer, moves u t))) base)
  end;

val retained_observation_decode_text =
  retained_text ``
  LIST_REL (\fn fn'. fn' = dft_fn fn) C7.ctx_functions C8.ctx_functions /\
  LIST_REL dft_fn_rel C7.ctx_functions C8.ctx_functions /\
  C8.ctx_entry = C7.ctx_entry /\ o1_ctx_shape C7 /\
  ctx_labels_bound C7 initial.vs_labels /\ o1_initial_state_ok initial /\
  initial.vs_fmp = initial.vs_initial_fmp /\ code_layout_valid initial /\
  ev_reachable orc initial C7 p d src inst u /\
  ev_reachable orc initial C8 p d dst inst t /\
  dst = dft_fn src /\ u.vs_current_bb = t.vs_current_bb /\
  inv_memory_observation inst.inst_opcode /\ inst.inst_opcode <> DRET ==>
  (!op. MEM op inst.inst_operands ==> eval_operand op u = eval_operand op t) /\
  u.vs_initial_fmp = t.vs_initial_fmp /\ u.vs_requests = t.vs_requests /\
  (decodeAbortDefs$decode_read_at src inst u ==> decodeAbortDefs$decode_read_at dst inst t)``;

val () = if aconv (concl request_cut_retained_observation_decode) retained_observation_decode_text
  then () else raise Fail "request_cut_retained_observation_decode differs from its frozen text";
val retained_abort_observation_text =
  retained_text ``
  LIST_REL (\fn fn'. fn' = dft_fn fn) C7.ctx_functions C8.ctx_functions /\
  LIST_REL dft_fn_rel C7.ctx_functions C8.ctx_functions /\
  C8.ctx_entry = C7.ctx_entry /\ o1_ctx_shape C7 /\
  ctx_labels_bound C7 initial.vs_labels /\ o1_initial_state_ok initial /\
  initial.vs_fmp = initial.vs_initial_fmp /\ code_layout_valid initial /\
  ev_reachable orc initial C7 p d src inst u /\
  ev_reachable orc initial C8 p d dst inst t /\
  dst = dft_fn src /\ u.vs_current_bb = t.vs_current_bb /\
  inv_memory_observation inst.inst_opcode /\ inst.inst_opcode <> DRET ==>
  (!op. MEM op inst.inst_operands ==> eval_operand op u = eval_operand op t) /\
  u.vs_initial_fmp = t.vs_initial_fmp /\ u.vs_requests = t.vs_requests``;

val () = if aconv (concl request_cut_retained_abort_observation) retained_abort_observation_text
  then () else raise Fail "request_cut_retained_abort_observation differs from its frozen text";

val frontier_observation_text =
  let
    val (hyps, goal) = dest_imp ((``
  LIST_REL (\fn fn'. fn' = dft_fn fn) C7.ctx_functions C8.ctx_functions /\
  LIST_REL dft_fn_rel C7.ctx_functions C8.ctx_functions /\
  C8.ctx_entry = C7.ctx_entry /\ o1_ctx_shape C7 /\ EVERY wf_function C7.ctx_functions /\
  ctx_labels_bound C7 initial.vs_labels /\ o1_initial_state_ok initial /\
  initial.vs_fmp = initial.vs_initial_fmp /\ code_layout_valid initial /\
  v7 = (initial with vs_gas_readings := filling) /\
  ev_reachable orc initial C8 p d fn8 inst
    (t with vs_gas_readings := initial.vs_gas_readings) /\
  inv_memory_observation inst.inst_opcode /\ inst.inst_opcode <> DRET /\
  ~in_revert_forward fn8 t /\
  ((?fn7 s7. raw_reachable v7 C7 fn7 inst s7 /\ ev_reachable orc initial C7 p d fn7 inst
      (s7 with vs_gas_readings := initial.vs_gas_readings) /\
     ~in_revert_forward fn7 s7 /\ fn8 = dft_fn fn7 /\
     s7.vs_current_bb = t.vs_current_bb) \/
   (!fuel. N <= fuel ==> trace_agrees orc (trace_context fuel C7 v7))) ==>
  (?fn7 u ws. raw_reachable v7 C7 fn7 inst (u with vs_gas_readings := ws) /\
    ~in_revert_forward fn7 u /\ fn8 = dft_fn fn7 /\
    u.vs_current_bb = t.vs_current_bb /\ ev_reachable orc initial C7 p d fn7 inst u) \/
  (in_static_abort_prefix fn8 t /\
   !p d fn i s. ev_reachable orc initial C7 p d fn i s ==>
     ?ws. raw_reachable v7 C7 fn i (s with vs_gas_readings := ws))``))
    val halted = ``
      ~initial.vs_call_ctx.cc_static /\
      (!p d fn i s. ev_reachable orc initial C7 p d fn i s ==>
        ?ws. raw_reachable v7 C7 fn i (s with vs_gas_readings := ws)) /\
      ?fn7 bb create s n ws.
        fn8 = dft_fn fn7 /\ s.vs_current_bb = t.vs_current_bb /\
        lookup_block s.vs_current_bb fn7.fn_blocks = SOME bb /\
        get_instruction bb (SUC s.vs_inst_idx + n) = SOME inst /\
        raw_reachable v7 C7 fn7 create (s with vs_gas_readings := ws) /\
        ev_reachable orc initial C7 p d fn7 create s /\
        MEM create.inst_opcode [CREATE; CREATE2] /\
        ev_step orc p d 0 C7 create s =
          Abort ExHalt_abort (halt_state (set_returndata [] s))``
  in mk_imp (hyps, mk_disj (goal, halted)) end;


val () = if aconv (concl request_cut_observation_or_static_write) observation_crossed_requests_text
  then () else raise Fail "request_cut_observation_or_static_write differs from its frozen text";
val () = if aconv (concl request_cut_native_observation_or_static_write) native_observation_or_static_write_text
  then () else raise Fail "request_cut_native_observation_or_static_write differs from its frozen text";
val () = if aconv (concl request_cut_frontier_observation) frontier_observation_text
  then () else raise Fail "request_cut_frontier_observation differs from its frozen text";

fun padded_exempt M f t bound pad = ``
  create_halt_exempt ^M ^f
    (^t with <|vs_gas_readings := ^t.vs_gas_readings ++ ^pad;
               vs_outcomes := TAKE (^bound - LENGTH ^t.vs_requests) ^t.vs_outcomes|>)``;

fun pad_named name = mk_var (name, type_of ``s.vs_gas_readings``);

fun padded_exempt9 base =
  padded_exempt ``lowered_mem_fact ^(var_named base "eom") ^(var_named base "C9")``
    (var_named base "fn9") (var_named base "s9") (var_named base "k") (pad_named "pad");

fun excused9 base = ``
  ~in_static_abort_prefix ^(var_named base "fn9") ^(var_named base "s9") /\
  ^(padded_exempt9 base)``;

fun local_evidence9 base = ``
  ~in_static_abort_prefix ^(var_named base "fn9") ^(var_named base "s9") ==>
  lowered_mem_ok ^(var_named base "eom") (w2n ^(var_named base "s9").vs_initial_fmp)
    ^(var_named base "C9") ^(var_named base "fn9") ^(var_named base "inst9") ^(var_named base "s9") \/
  ^(padded_exempt9 base)``;


val retained_guard_local_text =
  let
    val base = ``
  cfg_norm_joint_cursors C8 C9 (schedules,current,saved)
    (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 h8)
    (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 h9) /\
  LIST_REL (\fn fn'. fn' = dft_fn fn) C7.ctx_functions C8.ctx_functions /\
  LIST_REL dft_fn_rel C7.ctx_functions C8.ctx_functions /\
  C8.ctx_entry = C7.ctx_entry /\ o1_ctx_shape C7 /\
  ctx_labels_bound C7 initial.vs_labels /\ o1_initial_state_ok initial /\
  initial.vs_fmp = initial.vs_initial_fmp /\ code_layout_valid initial /\
  inst_shape_ok inst8 /\ inst8.inst_opcode <> DRET /\ ~in_revert_forward fn9 s9 /\
  LENGTH s9.vs_requests <= k /\
  (!r. MEM r cpl.cp_regions /\ r.sr_spill_base < r.sr_spill_end ==> eom <= r.sr_spill_base /\
    r.sr_spill_end <= w2n s9.vs_initial_fmp) /\
  mem_inv (\ctx fn i s. LENGTH s.vs_requests <= k ==> lowered_mem_fact eom ctx fn i s) C7 v7 /\
  (inv_memory_observation inst8.inst_opcode ==>
    ?ws. raw_reachable v7 C7 fn7 inst8 (u with vs_gas_readings := ws) /\
      ~in_revert_forward fn7 u /\
      fn8 = dft_fn fn7 /\ u.vs_current_bb = s8.vs_current_bb /\
      ev_reachable orc initial C7 p d fn7 inst8 u /\
      ev_reachable orc initial C8 p d fn8 inst8 (s8 with vs_gas_readings := initial.vs_gas_readings)) ==>
  (decode_read_at fn7 inst8 u \/ source_memory_reads_disjoint cpl inst9 s9) /\
  context_source_memory_writes_disjoint cpl inst9 s9``
    val (hyps, goal) = dest_imp base
    val (read_guard, writes) = dest_conj goal
    val (source_decode, disjoint) = dest_disj read_guard
    val scheduled_decode = ``decode_read_at
      ^(var_named base "fn9") ^(var_named base "inst9") ^(var_named base "s9")``
    val guard = mk_conj (list_mk_disj [source_decode, scheduled_decode, disjoint], writes)
  in
    mk_imp (mk_conj (hyps, local_evidence9 base),
            mk_disj (guard, mk_exists (pad_named "pad", excused9 base)))
  end;

val () = if aconv (concl request_cut_retained_memory_guard) retained_guard_local_text
  then () else raise Fail "request_cut_retained_memory_guard differs from its accepted local text";

Theorem native_observation_caller:
  ^(mk_imp (list_mk_forall (var_named observation_or_static_write_text "C7" :: List.filter (fn v => fst (dest_var v) <> "C7") (free_vars observation_or_static_write_text), observation_or_static_write_text), native_observation_or_static_write_text))
Proof
  strip_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `!C7 a b c e g h j l. _` (fn th => mp_tac (Q.INST [`t` |-> `t with vs_gas_readings := initial.vs_gas_readings`]
    (SPEC_ALL th))) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  simp[eval_operand_def, in_static_abort_prefix_def, static_abort_at_def] >>
  disch_then (DISJ_CASES_THEN2
    (qx_choosel_then [`fn7`, `u`] strip_assume_tac)
    (DISJ_CASES_THEN2
      (fn th => disj1_tac >> disj2_tac >> ACCEPT_TAC th)
      (fn th => disj2_tac >> ACCEPT_TAC th))) >>
  `MEM fn7 C7.ctx_functions` by metis_tac[ev_reachable_function_member] >>
  `dft_fn_rel fn7 (dft_fn fn7)` by
    (fs[LIST_REL_EL_EQN, MEM_EL] >> metis_tac[]) >>
  `active_inst fn7 inst u /\
   active_inst fn8 inst (t with vs_gas_readings := initial.vs_gas_readings)` by
    metis_tac[ev_reachable_cases] >>
  `~in_revert_forward fn7 u` by
    (strip_tac >>
     mp_tac (Q.INST [`C` |-> `C7`, `fn` |-> `fn7`, `a` |-> `u`,
       `b` |-> `t with vs_gas_readings := initial.vs_gas_readings`] inv_forward_active) >>
     gvs[in_revert_forward_def]) >>
  qpat_x_assum `!fn7 u. ev_reachable orc initial C7 p d fn7 inst u ==> _`
    (drule_then strip_assume_tac) >>
  disj1_tac >> disj1_tac >> qexistsl_tac [`fn7`, `u`, `ws`] >> simp[]
QED

Theorem frontier_observation_caller:
  ^(mk_imp (list_mk_forall (var_named native_observation_or_static_write_text "C7" :: List.filter (fn v => fst (dest_var v) <> "C7") (free_vars native_observation_or_static_write_text), native_observation_or_static_write_text), frontier_observation_text))
Proof
  strip_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `v7 = _` SUBST_ALL_TAC >>
  qpat_x_assum `(?fn7 s7. _) \/ _` (DISJ_CASES_THEN strip_assume_tac)
  >- (disj1_tac >> disj1_tac >> qexistsl_tac [`fn7`, `s7 with vs_gas_readings := initial.vs_gas_readings`,
                              `s7.vs_gas_readings`] >>
      gvs[in_revert_forward_def, venom_state_component_equality]) >>
  `!p d fn i s. ev_reachable orc initial C7 p d fn i s ==>
    ?ws. raw_reachable (initial with vs_gas_readings := filling) C7 fn i
      (s with vs_gas_readings := ws)` by
    (qx_genl_tac [`a`,`e`,`g`,`i`,`s`] >> strip_tac >>
     mp_tac (Q.INST [`success` |-> `F`, `v` |-> `initial`, `C` |-> `C7`,
       `readings` |-> `filling`, `p` |-> `a`, `d` |-> `e`, `fn` |-> `g`,
       `inst` |-> `i`, `t` |-> `s`] request_cut_native_frontier_visit) >>
     simp[]) >>
  qpat_x_assum `!C7 a b c e g h j l. _` (fn th =>
    mp_tac (Q.INST [`v7` |-> `initial with vs_gas_readings := filling`] (SPEC_ALL th))) >>
  (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[])) >>
  disch_then (DISJ_CASES_THEN2 assume_tac strip_assume_tac)
  >- (disj1_tac >> metis_tac[]) >>
  disj2_tac >> conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `!p d fn i s. ev_reachable orc initial C7 p d fn i s ==> _`
    (drule_then strip_assume_tac) >>
  rename1 `get_instruction bb (SUC s.vs_inst_idx + n) = SOME inst` >>
  rename1 `ev_reachable orc initial C7 p d fn7 create s` >>
  qexistsl_tac [`fn7`, `bb`, `create`, `s`, `n`, `ws`] >> simp[]
QED

Theorem retained_code_end_caller:
  ^(mk_imp (list_mk_forall (var_named retained_abort_observation_text "C7" :: List.filter (fn v => fst (dest_var v) <> "C7") (free_vars retained_abort_observation_text), retained_abort_observation_text), (concl request_cut_retained_code_end_at)))
Proof
  strip_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM (Var x) inst9.inst_operands` by simp[] >>
  drule_all_then strip_assume_tac request_cut_cfg_codecopy >>
  qpat_x_assum `inst8 = inst9` SUBST_ALL_TAC >>
  `MEM fn7 C7.ctx_functions` by metis_tac[ev_reachable_function_member] >>
  `o1_fn_shape C7 fn7` by metis_tac[o1_ctx_shape_def, EVERY_MEM] >>
  `EVERY label_positions_ok (fn_insts fn7)` by
    fs[o1_fn_shape_def, fn_shape_ok_def, EVERY_MEM, inst_shape_ok_def] >>
  `code_end_var fn7 x` by metis_tac[dft_code_end_var_reflect] >>
  `u.vs_requests = s8.vs_requests /\ eval_operand (Var x) u = eval_operand (Var x) s8` by
    (qpat_x_assum `!C7 a b c e g h j l. _` (fn th => mp_tac (Q.INST [`src` |-> `fn7`, `dst` |-> `fn8`,
      `u` |-> `u`,
      `t` |-> `s8 with vs_gas_readings := initial.vs_gas_readings`,
      `inst` |-> `inst9`] (SPEC_ALL th))) >>
     impl_tac >- (simp[inv_memory_observation_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     `Eff_MEMORY IN write_effects inst9.inst_opcode` by simp[write_effects_def] >>
     simp[eval_operand_def] >> metis_tac[eval_operand_def]) >>
  `s8.vs_requests = s9.vs_requests` by
    (drule cfg_norm_joint_cursor_execution_frame >>
     disch_then (mp_tac o Q.AP_TERM `\s. s.vs_requests`) >> simp[execution_frame_def]) >>
  `u.vs_labels = initial.vs_labels` by
    (qpat_assum `ev_reachable orc initial C7 _ _ _ _ _`
       (mp_tac o MATCH_MP ev_reachable_labels) >> simp[]) >>
  `FLOOKUP u.vs_labels "code_end" = SOME (n2w off)` by simp[] >>
  qpat_x_assum `code_end_offset_ok _ C7` mp_tac >>
  simp[code_end_offset_ok_def] >>
  disch_then (qspecl_then [`fn7`, `inst9`, `u with vs_gas_readings := ws`,
    `dst`, `x`, `sz`, `src`, `n2w off`] mp_tac) >>
  gvs[eval_operand_def, lookup_var_def]
QED


val selected_decode = [
  ``C7:venom_context`` |-> ``stage 7 : venom_context``,
  ``C8:venom_context`` |-> ``stage 8 : venom_context``,
  ``initial:venom_state`` |-> ``vs0:venom_state``,
  ``src:ir_function`` |-> ``fn7:ir_function``,
  ``dst:ir_function`` |-> ``fn8:ir_function``,
  ``t:venom_state`` |-> ``s8 with vs_gas_readings := vs0.vs_gas_readings``,
  ``inst:instruction`` |-> ``inst8:instruction``];

val selected_decode_step_text =
  let val (hyps, _) = dest_imp (subst selected_decode retained_observation_decode_text)
  in ``^hyps /\ decode_read_at fn7 inst8 u ==> decode_read_at fn8 inst8 s8`` end;

Theorem selected_request_replay_decode_caller:
  ^(mk_imp (list_mk_forall (free_vars retained_observation_decode_text,
                           retained_observation_decode_text), selected_decode_step_text))
Proof
  disch_then (mp_tac o INST selected_decode o SPEC_ALL) >>
  simp[decode_read_at_gas_readings]
QED
