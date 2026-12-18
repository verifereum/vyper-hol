Theory requestCutTraceRouteTexts
Ancestors
  requestCutTraceTexts e2eGasSufficient createExitCorrectness createHaltRunPin
  createHaltWindowInduction createExcuseGasBound asmOptOwnReadTraceRecordingExit

(* Statement texts for the producer's route to text 2 of requestCutTraceTexts:
   stage 8's well-formed functions, the clip bridge at a stage-9
   configuration, and the stage-9 assembly picking the least failing index.
   Nothing here is a theorem: each text is checked to be a closed
   proposition and printed. *)

fun print_text label t =
  if type_of t <> bool then raise Fail ("not a proposition: " ^ label)
  else if not (null (free_vars t)) then raise Fail ("free variables in " ^ label)
  else print ("TEXT " ^ label ^ "\n" ^ term_to_string t ^ "\nEND TEXT\n");

fun close_tm t = list_mk_forall (free_vars t, t);

(* Byte copies of oversize_cause and excuse_trace in requestCutTraceTextsScript.sml. *)
fun oversize_cause C vs = ``
  ?pre supply entry stage gs f j u.
    run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit
      (init_ir_supply unit) = SOME (pre,supply) /\ pre.cu_context.ctx_entry = SOME entry /\
    stage 0 = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
    (!k. k < LENGTH o1_fn_passes ==>
      ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k) (stage k) (stage (SUC k))) /\
    (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
    (!k. k <= LENGTH o1_fn_passes ==> EVERY (o1_fn_row k) (stage k).ctx_functions) /\
    stage (LENGTH o1_fn_passes) = ^C /\
    raw_reachable (^vs with vs_gas_readings := gs) (stage 7) f j u /\
    MEM j.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok j u``;

fun excuse_trace C vs = ``
  ?eom q0 evs qs qlast j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0.
    max_live_eom ^C = SOME eom /\
    joint_trace ^vs ^C q0 evs qs qlast /\ j0 <= LENGTH evs /\
    EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
    (!i stk PG G tn fn inst s oms om hs h.
       i < j0 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
       lowered_mem_fact eom ^C fn inst s /\ inst_create_size_ok inst s) /\
    ~lowered_mem_fact eom ^C fn0 inst0 s0 /\
    create_halt_exempt (\fn' i u. lowered_mem_fact eom ^C fn' i u /\
                                   (^(oversize_cause C vs) \/ inst_create_size_ok i u))
      fn0 s0``;

val C = ``out.po_unit.cu_context``;
val vs = ``vs_out:venom_state``;
val size_pred = ``\fn' i u. lowered_mem_fact eom ^C fn' i u /\
                            (^(oversize_cause C vs) \/ inst_create_size_ok i u)``;

val stage8_wf_text = close_tm ``
  (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) ==>
  EVERY wf_function (stage 8).ctx_functions``;
val () = print_text "route 1: stage 8's functions are well formed, from the stage facts"
  stage8_wf_text;

val clip_bridge_text = close_tm ``
  LENGTH s.vs_requests + LENGTH s.vs_outcomes <= k /\
  create_halt_exempt ^size_pred fn
    (s with vs_outcomes := TAKE (k - LENGTH s.vs_requests) s.vs_outcomes) ==>
  create_halt_exempt ^size_pred fn s``;
val () = print_text "route 2: clip bridge, clipped exemption to the unclipped one"
  clip_bridge_text;

val assembly_text = close_tm ``
  max_live_eom ^C = SOME eom /\
  joint_trace ^vs ^C q0 evs qs qlast /\ i1 <= LENGTH evs /\
  EL i1 (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 /\
  ~lowered_mem_fact eom ^C fn1 inst1 s1 /\
  (!i stk PG G tn fn inst s oms om hs h.
     i <= i1 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
     lowered_mem_fact eom ^C fn inst s \/ create_halt_exempt ^size_pred fn s) /\
  (!i stk PG G tn fn inst s oms om hs h.
     i < i1 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
     inst_create_size_ok inst s) ==>
  ^(excuse_trace C vs)``;
val () = print_text "route 3: stage-9 assembly at the least failing index"
  assembly_text;

(* ===== The walk chain in the root shape: one source state before the
   dead bytes, the revert payload, and three cases.  excuse_trace_x is
   excuse_trace with the cause as a parameter; the check below shows the
   two agree at the frozen cause. *)
fun excuse_trace_x X C vs = ``
  ?eom q0 evs qs qlast j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0.
    max_live_eom ^C = SOME eom /\
    joint_trace ^vs ^C q0 evs qs qlast /\ j0 <= LENGTH evs /\
    EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
    (!i stk PG G tn fn inst s oms om hs h.
       i < j0 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
       lowered_mem_fact eom ^C fn inst s /\ inst_create_size_ok inst s) /\
    ~lowered_mem_fact eom ^C fn0 inst0 s0 /\
    create_halt_exempt (\fn' i u. lowered_mem_fact eom ^C fn' i u /\
                                   (^X \/ inst_create_size_ok i u))
      fn0 s0``;
val () = if aconv (excuse_trace_x (oversize_cause C vs) C vs) (excuse_trace C vs) then ()
         else raise Fail "excuse_trace_x is not excuse_trace at the frozen cause";

fun three_cases C0 vi CL vo X D = ``
  (ctx_sim_fuel (cfg_norm_fuel ^CL) ^D ^C0 ^CL ^vi ^vo /\
   (!fuel post. run_context fuel ^C0 ^vi = Abort Revert_abort post ==>
      ?tpost. run_context (cfg_norm_fuel ^CL fuel) ^CL ^vo = Abort Revert_abort tpost /\
              tpost.vs_returndata = post.vs_returndata) /\
   (o1_lowered_inv ^CL ^vo \/
    (?eom. max_live_eom ^CL = SOME eom /\
       mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
                 lowered_mem_fact eom ctx fn inst s) ^CL ^vo) /\
    !fuel. terminates (run_context fuel ^C0 ^vi) ==>
           ?u. run_context fuel ^C0 ^vi = Abort ExHalt_abort u)) \/
  ^(excuse_trace_x X CL vo) /\
  (!n. terminates (run_context n ^C0 ^vi) ==>
       ?u. run_context n ^C0 ^vi = Abort ExHalt_abort u) /\
  (!fuel. terminates (run_context fuel ^C0 ^vi) ==>
     terminates (run_context (cfg_norm_fuel ^CL fuel) ^CL ^vo))``;

val stage_v = ``stage:num -> venom_context``;
val D_v = mk_var ("D", hd (fst (strip_fun (type_of ``dead_wf``))));
val stage_chain = ``
  (!k. k < LENGTH o1_fn_passes ==>
       ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k)
         (^stage_v k) (^stage_v (SUC k))) /\
  (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (^stage_v k)) /\
  (!k. k <= LENGTH o1_fn_passes ==>
       EVERY (o1_fn_row k) (^stage_v k).ctx_functions)``;
val reached_oversize = ``
  raw_reachable (vs_out with vs_gas_readings := gs) (^stage_v 7) f j u /\
  MEM j.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok j u``;
val v_out = ``vs_out:venom_state``;

(* The join, proved first: across CFG normalization, the witness's
   stage-8 "exemption or fact" at every reachable state gives at stage 9
   the static case's invariant or the trace form at the least failing
   configuration.  X is any proposition. *)
val join_text = close_tm ``
  ctx_pass_stage rp (CFP_Simple VP_CFGNormalization) view C8 C9 /\
  o1_ctx_shape C8 /\ o1_ctx_shape C9 /\ EVERY wf_ssa C8.ctx_functions /\
  max_live_eom C8 = SOME eom /\
  ^v_out.vs_vars = FEMPTY /\ ~^v_out.vs_halted /\
  mem_inv (\ctx fn inst s.
    create_halt_exempt (\fn' i u. lowered_mem_fact eom ctx fn' i u /\
                                   (X \/ inst_create_size_ok i u)) fn s \/
    lowered_mem_fact eom ctx fn inst s) C8 ^v_out ==>
  (?eom. max_live_eom C9 = SOME eom /\
     mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
               lowered_mem_fact eom ctx fn inst s) C9 ^v_out) \/
  ^(excuse_trace_x ``X:bool`` ``C9:venom_context`` v_out)``;
val () = print_text "route J: the join across CFG normalization, third case at stage 9" join_text;

(* b, o1_walk_stages_sim_static_abort restated in place. *)
val walk_cause = ``?gs f j u. ^reached_oversize``;
val b_text = close_tm ``
  ^stage_chain /\
  o1_initial_state_ok vs_out /\
  vs_out.vs_fmp = vs_out.vs_initial_fmp /\ code_layout_valid vs_out /\
  (vs_out.vs_call_ctx.cc_static ==>
    !fn inst l. MEM fn (^stage_v 7).ctx_functions /\ MEM inst (fn_insts fn) /\
      inst.inst_opcode = CODECOPY /\ MEM (Label l) inst.inst_operands ==>
      l IN FDOM vs_out.vs_labels) ==>
  ?vs_in. raw_variant fmp vs_in vs_out /\
    !D. dead_wf D ==>
      (o1_inv D 0 (^stage_v 0) vs_in /\
       fmp_variant_room (SOME fmp) (^stage_v (LENGTH o1_fn_passes)) vs_out ==>
       ^(three_cases ``^stage_v 0`` ``vs_in:venom_state``
           ``^stage_v (LENGTH o1_fn_passes)`` v_out walk_cause D_v))``;
val () = print_text "route b: o1_walk_stages_sim_static_abort, root shape, three cases" b_text;

(* The first local above b, o1_walk_sim_static_abort restated in place. *)
val prune_C = ``(prune_unit_fcg_unreachable unit fcg).cu_context``;
val walk_sim_cause = ``
  ?stage gs f j u.
    ^stage_v 0 = ^prune_C /\ ^stage_chain /\
    ^stage_v (LENGTH o1_fn_passes) = unit'.cu_context /\ ^reached_oversize``;
val walk_sim_text = close_tm ``
  fcg = fcg_analyze unit.cu_context /\ o1_ctx_shape unit.cu_context /\
  unit.cu_context.ctx_entry = SOME entry /\
  reachable_fcg_acyclic unit.cu_context fcg /\
  ALL_DISTINCT (unit_label_namespace unit) /\
  run_callee_first rpolicy o1_fn_passes (fcg_postorder fcg entry)
    (prune_unit_fcg_unreachable unit fcg) s = SOME (unit', s') /\
  ir_supply_inst_ok s /\ EVERY (o1_fn_row 0) unit.cu_context.ctx_functions ==>
  !fmp vs_out. o1_initial_state_ok vs_out /\
    vs_out.vs_fmp = vs_out.vs_initial_fmp /\ code_layout_valid vs_out /\
    (vs_out.vs_call_ctx.cc_static ==>
      !fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
        ~MEM (Label "runtime_begin") inst.inst_operands) ==>
    ?vs_in. raw_variant fmp vs_in vs_out /\
      !D. dead_wf D ==>
        (o1_walk_src_inv D ^prune_C vs_in /\
         fmp_variant_room (SOME fmp) unit'.cu_context vs_out ==>
         ^(three_cases prune_C ``vs_in:venom_state`` ``unit'.cu_context``
             v_out walk_sim_cause D_v))``;
val () = print_text "route walk: o1_walk_sim_static_abort, root shape, three cases" walk_sim_text;

(* The second local, o1_pipeline_stage_facts_static_abort restated in
   place: the frozen "ROOT stage facts over the walk" form of text 2. *)
val stage_facts_text = close_tm ``
  run_venom_pipeline mem_ok calling_ok post_ok rpolicy o1_pipeline_spec unit = SOME out /\
  o1_source_unit_ok unit /\ unit_entry_no_params unit /\
  unit_defs_reach_uses unit /\ unit_fmp_unsealed unit ==>
  o1_ctx_shape out.po_unit.cu_context /\
  entry_fn_first out.po_unit.cu_context /\
  !fmp vs_out.
    o1_initial_state_ok vs_out /\ vs_out.vs_fmp = vs_out.vs_initial_fmp /\
    code_layout_valid vs_out /\
    (vs_out.vs_call_ctx.cc_static ==>
       !fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
         ~MEM (Label "runtime_begin") inst.inst_operands) ==>
    ?vs_in. raw_variant fmp vs_in vs_out /\
      !D. dead_wf D ==>
        (o1_pre_walk_inv D unit.cu_context vs_in /\
         fmp_variant_room (SOME fmp) out.po_unit.cu_context vs_out ==>
         ^(three_cases ``unit.cu_context`` ``vs_in:venom_state`` C v_out
             (oversize_cause C vs) D_v))``;
val () = print_text "2 in ROOT stage facts over the walk" stage_facts_text;

(* deploy_gas_optimized_result restated in place: its hypotheses unchanged;
   after vs_in and raw_variant, today's conjuncts under their own witnesses
   or the root's third case at the deploy unit (the trace form at the frozen
   cause, the source exceptional halt, compiled termination). *)
val deploy_old = concl deploy_gas_optimized_result;
val (deploy_hyps, deploy_concl) = dest_imp deploy_old;
val (deploy_xs, deploy_body) = strip_exists deploy_concl;
val (deploy_variant, deploy_today) = dest_conj deploy_body;
val deploy_excuse_at_unit = list_mk_conj [
  excuse_trace ``dout.po_unit.cu_context`` ``vs:venom_state``,
  ``!n. terminates (run_context n unit.cu_context vs_in) ==>
        ?u. run_context n unit.cu_context vs_in = Abort ExHalt_abort u``,
  ``!fuel. terminates (run_context fuel unit.cu_context vs_in) ==>
      terminates (run_context (cfg_norm_fuel dout.po_unit.cu_context fuel)
                    dout.po_unit.cu_context vs)``];
fun var_named vs n =
  case List.filter (fn v => fst (dest_var v) = n) vs of
      [v] => v
    | _ => raise Fail ("not exactly one variable named " ^ n);
val unit_v = var_named (free_vars deploy_excuse_at_unit) "unit";
val dunit_v = var_named (free_vars deploy_hyps) "dunit";
val deploy_root_excuse = subst [unit_v |-> dunit_v] deploy_excuse_at_unit;
val () = if List.all (fn v => tmem v (free_vars deploy_old) orelse
                              tmem v deploy_xs)
                     (free_vars deploy_root_excuse) then ()
         else raise Fail "deploy excuse has a variable the lemma does not bind";
val (vs_in_v, today_xs) = (hd deploy_xs, tl deploy_xs);
val () = if fst (dest_var vs_in_v) = "vs_in" andalso
            not (exists (fn v => tmem v (free_vars deploy_root_excuse)) today_xs) then ()
         else raise Fail "the third case binds a witness other than vs_in";
val deploy_new = mk_imp (deploy_hyps,
  mk_exists (vs_in_v,
    mk_conj (deploy_variant,
             mk_disj (list_mk_exists (today_xs, deploy_today), deploy_root_excuse))));
val () = print_text "deploy: deploy_gas_optimized_result restated, third case as an alternative"
  (close_tm deploy_new);

(* The deploy excuse arm: from the restated lemma's third case at the deploy
   entry of the frame topped up by g', with the deploy tops' own premises, to
   the three premises of deploy_frame_gas_tail_bounded_output that carry the
   surplus to both deploy tops' conclusion.  One statement over the accepted
   finalisers, quantified in the tops' order. *)
val tail_concl = concl linkedDeployGasTailTheory.deploy_frame_gas_tail_bounded_output;
val tail_hyps = strip_conj (fst (dest_imp tail_concl));
val () = if length tail_hyps = 7 andalso
            is_comb (el 6 tail_hyps) andalso
            fst (dest_const (fst (strip_comb (el 6 tail_hyps)))) = "frame_outcome" then ()
         else raise Fail "bounded-output hypotheses not as read";
val tail_es = var_named (free_vars tail_concl) "es";
val tail_exc = var_named (free_vars tail_concl) "exc";
val exc0 = mk_var ("exc0", hd (snd (dest_type (type_of tail_exc))));
val arm_frame = ``add_frame_gas g' es``;
val arm_tail = subst [tail_es |-> arm_frame, tail_exc |-> optionSyntax.mk_some exc0]
                 (list_mk_conj [el 4 tail_hyps, el 5 tail_hyps, el 6 tail_hyps]);
val arm_tail_closed =
  list_mk_exists (List.filter (fn v => not (tmem v (free_vars arm_frame))) (free_vars arm_tail),
                  arm_tail);
val tops_v = var_named (free_vars deploy_hyps) "tops";
val arm_vs = ``opt_deploy_entry_state_own prog prog' cplan ^tops_v (add_frame_gas g' es)``;
val arm_excuse = subst [var_named (free_vars deploy_root_excuse) "vs" |-> arm_vs] deploy_root_excuse;
val arm_text = close_tm ``
  fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
  deploy_phases policy ^tops_v (assemble prog, runtime_bc) (rpolicy, dunit, dout, prog, cplan) /\
  supported_program ^tops_v /\ supported_program_deploy ^tops_v /\
  deploy_typing_ok ^tops_v am tx /\
  deploy_state_rel ^tops_v (assemble prog') am tx es ==>
  ?g. !g' vs_in.
    g <= g' /\
    LENGTH (call_trace (add_frame_gas g' es)) < 2 ** 64 /\
    (!gs. deploy_storage_ok ^tops_v am tx
            (MAP SND (call_trace (add_frame_gas g' es))) gs) /\
    (!obs. ~deploy_gas_source_exempt ^tops_v
       (load_contract (SOME (MAP SND (call_trace (add_frame_gas g' es))))
          obs am tx [(NONE, ^tops_v)] [])) /\
    terminates (run_context fuel dunit.cu_context vs_in) /\
    ^arm_excuse ==>
    ^arm_tail_closed``;
val () = print_text "deploy arm: third case to the bounded-output premises, both finalisers" arm_text;

(* The count line: one frame-generic statement of the request count both
   excuse closes take, at the create the excuse's pinned walk halts at.  The
   pinned walk is create_halt_run_pin_size's, the conclusion is the count
   hypothesis of call_correct_excuse_close; both are taken from the theorems. *)
val pin_concl = snd (strip_forall (concl createHaltRunPinTheory.create_halt_run_pin_size));
val pin_walk0 = fst (dest_conj (snd (strip_exists (snd (dest_imp pin_concl)))));
val pin_vs = free_vars pin_walk0;
val count_s0 = mk_var ("s0", type_of (var_named pin_vs "s"));
val pin_walk = subst [var_named pin_vs "tv" |-> ``{}:string set``,
                      var_named pin_vs "s" |-> count_s0] pin_walk0;
val kind_concl = snd (strip_forall (concl createHaltWindowInductionTheory.window_halt_kind));
val kind_walk = inst [alpha |-> ``:ir_function``]
                     (last (strip_conj (fst (dest_imp kind_concl))));
val () = if aconv (hd (snd (strip_comb kind_walk))) (hd (snd (strip_comb pin_walk))) then ()
         else raise Fail "window_halt_kind's pinned predicate is not create_halt_run_pin_size's";
val close_hyps = strip_conj (fst (dest_imp (snd (strip_forall
                   (concl createExitCorrectnessTheory.call_correct_excuse_close)))));
val close_count0 = last close_hyps;
val close_count = subst [var_named (free_vars close_count0) "RQ" |-> var_named pin_vs "RQ",
                         var_named (free_vars close_count0) "SZ" |-> var_named pin_vs "SZ"]
                        close_count0;
val count_text = close_tm ``
  EVERY wf_function C.ctx_functions /\
  joint_trace vs0 C q0 evs qs qlast /\ j0 <= LENGTH evs /\
  EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 ^count_s0 oms0 om0 hs0 h0 /\
  vs0.vs_requests = [] /\ LENGTH vs0.vs_outcomes = LENGTH (call_requests es0) /\
  ~(^count_s0).vs_call_ctx.cc_static /\ EVERY inst_wf bb.bb_instructions /\
  ^pin_walk ==>
  ^close_count``;
val () = print_text "count line: requests at the halting create against the frame's" count_text;

(* The bridge: from text 2's third case at a frame's entry state, the cause
   collapsed to size, to the walk-and-trace premises of excuse_surplus
   (lookup_block to the configuration at j0, taken from the theorem).  The six
   entry facts before them come whole from request_cut_codegen_setup and the
   termination after them from the excuse's termination line. *)
val bC = ``unit.cu_context``;
val bvs = ``vs0:venom_state``;
val (bx_xs, bx_body) = strip_exists (excuse_trace bC bvs);
val bx_conjs = strip_conj bx_body;
val () = if fst (dest_const (fst (strip_comb (last bx_conjs)))) = "create_halt_exempt" then ()
         else raise Fail "excuse does not end in create_halt_exempt";
val bx_collapsed = ``create_halt_exempt
  (\fn' i u. lowered_mem_fact eom ^bC fn' i u /\ inst_create_size_ok i u) fn0 s0``;
val () = if List.all (fn v => tmem v bx_xs orelse tmem v (free_vars bC))
                     (free_vars bx_collapsed) then ()
         else raise Fail "collapsed exemption has a variable the excuse does not bind";
val bx_hyps = list_mk_conj (List.take (bx_conjs, length bx_conjs - 1) @ [bx_collapsed]);
val surplus_hyp = fst (dest_imp (snd (strip_forall (snd (strip_exists (snd (dest_imp
                    (snd (strip_forall (concl createExcuseGasBoundTheory.excuse_surplus))))))))));
fun nth_right 0 t = t | nth_right n t = nth_right (n - 1) (snd (dest_conj t));
val surplus_block = fst (dest_conj (fst (dest_conj (nth_right 3 surplus_hyp))));
val block_conjs = strip_conj surplus_block;
val () = if length block_conjs = 15 andalso
            fst (dest_const (fst (strip_comb (hd block_conjs)))) = "codegen_context_obligations" andalso
            fst (dest_const (fst (strip_comb (last block_conjs)))) = "terminates" then ()
         else raise Fail "excuse_surplus block not as read";
val walk_trace = list_mk_conj (List.take (List.drop (block_conjs, 6), 8));
val bridge_bb_j = List.filter (fn v => mem (fst (dest_var v)) ["bb", "j"]) (free_vars walk_trace);
val () = if length bridge_bb_j = 2 then () else raise Fail "walk endpoint variables not as read";
val () = if List.all (fn v => tmem v bx_xs orelse tmem v bridge_bb_j orelse
                              mem (fst (dest_var v)) ["unit", "cpl", "vs0", "prog", "prog'"])
                     (free_vars walk_trace) then ()
         else raise Fail "the block has a variable the bridge does not bind";
(* Byte copy of request_cut_guard_before_j0's code-end hypothesis as restated
   on bot/sol/create-rule-integration (requestCutGasCountScript.sml:58-62 at
   d100d5c193); this branch's copy of that lemma predates the restatement. *)
fun guard_code_end ctx k = ``
    (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
       i < j0 /\
       EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 /\
       request_cut ^k s1 /\ ~in_static_abort_prefix fn1 s1 ==>
       code_end_offset_ok (\c fn' inst' u. fn' = fn1 /\ inst' = inst1 /\ u = s1) ^ctx)``;

val bridge_text = close_tm ``
  generate_context_plan ^bC = SOME cpl /\
  codegen_context_obligations (\_0 _1 _2 _3. F) ^bC cpl /\
  (^bvs).vs_initial_fmp = n2w cpl.cp_initial_fmp /\
  (!l. FLOOKUP (^bvs).vs_labels l = OPTION_MAP n2w (FLOOKUP (lo_reloc prog prog') l)) /\
  ^(guard_code_end bC ``LENGTH s0.vs_requests``) /\
  ^bx_hyps ==>
  ^(list_mk_exists (bridge_bb_j, walk_trace))``;
val () = print_text "bridge: third case, size collapsed, to excuse_surplus's walk and trace premises"
  bridge_text;

(* request_cut_window_codegen_walk (requestCutGasCountScript.sml:289), restated
   in place with a free conjunct Q carried from the lowered walk to the
   code-generation walk. *)
val codegen_walk_text = close_tm ``
  generate_context_plan ctx = SOME cplan /\
  max_live_eom ctx = SOME eom /\
  s.vs_initial_fmp = n2w cplan.cp_initial_fmp /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  EVERY inst_wf bb.bb_instructions /\
  create_halt_run (\fn i u. lowered_mem_fact eom ctx fn i u /\ Q fn i u) fn bb j {} s ==>
  create_halt_run (\fn i u. (decode_read_at fn i u \/ source_memory_reads_disjoint cplan i u) /\
                            Q fn i u) fn bb j {} s``;
val () = print_text "codegen walk: request_cut_window_codegen_walk with a free conjunct Q"
  codegen_walk_text;

(* Row (b): at Q := the create size, the walk's conclusion is
   create_halt_run_pin_size's hypothesis at M := decode or disjoint. *)
fun beta_norm t = rhs (concl (QCONV (DEPTH_CONV BETA_CONV) t));
val cw_body = snd (strip_forall codegen_walk_text);
val cw_vs = free_vars cw_body;
val cw_size = beta_norm (subst [var_named cw_vs "Q" |-> ``\fn:ir_function i u. inst_create_size_ok i u``]
                               (snd (dest_imp cw_body)));
val pin_in0 = last (strip_conj (fst (dest_imp pin_concl)));
val pin_in_vs = free_vars pin_in0;
val pin_in = beta_norm (subst
  [var_named pin_in_vs "M" |-> ``\fn:ir_function i u. decode_read_at fn i u \/
                                    source_memory_reads_disjoint ^(var_named cw_vs "cplan") i u``,
   var_named pin_in_vs "fn0" |-> var_named cw_vs "fn",
   var_named pin_in_vs "tv" |-> ``{}:string set``,
   var_named pin_in_vs "s" |-> var_named cw_vs "s"] pin_in0);
val () = if aconv cw_size pin_in then ()
         else raise Fail "row (b): the size-keeping walk is not create_halt_run_pin_size's hypothesis";

(* The close where the window's gas-reading count is not met: the general
   exit's hypotheses with its read trace for every SZ rq RD at one RQ and h,
   to the frame outcome call_correct_excuse_close concludes.  Hypotheses and
   the trace are taken from accepted_finalizer_read_trace_general_exit, the
   conclusion from call_correct_excuse_close. *)
val gx_body = snd (strip_forall
  (concl asmOptOwnReadTraceRecordingExitTheory.accepted_finalizer_read_trace_general_exit));
val gx_hyps = strip_conj (fst (dest_imp gx_body));
val gx_is_trace = fn t => is_comb t andalso is_const (fst (strip_comb t)) andalso
                          fst (dest_const (fst (strip_comb t))) = "asm_own_read_trace";
val () = if length (List.filter gx_is_trace gx_hyps) = 1 then ()
         else raise Fail "general exit: read trace hypothesis not as read";
val gx_trace = valOf (List.find gx_is_trace gx_hyps);
val gx_vs = free_vars gx_body;
val gx_per_rq = list_mk_forall (map (var_named gx_vs) ["SZ", "rq", "RD"], gx_trace);
val close_concl = snd (dest_imp (snd (strip_forall
  (concl createExitCorrectnessTheory.call_correct_excuse_close))));
val close_es0 = var_named (free_vars close_concl) "es0";
val close_r0 = var_named (free_vars close_concl) "r0";
val close_final = var_named (free_vars close_concl) "final";
val close_out = subst [close_es0 |-> var_named gx_vs "es0", close_r0 |-> var_named gx_vs "r0",
                       close_final |-> var_named gx_vs "final"] close_concl;
val unmet_text = close_tm (mk_imp (list_mk_conj
  (map (fn t => if gx_is_trace t then gx_per_rq else t) gx_hyps @
   [``~frame_resource_starved ^(var_named gx_vs "es0") ^(var_named gx_vs "r0")
                              ^(var_named gx_vs "final")``]), close_out));
val () = print_text "close, gas count not met: read trace for every rq to the frame outcome" unmet_text;

(* The deploy twin: the same close at the shadow frame of a creation, to
   the outer run's exception outcome deploy_correct_excuse_close concludes.
   The starved branch closes from frame_resource_starved_def as there, so
   no non-starved hypothesis. *)
val dc_body = snd (strip_forall (concl createExitCorrectnessTheory.deploy_correct_excuse_close));
val dc_hyps = strip_conj (fst (dest_imp dc_body));
val () = if length dc_hyps = 6 then () else raise Fail "deploy close: 6 hypotheses";
val dc_es = var_named (free_vars dc_body) "es";
val shadow_sub = [var_named gx_vs "es0" |-> ``shadow_head ^dc_es``];
val () = if aconv (List.nth (dc_hyps, 5))
                  (subst shadow_sub ``run_call ^(var_named gx_vs "es0") =
                                      SOME (^(var_named gx_vs "r0"), ^(var_named gx_vs "final"))``)
         then () else raise Fail "deploy close: shadow run as read";
val deploy_unmet_text = close_tm (mk_imp (list_mk_conj
  (map (fn t => subst shadow_sub (if gx_is_trace t then gx_per_rq else t)) gx_hyps @
   List.take (List.drop (dc_hyps, 2), 3)), snd (dest_imp dc_body)));
val () = print_text "deploy close, gas count not met: read trace for every rq to the outer exception" deploy_unmet_text;
