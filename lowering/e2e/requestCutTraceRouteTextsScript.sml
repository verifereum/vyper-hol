Theory requestCutTraceRouteTexts
Ancestors
  requestCutTraceTexts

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
