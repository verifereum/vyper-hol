(*
 * Scratch statements around the O2 static row
 * (o2_run_venom_pipeline_static_row, o2StaticHeadlineStatements): the
 * readings of its arms at the static entries and the compiled run in the
 * freed arm.  Every Theorem whose proof is `cheat` is a statement only.
 *)
Theory o2StaticRowAssembly
Ancestors
  o2PolicySpec o2StaticShadowRow o2StaticStageLift staticShadowDefs
  staticAbortDefs unitMemInv e2eO2Result e2eO2StaticExit callTrace frameOutcome codegenStaticAbort
  createHaltDefs frameJointTrace

(* At a non-static entry no reachable state is in a static-abort prefix. *)
Theorem mem_inv_nonstatic_static_abort_prefix:
  ~vs.vs_call_ctx.cc_static /\
  mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/ M ctx fn inst s)
    C vs ==>
  mem_inv M C vs
Proof
  cheat
QED

(* ===== Consumers of the row ===== *)

(* Arm A: the freed arm of the O2 result relation.  The last two
   hypotheses are facts of the compiled run that the row does not give. *)
Theorem o2_static_freed_arm_consumer:
  tx.is_static /\
  ALL_DISTINCT (FLAT (MAP fn_labels unit.cu_context.ctx_functions)) /\
  static_write_exit_ok marks am tx unit vs /\
  static_write_exit_requests_ok marks am tx unit vs /\
  static_write_abort_at unit.cu_context (run_context fuel unit.cu_context vs)
    inst reached /\
  vs.vs_outcomes = MAP SND (call_trace es) /\
  call_storage_ok am tx vs.vs_outcomes
    (gas_explicit marks vs.vs_gas_readings ++ tail) /\
  (?fexc out lgs. frame_outcome es r es' fexc out lgs) /\
  isPREFIX reached.vs_requests (call_requests es) ==>
  call_result_rel_at_o2 (gas_explicit marks vs.vs_gas_readings ++ tail)
    tops am tx es r es'
Proof
  cheat
QED

(* Arm B: the driver's conclusion at the static entries themselves, the
   memory disjunct without the static-abort prefix; from here the static
   case is consumed as a non-static entry's. *)
Theorem o2_static_row_free_at_entry:
  vs_out.vs_call_ctx.cc_static /\ raw_variant fmp vs_in vs_out /\
  static_write_free C vs_in /\ static_write_free C' vs_out /\
  ctx_sim D C C' (static_shadow vs_in) (static_shadow vs_out) /\
  (o1_lowered_inv C' (static_shadow vs_out) \/
   ((?eom. max_live_eom C' = SOME eom /\
           mem_inv (lowered_mem_fact eom) C' (static_shadow vs_out)) /\
    !fuel. terminates (run_context fuel C (static_shadow vs_in)) ==>
           ?u. run_context fuel C (static_shadow vs_in) = Abort ExHalt_abort u)) ==>
  ctx_sim D C C' vs_in vs_out /\
  (o1_lowered_inv C' vs_out \/
   ((?eom. max_live_eom C' = SOME eom /\
           mem_inv (lowered_mem_fact eom) C' vs_out) /\
    !fuel. terminates (run_context fuel C vs_in) ==>
           ?u. run_context fuel C vs_in = Abort ExHalt_abort u))
Proof
  cheat
QED

(* ===== The compiled run in arm A ===== *)

(* F1: the compiled run ends in a frame outcome or starves, nested frames
   included. *)
Theorem o2_static_abort_frame_outcome:
  resolve_o2_policy policy = SOME rpolicy /\
  run_venom_pipeline (K T) (K T) (K T) rpolicy o2_pipeline_spec unit =
    SOME out /\ o1_source_unit_ok unit /\
  unit_entry_no_params unit /\ unit_defs_reach_uses unit /\
  unit_fmp_unsealed unit /\ o1_initial_state_ok vs_out /\
  vs_out.vs_fmp = vs_out.vs_initial_fmp /\ code_layout_valid vs_out /\
  vs_out.vs_call_ctx.cc_static /\
  reserved_intervals_wf unit.cu_context.ctx_global_reserved /\
  EVERY (\fn. fn.fn_eom = NONE) unit.cu_context.ctx_functions /\
  fixed_region_reserved 0 unit.cu_context /\ dead_wf D /\
  fmp_variant_room (SOME fmp) out.po_unit.cu_context vs_out /\
  generate_context_plan out.po_unit.cu_context = SOME plan /\
  codegen_assembly rpolicy out.po_unit = SOME prog /\
  (!fn inst l.
     MEM fn out.po_unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) /\
     inst.inst_opcode <> PHI /\ MEM (Label l) (compute_operands inst) ==>
     IS_SOME (FLOOKUP (SND (compute_label_offsets prog)) l)) /\
  initial_ctx_rel plan prog out.po_unit.cu_context vs_out es /\
  raw_variant fmp vs_in vs_out /\
  raw_unit_memory_ok unit.cu_context vs_in /\
  ptr_discipline F 0 unit.cu_context vs_in /\
  taint_within F D unit.cu_context vs_in /\
  mem_inv dload_offset_ok unit.cu_context vs_in /\
  mem_inv dload_headroom_ok unit.cu_context vs_in /\
  mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
    s.vs_code = vs_in.vs_code /\
    s.vs_data_section = vs_in.vs_data_section) unit.cu_context vs_in /\
  static_write_abort_at unit.cu_context (run_context fuel unit.cu_context vs_in)
    inst reached ==>
  ?r es'. run_call es = SOME (r,es') /\
    (frame_resource_starved es r es' \/
     ?fexc out lgs. frame_outcome es r es' fexc out lgs)
Proof
  cheat
QED

(* F1 with one witness: frame_resource_starved is a frame_outcome with a
   failure. *)
Theorem o2_static_abort_frame_witness:
  resolve_o2_policy policy = SOME rpolicy /\
  run_venom_pipeline (K T) (K T) (K T) rpolicy o2_pipeline_spec unit =
    SOME out /\ o1_source_unit_ok unit /\
  unit_entry_no_params unit /\ unit_defs_reach_uses unit /\
  unit_fmp_unsealed unit /\ o1_initial_state_ok vs_out /\
  vs_out.vs_fmp = vs_out.vs_initial_fmp /\ code_layout_valid vs_out /\
  vs_out.vs_call_ctx.cc_static /\
  reserved_intervals_wf unit.cu_context.ctx_global_reserved /\
  EVERY (\fn. fn.fn_eom = NONE) unit.cu_context.ctx_functions /\
  fixed_region_reserved 0 unit.cu_context /\ dead_wf D /\
  fmp_variant_room (SOME fmp) out.po_unit.cu_context vs_out /\
  generate_context_plan out.po_unit.cu_context = SOME plan /\
  codegen_assembly rpolicy out.po_unit = SOME prog /\
  (!fn inst l.
     MEM fn out.po_unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) /\
     inst.inst_opcode <> PHI /\ MEM (Label l) (compute_operands inst) ==>
     IS_SOME (FLOOKUP (SND (compute_label_offsets prog)) l)) /\
  initial_ctx_rel plan prog out.po_unit.cu_context vs_out es /\
  raw_variant fmp vs_in vs_out /\
  raw_unit_memory_ok unit.cu_context vs_in /\
  ptr_discipline F 0 unit.cu_context vs_in /\
  taint_within F D unit.cu_context vs_in /\
  mem_inv dload_offset_ok unit.cu_context vs_in /\
  mem_inv dload_headroom_ok unit.cu_context vs_in /\
  mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
    s.vs_code = vs_in.vs_code /\
    s.vs_data_section = vs_in.vs_data_section) unit.cu_context vs_in /\
  static_write_abort_at unit.cu_context (run_context fuel unit.cu_context vs_in)
    inst reached ==>
  ?r es' fexc fout lgs. run_call es = SOME (r,es') /\
    frame_outcome es r es' fexc fout lgs
Proof
  cheat
QED

(* Consumer candidate: the source result split by the create size, as
   static_write_exit_ok gives it; a failed compiled frame is taken by
   exception_outcome_rel, a successful one needs the request tie. *)
Theorem o2_static_freed_arm_consumer_success_only:
  tx.is_static /\
  vs.vs_outcomes = MAP SND (call_trace es) /\
  gobs = gas_explicit marks vs.vs_gas_readings ++ tail /\
  call_storage_ok am tx vs.vs_outcomes gobs /\
  FST (call_external (SOME vs.vs_outcomes) gobs am tx) =
    INR (Error (RuntimeError
      (if inst_create_size_ok inst reached then "write in static context"
       else "create initcode too large"))) /\
  LIST_REL (request_agree
      (storage_trace_horizon (source_storage_trace am tx vs.vs_outcomes gobs))
      tx.target)
    (SND (SND (call_external (SOME vs.vs_outcomes) gobs am tx)))
    reached.vs_requests /\
  frame_outcome es r es' fexc out lgs /\
  (fexc = NONE ==>
   LENGTH reached.vs_requests <= LENGTH (call_requests es) /\
   !k. k < LENGTH reached.vs_requests ==>
     request_agree_except
       (external_call_dead
          (storage_trace_horizon (source_storage_trace am tx vs.vs_outcomes gobs))
          tx (call_external (SOME vs.vs_outcomes) gobs am tx))
       (EL k reached.vs_requests) (EL k (call_requests es))) ==>
  call_result_rel_at_o2 gobs tops am tx es r es'
Proof
  cheat
QED

(* Arm B's third disjunct.  create_halt_exempt needs a non-static state, so
   at the static entry the shadow's exempt halt is read as the static
   abort prefix of the old memory disjunct. *)
Theorem static_shadow_joint_arm_abort_prefix:
  vs.vs_call_ctx.cc_static /\ static_write_free C vs /\
  EVERY wf_function C.ctx_functions /\
  max_live_eom C = SOME eom /\
  joint_trace (static_shadow vs) C q0 evs qs qlast /\
  j0 <= LENGTH evs /\
  EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
  (!i stk PG G tn fn inst s oms om hs h.
     i < j0 /\
     EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
     lowered_mem_fact eom C fn inst s /\ inst_create_size_ok inst s) /\
  ~lowered_mem_fact eom C fn0 inst0 s0 /\
  create_halt_exempt M fn0 s0 ==>
  mem_inv (\ctx fn inst s.
    in_static_abort_prefix fn s \/ lowered_mem_fact eom ctx fn inst s) C vs
Proof
  cheat
QED
