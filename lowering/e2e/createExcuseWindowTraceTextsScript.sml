Theory createExcuseWindowTraceTexts
Ancestors
  requestCutGasCount createExitCorrectness

(* Statement text for the composition from the size-free walk lemma
   (excuse_window_walk_guards) to the closes' hypotheses: the walk lemma,
   the trace prefix to the plan at EL j0, the window lemma at
   n = LENGTH s0.vs_outcomes and pad = [], and the prefix joined to the
   window's read trace from sym_init of the entry state.  The walk lemma's
   hypotheses are taken verbatim; the two branches are checked against the
   hypotheses of create_halt_request_count and call_excuse_close_unmet_count. *)

fun print_text label t =
  if type_of t <> bool then raise Fail ("not a proposition: " ^ label)
  else if not (null (free_vars t)) then raise Fail ("free variables in " ^ label)
  else print ("TEXT " ^ label ^ "\n" ^ term_to_string t ^ "\nEND TEXT\n");

fun close_tm t = list_mk_forall (free_vars t, t);

val excuse_window_walk_guards_text = close_tm ``
  !Q h0 hs0 om0 oms0 inst0 fn0 tn0 G0 PG0 stk0 qlast evs eom s0 qs q0 j0 prog'
      prog vs0 cpl unit.
    generate_context_plan unit.cu_context = SOME cpl /\
    codegen_context_obligations (\_0 _1 _2 _3. F) unit.cu_context cpl /\
    vs0.vs_initial_fmp = n2w cpl.cp_initial_fmp /\
    (!l. FLOOKUP vs0.vs_labels l =
         OPTION_MAP n2w (FLOOKUP (lo_reloc prog prog') l)) /\
    (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
       i < j0 /\
       EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 /\
       request_cut (LENGTH s0.vs_requests) s1 /\ ~in_static_abort_prefix fn1 s1 ==>
       code_end_offset_ok (\c fn' inst' u. fn' = fn1 /\ inst' = inst1 /\ u = s1)
         unit.cu_context) /\ max_live_eom unit.cu_context = SOME eom /\
    joint_trace vs0 unit.cu_context q0 evs qs qlast /\ j0 <= LENGTH evs /\
    EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
    (!i stk PG G tn fn inst s oms om hs h.
       i < j0 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
       lowered_mem_fact eom unit.cu_context fn inst s) /\
    ~lowered_mem_fact eom unit.cu_context fn0 inst0 s0 /\
    create_halt_exempt
      (\fn' i u. lowered_mem_fact eom unit.cu_context fn' i u /\ Q fn' i u)
      fn0 s0 ==>
    ?j bb.
      lookup_block s0.vs_current_bb fn0.fn_blocks = SOME bb /\
      EVERY inst_wf bb.bb_instructions /\
      create_halt_run
        (\fn i v. (decode_read_at fn i v \/ source_memory_reads_disjoint cpl i v) /\
                  Q fn i v)
        fn0 bb j {} s0 /\
      (!i stk PG G tn fn inst s oms om hs h.
         i < j0 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
         ~in_revert_forward fn s /\
         focus_s7_symbolic_guard_own (lo_reloc prog prog') cpl fn inst s)``;

val (walk_hyps, _) = dest_imp (snd (strip_forall excuse_window_walk_guards_text));

val window_exit = ``\p r.
  ((?out. r = SymRevert out /\ out.sym_base.as_requests <<= RQ) \/
   (?out. r = SymFault out /\ out.sym_base.as_requests <<= RQ) \/
   (?c c' v off stk. r = SymOK c /\ c.sym_base.as_pc < LENGTH p /\
     MEM (EL c.sym_base.as_pc p) [AsmOp "CREATE"; AsmOp "CREATE2"] /\
     c.sym_stack = Val v::Val off::Val SZ::stk /\
     LENGTH c.sym_base.as_requests = LENGTH RQ /\
     c.sym_base.as_gas_readings = RD /\
     sym_steps_own p env vs0.vs_code 1 c = SymOK c' /\
     c'.sym_base.as_requests = RQ ++ [rq])) \/
  (?a. r = SymOK a /\ a.sym_base.as_pc < LENGTH p /\
     EL a.sym_base.as_pc p = AsmOp "GAS" /\ a.sym_base.as_gas_readings = [])``;

val read_trace = ``asm_own_read_trace ^window_exit (\a. T) prog env vs0.vs_code ht
  (sym_init (entry_asm_state vs0 es0))``;

val pinned_run = ``create_halt_run
  (\fn i st. (\fn i v. decode_read_at fn i v \/ source_memory_reads_disjoint cpl i v) fn i st /\
     (st.vs_inst_idx = j ==>
        st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ /\
        st.vs_gas_readings = RD /\
        ?value off.
          eval_operand (EL 0 i.inst_operands) st = SOME value /\
          eval_operand (EL 1 i.inst_operands) st = SOME off /\
          venom_create_request st value off SZ
            (if i.inst_opcode = CREATE then NONE
             else eval_operand (EL 3 i.inst_operands) st) = rq)) fn0 bb j {} s0``;

val met = ``LENGTH (FILTER (\i. i.inst_opcode = GAS)
              (TAKE (j - s0.vs_inst_idx) (DROP s0.vs_inst_idx bb.bb_instructions)))
            <= LENGTH s0.vs_gas_readings``;

val excuse_window_read_trace_text = close_tm (mk_imp (
  list_mk_conj (strip_conj walk_hyps @ strip_conj ``
    codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok unit /\
    code_labels_agree prog (lo_reloc prog prog') /\
    codegen_asm_entry_rel_reloc (lo_reloc prog prog') cpl prog vs0 (entry_asm_state vs0 es0) /\
    (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
    asm_data_env_lo_ok (lo_reloc prog prog') prog env vs0.vs_code /\
    focus_s7_symbolic_context_own T unit prog``),
  ``?j bb.
      lookup_block s0.vs_current_bb fn0.fn_blocks = SOME bb /\
      EVERY inst_wf bb.bb_instructions /\
      create_halt_run
        (\fn i v. (decode_read_at fn i v \/ source_memory_reads_disjoint cpl i v) /\
                  Q fn i v)
        fn0 bb j {} s0 /\
      (^met ==> ?ht RQ SZ rq RD. ^read_trace /\ ^pinned_run) /\
      (~^met ==>
         ?ht RQ. LENGTH RQ <= LENGTH s0.vs_requests + LENGTH s0.vs_outcomes /\
           !SZ rq RD. ^read_trace)``));
val () = print_text "excuse_window_read_trace" excuse_window_read_trace_text;

(* The met branch's run is create_halt_request_count's hypothesis at
   M = window_pred; the not-met branch's read trace is
   call_excuse_close_unmet_count's at E = entry_asm_state vs0 es0. *)
fun hyp_conjs th = strip_conj (fst (dest_imp (snd (strip_forall (concl th)))));
val count_run = valOf (List.find (fn t => is_comb t andalso
  fst (dest_const (fst (strip_comb t))) = "create_halt_run" handle HOL_ERR _ => false)
  (hyp_conjs create_halt_request_count));
val () = if can (match_term count_run) pinned_run
         then print "MET RUN MATCHES create_halt_request_count\n"
         else raise Fail "met run";
val close_trace = valOf (List.find (fn t => is_forall t)
  (hyp_conjs call_excuse_close_unmet_count));
val E = ``E:asm_state``;
val close_trace_at_entry =
  subst [E |-> ``entry_asm_state vs0 es0``]
    (subst [``^E.as_code`` |-> ``vs0.vs_code``] close_trace);
val () = if can (match_term close_trace_at_entry) ``!SZ rq RD. ^read_trace``
         then print "UNMET TRACE MATCHES call_excuse_close_unmet_count\n"
         else raise Fail "unmet trace";
