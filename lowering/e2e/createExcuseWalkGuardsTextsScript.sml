Theory createExcuseWalkGuardsTexts
Ancestors
  requestCutGasCount

(* Statement text for the size-free part of the gas side's bridge
   (excuse_surplus_premises_from_excuse): the exemption at a free conjunct
   Q, only the memory fact below j0.  The bridge's own text is parsed and
   checked against the stored theorem; the new text is checked to be a
   closed proposition and printed. *)

fun print_text label t =
  if type_of t <> bool then raise Fail ("not a proposition: " ^ label)
  else if not (null (free_vars t)) then raise Fail ("free variables in " ^ label)
  else print ("TEXT " ^ label ^ "\n" ^ term_to_string t ^ "\nEND TEXT\n");

fun close_tm t = list_mk_forall (free_vars t, t);

val bridge_orig = ``
  !h0 hs0 om0 oms0 inst0 fn0 tn0 G0 PG0 stk0 qlast evs eom s0 qs q0 j0 prog'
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
       lowered_mem_fact eom unit.cu_context fn inst s /\
       inst_create_size_ok inst s) /\
    ~lowered_mem_fact eom unit.cu_context fn0 inst0 s0 /\
    create_halt_exempt
      (\fn' i u.
         lowered_mem_fact eom unit.cu_context fn' i u /\ inst_create_size_ok i u)
      fn0 s0 ==>
    ?j bb.
      lookup_block s0.vs_current_bb fn0.fn_blocks = SOME bb /\
      create_halt_run
        (\fn i v. decode_read_at fn i v \/ source_memory_reads_disjoint cpl i v)
        fn0 bb j {} s0 /\
      (?RQ SZ rq RD.
         create_halt_run
           (\fn inst s.
              (decode_read_at fn inst s \/
               source_memory_reads_disjoint cpl inst s) /\
              (s.vs_inst_idx = j ==>
               s.vs_requests = RQ /\
               eval_operand (EL 2 inst.inst_operands) s = SOME SZ /\
               s.vs_gas_readings = RD ++ [] /\
               ?value off.
                 eval_operand (EL 0 inst.inst_operands) s = SOME value /\
                 eval_operand (EL 1 inst.inst_operands) s = SOME off /\
                 venom_create_request s value off SZ
                   (if inst.inst_opcode = CREATE then NONE
                    else eval_operand (EL 3 inst.inst_operands) s) = rq)) fn0 bb j
           {}
           (s0 with
            <|vs_gas_readings := s0.vs_gas_readings ++ [];
              vs_outcomes := TAKE (LENGTH s0.vs_outcomes) s0.vs_outcomes|>) /\
         w2n SZ <= 2 * max_code_size) /\
      joint_trace vs0 unit.cu_context q0 evs qs qlast /\ j0 <= LENGTH evs /\
      (!i stk PG G tn fn inst s oms om hs h.
         i < j0 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
         ~in_revert_forward fn s /\
         focus_s7_symbolic_guard_own (lo_reloc prog prog') cpl fn inst s) /\
      (!i stk PG G tn fn inst s oms om hs h.
         i < j0 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
         inst_create_size_ok inst s) /\
      EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0``;
val () = if aconv (close_tm bridge_orig)
                  (close_tm (concl requestCutGasCountTheory.excuse_surplus_premises_from_excuse))
         then print "ORIGINAL MATCHES excuse_surplus_premises_from_excuse\n"
         else raise Fail "bridge text differs";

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
val () = print_text "excuse_window_walk_guards" excuse_window_walk_guards_text;
