Theory createExcuseWindowTraceTexts
Ancestors
  createExcuseWindowTrace
  requestCutGasCount createExitCorrectness fnFrameSymbolicPrefix frameJointTrace
  frameJointTransition createHaltWindowInduction createHaltRun createHaltDefs
  asmOwnReadTrace asmSymOwnStep asmSymSem asmSem asmDataEnv codegenSymRel
  codegenEntryRel codegenLabelDisciplined contextCodegenRel stackPlanGen
  venomState venomInst venomWf venomExecSemantics venomCallOracleDefs unitShapeDefs
  unitMemInv e2eRequestCutDefs staticAbortDefs decodeAbortDefs
  finite_map list rich_list words arithmetic
Libs
  wordsLib

(* The stored excuse_window_read_trace statement (OLD) and its restatement
   with the create exemption taken on the state with any pad of gas readings
   appended (NEW): pad is universally quantified with the other variables,
   nothing else changes.  Texts only; nothing is proved here. *)

fun print_text label t = print ("TEXT " ^ label ^ "\n" ^ term_to_string t ^ "\n");
val stored = concl createExcuseWindowTraceTheory.excuse_window_read_trace;
val window_old = ``
  !env es0 rpolicy Q h0 hs0 om0 oms0 inst0 fn0 tn0 G0 PG0 stk0 qlast evs eom s0
      qs q0 j0 prog' prog vs0 cpl unit.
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
      fn0 s0 /\
    codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok unit /\
    code_labels_agree prog (lo_reloc prog prog') /\
    codegen_asm_entry_rel_reloc (lo_reloc prog prog') cpl prog vs0 (entry_asm_state vs0 es0) /\
    (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
    asm_data_env_lo_ok (lo_reloc prog prog') prog env vs0.vs_code /\
    focus_s7_symbolic_context_own T unit prog ==>
    ?j bb.
      EVERY inst_wf bb.bb_instructions /\
      (LENGTH (FILTER (\i. i.inst_opcode = GAS)
         (TAKE (j - s0.vs_inst_idx) (DROP s0.vs_inst_idx bb.bb_instructions)))
       <= LENGTH s0.vs_gas_readings ==>
       ?ht RQ SZ rq RD.
         asm_own_read_trace (\p r.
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
              EL a.sym_base.as_pc p = AsmOp "GAS" /\ a.sym_base.as_gas_readings = []))
           (\a. T) prog env vs0.vs_code ht (sym_init (entry_asm_state vs0 es0)) /\
         create_halt_run
           (\fn i st.
              (\fn i v. decode_read_at fn i v \/ source_memory_reads_disjoint cpl i v) fn i st /\
              (st.vs_inst_idx = j ==>
                 st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ /\
                 st.vs_gas_readings = RD /\
                 ?value off.
                   eval_operand (EL 0 i.inst_operands) st = SOME value /\
                   eval_operand (EL 1 i.inst_operands) st = SOME off /\
                   venom_create_request st value off SZ
                     (if i.inst_opcode = CREATE then NONE
                      else eval_operand (EL 3 i.inst_operands) st) = rq)) fn0 bb j {} s0) /\
      (~(LENGTH (FILTER (\i. i.inst_opcode = GAS)
           (TAKE (j - s0.vs_inst_idx) (DROP s0.vs_inst_idx bb.bb_instructions)))
         <= LENGTH s0.vs_gas_readings) ==>
       ?ht RQ. !SZ rq RD.
         asm_own_read_trace (\p r.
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
              EL a.sym_base.as_pc p = AsmOp "GAS" /\ a.sym_base.as_gas_readings = []))
           (\a. T) prog env vs0.vs_code ht (sym_init (entry_asm_state vs0 es0)))``;
val window_new = ``
  !env es0 rpolicy Q h0 hs0 om0 oms0 inst0 fn0 tn0 G0 PG0 stk0 qlast evs eom s0
      qs q0 j0 prog' prog vs0 cpl unit pad.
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
      fn0 (s0 with vs_gas_readings := s0.vs_gas_readings ++ pad) /\
    codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok unit /\
    code_labels_agree prog (lo_reloc prog prog') /\
    codegen_asm_entry_rel_reloc (lo_reloc prog prog') cpl prog vs0 (entry_asm_state vs0 es0) /\
    (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
    asm_data_env_lo_ok (lo_reloc prog prog') prog env vs0.vs_code /\
    focus_s7_symbolic_context_own T unit prog ==>
    ?j bb.
      EVERY inst_wf bb.bb_instructions /\
      (LENGTH (FILTER (\i. i.inst_opcode = GAS)
         (TAKE (j - s0.vs_inst_idx) (DROP s0.vs_inst_idx bb.bb_instructions)))
       <= LENGTH s0.vs_gas_readings ==>
       ?ht RQ SZ rq RD.
         asm_own_read_trace (\p r.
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
              EL a.sym_base.as_pc p = AsmOp "GAS" /\ a.sym_base.as_gas_readings = []))
           (\a. T) prog env vs0.vs_code ht (sym_init (entry_asm_state vs0 es0)) /\
         create_halt_run
           (\fn i st.
              (\fn i v. decode_read_at fn i v \/ source_memory_reads_disjoint cpl i v) fn i st /\
              (st.vs_inst_idx = j ==>
                 st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ /\
                 st.vs_gas_readings = RD /\
                 ?value off.
                   eval_operand (EL 0 i.inst_operands) st = SOME value /\
                   eval_operand (EL 1 i.inst_operands) st = SOME off /\
                   venom_create_request st value off SZ
                     (if i.inst_opcode = CREATE then NONE
                      else eval_operand (EL 3 i.inst_operands) st) = rq)) fn0 bb j {} s0) /\
      (~(LENGTH (FILTER (\i. i.inst_opcode = GAS)
           (TAKE (j - s0.vs_inst_idx) (DROP s0.vs_inst_idx bb.bb_instructions)))
         <= LENGTH s0.vs_gas_readings) ==>
       ?ht RQ. !SZ rq RD.
         asm_own_read_trace (\p r.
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
              EL a.sym_base.as_pc p = AsmOp "GAS" /\ a.sym_base.as_gas_readings = []))
           (\a. T) prog env vs0.vs_code ht (sym_init (entry_asm_state vs0 es0)))``;
fun is_exemption x = length (snd (strip_comb x)) = 3 andalso
  (fst (dest_const (fst (strip_comb x))) = "create_halt_exempt" handle HOL_ERR _ => false);
val pads = ref 0;
fun pad_state t =
  if is_exemption t then
    let val (M, args) = strip_comb t
        val st = List.nth (args, 2)
        val pad = mk_var ("pad", ``:bytes32 list``)
    in pads := !pads + 1;
       list_mk_comb (M, [hd args, hd (tl args),
         ``^st with vs_gas_readings := ^st.vs_gas_readings ++ ^pad``])
    end
  else if is_comb t then mk_comb (pad_state (rator t), pad_state (rand t))
  else if is_abs t then let val (v, b) = dest_abs t in mk_abs (v, pad_state b) end
  else t;
val window_derived =
  let val (vs, body) = strip_forall stored
      val () = pads := 0
      val (h, c) = dest_imp body
      val h' = pad_state h
      val () = if !pads = 1 then () else raise Fail "exemptions in the hypotheses"
      val () = pads := 0
      val c' = pad_state c
      val () = if !pads = 0 then () else raise Fail "exemption in the conclusion"
  in list_mk_forall (vs @ [mk_var ("pad", ``:bytes32 list``)], mk_imp (h', c)) end;
val () = if aconv window_old stored then print "OLD LITERAL IS THE STORED THEOREM AT fe4876e892\n"
         else raise Fail "old literal";
val () = if aconv window_new window_derived then
           print "NEW LITERAL: ONLY CHANGE IS THE EXEMPTION'S STATE, PADDED, WITH pad UNIVERSALLY QUANTIFIED LAST\n"
         else raise Fail "new literal";
val () = if aconv (snd (dest_imp (snd (strip_forall window_new)))) (snd (dest_imp (snd (strip_forall stored))))
         then print "CONCLUSION UNCHANGED\n" else raise Fail "conclusion moved";
val () = print_text "excuse_window_read_trace, padded (NEW)" window_new;
