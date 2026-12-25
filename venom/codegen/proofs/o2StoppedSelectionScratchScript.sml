(*
 * Scratch statements: the stopped selection over the unit shape and the index
 * n of DFT's input, 7 at O1 and 58 at O2, and the step bound it asks.
 * Statements only, each proof is `cheat`.
 *)
Theory o2StoppedSelectionScratch
Ancestors
  gasFocusWalkInventoryReplay
  decodeAbortDefs gasFocusUniformStop gasFocusPacketCoverage
  gasFocusJointProgress gasFocusOwnSetup gasFocusFalseCodegenContext
  fnPlanPlaceRevertPostamble asmSpliceOwn asmSymOwnStep
  dftGasFromListTraceDefs dftGasFromListTraceContinuation
  o1ContractCfgNormJointCursors frameJointTrace frameJointTransition
  fnFramePrefixDriver fnFrameSymbolicPrefix codegenEntryRel
  o1PipelineCorrect o1SafeUpto o1PassContract o1PassLift unitMemInv
  venomPipelineRunner venomPassSchedule irSupply fcgDefs dftGasOracleDefs
  gasEvents contextRawReachable memSafeRun venomExecSemantics venomWf
  venomInst venomState unitShapeDefs codegenSymRel asmDataEnv asmFrameRel
  asmOptimizer asmSem asmSymSem symbolResolve contextCodegenRel
  lowerDloadDefs staticAbortDefs frameOutcome callTrace o1RequestContract
  unitTransformDefs ptrDiscipline passSimulationDefs vfmExecution codegen
  asmIR o1ContractCfgNormCursors cfgNormSupplySim stateFrame
  gasFocusPlainGasPreEdge codegenAsmProgOk dftPacketReservedMask
  dftPacketWindowGas dftPacketReservedGas dftGasAheadDefs createHaltDefs
  finite_map words arithmetic
  codegenSymO2Rel codegenSymO2Mode codegenSymStaticAt codegenLabelDisciplined
  dftFinitePacket dftRunRel o2ContractCfgNormCursors o2PassContract o2UnitShapeDefs
  o2DataLabelRefs o2DataLayout codeJumpMap symFnSimSpec
  stackPlanTypes[qualified] list rich_list

val route_entry = ``vs0 with vs_gas_readings := (fill:'g -> bytes32 list) g``;
val route_cut = ``MIN (LENGTH ((marks:'g -> 'm list) g))
                      (LENGTH ((fill:'g -> bytes32 list) g))``;
val route_events = ``
  gas_events_blocks f ((stage:num -> venom_context) n) stagefn
    (^route_entry with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)``;

(* What the texts below ask of the label map lo besides the jump map: without
   the optimizer it is the program's own offsets, with it the data labels are at
   their offsets in the installed code and, at ShapeO2, so are the labels in
   the jump tables.  At lo_reloc prog prog' the givers are lo_reloc_refl,
   lo_reloc_data_env and, for a program with no AsmDataLabel,
   data_label_slots_mem_label.  At lo_reloc_o2 the last is
   sym_table_lo_ok_reloc_o2. *)
val map_ok = ``
  (fin = K SOME ==> lo = SND (compute_label_offsets prog)) /\
  (fin = asm_opt_finalizer ==>
     asm_data_env_lo_ok lo prog (asm_data_env prog' vs0.vs_code) vs0.vs_code /\
     (shape = ShapeO2 ==>
        sym_table_lo_ok lo prog (asm_data_env prog' vs0.vs_code)))``;

(* focus_own_prefix_budget over the shape and the label map: the step bound
   that focus_walk_stopped_selection_own_at asks. *)
Theorem focus_own_prefix_budget_at:
  fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
  codegen_assembly rpolicy out.po_unit = SOME prog /\
  unit_shape_ok_at shape out.po_unit /\
  (shape = ShapeO2 ==> LENGTH (assemble prog') < 65536) /\
  code_jump_map_ok prog lo (build_offset_to_pc prog) /\ ^map_ok /\
  vs0.vs_code = assemble prog' ++ vs0.vs_data_section /\
  asm_frame_rel_tail [] prog' vs0.vs_data_section es0
    (entry_asm_state vs0 es0) es0 /\
  run_call es0 = SOME (result,final) /\
  ~frame_resource_starved es0 result final /\
  (fin = asm_opt_finalizer ==>
     focus_s7_symbolic_context_own_at shape T out.po_unit prog) ==>
  ?B. !k ast.
    asm_steps lo (build_offset_to_pc prog)
      prog k (entry_asm_state vs0 es0) = AsmOK ast /\
    (fin = asm_opt_finalizer ==>
      ?ss. sym_steps_mode_at shape T prog (asm_data_env prog' vs0.vs_code)
        vs0.vs_code k (sym_init (entry_asm_state vs0 es0)) = SymOK ss) ==>
    k <= B /\
    (fin = asm_opt_finalizer /\ ast.as_pc < LENGTH prog /\
      EL ast.as_pc prog = AsmOp "GAS" ==> ast.as_gas_readings <> [])
Proof
  cheat
QED

(* focus_walk_stopped_selection_own over the shape and the index n of DFT's
   input.  What O1's text has from its pipeline's name is asked of the output
   unit and of the three stages n to n + 2, as focus_packet_schedule_stages
   concludes them.
   The last premise is the route from the source to the stage n, the only one:
   for every index g, with the readings fill g, the stage's first events carry
   the marks of g, and before the cut the lowered memory fact and the copy bound
   hold.  At O1, fill is the identity and marks is markf.  At O2, g is a source
   list with a tail, and fill g is what the deletions leave of the list, and the
   tail: o2_producer_route_at (o2GasMaskLinkScratch) has it in that form.
   unit1 and rels are the CFGNormalization input unit and its relabels, which
   the ShapeO2 cursors name. *)
Theorem focus_walk_stopped_selection_own_at:
  ctx_pass_stage rpolicy (CFP_Simple VP_DFT) any_view (stage n) (stage (n + 1)) /\
  ctx_pass_stage rpolicy (CFP_Simple VP_CFGNormalization) any_view
    (stage (n + 1)) (stage (n + 2)) /\
  stage (n + 2) = out.po_unit.cu_context /\
  (!k. n <= k /\ k <= n + 2 ==> o1_ctx_shape_at shape (stage k)) /\
  EVERY (\fn. wf_ssa fn /\ fn_pseudos_prefix fn /\
              EVERY (\inst. inst.inst_opcode <> ALLOCA /\ inst.inst_opcode <> DJMP)
                    (fn_insts fn)) (stage n).ctx_functions /\
  EVERY wf_ssa (stage (n + 1)).ctx_functions /\
  ctx_labels_bound (stage n) vs0.vs_labels /\
  (stage n).ctx_entry = SOME nm /\
  lookup_function nm (stage n).ctx_functions = SOME stagefn /\
  fn_entry_label stagefn = SOME lbl /\
  o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\
  code_layout_valid vs0 /\ LENGTH vs0.vs_data_section < dimword (:256) DIV 2 /\
  unit_shape_ok_at shape out.po_unit /\
  (shape = ShapeO2 ==>
     unit_data_refs_ok out.po_unit /\ unit_data_layout out.po_unit vs0 /\
     LENGTH (assemble prog') < 65536) /\
  generate_context_plan out.po_unit.cu_context = SOME cpl /\
  stackPlanTypes$context_plan_layout_wf cpl /\
  codegen_assembly rpolicy out.po_unit = SOME prog /\
  fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
  (fin = asm_opt_finalizer ==>
     label_flow_own_ok_at shape out.po_unit.cu_context /\
     sym_unit_static_ok_at shape out.po_unit) /\
  (vs0.vs_call_ctx.cc_static ==>
     !fn inst. MEM fn out.po_unit.cu_context.ctx_functions /\
               MEM inst (fn_insts fn) ==>
               ~MEM (Label "runtime_begin") inst.inst_operands) /\
  vs0.vs_code = assemble prog' ++ vs0.vs_data_section /\
  code_jump_map_ok prog lo o2pc /\ ^map_ok /\
  codegen_asm_entry_rel_reloc lo cpl prog vs0
    (entry_asm_state vs0 es0) /\
  asm_frame_rel_tail [] prog' vs0.vs_data_section es0
    (entry_asm_state vs0 es0) es0 /\
  (?B. !k ast.
    asm_steps lo o2pc
      prog k (entry_asm_state vs0 es0) = AsmOK ast /\
    (fin = asm_opt_finalizer ==>
      ?ss. sym_steps_mode_at shape T prog (asm_data_env prog' vs0.vs_code) vs0.vs_code k
        (sym_init (entry_asm_state vs0 es0)) = SymOK ss) ==>
    k <= B /\
    (fin = asm_opt_finalizer /\ ast.as_pc < LENGTH prog /\
      EL ast.as_pc prog = AsmOp "GAS" ==> ast.as_gas_readings <> [])) /\
  run_call es0 = SOME (result,final) /\
  ~frame_resource_starved es0 result final /\
  (!g. ?f.
    ^route_cut <= LENGTH ^route_events /\
    TAKE ^route_cut (MAP project ^route_events) = TAKE ^route_cut (marks g) /\
    mem_inv (\ctx fn inst s.
      gas_cut ^route_cut ^route_entry s ==>
      lowered_mem_fact cpl.cp_max_static_eom ctx fn inst s) (stage n) ^route_entry /\
    code_end_offset_ok_at shape
      (\ctx fn inst s. raw_reachable ^route_entry ctx fn inst s /\
                       gas_cut ^route_cut ^route_entry s) (stage n)) ==>
  ?unit1 rels slots runused resv raw_slots sites unused N root_sf root_tf root_entry lbl7
    q80 q90 evs8 qs8 evs9 qs9 schedules current saved asm_fuel ast ss j obs
    acts blocks calls ms_tab es_tab ks_tab rooted_eval p d
    stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 hist8
    stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9.
    (0 < N /\
    root_entry = vs0 with <|vs_prev_bb := NONE; vs_current_bb := lbl7; vs_inst_idx := 0|> /\
    (stage n).ctx_entry = SOME nm /\ (stage (n + 1)).ctx_entry = SOME nm /\
    lookup_function nm (stage n).ctx_functions = SOME root_sf /\
    lookup_function nm (stage (n + 1)).ctx_functions = SOME root_tf /\
    fn_entry_label root_sf = SOME lbl7 /\ fn_entry_label root_tf = SOME lbl7 /\
    joint_initial vs0 (stage (n + 1)) q80 /\ joint_initial vs0 (stage (n + 2)) q90 /\
    joint_trace vs0 (stage (n + 1)) q80 evs8 qs8 (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 hist8) /\
    joint_trace vs0 (stage (n + 2)) q90 evs9 qs9 (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) /\
    cfg_norm_joint_cursors_at shape (unit1,rels) (stage (n + 1)) (stage (n + 2)) (schedules,current,saved) (JointConfig stk8 PG8 G8 tn8 fn8
      inst8 s8 oms8 om8 hs8 hist8) (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) /\
    asm_steps lo o2pc
      prog asm_fuel (entry_asm_state vs0 es0) = AsmOK ast /\
    (fin = K SOME ==> normal_frame_plan_reloc shape lo o2pc
      rpolicy out.po_unit cpl prog (vs0 with
      <|vs_call_entry_fmp := n2w cpl.cp_initial_fmp; vs_return_pc_token := 0w;
      vs_inst_idx := 0|>) es0 (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) ast) /\
    (fin = asm_opt_finalizer ==>
      sym_steps_mode_at shape T prog (asm_data_env prog' vs0.vs_code) vs0.vs_code asm_fuel (sym_init (entry_asm_state vs0 es0)) =
        SymOK ss /\
      normal_frame_symbolic_plan_own_at shape o2pc T lo
        (asm_data_env prog' vs0.vs_code) vs0.vs_code rpolicy out.po_unit cpl prog vs0 es0
        (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) ast ss) /\
    dft_focus_packet_rel_at shape N (stage n) (stage (n + 1)) root_sf root_tf root_entry (j,obs)
      acts blocks calls ms_tab es_tab ks_tab rooted_eval p d (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8
        oms8 om8 hs8 hist8) raw_slots sites unused /\
    j = LENGTH evs8 /\ LENGTH evs8 <= LENGTH evs9 /\ LENGTH (TAKE j (dftGasFromListTraceDefs$trace_blocks
      [] 0 N (stage (n + 1)) root_tf root_entry)) = j /\
    j < LENGTH (dftGasFromListTraceDefs$trace_blocks [] 0 N (stage (n + 1)) root_tf root_entry) /\ obs =
      dftGasFromListTraceDefs$trace_gas (TAKE j (dftGasFromListTraceDefs$trace_blocks [] 0 N (stage (n + 1))
      root_tf root_entry)) /\
    EL j (dftGasFromListTraceDefs$trace_blocks [] 0 N (stage (n + 1)) root_tf root_entry) =
      ((p,d,inst8.inst_id),fn8,inst8,s8) /\
    LENGTH raw_slots = LENGTH sites /\
    PERM (MAP THE (FILTER IS_SOME raw_slots) ++ unused) (gas_readings es0) /\
    (?align old_cursors old_asm old_sym costs.
      LENGTH costs = LENGTH evs9 /\ LENGTH old_asm = LENGTH evs9 /\
      (fin = asm_opt_finalizer ==> LENGTH old_sym = LENGTH evs9) /\
      align 0 = 0 /\ align (LENGTH evs9) = j /\
      asm_fuel = SUM costs /\ ast = EL (LENGTH evs9) ((entry_asm_state vs0 es0)::old_asm) /\
      (fin = asm_opt_finalizer ==> ss = EL (LENGTH evs9) (sym_init (entry_asm_state vs0 es0)::old_sym)) /\
      LIST_REL (\cost edge. 0 < cost \/
        (\q. case q of JointConfig stk PG G tn fn inst s oms om hs h =>
           case lookup_block s.vs_current_bb fn.fn_blocks of
             NONE => 0
           | SOME bb => LENGTH bb.bb_instructions - s.vs_inst_idx) (SND edge) <
        (\q. case q of JointConfig stk PG G tn fn inst s oms om hs h =>
           case lookup_block s.vs_current_bb fn.fn_blocks of
             NONE => 0
           | SOME bb => LENGTH bb.bb_instructions - s.vs_inst_idx) (FST edge))
        costs (ZIP (TAKE (LENGTH evs9) (q90::qs9),qs9)) /\
      (!k. k < LENGTH evs9 ==>
        align k <= j /\
        (align (SUC k) = align k \/ align (SUC k) = SUC (align k)) /\
        align (SUC k) <= j /\
        cfg_norm_joint_cursors_at shape (unit1,rels) (stage (n + 1)) (stage (n + 2)) (old_cursors k) (EL (align k) (q80::qs8)) (EL k
          (q90::qs9)) /\
        asm_steps lo o2pc
          prog (EL k costs) (EL k ((entry_asm_state vs0 es0)::old_asm)) =
            AsmOK (EL (SUC k) ((entry_asm_state vs0 es0)::old_asm)) /\
        (fin = asm_opt_finalizer ==>
          sym_steps_mode_at shape T prog (asm_data_env prog' vs0.vs_code) vs0.vs_code (EL k costs) (EL k (sym_init (entry_asm_state vs0
            es0)::old_sym)) =
            SymOK (EL (SUC k) (sym_init (entry_asm_state vs0 es0)::old_sym))) /\
        (case ((EL (align k) (q80::qs8)),(EL k (q90::qs9))) of
          (JointConfig frames8 p8 g8 t8 f8 i8 u8 o8 m8 sh8 oh8,
           JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) =>
            (~in_revert_forward fn9 s9 /\
    focus_s7_symbolic_guard_own_at shape lo cpl fn9 inst9 s9) /\ (active_inst fn9 inst9 s9 /\
    (inst9.inst_opcode = INVOKE ==>
      ?nm' ops callee args ent.
        decode_invoke inst9 = SOME (nm',ops) /\
        lookup_function nm' (stage (n + 2)).ctx_functions = SOME callee /\
        eval_operands ops s9 = SOME args /\ setup_callee callee args s9 = SOME ent) /\
    (inst9.inst_opcode <> INVOKE ==>
      (?u. step_inst 0 (stage (n + 2)) inst9 s9 = OK u /\ ~u.vs_halted) \/
      (stk9 <> [] /\ ?ir u. step_inst 0 (stage (n + 2)) inst9 s9 = IntRet ir u))) /\
            (align (SUC k) = SUC (align k) /\ i8.inst_opcode = GAS ==>
              u8.vs_gas_readings <> [])))) /\
    (?sf inc entry order res nrest bb bt ps xs ys rho in_state h0
        body_entry count front closed brest.
        FLOOKUP acts p = SOME (sf,fn8,inc,entry,order,res,nrest) /\
        FLOOKUP blocks (p,d) =
          SOME (bb,bt,ps,xs,ys,rho,in_state,h0,body_entry,count,front,closed,brest) /\
        get_instruction bt s8.vs_inst_idx = SOME inst8 /\
        ?q z src_inst cuts levels Mcut Ecut Kcut mr er kr.
          src_inst = EL (LENGTH z)
            (DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions) /\
          ((IS_SOME body_entry /\ LENGTH ps <= s8.vs_inst_idx /\
            s8.vs_inst_idx - LENGTH ps < LENGTH rho /\
            q = EL (s8.vs_inst_idx - LENGTH ps) rho /\ q < LENGTH xs /\
            (p <> p \/ d <> d \/ s8 <> s8 \/
              (EVERY (\i. ~is_terminator i.inst_opcode) (TAKE q xs) /\
               (!r. r < q /\ (EL r xs).inst_opcode = INVOKE ==> MEM r (TAKE count rho)))) /\
            (inv_memory_observation inst8.inst_opcode \/ is_fallible inst8 \/
               inst8.inst_opcode = INVOKE ==> EL q xs = inst8) /\
            z = DROP (phi_prefix_length bb.bb_instructions) ps ++ TAKE q xs) \/
           (p = p /\ d = d /\ s8 = s8 /\ body_entry = NONE /\
            s8.vs_inst_idx < LENGTH ps /\ q = 0 /\
            z = DROP (phi_prefix_length bb.bb_instructions) (TAKE s8.vs_inst_idx ps))) /\
          MAP (\(ai,ds,ei,qi,zi). ai) cuts =
            REVERSE (GENLIST (\i. DROP i p) (SUC (LENGTH p))) /\
          LENGTH cuts = LENGTH levels /\
          (!i ai ds ei qi zi.
            i < LENGTH cuts /\ EL i cuts = (ai,ds,ei,qi,zi) ==>
            ?sfi tfi inci enti orderi resi nresti bbi bti psi xsi ysi rhoi
              ini hi bei counti fronti closedi resti later.
              FLOOKUP acts ai = SOME (sfi,tfi,inci,enti,orderi,resi,nresti) /\
              FLOOKUP blocks (ai,ei) =
                SOME (bbi,bti,psi,xsi,ysi,rhoi,ini,hi,bei,counti,fronti,closedi,resti) /\
              orderi = ds ++ ei::later /\
              (if SUC i = LENGTH cuts then
                ai = p /\ ei = d /\ qi = q /\ zi = z
              else
                ?cid h b0 done_at_call child_entry ret.
                  EL (SUC i) (MAP (\(aj,djs,ej,qj,zj). aj) cuts) = (ei,cid)::ai /\
                  FLOOKUP calls (ai,ei,cid) =
                    SOME (qi,h,b0,done_at_call,child_entry,ret) /\
                  qi < LENGTH xsi /\ (EL qi xsi).inst_id = cid /\
                  zi = DROP (phi_prefix_length bbi.bb_instructions) psi ++ TAKE qi xsi /\
                  EVERY (\x. ~is_terminator x.inst_opcode) (TAKE qi xsi) /\
                  (!r. r < qi /\ (EL r xsi).inst_opcode = INVOKE ==>
                    MEM r done_at_call)) /\
              EL i levels =
                (sfi,
                 MAP (\f.
                   (FST (THE (FLOOKUP blocks (ai,f))),f,
                    DROP (phi_prefix_length
                      (FST (THE (FLOOKUP blocks (ai,f)))).bb_instructions)
                      (FST (THE (FLOOKUP blocks (ai,f)))).bb_instructions)) ds ++
                   [(bbi,ei,zi)],
                 if SUC i = LENGTH cuts then NONE else SOME (EL qi xsi))) /\
          Mcut = FLAT (MAP (\(ai,ds,ei,qi,zi).
            FLAT (MAP (\f. FLAT (THE (FLOOKUP ms_tab (ai,f)))) ds) ++
            FLAT (TAKE qi (THE (FLOOKUP ms_tab (ai,ei))))) cuts) /\
          Ecut = FLAT (MAP (\(ai,ds,ei,qi,zi).
            FLAT (MAP (\f. FLAT (THE (FLOOKUP es_tab (ai,f)))) ds) ++
            FLAT (TAKE qi (THE (FLOOKUP es_tab (ai,ei))))) cuts) /\
          Kcut = FLAT (MAP (\(ai,ds,ei,qi,zi).
            FLAT (MAP (\f. FLAT (THE (FLOOKUP ks_tab (ai,f)))) ds) ++
            FLAT (TAKE qi (THE (FLOOKUP ks_tab (ai,ei))))) cuts) /\
          raw_slots = Mcut ++ mr /\ sites = Ecut ++ er /\ (FLAT (MAP (\e. FLAT (THE (FLOOKUP ks_tab
            ([],e)))) (FST (SND (SND (SND (SND (THE (FLOOKUP acts []))))))))) = Kcut ++ kr /\
          LENGTH Mcut = LENGTH Ecut /\ LENGTH Mcut = LENGTH Kcut /\
          (!F gs tail.
            N <= F /\
            LIST_REL (\slot w. slot = NONE \/ slot = SOME w) Mcut gs ==>
            (?extra. Ecut = FST (rooted_eval F (stage n) levels
              (root_entry with vs_gas_readings := gs ++ tail)) ++ extra) /\
            (case SND (rooted_eval F (stage n) levels (root_entry with vs_gas_readings := gs ++ tail)) of
              OK u =>
                FST (rooted_eval F (stage n) levels
                  (root_entry with vs_gas_readings := gs ++ tail)) = Ecut /\
                u.vs_gas_readings = tail /\
                (?before after.
                  dftGasFromListTraceDefs$trace_blocks [] 0 F (stage n) root_sf
                    (root_entry with vs_gas_readings := gs ++ tail) =
                    before ++ [((p,d,(EL (LENGTH z)
                      (DROP (phi_prefix_length bb.bb_instructions)
                        bb.bb_instructions)).inst_id),sf,
                      EL (LENGTH z) (DROP (phi_prefix_length bb.bb_instructions)
                        bb.bb_instructions),u)] ++ after /\
                  dftGasFromListTraceDefs$trace_gas before = ZIP (Kcut,gs)) /\
                (!tail'. rooted_eval F (stage n) levels
                  (root_entry with vs_gas_readings := gs ++ tail') =
                    (Ecut,OK (u with vs_gas_readings := tail'))) /\
                (body_entry = NONE ==>
                  u with vs_gas_readings := s8.vs_gas_readings = s8) /\
                (p = p /\ d = d /\ IS_SOME body_entry /\
                 inv_memory_observation inst8.inst_opcode /\ EL q xs = inst8 ==>
                  (!op. MEM op inst8.inst_operands ==>
                    eval_operand op u = eval_operand op s8) /\
                  u.vs_initial_fmp = s8.vs_initial_fmp)
            | stopped =>
                run_blocks F (stage n) root_sf
                  (root_entry with vs_gas_readings := gs ++ tail) = stopped /\
                gas_events_blocks F (stage n) root_sf
                  (root_entry with vs_gas_readings := gs ++ tail) =
                    FST (rooted_eval F (stage n) levels
                      (root_entry with vs_gas_readings := gs ++ tail)))) /\
          (!F gs tail cut u.
            N <= F /\ LIST_REL (\slot w. slot = NONE \/ slot = SOME w) Mcut gs /\
            LENGTH Mcut < cut /\
            mem_inv (\ctx src_fn src_inst src_state.
              gas_cut cut (root_entry with vs_gas_readings := gs ++ tail) src_state ==>
                static_mem_ok cpl.cp_max_static_eom ctx src_fn src_inst src_state)
              (stage n) (root_entry with vs_gas_readings := gs ++ tail) /\
            rooted_eval F (stage n) levels (root_entry with vs_gas_readings := gs ++ tail) =
              (Ecut,OK u) ==>
            static_mem_ok cpl.cp_max_static_eom (stage n) sf src_inst u /\
            (~in_revert_forward fn8 s8 ==> ~in_revert_forward sf u) /\
            (inv_memory_observation src_inst.inst_opcode ==>
              (!op. MEM op src_inst.inst_operands ==> eval_operand op u = eval_operand op s8) /\
              u.vs_initial_fmp = s8.vs_initial_fmp))) /\
    (!h. h < j ==>
      ?a e tf inst visit_state stk PG G tn oms om hs hist.
        EL h (TAKE j (dftGasFromListTraceDefs$trace_blocks [] 0 N (stage (n + 1)) root_tf root_entry)) =
          ((a,e,inst.inst_id),tf,inst,visit_state) /\
        EL h (q80::qs8) = JointConfig stk PG G tn tf inst visit_state oms om hs hist /\
        ?sf inc entry order res nrest bb bt ps xs ys rho in_state h0
          body_entry count front closed brest.
          FLOOKUP acts a = SOME (sf,tf,inc,entry,order,res,nrest) /\
          FLOOKUP blocks (a,e) =
            SOME (bb,bt,ps,xs,ys,rho,in_state,h0,body_entry,count,front,closed,brest) /\
          get_instruction bt visit_state.vs_inst_idx = SOME inst /\
          ((inv_memory_observation inst.inst_opcode \/ is_fallible inst \/
            inst.inst_opcode = INVOKE) /\ ~in_revert_forward tf visit_state ==>
            ?q z src_inst cuts levels Mcut Ecut Kcut mr er kr.
              src_inst = EL (LENGTH z)
                (DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions) /\
              ((IS_SOME body_entry /\ LENGTH ps <= visit_state.vs_inst_idx /\
                visit_state.vs_inst_idx - LENGTH ps < LENGTH rho /\
                q = EL (visit_state.vs_inst_idx - LENGTH ps) rho /\ q < LENGTH xs /\
                (a <> p \/ e <> d \/ visit_state <> s8 \/
                  (EVERY (\i. ~is_terminator i.inst_opcode) (TAKE q xs) /\
                   (!r. r < q /\ (EL r xs).inst_opcode = INVOKE ==> MEM r (TAKE count rho)))) /\
                (inv_memory_observation inst.inst_opcode \/ is_fallible inst \/
                   inst.inst_opcode = INVOKE ==> EL q xs = inst) /\
                z = DROP (phi_prefix_length bb.bb_instructions) ps ++ TAKE q xs) \/
               (a = p /\ e = d /\ visit_state = s8 /\ body_entry = NONE /\
                visit_state.vs_inst_idx < LENGTH ps /\ q = 0 /\
                z = DROP (phi_prefix_length bb.bb_instructions) (TAKE visit_state.vs_inst_idx ps))) /\
              MAP (\(ai,ds,ei,qi,zi). ai) cuts =
                REVERSE (GENLIST (\i. DROP i a) (SUC (LENGTH a))) /\
              LENGTH cuts = LENGTH levels /\
              (!i ai ds ei qi zi.
                i < LENGTH cuts /\ EL i cuts = (ai,ds,ei,qi,zi) ==>
                ?sfi tfi inci enti orderi resi nresti bbi bti psi xsi ysi rhoi
                  ini hi bei counti fronti closedi resti later.
                  FLOOKUP acts ai = SOME (sfi,tfi,inci,enti,orderi,resi,nresti) /\
                  FLOOKUP blocks (ai,ei) =
                    SOME (bbi,bti,psi,xsi,ysi,rhoi,ini,hi,bei,counti,fronti,closedi,resti) /\
                  orderi = ds ++ ei::later /\
                  (if SUC i = LENGTH cuts then
                    ai = a /\ ei = e /\ qi = q /\ zi = z
                  else
                    ?cid h b0 done_at_call child_entry ret.
                      EL (SUC i) (MAP (\(aj,djs,ej,qj,zj). aj) cuts) = (ei,cid)::ai /\
                      FLOOKUP calls (ai,ei,cid) =
                        SOME (qi,h,b0,done_at_call,child_entry,ret) /\
                      qi < LENGTH xsi /\ (EL qi xsi).inst_id = cid /\
                      zi = DROP (phi_prefix_length bbi.bb_instructions) psi ++ TAKE qi xsi /\
                      EVERY (\x. ~is_terminator x.inst_opcode) (TAKE qi xsi) /\
                      (!r. r < qi /\ (EL r xsi).inst_opcode = INVOKE ==>
                        MEM r done_at_call)) /\
                  EL i levels =
                    (sfi,
                     MAP (\f.
                       (FST (THE (FLOOKUP blocks (ai,f))),f,
                        DROP (phi_prefix_length
                          (FST (THE (FLOOKUP blocks (ai,f)))).bb_instructions)
                          (FST (THE (FLOOKUP blocks (ai,f)))).bb_instructions)) ds ++
                       [(bbi,ei,zi)],
                     if SUC i = LENGTH cuts then NONE else SOME (EL qi xsi))) /\
              Mcut = FLAT (MAP (\(ai,ds,ei,qi,zi).
                FLAT (MAP (\f. FLAT (THE (FLOOKUP ms_tab (ai,f)))) ds) ++
                FLAT (TAKE qi (THE (FLOOKUP ms_tab (ai,ei))))) cuts) /\
              Ecut = FLAT (MAP (\(ai,ds,ei,qi,zi).
                FLAT (MAP (\f. FLAT (THE (FLOOKUP es_tab (ai,f)))) ds) ++
                FLAT (TAKE qi (THE (FLOOKUP es_tab (ai,ei))))) cuts) /\
              Kcut = FLAT (MAP (\(ai,ds,ei,qi,zi).
                FLAT (MAP (\f. FLAT (THE (FLOOKUP ks_tab (ai,f)))) ds) ++
                FLAT (TAKE qi (THE (FLOOKUP ks_tab (ai,ei))))) cuts) /\
              raw_slots = Mcut ++ mr /\ sites = Ecut ++ er /\ (FLAT (MAP (\e. FLAT (THE (FLOOKUP ks_tab
                ([],e)))) (FST (SND (SND (SND (SND (THE (FLOOKUP acts []))))))))) = Kcut ++ kr /\
              LENGTH Mcut = LENGTH Ecut /\ LENGTH Mcut = LENGTH Kcut /\
              (!F gs tail.
                N <= F /\
                LIST_REL (\slot w. slot = NONE \/ slot = SOME w) Mcut gs ==>
                (?extra. Ecut = FST (rooted_eval F (stage n) levels
                  (root_entry with vs_gas_readings := gs ++ tail)) ++ extra) /\
                (case SND (rooted_eval F (stage n) levels (root_entry with vs_gas_readings := gs ++ tail)) of
                  OK u =>
                    FST (rooted_eval F (stage n) levels
                      (root_entry with vs_gas_readings := gs ++ tail)) = Ecut /\
                    u.vs_gas_readings = tail /\
                    (?before after.
                      dftGasFromListTraceDefs$trace_blocks [] 0 F (stage n) root_sf
                        (root_entry with vs_gas_readings := gs ++ tail) =
                        before ++ [((a,e,(EL (LENGTH z)
                          (DROP (phi_prefix_length bb.bb_instructions)
                            bb.bb_instructions)).inst_id),sf,
                          EL (LENGTH z) (DROP (phi_prefix_length bb.bb_instructions)
                            bb.bb_instructions),u)] ++ after /\
                      dftGasFromListTraceDefs$trace_gas before = ZIP (Kcut,gs)) /\
                    (!tail'. rooted_eval F (stage n) levels
                      (root_entry with vs_gas_readings := gs ++ tail') =
                        (Ecut,OK (u with vs_gas_readings := tail'))) /\
                    (body_entry = NONE ==>
                      u with vs_gas_readings := visit_state.vs_gas_readings = visit_state) /\
                    (a = p /\ e = d /\ IS_SOME body_entry /\
                     inv_memory_observation inst.inst_opcode /\ EL q xs = inst ==>
                      (!op. MEM op inst.inst_operands ==>
                        eval_operand op u = eval_operand op visit_state) /\
                      u.vs_initial_fmp = visit_state.vs_initial_fmp)
                | stopped =>
                    run_blocks F (stage n) root_sf
                      (root_entry with vs_gas_readings := gs ++ tail) = stopped /\
                    gas_events_blocks F (stage n) root_sf
                      (root_entry with vs_gas_readings := gs ++ tail) =
                        FST (rooted_eval F (stage n) levels
                          (root_entry with vs_gas_readings := gs ++ tail)))) /\
              (!F gs tail cut u.
                N <= F /\ LIST_REL (\slot w. slot = NONE \/ slot = SOME w) Mcut gs /\
                LENGTH Mcut < cut /\
                mem_inv (\ctx src_fn src_inst src_state.
                  gas_cut cut (root_entry with vs_gas_readings := gs ++ tail) src_state ==>
                    static_mem_ok cpl.cp_max_static_eom ctx src_fn src_inst src_state)
                  (stage n) (root_entry with vs_gas_readings := gs ++ tail) /\
                rooted_eval F (stage n) levels (root_entry with vs_gas_readings := gs ++ tail) =
                  (Ecut,OK u) ==>
                static_mem_ok cpl.cp_max_static_eom (stage n) sf src_inst u /\
                ~in_revert_forward sf u /\
                (inv_memory_observation src_inst.inst_opcode ==>
                  (!op. MEM op src_inst.inst_operands ==> eval_operand op u = eval_operand op visit_state) /\
                  u.vs_initial_fmp = visit_state.vs_initial_fmp)))) /\
    ((?r r8. step_inst (N-d) (stage (n + 1)) inst8 s8 = r /\
        r8 = (case r of OK u => Halt u | other => other) /\
        ((?u. r = OK u /\ u.vs_halted) \/ (?u. r = Halt u) \/
         (?ex u. r = Abort ex u)) /\
        inst8.inst_opcode <> INVOKE /\
        run_blocks N (stage (n + 1)) root_tf root_entry = r8 /\
        (!F gs tail. N <= F /\ LIST_REL (\slot w. slot = NONE \/ slot = SOME w)
            raw_slots gs ==>
          ?extra. sites = gas_events_blocks F (stage n) root_sf
            (root_entry with vs_gas_readings := gs ++ tail) ++ extra) /\
        inst9.inst_opcode <> INVOKE /\
        ((?u. step_inst 0 (stage (n + 2)) inst9 s9 = Halt u) \/ (?ex u. step_inst 0 (stage (n + 2)) inst9 s9 = Abort ex u)) /\
        ~in_revert_forward fn9 s9 /\ visit_memory_guard cpl inst9 s9 /\
        focus_s7_symbolic_guard_own_at shape lo cpl fn9 inst9 s9) \/
      in_revert_forward fn9 s9 \/
      (inst9.inst_opcode <> INVOKE /\ ~visit_memory_guard cpl inst9 s9) \/
      ~focus_s7_symbolic_guard_own_at shape lo cpl fn9 inst9 s9 \/
      (inst8.inst_opcode = GAS /\ inst9.inst_opcode = GAS /\ s8.vs_gas_readings = []) \/
      (inst9.inst_opcode = INVOKE /\
       ~(?callee_name ops callee args ent.
          decode_invoke inst9 = SOME (callee_name,ops) /\
          lookup_function callee_name (stage (n + 2)).ctx_functions = SOME callee /\
          eval_operands ops s9 = SOME args /\ setup_callee callee args s9 = SOME ent)) \/
      (inst9.inst_opcode <> INVOKE /\ ?err. step_inst 0 (stage (n + 2)) inst9 s9 = Error err)) /\
    (!g raw tail.
      fill g = raw ++ tail /\ tail <> [] /\
      LIST_REL (\slot w. slot = NONE \/ slot = SOME w) raw_slots raw ==>
      ?rest. MAP project sites = marks g ++ rest)) /\
    slots = MAP (ALOOKUP (obs ++ resv))
      (FLAT (MAP (\e. FLAT (THE (FLOOKUP ks_tab ([],e))))
        (FST (SND (SND (SND (SND (THE (FLOOKUP acts []))))))))) /\
    LENGTH slots = LENGTH sites /\
    PERM (MAP THE (FILTER IS_SOME slots) ++ runused) (gas_readings es0) /\
    (!raw. LIST_REL (\slot w. slot = NONE \/ slot = SOME w) slots raw ==>
      LIST_REL (\slot w. slot = NONE \/ slot = SOME w) raw_slots raw /\
      !gas_bb os.
        inv_memory_observation inst8.inst_opcode /\ ~in_revert_forward fn8 s8 /\
        lookup_block s8.vs_current_bb fn8.fn_blocks = SOME gas_bb ==>
        gas_ahead_agree
          (\key. case ALOOKUP (obs ++ ZIP
             (FLAT (MAP (\e. FLAT (THE (FLOOKUP ks_tab ([],e))))
               (FST (SND (SND (SND (SND (THE (FLOOKUP acts [])))))))),raw)) key of
             NONE => 0w | SOME w => w) p d fn8
          (s8 with <|vs_gas_readings := s8.vs_gas_readings ++
             gas_pad
               (\key. case ALOOKUP (obs ++ ZIP
                  (FLAT (MAP (\e. FLAT (THE (FLOOKUP ks_tab ([],e))))
                    (FST (SND (SND (SND (SND (THE (FLOOKUP acts [])))))))),raw)) key of
                  NONE => 0w | SOME w => w) p d gas_bb s8;
             vs_outcomes := os|>))
Proof
  cheat
QED
