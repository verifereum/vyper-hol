Theory createT1GuardTexts
Ancestors
  focusExitCorrect gasFocusWalkInventoryReplay
  requestCutAbortObservation[qualified] requestCutRetainedCodeEnd[qualified]
  gasFocusJointProgress gasFocusOptLabelFlow
  requestCutStoppedAssert requestCutHistoricalRecording
  requestCutFrontierCases requestCutFrontierGuards requestCutFrontierObservation
  frameRawProjection stepWriteFootprintBase jointRequestCut stateFrame jointTraceMemory
  requestCutEntryFacts requestCutReplayJoin requestCutClippedPipeline requestCutStageFacts
  requestCutPacketOracle requestCutPacketFrontierKeys requestCutRootOracle
  requestCutPacketNativeVisit requestCutRecordingFrontier requestCutRetainedRow
  e2eRequestCutDefs


(* T1 (focus_stopped_filling_replay_for) final text in the stop-guard form.
   t1_final (createCodeEndInsideTextsScript.sml at 84f106e4f1, copied here
   byte for byte from its pieces) carries the stored stop premise;
   t1_final_guard is t1_final with that premise in the form the stop-guard
   round restated it (focus_stopped_filling_replay_for_text,
   focusStopGuardTextsScript.sml, copied byte for byte below).
   visit_memory_guard is contextCodegenRel's (route branch base).  The four
   focus exit and driver theories are not ancestors: on this base their
   exit proofs do not build (the walk exit lost its memory line), so their
   statements enter below as byte copies. *)

fun print_text label t =
  if type_of t <> bool then raise Fail ("not a proposition: " ^ label)
  else if not (null (free_vars t)) then raise Fail ("free variables in " ^ label)
  else print ("TEXT " ^ label ^ "\n" ^ term_to_string t ^ "\nEND TEXT\n");

fun close_tm t = list_mk_forall (free_vars t, t);
fun body t = snd (strip_forall t);

(* The stored statement's two antiquotes, bound as its own script binds
   them (gasFocusWalkInventoryReplayScript.sml:6856-6870 at fe4876e892). *)
val replay_frame_gas =
  List.nth (strip_conj (lhand (concl gasFocusJointProgressTheory.focus_joint_progress_for)), 1);

val replay_frame_projection = ``
  !stk PG G tn fn inst s oms om hs h ast (ss:sym_state).
    (fin = K SOME ==> normal_frame_plan rpolicy out.po_unit cpl prog
      (vs0 with <|vs_call_entry_fmp := n2w cpl.cp_initial_fmp;
                  vs_return_pc_token := 0w; vs_inst_idx := 0|>) es0
      (JointConfig stk PG G tn fn inst s oms om hs h) ast) /\
    (fin = asm_opt_finalizer ==> frame
      (JointConfig stk PG G tn fn inst s oms om hs h) ast ss) ==>
    ?ra rest mem0.
      active_frame_plan_reloc asm_lo rpolicy out.po_unit cpl prog fn s ast ra rest mem0 \/
      ?entry pc_ret. fnFramePrefixEntry$entry_frame_plan_reloc asm_lo
        rpolicy out.po_unit cpl prog fn entry s ast ra pc_ret rest mem0``;

val t1_pad_new = close_tm ``
  o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
  o1_source_unit_ok unit /\ unit_entry_no_params unit /\
  unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\
  o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\
  code_layout_valid vs0 /\
  unit_shape_ok out.po_unit /\
  generate_context_plan out.po_unit.cu_context = SOME cpl /\
  codegen_assembly rpolicy out.po_unit = SOME prog /\
  fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
  ((guarded \/ fin = asm_opt_finalizer) ==>
     (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
                ~MEM (Label "code_end") inst.inst_operands) /\
     LENGTH vs0.vs_data_section < dimword (:256) DIV 2) /\
  (fin = asm_opt_finalizer ==>
     EVERY (\ds. EVERY (\di. case di of DataBytes _ => T | DataLabel _ => F)
                       ds.ds_items) unit.cu_data_segment /\
     ((?fn inst. MEM fn unit.cu_context.ctx_functions /\
                 MEM inst (fn_insts fn) /\
                 MEM (Label "runtime_begin") inst.inst_operands) ==>
      EXISTS (\ds. ds.ds_label = "runtime_begin") unit.cu_data_segment)) /\
  (vs0.vs_call_ctx.cc_static ==>
     !fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
               ~MEM (Label "runtime_begin") inst.inst_operands) /\
  vs0.vs_initial_fmp = n2w cpl.cp_initial_fmp /\
  code_labels_agree prog asm_lo /\
  (!l. FLOOKUP vs0.vs_labels l = OPTION_MAP n2w (FLOOKUP asm_lo l)) /\
  (!l. MEM (AsmDataHeader l) prog ==> IS_SOME (FLOOKUP asm_lo l)) /\
  ^replay_frame_gas /\ ^replay_frame_projection /\
  unit.cu_context.ctx_entry = SOME nm /\
  lookup_function nm unit.cu_context.ctx_functions = SOME entryfn /\
  fn_entry_label entryfn = SOME lbl /\
  fmp_variant_room (SOME fmp) out.po_unit.cu_context vs0 /\ w2n fmp < 2 ** 254 /\
  unit_alloca_budget unit.cu_context +
    32 * ctx_dload_count unit.cu_context <= w2n fmp /\
  (!gs. ?D f extra.
    dead_wf D /\
    ((guarded \/ fin = asm_opt_finalizer) ==>
       !fn inst s.
         raw_reachable (vs0 with <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp|>)
           unit.cu_context fn inst s /\
         gas_cut (MIN (LENGTH (markf gs)) (LENGTH gs))
           (vs0 with <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp|>) s ==>
         inst_dload_in_section inst s) /\
    o1_safe_upto D lo (MIN (LENGTH (markf gs)) (LENGTH gs))
      unit.cu_context (vs0 with <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
    MAP project
      (gas_events_blocks f unit.cu_context entryfn
        (vs0 with <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp;
                    vs_prev_bb := NONE;
                    vs_current_bb := lbl; vs_inst_idx := 0|>)) =
      markf gs ++ extra) /\
  run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit
    (init_ir_supply unit) = SOME (pre,t) /\
  pre.cu_context.ctx_entry = SOME nm /\
  run_callee_first rpolicy o1_fn_passes
    (fcg_postorder (fcg_analyze pre.cu_context) nm)
    (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)) t =
    SOME (out.po_unit,t') /\
  stage 0 = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
  stage 9 = out.po_unit.cu_context /\
  (!k. k < 9 ==> ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k)
    (stage k) (stage (SUC k))) /\
  (!k. k <= 9 ==> o1_ctx_shape (stage k) /\
    EVERY (o1_fn_row k) (stage k).ctx_functions) /\
  (0 < N /\
  root_entry = vs0 with <|vs_prev_bb := NONE; vs_current_bb := lbl7; vs_inst_idx := 0|> /\
  (stage 7).ctx_entry = SOME nm /\ (stage 8).ctx_entry = SOME nm /\
  lookup_function nm (stage 7).ctx_functions = SOME root_sf /\
  lookup_function nm (stage 8).ctx_functions = SOME root_tf /\
  fn_entry_label root_sf = SOME lbl7 /\ fn_entry_label root_tf = SOME lbl7 /\
  joint_initial vs0 (stage 8) q80 /\ joint_initial vs0 (stage 9) q90 /\
  joint_trace vs0 (stage 8) q80 evs8 qs8 (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 hist8) /\
  joint_trace vs0 (stage 9) q90 evs9 qs9 (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) /\
  cfg_norm_joint_cursors (stage 8) (stage 9) (schedules,current,saved) (JointConfig stk8 PG8 G8 tn8 fn8
    inst8 s8 oms8 om8 hs8 hist8) (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) /\
  asm_steps (asm_lo) (build_offset_to_pc prog)
    prog asm_fuel (entry_asm_state vs0 es0) = AsmOK ast /\
  (fin = K SOME ==> normal_frame_plan rpolicy out.po_unit cpl prog (vs0 with
    <|vs_call_entry_fmp := n2w cpl.cp_initial_fmp; vs_return_pc_token := 0w;
    vs_inst_idx := 0|>) es0 (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) ast) /\
  (fin = asm_opt_finalizer ==>
    symbolic asm_fuel (sym_init (entry_asm_state vs0 es0)) = SymOK ss /\
    frame
      (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) ast ss) /\
  dft_focus_packet_rel N (stage 7) (stage 8) root_sf root_tf root_entry (j,obs)
    acts blocks calls ms_tab es_tab ks_tab rooted_eval p d (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8
      om8 hs8 hist8) raw_slots sites unused /\
  j = LENGTH evs8 /\ LENGTH evs8 <= LENGTH evs9 /\ LENGTH (TAKE j (dftGasFromListTraceDefs$trace_blocks []
    0 N (stage 8) root_tf root_entry)) = j /\
  j < LENGTH (dftGasFromListTraceDefs$trace_blocks [] 0 N (stage 8) root_tf root_entry) /\ obs =
    dftGasFromListTraceDefs$trace_gas (TAKE j (dftGasFromListTraceDefs$trace_blocks [] 0 N (stage 8)
    root_tf root_entry)) /\
  EL j (dftGasFromListTraceDefs$trace_blocks [] 0 N (stage 8) root_tf root_entry) =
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
      cfg_norm_joint_cursors (stage 8) (stage 9) (old_cursors k) (EL (align k) (q80::qs8)) (EL k
        (q90::qs9)) /\
      asm_steps (asm_lo) (build_offset_to_pc prog)
        prog (EL k costs) (EL k ((entry_asm_state vs0 es0)::old_asm)) =
          AsmOK (EL (SUC k) ((entry_asm_state vs0 es0)::old_asm)) /\
      (fin = asm_opt_finalizer ==>
        symbolic (EL k costs) (EL k (sym_init (entry_asm_state vs0
          es0)::old_sym)) =
          SymOK (EL (SUC k) (sym_init (entry_asm_state vs0 es0)::old_sym))) /\
      (case ((EL (align k) (q80::qs8)),(EL k (q90::qs9))) of
        (JointConfig frames8 p8 g8 t8 f8 i8 u8 o8 m8 sh8 oh8,
         JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) =>
          (~in_revert_forward fn9 s9 /\
  (inst9.inst_opcode <> INVOKE /\ ~is_terminator inst9.inst_opcode ==>
    source_memory_reads_disjoint cpl inst9 s9 /\
    context_source_memory_writes_disjoint cpl inst9 s9) /\
  ((guarded \/ fin = asm_opt_finalizer) ==>
    !dst x sz src off.
      inst9.inst_opcode = CODECOPY /\ inst9.inst_operands = [dst; Var x; sz] /\
      code_end_var fn9 x /\ eval_operand (Var x) s9 = SOME src /\
      FLOOKUP (asm_lo) "code_end" = SOME off ==>
      w2n (src - n2w off) < dimword (:256) DIV 2)) /\ (active_inst fn9 inst9 s9 /\
  (inst9.inst_opcode = INVOKE ==>
    ?nm' ops callee args ent.
      decode_invoke inst9 = SOME (nm',ops) /\
      lookup_function nm' (stage 9).ctx_functions = SOME callee /\
      eval_operands ops s9 = SOME args /\ setup_callee callee args s9 = SOME ent) /\
  (inst9.inst_opcode <> INVOKE ==>
    (?u. step_inst 0 (stage 9) inst9 s9 = OK u /\ ~u.vs_halted) \/
    (stk9 <> [] /\ ?ir u. step_inst 0 (stage 9) inst9 s9 = IntRet ir u))) /\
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
          (?extra. Ecut = FST (rooted_eval F (stage 7) levels
            (root_entry with vs_gas_readings := gs ++ tail)) ++ extra) /\
          (case SND (rooted_eval F (stage 7) levels (root_entry with vs_gas_readings := gs ++ tail)) of
            OK u =>
              FST (rooted_eval F (stage 7) levels
                (root_entry with vs_gas_readings := gs ++ tail)) = Ecut /\
              u.vs_gas_readings = tail /\
              (?before after.
                dftGasFromListTraceDefs$trace_blocks [] 0 F (stage 7) root_sf
                  (root_entry with vs_gas_readings := gs ++ tail) =
                  before ++ [((p,d,(EL (LENGTH z)
                    (DROP (phi_prefix_length bb.bb_instructions)
                      bb.bb_instructions)).inst_id),sf,
                    EL (LENGTH z) (DROP (phi_prefix_length bb.bb_instructions)
                      bb.bb_instructions),u)] ++ after /\
                dftGasFromListTraceDefs$trace_gas before = ZIP (Kcut,gs)) /\
              (!tail'. rooted_eval F (stage 7) levels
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
              run_blocks F (stage 7) root_sf
                (root_entry with vs_gas_readings := gs ++ tail) = stopped /\
              gas_events_blocks F (stage 7) root_sf
                (root_entry with vs_gas_readings := gs ++ tail) =
                  FST (rooted_eval F (stage 7) levels
                    (root_entry with vs_gas_readings := gs ++ tail)))) /\
        (!F gs tail n u.
          N <= F /\ LIST_REL (\slot w. slot = NONE \/ slot = SOME w) Mcut gs /\
          LENGTH Mcut < n /\
          mem_inv (\ctx src_fn src_inst src_state.
            gas_cut n (root_entry with vs_gas_readings := gs ++ tail) src_state ==>
              static_mem_ok cpl.cp_max_static_eom ctx src_fn src_inst src_state)
            (stage 7) (root_entry with vs_gas_readings := gs ++ tail) /\
          rooted_eval F (stage 7) levels (root_entry with vs_gas_readings := gs ++ tail) =
            (Ecut,OK u) ==>
          static_mem_ok cpl.cp_max_static_eom (stage 7) sf src_inst u /\
          (~in_revert_forward fn8 s8 ==> ~in_revert_forward sf u) /\
          (inv_memory_observation src_inst.inst_opcode ==>
            (!op. MEM op src_inst.inst_operands ==> eval_operand op u = eval_operand op s8) /\
            u.vs_initial_fmp = s8.vs_initial_fmp))) /\
  (!h. h < j ==>
    ?a e tf inst visit_state stk PG G tn oms om hs hist.
      EL h (TAKE j (dftGasFromListTraceDefs$trace_blocks [] 0 N (stage 8) root_tf root_entry)) =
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
              (?extra. Ecut = FST (rooted_eval F (stage 7) levels
                (root_entry with vs_gas_readings := gs ++ tail)) ++ extra) /\
              (case SND (rooted_eval F (stage 7) levels (root_entry with vs_gas_readings := gs ++ tail)) of
                OK u =>
                  FST (rooted_eval F (stage 7) levels
                    (root_entry with vs_gas_readings := gs ++ tail)) = Ecut /\
                  u.vs_gas_readings = tail /\
                  (?before after.
                    dftGasFromListTraceDefs$trace_blocks [] 0 F (stage 7) root_sf
                      (root_entry with vs_gas_readings := gs ++ tail) =
                      before ++ [((a,e,(EL (LENGTH z)
                        (DROP (phi_prefix_length bb.bb_instructions)
                          bb.bb_instructions)).inst_id),sf,
                        EL (LENGTH z) (DROP (phi_prefix_length bb.bb_instructions)
                          bb.bb_instructions),u)] ++ after /\
                    dftGasFromListTraceDefs$trace_gas before = ZIP (Kcut,gs)) /\
                  (!tail'. rooted_eval F (stage 7) levels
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
                  run_blocks F (stage 7) root_sf
                    (root_entry with vs_gas_readings := gs ++ tail) = stopped /\
                  gas_events_blocks F (stage 7) root_sf
                    (root_entry with vs_gas_readings := gs ++ tail) =
                      FST (rooted_eval F (stage 7) levels
                        (root_entry with vs_gas_readings := gs ++ tail)))) /\
            (!F gs tail n u.
              N <= F /\ LIST_REL (\slot w. slot = NONE \/ slot = SOME w) Mcut gs /\
              LENGTH Mcut < n /\
              mem_inv (\ctx src_fn src_inst src_state.
                gas_cut n (root_entry with vs_gas_readings := gs ++ tail) src_state ==>
                  static_mem_ok cpl.cp_max_static_eom ctx src_fn src_inst src_state)
                (stage 7) (root_entry with vs_gas_readings := gs ++ tail) /\
              rooted_eval F (stage 7) levels (root_entry with vs_gas_readings := gs ++ tail) =
                (Ecut,OK u) ==>
              static_mem_ok cpl.cp_max_static_eom (stage 7) sf src_inst u /\
              ~in_revert_forward sf u /\
              (inv_memory_observation src_inst.inst_opcode ==>
                (!op. MEM op src_inst.inst_operands ==> eval_operand op u = eval_operand op visit_state) /\
                u.vs_initial_fmp = visit_state.vs_initial_fmp)))) /\
  ((?r r8. step_inst (N-d) (stage 8) inst8 s8 = r /\
      r8 = (case r of OK u => Halt u | other => other) /\
      ((?u. r = OK u /\ u.vs_halted) \/ (?u. r = Halt u) \/
       (?ex u. r = Abort ex u)) /\
      inst8.inst_opcode <> INVOKE /\
      run_blocks N (stage 8) root_tf root_entry = r8 /\
      (!F gs tail. N <= F /\ LIST_REL (\slot w. slot = NONE \/ slot = SOME w)
          raw_slots gs ==>
        ?extra. sites = gas_events_blocks F (stage 7) root_sf
          (root_entry with vs_gas_readings := gs ++ tail) ++ extra)) \/
    in_revert_forward fn9 s9 \/
    (inst9.inst_opcode <> INVOKE /\ ~is_terminator inst9.inst_opcode /\
     (~source_memory_reads_disjoint cpl inst9 s9 \/
      ~context_source_memory_writes_disjoint cpl inst9 s9)) \/
    ((guarded \/ fin = asm_opt_finalizer) /\
      ?dst x sz src off. inst9.inst_opcode = CODECOPY /\
        inst9.inst_operands = [dst; Var x; sz] /\ code_end_var fn9 x /\
        eval_operand (Var x) s9 = SOME src /\
        FLOOKUP (asm_lo) "code_end" = SOME off /\
        ~(w2n (src - n2w off) < dimword (:256) DIV 2)) \/
    (inst8.inst_opcode = GAS /\ inst9.inst_opcode = GAS /\ s8.vs_gas_readings = []) \/
    (inst9.inst_opcode = INVOKE /\
     ~(?callee_name ops callee args ent.
        decode_invoke inst9 = SOME (callee_name,ops) /\
        lookup_function callee_name (stage 9).ctx_functions = SOME callee /\
        eval_operands ops s9 = SOME args /\ setup_callee callee args s9 = SOME ent)) \/
    (inst9.inst_opcode <> INVOKE /\ ?err. step_inst 0 (stage 9) inst9 s9 = Error err)) /\
  (!raw.
    LIST_REL (\slot w. slot = NONE \/ slot = SOME w) raw_slots raw ==>
    ?rest. MAP project sites = markf (raw ++ [0w]) ++ rest)) /\
  LIST_REL (\slot w. slot = NONE \/ slot = SOME w) raw_slots raw /\
  (?fr. terminates (run_context fr unit.cu_context
     (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>))) /\
  dead_wf D /\
  o1_pre_walk_inv D unit.cu_context
    (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
  ((guarded \/ fin = asm_opt_finalizer) ==>
     mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
               s.vs_code = vs0.vs_code /\ s.vs_data_section = vs0.vs_data_section)
       unit.cu_context (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>)) ==>
  (?orc.
    (!fuel. gas_res_rel (run_context fuel (stage 7)
      (vs0 with vs_gas_readings := raw ++ [0w]))
      (ev_context orc fuel (stage 7) vs0)) /\
    (!fuel. gas_res_rel (run_context fuel (stage 8) vs0)
      (ev_context orc fuel (stage 8) vs0)) /\
    (!p d fn inst s. ev_reachable orc vs0 (stage 7) p d fn inst s ==>
      ?ws. raw_reachable (vs0 with vs_gas_readings := raw ++ [0w])
           (stage 7) fn inst (s with vs_gas_readings := ws)) /\
    (!fn inst s. raw_reachable vs0 (stage 8) fn inst s ==>
      ?p d. ev_reachable orc vs0 (stage 8) p d fn inst
        (s with vs_gas_readings := vs0.vs_gas_readings))) \/
  (vs0.vs_call_ctx.cc_static /\
   ctx_sim D unit.cu_context out.po_unit.cu_context
     (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) vs0 /\
   ctx_abort_rq D unit.cu_context out.po_unit.cu_context
     (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) vs0 /\
   (fin = asm_opt_finalizer ==>
      code_end_offset_ok
        (\ctx fn inst s. raw_reachable vs0 ctx fn inst s /\
          ~in_static_abort_prefix fn s) out.po_unit.cu_context) /\
   (?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
     mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
               lowered_mem_ok eom (w2n s.vs_initial_fmp) ctx fn inst s)
       out.po_unit.cu_context vs0) /\
   (!fuel. terminates (run_context fuel unit.cu_context
             (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>)) ==>
           ?u. run_context fuel unit.cu_context
                 (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) =
               Abort ExHalt_abort u)) \/
  (~vs0.vs_call_ctx.cc_static /\
   (?eom q0 evs qs qlast j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0.
     max_live_eom out.po_unit.cu_context = SOME eom /\
     joint_trace vs0 out.po_unit.cu_context q0 evs qs qlast /\ j0 <= LENGTH evs /\
     EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
     (!i stk PG G tn fn inst s oms om hs h.
        i < j0 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
        lowered_mem_fact eom out.po_unit.cu_context fn inst s /\ inst_create_size_ok inst s) /\
     ~lowered_mem_fact eom out.po_unit.cu_context fn0 inst0 s0 /\
     (?pad. create_halt_exempt
       (\fn' i u. lowered_mem_fact eom out.po_unit.cu_context fn' i u /\
            ((?pre supply entry stage gs f j u.
                run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit
                  (init_ir_supply unit) = SOME (pre,supply) /\ pre.cu_context.ctx_entry = SOME entry /\
                stage 0 = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
                (!k. k < LENGTH o1_fn_passes ==>
                  ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k) (stage k) (stage (SUC k))) /\
                (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
                (!k. k <= LENGTH o1_fn_passes ==> EVERY (o1_fn_row k) (stage k).ctx_functions) /\
                stage (LENGTH o1_fn_passes) = out.po_unit.cu_context /\
                raw_reachable (vs0 with vs_gas_readings := gs) (stage 7) f j u /\
                MEM j.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok j u) \/
             inst_create_size_ok i u))
       fn0 (s0 with vs_gas_readings := s0.vs_gas_readings ++ pad))) /\
   (!fuel. terminates (run_context fuel unit.cu_context
             (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>)) ==>
           ?u. run_context fuel unit.cu_context
                 (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) =
               Abort ExHalt_abort u))
``;

val (t1_vars, t1_pad_body) = strip_forall t1_pad_new;
val (t1_pad_hyps, t1_pad_concl) = dest_imp t1_pad_body;
val t1_gas_agree = Parse.parse_in_context t1_vars `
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
         vs_outcomes := os|>)`;
val () = if all (fn v => exists (aconv v) t1_vars) (free_vars t1_gas_agree)
         then print "T1 GAS AGREEMENT: EVERY FREE VARIABLE IS ONE OF T1'S\n"
         else raise Fail "gas agreement has a variable T1 does not";
(* Appended at the end of the hypothesis conjunction's right spine, the
   way "/\ H" after the last hypothesis parses; nothing else is renested. *)
fun add_last h = if is_conj h then mk_conj (fst (dest_conj h), add_last (snd (dest_conj h)))
                 else mk_conj (h, t1_gas_agree);
fun drop_last h =
  let val (a, b) = dest_conj h
  in if aconv b t1_gas_agree then a else mk_conj (a, drop_last b) end;
val t1_final = list_mk_forall (t1_vars, mk_imp (add_last t1_pad_hyps, t1_pad_concl));
val () =
  let val (h, c) = dest_imp (snd (strip_forall t1_final))
  in if aconv (drop_last h) t1_pad_hyps andalso aconv c t1_pad_concl andalso
        length (strip_conj h) = length (strip_conj t1_pad_hyps) + 1 andalso
        null (free_vars t1_final)
     then print "T1 FINAL: THE ONLY CHANGE FROM t1_pad_new IS ONE HYPOTHESIS CONJUNCT, THE PADDED GAS AGREEMENT, LAST\n"
     else raise Fail "t1_final change not as read"
  end;
val () = print_text "focus_stopped_filling_replay_for, final (t1_final)" t1_final;

val t1_final_guard = close_tm ``
  o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
  o1_source_unit_ok unit /\ unit_entry_no_params unit /\
  unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\
  o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\
  code_layout_valid vs0 /\
  unit_shape_ok out.po_unit /\
  generate_context_plan out.po_unit.cu_context = SOME cpl /\
  codegen_assembly rpolicy out.po_unit = SOME prog /\
  fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
  ((guarded \/ fin = asm_opt_finalizer) ==>
     (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
                ~MEM (Label "code_end") inst.inst_operands) /\
     LENGTH vs0.vs_data_section < dimword (:256) DIV 2) /\
  (fin = asm_opt_finalizer ==>
     EVERY (\ds. EVERY (\di. case di of DataBytes _ => T | DataLabel _ => F)
                       ds.ds_items) unit.cu_data_segment /\
     ((?fn inst. MEM fn unit.cu_context.ctx_functions /\
                 MEM inst (fn_insts fn) /\
                 MEM (Label "runtime_begin") inst.inst_operands) ==>
      EXISTS (\ds. ds.ds_label = "runtime_begin") unit.cu_data_segment)) /\
  (vs0.vs_call_ctx.cc_static ==>
     !fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
               ~MEM (Label "runtime_begin") inst.inst_operands) /\
  vs0.vs_initial_fmp = n2w cpl.cp_initial_fmp /\
  code_labels_agree prog asm_lo /\
  (!l. FLOOKUP vs0.vs_labels l = OPTION_MAP n2w (FLOOKUP asm_lo l)) /\
  (!l. MEM (AsmDataHeader l) prog ==> IS_SOME (FLOOKUP asm_lo l)) /\
  ^replay_frame_gas /\ ^replay_frame_projection /\
  unit.cu_context.ctx_entry = SOME nm /\
  lookup_function nm unit.cu_context.ctx_functions = SOME entryfn /\
  fn_entry_label entryfn = SOME lbl /\
  fmp_variant_room (SOME fmp) out.po_unit.cu_context vs0 /\ w2n fmp < 2 ** 254 /\
  unit_alloca_budget unit.cu_context +
    32 * ctx_dload_count unit.cu_context <= w2n fmp /\
  (!gs. ?D f extra.
    dead_wf D /\
    ((guarded \/ fin = asm_opt_finalizer) ==>
       !fn inst s.
         raw_reachable (vs0 with <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp|>)
           unit.cu_context fn inst s /\
         gas_cut (MIN (LENGTH (markf gs)) (LENGTH gs))
           (vs0 with <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp|>) s ==>
         inst_dload_in_section inst s) /\
    o1_safe_upto D lo (MIN (LENGTH (markf gs)) (LENGTH gs))
      unit.cu_context (vs0 with <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
    MAP project
      (gas_events_blocks f unit.cu_context entryfn
        (vs0 with <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp;
                    vs_prev_bb := NONE;
                    vs_current_bb := lbl; vs_inst_idx := 0|>)) =
      markf gs ++ extra) /\
  run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit
    (init_ir_supply unit) = SOME (pre,t) /\
  pre.cu_context.ctx_entry = SOME nm /\
  run_callee_first rpolicy o1_fn_passes
    (fcg_postorder (fcg_analyze pre.cu_context) nm)
    (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)) t =
    SOME (out.po_unit,t') /\
  stage 0 = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
  stage 9 = out.po_unit.cu_context /\
  (!k. k < 9 ==> ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k)
    (stage k) (stage (SUC k))) /\
  (!k. k <= 9 ==> o1_ctx_shape (stage k) /\
    EVERY (o1_fn_row k) (stage k).ctx_functions) /\
  (0 < N /\
  root_entry = vs0 with <|vs_prev_bb := NONE; vs_current_bb := lbl7; vs_inst_idx := 0|> /\
  (stage 7).ctx_entry = SOME nm /\ (stage 8).ctx_entry = SOME nm /\
  lookup_function nm (stage 7).ctx_functions = SOME root_sf /\
  lookup_function nm (stage 8).ctx_functions = SOME root_tf /\
  fn_entry_label root_sf = SOME lbl7 /\ fn_entry_label root_tf = SOME lbl7 /\
  joint_initial vs0 (stage 8) q80 /\ joint_initial vs0 (stage 9) q90 /\
  joint_trace vs0 (stage 8) q80 evs8 qs8 (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 hist8) /\
  joint_trace vs0 (stage 9) q90 evs9 qs9 (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) /\
  cfg_norm_joint_cursors (stage 8) (stage 9) (schedules,current,saved) (JointConfig stk8 PG8 G8 tn8 fn8
    inst8 s8 oms8 om8 hs8 hist8) (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) /\
  asm_steps (asm_lo) (build_offset_to_pc prog)
    prog asm_fuel (entry_asm_state vs0 es0) = AsmOK ast /\
  (fin = K SOME ==> normal_frame_plan rpolicy out.po_unit cpl prog (vs0 with
    <|vs_call_entry_fmp := n2w cpl.cp_initial_fmp; vs_return_pc_token := 0w;
    vs_inst_idx := 0|>) es0 (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) ast) /\
  (fin = asm_opt_finalizer ==>
    symbolic asm_fuel (sym_init (entry_asm_state vs0 es0)) = SymOK ss /\
    frame
      (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) ast ss) /\
  dft_focus_packet_rel N (stage 7) (stage 8) root_sf root_tf root_entry (j,obs)
    acts blocks calls ms_tab es_tab ks_tab rooted_eval p d (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8
      om8 hs8 hist8) raw_slots sites unused /\
  j = LENGTH evs8 /\ LENGTH evs8 <= LENGTH evs9 /\ LENGTH (TAKE j (dftGasFromListTraceDefs$trace_blocks []
    0 N (stage 8) root_tf root_entry)) = j /\
  j < LENGTH (dftGasFromListTraceDefs$trace_blocks [] 0 N (stage 8) root_tf root_entry) /\ obs =
    dftGasFromListTraceDefs$trace_gas (TAKE j (dftGasFromListTraceDefs$trace_blocks [] 0 N (stage 8)
    root_tf root_entry)) /\
  EL j (dftGasFromListTraceDefs$trace_blocks [] 0 N (stage 8) root_tf root_entry) =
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
      cfg_norm_joint_cursors (stage 8) (stage 9) (old_cursors k) (EL (align k) (q80::qs8)) (EL k
        (q90::qs9)) /\
      asm_steps (asm_lo) (build_offset_to_pc prog)
        prog (EL k costs) (EL k ((entry_asm_state vs0 es0)::old_asm)) =
          AsmOK (EL (SUC k) ((entry_asm_state vs0 es0)::old_asm)) /\
      (fin = asm_opt_finalizer ==>
        symbolic (EL k costs) (EL k (sym_init (entry_asm_state vs0
          es0)::old_sym)) =
          SymOK (EL (SUC k) (sym_init (entry_asm_state vs0 es0)::old_sym))) /\
      (case ((EL (align k) (q80::qs8)),(EL k (q90::qs9))) of
        (JointConfig frames8 p8 g8 t8 f8 i8 u8 o8 m8 sh8 oh8,
         JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) =>
          (~in_revert_forward fn9 s9 /\
  (inst9.inst_opcode <> INVOKE /\ ~is_terminator inst9.inst_opcode ==>
    source_memory_reads_disjoint cpl inst9 s9 /\
    context_source_memory_writes_disjoint cpl inst9 s9) /\
  ((guarded \/ fin = asm_opt_finalizer) ==>
    !dst x sz src off.
      inst9.inst_opcode = CODECOPY /\ inst9.inst_operands = [dst; Var x; sz] /\
      code_end_var fn9 x /\ eval_operand (Var x) s9 = SOME src /\
      FLOOKUP (asm_lo) "code_end" = SOME off ==>
      w2n (src - n2w off) < dimword (:256) DIV 2)) /\ (active_inst fn9 inst9 s9 /\
  (inst9.inst_opcode = INVOKE ==>
    ?nm' ops callee args ent.
      decode_invoke inst9 = SOME (nm',ops) /\
      lookup_function nm' (stage 9).ctx_functions = SOME callee /\
      eval_operands ops s9 = SOME args /\ setup_callee callee args s9 = SOME ent) /\
  (inst9.inst_opcode <> INVOKE ==>
    (?u. step_inst 0 (stage 9) inst9 s9 = OK u /\ ~u.vs_halted) \/
    (stk9 <> [] /\ ?ir u. step_inst 0 (stage 9) inst9 s9 = IntRet ir u))) /\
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
          (?extra. Ecut = FST (rooted_eval F (stage 7) levels
            (root_entry with vs_gas_readings := gs ++ tail)) ++ extra) /\
          (case SND (rooted_eval F (stage 7) levels (root_entry with vs_gas_readings := gs ++ tail)) of
            OK u =>
              FST (rooted_eval F (stage 7) levels
                (root_entry with vs_gas_readings := gs ++ tail)) = Ecut /\
              u.vs_gas_readings = tail /\
              (?before after.
                dftGasFromListTraceDefs$trace_blocks [] 0 F (stage 7) root_sf
                  (root_entry with vs_gas_readings := gs ++ tail) =
                  before ++ [((p,d,(EL (LENGTH z)
                    (DROP (phi_prefix_length bb.bb_instructions)
                      bb.bb_instructions)).inst_id),sf,
                    EL (LENGTH z) (DROP (phi_prefix_length bb.bb_instructions)
                      bb.bb_instructions),u)] ++ after /\
                dftGasFromListTraceDefs$trace_gas before = ZIP (Kcut,gs)) /\
              (!tail'. rooted_eval F (stage 7) levels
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
              run_blocks F (stage 7) root_sf
                (root_entry with vs_gas_readings := gs ++ tail) = stopped /\
              gas_events_blocks F (stage 7) root_sf
                (root_entry with vs_gas_readings := gs ++ tail) =
                  FST (rooted_eval F (stage 7) levels
                    (root_entry with vs_gas_readings := gs ++ tail)))) /\
        (!F gs tail n u.
          N <= F /\ LIST_REL (\slot w. slot = NONE \/ slot = SOME w) Mcut gs /\
          LENGTH Mcut < n /\
          mem_inv (\ctx src_fn src_inst src_state.
            gas_cut n (root_entry with vs_gas_readings := gs ++ tail) src_state ==>
              static_mem_ok cpl.cp_max_static_eom ctx src_fn src_inst src_state)
            (stage 7) (root_entry with vs_gas_readings := gs ++ tail) /\
          rooted_eval F (stage 7) levels (root_entry with vs_gas_readings := gs ++ tail) =
            (Ecut,OK u) ==>
          static_mem_ok cpl.cp_max_static_eom (stage 7) sf src_inst u /\
          (~in_revert_forward fn8 s8 ==> ~in_revert_forward sf u) /\
          (inv_memory_observation src_inst.inst_opcode ==>
            (!op. MEM op src_inst.inst_operands ==> eval_operand op u = eval_operand op s8) /\
            u.vs_initial_fmp = s8.vs_initial_fmp))) /\
  (!h. h < j ==>
    ?a e tf inst visit_state stk PG G tn oms om hs hist.
      EL h (TAKE j (dftGasFromListTraceDefs$trace_blocks [] 0 N (stage 8) root_tf root_entry)) =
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
              (?extra. Ecut = FST (rooted_eval F (stage 7) levels
                (root_entry with vs_gas_readings := gs ++ tail)) ++ extra) /\
              (case SND (rooted_eval F (stage 7) levels (root_entry with vs_gas_readings := gs ++ tail)) of
                OK u =>
                  FST (rooted_eval F (stage 7) levels
                    (root_entry with vs_gas_readings := gs ++ tail)) = Ecut /\
                  u.vs_gas_readings = tail /\
                  (?before after.
                    dftGasFromListTraceDefs$trace_blocks [] 0 F (stage 7) root_sf
                      (root_entry with vs_gas_readings := gs ++ tail) =
                      before ++ [((a,e,(EL (LENGTH z)
                        (DROP (phi_prefix_length bb.bb_instructions)
                          bb.bb_instructions)).inst_id),sf,
                        EL (LENGTH z) (DROP (phi_prefix_length bb.bb_instructions)
                          bb.bb_instructions),u)] ++ after /\
                    dftGasFromListTraceDefs$trace_gas before = ZIP (Kcut,gs)) /\
                  (!tail'. rooted_eval F (stage 7) levels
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
                  run_blocks F (stage 7) root_sf
                    (root_entry with vs_gas_readings := gs ++ tail) = stopped /\
                  gas_events_blocks F (stage 7) root_sf
                    (root_entry with vs_gas_readings := gs ++ tail) =
                      FST (rooted_eval F (stage 7) levels
                        (root_entry with vs_gas_readings := gs ++ tail)))) /\
            (!F gs tail n u.
              N <= F /\ LIST_REL (\slot w. slot = NONE \/ slot = SOME w) Mcut gs /\
              LENGTH Mcut < n /\
              mem_inv (\ctx src_fn src_inst src_state.
                gas_cut n (root_entry with vs_gas_readings := gs ++ tail) src_state ==>
                  static_mem_ok cpl.cp_max_static_eom ctx src_fn src_inst src_state)
                (stage 7) (root_entry with vs_gas_readings := gs ++ tail) /\
              rooted_eval F (stage 7) levels (root_entry with vs_gas_readings := gs ++ tail) =
                (Ecut,OK u) ==>
              static_mem_ok cpl.cp_max_static_eom (stage 7) sf src_inst u /\
              ~in_revert_forward sf u /\
              (inv_memory_observation src_inst.inst_opcode ==>
                (!op. MEM op src_inst.inst_operands ==> eval_operand op u = eval_operand op visit_state) /\
                u.vs_initial_fmp = visit_state.vs_initial_fmp)))) /\
  ((?r r8. step_inst (N-d) (stage 8) inst8 s8 = r /\
      r8 = (case r of OK u => Halt u | other => other) /\
      ((?u. r = OK u /\ u.vs_halted) \/ (?u. r = Halt u) \/
       (?ex u. r = Abort ex u)) /\
      inst8.inst_opcode <> INVOKE /\
      run_blocks N (stage 8) root_tf root_entry = r8 /\
      (!F gs tail. N <= F /\ LIST_REL (\slot w. slot = NONE \/ slot = SOME w)
          raw_slots gs ==>
        ?extra. sites = gas_events_blocks F (stage 7) root_sf
          (root_entry with vs_gas_readings := gs ++ tail) ++ extra) /\
        inst9.inst_opcode <> INVOKE /\
        ((?u. step_inst 0 (stage 9) inst9 s9 = Halt u) \/ (?ex u. step_inst 0 (stage 9) inst9 s9 = Abort ex u)) /\
        ~in_revert_forward fn9 s9 /\ visit_memory_guard cpl inst9 s9 /\
        ((guarded \/ fin = asm_opt_finalizer) ==>
          !dst x sz src off. inst9.inst_opcode = CODECOPY /\
            inst9.inst_operands = [dst; Var x; sz] /\ code_end_var fn9 x /\
            eval_operand (Var x) s9 = SOME src /\ FLOOKUP (asm_lo) "code_end" = SOME off ==>
            w2n (src - n2w off) < dimword (:256) DIV 2)) \/
    in_revert_forward fn9 s9 \/
    (inst9.inst_opcode <> INVOKE /\ ~visit_memory_guard cpl inst9 s9) \/
    ((guarded \/ fin = asm_opt_finalizer) /\
      ?dst x sz src off. inst9.inst_opcode = CODECOPY /\
        inst9.inst_operands = [dst; Var x; sz] /\ code_end_var fn9 x /\
        eval_operand (Var x) s9 = SOME src /\
        FLOOKUP (asm_lo) "code_end" = SOME off /\
        ~(w2n (src - n2w off) < dimword (:256) DIV 2)) \/
    (inst8.inst_opcode = GAS /\ inst9.inst_opcode = GAS /\ s8.vs_gas_readings = []) \/
    (inst9.inst_opcode = INVOKE /\
     ~(?callee_name ops callee args ent.
        decode_invoke inst9 = SOME (callee_name,ops) /\
        lookup_function callee_name (stage 9).ctx_functions = SOME callee /\
        eval_operands ops s9 = SOME args /\ setup_callee callee args s9 = SOME ent)) \/
    (inst9.inst_opcode <> INVOKE /\ ?err. step_inst 0 (stage 9) inst9 s9 = Error err)) /\
  (!raw.
    LIST_REL (\slot w. slot = NONE \/ slot = SOME w) raw_slots raw ==>
    ?rest. MAP project sites = markf (raw ++ [0w]) ++ rest)) /\
  LIST_REL (\slot w. slot = NONE \/ slot = SOME w) raw_slots raw /\
  (?fr. terminates (run_context fr unit.cu_context
     (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>))) /\
  dead_wf D /\
  o1_pre_walk_inv D unit.cu_context
    (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
  ((guarded \/ fin = asm_opt_finalizer) ==>
     mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
               s.vs_code = vs0.vs_code /\ s.vs_data_section = vs0.vs_data_section)
       unit.cu_context (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>)) /\
  (!gas_bb os.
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
            vs_outcomes := os|>)) ==>
  (?orc.
    (!fuel. gas_res_rel (run_context fuel (stage 7)
      (vs0 with vs_gas_readings := raw ++ [0w]))
      (ev_context orc fuel (stage 7) vs0)) /\
    (!fuel. gas_res_rel (run_context fuel (stage 8) vs0)
      (ev_context orc fuel (stage 8) vs0)) /\
    (!p d fn inst s. ev_reachable orc vs0 (stage 7) p d fn inst s ==>
      ?ws. raw_reachable (vs0 with vs_gas_readings := raw ++ [0w])
           (stage 7) fn inst (s with vs_gas_readings := ws)) /\
    (!fn inst s. raw_reachable vs0 (stage 8) fn inst s ==>
      ?p d. ev_reachable orc vs0 (stage 8) p d fn inst
        (s with vs_gas_readings := vs0.vs_gas_readings))) \/
  (vs0.vs_call_ctx.cc_static /\
   ctx_sim D unit.cu_context out.po_unit.cu_context
     (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) vs0 /\
   ctx_abort_rq D unit.cu_context out.po_unit.cu_context
     (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) vs0 /\
   (fin = asm_opt_finalizer ==>
      code_end_offset_ok
        (\ctx fn inst s. raw_reachable vs0 ctx fn inst s /\
          ~in_static_abort_prefix fn s) out.po_unit.cu_context) /\
   (?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
     mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
               lowered_mem_ok eom (w2n s.vs_initial_fmp) ctx fn inst s)
       out.po_unit.cu_context vs0) /\
   (!fuel. terminates (run_context fuel unit.cu_context
             (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>)) ==>
           ?u. run_context fuel unit.cu_context
                 (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) =
               Abort ExHalt_abort u)) \/
  (~vs0.vs_call_ctx.cc_static /\
   (?eom q0 evs qs qlast j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0.
     max_live_eom out.po_unit.cu_context = SOME eom /\
     joint_trace vs0 out.po_unit.cu_context q0 evs qs qlast /\ j0 <= LENGTH evs /\
     EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
     (!i stk PG G tn fn inst s oms om hs h.
        i < j0 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
        lowered_mem_fact eom out.po_unit.cu_context fn inst s /\ inst_create_size_ok inst s) /\
     ~lowered_mem_fact eom out.po_unit.cu_context fn0 inst0 s0 /\
     (?pad. create_halt_exempt
       (\fn' i u. lowered_mem_fact eom out.po_unit.cu_context fn' i u /\
            ((?pre supply entry stage gs f j u.
                run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit
                  (init_ir_supply unit) = SOME (pre,supply) /\ pre.cu_context.ctx_entry = SOME entry /\
                stage 0 = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
                (!k. k < LENGTH o1_fn_passes ==>
                  ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k) (stage k) (stage (SUC k))) /\
                (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
                (!k. k <= LENGTH o1_fn_passes ==> EVERY (o1_fn_row k) (stage k).ctx_functions) /\
                stage (LENGTH o1_fn_passes) = out.po_unit.cu_context /\
                raw_reachable (vs0 with vs_gas_readings := gs) (stage 7) f j u /\
                MEM j.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok j u) \/
             inst_create_size_ok i u))
       fn0 (s0 with vs_gas_readings := s0.vs_gas_readings ++ pad))) /\
   (!fuel. terminates (run_context fuel unit.cu_context
             (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>)) ==>
           ?u. run_context fuel unit.cu_context
                 (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) =
               Abort ExHalt_abort u))
``;

val focus_stopped_filling_replay_for_text = close_tm ``
  o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
  o1_source_unit_ok unit /\ unit_entry_no_params unit /\
  unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\
  o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\
  code_layout_valid vs0 /\
  unit_shape_ok out.po_unit /\
  generate_context_plan out.po_unit.cu_context = SOME cpl /\
  codegen_assembly rpolicy out.po_unit = SOME prog /\
  fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
  ((guarded \/ fin = asm_opt_finalizer) ==>
     (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
                ~MEM (Label "code_end") inst.inst_operands) /\
     LENGTH vs0.vs_data_section < dimword (:256) DIV 2) /\
  (fin = asm_opt_finalizer ==>
     EVERY (\ds. EVERY (\di. case di of DataBytes _ => T | DataLabel _ => F)
                       ds.ds_items) unit.cu_data_segment /\
     ((?fn inst. MEM fn unit.cu_context.ctx_functions /\
                 MEM inst (fn_insts fn) /\
                 MEM (Label "runtime_begin") inst.inst_operands) ==>
      EXISTS (\ds. ds.ds_label = "runtime_begin") unit.cu_data_segment)) /\
  (vs0.vs_call_ctx.cc_static ==>
     !fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
               ~MEM (Label "runtime_begin") inst.inst_operands) /\
  vs0.vs_initial_fmp = n2w cpl.cp_initial_fmp /\
  code_labels_agree prog asm_lo /\
  (!l. FLOOKUP vs0.vs_labels l = OPTION_MAP n2w (FLOOKUP asm_lo l)) /\
  (!l. MEM (AsmDataHeader l) prog ==> IS_SOME (FLOOKUP asm_lo l)) /\
  ^replay_frame_gas /\ ^replay_frame_projection /\
  unit.cu_context.ctx_entry = SOME nm /\
  lookup_function nm unit.cu_context.ctx_functions = SOME entryfn /\
  fn_entry_label entryfn = SOME lbl /\
  fmp_variant_room (SOME fmp) out.po_unit.cu_context vs0 /\ w2n fmp < 2 ** 254 /\
  unit_alloca_budget unit.cu_context +
    32 * ctx_dload_count unit.cu_context <= w2n fmp /\
  (!gs. ?D f extra.
    dead_wf D /\
    ((guarded \/ fin = asm_opt_finalizer) ==>
       !fn inst s.
         raw_reachable (vs0 with <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp|>)
           unit.cu_context fn inst s /\
         gas_cut (MIN (LENGTH (markf gs)) (LENGTH gs))
           (vs0 with <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp|>) s ==>
         inst_dload_in_section inst s) /\
    o1_safe_upto D lo (MIN (LENGTH (markf gs)) (LENGTH gs))
      unit.cu_context (vs0 with <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
    MAP project
      (gas_events_blocks f unit.cu_context entryfn
        (vs0 with <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp;
                    vs_prev_bb := NONE;
                    vs_current_bb := lbl; vs_inst_idx := 0|>)) =
      markf gs ++ extra) /\
  run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit
    (init_ir_supply unit) = SOME (pre,t) /\
  pre.cu_context.ctx_entry = SOME nm /\
  run_callee_first rpolicy o1_fn_passes
    (fcg_postorder (fcg_analyze pre.cu_context) nm)
    (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)) t =
    SOME (out.po_unit,t') /\
  stage 0 = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
  stage 9 = out.po_unit.cu_context /\
  (!k. k < 9 ==> ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k)
    (stage k) (stage (SUC k))) /\
  (!k. k <= 9 ==> o1_ctx_shape (stage k) /\
    EVERY (o1_fn_row k) (stage k).ctx_functions) /\
  (0 < N /\
  root_entry = vs0 with <|vs_prev_bb := NONE; vs_current_bb := lbl7; vs_inst_idx := 0|> /\
  (stage 7).ctx_entry = SOME nm /\ (stage 8).ctx_entry = SOME nm /\
  lookup_function nm (stage 7).ctx_functions = SOME root_sf /\
  lookup_function nm (stage 8).ctx_functions = SOME root_tf /\
  fn_entry_label root_sf = SOME lbl7 /\ fn_entry_label root_tf = SOME lbl7 /\
  joint_initial vs0 (stage 8) q80 /\ joint_initial vs0 (stage 9) q90 /\
  joint_trace vs0 (stage 8) q80 evs8 qs8 (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 hist8) /\
  joint_trace vs0 (stage 9) q90 evs9 qs9 (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) /\
  cfg_norm_joint_cursors (stage 8) (stage 9) (schedules,current,saved) (JointConfig stk8 PG8 G8 tn8 fn8
    inst8 s8 oms8 om8 hs8 hist8) (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) /\
  asm_steps (asm_lo) (build_offset_to_pc prog)
    prog asm_fuel (entry_asm_state vs0 es0) = AsmOK ast /\
  (fin = K SOME ==> normal_frame_plan rpolicy out.po_unit cpl prog (vs0 with
    <|vs_call_entry_fmp := n2w cpl.cp_initial_fmp; vs_return_pc_token := 0w;
    vs_inst_idx := 0|>) es0 (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) ast) /\
  (fin = asm_opt_finalizer ==>
    symbolic asm_fuel (sym_init (entry_asm_state vs0 es0)) = SymOK ss /\
    frame
      (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) ast ss) /\
  dft_focus_packet_rel N (stage 7) (stage 8) root_sf root_tf root_entry (j,obs)
    acts blocks calls ms_tab es_tab ks_tab rooted_eval p d (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8
      om8 hs8 hist8) raw_slots sites unused /\
  j = LENGTH evs8 /\ LENGTH evs8 <= LENGTH evs9 /\ LENGTH (TAKE j (dftGasFromListTraceDefs$trace_blocks []
    0 N (stage 8) root_tf root_entry)) = j /\
  j < LENGTH (dftGasFromListTraceDefs$trace_blocks [] 0 N (stage 8) root_tf root_entry) /\ obs =
    dftGasFromListTraceDefs$trace_gas (TAKE j (dftGasFromListTraceDefs$trace_blocks [] 0 N (stage 8)
    root_tf root_entry)) /\
  EL j (dftGasFromListTraceDefs$trace_blocks [] 0 N (stage 8) root_tf root_entry) =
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
      cfg_norm_joint_cursors (stage 8) (stage 9) (old_cursors k) (EL (align k) (q80::qs8)) (EL k
        (q90::qs9)) /\
      asm_steps (asm_lo) (build_offset_to_pc prog)
        prog (EL k costs) (EL k ((entry_asm_state vs0 es0)::old_asm)) =
          AsmOK (EL (SUC k) ((entry_asm_state vs0 es0)::old_asm)) /\
      (fin = asm_opt_finalizer ==>
        symbolic (EL k costs) (EL k (sym_init (entry_asm_state vs0
          es0)::old_sym)) =
          SymOK (EL (SUC k) (sym_init (entry_asm_state vs0 es0)::old_sym))) /\
      (case ((EL (align k) (q80::qs8)),(EL k (q90::qs9))) of
        (JointConfig frames8 p8 g8 t8 f8 i8 u8 o8 m8 sh8 oh8,
         JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 hist9) =>
          (~in_revert_forward fn9 s9 /\
  (inst9.inst_opcode <> INVOKE /\ ~is_terminator inst9.inst_opcode ==>
    source_memory_reads_disjoint cpl inst9 s9 /\
    context_source_memory_writes_disjoint cpl inst9 s9) /\
  ((guarded \/ fin = asm_opt_finalizer) ==>
    !dst x sz src off.
      inst9.inst_opcode = CODECOPY /\ inst9.inst_operands = [dst; Var x; sz] /\
      code_end_var fn9 x /\ eval_operand (Var x) s9 = SOME src /\
      FLOOKUP (asm_lo) "code_end" = SOME off ==>
      w2n (src - n2w off) < dimword (:256) DIV 2)) /\ (active_inst fn9 inst9 s9 /\
  (inst9.inst_opcode = INVOKE ==>
    ?nm' ops callee args ent.
      decode_invoke inst9 = SOME (nm',ops) /\
      lookup_function nm' (stage 9).ctx_functions = SOME callee /\
      eval_operands ops s9 = SOME args /\ setup_callee callee args s9 = SOME ent) /\
  (inst9.inst_opcode <> INVOKE ==>
    (?u. step_inst 0 (stage 9) inst9 s9 = OK u /\ ~u.vs_halted) \/
    (stk9 <> [] /\ ?ir u. step_inst 0 (stage 9) inst9 s9 = IntRet ir u))) /\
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
          (?extra. Ecut = FST (rooted_eval F (stage 7) levels
            (root_entry with vs_gas_readings := gs ++ tail)) ++ extra) /\
          (case SND (rooted_eval F (stage 7) levels (root_entry with vs_gas_readings := gs ++ tail)) of
            OK u =>
              FST (rooted_eval F (stage 7) levels
                (root_entry with vs_gas_readings := gs ++ tail)) = Ecut /\
              u.vs_gas_readings = tail /\
              (?before after.
                dftGasFromListTraceDefs$trace_blocks [] 0 F (stage 7) root_sf
                  (root_entry with vs_gas_readings := gs ++ tail) =
                  before ++ [((p,d,(EL (LENGTH z)
                    (DROP (phi_prefix_length bb.bb_instructions)
                      bb.bb_instructions)).inst_id),sf,
                    EL (LENGTH z) (DROP (phi_prefix_length bb.bb_instructions)
                      bb.bb_instructions),u)] ++ after /\
                dftGasFromListTraceDefs$trace_gas before = ZIP (Kcut,gs)) /\
              (!tail'. rooted_eval F (stage 7) levels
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
              run_blocks F (stage 7) root_sf
                (root_entry with vs_gas_readings := gs ++ tail) = stopped /\
              gas_events_blocks F (stage 7) root_sf
                (root_entry with vs_gas_readings := gs ++ tail) =
                  FST (rooted_eval F (stage 7) levels
                    (root_entry with vs_gas_readings := gs ++ tail)))) /\
        (!F gs tail n u.
          N <= F /\ LIST_REL (\slot w. slot = NONE \/ slot = SOME w) Mcut gs /\
          LENGTH Mcut < n /\
          mem_inv (\ctx src_fn src_inst src_state.
            gas_cut n (root_entry with vs_gas_readings := gs ++ tail) src_state ==>
              static_mem_ok cpl.cp_max_static_eom ctx src_fn src_inst src_state)
            (stage 7) (root_entry with vs_gas_readings := gs ++ tail) /\
          rooted_eval F (stage 7) levels (root_entry with vs_gas_readings := gs ++ tail) =
            (Ecut,OK u) ==>
          static_mem_ok cpl.cp_max_static_eom (stage 7) sf src_inst u /\
          (~in_revert_forward fn8 s8 ==> ~in_revert_forward sf u) /\
          (inv_memory_observation src_inst.inst_opcode ==>
            (!op. MEM op src_inst.inst_operands ==> eval_operand op u = eval_operand op s8) /\
            u.vs_initial_fmp = s8.vs_initial_fmp))) /\
  (!h. h < j ==>
    ?a e tf inst visit_state stk PG G tn oms om hs hist.
      EL h (TAKE j (dftGasFromListTraceDefs$trace_blocks [] 0 N (stage 8) root_tf root_entry)) =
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
              (?extra. Ecut = FST (rooted_eval F (stage 7) levels
                (root_entry with vs_gas_readings := gs ++ tail)) ++ extra) /\
              (case SND (rooted_eval F (stage 7) levels (root_entry with vs_gas_readings := gs ++ tail)) of
                OK u =>
                  FST (rooted_eval F (stage 7) levels
                    (root_entry with vs_gas_readings := gs ++ tail)) = Ecut /\
                  u.vs_gas_readings = tail /\
                  (?before after.
                    dftGasFromListTraceDefs$trace_blocks [] 0 F (stage 7) root_sf
                      (root_entry with vs_gas_readings := gs ++ tail) =
                      before ++ [((a,e,(EL (LENGTH z)
                        (DROP (phi_prefix_length bb.bb_instructions)
                          bb.bb_instructions)).inst_id),sf,
                        EL (LENGTH z) (DROP (phi_prefix_length bb.bb_instructions)
                          bb.bb_instructions),u)] ++ after /\
                    dftGasFromListTraceDefs$trace_gas before = ZIP (Kcut,gs)) /\
                  (!tail'. rooted_eval F (stage 7) levels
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
                  run_blocks F (stage 7) root_sf
                    (root_entry with vs_gas_readings := gs ++ tail) = stopped /\
                  gas_events_blocks F (stage 7) root_sf
                    (root_entry with vs_gas_readings := gs ++ tail) =
                      FST (rooted_eval F (stage 7) levels
                        (root_entry with vs_gas_readings := gs ++ tail)))) /\
            (!F gs tail n u.
              N <= F /\ LIST_REL (\slot w. slot = NONE \/ slot = SOME w) Mcut gs /\
              LENGTH Mcut < n /\
              mem_inv (\ctx src_fn src_inst src_state.
                gas_cut n (root_entry with vs_gas_readings := gs ++ tail) src_state ==>
                  static_mem_ok cpl.cp_max_static_eom ctx src_fn src_inst src_state)
                (stage 7) (root_entry with vs_gas_readings := gs ++ tail) /\
              rooted_eval F (stage 7) levels (root_entry with vs_gas_readings := gs ++ tail) =
                (Ecut,OK u) ==>
              static_mem_ok cpl.cp_max_static_eom (stage 7) sf src_inst u /\
              ~in_revert_forward sf u /\
              (inv_memory_observation src_inst.inst_opcode ==>
                (!op. MEM op src_inst.inst_operands ==> eval_operand op u = eval_operand op visit_state) /\
                u.vs_initial_fmp = visit_state.vs_initial_fmp)))) /\
  ((?r r8. step_inst (N-d) (stage 8) inst8 s8 = r /\
      r8 = (case r of OK u => Halt u | other => other) /\
      ((?u. r = OK u /\ u.vs_halted) \/ (?u. r = Halt u) \/
       (?ex u. r = Abort ex u)) /\
      inst8.inst_opcode <> INVOKE /\
      run_blocks N (stage 8) root_tf root_entry = r8 /\
      (!F gs tail. N <= F /\ LIST_REL (\slot w. slot = NONE \/ slot = SOME w)
          raw_slots gs ==>
        ?extra. sites = gas_events_blocks F (stage 7) root_sf
          (root_entry with vs_gas_readings := gs ++ tail) ++ extra) /\
        inst9.inst_opcode <> INVOKE /\
        ((?u. step_inst 0 (stage 9) inst9 s9 = Halt u) \/ (?ex u. step_inst 0 (stage 9) inst9 s9 = Abort ex u)) /\
        ~in_revert_forward fn9 s9 /\ visit_memory_guard cpl inst9 s9 /\
        ((guarded \/ fin = asm_opt_finalizer) ==>
          !dst x sz src off. inst9.inst_opcode = CODECOPY /\
            inst9.inst_operands = [dst; Var x; sz] /\ code_end_var fn9 x /\
            eval_operand (Var x) s9 = SOME src /\ FLOOKUP (asm_lo) "code_end" = SOME off ==>
            w2n (src - n2w off) < dimword (:256) DIV 2)) \/
    in_revert_forward fn9 s9 \/
    (inst9.inst_opcode <> INVOKE /\ ~visit_memory_guard cpl inst9 s9) \/
    ((guarded \/ fin = asm_opt_finalizer) /\
      ?dst x sz src off. inst9.inst_opcode = CODECOPY /\
        inst9.inst_operands = [dst; Var x; sz] /\ code_end_var fn9 x /\
        eval_operand (Var x) s9 = SOME src /\
        FLOOKUP (asm_lo) "code_end" = SOME off /\
        ~(w2n (src - n2w off) < dimword (:256) DIV 2)) \/
    (inst8.inst_opcode = GAS /\ inst9.inst_opcode = GAS /\ s8.vs_gas_readings = []) \/
    (inst9.inst_opcode = INVOKE /\
     ~(?callee_name ops callee args ent.
        decode_invoke inst9 = SOME (callee_name,ops) /\
        lookup_function callee_name (stage 9).ctx_functions = SOME callee /\
        eval_operands ops s9 = SOME args /\ setup_callee callee args s9 = SOME ent)) \/
    (inst9.inst_opcode <> INVOKE /\ ?err. step_inst 0 (stage 9) inst9 s9 = Error err)) /\
  (!raw.
    LIST_REL (\slot w. slot = NONE \/ slot = SOME w) raw_slots raw ==>
    ?rest. MAP project sites = markf (raw ++ [0w]) ++ rest)) /\
  LIST_REL (\slot w. slot = NONE \/ slot = SOME w) raw_slots raw /\
  (?fr. terminates (run_context fr unit.cu_context
     (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>))) /\
  dead_wf D /\
  o1_pre_walk_inv D unit.cu_context
    (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
  ((guarded \/ fin = asm_opt_finalizer) ==>
     mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
               s.vs_code = vs0.vs_code /\ s.vs_data_section = vs0.vs_data_section)
       unit.cu_context (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>)) ==>
  (?orc.
    (!fuel. gas_res_rel (run_context fuel (stage 7)
      (vs0 with vs_gas_readings := raw ++ [0w]))
      (ev_context orc fuel (stage 7) vs0)) /\
    (!fuel. gas_res_rel (run_context fuel (stage 8) vs0)
      (ev_context orc fuel (stage 8) vs0)) /\
    (!p d fn inst s. ev_reachable orc vs0 (stage 7) p d fn inst s ==>
      ?ws. raw_reachable (vs0 with vs_gas_readings := raw ++ [0w])
           (stage 7) fn inst (s with vs_gas_readings := ws)) /\
    (!fn inst s. raw_reachable vs0 (stage 8) fn inst s ==>
      ?p d. ev_reachable orc vs0 (stage 8) p d fn inst
        (s with vs_gas_readings := vs0.vs_gas_readings))) \/
  (vs0.vs_call_ctx.cc_static /\
   ctx_sim D unit.cu_context out.po_unit.cu_context
     (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) vs0 /\
   ctx_abort_rq D unit.cu_context out.po_unit.cu_context
     (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) vs0 /\
   (fin = asm_opt_finalizer ==>
      code_end_offset_ok
        (\ctx fn inst s. raw_reachable vs0 ctx fn inst s /\
          ~in_static_abort_prefix fn s) out.po_unit.cu_context) /\
   (?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
     mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
               lowered_mem_ok eom (w2n s.vs_initial_fmp) ctx fn inst s)
       out.po_unit.cu_context vs0) /\
   (!fuel. terminates (run_context fuel unit.cu_context
             (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>)) ==>
           ?u. run_context fuel unit.cu_context
                 (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) =
               Abort ExHalt_abort u))``;

fun is_stop t = is_disj t andalso
  exists (fn d => (case strip_comb d of (c, [f, s]) =>
                     (fst (dest_const c) = "in_revert_forward" handle HOL_ERR _ => false) andalso
                     is_var f andalso fst (dest_var f) = "fn9" andalso
                     is_var s andalso fst (dest_var s) = "s9"
                   | _ => false)) (strip_disj t);
fun stop_premise label t =
  case (fn ps => filter (fn p => not (exists (fn q => not (aconv p q) andalso free_in p q) ps)) ps)
         (find_terms is_stop (fst (dest_imp (snd (strip_forall t))))) of
      [p] => p
    | ps => raise Fail (label ^ ": " ^ Int.toString (length ps) ^ " stop premises");
val old_stop = stop_premise "t1_final" t1_final;
val guard_stop = stop_premise "t1_final_guard" t1_final_guard;
val text_stop = stop_premise "focus_stopped_filling_replay_for_text" focus_stopped_filling_replay_for_text;
val () =
  let val (vs, b) = strip_forall t1_final_guard
      val (h, c) = dest_imp b
  in if aconv (list_mk_forall (vs, mk_imp (subst [guard_stop |-> old_stop] h, c))) t1_final
     then print "(i) t1_final_guard WITH ITS STOP PREMISE REPLACED BY THE OLD ONE IS aconv t1_final\n"
     else raise Fail "(i)"
  end;
val () = if aconv guard_stop text_stop
         then print "(ii) STOP PREMISE OF t1_final_guard IS aconv THAT OF focus_stopped_filling_replay_for_text\n"
         else raise Fail "(ii)";
val () = if not (aconv guard_stop old_stop) then () else raise Fail "no change";
val () = if null (free_vars t1_final_guard)
         then print ("(iii) t1_final_guard IS CLOSED; ITS TYPE VARIABLES ARE THOSE OF t1_final: " ^
                     String.concatWith " " (map type_to_string (type_vars_in_term t1_final_guard)) ^ "\n")
         else raise Fail "(iii)";
val () = if type_vars_in_term t1_final_guard = type_vars_in_term t1_final then () else raise Fail "(iii) type variables";
val () = print_text "focus_stopped_filling_replay_for, final, stop-guard form (t1_final_guard)" t1_final_guard;

(* Rulings of 2026-12-19 (native-end memory to the exit lemmas, then the
   cut of the code-end half).  T1's oracle branch gains one conjunct, the
   first conjunct of joint_trace_run_end_gives_codegen_guards' stored
   conclusion at C := stage 9 (o1_lowered_inv (stage 9) vs0), last under
   ?orc.; T2 and T3 take it as one more hypothesis, last, and keep their
   stored conclusions; the select-replay caller carries it in its oracle
   branch. *)
val run_end = focusExitCorrectTheory.joint_trace_run_end_gives_codegen_guards;
val (run_end_vars, run_end_body) = strip_forall (concl run_end);
val run_end_concl = snd (dest_imp run_end_body);
fun named n vs = case List.find (fn v => fst (dest_var v) = n) vs of
    SOME v => v | NONE => raise Fail ("no variable " ^ n);
fun lowered_at C vs0 =
  subst [named "C" run_end_vars |-> C, named "vs0" run_end_vars |-> vs0]
    (fst (dest_conj run_end_concl));
fun lowered_stage9 vs = lowered_at (mk_comb (named "stage" vs, ``9:num``)) (named "vs0" vs);
fun lowered_line label conj =
  if aconv conj (lowered_at (lhand conj) (rand conj)) andalso
     aconv conj (mk_comb (mk_comb (``o1_lowered_inv``, lhand conj), rand conj))
  then print (label ^ ": THE NEW CONJUNCT IS THE FIRST CONJUNCT OF joint_trace_run_end_gives_codegen_guards'S STORED CONCLUSION (C := " ^
              term_to_string (lhand conj) ^ ", vs0 := " ^ term_to_string (rand conj) ^ "): " ^ term_to_string conj ^ "\n")
  else raise Fail (label ^ ": not the first conjunct");
fun append_conj c t = if is_conj t then mk_conj (fst (dest_conj t), append_conj c (snd (dest_conj t))) else mk_conj (t, c);
fun drop_conj c t = let val (a, b) = dest_conj t in if aconv b c then a else mk_conj (a, drop_conj c b) end;
fun is_orc_branch t = is_exists t andalso fst (dest_var (fst (dest_exists t))) = "orc";
fun add_to_orc c t =
  let val (orc, b) = dest_exists t in mk_exists (orc, append_conj c b) end;
fun drop_from_orc c t =
  let val (orc, b) = dest_exists t in mk_exists (orc, drop_conj c b) end;
fun map_orc f t =
  if is_orc_branch t then f t
  else if is_comb t then mk_comb (map_orc f (rator t), map_orc f (rand t))
  else if is_abs t then let val (v, b) = dest_abs t in mk_abs (v, map_orc f b) end
  else t;
fun closed_line label t =
  if null (free_vars t) then print (label ^ ": CLOSED\n") else raise Fail (label ^ ": free variables");

(* 1. t1_exit_final. *)
val (t1g_vars, t1g_body) = strip_forall t1_final_guard;
val t1_run_end = lowered_stage9 t1g_vars;
val t1_exit_final =
  let val (h, c) = dest_imp t1g_body
      val (oracle, rest) = dest_disj c
  in list_mk_forall (t1g_vars, mk_imp (h, mk_disj (add_to_orc t1_run_end oracle, rest))) end;
val () = lowered_line "t1_exit_final" t1_run_end;
val () =
  let val (h, c) = dest_imp (snd (strip_forall t1_exit_final))
      val (oracle, rest) = dest_disj c
  in if aconv (list_mk_forall (t1g_vars, mk_imp (h, mk_disj (drop_from_orc t1_run_end oracle, rest)))) t1_final_guard
     then print "t1_exit_final: REMOVING THE CONJUNCT (LAST UNDER ?orc.) GIVES A TERM aconv t1_final_guard\n"
     else raise Fail "t1_exit_final removal"
  end;
val () = closed_line "t1_exit_final" t1_exit_final;
val () = print_text "focus_stopped_filling_replay_for, final, lowered invariant in the oracle branch (t1_exit_final)" t1_exit_final;

(* 2. T2 and T3 with one more hypothesis, last: o1_lowered_inv (stage 9)
   vs0 in their own vs0.  Both stored proofs read only that from the
   run-end conclusion; their code-end conclusions come from their own fin
   hypotheses. *)
fun exit_with label stored conj_of describe =
  let val vs = free_vars stored
      val (h, c) = dest_imp stored
      val () = if List.exists (fn v => fst (dest_var v) = "guarded") vs then raise Fail (label ^ ": has guarded") else ()
      val conj = conj_of vs
      val new = close_tm (mk_imp (append_conj conj h, c))
      val (nh, nc) = dest_imp (body new)
  in describe label conj;
     if aconv (drop_conj conj nh) h then print (label ^ ": HYPOTHESES MINUS THE NEW ONE aconv THE STORED HYPOTHESES\n") else raise Fail (label ^ ": hyps");
     if aconv nc c then print (label ^ ": CONCLUSION aconv THE STORED CONCLUSION (NO THIRD CASE)\n") else raise Fail (label ^ ": concl");
     closed_line label new;
     print_text (label ^ ", run-end hypothesis") new;
     new
  end;
(* The stored statements, byte copies of gasFocusReplayExitScript.sml and
   gasFocusStaticReplayScript.sml (the same at fe4876e892 and on this base);
   createCodeEndInsideTexts checks the same bytes aconv the stored theorems
   at fe4876e892. *)
val t2_stored = ``
  o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
  o1_source_unit_ok unit /\ unit_entry_no_params unit /\ o1_run_state_ok vs0 /\
  generate_context_plan out.po_unit.cu_context = SOME cpl /\
  vs0.vs_initial_fmp = n2w cpl.cp_initial_fmp /\
  fmp_variant_room (SOME fmp) out.po_unit.cu_context vs0 /\ w2n fmp < 2 ** 254 /\
  unit_alloca_budget unit.cu_context +
    32 * ctx_dload_count unit.cu_context <= w2n fmp /\
  run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit
    (init_ir_supply unit) = SOME (pre,t) /\
  pre.cu_context.ctx_entry = SOME nm /\
  stage 0 = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
  stage 9 = out.po_unit.cu_context /\
  (!k. k < 9 ==> ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k)
    (stage k) (stage (SUC k))) /\
  (!k. k <= 9 ==> o1_ctx_shape (stage k) /\
    EVERY (o1_fn_row k) (stage k).ctx_functions) /\
  dead_wf D /\
  o1_pre_walk_inv D unit.cu_context
    (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
  (fin = asm_opt_finalizer ==>
    (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
       ~MEM (Label "code_end") inst.inst_operands) /\
    LENGTH vs0.vs_data_section < dimword (:256) DIV 2 /\
    mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
      s.vs_code = vs0.vs_code /\ s.vs_data_section = vs0.vs_data_section)
      unit.cu_context
      (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>)) /\
  (!fuel. gas_res_rel (run_context fuel (stage 7) (vs0 with vs_gas_readings := raw ++ [0w]))
     (ev_context orc fuel (stage 7) vs0)) /\
  (!fuel. gas_res_rel (run_context fuel (stage 8) vs0) (ev_context orc fuel (stage 8) vs0)) /\
  (!p d fn inst s. ev_reachable orc vs0 (stage 7) p d fn inst s ==>
     ?ws. raw_reachable (vs0 with vs_gas_readings := raw ++ [0w])
       (stage 7) fn inst (s with vs_gas_readings := ws)) /\
  (!fn inst s. raw_reachable vs0 (stage 8) fn inst s ==>
     ?p d. ev_reachable orc vs0 (stage 8) p d fn inst
       (s with vs_gas_readings := vs0.vs_gas_readings)) ==>
  ctx_sim D unit.cu_context out.po_unit.cu_context
    (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) vs0 /\
  (!fuel fuel' post tpost.
     run_context fuel unit.cu_context (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) = Abort Revert_abort post /\
     run_context fuel' out.po_unit.cu_context vs0 = Abort Revert_abort tpost ==>
     tpost.vs_returndata = post.vs_returndata) /\
  ctx_abort_rq D unit.cu_context out.po_unit.cu_context
    (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) vs0 /\
  (fin = asm_opt_finalizer ==> code_end_offset_ok (raw_reachable vs0) out.po_unit.cu_context) /\
  o1_lowered_inv out.po_unit.cu_context vs0
``;
val t3_stored = ``
  o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
  o1_source_unit_ok unit /\ unit_entry_no_params unit /\
  o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\
  code_layout_valid vs0 /\
  (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
     ~MEM (Label "runtime_begin") inst.inst_operands) /\
  generate_context_plan out.po_unit.cu_context = SOME cpl /\
  vs0.vs_initial_fmp = n2w cpl.cp_initial_fmp /\
  fmp_variant_room (SOME fmp) out.po_unit.cu_context vs0 /\
  (fin = asm_opt_finalizer ==>
     (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
                ~MEM (Label "code_end") inst.inst_operands) /\
     LENGTH vs0.vs_data_section < dimword (:256) DIV 2) /\
  run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit
    (init_ir_supply unit) = SOME (pre,t) /\
  pre.cu_context.ctx_entry = SOME nm /\
  stage 0 = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
  stage 9 = out.po_unit.cu_context /\
  (!k. k < 9 ==> ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k)
    (stage k) (stage (SUC k))) /\
  (!k. k <= 9 ==> o1_ctx_shape (stage k) /\
    EVERY (o1_fn_row k) (stage k).ctx_functions) /\
  (?fr. terminates (run_context fr unit.cu_context
     (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>))) /\
  dead_wf D /\
  o1_pre_walk_inv D unit.cu_context
    (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
  (fin = asm_opt_finalizer ==>
     mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
               s.vs_code = vs0.vs_code /\ s.vs_data_section = vs0.vs_data_section)
       unit.cu_context (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>)) /\
  (!fuel. gas_res_rel (run_context fuel (stage 7)
    (vs0 with vs_gas_readings := raw ++ [0w]))
    (ev_context orc fuel (stage 7) vs0)) /\
  (!fuel. gas_res_rel (run_context fuel (stage 8) vs0)
    (ev_context orc fuel (stage 8) vs0)) /\
  (!p d fn inst s. ev_reachable orc vs0 (stage 7) p d fn inst s ==>
    ?ws. raw_reachable (vs0 with vs_gas_readings := raw ++ [0w])
         (stage 7) fn inst (s with vs_gas_readings := ws)) /\
  (!fn inst s. raw_reachable vs0 (stage 8) fn inst s ==>
    ?p d. ev_reachable orc vs0 (stage 8) p d fn inst
      (s with vs_gas_readings := vs0.vs_gas_readings)) ==>
  ctx_sim D unit.cu_context out.po_unit.cu_context
    (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) vs0 /\
  (!fuel fuel' post tpost.
     run_context fuel unit.cu_context (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) = Abort Revert_abort post /\
     run_context fuel' out.po_unit.cu_context vs0 = Abort Revert_abort tpost ==>
     tpost.vs_returndata = post.vs_returndata) /\
  ctx_abort_rq D unit.cu_context out.po_unit.cu_context
    (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) vs0 /\
  (fin = asm_opt_finalizer ==>
     code_end_offset_ok
       (\ctx fn inst s. raw_reachable vs0 ctx fn inst s /\
         ~in_static_abort_prefix fn s) out.po_unit.cu_context) /\
  ((o1_lowered_inv out.po_unit.cu_context vs0 /\
    (fin = asm_opt_finalizer ==>
       code_end_offset_ok (raw_reachable vs0) out.po_unit.cu_context)) \/
   ((?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
      mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
                lowered_mem_ok eom (w2n s.vs_initial_fmp) ctx fn inst s)
        out.po_unit.cu_context vs0) /\
    !fuel. terminates (run_context fuel unit.cu_context
              (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>)) ==>
           ?u. run_context fuel unit.cu_context
                 (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) =
               Abort ExHalt_abort u))
``;
val t2_exit_lowered = exit_with "focus_v3_exit_from_replay_for (t2_exit_lowered)" t2_stored lowered_stage9 lowered_line;
val t3_exit_lowered = exit_with "focus_static_replay_exit_for (t3_exit_lowered)" t3_stored lowered_stage9 lowered_line;

(* 3. select_exit_new.  The select-replay caller's padded text
   (createCodeEndInsideTextsScript.sml at 81b5851dca: new_text, the pad
   rewrite and select_pad_new, copied byte for byte), then the conjunct in
   its oracle branch, last under ?orc. *)
val new_text = ``
  o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
  o1_source_unit_ok unit /\ unit_entry_no_params unit /\
  unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\
  o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\
  code_layout_valid vs0 /\
  unit_shape_ok out.po_unit /\
  generate_context_plan out.po_unit.cu_context = SOME cpl /\
  codegen_assembly rpolicy out.po_unit = SOME prog /\
  fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
  (fin = asm_opt_finalizer ==>
     label_flow_own_ok unit.cu_context /\
     (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
                ~MEM (Label "code_end") inst.inst_operands) /\
     EVERY (\ds. EVERY (\di. case di of DataBytes _ => T | DataLabel _ => F)
                       ds.ds_items) unit.cu_data_segment /\
     ((?fn inst. MEM fn unit.cu_context.ctx_functions /\
                 MEM inst (fn_insts fn) /\
                 MEM (Label "runtime_begin") inst.inst_operands) ==>
      EXISTS (\ds. ds.ds_label = "runtime_begin") unit.cu_data_segment) /\
     LENGTH vs0.vs_data_section < dimword (:256) DIV 2) /\
  (vs0.vs_call_ctx.cc_static ==>
     !fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
               ~MEM (Label "runtime_begin") inst.inst_operands) /\
  vs0.vs_code = assemble prog' ++ vs0.vs_data_section /\
  codegen_asm_entry_rel_reloc (lo_reloc prog prog') cpl prog vs0
    (entry_asm_state vs0 es0) /\
  asm_frame_rel_tail [] prog' vs0.vs_data_section es0
    (entry_asm_state vs0 es0) es0 /\
  unit.cu_context.ctx_entry = SOME nm /\
  lookup_function nm unit.cu_context.ctx_functions = SOME entryfn /\
  fn_entry_label entryfn = SOME lbl /\
  fmp_variant_room (SOME fmp) out.po_unit.cu_context vs0 /\ w2n fmp < 2 ** 254 /\
  unit_alloca_budget unit.cu_context +
    32 * ctx_dload_count unit.cu_context <= w2n fmp /\
  (!gs. ?D f extra.
    dead_wf D /\
    (fin = asm_opt_finalizer ==>
       !fn inst s.
         raw_reachable (vs0 with <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp|>)
           unit.cu_context fn inst s /\
         gas_cut (MIN (LENGTH (markf gs)) (LENGTH gs))
           (vs0 with <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp|>) s ==>
         inst_dload_in_section inst s) /\
    o1_safe_upto D lo (MIN (LENGTH (markf gs)) (LENGTH gs))
      unit.cu_context (vs0 with <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
    MAP project
      (gas_events_blocks f unit.cu_context entryfn
        (vs0 with <|vs_gas_readings := gs; vs_fmp := fmp; vs_initial_fmp := fmp;
                    vs_prev_bb := NONE;
                    vs_current_bb := lbl; vs_inst_idx := 0|>)) =
      markf gs ++ extra) /\
  run_call es0 = SOME (result,final) /\
  ~frame_resource_starved es0 result final /\
  run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit
    (init_ir_supply unit) = SOME (pre,t) /\
  pre.cu_context.ctx_entry = SOME nm /\
  run_callee_first rpolicy o1_fn_passes
    (fcg_postorder (fcg_analyze pre.cu_context) nm)
    (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)) t =
    SOME (out.po_unit,t') /\
  stage 0 = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
  stage 9 = out.po_unit.cu_context /\
  (!k. k < 9 ==> ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k)
    (stage k) (stage (SUC k))) /\
  (!k. k <= 9 ==> o1_ctx_shape (stage k) /\
    EVERY (o1_fn_row k) (stage k).ctx_functions) ==>
  ?raw_slots sites unused.
    LENGTH raw_slots = LENGTH sites /\
    PERM (MAP THE (FILTER IS_SOME raw_slots) ++ unused) (gas_readings es0) /\
    !raw.
      LIST_REL (\slot w. slot = NONE \/ slot = SOME w) raw_slots raw ==>
      (?rest. MAP project sites = markf (raw ++ [0w]) ++ rest) /\
      !D.
        (?fr. terminates (run_context fr unit.cu_context
           (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>))) /\
        dead_wf D /\
        o1_pre_walk_inv D unit.cu_context
          (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
        (fin = asm_opt_finalizer ==>
           mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
                     s.vs_code = vs0.vs_code /\ s.vs_data_section = vs0.vs_data_section)
             unit.cu_context (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>)) ==>
        (?orc.
          (!fuel. gas_res_rel (run_context fuel (stage 7)
            (vs0 with vs_gas_readings := raw ++ [0w]))
            (ev_context orc fuel (stage 7) vs0)) /\
          (!fuel. gas_res_rel (run_context fuel (stage 8) vs0)
            (ev_context orc fuel (stage 8) vs0)) /\
          (!p d fn inst s. ev_reachable orc vs0 (stage 7) p d fn inst s ==>
            ?ws. raw_reachable (vs0 with vs_gas_readings := raw ++ [0w])
                 (stage 7) fn inst (s with vs_gas_readings := ws)) /\
          (!fn inst s. raw_reachable vs0 (stage 8) fn inst s ==>
            ?p d. ev_reachable orc vs0 (stage 8) p d fn inst
              (s with vs_gas_readings := vs0.vs_gas_readings))) \/
        (vs0.vs_call_ctx.cc_static /\
         ctx_sim D unit.cu_context out.po_unit.cu_context
           (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) vs0 /\
         ctx_abort_rq D unit.cu_context out.po_unit.cu_context
           (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) vs0 /\
         (fin = asm_opt_finalizer ==>
            code_end_offset_ok
              (\ctx fn inst s. raw_reachable vs0 ctx fn inst s /\
                ~in_static_abort_prefix fn s) out.po_unit.cu_context) /\
         (?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
           mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
                     lowered_mem_ok eom (w2n s.vs_initial_fmp) ctx fn inst s)
             out.po_unit.cu_context vs0) /\
         (!fuel. terminates (run_context fuel unit.cu_context
                   (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>)) ==>
                 ?u. run_context fuel unit.cu_context
                       (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) =
                     Abort ExHalt_abort u)) \/
        (~vs0.vs_call_ctx.cc_static /\
         (?eom q0 evs qs qlast j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0.
            max_live_eom out.po_unit.cu_context = SOME eom /\
            joint_trace vs0 out.po_unit.cu_context q0 evs qs qlast /\ j0 <= LENGTH evs /\
            EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
            (!i stk PG G tn fn inst s oms om hs h.
               i < j0 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
               lowered_mem_fact eom out.po_unit.cu_context fn inst s /\ inst_create_size_ok inst s) /\
            ~lowered_mem_fact eom out.po_unit.cu_context fn0 inst0 s0 /\
            create_halt_exempt (\fn' i u. lowered_mem_fact eom out.po_unit.cu_context fn' i u /\
              ((?pre supply entry stage gs f j u.
                  run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit
                    (init_ir_supply unit) = SOME (pre,supply) /\ pre.cu_context.ctx_entry = SOME entry /\
                  stage 0 = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
                  (!k. k < LENGTH o1_fn_passes ==>
                    ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k) (stage k) (stage (SUC k))) /\
                  (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
                  (!k. k <= LENGTH o1_fn_passes ==> EVERY (o1_fn_row k) (stage k).ctx_functions) /\
                  stage (LENGTH o1_fn_passes) = out.po_unit.cu_context /\
                  raw_reachable (vs0 with vs_gas_readings := gs) (stage 7) f j u /\
                  MEM j.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok j u) \/
               inst_create_size_ok i u))
              fn0 s0) /\
         (!fuel. terminates (run_context fuel unit.cu_context
                   (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>)) ==>
                 ?u. run_context fuel unit.cu_context
                       (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) =
                     Abort ExHalt_abort u))
``;

fun pad_exemption t =
  let val (M, args) = strip_comb t
      val st = List.nth (args, 2)
      val pad = mk_var ("pad", ``:bytes32 list``)
      val padded = ``^st with vs_gas_readings := ^st.vs_gas_readings ++ ^pad``
  in mk_exists (pad, list_mk_comb (M, [hd args, hd (tl args), padded])) end;
fun is_exemption x = length (snd (strip_comb x)) = 3 andalso
  (fst (dest_const (fst (strip_comb x))) = "create_halt_exempt" handle HOL_ERR _ => false);
val pads = ref 0;
fun pad_map t =
  if is_exemption t then (pads := !pads + 1; pad_exemption t)
  else if is_comb t then mk_comb (pad_map (rator t), pad_map (rand t))
  else if is_abs t then let val (v, b) = dest_abs t in mk_abs (v, pad_map b) end
  else t;

fun is_excuse_trace t =
  is_exists t andalso
  (case map (fst o dest_var) (fst (strip_exists t)) of
       "eom" :: "q0" :: _ => true
     | _ => false);
fun pad_excuses t =
  if is_excuse_trace t then pad_map t
  else if is_comb t then mk_comb (pad_excuses (rator t), pad_excuses (rand t))
  else if is_abs t then let val (v, b) = dest_abs t in mk_abs (v, pad_excuses b) end
  else t;
fun count_exemptions t = length (find_terms is_exemption t);
fun padded_text label old n =
  let val () = pads := 0
      val new = pad_excuses old
      val () = if !pads = n then () else raise Fail (label ^ ": " ^ Int.toString (!pads) ^ " exemptions padded")
      val () = if count_exemptions new = count_exemptions old then ()
               else raise Fail (label ^ ": exemption count moved")
      val () = if aconv (pad_excuses old) new andalso not (aconv old new) then ()
               else raise Fail (label ^ ": no change")
      val (oh, _) = dest_imp (snd (strip_forall old))
      val (nh, _) = dest_imp (snd (strip_forall new))
      val () = if aconv oh nh then () else raise Fail (label ^ ": hypotheses moved")
  in print (label ^ ": OLD IS THE CODE-END TEXT; NEW PADS " ^ Int.toString n ^
            " EXEMPTION(S) IN ITS EXCUSE TRACE(S), HYPOTHESES UNCHANGED\n");
     print_text (label ^ ", padded (NEW)") new;
     new end;

val select_pad_new = padded_text "focus_finalizer_select_replay_own" (close_tm new_text) 1;
val select_exit_new =
  let val vs = fst (strip_forall select_pad_new)
      val conj = lowered_stage9 vs
      val () = if length (find_terms is_orc_branch select_pad_new) = 1 then () else raise Fail "select: oracle branches"
      val new = map_orc (add_to_orc conj) select_pad_new
  in lowered_line "select_exit_new" conj;
     if aconv (map_orc (drop_from_orc conj) new) select_pad_new
     then print "select_exit_new: REMOVING THE CONJUNCT (LAST UNDER ?orc.) GIVES A TERM aconv select_pad_new\n"
     else raise Fail "select removal";
     closed_line "select_exit_new" new;
     print_text "focus_finalizer_select_replay_own, lowered invariant in the oracle branch (select_exit_new)" new;
     new
  end;

(* 4. joint_trace_run_end_gives_codegen_guards restated in place (plan
   session's rulings of 2026-12-19, after the R1-R4 read and then the cut
   of the code-end half): it concludes the stored conclusion's first
   conjunct, o1_lowered_inv C vs0.  The end's five hypotheses (not an
   INVOKE, halting, not in a forwarding, the end's guard, the end's
   CODECOPY bound) give way to the widened end: every raw-reachable state
   of C from vs0 is a trace visit below LENGTH evs, or satisfies
   lowered_mem_fact eom.  What only the code-end half read goes: guarded,
   fin, asm_lo, the label premise and the per-visit CODECOPY bound.  Then
   the widened end's suppliers, the coverage statement for a stop that is
   not an end, and the forwarding suffix.  All of them live in
   focusExitCorrect, except the forwarding suffix, which lives beside its
   decode twin in jointRequestCut. *)
val wide_end_q = `
    (!g j t. raw_reachable vs0 C g j t ==>
      (?n stk' PG' G' tn' oms' om' hs' h'.
         n < LENGTH evs /\
         EL n (q0::qs) = JointConfig stk' PG' G' tn' g j t oms' om' hs' h') \/
      lowered_mem_fact eom C g j t)`;
fun quote_text (q : term quotation) = String.concat (map (fn QUOTE s => s | ANTIQUOTE _ => raise Fail "antiquote") q);
val wide_end_s = quote_text wide_end_q;

val run_end_wide = Term [QUOTE ("\
\  !h hs om oms s inst fn tn G PG stk qs evs q0 vs0 eom cpl C.\n\
\    o1_ctx_shape C /\\ generate_context_plan C = SOME cpl /\\\n\
\    max_live_eom C = SOME eom /\\ vs0.vs_initial_fmp = n2w cpl.cp_initial_fmp /\\\n\
\    joint_trace vs0 C q0 evs qs (JointConfig stk PG G tn fn inst s oms om hs h) /\\\n\
\    (!k. k < LENGTH evs ==>\n\
\      case EL k (q0::qs) of JointConfig stk' PG' G' tn' fn' inst' s' oms' om' hs' h' =>\n\
\        ~in_revert_forward fn' s' /\\\n\
\        (inst'.inst_opcode <> INVOKE /\\ ~is_terminator inst'.inst_opcode ==>\n\
\          source_memory_reads_disjoint cpl inst' s' /\\\n\
\          context_source_memory_writes_disjoint cpl inst' s') /\\\n\
\        active_inst fn' inst' s' /\\\n\
\        (inst'.inst_opcode = INVOKE ==>\n\
\          ?nm ops callee args ent.\n\
\            decode_invoke inst' = SOME (nm,ops) /\\\n\
\            lookup_function nm C.ctx_functions = SOME callee /\\\n\
\            eval_operands ops s' = SOME args /\\ setup_callee callee args s' = SOME ent) /\\\n\
\        (inst'.inst_opcode <> INVOKE ==>\n\
\          (?u. step_inst 0 C inst' s' = OK u /\\ ~u.vs_halted) \\/\n\
\          (stk' <> [] /\\ ?ir u. step_inst 0 C inst' s' = IntRet ir u))) /\\\n" ^ wide_end_s ^ " ==>\n\
\    o1_lowered_inv C vs0")];

(* The per-visit hypothesis without its CODECOPY-bound conjunct (the one
   guarded by guarded \/ fin = asm_opt_finalizer). *)
fun is_code_end_line t =
  is_imp_only t andalso aconv (lhand t)
    (mk_disj (named "guarded" run_end_vars,
              mk_eq (named "fin" run_end_vars, ``asm_opt_finalizer``)));
fun drop_code_end_line t =
  if is_conj t andalso is_code_end_line (fst (dest_conj t)) then drop_code_end_line (snd (dest_conj t))
  else if is_comb t then mk_comb (drop_code_end_line (rator t), drop_code_end_line (rand t))
  else if is_abs t then let val (v, b) = dest_abs t in mk_abs (v, drop_code_end_line b) end
  else t;

val () =
  let val (vs, b) = strip_forall run_end_wide
      val (h, c) = dest_imp b
      val (h0, c0) = dest_imp run_end_body
      val hs = strip_conj h
      val hs0 = strip_conj h0
      val removed_end = List.drop (hs0, length hs0 - 5)
      val stored_names = map (fst o dest_var) run_end_vars
      val gone = List.filter (fn n => not (List.exists (fn v => fst (dest_var v) = n) vs)) stored_names
      val label_premise = List.nth (hs0, 4)
      val stored_visit = List.nth (hs0, 6)
      val kept_plain = List.take (hs0, 4) @ [List.nth (hs0, 5)]
  in if ListPair.all (fn (a, b) => aconv a b) (List.take (hs, 5), kept_plain)
     then print "run_end_wide: HYPOTHESES 1-5 aconv THE STORED HYPOTHESES 1-4 AND 6 (SHAPE, PLAN, EOM, FMP, JOINT TRACE)\n"
     else raise Fail "run_end_wide plain hyps";
     if aconv (List.nth (hs, 5)) (drop_code_end_line stored_visit) andalso not (aconv stored_visit (List.nth (hs, 5)))
     then print "run_end_wide: HYPOTHESIS 6 aconv THE STORED PER-VISIT HYPOTHESIS WITH ITS CODECOPY-BOUND CONJUNCT REMOVED\n"
     else raise Fail "run_end_wide per-visit";
     if length hs = 7 then print "run_end_wide: HYPOTHESIS 7 IS THE WIDENED END; NOTHING ELSE\n" else raise Fail "run_end_wide count";
     if aconv c (fst (dest_conj c0)) then print "run_end_wide: CONCLUSION aconv THE STORED CONCLUSION'S FIRST CONJUNCT\n"
     else raise Fail "run_end_wide concl";
     print ("run_end_wide: BINDERS GONE: " ^ String.concatWith " " gone ^ "\n");
     print ("run_end_wide: STORED HYPOTHESES GONE: the label premise (" ^ term_to_string label_premise ^
            "), the per-visit CODECOPY-bound conjunct, and the five end hypotheses:\n" ^
            String.concatWith "\n" (map (fn t => "  " ^ term_to_string t) removed_end) ^ "\n");
     print ("run_end_wide: THE WIDENED END:\n  " ^ term_to_string (List.last hs) ^ "\n");
     closed_line "run_end_wide" run_end_wide;
     print_text "joint_trace_run_end_gives_codegen_guards, restated (run_end_wide)" run_end_wide
  end;

fun wide_end_concl label t =
  let val (vs, b) = strip_forall t
      val c = snd (dest_imp b)
      val (wvs, wb) = strip_forall run_end_wide
      val wide = List.last (strip_conj (fst (dest_imp wb)))
      val names = ["vs0", "C", "evs", "q0", "qs", "eom"]
      val inst = map (fn n => named n wvs |-> named n vs) names
  in if aconv c (subst inst wide)
     then print (label ^ ": CONCLUSION IS run_end_wide'S WIDENED END, IN THE SAME VARIABLES\n")
     else raise Fail (label ^ ": conclusion");
     closed_line label t;
     print_text label t
  end;

(* (iv) Coverage at a stop that is not an end: every raw-reachable state is
   a visit at or below the stop, or ends a trace that runs on past the
   stop and agrees with it there (the agreement of
   cut_joint_trace_execution_agrees, jointRequestCut). *)
val coverage_past_stop = ``
  !vs0 C q0 evs qs q g j t.
    EVERY wf_function C.ctx_functions /\
    joint_trace vs0 C q0 evs qs q /\ raw_reachable vs0 C g j t ==>
    (?n stk PG G tn oms om hs h.
       n <= LENGTH evs /\ EL n (q0::qs) = JointConfig stk PG G tn g j t oms om hs h) \/
    (?r0 fs rs stk PG G tn oms om hs h.
       joint_trace vs0 C r0 fs rs (JointConfig stk PG G tn g j t oms om hs h) /\
       LENGTH evs < LENGTH fs /\
       (case (q,EL (LENGTH evs) (r0::rs)) of
         (JointConfig a _ _ _ f i u _ _ _ _,
          JointConfig b _ _ _ f' i' u' _ _ _ _) =>
            MAP (\fr. (fr.cf_fn,fr.cf_inst,fr.cf_state)) a =
            MAP (\fr. (fr.cf_fn,fr.cf_inst,fr.cf_state)) b /\
            f = f' /\ i = i' /\ u = u'))``;
val () = closed_line "coverage_past_stop" coverage_past_stop;
val () = print_text "coverage past a stop (coverage_past_stop)" coverage_past_stop;

(* (i) The halting or erroring end. *)
val run_end_halting_or_error = Term [QUOTE ("\
\  !h hs om oms s inst fn tn G PG stk qs evs q0 vs0 eom cpl C.\n\
\    o1_ctx_shape C /\\ generate_context_plan C = SOME cpl /\\\n\
\    max_live_eom C = SOME eom /\\ vs0.vs_initial_fmp = n2w cpl.cp_initial_fmp /\\\n\
\    joint_trace vs0 C q0 evs qs (JointConfig stk PG G tn fn inst s oms om hs h) /\\\n\
\    inst.inst_opcode <> INVOKE /\\\n\
\    ((?u. step_inst 0 C inst s = Halt u) \\/ (?ex u. step_inst 0 C inst s = Abort ex u) \\/\n\
\     (?err. step_inst 0 C inst s = Error err)) /\\\n\
\    ((~is_terminator inst.inst_opcode \\/ MEM inst.inst_opcode [RETURN; REVERT]) ==>\n\
\      source_memory_reads_disjoint cpl inst s /\\\n\
\      context_source_memory_writes_disjoint cpl inst s) ==>\n" ^ wide_end_s)];
val () = wide_end_concl "run_end_halting_or_error" run_end_halting_or_error;
val () =
  let val hs0 = strip_conj (fst (dest_imp run_end_body))
      val removed = List.drop (hs0, length hs0 - 5)
      val hs = strip_conj (fst (dest_imp (snd (strip_forall run_end_halting_or_error))))
      val kept = [List.nth (removed, 0), List.nth (removed, 3)]
      val dropped = [List.nth (removed, 2), List.nth (removed, 4)]
  in if List.all (fn r => List.exists (aconv r) hs) kept andalso
        not (List.exists (fn d => List.exists (aconv d) hs) dropped)
     then print "run_end_halting_or_error: KEEPS THE STORED END'S INVOKE AND GUARD LINES; ITS HALTING LINE GAINS THE ERROR DISJUNCT; THE NOT-IN-A-FORWARDING LINE AND THE CODECOPY BOUND ARE DROPPED\n"
     else raise Fail "halting supplier end lines"
  end;

(* (ii) The decode read stop. *)
val run_end_decode_read_stop = Term [QUOTE ("\
\  !h hs om oms s inst fn tn G PG stk qs evs q0 vs0 eom C.\n\
\    o1_ctx_shape C /\\\n\
\    joint_trace vs0 C q0 evs qs (JointConfig stk PG G tn fn inst s oms om hs h) /\\\n\
\    decode_read_at fn inst s ==>\n" ^ wide_end_s)];
val () = wide_end_concl "run_end_decode_read_stop" run_end_decode_read_stop;

(* (iii) The revert forwarding stop. *)
val run_end_forwarding_stop = Term [QUOTE ("\
\  !h hs om oms s inst fn tn G PG stk qs evs q0 vs0 eom C.\n\
\    o1_ctx_shape C /\\\n\
\    joint_trace vs0 C q0 evs qs (JointConfig stk PG G tn fn inst s oms om hs h) /\\\n\
\    in_revert_forward fn s ==>\n" ^ wide_end_s)];
val () = wide_end_concl "run_end_forwarding_stop" run_end_forwarding_stop;

(* (v) The forwarding suffix: joint_trace_decode_read_suffix
   (jointRequestCut) with the forwarding pair in place of the decode read.
   decode_suffix_s is that theorem's statement, byte for byte; the twin is
   it with exactly two text replacements. *)
val decode_suffix_s = "\
\  !j k. joint_trace vs0 C q0 es qs q /\\ k <= j /\\ j <= LENGTH es /\\\n\
\  ALL_DISTINCT (fn_labels fn) /\\\n\
\  EL k (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\\\n\
\  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\\\n\
\  decode_read_at fn inst s ==>\n\
\  ?stk' PG' G' tn' inst' s' oms' om' hs' h'.\n\
\    EL j (q0::qs) = JointConfig stk' PG' G' tn' fn inst' s' oms' om' hs' h' /\\\n\
\    lookup_block s'.vs_current_bb fn.fn_blocks = SOME bb /\\\n\
\    (decode_read_at fn inst' s' \\/\n\
\     pure_decode_run (DROP s'.vs_inst_idx bb.bb_instructions) s')";
val decode_hyp_s = "decode_read_at fn inst s ==>";
val forward_hyp_s = "in_revert_forward fn s ==>";
val decode_disj_s = "(decode_read_at fn inst' s' \\/\n\
\     pure_decode_run (DROP s'.vs_inst_idx bb.bb_instructions) s')";
val forward_disj_s = "(in_revert_forward fn s' \\/\n\
\     ?a b. revert_forward_pair bb a b /\\ a < s'.vs_inst_idx /\\ s'.vs_inst_idx < b)";
fun replace_once label old new text =
  let val n = size old
      fun from i = if i + n > size text then NONE
                   else if String.substring (text, i, n) = old then SOME i else from (i + 1)
  in case from 0 of
         NONE => raise Fail (label ^ ": no match")
       | SOME i => if isSome (from (i + 1)) then raise Fail (label ^ ": matches twice")
                   else String.substring (text, 0, i) ^ new ^ String.extract (text, i + n, NONE)
  end;
val forward_suffix_s = replace_once "disjunction" decode_disj_s forward_disj_s
                         (replace_once "hypothesis" decode_hyp_s forward_hyp_s decode_suffix_s);
val decode_suffix_stored = concl jointRequestCutTheory.joint_trace_decode_read_suffix;
val () = if aconv (Term [QUOTE decode_suffix_s]) decode_suffix_stored
         then print "joint_trace_forward_suffix: THE DECODE TEXT COPIED HERE IS aconv joint_trace_decode_read_suffix'S STORED STATEMENT\n"
         else raise Fail "decode suffix copy";
val joint_trace_forward_suffix = close_tm (Term [QUOTE forward_suffix_s]);
val () = print ("joint_trace_forward_suffix: ITS TEXT IS THE DECODE TEXT WITH EXACTLY TWO REPLACEMENTS, EACH MATCHING ONCE:\n" ^
                "  HYPOTHESIS  " ^ decode_hyp_s ^ "  ->  " ^ forward_hyp_s ^ "\n" ^
                "  CONCLUSION  " ^ decode_disj_s ^ "\n          ->  " ^ forward_disj_s ^ "\n");
val () =
  let val hs_d = strip_conj (fst (dest_imp (snd (strip_forall decode_suffix_stored))))
      val hs_f = strip_conj (fst (dest_imp (snd (strip_forall (snd (strip_forall joint_trace_forward_suffix))))))
  in if length hs_d = length hs_f andalso
        ListPair.all (fn (a, b) => aconv a b) (List.take (hs_d, length hs_d - 1), List.take (hs_f, length hs_f - 1))
     then print "joint_trace_forward_suffix: SAME HYPOTHESES AS THE DECODE TWIN EXCEPT THE LAST; NO NEW HYPOTHESIS\n"
     else raise Fail "forward suffix hyps"
  end;
val () = closed_line "joint_trace_forward_suffix" joint_trace_forward_suffix;
val () = print_text "joint_trace_forward_suffix" joint_trace_forward_suffix;
