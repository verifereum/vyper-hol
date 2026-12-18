(* Scratch check of the H8 application under the Boolean instance of the
   accepted selected-replay statement. *)
Theory guardGasLinkApplicationText
Ancestors
  e2eRequestCutDefs e2eDefs vfmAccountFrame vyperStorageFootprint
  vyperInterpreter vyperState vyperStorageBackend vfmState vfmContext
  callTraceFrameProvenance callTraceFrame callTrace guardReentryCode guardReentryAccounts
  guardPushProjections immutableSectionRel vfmExecution vfmExecutionProp
  e2eCorrectness e2eComposition e2eProducers frameOutcome callGuardGasLinkProof
  e2eOptEntry immutableCodeLayout ownSymSrcUnit o1PipelineCompose
  asmFrameRel unitTransformDefs guardCompilerReadingsDirect
  guardTerminalBackend guardSourceAlignment asmOptimizer asmOptNonemptyFinalizer
  vfmAccountDeletion e2eEntry
  vyperCallFiniteStorageSupport guardRequestCutAlignment loweringCalldataCorrect
  callRawVariant sourceUnitExecution vyperLoweringCorrect gasSummary
  stackPlanGen
  vfmDecreasesGas relation pair arithmetic list
  gasFocusPacketPipelineStages dftGasOracleDefs dftFinitePacket createHaltDefs
  gasMaskProjection gasEvents gasExplicitSites s1RequestPrefix
  venomState sorting
Libs
  stepInstBaseLib

val _ = Parse.hide "tops";

Triviality guard_frame_runtime_nonempty:
  vyper_frame_staging fin policy tops runtime_bc am tx es ==>
  runtime_bc <> []
Proof
  strip_tac >> fs[vyper_frame_staging_def, accepted_finalizers_def]
  >- (gvs[] >> metis_tac[compile_vyper_runtime_nonempty]) >>
  gvs[] >> drule compile_vyper_runtime_phases_asm_opt >> strip_tac >>
  gvs[] >> metis_tac[codegen_assembly_finalizer_nonempty]
QED

val replay_text = ``
  o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
  o1_source_unit_ok unit /\ unit_entry_no_params unit /\
  unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\
  o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\
  code_layout_valid vs0 /\
  unit_shape_ok out.po_unit /\
  generate_context_plan out.po_unit.cu_context = SOME cpl /\
  codegen_assembly rpolicy out.po_unit = SOME prog /\
  fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
  (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
             ~MEM (Label "code_end") inst.inst_operands) /\
  LENGTH vs0.vs_data_section < dimword (:256) DIV 2 /\
  (fin = asm_opt_finalizer ==>
     label_flow_own_ok unit.cu_context /\
     EVERY (\ds. EVERY (\di. case di of DataBytes _ => T | DataLabel _ => F)
                       ds.ds_items) unit.cu_data_segment /\
     ((?fn inst. MEM fn unit.cu_context.ctx_functions /\
                 MEM inst (fn_insts fn) /\
                 MEM (Label "runtime_begin") inst.inst_operands) ==>
      EXISTS (\ds. ds.ds_label = "runtime_begin") unit.cu_data_segment)) /\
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
  fmp_variant_room (SOME fmp) out.po_unit.cu_context vs0 /\
  w2n fmp < 2 ** 254 /\
  unit_alloca_budget unit.cu_context +
    32 * ctx_dload_count unit.cu_context <= w2n fmp /\
  (!gs. ?D f extra.
    dead_wf D /\
    (!fn inst s.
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
      (!D.
        (?fr. terminates (run_context fr unit.cu_context
           (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>))) /\
        dead_wf D /\
        o1_pre_walk_inv D unit.cu_context
          (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
        (fin = asm_opt_finalizer ==>
           mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
                     s.vs_code = vs0.vs_code /\ s.vs_data_section = vs0.vs_data_section)
             unit.cu_context (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>)) ==>
        (((?orc.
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
                      Abort ExHalt_abort u))) /\
        ((!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
           ~MEM (Label "runtime_begin") inst.inst_operands) ==>
        ctx_sim D unit.cu_context out.po_unit.cu_context
          (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) vs0 /\
        (!fuel fuel' post tpost.
           run_context fuel unit.cu_context
             (vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>) = Abort Revert_abort post /\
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
                     Abort ExHalt_abort u))))) /\
      (!D k vs fn inst s fuel s'.
        (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
           ~MEM (Label "runtime_begin") inst.inst_operands) /\
        vs = (vs0 with <|vs_gas_readings := raw ++ [0w];
                         vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
        dead_wf D /\ raw_safe_rq_upto D 0 k unit.cu_context vs /\
        raw_reachable vs unit.cu_context fn inst s /\
        inst.inst_opcode <> INVOKE /\ LENGTH s.vs_requests = k /\
        step_inst fuel unit.cu_context inst s = OK s' /\
        k < LENGTH s'.vs_requests ==>
        ((?fn' inst' t fuel' t'.
           raw_reachable vs0 out.po_unit.cu_context fn' inst' t /\
           inst'.inst_opcode <> INVOKE /\ LENGTH t.vs_requests = k /\
           step_inst fuel' out.po_unit.cu_context inst' t = OK t' /\
           k < LENGTH t'.vs_requests /\
           request_agree_except D (EL k s'.vs_requests) (EL k t'.vs_requests) /\
           t.vs_outcomes = s.vs_outcomes) \/
         k < LENGTH (call_requests es0) /\
         request_agree_except D (EL k s'.vs_requests) (EL k (call_requests es0)) /\
         s.vs_outcomes <> [] /\
         MEM (EL k (call_requests es0), HD s.vs_outcomes) (call_trace es0)) /\
        ctx_rq_upto D k unit.cu_context out.po_unit.cu_context vs vs0 /\
        (?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
          (!q0 evs qs qlast j stk PG G tn fn inst s oms om hs h.
             joint_trace vs0 out.po_unit.cu_context q0 evs qs qlast /\
             j <= LENGTH evs /\
             EL j (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
             request_cut k s /\ ~in_static_abort_prefix fn s /\
             (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
                i < j /\ EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ==>
                lowered_mem_ok eom (w2n s1.vs_initial_fmp) out.po_unit.cu_context fn1 inst1 s1) ==>
             lowered_mem_ok eom (w2n s.vs_initial_fmp) out.po_unit.cu_context fn inst s \/
             ?pad. create_halt_exempt (lowered_mem_fact eom out.po_unit.cu_context) fn
               (s with <|vs_gas_readings := s.vs_gas_readings ++ pad;
                         vs_outcomes := TAKE (k - LENGTH s.vs_requests) s.vs_outcomes|>)) /\
          (!q0 evs qs qlast j stk PG G tn fn inst s oms om hs h.
             joint_trace vs0 out.po_unit.cu_context q0 evs qs qlast /\
             j <= LENGTH evs /\
             EL j (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
             request_cut k s /\ ~in_static_abort_prefix fn s /\
             (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
                i < j /\ EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ==>
                lowered_mem_ok eom (w2n s1.vs_initial_fmp) out.po_unit.cu_context fn1 inst1 s1) ==>
             code_end_offset_ok (\c fn' inst' u. fn' = fn /\ inst' = inst /\ u = s) out.po_unit.cu_context)))
``;

val replay_variables =
  ["rpolicy", "unit", "out", "vs0", "cpl", "prog", "fin", "prog'", "es0",
   "nm", "entryfn", "lbl", "fmp", "markf", "lo", "project", "result", "final",
   "pre", "t", "t'", "stage"];
fun replay_var name =
  valOf (List.find (fn v => fst (dest_var v) = name) (free_vars replay_text));
val (_, project_result) = dom_rng (type_of (replay_var "project"));
val replay_text_closed = Term.inst [project_result |-> bool]
  (list_mk_forall (map replay_var replay_variables, replay_text));

Theorem call_guard_gas_link:
  ^replay_text_closed ==> call_guard_gas_link_stmt
Proof
  disch_tac >>
  rewrite_tac[call_guard_gas_link_stmt_def] >>
  rpt gen_tac >> strip_tac >>
  `fin IN accepted_finalizers /\
   (?deploy_bc. compile_vyper fin policy tops = SOME (deploy_bc,runtime_bc)) /\
   supported_program tops /\ source_typing_ok tops am tx /\
   call_state_rel tops runtime_bc am tx es` by
    fs[vyper_call_staging_def, vyper_frame_staging_def] >>
  pop_assum strip_assume_tac >>
  drule_all guard_runtime_phases >>
  disch_then (qx_choosel_then
    [`rpolicy`, `unit`, `out`, `prog`, `prog'`, `cplan`] strip_assume_tac) >>
  drule_all_then strip_assume_tac call_source_focus_setup >>
  rename1 `lookup_function "__entry" unit.cu_context.ctx_functions = SOME func` >>
  qabbrev_tac `vs0 = opt_entry_state_own prog prog' cplan es` >>
  qabbrev_tac `txp = tx with code := vs0.vs_code` >>
  `vs0 = opt_entry_state_own prog prog' cplan es /\ txp = tx with code := vs0.vs_code` by
    simp[Abbr `vs0`, Abbr `txp`] >>
  pop_assum strip_assume_tac >>
  mp_tac (Q.INST [`tops` |-> `tops`, `rpolicy` |-> `rpolicy`,
    `unit` |-> `unit`, `out` |-> `out`, `cplan` |-> `cplan`, `prog` |-> `prog`,
    `prog'` |-> `prog'`, `es` |-> `es`] raw_fmp_choice_own_room) >>
  impl_tac >- asm_rewrite_tac[] >>
  qpat_assum `vs0 = opt_entry_state_own prog prog' cplan es`
    (fn eq => disch_then (qx_choose_then `fmp`
      (strip_assume_tac o REWRITE_RULE [GSYM eq]))) >>
  `w2n vs0.vs_initial_fmp <= w2n fmp` by
    fs[o1PassContractTheory.fmp_variant_room_def] >>
  `call_state_rel tops (assemble prog') am tx es /\
   vyper_call_staging fin policy tops (assemble prog') am tx ret es` by fs[] >>
  pop_assum strip_assume_tac >>
  `assemble prog' <> []` by
    (qpat_assum `vyper_call_staging _ _ _ (assemble prog') _ _ _ _`
       (ACCEPT_TAC o MATCH_MP guard_frame_runtime_nonempty o CONJUNCT1 o
        REWRITE_RULE [vyper_call_staging_def])) >>
  qspecl_then [`tops`, `prog`, `prog'`, `am`, `tx`, `es`, `cplan`]
    mp_tac opt_entry_asm_rels_own >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `vs0 = opt_entry_state_own _ _ _ _`
    (fn eq => disch_then (strip_assume_tac o REWRITE_RULE [GSYM eq])) >>
  `code_layout_valid vs0` by metis_tac[opt_entry_code_layout_valid_own] >>
  `o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp` by
    simp[Abbr `vs0`, opt_entry_state_own_def, entry_venom_state_def,
         o1_initial_state_ok_def, init_venom_state_def] >>
  `initial_venom_state_rel tops am txp vs0` by
    metis_tac[opt_entry_initial_venom_state_rel_own] >>
  `source_typing_ok tops am txp` by
    metis_tac[opt_entry_own_txp_identity] >>
  `LENGTH (call_trace es) < 2 ** 64` by fs[vyper_call_staging_def] >>
  drule_all guard_source_marks >>
  disch_then (qx_choose_then `shadow_ctx` assume_tac) >>
  (* Instantiate prefix_ok with the selected source trace certificate. *)
  qpat_assum `!vs. raw_variant fmp vs vs0 ==> _`
    (mp_tac o HO_MATCH_MP
      (CONV_RULE
        (LAND_CONV (REPEATC (REWR_CONV CONJ_ASSOC) THENC REWR_CONV CONJ_COMM)
         THENC REWR_CONV (GSYM AND_IMP_INTRO)) call_marked_focus_family)) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `markf` assume_tac) >>
  `fn_entry_label func = SOME "__entry"` by
    (qpat_assum `!gs. source_unit_execution_correct_with _ _ _ _ _ _ _ _ /\ _`
       (mp_tac o REWRITE_RULE [source_unit_execution_correct_with_def] o
        CONJUNCT1 o Q.SPEC `[]`) >>
     disch_then (qx_choosel_then [`cf`, `shadow_cf`] strip_assume_tac) >>
     `cf = func` by fs[] >> fs[]) >>
  mp_tac (Q.SPECL [`tops`, `rpolicy`, `unit`] lower_vyper_runtime_unit_sym_src_ok_own) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `LENGTH vs0.vs_data_section < dimword (:256) DIV 2` by
    (irule data_section_length_bound >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexists_tac `assemble prog'` >>
     asm_rewrite_tac[]) >>
  `fin = asm_opt_finalizer ==>
    label_flow_own_ok unit.cu_context /\
    EVERY (\ds. EVERY (\di. case di of DataBytes _ => T | DataLabel _ => F)
                      ds.ds_items) unit.cu_data_segment /\
    ((?fn inst. MEM fn unit.cu_context.ctx_functions /\
                MEM inst (fn_insts fn) /\
                MEM (Label "runtime_begin") inst.inst_operands) ==>
     EXISTS (\ds. ds.ds_label = "runtime_begin") unit.cu_data_segment)` by
    (disch_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  (* Replay the selected requests with this artifact chain and mark family. *)
  mp_tac (Q.SPECL [`rpolicy`, `unit`, `out`, `"__entry"`]
    (Q.GENL [`rp`, `unit`, `out`, `nm`] focus_packet_pipeline_stages)) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`pre`, `supply`, `supply'`, `stage`] strip_assume_tac) >>
  Q.ISPECL_THEN
    [`rpolicy`, `unit`, `out`, `vs0`, `cplan`, `prog`, `fin`, `prog'`, `es`,
     `"__entry"`, `func`, `"__entry"`, `fmp`, `markf`, `0`,
     `\key. key IN gas_explicit_sites unit.cu_context shadow_ctx`,
     `r`, `es'`, `pre`, `supply`, `supply'`, `stage`] mp_tac
    (ASSUME replay_text_closed) >>
  impl_tac
  >- (BETA_TAC >> asm_rewrite_tac[asm_frame_rel_tail_nil] >> gen_tac >>
      qpat_assum `!gs. source_unit_execution_correct_with _ _ _ _ _ _ _ _ /\ _`
        (qx_choosel_then [`D`, `fuel`, `extra`] strip_assume_tac o
         CONJUNCT2 o CONJUNCT2 o Q.SPEC `gs`) >>
      qexistsl_tac [`D`, `fuel`, `extra`] >>
      qpat_x_assum `vs0 = opt_entry_state_own _ _ _ _` SUBST_ALL_TAC >>
      pure_rewrite_tac[venom_state_fupdcanon] >>
      qpat_assum `MAP _ (gas_events_blocks _ _ _ _) = _`
        (fn th => asm_rewrite_tac [REWRITE_RULE [venom_state_fupdcanon] th])) >>
  disch_then (qx_choosel_then [`raw_slots`, `sites`, `unused`] strip_assume_tac) >>
  rewrite_tac[gas_readings_rel_def] >>
  Q.ISPECL_THEN
    [`sites`, `\key. key IN gas_explicit_sites unit.cu_context shadow_ctx`,
     `raw_slots`, `unused`, `gas_readings es`, `markf`]
    (match_mp_tac o BETA_RULE) gas_mask_projection_padded >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qx_gen_tac `raw` >> strip_tac >>
  qpat_x_assum `!raw. LIST_REL _ raw_slots raw ==> _` (qspec_then `raw` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qx_gen_tac `suffix` >> BETA_TAC >>
  (* Use this one padded state and its marks in both callbacks. *)
  qabbrev_tac `vs = vs0 with <|vs_gas_readings := raw ++ [0w]; vs_fmp := fmp; vs_initial_fmp := fmp|>` >>
  qabbrev_tac `marks = markf (raw ++ [0w])` >>
  `raw_variant fmp vs vs0` by
    (qunabbrev_tac `vs` >>
     simp[NoAsms, o1PassContractTheory.raw_variant_def,
          o1PassContractTheory.gas_variant_def, venom_state_component_equality]) >>
  qpat_assum `!gs. source_unit_execution_correct_with _ _ _ _ _ _ _ _ /\ _`
    (mp_tac o Q.SPEC `raw ++ [0w]`) >>
  qpat_assum `Abbrev (marks = _)` (fn th =>
    qpat_assum `Abbrev (vs = _)` (fn st =>
      rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th),
                   GSYM (REWRITE_RULE [markerTheory.Abbrev_def] st)])) >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac (K all_tac))) >>
  `source_unit_execution_correct_at marks tops ret am txp unit vs` by
    (rewrite_tac[source_unit_execution_correct_at_def] >>
     qexists_tac `shadow_ctx` >> first_assum ACCEPT_TAC) >>
  `!H:(bool # bytes32 # type_value) list # num list.
     dead_wf (cx_dead H (initial_evaluation_context am.sources am.layouts txp NONE))` by
    (gen_tac >> simp[NoAsms, cx_dead_def, initial_evaluation_context_def] >>
     MATCH_ACCEPT_TAC
       (SIMP_RULE (srw_ss()) [external_call_dead_def]
         (Q.INST [`src` |-> `(INL NoneV, am, [])`] external_call_dead_wf))) >>
  qexistsl_tac [`rpolicy`, `unit`, `out`, `prog`, `prog'`, `cplan`,
                `fmp`, `vs`, `marks`, `suffix`] >>
  conj_tac >- simp[Abbr `vs`] >>
  `tx.target = txp.target` by simp[Abbr `txp`] >>
  qpat_x_assum `vs0 = opt_entry_state_own _ _ _ _` (fn eq => PURE_REWRITE_TAC [GSYM eq]) >>
  qpat_x_assum `txp = _` (fn eq => PURE_REWRITE_TAC [GSYM eq]) >>
  asm_rewrite_tac[] >>
  conj_tac
  >- (qx_gen_tac `H` >> strip_tac >>
      drule_all call_focus_callback_inputs >> strip_tac >>
      qpat_assum `!D. (?fr. terminates _) /\ _ ==> _`
        (qspec_then `cx_dead H (initial_evaluation_context am.sources am.layouts txp NONE)` mp_tac) >>
      qpat_assum `Abbrev (vs = _)` (fn eq =>
        rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] eq)]) >>
      impl_tac
      >- (conj_tac
          >- (qexists_tac `fr` >> first_assum ACCEPT_TAC) >>
          conj_tac >- first_assum ACCEPT_TAC >>
          conj_tac >- first_assum ACCEPT_TAC >>
          disch_tac >>
          `vs.vs_code = vs0.vs_code /\ vs.vs_data_section = vs0.vs_data_section` by
            simp[Abbr `vs`] >>
          qpat_assum `vs.vs_code = _` (fn code =>
            qpat_assum `vs.vs_data_section = _` (fn data =>
              qpat_assum `mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\ _) _ vs`
                (ACCEPT_TAC o REWRITE_RULE [code, data])))) >>
      disch_then (mp_tac o CONJUNCT2) >> asm_rewrite_tac[]) >>
  match_mp_tac (Q.INST [`es0` |-> `es`] guard_selected_request_replay) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!D k vs fn inst s fuel s'. _` (mp_tac o Q.SPECL
    [`cx_dead (H:(bool # bytes32 # type_value) list # num list)
        (initial_evaluation_context am.sources am.layouts txp NONE)`,
     `k`, `vs`, `fn`, `inst`, `s`, `fuel`, `s'`]) >>
  impl_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- simp[Abbr `vs`] >>
      conj_tac
      >- (qpat_assum `!H. dead_wf (cx_dead H _)`
            (qspec_then `(H:(bool # bytes32 # type_value) list # num list)` ACCEPT_TAC)) >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

val _ = if aconv (snd (dest_imp (concl call_guard_gas_link))) ``call_guard_gas_link_stmt``
        then print "call_guard_gas_link aconv true\n"
        else raise Fail "call_guard_gas_link text differs";
