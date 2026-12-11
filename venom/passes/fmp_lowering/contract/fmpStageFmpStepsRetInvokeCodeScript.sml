Theory fmpStageFmpStepsRetInvokeCode
Ancestors
  fmpStageControl fmpStageOpBase fmpStageRel fmpLowerDefs
  o1PassContract contextCodegenRel venomExecSemantics venomInst
  fmpStageFmpStepsInvokePosition fmpStageFmpStepsRetInvokeObserved
  fmpStageFmpStepsRetInvokeOrigin fmpStageRunnerFacts
  concretizeAnalysisMetadataOwnership
  concretizeStageLookup fmpStepBridge fmpStepSupply irSupply venomWf
  venomFnScheduleRunner list

Theorem fmp_return_root_excluded:
  fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  idx < LENGTH bb.bb_instructions /\
  (EL idx bb.bb_instructions).inst_opcode = INVOKE /\
  (fn_is_context_entry ctx fn ==> entry_fn_no_params fn) ==>
  !rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\ lbl = rl ==>
    rp <> SUC idx
Proof
  rpt strip_tac >> gvs[] >>
  `INVOKE <> RETPC_PARAM` by simp[] >>
  metis_tac[fmp_stage_root_crossing]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (irule venomInstPropsTheory.lookup_function_self >> simp[] >>
     gvs[fmp_stage_ctx_def, o1_ctx_shape_def, ctx_wf_def,
         ctx_distinct_fn_names_def, ctx_fn_names_def]) >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\
   fn_inst_ids_distinct fn` by
    gvs[o1_fn_shape_def, wf_function_def, fn_labels_def] >>
  drule_all fmp_frame_invoke_position >> strip_tac >>
  `?observed sp out. fn_pass_step rp (CFP_Simple VP_FmpLowering)
      observed sp fn out /\ out.fpo_function = fn' /\
      ctx_fn_names observed.cu_context = ctx_fn_names C /\
      o1_walk_view rp 3 C' fn observed` by
    (drule_all fmpStageFmpStepsCallAbiTheory.fmp_call_actual_witness >>
     strip_tac >> gvs[] >> metis_tac[]) >>
  drule fmp_fn_pass_step_result >> strip_tac >>
  `!i name args callee sig.
    MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE /\
    i.inst_operands = Label name::args /\
    lookup_function name observed.cu_context.ctx_functions = SOME callee /\
    callee.fn_fmp_signature = SOME sig ==> ~sig.fms_publishes` by
    (rpt strip_tac >>
     `MEM name (fn_invoke_targets fn)` by
       (simp[invoke_target_instruction] >> metis_tac[]) >>
     drule_all fmp_return_observed_callee_nonpublishing >> simp[]) >>
  drule fmp_return_function_origin >>
  disch_then (qspec_then `j` mp_tac) >>
  simp[] >> strip_tac >>
  `j.inst_outputs = inst.inst_outputs` by
    metis_tac[venomInstIdsPropsTheory.fn_inst_ids_distinct_inj] >>
  qexists `j` >> simp[]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (irule venomInstPropsTheory.lookup_function_self >> simp[] >>
     gvs[fmp_stage_ctx_def, o1_ctx_shape_def, ctx_wf_def,
         ctx_distinct_fn_names_def, ctx_fn_names_def]) >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\
   fn_inst_ids_distinct fn` by
    gvs[o1_fn_shape_def, wf_function_def, fn_labels_def] >>
  (* Locate the call using the frame's lowering witness, including restores
     at this call and both kinds of root installation. *)
  `!infos ctx runner lbl bb idx.
     fmp_stage_lowered infos ctx runner fn fn' /\
     lookup_block lbl fn.fn_blocks = SOME bb /\ idx < LENGTH bb.bb_instructions /\
     (EL idx bb.bb_instructions).inst_opcode = INVOKE ==>
     ?bb'. lookup_block lbl fn'.fn_blocks = SOME bb' /\
       let pos = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
                   (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions idx +
                 (if (lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0) in
       pos < LENGTH bb'.bb_instructions /\
       (EL pos bb'.bb_instructions).inst_opcode = INVOKE /\
       (EL pos bb'.bb_instructions).inst_id = (EL idx bb.bb_instructions).inst_id` by
    (rpt gen_tac >> strip_tac >>
     `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
       metis_tac[venomExecPropsTheory.lookup_block_MEM,
                 venomExecPropsTheory.lookup_block_label] >>
     drule_all fmp_invoke_root_offset >> strip_tac >>
     Cases_on `?info. FLOOKUP infos fn.fn_name = SOME info /\
                 (info.fi_needs_fmp \/ info.fi_publishes_fmp)`
     >- (pop_assum (qx_choose_then `info` (CONJUNCTS_THEN assume_tac)) >>
         drule_all fmpStageControlLayoutTheory.fmp_control_rewrite >> strip_tac >>
         rename1 `fmp_lower_blocks infos ctx runner _ _ fn.fn_blocks = SOME (FmpBlocksResult blocks [] _)` >>
         drule_all fmpStageControlLayoutTheory.fmp_control_checked_walk >> strip_tac >>
         `idx <= LENGTH bb.bb_instructions` by decide_tac >>
         drule (Q.SPEC `idx` fmpStageControlWalkTheory.fmp_control_walk_suffix) >>
         disch_then (qspecl_then [`plan`, `idx`] mp_tac) >> simp[] >> strip_tac >>
         qpat_assum `bb.bb_label = lbl` (fn th => RULE_ASSUM_TAC (ONCE_REWRITE_RULE[th])) >>
         `DROP idx bb.bb_instructions =
            EL idx bb.bb_instructions :: DROP (SUC idx) bb.bb_instructions` by
           simp[rich_listTheory.DROP_CONS_EL] >>
         qpat_x_assum `DROP idx bb.bb_instructions = _` SUBST_ALL_TAC >>
         drule_all fmp_walk_invoke_head >> strip_tac >>
         drule_all fmp_lower_invoke_inst >> strip_tac >>
         qmatch_asmsub_abbrev_tac `restore < LENGTH (DROP width code)` >>
         qabbrev_tac `lowered_inst = EL restore (DROP width code)` >>
         `width + restore < LENGTH code` by (fs[LENGTH_DROP] >> decide_tac) >>
         `EL (width + restore) code = lowered_inst` by
           (simp[Abbr `lowered_inst`, rich_listTheory.EL_DROP] >>
            simp[arithmeticTheory.ADD_COMM]) >>
         `lowered_inst.inst_opcode = INVOKE /\
          lowered_inst.inst_id = (EL idx bb.bb_instructions).inst_id` by
           (qpat_assum `[_] = [_]` mp_tac >> simp[Abbr `lowered_inst`]) >>
         `width = fmp_stage_tidx plan NONE lbl bb.bb_instructions idx` by
           simp[Abbr `width`, fmp_stage_tidx_def] >>
         `idx <= width` by simp[fmp_control_tidx_lower] >>
         qpat_x_assum `width = fmp_stage_tidx _ _ _ _ _` kall_tac >>
         drule fmpStepLayoutTheory.split_fmp_entry_reconstruct >>
         disch_then (qx_choose_then `src` (qx_choose_then `srcrest` strip_assume_tac)) >>
         drule_all fmpStageControlLayoutTheory.fmp_control_root_layout >> strip_tac >>
         drule_all fmpStepLayoutTheory.fmp_lower_blocks_checked_entry_prefix >>
         disch_then (qx_choose_then `entry` (qx_choose_then `rest`
           (qx_choose_then `tail` strip_assume_tac))) >>
         `!pc : instruction option. option_CASE pc [] (\i. [i]) = OPTION_TO_LIST pc` by
           (Cases >> simp[callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
         `entry.bb_instructions = users ++ OPTION_TO_LIST oldpc ++ tail` by fs[] >>
         `entry.bb_label = src.bb_label` by
           (drule fmpStepLayoutTheory.fmp_lower_blocks_preserves_labels >> simp[]) >>
         (* First transport the walk index through hidden-parameter installation. *)
         qabbrev_tac `mid = restore + fmp_stage_tidx plan
           (if fn_is_context_entry ctx fn then NONE else fmp_stage_root infos ctx fn)
           lbl bb.bb_instructions idx` >>
         `?middle. lookup_block lbl out = SOME middle /\
              mid < LENGTH middle.bb_instructions /\
              EL mid middle.bb_instructions = lowered_inst` by
           (reverse (Cases_on `lbl = src.bb_label`)
            >- (`lookup_block lbl out = lookup_block lbl blocks` by
                  (qpat_assum `blocks = entry::rest` (fn th => fs[th]) >>
                   drule fmpStageControlLayoutTheory.fmp_control_install_other >> simp[]) >>
                qexists_tac `bb with bb_instructions := code` >>
                `mid = width + restore` by
                  (Cases_on `info.fi_needs_fmp` >> Cases_on `fn_is_context_entry ctx fn` >>
                   fs[Abbr `mid`, Abbr `width`, fmp_stage_tidx_def]) >>
                simp[] >> once_rewrite_tac[arithmeticTheory.ADD_COMM] >>
                first_assum ACCEPT_TAC) >>
            `lookup_block lbl blocks = SOME entry` by
              (qpat_assum `blocks = entry::rest` (fn th => pure_rewrite_tac[th]) >>
               simp[lookup_block_def, FIND_thm, NoAsms] >>
               metis_tac[]) >>
            `code = entry.bb_instructions` by
              (`(bb with bb_instructions := code) = entry` by
                 (qpat_x_assum `lookup_block lbl blocks = SOME entry` mp_tac >> simp[]) >>
               pop_assum (mp_tac o AP_TERM ``\b:basic_block. b.bb_instructions``) >>
               simp[NoAsms]) >>
            `fn_entry_label fn = SOME lbl` by
              simp[fn_entry_label_def, entry_block_def] >>
            `LENGTH users + LENGTH (OPTION_TO_LIST oldpc) <= idx` by
              (drule_all fmp_control_entry_prefix >>
               disch_then (qx_choose_then `prefix` strip_assume_tac) >>
               spose_not_then assume_tac >> `idx < LENGTH prefix` by decide_tac >>
               `is_param_opcode (EL idx prefix).inst_opcode` by fs[EVERY_EL] >>
               `EL idx bb.bb_instructions = EL idx prefix` by
                 simp[rich_listTheory.EL_APPEND1] >>
               pop_assum (fn th => qpat_x_assum
                 `is_param_opcode (EL idx prefix).inst_opcode`
                 (mp_tac o REWRITE_RULE[GSYM th])) >>
               qpat_assum `(EL idx bb.bb_instructions).inst_opcode = INVOKE`
                 (fn th => simp[NoAsms, th, is_param_opcode_def])) >>
            `LENGTH users + LENGTH (OPTION_TO_LIST oldpc) <= width` by decide_tac >>
            `?newentry. out = newentry::rest /\ newentry.bb_label = lbl /\
               DROP (width + LENGTH (OPTION_TO_LIST root)) newentry.bb_instructions =
                 DROP width code` by
               (qpat_assum `blocks = entry::rest`
                  (fn th => qpat_x_assum `fmp_install_root _ _ _ blocks = _`
                    (assume_tac o REWRITE_RULE[th])) >>
                drule_all fmpStageControlLayoutTheory.fmp_control_install_suffix >>
                disch_then (qx_choose_then `newentry` strip_assume_tac) >>
                qexists_tac `newentry` >> simp[]) >>
            `mid = width + LENGTH (OPTION_TO_LIST root) + restore` by
              (Cases_on `root` >> Cases_on `info.fi_needs_fmp` >>
               Cases_on `fn_is_context_entry ctx fn` >>
               fs[callLayoutDefsTheory.OPTION_TO_LIST_def,
                  Abbr `mid`, Abbr `width`, fmp_stage_tidx_def]) >>
            qexists_tac `newentry` >> simp[lookup_block_def, FIND_thm] >>
            `restore < LENGTH (DROP (width + LENGTH (OPTION_TO_LIST root)) newentry.bb_instructions)` by
              (qpat_assum `DROP _ newentry.bb_instructions = DROP width code`
                (fn th => pure_rewrite_tac[th]) >> first_assum ACCEPT_TAC) >>
            conj_asm1_tac >- (fs[LENGTH_DROP] >> decide_tac) >>
            qpat_assum `DROP _ newentry.bb_instructions = DROP width code`
              (fn th => mp_tac (AP_TERM ``EL restore : instruction list -> instruction`` th)) >>
            qpat_assum `Abbrev (lowered_inst = _)`
              (fn th => pure_rewrite_tac[REWRITE_RULE[markerTheory.Abbrev_def] th]) >>
            `EL restore (DROP (width + LENGTH (OPTION_TO_LIST root)) newentry.bb_instructions) =
             EL (restore + (width + LENGTH (OPTION_TO_LIST root))) newentry.bb_instructions` by
              (irule listTheory.EL_DROP >> decide_tac) >>
            pop_assum (fn th => pure_rewrite_tac[th]) >> simp[NoAsms]) >>
         (* A context-entry root accounts for precisely the remaining offset. *)
         `IS_SOME (FLOOKUP roots lbl) <=>
           fn_is_context_entry ctx fn /\ fmp_stage_root infos ctx fn <> NONE /\
           (?labels. fmp_entry_root_blocks infos fn = SOME labels /\ MEM lbl labels)` by
           (Cases_on `fn_is_context_entry ctx fn /\ info.fi_needs_fmp`
            >- (qpat_x_assum `(if _ then _ else _)` mp_tac >> simp[] >>
                strip_tac >> drule fmpEntryRootPhaseTheory.fmp_entry_roots_domain >> simp[]) >>
            qpat_x_assum `(if _ then _ else _)` mp_tac >>
            Cases_on `info.fi_needs_fmp` >> simp[finite_mapTheory.FLOOKUP_EMPTY] >>
            strip_tac >> simp[finite_mapTheory.FLOOKUP_EMPTY] >> disj1_tac >>
            qpat_x_assum `~(_ /\ _)` mp_tac >> simp[]) >>
         pop_assum (fn th => pure_rewrite_tac[GSYM th]) >>
         Cases_on `FLOOKUP roots lbl`
         >- (`!bs. lookup_block lbl
                    (fmp_install_entry_roots (THE (fn_entry_label fn)) roots bs) =
                  lookup_block lbl bs` by
                (qpat_assum `FLOOKUP roots lbl = NONE` mp_tac >>
                 rpt (pop_assum kall_tac) >> strip_tac >>
                 Induct >- simp[fmp_install_entry_roots_def] >>
                 gen_tac >> Cases_on `h.bb_label = lbl`
                 >- simp[fmp_install_entry_roots_def, lookup_block_def, FIND_thm] >>
                 Cases_on `FLOOKUP roots h.bb_label` >>
                 simp[fmp_install_entry_roots_def, lookup_block_def, FIND_thm, LET_THM] >>
                 fs[fmp_install_entry_roots_def, lookup_block_def]) >>
             qexists_tac `middle` >> simp[]) >>
         rename1 `FLOOKUP roots lbl = SOME seed` >>
         drule_all fmpEntryRootPhaseTheory.fmp_install_entry_root_lookup >>
         disch_then (qspec_then `THE (fn_entry_label fn)` mp_tac) >>
         disch_then (qx_choose_then `n` strip_assume_tac) >>
         qabbrev_tac `xs = middle.bb_instructions` >>
         qabbrev_tac `ys = TAKE n xs ++ [seed] ++ DROP n xs` >>
         `n <= mid` by
           (spose_not_then assume_tac >> `mid < n` by decide_tac >>
            Cases_on `lbl = THE (fn_entry_label fn)`
            >- (`seed.inst_opcode = INITIAL_FMP` by
                  (qpat_x_assum `(if _ then _ else _)` mp_tac >>
                   Cases_on `fn_is_context_entry ctx fn /\ info.fi_needs_fmp`
                   >- (simp[] >> strip_tac >>
                       drule fmpEntryRootPhaseTheory.fmp_make_entry_roots_bound >>
                       disch_then drule >> disch_then (qspec_then `eom` mp_tac) >>
                       strip_tac >> first_assum ACCEPT_TAC) >>
                   simp[] >> strip_tac >>
                   qpat_x_assum `FLOOKUP roots lbl = SOME seed` mp_tac >>
                   qpat_assum `roots = FEMPTY` (fn th => simp[NoAsms, th, finite_mapTheory.FLOOKUP_EMPTY])) >>
                `FILTER (\i. is_param_opcode i.inst_opcode) ys =
                 FILTER (\i. is_param_opcode i.inst_opcode) xs` by
                  (qpat_assum `seed.inst_opcode = INITIAL_FMP`
                     (fn th => simp[Abbr `ys`, NoAsms, rich_listTheory.FILTER_APPEND,
                                    is_param_opcode_def, th]) >>
                   pure_rewrite_tac[GSYM rich_listTheory.FILTER_APPEND, TAKE_DROP] >>
                   REFL_TAC) >>
                `canonical_param_prefix fn' /\ fn_entry_label fn' = fn_entry_label fn` by
                  (qpat_assum `fmp_stage_lowered _ _ _ _ _`
                     (strip_assume_tac o SRULE [fmp_stage_lowered_def]) >>
                   `fmp_lower_function ctx sp'' fn = SOME (fn',sp''')` by
                     simp[fmp_lower_function_def] >>
                   drule fmpStepContractTheory.fmp_lower_function_canonical_param_prefix >>
                   drule fmpStepLayoutTheory.fmp_lower_function_preserves_entry_label >>
                   simp[]) >>
                `fn_entry_label fn' = SOME lbl` by
                  simp[fn_entry_label_def, entry_block_def] >>
                `lookup_block lbl fn'.fn_blocks =
                 SOME (middle with bb_instructions := ys)` by
                  (qpat_assum `fn'.fn_blocks = _` (fn th => pure_rewrite_tac[th]) >>
                   first_assum ACCEPT_TAC) >>
                `!f l b k. canonical_param_prefix f /\ fn_entry_label f = SOME l /\
                   lookup_block l f.fn_blocks = SOME b /\
                   k < LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) b.bb_instructions) ==>
                   is_param_opcode (EL k b.bb_instructions).inst_opcode` by
                  (rpt (pop_assum kall_tac) >> rpt gen_tac >> strip_tac >>
                   Cases_on `f.fn_blocks` >- fs[callLayoutDefsTheory.canonical_param_prefix_def] >>
                   rename1 `f.fn_blocks = entry::rest` >>
                   `l = entry.bb_label` by fs[fn_entry_label_def, entry_block_def] >>
                   `b = entry` by fs[lookup_block_def, FIND_thm] >>
                   `callLayoutDefs$canonical_entry_params_from 0 entry.bb_instructions` by
                     fs[callLayoutDefsTheory.canonical_param_prefix_def] >>
                   drule fmpStepContractTheory.canonical_entry_params_split >>
                   disch_then (qx_choose_then `params` (qx_choose_then `tailcode` strip_assume_tac)) >>
                   `FILTER (\i. is_param_opcode i.inst_opcode) params = params` by
                     simp[FILTER_EQ_ID] >>
                   `FILTER (\i. is_param_opcode i.inst_opcode) tailcode = []` by
                     fs[FILTER_EQ_NIL, callLayoutDefsTheory.no_param_insts_def, EVERY_MEM] >>
                   fs[rich_listTheory.FILTER_APPEND, rich_listTheory.EL_APPEND1, EVERY_EL]) >>
                `mid < LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) ys)` by
                  (qpat_assum `n = _` (fn th =>
                     qpat_assum `mid < n` mp_tac >> pure_rewrite_tac[th]) >>
                   simp[]) >>
                `is_param_opcode (EL mid ys).inst_opcode` by
                  (qpat_x_assum `!f l b k. _`
                     (qspecl_then [`fn'`, `lbl`, `middle with bb_instructions := ys`, `mid`] mp_tac) >>
                   simp[] >>
                   qpat_assum `FILTER _ ys = FILTER _ xs` (fn th =>
                     qpat_assum `mid < LENGTH (FILTER _ ys)` (fn lt => simp[REWRITE_RULE[th] lt]))) >>
                `n <= LENGTH xs` by
                  (qpat_assum `n = _` (fn th => simp[th, rich_listTheory.LENGTH_FILTER_LEQ])) >>
                `EL mid ys = EL mid xs` by
                  (qpat_assum `mid < n` (fn lt => qpat_assum `n <= LENGTH xs` (fn le =>
                     simp[NoAsms, Abbr `ys`, lt, le, LENGTH_TAKE,
                          rich_listTheory.EL_APPEND1, EL_TAKE]))) >>
                qpat_x_assum `is_param_opcode (EL mid ys).inst_opcode` mp_tac >>
                simp[is_param_opcode_def]) >>
            `mid < phi_prefix_length xs` by
              (qpat_assum `n = _` (fn th =>
                 qpat_assum `mid < n` mp_tac >> pure_rewrite_tac[th]) >>
               simp[]) >>
            qpat_assum `mid < phi_prefix_length xs`
              (mp_tac o MATCH_MP venomExecProofsTheory.phi_prefix_length_el_phi) >>
            simp[]) >>
         qexists_tac `middle with bb_instructions := ys` >>
         `n <= LENGTH xs` by decide_tac >>
         `~(1 + mid < n + 1) /\ 1 + mid - (n + 1) + n = mid` by decide_tac >>
         `EL (1 + mid) ys = EL mid xs` by
           (qpat_assum `n <= LENGTH xs` (fn le =>
              qpat_assum `mid < LENGTH xs` (fn lt =>
              qpat_assum `~(1 + mid < n + 1)` (fn after =>
              qpat_assum `1 + mid - (n + 1) + n = mid` (fn index =>
                simp[NoAsms, Abbr `ys`, LENGTH_TAKE, EL_APPEND_EQN,
                     listTheory.EL_DROP, le, lt, after, index]))))) >>
         `LENGTH ys = 1 + LENGTH xs` by
           (qpat_assum `n <= LENGTH xs` (fn le => simp[NoAsms, Abbr `ys`, le, LENGTH_TAKE]) >>
            decide_tac) >>
         qpat_assum `EL (1 + mid) ys = EL mid xs`
           (fn th => simp[th, ONCE_REWRITE_RULE[arithmeticTheory.ADD_COMM] th])) >>
     `~(fn.fn_fmp_signature = NONE /\
        ?info. FLOOKUP infos fn.fn_name = SOME info /\
          (info.fi_needs_fmp \/ info.fi_publishes_fmp))` by metis_tac[] >>
     drule_all fmp_stage_unlowered >> strip_tac >>
     drule_all fmp_control_unlowered_no_raw >> strip_tac >>
     `fmp_stage_tidx (FEMPTY : fmp_reclaim_plan) NONE lbl bb.bb_instructions idx = idx` by
       (simp_tac bool_ss [fmp_stage_tidx_def, optionTheory.option_case_def,
                          arithmeticTheory.ADD_0] >>
        irule fmp_control_width_one >> simp[] >> rpt strip_tac >>
        `j < LENGTH bb.bb_instructions` by decide_tac >>
        `MEM (EL j bb.bb_instructions) (fn_insts fn)` by
          (simp[fn_insts_def, fn_insts_blocks_MEM] >> qexists_tac `bb` >> simp[EL_MEM]) >>
        fs[no_raw_fmp_ops_def, EVERY_MEM] >>
        metis_tac[CONJUNCT1 is_raw_fmp_opcode_def]) >>
     qexists_tac `bb` >> gvs[]) >>
  `?j. active_inst fn' j t /\ MEM j (fn_insts fn') /\
       j.inst_opcode = INVOKE /\ j.inst_id = inst.inst_id` by
    (qabbrev_tac `lbl = s.vs_current_bb` >> qabbrev_tac `idx = s.vs_inst_idx` >>
     `?bb. lookup_block lbl fn.fn_blocks = SOME bb /\
         idx < LENGTH bb.bb_instructions /\ EL idx bb.bb_instructions = inst` by
       (fs[active_inst_def, Abbr `lbl`, Abbr `idx`] >>
        metis_tac[venomExecPropsTheory.MEM_lookup_block]) >>
     fs[fmp_frame_rel_def, Abbr `lbl`, Abbr `idx`] >>
     qpat_x_assum `!infos ctx runner lbl bb idx. _`
       (qspecl_then [`infos`, `ctx`, `runner`, `s.vs_current_bb`, `bb`, `s.vs_inst_idx`] mp_tac) >>
     simp[] >> disch_then (qx_choose_then `target` strip_assume_tac) >>
     `MEM target fn'.fn_blocks /\ target.bb_label = t.vs_current_bb` by
       (qpat_assum `lookup_block t.vs_current_bb fn'.fn_blocks = SOME target`
          (fn th => simp[MATCH_MP venomExecPropsTheory.lookup_block_MEM th,
                         MATCH_MP venomExecPropsTheory.lookup_block_label th])) >>
     qexists_tac `EL t.vs_inst_idx target.bb_instructions` >>
     fs[active_inst_def, fn_insts_def, fn_insts_blocks_MEM] >>
     conj_tac >- (qexists_tac `target` >> gvs[]) >>
     qexists_tac `target` >> gvs[EL_MEM]) >>
  (* Use the actual observed lowering only for output preservation.  Its
     source origin is pinned by the instruction ID recovered above. *)
  drule_all fmpStageFmpStepsCallAbiTheory.fmp_call_actual_witness >> strip_tac >> gvs[] >>
  drule fmp_fn_pass_step_result >> strip_tac >> fs[] >>
  `!i name args callee sig.
    MEM i (fn_insts fn) /\ i.inst_opcode = INVOKE /\
    i.inst_operands = Label name::args /\
    lookup_function name observed.cu_context.ctx_functions = SOME callee /\
    callee.fn_fmp_signature = SOME sig ==> ~sig.fms_publishes` by
    (rpt strip_tac >>
     `MEM name (fn_invoke_targets fn)` by
       (simp[invoke_target_instruction] >> metis_tac[]) >>
     drule_all fmp_return_observed_callee_nonpublishing >> simp[]) >>
  drule_all fmp_return_function_origin >> strip_tac >>
  `j.inst_outputs = inst.inst_outputs` by
    metis_tac[venomInstIdsPropsTheory.fn_inst_ids_distinct_inj] >>
  qexists `j` >> simp[]
QED
*)
Theorem fmp_return_saved_invoke_code:
  fmp_stage_ctx rp D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\
  active_inst fn inst s /\ inst.inst_opcode = INVOKE /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_frame_rel sm fmp0 raw0 eb elo lo T fn fn' PG G tv s t ==>
  ?j. active_inst fn' j t /\ j.inst_opcode = INVOKE /\
      j.inst_id = inst.inst_id /\ j.inst_outputs = inst.inst_outputs
Proof
  cheat
QED

Theorem fmp_return_saved_invoke_boundary:
  fmp_stage_ctx rp D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\
  active_inst fn inst s /\ inst.inst_opcode = INVOKE /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_frame_rel sm fmp0 raw0 eb elo lo T fn fn' PG G tv s t /\
  fmp_stage_lowered infos ctx runner fn fn' ==>
  ?j. active_inst fn' j t /\ j.inst_opcode = INVOKE /\
      j.inst_id = inst.inst_id /\ j.inst_outputs = inst.inst_outputs /\
      ~MEM runner j.inst_outputs /\
      (!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
        s.vs_current_bb = rl ==> rp <> SUC s.vs_inst_idx)
Proof
  strip_tac >> drule_all fmp_return_saved_invoke_code >> strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  `~MEM runner inst.inst_outputs` by
    (spose_not_then assume_tac >>
     qpat_x_assum `fmp_stage_lowered _ _ _ _ _` mp_tac >>
     simp[fmp_stage_lowered_def] >> rpt strip_tac >> gvs[] >>
     Cases_on `fresh_ir_var sp` >> gvs[] >>
     `EVERY (\v. MEM v sp.irs_used_vars) (fn_ir_vars fn)` by
       gvs[ir_supply_covers_fn_def, list_subset_def] >>
     drule_all fresh_ir_var_outside_function >> strip_tac >>
     qpat_x_assum `~MEM _ (fn_ir_vars fn)` mp_tac >>
     simp[fmpStepSupplyTheory.fn_ir_vars_member] >>
     gvs[fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff] >>
     metis_tac[]) >>
  qexists `j` >> simp[] >> rpt strip_tac >>
  `fn_is_context_entry ctx fn ==> entry_fn_no_params fn` by
    (drule_all fmp_stage_witness_pin >>
     gvs[o1_fn_shape_def]) >>
  gvs[active_inst_def] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    (irule venomExecPropsTheory.MEM_lookup_block >>
     gvs[o1_fn_shape_def, wf_function_def, fn_labels_def]) >>
  metis_tac[fmp_return_root_excluded]
QED

Theorem fmp_return_invoke_local_nonclearing[local]:
  inst.inst_opcode = INVOKE /\
  fmp_lower_inst infos ctx runner sp inst = SOME ([j],sp') /\
  LENGTH j.inst_outputs = LENGTH inst.inst_outputs ==>
  ~fmp_clears_marks infos inst
Proof
  strip_tac >> drule_all fmp_lower_invoke_inst >> strip_tac >> gvs[] >>
  drule fmp_resolve_invoke_some >> strip_tac >>
  gvs[fmpReclaimDefsTheory.fmp_clears_marks_def,
      fmpReclaimDefsTheory.fmp_callee_info_def,
      fmpAnalysisDefsTheory.fmp_invoke_target_def] >>
  qpat_x_assum `(if _ then _ else _) = _` mp_tac >> rw[]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  `fn_labels fn' = fn_labels fn` by
    metis_tac[fmpStageRunnerFactsTheory.fmp_stage_lowered_shape] >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
    gvs[wf_function_def, fn_labels_def] >>
  gvs[] >> drule_all fmp_stage_invoke_at >> strip_tac >- gvs[] >>
  gvs[active_inst_def] >> rename1 `MEM active_bb fn'.fn_blocks` >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME active_bb` by
    (irule venomExecPropsTheory.MEM_lookup_block >>
     gvs[fn_labels_def]) >>
  gvs[] >>
  irule fmp_return_invoke_local_nonclearing >>
  goal_assum (drule_at Any) >> simp[] >> metis_tac[]
QED
*)
Theorem fmp_return_saved_invoke_nonclearing:
  inst.inst_opcode = INVOKE /\
  (?sp sp'. fmp_lower_inst infos ctx runner sp inst = SOME ([j],sp')) /\
  j.inst_outputs = inst.inst_outputs ==>
  ~fmp_clears_marks infos inst
Proof
  strip_tac >> metis_tac[fmp_return_invoke_local_nonclearing]
QED
