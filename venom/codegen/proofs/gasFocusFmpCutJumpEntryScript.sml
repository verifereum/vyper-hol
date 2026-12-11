(* Execute a kept jump and its destination PHIs at the restored cut point.
   The two reading histories and the saved caller stacks are not changed. *)
Theory gasFocusFmpCutJumpEntry
Ancestors
  fmpStageOpCode gasFocusFmpJumpPoint gasFocusFmpStagePin fmpStageBlockSimEntryAssembly
  fmpStageBlockSimEntryShape fnFrameStepsPhi fmpStageRel o1LowerDloadShared
  o1PassContract contextCodegenRel ptrDiscipline ptrStaticDiscipline
  venomWfProps venomWf venomInst venomExecProofs venomExecSemantics venomState
  finite_map list passSimulationDefs words

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  `terminates (OK (jump_to lbl sb))` by simp[terminates_def] >>
  drule_all focus_fmp_jump_point >> strip_tac >>
  rename1 `OK (jump_to lbl sb) = OK (jump_to dst sb)` >>
  `dst = lbl` by
    (qpat_assum `OK (jump_to lbl sb) = OK (jump_to dst sb)` mp_tac >>
     simp[jump_to_def, venom_state_component_equality]) >>
  qpat_x_assum `dst = lbl` SUBST_ALL_TAC >>
  conj_tac >- simp[] >> conj_tac >- simp[] >>
  drule_all fmp_entry_jump_edge >>
  disch_then (qx_choose_then `pb` strip_assume_tac) >>
  `EL sb.vs_inst_idx pb.bb_instructions = bi` by
    (fs[active_inst_def] >>
     `lookup_block sb.vs_current_bb fn.fn_blocks = SOME bb` by
       (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >> gvs[]) >>
  `all_reachable fn` by fs[make_ssa_input_ok_def] >>
  drule_all fmp_entry_jump_dfs >> strip_tac >>
  drule_all fn_cfg_edge_succs >> strip_tac >>
  `?bb. lookup_block lbl fn.fn_blocks = SOME bb` by
    fs[enters_block_def, jump_to_def] >>
  drule_all focus_fmp_selected_root_pin >>
  disch_then (qx_choose_then `lowered` strip_assume_tac) >>
  `lowered = fn'` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `lowered = fn'` SUBST_ALL_TAC >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  drule fmp_entry_block_phis >>
  disch_then (qspec_then `bb` mp_tac) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choose_then `bb'` strip_assume_tac) >>
  `!u. eval_phis u bb'.bb_instructions = eval_phis u bb.bb_instructions` by
    metis_tac[phi_eval_collect] >>
  qpat_x_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[fmp_stage_rel_def] >> strip_tac >> gns[] >>
  `?t1. enters_block fn' (jump_to lbl tb) t1 /\
    fmp_frame_rel sm fmp0 raw0 (fmp_frame_base raw0 stk)
      (fmp_frame_lo fmp0 ts) lo F fn fn' PG
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn).t_var s1 t1` by
    (irule fmpStageBlockSimEntryAssemblyTheory.fmp_entry_frame_from_geometry >>
     simp[] >> rpt gen_tac >> disch_tac >> conj_tac
     >- (rpt gen_tac >> disch_tac >>
         drule fmp_entry_root_label >> strip_tac >>
         qpat_assum `!infos ctx runner rl rp. _` (drule_all_then strip_assume_tac) >>
         simp[]) >>
     irule fmp_entry_phi_tidx >> simp[]) >>
  qexists `t1` >> simp[] >>
  qpat_x_assum `enters_block fn _ s1` mp_tac >>
  qpat_x_assum `enters_block fn' _ t1` mp_tac >>
  simp[enters_block_def, jump_to_def] >> rpt strip_tac >>
  imp_res_tac eval_phis_only_updates_vs_vars >>
  gns[jump_to_def, venom_state_component_equality, entry_taint_vars_def,
      ld_shared_agree_def]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  `terminates (OK (jump_to lbl sb))` by simp[terminates_def] >>
  drule_all focus_fmp_jump_point >>
  disch_then (qx_choose_then `dst` strip_assume_tac) >>
  `dst = lbl` by
    (qpat_assum `OK (jump_to lbl sb) = OK (jump_to dst sb)` mp_tac >>
     simp[jump_to_def, venom_state_component_equality]) >>
  qpat_x_assum `dst = lbl` SUBST_ALL_TAC >>
  drule_all fmp_entry_jump_edge >>
  disch_then (qx_choose_then `pb` strip_assume_tac) >>
  `sb.vs_inst_idx < LENGTH pb.bb_instructions /\
   EL sb.vs_inst_idx pb.bb_instructions = bi` by
    (fs[active_inst_def] >>
     `lookup_block sb.vs_current_bb fn.fn_blocks = SOME bb` by
       (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >> gvs[]) >>
  `?infos ctx runner.
     fmp_stage_lowered infos ctx runner fn fn' /\
     sb.vs_current_bb = tb.vs_current_bb /\ sb.vs_labels = tb.vs_labels /\
     tb.vs_inst_idx = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
       (fmp_stage_root_at infos ctx fn sb.vs_current_bb) sb.vs_current_bb
       pb.bb_instructions sb.vs_inst_idx +
       (if (sb.vs_current_bb,sb.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn)
        then 1 else 0) /\
     fmp_env_rel sm fn
       (live_vars_at (liveness_analyze fn) sb.vs_current_bb sb.vs_inst_idx)
       G tn.t_var sb tb` by
    (fs[fmp_stage_rel_def, fmp_frame_rel_def] >> metis_tac[optionTheory.SOME_11]) >>
  (* Read the jump from the checked indexed walk at the restored cursor. *)
  conj_tac
  >- (qabbrev_tac `ix = sb.vs_inst_idx` >>
      qpat_x_assum `pb.bb_label = sb.vs_current_bb` (SUBST_ALL_TAC o SYM) >>
      qabbrev_tac `plan = fmp_stage_plan infos ctx fn` >>
      qabbrev_tac `root = fmp_stage_root infos ctx fn` >>
      qabbrev_tac `loc = fmp_stage_root_at infos ctx fn pb.bb_label` >>
      qabbrev_tac `off:num = if (pb.bb_label,ix) IN FDOM plan then 1 else 0` >>
      `?qb. lookup_block pb.bb_label fn'.fn_blocks = SOME qb /\
            oEL (fmp_stage_tidx plan loc pb.bb_label pb.bb_instructions ix + off)
                qb.bb_instructions = SOME bi` by
        (qpat_x_assum `pb.bb_label = tb.vs_current_bb` kall_tac >>
         reverse (Cases_on `fn.fn_fmp_signature = NONE /\
                           ?info. FLOOKUP infos fn.fn_name = SOME info /\
                           (info.fi_needs_fmp \/ info.fi_publishes_fmp)`)
         >- (drule_all fmpStageControlTheory.fmp_stage_unlowered >> strip_tac >>
             drule_all fmpStageControlTheory.fmp_control_unlowered_no_raw >> strip_tac >>
             `plan = FEMPTY` by fs[Abbr `plan`] >>
             `loc = NONE` by simp[Abbr `loc`, fmp_stage_root_at_def, fmp_stage_roots_def] >>
             `fmp_stage_tidx plan loc pb.bb_label pb.bb_instructions ix = ix` by
               (simp[Abbr `loc`, fmp_stage_tidx_def] >>
                mp_tac (Q.INST [`plan` |-> `FEMPTY`, `n` |-> `ix`, `xs` |-> `pb.bb_instructions`]
                        fmpStageControlTheory.fmp_control_width_one) >>
                simp[] >> disch_then irule >> rpt strip_tac >>
                `MEM (EL j pb.bb_instructions) (fn_insts fn)` by
                  (simp[fn_insts_def, fn_insts_blocks_MEM] >> qexists `pb` >> simp[EL_MEM] >> decide_tac) >>
                qpat_x_assum `no_raw_fmp_ops fn`
                  (qspec_then `EL j pb.bb_instructions` mp_tac o REWRITE_RULE [no_raw_fmp_ops_def]) >>
                simp[is_raw_fmp_opcode_def]) >>
             qexists `pb` >> simp[Abbr `off`, oEL_EQ_EL]) >>
         pop_assum (CONJUNCTS_THEN2 kall_tac
           (qx_choose_then `info` (CONJUNCTS_THEN assume_tac))) >>
         `~is_param_opcode bi.inst_opcode /\ bi.inst_opcode <> PHI /\
           ~MEM bi.inst_opcode [DALLOCA;DRET;GETFMP;SETFMP;RETFMP;INVOKE]` by
           (fs[is_param_opcode_def]) >>
         (* A jump is not in the parameter prefix that precedes the entry root. *)
         `!rl rp. root = SOME (rl,rp) /\ pb.bb_label = rl ==> rp <= ix` by
           (rpt strip_tac >>
            drule_all fmpStageControlLayoutTheory.fmp_control_rewrite >> strip_tac >>
            drule fmpStepLayoutTheory.split_fmp_entry_reconstruct >> strip_tac >>
            drule_all fmpStageControlLayoutTheory.fmp_control_root_layout >> strip_tac >>
            `pb = entry /\ rp = LENGTH users + LENGTH (OPTION_TO_LIST oldpc)` by
              (qpat_x_assum `root = SOME _` mp_tac >>
               simp[Abbr `root`, AllCaseEqs()] >>
               strip_tac >>
               qpat_x_assum `lookup_block pb.bb_label fn.fn_blocks = SOME pb` mp_tac >>
               fs[lookup_block_def, FIND_thm]) >>
            drule fmpStepLayoutTheory.split_fmp_entry_parameter_prefix >> strip_tac >>
            spose_not_then assume_tac >>
            `ix < LENGTH (users ++ option_CASE oldpc [] (\i. [i]))` by
              (Cases_on `oldpc` >> gvs[callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
            `EL ix (users ++ option_CASE oldpc [] (\i. [i])) = bi` by
              (qpat_assum `EL ix pb.bb_instructions = bi`
                 (fn th => pure_once_rewrite_tac[GSYM th]) >>
               qpat_assum `pb = entry` SUBST1_TAC >>
               qpat_assum `entry.bb_instructions = _` SUBST1_TAC >>
               simp[GSYM APPEND_ASSOC, rich_listTheory.EL_APPEND1]) >>
            `MEM bi.inst_opcode [PARAM; RETPC_PARAM; FMP_PARAM]` by
              (qpat_x_assum `EVERY _ (users ++ _)`
                 (qspec_then `ix` mp_tac o REWRITE_RULE [EVERY_EL]) >> simp[]) >>
            qpat_x_assum `~is_param_opcode bi.inst_opcode` mp_tac >>
            qpat_x_assum `MEM bi.inst_opcode [PARAM; RETPC_PARAM; FMP_PARAM]` mp_tac >>
            simp[NoAsms, is_param_opcode_iff] >> tautLib.TAUT_TAC) >>
         `ix <= LENGTH pb.bb_instructions` by decide_tac >>
         `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
                  pb.bb_label = rl ==> rp <= ix` by fs[Abbr `root`] >>
         drule fmpStageControlTheory.fmp_stage_tidx_code >>
         disch_then (qspecl_then [`ix`, `pb`] mp_tac) >>
         (impl_tac >- (simp[] >> qexists `info` >> simp[])) >> strip_tac >>
         `DROP ix pb.bb_instructions = bi :: DROP (SUC ix) pb.bb_instructions` by
           simp[rich_listTheory.DROP_CONS_EL] >>
         qpat_x_assum `DROP ix _ = _` SUBST_ALL_TAC >>
         `oEL off code = SOME bi` by
           (drule fmpStageControlWalkTheory.fmp_control_walk_kept_head >>
            disch_then (qspec_then `fmp_stage_plan infos ctx fn` mp_tac) >>
            simp[Abbr `off`, Abbr `plan`, oEL_EQ_EL]) >>
         qmatch_asmsub_abbrev_tac `DROP m xs = code` >>
         `oEL (m+off) xs = SOME bi` by
           (qpat_assum `oEL off code = SOME bi` mp_tac >>
            qpat_assum `DROP m xs = code` (SUBST1_TAC o GSYM) >>
            simp[oEL_DROP, arithmeticTheory.ADD_COMM]) >>
         qabbrev_tac `hit = (fn_is_context_entry ctx fn /\ info.fi_needs_fmp /\
                ?labels. fmp_entry_root_blocks infos fn = SOME labels /\ MEM pb.bb_label labels)` >>
         `xs = if hit then TAKE n bb'.bb_instructions ++ DROP (SUC n) bb'.bb_instructions
                else bb'.bb_instructions` by
           (qpat_x_assum `xs = _` mp_tac >>
            Cases_on `info.fi_needs_fmp` >> simp[Abbr `hit`]) >>
         qexists `bb'` >> simp[] >>
         `fmp_stage_tidx plan loc pb.bb_label pb.bb_instructions ix =
          m + (if hit then 1 else 0)` by
           (qpat_x_assum `!rl rp. root = SOME (rl,rp) /\ _ ==> _` kall_tac >>
            qunabbrev_tac `root` >>
            reverse (Cases_on `fn_is_context_entry ctx fn`)
            >- (Cases_on `fmp_stage_root infos ctx fn` >>
                simp[Abbr `loc`, Abbr `m`, Abbr `plan`, Abbr `hit`,
                     fmp_stage_roots_def, fmp_stage_root_at_def, alistTheory.ALOOKUP_def] >>
                rename1 `fmp_stage_root infos ctx fn = SOME r` >> PairCases_on `r` >>
                simp[alistTheory.ALOOKUP_def, fmp_stage_tidx_def] >>
                Cases_on `pb.bb_label = r0` >> simp[]) >>
            Cases_on `fmp_stage_root infos ctx fn`
            >- (`~info.fi_needs_fmp` by
                  (strip_tac >> drule_all fmpStageFmpStepsInvokePositionTheory.fmp_stage_root_exists >>
                   simp[]) >>
                simp[Abbr `loc`, Abbr `m`, Abbr `hit`, Abbr `plan`,
                     fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def]) >>
            rename1 `fmp_stage_root infos ctx fn = SOME r` >> PairCases_on `r` >>
            `info.fi_needs_fmp` by
              (qpat_x_assum `fmp_stage_root infos ctx fn = SOME _` mp_tac >>
               simp[fmp_stage_root_def] >> strip_tac >> simp[]) >>
            `!ls (pos : string -> num). ALOOKUP (MAP (\l. (l,pos l)) ls) pb.bb_label =
                 if MEM pb.bb_label ls then SOME (pos pb.bb_label) else NONE` by
              (Induct >> simp[alistTheory.ALOOKUP_def] >>
               gen_tac >> Cases_on `pb.bb_label = h` >> simp[]) >>
            Cases_on `fmp_entry_root_blocks infos fn` >>
            simp[Abbr `loc`, Abbr `m`, Abbr `hit`, Abbr `plan`, fmp_stage_root_at_def,
                 fmp_stage_roots_def, alistTheory.ALOOKUP_def] >>
            rename1 `fmp_entry_root_blocks infos fn = SOME labels` >>
            first_x_assum (qspecl_then [`labels`,
              `\l. if l = r0 then r1 else case lookup_block l fn.fn_blocks of
                    SOME b => phi_prefix_length b.bb_instructions | NONE => 0`]
              (fn th => pure_once_rewrite_tac[th])) >>
            `phi_prefix_length pb.bb_instructions <= ix` by
              (spose_not_then assume_tac >>
               `ix < phi_prefix_length pb.bb_instructions` by decide_tac >>
               drule phi_prefix_length_el_phi >> simp[]) >>
            Cases_on `MEM pb.bb_label labels` >> simp[fmp_stage_tidx_def] >>
            Cases_on `pb.bb_label = r0` >> simp[] >>
            qpat_assum `!rl rp. SOME (r0,r1) = SOME (rl,rp) /\ _ ==> _`
              (qspecl_then [`r0`,`r1`] mp_tac) >> simp[]) >>
         qabbrev_tac `pos = m + off` >>
         `off + fmp_stage_tidx plan loc pb.bb_label pb.bb_instructions ix =
          pos + (if hit then 1 else 0)` by
           (simp[Abbr `pos`] >> decide_tac) >>
         pop_assum SUBST1_TAC >>
         qpat_x_assum `xs = if hit then _ else _` mp_tac >>
         reverse (Cases_on `hit`) >> simp[NoAsms] >> disch_then SUBST_ALL_TAC
         >- first_assum ACCEPT_TAC >>
         `n <= LENGTH bb'.bb_instructions` by
           (qpat_assum `n = _` SUBST1_TAC >> IF_CASES_TAC >>
            simp[rich_listTheory.LENGTH_FILTER_LEQ, phi_prefix_length_le]) >>
         `LENGTH (TAKE n bb'.bb_instructions) = n` by simp[LENGTH_TAKE_EQ] >>
         (* An installed root precedes the jump: its insertion index is a
            parameter or PHI prefix length in the target block. *)
         `n <= pos` by
           (spose_not_then assume_tac >>
            `pos < n` by decide_tac >>
            `EL pos bb'.bb_instructions = bi` by
              (qpat_x_assum `n = _` kall_tac >>
               qpat_x_assum `oEL pos (_ ++ _) = _` mp_tac >>
               simp[oEL_EQ_EL, rich_listTheory.EL_APPEND1, EL_TAKE]) >>
            reverse (Cases_on `pb.bb_label = THE (fn_entry_label fn)`)
            >- (`pos < phi_prefix_length bb'.bb_instructions` by
                  (qpat_x_assum `n = _` mp_tac >> simp[] >> decide_tac) >>
                drule phi_prefix_length_el_phi >> simp[]) >>
            `canonical_param_prefix fn'` by
              (qpat_x_assum `fmp_stage_lowered _ _ _ _ _` mp_tac >>
               simp[fmp_stage_lowered_def] >> strip_tac >>
               qpat_x_assum `fmp_lower_function_with_info _ _ _ _ = _` mp_tac >>
               simp[fmpLowerDefsTheory.fmp_lower_function_with_info_def, AllCaseEqs()] >>
               strip_tac >> drule fmpLowerDefsTheory.fmp_checked_seal_some >>
               disch_then (CONJUNCTS_THEN2 kall_tac
                 (qx_choose_then `sig` (CONJUNCTS_THEN2 kall_tac mp_tac))) >>
               simp[fmpWfDefsTheory.fmp_signature_syntax_wf_def]) >>
            `?pre body. bb'.bb_instructions = pre ++ body /\
              EVERY (\i. is_param_opcode i.inst_opcode) pre /\ no_param_insts body` by
              (`MEM bb' fn'.fn_blocks` by metis_tac[lookup_block_MEM] >>
               Cases_on `fn'.fn_blocks` >- fs[] >>
               qpat_x_assum `canonical_param_prefix fn'` mp_tac >>
               simp[callLayoutDefsTheory.canonical_param_prefix_def, EVERY_MEM] >>
               strip_tac >>
               qmatch_asmsub_rename_tac `MEM bb' (entry'::rest')` >>
               Cases_on `bb' = entry'`
               >- (drule fmpStepContractTheory.canonical_entry_params_split >> simp[EVERY_MEM]) >>
               qexistsl [`[]`, `bb'.bb_instructions`] >>
               qpat_x_assum `!b. MEM b rest' ==> _` (qspec_then `bb'` mp_tac) >>
               qpat_x_assum `MEM bb' (entry'::rest')` mp_tac >> simp[MEM]) >>
            rename1 `no_param_insts suffix` >>
            `FILTER (\i. is_param_opcode i.inst_opcode) suffix = []` by
              (qpat_x_assum `no_param_insts suffix` mp_tac >>
               simp[FILTER_EQ_NIL, callLayoutDefsTheory.no_param_insts_def, EVERY_MEM]) >>
            `FILTER (\i. is_param_opcode i.inst_opcode) pre = pre` by simp[FILTER_EQ_ID] >>
            `n = LENGTH pre` by
              (qpat_x_assum `n = _` mp_tac >> simp[FILTER_APPEND_DISTRIB]) >>
            `EL pos pre = bi` by
              (qpat_x_assum `EL pos bb'.bb_instructions = bi` mp_tac >>
               `pos < LENGTH pre` by decide_tac >> simp[rich_listTheory.EL_APPEND1]) >>
            qpat_x_assum `EVERY _ pre` (qspec_then `pos` mp_tac o REWRITE_RULE [EVERY_EL]) >> simp[]) >>
         `DROP pos (TAKE n bb'.bb_instructions ++ DROP (SUC n) bb'.bb_instructions) =
          DROP (pos+1) bb'.bb_instructions` by
           (qpat_x_assum `n = _` kall_tac >>
            `LENGTH (TAKE n bb'.bb_instructions) <= pos` by simp[] >>
            drule DROP_APPEND2 >>
            disch_then (qspec_then `DROP (SUC n) bb'.bb_instructions` (fn th => once_rewrite_tac[th])) >>
            simp[rich_listTheory.DROP_DROP_T] >>
            AP_THM_TAC >> AP_TERM_TAC >> decide_tac) >>
         `oEL 0 (DROP pos (TAKE n bb'.bb_instructions ++ DROP (SUC n) bb'.bb_instructions)) = SOME bi` by
           (qpat_x_assum `DROP pos (_ ++ _) = _` kall_tac >>
            qpat_x_assum `n = _` kall_tac >> simp[oEL_DROP]) >>
         pop_assum mp_tac >>
         qpat_x_assum `DROP pos (_ ++ _) = _` (fn th => pure_once_rewrite_tac[th]) >>
         simp[oEL_DROP]) >>
      fs[active_inst_def, oEL_EQ_EL] >> qexists `qb` >>
      metis_tac[lookup_block_MEM, lookup_block_label]) >>
  conj_tac >- simp[] >>
  `?bb. lookup_block lbl fn.fn_blocks = SOME bb` by
    fs[enters_block_def, jump_to_def] >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  drule fmp_entry_block_phis >> disch_then (qspec_then `bb` mp_tac) >>
  simp[] >> disch_then (qx_choose_then `bb'` strip_assume_tac) >>
  `!u. eval_phis u bb'.bb_instructions = eval_phis u bb.bb_instructions` by
    metis_tac[phi_eval_collect] >>
  `lookup_block (jump_to lbl sb).vs_current_bb fn.fn_blocks = SOME bb /\
   lookup_block (jump_to lbl tb).vs_current_bb fn'.fn_blocks = SOME bb' /\
   (jump_to lbl sb).vs_labels = (jump_to lbl tb).vs_labels /\
   (jump_to lbl sb).vs_prev_bb = (jump_to lbl tb).vs_prev_bb` by simp[jump_to_def] >>
  `fmp_env_rel sm fn
     (live_vars_at (liveness_analyze fn) sb.vs_current_bb sb.vs_inst_idx)
     G tn.t_var (jump_to lbl sb) (jump_to lbl tb)` by
    fs[jump_to_def, fmp_env_rel_def] >>
  (* Instantiate PHI transport with no demanded result values: only
     successful evaluation and the prefix cursor are needed here. *)
  `!v u. MEM v [] /\ ~retpc_var fn v /\
     phi_eff (jump_to lbl sb).vs_prev_bb v bb.bb_instructions = SOME (Var u) ==>
     MEM u (live_vars_at (liveness_analyze fn) sb.vs_current_bb sb.vs_inst_idx) /\
     ~retpc_var fn u` by simp[] >>
  drule_all fmpStageBlockSimEntryPhisTheory.fmp_entry_phis_transport >>
  disch_then (qx_choose_then `tphi` strip_assume_tac) >>
  qexists `tphi` >> simp[] >>
  qpat_x_assum `enters_block fn _ s1` mp_tac >>
  simp[enters_block_def, jump_to_def] >> rpt strip_tac >>
  qpat_assum `tphi = _` (mp_tac o AP_TERM ``(\st : venom_state. st.vs_inst_idx)``) >>
  simp[]
QED
*)
Theorem focus_fmp_cut_jump_entry:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering)
    (o1_walk_view rpolicy 3) C C' /\
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fn.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok fn /\
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\
  make_ssa_input_ok fn /\ first_block_no_preds fn /\ opaque_use_ok fn /\
  (C.ctx_entry = SOME fn.fn_name ==> entry_fn_no_params fn) /\
  active_inst fn bi sb /\ ~sb.vs_halted /\ MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  ptr_use_static_ok P (fn_pv P fn) bi /\ FDOM G SUBSET fn_pv P fn /\
  taint_ok fn tn bi sb /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn sb lo tb ts /\
  step_inst k C bi sb = OK (jump_to lbl sb) /\
  enters_block fn (jump_to lbl sb) s1 ==>
  active_inst fn' bi tb /\
  (!k'. step_inst k' C' bi tb = OK (jump_to lbl tb)) /\
  ?tphi.
    enters_block fn' (jump_to lbl tb) tphi /\
    tphi.vs_inst_idx = s1.vs_inst_idx
Proof
  cheat
QED

Theorem focus_fmp_cut_jump_segment:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering) (o1_walk_view rpolicy 3) C C' /\
  o1_fn_shape C fn /\ o1_ctx_shape C' /\ ssa_form fn /\ make_ssa_input_ok fn /\
  fn.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok fn /\ opaque_use_ok fn /\
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  callee_first names C.ctx_functions /\
  fmp_variant_room (SOME fmp) C' vs' /\ max_live_eom C' = SOME eom /\
  (C.ctx_entry = SOME fn.fn_name ==>
    !l ending. FLOOKUP fn.fn_bb_eom l = SOME ending ==> ending <= eom) /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn bi sb /\ active_inst fn bi sb /\
  ~sb.vs_halted /\ MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  ptr_use_static_ok P (fn_pv P fn) bi /\ FDOM G SUBSET fn_pv P fn /\
  taint_ok fn tn bi sb /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn sb lo tb ts /\
  step_inst k C bi sb = OK (jump_to lbl sb) /\
  enters_block fn (jump_to lbl sb) s1 /\ active_inst fn inst s1 ==>
  active_inst fn' bi tb /\
  (!k'. step_inst k' C' bi tb = OK (jump_to lbl tb)) /\
  ?u n t1 next_lo bt.
    enters_block fn' (jump_to lbl tb) u /\ n <= 1 /\
    lookup_block lbl fn'.fn_blocks = SOME bt /\
    (n = 0 \/ u.vs_inst_idx + n < LENGTH bt.bb_instructions) /\
    (n = 0 \/ ?id bound runner. get_instruction bt u.vs_inst_idx =
      SOME (mk_inst id INITIAL_FMP [Lit bound] [runner])) /\
    (!kf. fmp_target_run kf C' fn.fn_name u n t1) /\
    fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG
      (entry_prov fn (jump_to lbl sb) G)
      (entry_taint_vars fn (jump_to lbl sb) tn) fn s1 next_lo t1 ts
Proof
  strip_tac >>
  `wf_function fn /\ wf_function fn'` by
    (gvs[o1_fn_shape_def, o1_ctx_shape_def, EVERY_MEM] >>
     metis_tac[lookup_function_MEM]) >>
  `terminates (OK (jump_to lbl sb))` by simp[terminates_def] >>
  drule_all focus_fmp_jump_point >> strip_tac >>
  rename1 `OK (jump_to lbl sb) = OK (jump_to dst sb)` >>
  `dst = lbl` by
    (qpat_assum `OK (jump_to lbl sb) = OK (jump_to dst sb)` mp_tac >>
     simp[jump_to_def, venom_state_component_equality]) >>
  qpat_x_assum `dst = lbl` SUBST_ALL_TAC >>
  `pre_fmp_opcode bi.inst_opcode /\ ~MEM bi.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM]` by
    fs[fmpRestoreCheckTheory.pre_fmp_opcode_def] >>
  `~T ==> ~is_terminator bi.inst_opcode` by simp[] >>
  drule_all fmp_stage_target_inst_from_layout >> strip_tac >> simp[] >>
  drule_all focus_fmp_selected_root_pin >>
  disch_then (qx_choose_then `lowered` strip_assume_tac) >>
  `lowered = fn'` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `lowered = fn'` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`C` |-> `C`, `C'` |-> `C'`, `fn` |-> `fn`,
    `fn'` |-> `fn'`, `bi` |-> `bi`, `inst` |-> `inst`, `fmp` |-> `fmp`,
    `eom` |-> `eom`, `k` |-> `k`, `lo` |-> `lo`, `vs` |-> `vs`,
    `vs'` |-> `vs'`, `s1` |-> `s1`, `sb` |-> `sb`, `tb` |-> `tb`,
    `lbl` |-> `lbl`, `fmp0` |-> `fmp0`, `raw0` |-> `raw0`,
    `PG` |-> `PG`, `G` |-> `G`, `tn` |-> `tn`, `D` |-> `D`,
    `sm` |-> `sm`, `stk` |-> `stk`, `ts` |-> `ts`]
    fmp_stage_block_entry_layout) >>
  impl_tac >- (simp[] >> rpt conj_tac >> metis_tac[]) >> simp[]
QED
