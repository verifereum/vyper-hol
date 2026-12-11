(* Execute the DALLOCA expansion at the restored point of a fixed lowering. *)
Theory gasFocusFmpDallocaRun
Ancestors
  fmpStageFmpStepsDallocaExec fmpStageDallocaInput fmpStageFmpStepsDallocaCode
  fmpStageFmpStepsInvokePosition fmpStageFmpStepsLive fmpStageControl fmpStageRel
  fmpStageOpBase fmpRestoreEraseShape fmpRestoreErasePlan
  fmpLowerSequenceExec fmpStepSupply fmpLowerDefs
  ptrStaticDiscipline ptrDiscipline o1PassContract o1LowerDloadRelocationKernel
  livenessProofs venomWfProps cfgWf cfgHelpers
  venomExecSemantics venomInst venomState passSimulationDefs
  finite_map pred_set words list rich_list

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  CONV_TAC (TOP_DEPTH_CONV (HO_REWR_CONV UNWIND_THM2)) >>
  strip_tac >>
  `terminates (OK s1)` by simp[terminates_def] >>
  drule_all fmp_dalloca_source >> strip_tac >>
  rename1 `eval_operand size_op s = SOME sz` >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    (fs[lookup_block_def] >> drule FIND_MEM >> drule FIND_P >> simp[]) >>
  `eval_operand size_op t = SOME sz` by
    (`MEM size_op inst.inst_operands` by simp[] >>
     drule_all fmp_dalloca_operand_untainted >> strip_tac >>
     drule_all fmp_dalloca_operand_noprov >> strip_tac >>
     Cases_on `size_op` >> gvs[eval_operand_def, op_prov_def, op_taint_def] >>
     rename1 `lookup_var v s = SOME sz` >>
     `fn_reachable fn s.vs_current_bb` by
       (fs[make_ssa_input_ok_def, all_reachable_def] >> metis_tac[]) >>
     `MEM s.vs_current_bb (cfg_analyze fn).cfg_dfs_pre` by
       metis_tac[fn_reachable_in_cfg_dfs_pre] >>
     `MEM v (live_vars_at (liveness_analyze fn) s.vs_current_bb s.vs_inst_idx)` by
       (drule live_vars_at_uses >> simp[] >>
        disch_then irule >> goal_assum (drule_at Any) >>
        simp[operand_var_in_inst_uses, fn_reachable_in_cfg_dfs_pre]) >>
     qpat_x_assum `fmp_env_rel _ _ _ _ _ _ _` mp_tac >>
     simp[fmp_env_rel_def, lookup_var_def] >>
     disch_then (qspec_then `v` mp_tac) >>
     gvs[lookup_var_def, op_taint_def] >> strip_tac >>
     gvs[fmp_value_rel_def, ld_value_agree_def, word_agree_except_bits] >>
     simp[fcpTheory.CART_EQ]) >>
  `MEM inst (fn_insts fn)` by
    (simp[fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[MEM_EL]) >>
  drule_all fmp_dalloca_lowered_needs >> strip_tac >>
  drule_all fmp_stage_root_exists >> strip_tac >>
  `~(s.vs_current_bb = rl /\ s.vs_inst_idx < rp)` by
    metis_tac[fmp_dalloca_not_before_root] >>
  `~MEM runner (fn_ir_vars fn)` by metis_tac[fmp_stage_runner_fresh] >>
  `MEM out (fn_ir_vars fn)` by
    (simp[fn_ir_vars_member] >> qexistsl [`bb`, `inst`] >>
     simp[] >> metis_tac[MEM_EL]) >>
  `runner <> out` by metis_tac[] >>
  `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
     bb.bb_label = rl ==> rp <= s.vs_inst_idx` by (rpt strip_tac >> gvs[] >> decide_tac) >>
  drule fmp_stage_tidx_code >>
  disch_then (qspecl_then [`s.vs_inst_idx`, `bb`] mp_tac) >>
  (impl_tac >- (simp[] >> metis_tac[arithmeticTheory.LESS_IMP_LESS_OR_EQ])) >> strip_tac >>
  `DROP s.vs_inst_idx bb.bb_instructions = inst::DROP (SUC s.vs_inst_idx) bb.bb_instructions`
    by metis_tac[DROP_CONS_EL] >>
  `?plus31 mask aligned ai ni mi bi tail.
     DROP (if (s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn)
           then 1 else 0) code =
       [mk_inst ai ADD [size_op;Lit 31w] [plus31];
        mk_inst ni NOT [Lit 31w] [mask];
        mk_inst mi AND [Var plus31;Var mask] [aligned];
        mk_inst bi BUMP [Var runner;Var aligned] [out;runner]] ++ tail /\
     ALL_DISTINCT [plus31;mask;aligned;runner;out] /\
     ~MEM plus31 (fn_ir_vars fn) /\ ~MEM mask (fn_ir_vars fn) /\
     ~MEM aligned (fn_ir_vars fn)` by
    (irule fmp_dalloca_indexed_suffix >> simp[] >>
     qexistsl [`ctx`, `infos`, `inst`, `DROP (SUC s.vs_inst_idx) bb.bb_instructions`,
               `leftover`, `restores`, `sp`, `sp'`] >> gvs[]) >>
  drule_all (cj 2 dalloca_relocate_exec) >> strip_tac >>
  drule_all (cj 3 dalloca_relocate_exec) >> strip_tac >>
  drule_all (cj 4 dalloca_relocate_exec) >> strip_tac >>
  qmatch_asmsub_abbrev_tac `DROP _ code = seq ++ tail` >>
  `DROP t.vs_inst_idx bb'.bb_instructions = seq ++ tail` by
    (qpat_x_assum `DROP _ code = _` mp_tac >>
     qpat_x_assum `DROP _ bb'.bb_instructions = code` (SUBST_ALL_TAC o SYM) >>
     simp[DROP_DROP_T]) >>
  `t.vs_inst_idx+4 = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
     (fmp_stage_root infos ctx fn) s.vs_current_bb bb.bb_instructions
     (SUC s.vs_inst_idx)` by
    (`(EL s.vs_inst_idx bb.bb_instructions).inst_opcode = DALLOCA` by simp[] >>
     drule_all fmp_dalloca_control_advance >> simp[]) >>
  qabbrev_tac `u = update_var runner (n2w (lo+ceil32 (w2n sz)))
      (update_var out (n2w lo) (update_var aligned (n2w (ceil32 (w2n sz)))
       (update_var mask (~31w) (update_var plus31 (sz+31w) t))))` >>
  `!k'. fmp_target_run k' C' fn.fn_name t 4
          (u with vs_inst_idx := t.vs_inst_idx+4)` by
    (gen_tac >> irule fmp_dalloca_target_run >> simp[] >>
     qexistsl [`bb'`, `seq`, `tail`] >> gvs[Abbr `seq`, Abbr `u`]) >>
  qexistsl [`size_op`, `out`, `sz`, `plus31`, `mask`, `aligned`,
    `ai`, `ni`, `mi`, `bi`, `bb'`, `tail`, `u with vs_inst_idx := t.vs_inst_idx+4`] >>
  gvs[Abbr `seq`, Abbr `u`, update_var_def]
QED
*)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  cheat
QED
*)
Theorem focus_fmp_dalloca_restored_run:
  wf_function fn /\ make_ssa_input_ok fn /\ fn.fn_fmp_signature = NONE /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  s.vs_inst_idx < LENGTH bb.bb_instructions /\
  EL s.vs_inst_idx bb.bb_instructions = inst /\ inst.inst_opcode = DALLOCA /\
  ~s.vs_halted /\ dalloca_no_wrap inst s /\ step_inst k C inst s = OK s1 /\
  ptr_use_static_ok P (fn_pv P fn) inst /\ FDOM G SUBSET fn_pv P fn /\
  taint_ok fn tn inst s /\
  (!v. MEM (Var v) inst.inst_operands ==> ~retpc_var fn v) /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  t.vs_current_bb = s.vs_current_bb /\
  t.vs_inst_idx = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
    (fmp_stage_root_at infos ctx fn s.vs_current_bb) s.vs_current_bb bb.bb_instructions s.vs_inst_idx +
    (if (s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn)
     then 1 else 0) /\
  lookup_var runner t = SOME (n2w lo) /\
  fmp_frontier_rel fmp0 raw0 lo s.vs_fmp /\ s.vs_labels = t.vs_labels /\
  fmp_env_rel sm fn
    (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
      s.vs_current_bb (fmp_erased_index bb.bb_instructions s.vs_inst_idx))
    G tn.t_var s t ==>
  ?op out sz plus31 mask aligned ai ni mi bi bb' tail t1.
    inst.inst_operands = [op] /\ inst.inst_outputs = [out] /\
    eval_operand op s = SOME sz /\ eval_operand op t = SOME sz /\
    ?z. z = ceil32 (w2n sz) /\
      s1 = update_var out s.vs_fmp (s with vs_fmp := n2w (w2n s.vs_fmp+z)) /\
      w2n s.vs_fmp+z < dimword (:256) /\ lo+z < dimword (:256) /\
      fmp_frontier_rel fmp0 raw0 (lo+z) s1.vs_fmp /\
      lookup_block s.vs_current_bb fn'.fn_blocks = SOME bb' /\
      DROP t.vs_inst_idx bb'.bb_instructions =
        [mk_inst ai ADD [op;Lit 31w] [plus31];
         mk_inst ni NOT [Lit 31w] [mask];
         mk_inst mi AND [Var plus31;Var mask] [aligned];
         mk_inst bi BUMP [Var runner;Var aligned] [out;runner]] ++ tail /\
      ALL_DISTINCT [plus31;mask;aligned;runner;out] /\
      EVERY (\v. ~MEM v (fn_ir_vars fn)) [plus31;mask;aligned;runner] /\
      (!k'. fmp_target_run k' C' fn.fn_name t 4 t1) /\
      t1 = (update_var runner (n2w (lo+z))
        (update_var out (n2w lo) (update_var aligned (n2w z)
         (update_var mask (~31w) (update_var plus31 (sz+31w) t)))))
        with vs_inst_idx := t.vs_inst_idx+4 /\
      t.vs_inst_idx+4 = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
        (fmp_stage_root_at infos ctx fn s.vs_current_bb) s.vs_current_bb bb.bb_instructions
        (SUC s.vs_inst_idx)
Proof
  (* The successful source step determines the size and result. A variable
     size is live, untainted, and not a relocated pointer. *)
  CONV_TAC (TOP_DEPTH_CONV (HO_REWR_CONV UNWIND_THM2)) >>
  strip_tac >>
  `terminates (OK s1)` by simp[terminates_def] >>
  drule_all fmp_dalloca_source >> strip_tac >>
  rename1 `eval_operand size_op s = SOME sz` >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    (fs[lookup_block_def] >> drule FIND_MEM >> drule FIND_P >> simp[]) >>
  `eval_operand size_op t = SOME sz` by
    (`MEM size_op inst.inst_operands` by simp[] >>
     drule_all fmp_dalloca_operand_untainted >> strip_tac >>
     drule_all fmp_dalloca_operand_noprov >> strip_tac >>
     Cases_on `size_op` >> gvs[eval_operand_def, op_prov_def, op_taint_def] >>
     rename1 `lookup_var v s = SOME sz` >>
     `MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
          s.vs_current_bb (fmp_erased_index bb.bb_instructions s.vs_inst_idx))` by
       (irule stage_operand_erased_live >> simp[]) >>
     qpat_x_assum `fmp_env_rel _ _ _ _ _ _ _` mp_tac >>
     simp[fmp_env_rel_def, lookup_var_def] >>
     disch_then (qspec_then `v` mp_tac) >>
     gvs[lookup_var_def, op_taint_def] >> strip_tac >>
     gvs[fmp_value_rel_def, ld_value_agree_def, word_agree_except_bits] >>
     simp[fcpTheory.CART_EQ]) >>
  `MEM inst (fn_insts fn)` by
    (simp[fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[MEM_EL]) >>
  drule_all fmp_dalloca_lowered_needs >> strip_tac >>
  drule_all fmp_stage_root_exists >> strip_tac >>
  `(EL s.vs_inst_idx bb.bb_instructions).inst_opcode = DALLOCA` by simp[] >>
  `~(s.vs_current_bb = rl /\ s.vs_inst_idx < rp)` by
    metis_tac[fmp_dalloca_not_before_root] >>
  `~MEM runner (fn_ir_vars fn)` by metis_tac[fmp_stage_runner_fresh] >>
  `MEM out (fn_ir_vars fn)` by
    (simp[fn_ir_vars_member] >> qexistsl [`bb`, `inst`] >>
     simp[] >> metis_tac[MEM_EL]) >>
  `runner <> out` by metis_tac[] >>
  `s.vs_inst_idx <= LENGTH bb.bb_instructions` by decide_tac >>
  `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
     bb.bb_label = rl ==> rp <= s.vs_inst_idx` by (rpt strip_tac >> gvs[] >> decide_tac) >>
  drule fmp_stage_tidx_code >>
  disch_then (qspecl_then [`s.vs_inst_idx`, `bb`] mp_tac) >>
  (impl_tac >- (simp[] >> metis_tac[])) >> strip_tac >>
  `(EL s.vs_inst_idx bb.bb_instructions).inst_opcode <> SETFMP` by simp[] >>
  drule_all fmp_erased_index_insts >> strip_tac >>
  `(s.vs_current_bb,eidx) IN FDOM plan <=>
     (s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn)` by
    (gvs[] >> drule_all fmp_stage_plan_lookup >>
     disch_then (qspec_then `s.vs_inst_idx` mp_tac) >>
     simp[] >> metis_tac[flookup_thm]) >>
  `DROP eidx (FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions) =
    inst :: DROP (SUC eidx) (FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions)` by
    simp[Once DROP_CONS_EL] >>
  `?plus31 mask aligned ai ni mi bi tail.
     DROP (if (s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn)
           then 1 else 0) code =
       [mk_inst ai ADD [size_op;Lit 31w] [plus31];
        mk_inst ni NOT [Lit 31w] [mask];
        mk_inst mi AND [Var plus31;Var mask] [aligned];
        mk_inst bi BUMP [Var runner;Var aligned] [out;runner]] ++ tail /\
     ALL_DISTINCT [plus31;mask;aligned;runner;out] /\
     ~MEM plus31 (fn_ir_vars fn) /\ ~MEM mask (fn_ir_vars fn) /\
     ~MEM aligned (fn_ir_vars fn)` by
    (qpat_assum `(s.vs_current_bb,eidx) IN FDOM plan <=> _`
       (fn th => once_rewrite_tac[GSYM th]) >>
     irule fmp_dalloca_indexed_suffix >> simp[] >>
     qexistsl [`ectx`, `infos`, `inst`,
       `DROP (SUC eidx) (FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions)`,
               `leftover`, `restores`, `sp`, `sp'`] >> gvs[]) >>
  (* The layout theorem supplies a suffix of xs, with the local context-entry
     root erased if one was installed. The planned restore is skipped first. *)
  qmatch_asmsub_abbrev_tac `DROP restore code = seq ++ tail` >>
  qmatch_asmsub_abbrev_tac `DROP pos xs = code` >>
  `DROP (pos + restore) xs = seq ++ tail` by
    (once_rewrite_tac[arithmeticTheory.ADD_COMM] >>
     metis_tac[DROP_DROP_T]) >>
  `~MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode
     [PHI; PARAM; RETPC_PARAM; FMP_PARAM]` by simp[] >>
  qabbrev_tac `has_root = (fn_is_context_entry ctx fn /\
    (?info labels. FLOOKUP infos fn.fn_name = SOME info /\ info.fi_needs_fmp /\
       fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels /\ MEM s.vs_current_bb labels))` >>
  (* The extra root contributes the same offset at the current and next
     source indices. Outside the context entry, pos already counts it. *)
  `!j. s.vs_inst_idx <= j ==>
     fmp_stage_tidx (fmp_stage_plan infos ctx fn)
       (fmp_stage_root_at infos ctx fn s.vs_current_bb) s.vs_current_bb bb.bb_instructions j =
     fmp_stage_tidx (fmp_stage_plan infos ctx fn)
       (if fn_is_context_entry ctx fn then NONE else fmp_stage_root infos ctx fn)
       s.vs_current_bb bb.bb_instructions j + (if has_root then 1 else 0)` by
    (gen_tac >> strip_tac >> Cases_on `fn_is_context_entry ctx fn`
     >- (`IS_SOME (fmp_stage_root infos ctx fn)` by simp[] >>
         drule_all fmp_stage_entry_roots_defined >> strip_tac >>
         Cases_on `MEM s.vs_current_bb roots`
         >- (drule_all (Q.INST [`idx` |-> `s.vs_inst_idx`]
                fmp_stage_entry_root_at_active) >> strip_tac >>
             `pos' <= j` by decide_tac >> simp[Abbr `has_root`, fmp_stage_tidx_def]) >>
         `fmp_stage_root_at infos ctx fn s.vs_current_bb = NONE` by
           simp[fmp_stage_root_at_def, fmp_stage_roots_def,
                alistTheory.ALOOKUP_NONE, MAP_MAP_o, combinTheory.o_DEF] >>
         simp[Abbr `has_root`]) >>
     simp[Abbr `has_root`, fmp_stage_tidx_def, fmp_stage_root_at_def,
          fmp_stage_roots_def, alistTheory.ALOOKUP_def] >>
     Cases_on `s.vs_current_bb = rl` >> simp[]) >>
  `t.vs_inst_idx = pos + restore + (if has_root then 1 else 0)` by
    (qpat_assum `t.vs_inst_idx = _` (fn th => once_rewrite_tac[th]) >>
     qpat_assum `!j. s.vs_inst_idx <= j ==> _`
       (qspec_then `s.vs_inst_idx` mp_tac) >>
     simp[Abbr `pos`] >> decide_tac) >>
  `t.vs_inst_idx+4 = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
       (fmp_stage_root_at infos ctx fn s.vs_current_bb) s.vs_current_bb
       bb.bb_instructions (SUC s.vs_inst_idx)` by
    (qpat_assum `t.vs_inst_idx = (pos + restore) + _` (fn th => once_rewrite_tac[th]) >>
     `s.vs_inst_idx <= SUC s.vs_inst_idx` by decide_tac >>
     simp[Abbr `pos`, Abbr `restore`] >>
     Cases_on `fn_is_context_entry ctx fn`
     >- (simp[fmp_stage_tidx_def, GENLIST, SUM_SNOC] >> decide_tac) >>
     drule_all fmp_dalloca_control_advance >> simp[] >> decide_tac) >>
  qpat_x_assum `!j. s.vs_inst_idx <= j ==> _` kall_tac >>
  qpat_x_assum `t.vs_inst_idx = fmp_stage_tidx _ _ _ _ _ + _` kall_tac >>
  `xs = if has_root then TAKE n bb'.bb_instructions ++ DROP (SUC n) bb'.bb_instructions
        else bb'.bb_instructions` by
    (qpat_assum `xs = _` mp_tac >> simp[Abbr `has_root`]) >>
  qpat_x_assum `xs = if fn_is_context_entry _ _ /\ _ then _ else _` kall_tac >>
  (* ADD cannot lie in the parameter or PHI prefix before the erased slot.
     Thus the same suffix starts one slot later in the installed block. *)
  `pos + restore < LENGTH xs` by
    (qpat_assum `DROP (pos + restore) xs = _`
       (mp_tac o AP_TERM ``LENGTH : instruction list -> num``) >>
     simp[LENGTH_DROP, Abbr `seq`, IgnAsm `xs = _`] >> decide_tac) >>
  `DROP t.vs_inst_idx bb'.bb_instructions = seq ++ tail` by
    (Cases_on `has_root`
     >- (`(EL (pos + restore) xs).inst_opcode = ADD` by
           (qpat_assum `DROP (pos + restore) xs = _`
              (mp_tac o AP_TERM ``HD : instruction list -> instruction``) >>
            simp[Abbr `seq`, HD_DROP, mk_inst_def]) >>
         `n <= LENGTH bb'.bb_instructions` by
           (Cases_on `s.vs_current_bb = THE (fn_entry_label fn)` >>
            gvs[LENGTH_FILTER_LEQ, venomExecProofsTheory.phi_prefix_length_le]) >>
         `LENGTH (TAKE n bb'.bb_instructions) = n` by simp[LENGTH_TAKE] >>
         `n <= pos + restore` by
           (spose_not_then assume_tac >>
            `pos + restore < LENGTH (TAKE n bb'.bb_instructions)` by
              (qpat_assum `LENGTH (TAKE n bb'.bb_instructions) = n`
                 (fn th => once_rewrite_tac[th]) >> decide_tac) >>
            `EL (pos + restore) xs = EL (pos + restore) bb'.bb_instructions` by
              (qpat_assum `xs = if has_root then _ else _` (fn th => once_rewrite_tac[th]) >>
               simp[EL_APPEND1, EL_TAKE, IgnAsm `n = _`, arithmeticTheory.NOT_LESS_EQUAL]) >>
            reverse (Cases_on `s.vs_current_bb = THE (fn_entry_label fn)`)
            >- (`pos + restore < phi_prefix_length bb'.bb_instructions` by
                  gvs[arithmeticTheory.NOT_LESS_EQUAL] >>
                drule venomExecProofsTheory.phi_prefix_length_el_phi >> gvs[]) >>
            `fn_entry_label fn = SOME s.vs_current_bb` by
              (Cases_on `fn_entry_label fn` >>
               gvs[fn_entry_label_def, entry_block_def, lookup_block_def,
                   AllCaseEqs(), NULL_EQ_NIL, FIND_thm]) >>
            fs[fmp_stage_lowered_def] >>
            `?initial_supply final_supply.
              fmp_lower_function (strip_ctx_dalloca_restores ctx) initial_supply
                (strip_dalloca_restores fn) = SOME (fn',final_supply)` by
              (simp[fmp_lower_function_def] >> metis_tac[]) >>
            pop_assum strip_assume_tac >>
            drule fmpStepContractTheory.fmp_lower_function_canonical_param_prefix >> strip_tac >>
            drule fmpStepLayoutTheory.fmp_lower_function_preserves_entry_label >> simp[] >> strip_tac >>
            Cases_on `fn'.fn_blocks`
            >- gvs[callLayoutDefsTheory.canonical_param_prefix_def] >>
            rename1 `fn'.fn_blocks = entry::rest` >>
            `bb' = entry` by
              gvs[fn_entry_label_def, entry_block_def, lookup_block_def, FIND_thm] >>
            `canonical_entry_params_from 0 bb'.bb_instructions` by
              fs[callLayoutDefsTheory.canonical_param_prefix_def] >>
            drule fmpStepContractTheory.canonical_entry_params_split >>
            disch_then (qx_choosel_then [`params`, `tail_insts`] strip_assume_tac) >>
            `FILTER (\i. is_param_opcode i.inst_opcode) bb'.bb_instructions = params` by
              (`FILTER (\i. is_param_opcode i.inst_opcode) params = params` by
                 simp[FILTER_EQ_ID] >>
               `FILTER (\i. is_param_opcode i.inst_opcode) tail_insts = []` by
                 fs[FILTER_EQ_NIL, callLayoutDefsTheory.no_param_insts_def, EVERY_MEM] >>
               fs[FILTER_APPEND_DISTRIB]) >>
            `pos + restore < LENGTH params` by gvs[arithmeticTheory.NOT_LESS_EQUAL] >>
            `EL (pos + restore) bb'.bb_instructions = EL (pos + restore) params` by
              (qpat_assum `bb'.bb_instructions = params ++ tail_insts`
                 (fn th => once_rewrite_tac[th]) >> simp[EL_APPEND1]) >>
            qpat_assum `EVERY _ params` (mp_tac o REWRITE_RULE [EVERY_EL]) >>
            disch_then (qspec_then `pos + restore` mp_tac) >>
            gvs[is_param_opcode_def]) >>
         `DROP (pos + restore) xs = DROP (pos + restore + 1) bb'.bb_instructions` by
           (qpat_assum `xs = if has_root then _ else _` (fn th => once_rewrite_tac[th]) >>
            `pos + restore - n + SUC n = pos + restore + 1` by decide_tac >>
            simp[DROP_APPEND2, DROP_DROP_T, IgnAsm `n = _`]) >>
         qpat_assum `t.vs_inst_idx = (pos + restore) + _` (fn th => once_rewrite_tac[th]) >>
         pure_rewrite_tac[COND_CLAUSES] >> metis_tac[]) >>
     qpat_assum `t.vs_inst_idx = (pos + restore) + _` (fn th => once_rewrite_tac[th]) >>
     qpat_assum `xs = if F then _ else _` mp_tac >>
     simp[] >> metis_tac[]) >>
  drule_all (cj 3 dalloca_relocate_exec) >> strip_tac >>
  drule_all (cj 4 dalloca_relocate_exec) >> strip_tac >>
  qabbrev_tac `u = update_var runner (n2w (lo+ceil32 (w2n sz)))
      (update_var out (n2w lo) (update_var aligned (n2w (ceil32 (w2n sz)))
       (update_var mask (~31w) (update_var plus31 (sz+31w) t))))` >>
  `!k'. run_insts k' C' seq t = OK u` by
    (gen_tac >> drule_all (cj 2 dalloca_relocate_exec) >> simp[Abbr `seq`, Abbr `u`]) >>
  `lookup_block s.vs_current_bb fn'.fn_blocks = SOME bb'` by metis_tac[] >>
  `!k'. fmp_target_run k' C' fn.fn_name t 4
          (u with vs_inst_idx := t.vs_inst_idx+4)` by
    (gen_tac >> irule fmp_dalloca_target_run >> simp[IgnAsm `t.vs_inst_idx = _`] >>
     qexistsl [`seq`, `tail`] >> simp[Abbr `seq`, IgnAsm `t.vs_inst_idx = _`]) >>
  qexistsl [`size_op`, `out`, `sz`, `plus31`, `mask`, `aligned`,
    `ai`, `ni`, `mi`, `bi`, `bb'`, `tail`, `u with vs_inst_idx := t.vs_inst_idx+4`] >>
  gvs[Abbr `seq`, Abbr `u`, update_var_def]
QED
