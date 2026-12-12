Theory fnPlanLineageBlockReplay
Ancestors
  fnPlanLineage fnLineageInvOutgoing fnLineageInvEdgeFacts
  fnPlanLineageInventory codegenReadyCompute stackPlanGen

Theorem singleton_lineage_var_live[local]:
  codegen_ready_fn fn /\ lookup_block pred fn.fn_blocks = SOME pred_bb /\
  MEM lbl (cfg_succs_of (cfg_analyze fn) pred) /\
  cfg_preds_of (cfg_analyze fn) lbl = [pred] /\
  lineage_state (liveness_analyze fn) dfg (cfg_analyze fn) fn
    (init_cleanup_plan_state ch growth spill_base lbl_ctr) lbl ps ==>
  !v. MEM (Var v) ps.ps_stack ==>
    MEM v (live_vars_at (liveness_analyze fn) pred (LENGTH pred_bb.bb_instructions))
Proof
  strip_tac >>
  `fn_entry_label fn <> SOME lbl` by
    metis_tac[fnLineageInvEdgeFactsTheory.ready_incoming_nonentry] >>
  `lineage_entry (liveness_analyze fn) dfg (cfg_analyze fn) fn
    (init_cleanup_plan_state ch growth spill_base lbl_ctr) pred lbl ps` by
    (qpat_x_assum `lineage_state _ _ _ _ _ lbl ps` mp_tac >>
     simp[Once lineage_state_cases, lineage_entry_def] >>
     strip_tac >>
     rename1 `MEM lbl (cfg_succs_of (cfg_analyze fn) actual)` >>
     `MEM actual (cfg_preds_of (cfg_analyze fn) lbl)` by
       metis_tac[cfgAnalysisPropsTheory.cfg_edge_symmetry_uncond] >>
     gvs[] >>
     qexistsl_tac [`ps'`, `ps_dfs`, `block_ops`, `ps_dfs_after`, `ch'`,
       `promised`, `ps_after`, `ps_succ`] >>
     simp[stackPlanTypesTheory.plan_state_component_equality] >>
     qexistsl_tac [`prefixL`, `prefixD`, `core`] >> simp[]) >>
  drule_all lineage_entry_exact_inventory >> strip_tac >>
  drule lineage_inventory_stack_subset >>
  simp[pred_setTheory.SUBSET_DEF, stackPlanGenTheory.dead_stack_marker_def] >>
  strip_tac >> rpt strip_tac >>
  qpat_x_assum `!x. _` (qspec_then `Var v` mp_tac) >>
  simp[listTheory.MEM_MAP]
QED

Theorem lineage_singleton_paired_setup:
  codegen_ready_fn fn /\ cfg_reachable_of (cfg_analyze fn) pred /\
  lookup_block pred fn.fn_blocks = SOME pred_bb /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  MEM lbl (cfg_succs_of (cfg_analyze fn) pred) /\
  cfg_preds_of (cfg_analyze fn) lbl = [pred] /\
  generate_fn_plan_with_cleanup_analyzed (liveness_analyze fn) dfg (cfg_analyze fn)
    ch growth fn spill_base lbl_ctr = SOME (fn_ops,ps_end) /\
  lineage_state (liveness_analyze fn) dfg (cfg_analyze fn) fn
    (init_cleanup_plan_state ch growth spill_base lbl_ctr) lbl psL /\
  dfs_block_state (liveness_analyze fn) dfg (cfg_analyze fn) fn
    (init_cleanup_plan_state ch growth spill_base lbl_ctr) lbl psD /\
  psD.ps_stack = prefixD ++ core /\ psL.ps_stack = prefixL ++ core /\
  (!v. MEM v (live_vars_at (liveness_analyze fn) pred
                  (LENGTH pred_bb.bb_instructions)) ==>
    ~MEM (Var v) prefixD /\ ~MEM (Var v) prefixL) ==>
  ?choice ops p0 prefixD' prefixL' prefD prefL.
    clean_stack_plan (liveness_analyze fn) (cfg_analyze fn) fn bb
      (psD with <|ps_cleanup_height := hD; ps_cleanup_promised := bD|>) =
      (ops,p0 with <|ps_stack := prefixD' ++ p0.ps_stack;
        ps_cleanup_height := hD; ps_cleanup_growth := psD.ps_cleanup_growth;
        ps_cleanup_promised := prefD|>) /\
    clean_stack_plan (liveness_analyze fn) (cfg_analyze fn) fn bb
      (psL with <|ps_cleanup_height := NONE; ps_cleanup_promised := choice|>) =
      (ops,p0 with <|ps_stack := prefixL' ++ p0.ps_stack;
        ps_cleanup_height := NONE; ps_cleanup_growth := psL.ps_cleanup_growth;
        ps_cleanup_promised := prefL|>) /\
    (!v. MEM (Var v) prefixD' ==> MEM (Var v) prefixD) /\
    (!v. MEM (Var v) prefixL' ==> MEM (Var v) prefixL) /\
    (!P. P dead_stack_marker /\ EVERY P prefixD ==> EVERY P prefixD') /\
    (!P. P dead_stack_marker /\ EVERY P prefixL ==> EVERY P prefixL') /\
    (!v. MEM v (live_vars_at (liveness_analyze fn) lbl 0) ==>
      ~MEM (Var v) prefixD' /\ ~MEM (Var v) prefixL')
Proof
  strip_tac >>
  `!v. ~MEM (Var v) (prefixD ++ prefixL)` by
    (`lineage_state (liveness_analyze fn) dfg (cfg_analyze fn) fn
       (init_cleanup_plan_state ch growth spill_base lbl_ctr) lbl psD` by
       metis_tac[dfs_block_state_lineage_state] >>
     rpt strip_tac >> fs[listTheory.MEM_APPEND] >>
     metis_tac[singleton_lineage_var_live,listTheory.MEM_APPEND]) >>
  drule_all lineage_state_actual_dfs_fields >> disch_tac >>
  qmatch_goalsub_abbrev_tac `clean_stack_plan _ _ _ _ reference` >>
  `reference.ps_stack = prefixD ++ core /\ reference.ps_alloc = psL.ps_alloc /\
   reference.ps_spilled = psL.ps_spilled` by gvs[Abbr `reference`] >>
  qspecl_then [`fn`, `pred`, `pred_bb`, `lbl`, `bb`, `reference`, `psL`,
    `prefixD`, `prefixL`, `core`] mp_tac
    fnPlanLineageEntryProductionTheory.analyzed_single_pred_excluded_prefix_cleanup >>
  (impl_tac >- simp[]) >> strip_tac >>
  qexistsl_tac [`choice`,`ops`,`psD with <|ps_stack := core'; ps_alloc := al|>`,
    `prefixD'`,`prefixL'`,`prefD`,`prefL`] >>
  simp[] >>
  gvs[Abbr `reference`,stackPlanTypesTheory.plan_state_component_equality]
QED

Theorem lineage_singleton_block_physical_transfer:
  codegen_ready_fn fn /\ fn_entry_label fn = SOME entry /\ lbl <> entry /\
  cfg_reachable_of (cfg_analyze fn) pred /\
  lookup_block pred fn.fn_blocks = SOME pred_bb /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  MEM lbl (cfg_succs_of (cfg_analyze fn) pred) /\
  cfg_preds_of (cfg_analyze fn) lbl = [pred] /\
  generate_fn_plan_with_cleanup_analyzed (liveness_analyze fn) dfg (cfg_analyze fn)
    ch growth fn spill_base lbl_ctr = SOME (fn_ops,ps_end) /\
  lineage_state (liveness_analyze fn) dfg (cfg_analyze fn) fn
    (init_cleanup_plan_state ch growth spill_base lbl_ctr) lbl psL /\
  dfs_block_state (liveness_analyze fn) dfg (cfg_analyze fn) fn
    (init_cleanup_plan_state ch growth spill_base lbl_ctr) lbl psD /\
  psD.ps_stack = prefixD ++ core /\ psL.ps_stack = prefixL ++ core /\
  (!v. MEM v (live_vars_at (liveness_analyze fn) pred
                  (LENGTH pred_bb.bb_instructions)) ==>
    ~MEM (Var v) prefixD /\ ~MEM (Var v) prefixL) /\
  generate_block_plan (liveness_analyze fn) dfg (cfg_analyze fn) fn bb
    (psD with <|ps_cleanup_height := hD; ps_cleanup_promised := bD|>) =
    SOME (bops,afterD) ==>
  ?choice afterL q residualD residualL prefD prefL.
    generate_block_plan (liveness_analyze fn) dfg (cfg_analyze fn) fn bb
      (psL with <|ps_cleanup_height := NONE; ps_cleanup_promised := choice|>) =
      SOME (bops,afterL) /\
    afterD = q with <|ps_stack := residualD ++ q.ps_stack;
      ps_cleanup_height := hD; ps_cleanup_growth := psD.ps_cleanup_growth;
      ps_cleanup_promised := prefD|> /\
    afterL = q with <|ps_stack := residualL ++ q.ps_stack;
      ps_cleanup_height := NONE; ps_cleanup_growth := psL.ps_cleanup_growth;
      ps_cleanup_promised := prefL|> /\
    (!v. MEM v (live_vars_at (liveness_analyze fn) lbl (LENGTH bb.bb_instructions)) ==>
      ~MEM (Var v) residualD /\ ~MEM (Var v) residualL)
Proof
  strip_tac >>
  drule_all lineage_singleton_paired_setup >>
  disch_then (qspecl_then [`hD`,`bD`] strip_assume_tac) >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[venomExecPropsTheory.lookup_block_MEM,venomExecPropsTheory.lookup_block_label] >>
  `bb <> HD fn.fn_blocks` by
    (irule fnPlanLineageObserverTransportTheory.ready_incoming_block_nonentry >>
     simp[] >> qexists_tac `pred` >> simp[]) >>
  `get_params bb.bb_instructions = [] /\ non_param_insts bb = bb.bb_instructions` by
    metis_tac[fnPlanLineagePhiScheduleTheory.ready_nonentry_block_suffix,optionTheory.SOME_11] >>
  `collect_phis bb.bb_instructions = []` by
    (fs[codegen_ready_fn_def,phis_at_joins_def,listTheory.EVERY_MEM] >>
     gvs[listTheory.NULL_EQ,listTheory.LENGTH,arithmeticTheory.LESS_EQ_REFL]) >>
  `fn_reachable fn bb.bb_label` by
    metis_tac[lineage_state_reachable,fn_reachable_cfg_analyze,codegen_ready_fn_def] >>
  `lineage_state (liveness_analyze fn) dfg (cfg_analyze fn) fn
    (init_cleanup_plan_state ch growth spill_base lbl_ctr) lbl psD` by
    metis_tac[dfs_block_state_lineage_state] >>
  `(!v. MEM v (live_vars_at (liveness_analyze fn) lbl 0) ==>
      MEM (Var v) p0.ps_stack \/ Var v IN FDOM p0.ps_spilled) /\
   (!j. j < LENGTH bb.bb_instructions ==>
      EVERY (\v. ~MEM (Var v) prefixL')
        (live_vars_at (liveness_analyze fn) lbl (SUC j) ++
         (EL j bb.bb_instructions).inst_outputs))` by
    (qpat_x_assum `clean_stack_plan _ _ _ _ (psD with <|ps_cleanup_height := _; ps_cleanup_promised := _|>) = _` kall_tac >>
     qpat_x_assum `lineage_state _ _ _ _ _ _ psD` kall_tac >>
     irule lineage_singleton_setup_core_seed >>
     rpt (first_assum $ irule_at Any) >> simp[listTheory.EVERY_MEM] >>
     qexistsl_tac [`NONE`,`psL.ps_cleanup_growth`,`prefL`] >> simp[]) >>
  `(!v. MEM v (live_vars_at (liveness_analyze fn) lbl 0) ==>
      MEM (Var v) p0.ps_stack \/ Var v IN FDOM p0.ps_spilled) /\
   (!j. j < LENGTH bb.bb_instructions ==>
      EVERY (\v. ~MEM (Var v) prefixD')
        (live_vars_at (liveness_analyze fn) lbl (SUC j) ++
         (EL j bb.bb_instructions).inst_outputs))` by
    (qpat_x_assum `clean_stack_plan _ _ _ _ (psL with <|ps_cleanup_height := _; ps_cleanup_promised := _|>) = _` kall_tac >>
     qpat_x_assum `lineage_state _ _ _ _ _ _ psL` kall_tac >>
     irule lineage_singleton_setup_core_seed >>
     rpt (first_assum $ irule_at Any) >> simp[listTheory.EVERY_MEM] >>
     qexistsl_tac [`hD`,`psD.ps_cleanup_growth`,`prefD`] >> simp[]) >>
  qpat_x_assum `generate_block_plan _ _ _ _ _ _ = _` mp_tac >>
  simp[generate_block_plan_def] >>
  simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
  `!k mid inst targets.
    native_inst_prefix (liveness_analyze fn) dfg (cfg_analyze fn) fn bb.bb_label
      (bb_is_halting bb) 0 (LENGTH bb.bb_instructions) bb.bb_instructions p0 k mid /\
    DROP k bb.bb_instructions = [inst] /\ inst.inst_opcode = JMP /\
    join_target_ops (liveness_analyze fn) fn bb.bb_label inst = SOME targets ==>
    ALL_DISTINCT targets /\
    (!x. MEM x targets ==> MEM x mid.ps_stack \/ x IN FDOM mid.ps_spilled)` by
    (rpt strip_tac >>
     metis_tac[fnPlanLineageNativeTerminalTheory.ordinary_core_terminal_targets]) >>
  drule_at (Pat `generate_block_insts_plan _ _ _ _ _ _ _ _ _ _ _ = _`)
    fnPlanLineageEntryProductionTheory.analyzed_worker_cleanup_replay >>
  disch_then (qspecl_then [`prefixL'`,`NONE`,`psL.ps_cleanup_growth`,`prefL`] mp_tac) >>
  simp[] >> (impl_tac >- first_assum MATCH_ACCEPT_TAC) >> strip_tac >>
  qexistsl_tac [`choice`,`q`,`prefixD'`,`prefixL'`,`prefD`,`prefL`] >> simp[] >>
  `bb.bb_instructions <> []` by
    metis_tac[fnPlanLineagePhiScheduleTheory.ready_nonentry_block_suffix,
      optionTheory.SOME_11,listTheory.APPEND] >>
  `PRE (LENGTH bb.bb_instructions) < LENGTH bb.bb_instructions /\
   SUC (PRE (LENGTH bb.bb_instructions)) = LENGTH bb.bb_instructions` by
    (Cases_on `bb.bb_instructions` >> gvs[]) >>
  qpat_x_assum `!j. _ ==> EVERY (\v. ~MEM (Var v) prefixD') _ /\ _`
    (qspec_then `PRE (LENGTH bb.bb_instructions)` mp_tac) >>
  qpat_x_assum `!j. _ ==> EVERY (\v. ~MEM (Var v) prefixL') _ /\ _`
    (qspec_then `PRE (LENGTH bb.bb_instructions)` mp_tac) >>
  simp[listTheory.EVERY_MEM] >> metis_tac[]
QED

(* The single-predecessor case of lineage_state_block_plan: the step into
   lbl carries the shared core of its predecessor's outgoing stacks. *)
Theorem lineage_state_singleton_block_plan:
  codegen_ready_fn fn /\ fn_entry_label fn = SOME entry /\ lbl <> entry /\
  generate_fn_plan_with_cleanup_analyzed (liveness_analyze fn) dfg (cfg_analyze fn)
    ch growth fn spill_base lbl_ctr = SOME (fn_ops,ps_end) /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  ~(1 < LENGTH (cfg_preds_of (cfg_analyze fn) lbl)) /\
  lineage_state (liveness_analyze fn) dfg (cfg_analyze fn) fn
    (init_cleanup_plan_state ch growth spill_base lbl_ctr) lbl ps /\
  dfs_block_state (liveness_analyze fn) dfg (cfg_analyze fn) fn
    (init_cleanup_plan_state ch growth spill_base lbl_ctr) lbl ps_dfs /\
  generate_block_plan (liveness_analyze fn) dfg (cfg_analyze fn) fn bb ps_dfs =
    SOME (block_ops,ps_dfs_after) ==>
  ?h promised ps_after.
    generate_block_plan (liveness_analyze fn) dfg (cfg_analyze fn) fn bb
      (ps with <| ps_cleanup_height := h; ps_cleanup_promised := promised |>) =
      SOME (block_ops,ps_after) /\
    ps_after.ps_alloc = ps_dfs_after.ps_alloc /\
    ps_after.ps_spilled = ps_dfs_after.ps_spilled /\
    ?prefixL prefixD core.
      ps_after.ps_stack = prefixL ++ core /\
      ps_dfs_after.ps_stack = prefixD ++ core /\
      (!v. MEM v (live_vars_at (liveness_analyze fn) lbl (LENGTH bb.bb_instructions)) ==>
         ~MEM (Var v) prefixL /\ ~MEM (Var v) prefixD)
Proof
  strip_tac >>
  qpat_assum `lineage_state _ _ _ _ _ lbl ps`
    (mp_tac o ONCE_REWRITE_RULE [lineage_state_cases]) >>
  strip_tac >- gvs[] >>
  rename1 `MEM lbl (cfg_succs_of _ p)` >>
  `MEM p (cfg_preds_of (cfg_analyze fn) lbl)` by
    metis_tac[cfgAnalysisPropsTheory.cfg_edge_symmetry_uncond] >>
  `cfg_preds_of (cfg_analyze fn) lbl = [p]` by
    (Cases_on `cfg_preds_of (cfg_analyze fn) lbl` >> gvs[] >>
     Cases_on `t` >> gvs[]) >>
  `ps_dfs.ps_stack = prefixD ++ core` by
    (qspecl_then [`fn`, `liveness_analyze fn`, `dfg`, `ch`, `growth`,
       `spill_base`, `lbl_ctr`, `fn_ops`, `ps_end`, `lbl`, `p`, `ps_dfs`,
       `ps_dfs'`, `bb'`, `block_ops'`, `ps_dfs_after'`] mp_tac
       dfs_block_state_singleton_incoming_stack >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> gvs[]) >>
     disch_then SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  `cfg_reachable_of (cfg_analyze fn) p` by
    metis_tac[dfs_block_state_reachable, codegen_ready_fn_def] >>
  `generate_block_plan (liveness_analyze fn) dfg (cfg_analyze fn) fn bb
     (ps_dfs with <|ps_cleanup_height := ps_dfs.ps_cleanup_height;
                    ps_cleanup_promised := ps_dfs.ps_cleanup_promised|>) =
     SOME (block_ops,ps_dfs_after)` by
    simp[stackPlanTypesTheory.plan_state_component_equality] >>
  `ps.ps_stack = prefixL ++ core` by gvs[] >>
  mp_tac (Q.SPECL [`p`, `bb'`, `ps`, `ps_dfs`, `ps_dfs.ps_cleanup_height`,
                   `ps_dfs.ps_cleanup_promised`, `block_ops`, `ps_dfs_after`]
            (Q.GENL [`pred`, `pred_bb`, `psL`, `psD`, `hD`, `bD`, `bops`,
                     `afterD`] lineage_singleton_block_physical_transfer)) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rpt strip_tac >>
      gvs[]) >>
  strip_tac >>
  qexistsl_tac [`NONE`, `choice`, `afterL`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `afterL = _` SUBST1_TAC >>
  qpat_x_assum `ps_dfs_after = _` SUBST1_TAC >> simp[] >>
  qexistsl_tac [`residualL`, `residualD`, `q.ps_stack`] >> simp[] >>
  rpt strip_tac >> gvs[]
QED

(* An outgoing shared core, as the entry and join cases produce it, in the
   form lineage_state_block_plan states. *)
Theorem outgoing_core_block_plan[local]:
  generate_block_plan lv dfg cfg fn bb ps = SOME (ops,afterL) /\
  afterL = out with ps_stack := prefixL ++ out.ps_stack /\
  afterD = out with ps_stack := prefixD ++ out.ps_stack /\
  (!v. MEM v live ==> ~MEM (Var v) prefixL /\ ~MEM (Var v) prefixD) ==>
  ?h promised ps_after.
    generate_block_plan lv dfg cfg fn bb
      (ps with <| ps_cleanup_height := h; ps_cleanup_promised := promised |>) =
      SOME (ops,ps_after) /\
    ps_after.ps_alloc = afterD.ps_alloc /\
    ps_after.ps_spilled = afterD.ps_spilled /\
    ?prefixL prefixD core.
      ps_after.ps_stack = prefixL ++ core /\
      afterD.ps_stack = prefixD ++ core /\
      (!v. MEM v live ==> ~MEM (Var v) prefixL /\ ~MEM (Var v) prefixD)
Proof
  strip_tac >>
  qexistsl_tac [`ps.ps_cleanup_height`,`ps.ps_cleanup_promised`,`afterL`] >>
  `ps with <|ps_cleanup_height := ps.ps_cleanup_height;
             ps_cleanup_promised := ps.ps_cleanup_promised|> = ps` by
    simp[stackPlanTypesTheory.plan_state_component_equality] >>
  pop_assum SUBST1_TAC >> gvs[] >>
  qexistsl_tac [`prefixL`,`prefixD`,`out.ps_stack`] >> simp[]
QED

(* A lineage state regenerates the block's DFS code, so the code at the
   block's label is the plan of a state that carries the run-time path's
   stack and spill map.  With the cleanup fields taken from the DFS state
   the code can differ: entered from a predecessor whose path elided a
   cleanup, the stack carries more dead_stack_marker entries than on the
   DFS path, and a later clean_stack_plan whose DFS state has no promise
   may fail its height test only on the run-time path; hence the
   existential h, promised.  The two outgoing stacks share a core below
   prefixes that hold none of the block's live-out variables, which is
   what the step into a single-predecessor successor needs. *)
Theorem lineage_state_block_plan:
  !liveness dfg cfg ch growth spill_base lbl_ctr fn fn_ops ps_end lbl bb
   ps ps_dfs block_ops ps_dfs_after.
    liveness = liveness_analyze fn /\ dfg = dfg_build_function fn /\
    cfg = cfg_analyze fn /\ codegen_ready_fn fn /\
    generate_fn_plan_with_cleanup_analyzed liveness dfg cfg ch growth fn
      spill_base lbl_ctr = SOME (fn_ops, ps_end) /\
    EVERY (\bb'. EVERY (\inst. EVERY (\op. op <> dead_stack_marker)
      inst.inst_operands) bb'.bb_instructions) fn.fn_blocks /\
    lookup_block lbl fn.fn_blocks = SOME bb /\
    lineage_state liveness dfg cfg fn
      (init_cleanup_plan_state ch growth spill_base lbl_ctr) lbl ps /\
    dfs_block_state liveness dfg cfg fn
      (init_cleanup_plan_state ch growth spill_base lbl_ctr) lbl ps_dfs /\
    generate_block_plan liveness dfg cfg fn bb ps_dfs =
      SOME (block_ops, ps_dfs_after)
    ==>
    ?h promised ps_after.
      generate_block_plan liveness dfg cfg fn bb
        (ps with <| ps_cleanup_height := h; ps_cleanup_promised := promised |>) =
        SOME (block_ops, ps_after) /\
      ps_after.ps_alloc = ps_dfs_after.ps_alloc /\
      ps_after.ps_spilled = ps_dfs_after.ps_spilled /\
      (?prefixL prefixD core.
         ps_after.ps_stack = prefixL ++ core /\
         ps_dfs_after.ps_stack = prefixD ++ core /\
         (!v. MEM v (live_vars_at liveness lbl (LENGTH bb.bb_instructions)) ==>
            ~MEM (Var v) prefixL /\ ~MEM (Var v) prefixD))
Proof
  rpt gen_tac >> strip_tac >> gvs[] >>
  `?entry. fn_entry_label fn = SOME entry` by
    (Cases_on `fn.fn_blocks` >>
     gvs[listTheory.FIND_thm, venomInstTheory.lookup_block_def,
         venomInstTheory.fn_entry_label_def,
         venomInstTheory.entry_block_def]) >>
  Cases_on `lbl = entry`
  >- (gvs[] >> drule_all lineage_dfs_entry_block_outgoing_core >> strip_tac >>
      irule outgoing_core_block_plan >> metis_tac[]) >>
  Cases_on `1 < LENGTH (cfg_preds_of (cfg_analyze fn) lbl)`
  >- (`cfg_reachable_of (cfg_analyze fn) lbl` by
        metis_tac[dfs_block_state_reachable, codegen_ready_fn_def] >>
      `MEM lbl (cfg_analyze fn).cfg_dfs_pre` by
        (drule (codegen_ready_fn_def |> iffLR) >> strip_tac >>
         drule cfgAnalysisPropsTheory.cfg_analyze_reachable_sets >>
         simp[pred_setTheory.EXTENSION] >> metis_tac[]) >>
      drule_all lineage_dfs_join_block_outgoing_core_actual >> strip_tac >>
      irule outgoing_core_block_plan >> metis_tac[]) >>
  irule lineage_state_singleton_block_plan >> metis_tac[]
QED
