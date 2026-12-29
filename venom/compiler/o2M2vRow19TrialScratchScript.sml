Theory o2M2vRow19TrialScratch
Ancestors
  runtimePeakMemoryStmtAll runtimePeakMemoryStmt runtimePeakMemoryExprAll
  exprEnvAgree runtimeDefaultCompile
  runtimePeakMemoryCode runtimePeakMemoryPackage loweringShapeProps loweringShapeDefs
  loweringStateRelDefs loweringShapeRules loweringCallBudgetHistory unitShapeDefs
  loweringPackageInsts externalEntryShape vyperCompiler moduleLowering
  stmtLowering exprLowering emitHelper compileEnv supportedExprTraverse
  targetPlaceSim vyperTypeCallGraph vyperTypeSystem bodyFullAnnAssign venomWf venomInst
  o2M2vStoreLineScratch o2M2vStoreTrialScratch popTargetPre finite_map
  symbolicSourceCompilerFrame symbolicSourceCompilerCopyFrame
  symbolicSourceCompilerExprFrame supportedTraverseFalse emitHelperProps stmtSimAssign fragExec context simplifyCfgStruct stackPlanTypes sorting venomWfProps venomExecProps
  list rich_list pair
Libs
  monadsyntax

val () = enable_monad "compilation";
val () = enable_monadsyntax ();

(* ===== Control flow ===== *)

(* S0.  Projection: the emit conjunct of the region judgment.
   Rests on: peak_target_region_step_def (runtimePeakMemoryCode:3286),
   first conjunct only. *)
Theorem peak_target_region_step_emit:
  !window allowed binds st st'.
    peak_target_region_step window allowed binds st st' ==>
    peak_target_emit_step allowed st st'
Proof
  simp[peak_target_region_step_def]
QED

(* S0b.  An expression's code jumps only to labels it reserves.
   Rests on: dalloca_windows_compile_expr_all_mutual
   (runtimePeakMemoryExprAll:170) at window := (\c n. T), as
   dalloca_windows_compile_stmt_targets_all (runtimePeakMemoryStmtAll:41)
   instantiates it; peak_compile_expr_from_windows
   (runtimePeakMemoryStmt:1420); S0. *)
Theorem compile_expr_target_emit_step:
  !ce ty e st vv st'.
    compile_state_ok st /\ compile_expr ce ty e st = (vv,st') ==>
    peak_target_emit_step {} st st'
Proof
  rpt strip_tac >>
  irule peak_target_region_step_emit >>
  qexistsl_tac [`{}`,`(\c n. T)`] >>
  irule peak_compile_expr_from_windows >>
  simp[] >> qexistsl_tac [`ce`,`e`,`ty`,`vv`] >>
  simp[preserves_dalloca_windows_def] >>
  mp_tac (Q.INST [`window` |-> `\c n. T`]
       dalloca_windows_compile_expr_all_mutual) >>
  simp[] >> metis_tac[pairTheory.SND]
QED

(* S1.  Successor bridge, instruction level: get_successors scans every
   operand of a terminator (venomInst:777), extend_window_targets drops a
   JNZ's condition (loweringCallBudgetHistory:66); label_positions_ok makes
   that condition no label, inst_shape_ok excludes DJMP, and every other
   terminator has no label operand.
   Rests on: get_successors_def, extend_window_targets_def,
   inst_shape_ok_def (unitShapeDefs:313), label_positions_ok_def (:269). *)
Theorem inst_shape_ok_successors:
  !i l. inst_shape_ok i /\ MEM l (get_successors i) ==>
        MEM l (extend_window_targets i)
Proof
  rpt strip_tac >>
  fs[get_successors_mem_label, inst_shape_ok_def] >>
  Cases_on `i.inst_opcode` >> fs[is_terminator_def] >>
  gvs[is_terminator_def, extend_window_targets_def, get_successors_mem_label,
      label_positions_ok_def, EVERY_MEM, is_label_operand_def] >>
  BasicProvers.every_case_tac >>
  gvs[EVERY_MEM, is_label_operand_def] >> metis_tac[is_label_operand_def]
QED

(* S2.  Successor bridge, block level.
   Rests on: fn_cfg_edge_def (venomWf:574), bb_succs_def (venomInst:807),
   MEM_REVERSE, MEM_nub. *)
Theorem fn_cfg_edge_last_successor:
  !func x y.
    fn_cfg_edge func x y ==>
    ?bb. MEM bb func.fn_blocks /\ bb.bb_label = x /\
         bb.bb_instructions <> [] /\
         MEM y (get_successors (LAST bb.bb_instructions))
Proof
  rw[fn_cfg_edge_def] >>
  qexists_tac `bb` >> simp[] >>
  Cases_on `bb.bb_instructions` >> gvs[bb_succs_def, MEM_REVERSE, MEM_nub]
QED

(* S3.  Packaging: a packaged function's blocks are blocks of the final
   state's stream, for both packagers.
   Rests on: extract_context_with_internals_def (vyperCompiler:175),
   extract_context_def (:109), package_internal_blocks_subset
   (loweringPackageInsts:14), order_abi_encode_blocks_mem (:36),
   mk_venom_context_def, mk_raw_function_def (venomInst:223, :186),
   all_blocks_def (loweringShapeDefs:49). *)
Theorem extract_context_with_internals_blocks:
  !lbl fns st ctx ds func bb.
    extract_context_with_internals lbl fns st = SOME (ctx,ds) /\
    MEM func ctx.ctx_functions /\ MEM bb func.fn_blocks ==>
    MEM bb (all_blocks st)
Proof
  simp[extract_context_with_internals_def, GSYM all_blocks_def,
       AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  drule package_internal_blocks_subset >> strip_tac >>
  gvs[mk_venom_context_def, mk_raw_function_def, MEM_MAP,
      order_abi_encode_blocks_mem] >> metis_tac[]
QED

Theorem extract_context_blocks:
  !lbl st ctx ds func bb.
    extract_context lbl st = (ctx,ds) /\
    MEM func ctx.ctx_functions /\ MEM bb func.fn_blocks ==>
    MEM bb (all_blocks st)
Proof
  simp[extract_context_def, GSYM all_blocks_def] >>
  rpt strip_tac >>
  gvs[mk_venom_context_def, mk_raw_function_def, order_abi_encode_blocks_mem]
QED

(* S3c.  Packaging count: a packaged function holds no more instructions
   of any kind than the final stream.  Used by S8 to turn U3's stream form
   into ao's single definition in fn (the ALLOCA gives at least one).
   Rests on: extract_context_with_internals_def (vyperCompiler:175),
   split_blocks_at_partition (loweringPackageInsts:4),
   order_abi_encode_blocks_perm (:71), state_insts_def
   (loweringShapeDefs:56), fn_insts_def. *)
Theorem row19_package_count[local]:
  !descriptors blocks entry functions P.
    package_internal_blocks descriptors blocks = SOME (entry,functions) ==>
    LENGTH (FILTER P (FLAT (MAP (\b. b.bb_instructions) entry))) <=
      LENGTH (FILTER P (FLAT (MAP (\b. b.bb_instructions) blocks))) /\
    (!func. MEM func functions ==>
       LENGTH (FILTER P (fn_insts func)) <=
       LENGTH (FILTER P (FLAT (MAP (\b. b.bb_instructions) blocks))))
Proof
  Induct >- simp[package_internal_blocks_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp[package_internal_blocks_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule split_blocks_at_partition >> strip_tac >>
  first_x_assum drule >> disch_then (qspec_then `P` strip_assume_tac) >>
  gvs[mk_internal_function_metadata, fn_insts_def, fn_insts_blocks_flat, MAP_APPEND,
      FLAT_APPEND, FILTER_APPEND, LENGTH_APPEND] >>
  rpt strip_tac >> gvs[mk_internal_function_metadata] >> res_tac >> decide_tac
QED

Theorem row19_order_count[local]:
  LENGTH (FILTER P (FLAT (MAP (\b. b.bb_instructions)
    (order_abi_encode_blocks blocks)))) =
  LENGTH (FILTER P (FLAT (MAP (\b. b.bb_instructions) blocks)))
Proof
  irule PERM_LENGTH >> irule PERM_FILTER >> irule PERM_FLAT >>
  irule PERM_MAP >> simp[order_abi_encode_blocks_perm]
QED

Theorem extract_context_with_internals_count:
  !lbl fns st ctx ds func P.
    extract_context_with_internals lbl fns st = SOME (ctx,ds) /\
    MEM func ctx.ctx_functions ==>
    LENGTH (FILTER P (fn_insts func)) <= LENGTH (FILTER P (state_insts st))
Proof
  simp[extract_context_with_internals_def, GSYM all_blocks_def,
       AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  drule row19_package_count >> disch_then (qspec_then `P` strip_assume_tac) >>
  gvs[mk_venom_context_def, mk_raw_function_def, MEM_MAP,
      fn_insts_def, fn_insts_blocks_flat, state_insts_def, row19_order_count] >>
  metis_tac[]
QED

(* S4.  Interval-to-path.  A path that is in a's open block at or after
   a's end either passes b's open block before its last element, or ends
   in b's open block at or after b's end, or its last instruction is one
   the interval [a,b] emitted.
   A successor of an interval block is in allowed = {} or reserved in
   [a,b] (peak_target_emit_step_def, runtimePeakMemoryCode:3273, via S1,
   S2); such a label is not bound at a (compile_state_ok a,
   loweringStateRelDefs:126) and, by U1, not bound after b, so the fn
   block with that label (S3's membership, compile_state_ok_all_blocks_distinct
   externalEntryShape:66) is one the interval opened; blocks the interval
   closed hold only interval instructions (cs_extends_finished_lookup
   :41, cs_extends_open_lookup :51, state_insts_cs_extends
   loweringShapeDefs:348, added_insts_def :90).  ~block_is_terminated a
   (compileEnv:637): a's open block has no terminator yet, so a path
   leaves it only after the interval's own instructions.
   U1 (the DISJOINT conjunct): supplied by U1d at row 19. *)
Theorem row19_current_label[local]:
  MEM st.cs_current_bb (MAP (\bb. bb.bb_label) (all_blocks st))
Proof
  simp[all_blocks_def, MAP_APPEND]
QED

Theorem row19_interval_block[local]:
  cs_extends a b /\ cs_extends b sf /\ compile_state_ok sf /\
  DISJOINT (set (added_labels b sf))
    (compiler_labels_future a.cs_next_label DIFF
     compiler_labels_future b.cs_next_label) /\
  MEM bb (all_blocks sf) /\
  (bb.bb_label = a.cs_current_bb \/
   bb.bb_label IN (compiler_labels_future a.cs_next_label DIFF
                   compiler_labels_future b.cs_next_label)) ==>
  ?prev. MEM prev (all_blocks b) /\ prev.bb_label = bb.bb_label /\
         isPREFIX prev.bb_instructions bb.bb_instructions /\
         (bb.bb_label <> b.cs_current_bb ==> prev = bb)
Proof
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `bb.bb_label NOTIN set (added_labels b sf)` by
    (qpat_assum `cs_extends a b` (assume_tac o MATCH_MP cs_extends_labels) >>
     qpat_assum `cs_extends b sf` (assume_tac o MATCH_MP cs_extends_labels) >>
     drule compile_state_ok_all_blocks_distinct >> simp[ALL_DISTINCT_APPEND] >>
     rpt strip_tac >> fs[pred_setTheory.DISJOINT_DEF, pred_setTheory.EXTENSION] >>
     metis_tac[row19_current_label, MEM_APPEND]) >>
  qpat_assum `cs_extends b sf`
    (strip_assume_tac o MATCH_MP cs_extends_block_stream_labels) >>
  Cases_on `MEM bb (REVERSE b.cs_blocks)`
  >- (qexists_tac `bb` >> fs[all_blocks_def, MEM_APPEND]) >>
  rename1 `all_blocks sf = REVERSE b.cs_blocks ++ mid::tail` >>
  `~MEM bb tail` by
    (strip_tac >> `MEM bb.bb_label (MAP (\b. b.bb_label) tail)` by
       (simp[MEM_MAP] >> metis_tac[]) >>
     metis_tac[]) >>
  `bb = mid` by fs[MEM_APPEND] >>
  qexists_tac `<|bb_label := b.cs_current_bb;
               bb_instructions := b.cs_current_insts|>` >>
  simp[all_blocks_def, MEM_APPEND]
QED

Theorem row19_interval_position[local]:
  cs_extends a b /\ cs_extends b sf /\
  compile_state_ok a /\ compile_state_ok b /\ compile_state_ok sf /\
  DISJOINT (set (added_labels b sf))
    (compiler_labels_future a.cs_next_label DIFF
     compiler_labels_future b.cs_next_label) /\
  MEM bb (all_blocks sf) /\
  (bb.bb_label = a.cs_current_bb \/
   bb.bb_label IN (compiler_labels_future a.cs_next_label DIFF
                   compiler_labels_future b.cs_next_label)) /\
  j < LENGTH bb.bb_instructions /\
  (bb.bb_label = a.cs_current_bb ==> LENGTH a.cs_current_insts <= j) /\
  (bb.bb_label = b.cs_current_bb ==> j < LENGTH b.cs_current_insts) ==>
  MEM (EL j bb.bb_instructions) (added_insts a b)
Proof
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  drule_all row19_interval_block >> strip_tac >>
  `j < LENGTH prev.bb_instructions` by
    (Cases_on `bb.bb_label = b.cs_current_bb` >> fs[] >>
     `prev = <|bb_label := b.cs_current_bb;
              bb_instructions := b.cs_current_insts|>` by
       (irule peak_blocks_same_label >> simp[] >> qexists_tac `b` >>
        simp[all_blocks_def, MEM_APPEND]) >> gvs[]) >>
  `EL j bb.bb_instructions = EL j prev.bb_instructions` by
    fs[IS_PREFIX_APPEND, EL_APPEND1] >>
  qpat_assum `cs_extends a b`
    (strip_assume_tac o MATCH_MP cs_extends_block_stream) >>
  `~MEM prev (REVERSE a.cs_blocks)` by
    (strip_tac >>
     `MEM prev (all_blocks a)` by fs[all_blocks_def] >>
     `prev.bb_label NOTIN compiler_labels_future a.cs_next_label` by
       (irule peak_bound_block_not_future >> simp[]) >>
     `prev.bb_label <> a.cs_current_bb` by
       (fs[compile_state_ok_def, MEM_REVERSE, MEM_MAP] >> metis_tac[]) >>
     fs[pred_setTheory.IN_DIFF] >> metis_tac[]) >>
  qpat_x_assum `MEM prev (all_blocks b)` mp_tac >>
  asm_rewrite_tac[MEM_APPEND, MEM] >> strip_tac
  >- (gvs[] >> fs[EL_APPEND2, LENGTH_APPEND] >> simp[EL_MEM]) >>
  simp[MEM_APPEND, MEM_FLAT, MEM_MAP] >>
  metis_tac[EL_MEM]
QED

Theorem row19_last_after_prefix[local]:
  cs_extends a sf /\ compile_state_ok sf /\ ~block_is_terminated a /\
  MEM bb (all_blocks sf) /\ bb.bb_label = a.cs_current_bb /\
  bb.bb_instructions <> [] /\ MEM y (get_successors (LAST bb.bb_instructions)) ==>
  LENGTH a.cs_current_insts <= LENGTH bb.bb_instructions - 1
Proof
  strip_tac >>
  drule cs_extends_block_stream_labels >> strip_tac >>
  rename1 `all_blocks sf = REVERSE a.cs_blocks ++ mid::tail` >>
  `bb = mid` by
    (irule peak_blocks_same_label >> simp[] >> qexists_tac `sf` >>
     simp[MEM_APPEND]) >>
  fs[IS_PREFIX_APPEND] >>
  Cases_on `l` >> gvs[] >>
  fs[get_successors_mem_label, block_is_terminated_def] >>
  Cases_on `a.cs_current_insts` >> gvs[]
QED

Theorem row19_edge_in_interval[local]:
  peak_target_emit_step {} a b /\ compile_state_ok a /\
  ~block_is_terminated a /\ cs_extends b sf /\ compile_state_ok sf /\
  (!bb'. MEM bb' func.fn_blocks ==> MEM bb' (all_blocks sf)) /\
  EVERY inst_shape_ok (fn_insts func) /\
  DISJOINT (set (added_labels b sf))
    (compiler_labels_future a.cs_next_label DIFF
     compiler_labels_future b.cs_next_label) /\
  fn_cfg_edge func x y /\ x <> b.cs_current_bb /\
  (x = a.cs_current_bb \/
   x IN (compiler_labels_future a.cs_next_label DIFF
         compiler_labels_future b.cs_next_label)) ==>
  y IN (compiler_labels_future a.cs_next_label DIFF
        compiler_labels_future b.cs_next_label)
Proof
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  drule fn_cfg_edge_last_successor >> strip_tac >>
  `MEM bb (all_blocks sf)` by metis_tac[] >>
  fs[peak_target_emit_step_def] >>
  `cs_extends a sf` by metis_tac[cs_extends_trans] >>
  `LENGTH bb.bb_instructions - 1 < LENGTH bb.bb_instructions` by
    (Cases_on `bb.bb_instructions` >> fs[]) >>
  `MEM (EL (LENGTH bb.bb_instructions - 1) bb.bb_instructions)
      (added_insts a b)` by
    (`bb.bb_label = a.cs_current_bb ==>
       LENGTH a.cs_current_insts <= LENGTH bb.bb_instructions - 1` by
       metis_tac[row19_last_after_prefix] >>
     `bb.bb_label <> b.cs_current_bb` by metis_tac[] >>
     irule row19_interval_position >> simp[] >> qexists_tac `sf` >> simp[]) >>
  `MEM (LAST bb.bb_instructions) (added_insts a b)` by
    fs[LAST_EL, arithmeticTheory.PRE_SUB1] >>
  `inst_shape_ok (LAST bb.bb_instructions)` by
    (fs[EVERY_MEM] >> first_assum irule >>
     simp[fn_insts_def, MEM_fn_insts_blocks_iff] >>
     qexists_tac `bb` >> simp[MEM_LAST_NOT_NIL]) >>
  drule_all inst_shape_ok_successors >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem interval_path_exit:
  !a b sf func path bb j k0.
    peak_target_emit_step {} a b /\ compile_state_ok a /\
    ~block_is_terminated a /\
    cs_extends b sf /\ compile_state_ok sf /\
    (!bb'. MEM bb' func.fn_blocks ==> MEM bb' (all_blocks sf)) /\
    EVERY inst_shape_ok (fn_insts func) /\
    DISJOINT (set (added_labels b sf))
      (compiler_labels_future a.cs_next_label DIFF
       compiler_labels_future b.cs_next_label) /\
    is_fn_path func path /\ k0 < LENGTH path /\
    EL k0 path = a.cs_current_bb /\
    MEM bb func.fn_blocks /\ LAST path = bb.bb_label /\
    j < LENGTH bb.bb_instructions /\
    (k0 = LENGTH path - 1 ==> LENGTH a.cs_current_insts <= j) ==>
    (?k. k0 <= k /\ k < LENGTH path - 1 /\ EL k path = b.cs_current_bb) \/
    (bb.bb_label = b.cs_current_bb /\ LENGTH b.cs_current_insts <= j) \/
    MEM (EL j bb.bb_instructions) (added_insts a b)
Proof
  rpt strip_tac >>
  Cases_on `?k. k0 <= k /\ k < LENGTH path - 1 /\
                 EL k path = b.cs_current_bb` >> simp[] >>
  Cases_on `bb.bb_label = b.cs_current_bb /\
            LENGTH b.cs_current_insts <= j` >> simp[] >>
  `!k. k0 <= k /\ k < LENGTH path ==>
       (k = k0 /\ EL k path = a.cs_current_bb) \/
       EL k path IN (compiler_labels_future a.cs_next_label DIFF
                     compiler_labels_future b.cs_next_label)` by
    (Induct >> rpt strip_tac
     >- (`k0 = 0` by decide_tac >> gvs[]) >>
     Cases_on `SUC k = k0` >> simp[] >>
     `k0 <= k /\ k < LENGTH path - 1 /\ k < LENGTH path` by decide_tac >>
     `fn_cfg_edge func (EL k path) (EL (SUC k) path)` by
       metis_tac[trial_path_index_edge] >>
     `EL k path <> b.cs_current_bb` by metis_tac[] >>
     `EL k path = a.cs_current_bb \/
      EL k path IN (compiler_labels_future a.cs_next_label DIFF
                    compiler_labels_future b.cs_next_label)` by metis_tac[] >>
     mp_tac (Q.INST [`x` |-> `EL k path`, `y` |-> `EL (SUC k) path`]
             row19_edge_in_interval) >> simp[]) >>
  `path <> []` by (Cases_on `path` >> fs[]) >>
  `k0 <= LENGTH path - 1 /\ LENGTH path - 1 < LENGTH path` by decide_tac >>
  first_x_assum (qspec_then `LENGTH path - 1` mp_tac) >>
  simp[GSYM arithmeticTheory.PRE_SUB1, GSYM LAST_EL] >>
  strip_tac >>
  `bb.bb_label = a.cs_current_bb ==> LENGTH a.cs_current_insts <= j` by
    (strip_tac >> fs[peak_target_emit_step_def] >>
     fs[compile_state_ok_def, bound_labels_def, pred_setTheory.DISJOINT_DEF,
        pred_setTheory.EXTENSION] >> metis_tac[]) >>
  fs[peak_target_emit_step_def] >>
  `bb.bb_label = b.cs_current_bb ==> j < LENGTH b.cs_current_insts` by
    (strip_tac >> fs[] >> decide_tac) >>
  `bb.bb_label = a.cs_current_bb \/
   bb.bb_label IN (compiler_labels_future a.cs_next_label DIFF
                   compiler_labels_future b.cs_next_label)` by fs[] >>
  irule row19_interval_position >> simp[] >> qexists_tac `sf` >> simp[] >>
  metis_tac[]
QED

(* ===== U1 supplier: statement-level label traversal ===== *)

(* Notation in these comments only (nothing is defined):
     R c d      = compiler_labels_future c.cs_next_label DIFF
                  compiler_labels_future d.cs_next_label,
                  the labels reserved in [c,d];
     OUT c d sf = DISJOINT (set (added_labels d sf)) (R c d),
                  no label reserved in [c,d] is bound after d.
   U1 is OUT sa sb sf.  The traversal carries OUT top-down:
   - top: OUT st0 sf sf holds, added_labels sf sf = [];
   - each level: U1g moves OUT from an enclosing run [a,e] to a sub-run
     [c,d], given what the tail (d,e] binds and that the tail's named
     labels X are not reserved in [c,d];
   - levels: driver (compile_generate_runtime, _grouped_runtime,
     _deploy), list element (U1h, U1i), wrapper (U1e, U1f; a body run
     that is the wrapper's last part has an empty tail), statement list
     (compile_stmts cons: the rest binds only its own labels,
     dalloca_windows_compile_stmt_targets_all, runtimePeakMemoryStmtAll:41,
     binds {}), If and For bodies (U1b, U1c, U1a), AnnAssign (U1d).
   X is disjoint from R c d because each X label was reserved before c
   (a lower counter) or is not a compiler label: entry labels "fn_..."
   (compileUnit:591, compileVyper:1497-1502), internal labels
   "internal ..." (internal_fn_label_prefix, compileEnv:188), while
   fresh_label_output starts with "@" (compileEnv:598).
   Tails compose by runtime_region_partition (runtimePeakMemoryPackage:834)
   and the primitive facts added_labels_new_block, added_labels_emit,
   added_labels_fresh_var, added_labels_fresh_label (externalEntryShape
   :162-184).  An expression's own labels enter only through R: no walk
   of compile_expr (its runs bind inside R by S0b).
   The assembly at an occurrence (every row-19 AnnAssign of a lowered
   unit) is 13.11's traversal, owed and unwritten. *)

(* Label premises of the tail lemmas and where 13.11 gets them.  A tail
   that opens a named label and then compiles code needs compile_state_ok
   after the new_block, which the new_block rule keeps only for an
   external label (peak_target_emit_step_rules, runtimePeakMemoryCode:3458;
   label_external_def, loweringStateRelDefs:115).
   - A glue label from fresh_label (else_lbl, the ctor's exit_lbl, the
     fallback label, a selector case's next_lbl) is external when reserved
     (unbound, counter below cs_next_label) and stays external to the tail
     by label_external_mono (emitHelperProps:2609): the code between binds
     only labels of its own R (S0b; dalloca_windows_compile_stmt_targets_all,
     runtimePeakMemoryStmtAll:41; the binds lemmas here), all with higher
     counters.
   - Runtime entry, match and common labels ("fn_..."): external at the
     driver's initial state by runtime_initial_external
     (runtimePeakMemoryPackage:1665, [local]), kept by label_external_mono;
     distinct by runtime_group_rows_distinct (:2170, [local]) for the
     grouped runtime, and as runtime_ordinary_package_region_windows (:2333)
     derives ALL_DISTINCT (MAP FST exts) in its proof (:2353) for the
     ordinary one (linear selectors: MAP SND sels = MAP FST exts there).
   - Internal labels ("internal ...", runtime_internal_descriptor_labels,
     runtime_linked_internal_descriptor_labels): distinct from
     lowering_context_ok of the packaged context as in
     runtime_finish_region_package's proof (:1725-1750: lowering_context_ok_integrity,
     package_internal_blocks_metadata); external at the internal list's
     state by runtime_initial_external and label_external_mono over the
     external part, which binds only "fn_" and "@" labels
     (runtime_ordinary_package_cut, :1852, [local]; the grouped twin).
   - Deploy: the internal labels are distinct by run_deploy_lowering's
     lowering_context_ok (vyperCompiler:813) the same way; externality at
     the deploy entry state is OWED, a twin of runtime_initial_external for
     "__deploy", then label_external_mono across the constructor, whose
     added labels are "@" labels (compile_stmt_labels,
     externalEntryShape:4423, and deployPeakMemoryBound's regions).
   - exit_lbl or fb_lbl against the internal labels: "@" against
     "internal " (runtime_future_label_prefix, runtimePeakMemoryPackage). *)

(* U1g.  Nesting: OUT of an enclosing run gives OUT of a sub-run.
   Rests on: added_labels_trans (externalEntryShape:102),
   compiler_labels_future_antimono (emitHelperProps). *)
Theorem label_out_nest:
  !a c d e sf X.
    cs_extends a c /\ cs_extends c d /\ cs_extends d e /\ cs_extends e sf /\
    a.cs_next_label <= c.cs_next_label /\
    c.cs_next_label <= d.cs_next_label /\
    d.cs_next_label <= e.cs_next_label /\
    DISJOINT (set (added_labels e sf))
      (compiler_labels_future a.cs_next_label DIFF
       compiler_labels_future e.cs_next_label) /\
    EVERY (\l. l IN X UNION
      (compiler_labels_future d.cs_next_label DIFF
       compiler_labels_future e.cs_next_label)) (added_labels d e) /\
    DISJOINT X
      (compiler_labels_future c.cs_next_label DIFF
       compiler_labels_future d.cs_next_label) ==>
    DISJOINT (set (added_labels d sf))
      (compiler_labels_future c.cs_next_label DIFF
       compiler_labels_future d.cs_next_label)
Proof
  rpt strip_tac >>
  `added_labels d sf = added_labels d e ++ added_labels e sf` by
    metis_tac[added_labels_trans] >>
  `compiler_labels_future c.cs_next_label SUBSET
   compiler_labels_future a.cs_next_label /\
   compiler_labels_future e.cs_next_label SUBSET
   compiler_labels_future d.cs_next_label` by
    simp[compiler_labels_future_antimono] >>
  fs[pred_setTheory.DISJOINT_DEF, pred_setTheory.EXTENSION,
     pred_setTheory.SUBSET_DEF, EVERY_MEM, MEM_APPEND] >>
  metis_tac[]
QED

(* U1d.  Row 19's tail: OUT of the AnnAssign statement's run gives U1 at
   the interval.  After the unwrap the word clause emits one MSTORE, which
   binds no label.
   Rests on: compile_stmt's AnnAssign clause (stmtLowering:903-925), U1g
   with X = {}, S0b, S0c, added_labels_emit. *)
Theorem row19_emit_inst_labels[local]:
  emit_inst opc ops outs st = (r,st') ==>
  cs_extends st st' /\ st.cs_next_label = st'.cs_next_label /\
  added_labels st st' = []
Proof
  strip_tac >> conj_tac >- metis_tac[cs_extends_emit_inst] >>
  gvs[emit_inst_def, comp_bind_def, fresh_id_def, emit_def,
      added_labels_def, all_blocks_def, DROP_LENGTH_TOO_LONG]
QED

(* U1a.  Loop tail, both For forms (range :1359-1367, array :1494-1502):
   after the body it binds only the increment and exit labels, both
   reserved before the body.
   Rests on: emit_jmp_if_not_terminated_def (emitHelper:68), the
   primitive added_labels facts. *)
Theorem loop_tail_binds:
  !incr_lbl exit_lbl cond_lbl v st r st'.
    compile_state_ok st /\
    (do emit_jmp_if_not_terminated incr_lbl;
        new_block incr_lbl;
        new_counter <- emit_op ADD [Var v; Lit 1w];
        emit_inst ASSIGN [new_counter] [v];
        emit_inst JMP [Label cond_lbl] [];
        new_block exit_lbl;
        return ()
     od) st = (r,st') ==>
    cs_extends st st' /\ st.cs_next_label <= st'.cs_next_label /\
    EVERY (\l. l IN {incr_lbl; exit_lbl} UNION
      (compiler_labels_future st.cs_next_label DIFF
       compiler_labels_future st'.cs_next_label)) (added_labels st st')
Proof
  rpt strip_tac >>
  gvs[emit_jmp_if_not_terminated_def, comp_get_def, comp_bind_def,
      comp_ignore_bind_def, comp_return_def] >>
  Cases_on `block_is_terminated st` >>
  gvs[emit_op_def, emit_inst_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
      fresh_id_def, fresh_var_def, emit_def, new_block_def,
      added_labels_def, all_blocks_def, MAP_APPEND, DROP_APPEND,
      DROP_LENGTH_TOO_LONG, cs_extends_def] >>
  gvs[comp_bind_def, comp_ignore_bind_def, comp_return_def, emit_def,
      added_labels_def, all_blocks_def, MAP_APPEND, DROP_APPEND, DROP_LENGTH_TOO_LONG, EVERY_DROP]
QED

Theorem row19_stmt_binds[local]:
  compile_state_ok s ==>
  cs_extends s (SND (compile_stmts ce lc ty ss s)) /\
  s.cs_next_label <= (SND (compile_stmts ce lc ty ss s)).cs_next_label /\
  compile_state_ok (SND (compile_stmts ce lc ty ss s)) /\
  EVERY (\l. l IN (compiler_labels_future s.cs_next_label DIFF
    compiler_labels_future (SND (compile_stmts ce lc ty ss s)).cs_next_label))
    (added_labels s (SND (compile_stmts ce lc ty ss s)))
Proof
  strip_tac >>
  mp_tac (Q.INST [`window` |-> `\c n. T`] dalloca_windows_compile_stmt_targets_all) >>
  simp[] >> disch_then (mp_tac o Q.SPECL [`ce`,`lc`,`ty`,`ss`,`s`] o cj 2) >>
  simp[peak_target_region_step_def, peak_target_emit_step_def]
QED

Theorem row19_bind_compose[local]:
  cs_extends a b /\ cs_extends b c /\
  a.cs_next_label <= b.cs_next_label /\ b.cs_next_label <= c.cs_next_label /\
  EVERY (\l. l IN X UNION (compiler_labels_future a.cs_next_label DIFF
    compiler_labels_future b.cs_next_label)) (added_labels a b) /\
  EVERY (\l. l IN Y UNION (compiler_labels_future b.cs_next_label DIFF
    compiler_labels_future c.cs_next_label)) (added_labels b c) ==>
  cs_extends a c /\ a.cs_next_label <= c.cs_next_label /\
  EVERY (\l. l IN (X UNION Y) UNION (compiler_labels_future a.cs_next_label DIFF
    compiler_labels_future c.cs_next_label)) (added_labels a c)
Proof
  strip_tac >>
  `cs_extends a c /\ a.cs_next_label <= c.cs_next_label` by metis_tac[cs_extends_trans, arithmeticTheory.LESS_EQ_TRANS] >>
  `added_labels a c = added_labels a b ++ added_labels b c` by metis_tac[added_labels_trans] >>
  `compiler_labels_future b.cs_next_label SUBSET compiler_labels_future a.cs_next_label /\
    compiler_labels_future c.cs_next_label SUBSET compiler_labels_future b.cs_next_label` by
     simp[compiler_labels_future_antimono] >>
  fs[EVERY_MEM, pred_setTheory.SUBSET_DEF] >> metis_tac[]
QED

(* U1c.  If, after the else body (stmtLowering:1293-1300); tt is the then
   branch's termination flag.
   Rests on: the primitive added_labels facts. *)
Theorem if_else_tail_binds:
  !tt exit_lbl st r st'.
    compile_state_ok st /\
    (do cs_after_else <- comp_get;
        else_terminated <- return (block_is_terminated cs_after_else);
        emit_jmp_if_not_terminated exit_lbl;
        if ~tt \/ ~else_terminated then
          do new_block exit_lbl; return () od
        else return ()
     od) st = (r,st') ==>
    cs_extends st st' /\ st.cs_next_label <= st'.cs_next_label /\
    EVERY (\l. l IN {exit_lbl} UNION
      (compiler_labels_future st.cs_next_label DIFF
       compiler_labels_future st'.cs_next_label)) (added_labels st st')
Proof
  rpt strip_tac >>
  gvs[emit_jmp_if_not_terminated_def, comp_get_def, comp_bind_def,
      comp_ignore_bind_def, comp_return_def] >>
  Cases_on `block_is_terminated st` >> Cases_on `tt` >>
  gvs[emit_inst_def, comp_bind_def, fresh_id_def, emit_def, new_block_def,
      added_labels_def, all_blocks_def, MAP_APPEND, DROP_APPEND,
      DROP_LENGTH_TOO_LONG, cs_extends_def, comp_return_def] >>
  gvs[comp_return_def, added_labels_def, all_blocks_def, MAP_APPEND,
      DROP_APPEND, DROP_LENGTH_TOO_LONG, EVERY_DROP]
QED

(* U1b.  If, after the then body (stmtLowering:1287-1300): it binds the
   else and exit labels, both reserved before the then body, and what the
   else body reserves itself.
   label_external st else_lbl keeps compile_state_ok after new_block
   else_lbl, which the else body's binds fact needs; supplier: the glue
   rule in the label-premise comment above.
   Rests on: dalloca_windows_compile_stmt_targets_all
   (runtimePeakMemoryStmtAll:41, binds {}), runtime_region_partition, the
   primitive added_labels facts. *)
Theorem if_then_tail_binds:
  !cenv lc ty else_body else_lbl exit_lbl st r st'.
    compile_state_ok st /\ label_external st else_lbl /\
    (do cs_after_then <- comp_get;
        then_terminated <- return (block_is_terminated cs_after_then);
        emit_jmp_if_not_terminated exit_lbl;
        new_block else_lbl;
        compile_stmts cenv lc ty else_body;
        cs_after_else <- comp_get;
        else_terminated <- return (block_is_terminated cs_after_else);
        emit_jmp_if_not_terminated exit_lbl;
        if ~then_terminated \/ ~else_terminated then
          do new_block exit_lbl; return () od
        else return ()
     od) st = (r,st') ==>
    cs_extends st st' /\ st.cs_next_label <= st'.cs_next_label /\
    EVERY (\l. l IN {else_lbl; exit_lbl} UNION
      (compiler_labels_future st.cs_next_label DIFF
       compiler_labels_future st'.cs_next_label)) (added_labels st st')
Proof
  rpt strip_tac >>
  fs[comp_get_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
     pairTheory.UNCURRY] >>
  qabbrev_tac `a = SND (emit_jmp_if_not_terminated exit_lbl st)` >>
  qabbrev_tac `b = SND (new_block else_lbl a)` >>
  qabbrev_tac `d = SND (compile_stmts cenv lc ty else_body b)` >>
  `cs_extends st a /\ compile_state_ok a /\ a.cs_next_label = st.cs_next_label /\
    bound_labels a = bound_labels st /\ added_labels st a = []` by
    (qunabbrev_tac `a` >> simp[emit_jmp_if_not_terminated_def, comp_get_def, comp_bind_def, comp_return_def] >>
     IF_CASES_TAC >- simp[comp_return_def, added_labels_def, cs_extends_def] >>
     Cases_on `emit_inst JMP [Label exit_lbl] [] st` >>
     drule row19_emit_inst_labels >> drule_all compile_state_ok_emit_inst >> simp[]) >>
  `label_external a else_lbl` by fs[label_external_def] >>
  `cs_extends a b /\ compile_state_ok b /\ b.cs_next_label = a.cs_next_label /\
    added_labels a b = [else_lbl]` by
    (qunabbrev_tac `b` >> Cases_on `new_block else_lbl a` >>
     drule_all compile_state_ok_new_block >> strip_tac >>
     drule cs_extends_new_block >> drule added_labels_new_block >> simp[]) >>
  `cs_extends st b /\ added_labels st b = [else_lbl]` by
    metis_tac[cs_extends_trans, added_labels_trans, APPEND_NIL] >>
  `cs_extends b d /\ b.cs_next_label <= d.cs_next_label /\ compile_state_ok d /\
    EVERY (\l. l IN compiler_labels_future b.cs_next_label DIFF
       compiler_labels_future d.cs_next_label) (added_labels b d)` by
    (qunabbrev_tac `d` >> irule row19_stmt_binds >> simp[]) >>
  `cs_extends d st' /\ d.cs_next_label <= st'.cs_next_label /\
    EVERY (\l. l IN {exit_lbl} UNION
      (compiler_labels_future d.cs_next_label DIFF compiler_labels_future st'.cs_next_label))
      (added_labels d st')` by
    (irule if_else_tail_binds >> simp[] >> qexists_tac `block_is_terminated st` >>
     simp[comp_get_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
       pairTheory.UNCURRY]) >>
  `cs_extends st st' /\ cs_extends st d` by metis_tac[cs_extends_trans] >>
  `st.cs_next_label <= d.cs_next_label /\ st.cs_next_label <= st'.cs_next_label` by decide_tac >>
  `added_labels st st' = [else_lbl] ++ added_labels b d ++ added_labels d st'` by
    metis_tac[added_labels_trans, APPEND_ASSOC] >>
  `compiler_labels_future st'.cs_next_label SUBSET compiler_labels_future d.cs_next_label /\
    compiler_labels_future d.cs_next_label SUBSET compiler_labels_future st.cs_next_label` by
     simp[compiler_labels_future_antimono] >>
  fs[EVERY_MEM, pred_setTheory.SUBSET_DEF] >> metis_tac[]
QED

(* U1e.  Function wrappers after the body: the guarded body
   (moduleLowering:644-654; external, fallback and common bodies end in
   it, :658, :669, :930) and the internal function (:750-759).  Neither
   binds a label.
   Rests on: runtime_region_locking (runtimePeakMemoryPackage:708), the
   primitive added_labels facts. *)
Theorem body_tail_binds:
  (!nr nkey ut iv (ret:type option) st r st'.
     compile_state_ok st /\
     (do cs <- comp_get;
         if block_is_terminated cs then return ()
         else
           do (if nr then compile_nonreentrant_unlock nkey ut iv
               else return ());
              (case ret of
                 SOME _ => emit_inst INVALID [] []
               | NONE => emit_inst STOP [] [])
           od
      od) st = (r,st') ==>
     cs_extends st st' /\ st.cs_next_label <= st'.cs_next_label /\
     EVERY (\l. l IN
       (compiler_labels_future st.cs_next_label DIFF
        compiler_labels_future st'.cs_next_label)) (added_labels st st')) /\
  (!nr nkey ut iv (ret:type option) rpc st r st'.
     compile_state_ok st /\
     (do cs <- comp_get;
         (if block_is_terminated cs then return ()
          else
            do (if nr then compile_nonreentrant_unlock nkey ut iv
                else return ());
               (case ret of
                  NONE => emit_inst RET [rpc] []
                | SOME _ => emit_inst INVALID [] [])
            od);
         return ()
      od) st = (r,st') ==>
     cs_extends st st' /\ st.cs_next_label <= st'.cs_next_label /\
     EVERY (\l. l IN
       (compiler_labels_future st.cs_next_label DIFF
        compiler_labels_future st'.cs_next_label)) (added_labels st st'))
Proof
  rpt conj_tac >> rpt strip_tac >>
  gvs[comp_get_def, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  Cases_on `block_is_terminated st` >> Cases_on `nr` >>
  Cases_on `ret` >> Cases_on `iv` >> Cases_on `ut` >>
  gvs[compile_nonreentrant_unlock_def, emit_inst_def, emit_void_def,
      comp_bind_def, comp_ignore_bind_def, comp_return_def,
      fresh_id_def, emit_def, added_labels_def, all_blocks_def,
      DROP_LENGTH_TOO_LONG, cs_extends_def] >>
  REWRITE_TAC[GSYM APPEND_ASSOC] >> simp[]
QED

Theorem row19_bind_rule[local]:
  cs_extends s (SND (m s)) /\
  s.cs_next_label <= (SND (m s)).cs_next_label /\
  compile_state_ok (SND (m s)) /\
  EVERY (\l. l IN X UNION (compiler_labels_future s.cs_next_label DIFF
     compiler_labels_future (SND (m s)).cs_next_label)) (added_labels s (SND (m s))) /\
  (!x t. compile_state_ok t ==>
    cs_extends t (SND (f x t)) /\ t.cs_next_label <= (SND (f x t)).cs_next_label /\
    compile_state_ok (SND (f x t)) /\
    EVERY (\l. l IN X UNION (compiler_labels_future t.cs_next_label DIFF
      compiler_labels_future (SND (f x t)).cs_next_label)) (added_labels t (SND (f x t)))) ==>
  cs_extends s (SND (comp_bind m f s)) /\
  s.cs_next_label <= (SND (comp_bind m f s)).cs_next_label /\
  compile_state_ok (SND (comp_bind m f s)) /\
  EVERY (\l. l IN X UNION (compiler_labels_future s.cs_next_label DIFF
     compiler_labels_future (SND (comp_bind m f s)).cs_next_label))
     (added_labels s (SND (comp_bind m f s)))
Proof
  Cases_on `m s` >> simp[comp_bind_def] >> strip_tac >>
  first_x_assum (qspecl_then [`q`,`r`] mp_tac) >> simp[] >> strip_tac >>
  rename1 `m s = (x,t)` >>
  qabbrev_tac `u = SND (f x t)` >>
  mp_tac (Q.INST [`Y` |-> `X`, `a` |-> `s`, `b` |-> `t`, `c` |-> `u`]
    row19_bind_compose) >> simp[]
QED

Theorem row19_empty_bind[local]:
  cs_extends s (SND (m s)) /\ s.cs_next_label <= (SND (m s)).cs_next_label /\
  compile_state_ok (SND (m s)) /\
  EVERY (\l. l IN (compiler_labels_future s.cs_next_label DIFF
     compiler_labels_future (SND (m s)).cs_next_label)) (added_labels s (SND (m s))) /\
  (!x t. compile_state_ok t ==>
    cs_extends t (SND (f x t)) /\ t.cs_next_label <= (SND (f x t)).cs_next_label /\
    compile_state_ok (SND (f x t)) /\
    EVERY (\l. l IN (compiler_labels_future t.cs_next_label DIFF
      compiler_labels_future (SND (f x t)).cs_next_label)) (added_labels t (SND (f x t)))) ==>
  cs_extends s (SND (comp_bind m f s)) /\
  s.cs_next_label <= (SND (comp_bind m f s)).cs_next_label /\
  compile_state_ok (SND (comp_bind m f s)) /\
  EVERY (\l. l IN (compiler_labels_future s.cs_next_label DIFF
     compiler_labels_future (SND (comp_bind m f s)).cs_next_label))
     (added_labels s (SND (comp_bind m f s)))
Proof
  mp_tac (Q.INST [`X` |-> `{}:string set`] row19_bind_rule) >> simp[]
QED

Theorem row19_empty_primitives[local]:
  compile_state_ok s ==>
    (cs_extends s (SND (emit_op opc ops s)) /\
     s.cs_next_label <= (SND (emit_op opc ops s)).cs_next_label /\
     compile_state_ok (SND (emit_op opc ops s)) /\
     EVERY (\l. l IN compiler_labels_future s.cs_next_label DIFF
       compiler_labels_future (SND (emit_op opc ops s)).cs_next_label)
       (added_labels s (SND (emit_op opc ops s)))) /\
    (cs_extends s (SND (emit_void opc ops s)) /\
     s.cs_next_label <= (SND (emit_void opc ops s)).cs_next_label /\
     compile_state_ok (SND (emit_void opc ops s)) /\
     EVERY (\l. l IN compiler_labels_future s.cs_next_label DIFF
       compiler_labels_future (SND (emit_void opc ops s)).cs_next_label)
       (added_labels s (SND (emit_void opc ops s)))) /\
    (cs_extends s (SND (emit_inst opc ops outs s)) /\
     s.cs_next_label <= (SND (emit_inst opc ops outs s)).cs_next_label /\
     compile_state_ok (SND (emit_inst opc ops outs s)) /\
     EVERY (\l. l IN compiler_labels_future s.cs_next_label DIFF
       compiler_labels_future (SND (emit_inst opc ops outs s)).cs_next_label)
       (added_labels s (SND (emit_inst opc ops outs s))))
Proof
  strip_tac >>
  Cases_on `emit_op opc ops s` >> Cases_on `emit_void opc ops s` >>
  Cases_on `emit_inst opc ops outs s` >>
  drule_all compile_state_ok_emit_op >> drule_all compile_state_ok_emit_void >>
  drule_all compile_state_ok_emit_inst >> strip_tac >> strip_tac >> strip_tac >>
  simp[] >>
  mp_tac (Q.SPECL [`opc`,`ops`,`s`,`\l:string. F`] emit_op_labels) >>
  mp_tac (Q.SPECL [`opc`,`ops`,`s`,`\l:string. F`] emit_void_labels) >>
  mp_tac (Q.SPECL [`opc`,`ops`,`outs`,`s`,`\l:string. F`] emit_inst_labels) >>
  simp[EVERY_MEM, MEM] >> strip_tac >> strip_tac >> strip_tac >>
  metis_tac[NOT_NULL_MEM, NULL_EQ]
QED

Theorem row19_region_primitives[local]:
  compile_state_ok s ==>
    (cs_extends s (SND (compile_alloc_buffer n s)) /\
     s.cs_next_label <= (SND (compile_alloc_buffer n s)).cs_next_label /\
     compile_state_ok (SND (compile_alloc_buffer n s)) /\
     EVERY (\l. l IN compiler_labels_future s.cs_next_label DIFF
       compiler_labels_future (SND (compile_alloc_buffer n s)).cs_next_label)
       (added_labels s (SND (compile_alloc_buffer n s)))) /\
    (cs_extends s (SND (compile_nonreentrant_lock key tr vw s)) /\
     s.cs_next_label <= (SND (compile_nonreentrant_lock key tr vw s)).cs_next_label /\
     compile_state_ok (SND (compile_nonreentrant_lock key tr vw s)) /\
     EVERY (\l. l IN compiler_labels_future s.cs_next_label DIFF
       compiler_labels_future (SND (compile_nonreentrant_lock key tr vw s)).cs_next_label)
       (added_labels s (SND (compile_nonreentrant_lock key tr vw s)))) /\
    (cs_extends s (SND (compile_nonreentrant_unlock key tr vw s)) /\
     s.cs_next_label <= (SND (compile_nonreentrant_unlock key tr vw s)).cs_next_label /\
     compile_state_ok (SND (compile_nonreentrant_unlock key tr vw s)) /\
     EVERY (\l. l IN compiler_labels_future s.cs_next_label DIFF
       compiler_labels_future (SND (compile_nonreentrant_unlock key tr vw s)).cs_next_label)
       (added_labels s (SND (compile_nonreentrant_unlock key tr vw s))))
Proof
  strip_tac >>
  mp_tac (Q.INST [`w` |-> `\c n. T`,`a` |-> `{}`]
    runtimePeakMemoryPackageTheory.runtime_region_alloc_buffer) >>
  mp_tac (Q.INST [`w` |-> `\c n. T`,`a` |-> `{}`,`view` |-> `vw`]
    runtimePeakMemoryPackageTheory.runtime_region_locking) >>
  simp[peak_target_region_step_def, peak_target_emit_step_def]
QED

Theorem row19_abi_binds[local]:
  compile_state_ok s ==>
  cs_extends s (SND (compile_register_abi_arg ce name prim dyn info bytes off CALLDATALOAD hi adj s)) /\
  s.cs_next_label <= (SND (compile_register_abi_arg ce name prim dyn info bytes off CALLDATALOAD hi adj s)).cs_next_label /\
  compile_state_ok (SND (compile_register_abi_arg ce name prim dyn info bytes off CALLDATALOAD hi adj s)) /\
  EVERY (\l. l IN compiler_labels_future s.cs_next_label DIFF
    compiler_labels_future (SND (compile_register_abi_arg ce name prim dyn info bytes off CALLDATALOAD hi adj s)).cs_next_label)
    (added_labels s (SND (compile_register_abi_arg ce name prim dyn info bytes off CALLDATALOAD hi adj s)))
Proof
  strip_tac >>
  mp_tac (Q.INST [`w` |-> `\c n. T`,`a` |-> `{}`,`opc` |-> `CALLDATALOAD`]
    runtimePeakMemoryPackageTheory.runtime_region_register_abi_arg) >>
  simp[peak_target_region_step_def, peak_target_emit_step_def]
QED

val row19_wrap_rules = [row19_stmt_binds, row19_empty_primitives,
    row19_region_primitives,row19_abi_binds];
val row19_empty_bind_simp = SIMP_RULE (srw_ss()) [] row19_empty_bind;
fun row19_step_tac rules =
  let val rws = row19_wrap_rules @ rules
      val simps = map (SIMP_RULE (srw_ss()) []) rws @ rws
  in FIRST [
    irule row19_empty_bind,
    irule row19_empty_bind_simp,
    CHANGED_TAC (PURE_REWRITE_TAC[comp_ignore_bind_def] >> BETA_TAC),
    GEN_TAC, DISCH_TAC,
    (fs (simps @ [comp_return_def,comp_get_def,cs_extends_def,added_labels_def]) >> NO_TAC),
    BasicProvers.TOP_CASE_TAC, CONJ_TAC,
    (fs (simps @ [comp_bind_def,comp_return_def,pairTheory.UNCURRY]) >> NO_TAC)]
  end;
fun row19_wrap_tac rules = rpt (row19_step_tac rules);

Theorem row19_positional_binds[local]:
  !args ce off s. compile_state_ok s ==>
  cs_extends s (SND (compile_register_positional_args ce args off s)) /\
  s.cs_next_label <= (SND (compile_register_positional_args ce args off s)).cs_next_label /\
  compile_state_ok (SND (compile_register_positional_args ce args off s)) /\
  EVERY (\l. l IN compiler_labels_future s.cs_next_label DIFF
    compiler_labels_future (SND (compile_register_positional_args ce args off s)).cs_next_label)
    (added_labels s (SND (compile_register_positional_args ce args off s)))
Proof
  Induct >- simp[compile_register_positional_args_def, comp_return_def, cs_extends_def, added_labels_def] >>
  gen_tac >> PairCases_on `h` >> simp[compile_register_positional_args_def] >>
  row19_wrap_tac []
QED

Theorem row19_guarded_binds[local]:
  compile_state_ok s ==>
  cs_extends s (SND (compile_guarded_body ce nr k tr vw ss rt s)) /\
  s.cs_next_label <= (SND (compile_guarded_body ce nr k tr vw ss rt s)).cs_next_label /\
  compile_state_ok (SND (compile_guarded_body ce nr k tr vw ss rt s)) /\
  EVERY (\l. l IN compiler_labels_future s.cs_next_label DIFF
    compiler_labels_future (SND (compile_guarded_body ce nr k tr vw ss rt s)).cs_next_label)
    (added_labels s (SND (compile_guarded_body ce nr k tr vw ss rt s)))
Proof
  simp[compile_guarded_body_def] >> row19_wrap_tac []
QED

Theorem row19_materialize_binds[local]:
  !params ce s. compile_state_ok s ==>
  cs_extends s (SND (materialize_internal_params ce params s)) /\
  s.cs_next_label <= (SND (materialize_internal_params ce params s)).cs_next_label /\
  compile_state_ok (SND (materialize_internal_params ce params s)) /\
  EVERY (\l. l IN compiler_labels_future s.cs_next_label DIFF
    compiler_labels_future (SND (materialize_internal_params ce params s)).cs_next_label)
    (added_labels s (SND (materialize_internal_params ce params s)))
Proof
  Induct >- simp[materialize_internal_params_def, comp_return_def, cs_extends_def, added_labels_def] >>
  gen_tac >> PairCases_on `h` >> simp[materialize_internal_params_def] >>
  row19_wrap_tac []
QED

Theorem row19_prologue_binds[local]:
  !params ce idx s. compile_state_ok s ==>
  cs_extends s (SND (compile_internal_prologue_args ce params idx s)) /\
  s.cs_next_label <= (SND (compile_internal_prologue_args ce params idx s)).cs_next_label /\
  compile_state_ok (SND (compile_internal_prologue_args ce params idx s)) /\
  EVERY (\l. l IN compiler_labels_future s.cs_next_label DIFF
    compiler_labels_future (SND (compile_internal_prologue_args ce params idx s)).cs_next_label)
    (added_labels s (SND (compile_internal_prologue_args ce params idx s)))
Proof
  Induct >- simp[compile_internal_prologue_args_def, comp_return_def, cs_extends_def, added_labels_def] >>
  gen_tac >> PairCases_on `h` >> simp[compile_internal_prologue_args_def] >>
  row19_wrap_tac [row19_materialize_binds]
QED

Theorem row19_fixed_binds[local]:
  compile_state_ok s ==>
  cs_extends s (SND (compile_fixed_region_with_id n s)) /\
  s.cs_next_label <= (SND (compile_fixed_region_with_id n s)).cs_next_label /\
  compile_state_ok (SND (compile_fixed_region_with_id n s)) /\
  EVERY (\l. l IN compiler_labels_future s.cs_next_label DIFF
    compiler_labels_future (SND (compile_fixed_region_with_id n s)).cs_next_label)
    (added_labels s (SND (compile_fixed_region_with_id n s)))
Proof
  simp[compile_fixed_region_with_id_def, comp_bind_def, comp_ignore_bind_def,
    comp_return_def, fresh_id_def, fresh_var_def, emit_def, cs_extends_def,
    added_labels_def, all_blocks_def, DROP_LENGTH_TOO_LONG, compile_state_ok_def, bound_labels_def]
QED

Theorem row19_unlock_tail_binds[local]:
  compile_state_ok s ==>
  cs_extends s (SND ((do
    (if nr then compile_nonreentrant_unlock k tr vw else return ());
    case (rt:type option) of NONE => emit_inst RET [pc] [] | SOME _ => emit_inst INVALID [] []
  od) s)) /\
  s.cs_next_label <= (SND ((do
    (if nr then compile_nonreentrant_unlock k tr vw else return ());
    case (rt:type option) of NONE => emit_inst RET [pc] [] | SOME _ => emit_inst INVALID [] []
  od) s)).cs_next_label /\
  compile_state_ok (SND ((do
    (if nr then compile_nonreentrant_unlock k tr vw else return ());
    case (rt:type option) of NONE => emit_inst RET [pc] [] | SOME _ => emit_inst INVALID [] []
  od) s)) /\
  EVERY (\l. l IN compiler_labels_future s.cs_next_label DIFF
    compiler_labels_future (SND ((do
      (if nr then compile_nonreentrant_unlock k tr vw else return ());
      case (rt:type option) of NONE => emit_inst RET [pc] [] | SOME _ => emit_inst INVALID [] []
    od) s)).cs_next_label)
    (added_labels s (SND ((do
      (if nr then compile_nonreentrant_unlock k tr vw else return ());
      case (rt:type option) of NONE => emit_inst RET [pc] [] | SOME _ => emit_inst INVALID [] []
    od) s)))
Proof
  strip_tac >> PURE_REWRITE_TAC[comp_ignore_bind_def] >>
  irule row19_empty_bind >> reverse conj_tac
  >- (Cases_on `nr` >> simp[] >> row19_wrap_tac []) >>
  rpt gen_tac >> strip_tac >> Cases_on `rt` >> simp[] >> row19_wrap_tac []
QED

Theorem row19_internal_binds[local]:
  compile_state_ok s ==>
  cs_extends s (SND (compile_internal_function ce params hr nr k tr vw ctor il ss rt s)) /\
  s.cs_next_label <= (SND (compile_internal_function ce params hr nr k tr vw ctor il ss rt s)).cs_next_label /\
  compile_state_ok (SND (compile_internal_function ce params hr nr k tr vw ctor il ss rt s)) /\
  EVERY (\l. l IN compiler_labels_future s.cs_next_label DIFF
    compiler_labels_future (SND (compile_internal_function ce params hr nr k tr vw ctor il ss rt s)).cs_next_label)
    (added_labels s (SND (compile_internal_function ce params hr nr k tr vw ctor il ss rt s)))
Proof
  PURE_REWRITE_TAC[compile_internal_function_def] >>
  strip_tac >> PURE_REWRITE_TAC[comp_ignore_bind_def] >>
  irule row19_empty_bind >> reverse conj_tac
   >- (IF_CASES_TAC >>
      simp[comp_bind_def, pairTheory.UNCURRY, comp_return_def,
        row19_fixed_binds, SIMP_RULE (srw_ss()) [] row19_fixed_binds] >>
      simp[cs_extends_def, added_labels_def]) >>
  rpt gen_tac >> strip_tac >> BETA_TAC >> irule row19_empty_bind >> reverse conj_tac
  >- row19_wrap_tac [] >>
  rpt gen_tac >> strip_tac >> BETA_TAC >> irule row19_empty_bind >> reverse conj_tac
  >- row19_wrap_tac [] >>
  rpt gen_tac >> strip_tac >> BETA_TAC >> irule row19_empty_bind >> reverse conj_tac
  >- row19_wrap_tac [row19_prologue_binds] >>
  rpt gen_tac >> strip_tac >> BETA_TAC >> irule row19_empty_bind >> reverse conj_tac
  >- row19_wrap_tac [] >>
  rpt gen_tac >> strip_tac >> BETA_TAC >> irule row19_empty_bind >> reverse conj_tac
  >- row19_wrap_tac [] >>
  rpt gen_tac >> strip_tac >> BETA_TAC >> irule row19_empty_bind >> reverse conj_tac
  >- row19_wrap_tac [] >>
  rpt gen_tac >> strip_tac >> BETA_TAC >> irule row19_empty_bind >> reverse conj_tac
  >- row19_wrap_tac [] >>
  rpt gen_tac >> strip_tac >> BETA_TAC >> irule row19_empty_bind >> reverse conj_tac
  >- row19_wrap_tac [] >>
  rpt gen_tac >> strip_tac >> BETA_TAC >> irule row19_empty_bind >> reverse conj_tac
  >- row19_wrap_tac [] >>
  rpt gen_tac >> strip_tac >> BETA_TAC >> irule row19_empty_bind >> reverse conj_tac
  >- row19_wrap_tac [] >>
  rpt gen_tac >> strip_tac >> BETA_TAC >> irule row19_empty_bind >> reverse conj_tac
  >- (BasicProvers.TOP_CASE_TAC
      >- simp[comp_return_def,cs_extends_def,added_labels_def] >>
      simp[row19_unlock_tail_binds, REWRITE_RULE [comp_ignore_bind_def] row19_unlock_tail_binds]) >>
  row19_wrap_tac []
QED

Theorem row19_external_body_binds[local]:
  compile_state_ok s ==>
  cs_extends s (SND (compile_external_function_body ce args nr k tr vw ss rt s)) /\
  s.cs_next_label <= (SND (compile_external_function_body ce args nr k tr vw ss rt s)).cs_next_label /\
  compile_state_ok (SND (compile_external_function_body ce args nr k tr vw ss rt s)) /\
  EVERY (\l. l IN compiler_labels_future s.cs_next_label DIFF
    compiler_labels_future (SND (compile_external_function_body ce args nr k tr vw ss rt s)).cs_next_label)
    (added_labels s (SND (compile_external_function_body ce args nr k tr vw ss rt s)))
Proof
  simp[compile_external_function_body_def] >>
  row19_wrap_tac [row19_positional_binds,row19_guarded_binds]
QED

Theorem row19_common_binds[local]:
  compile_state_ok s ==>
  cs_extends s (SND (compile_common_function_body ce args kwvars nr k tr vw ss rt s)) /\
  s.cs_next_label <= (SND (compile_common_function_body ce args kwvars nr k tr vw ss rt s)).cs_next_label /\
  compile_state_ok (SND (compile_common_function_body ce args kwvars nr k tr vw ss rt s)) /\
  EVERY (\l. l IN compiler_labels_future s.cs_next_label DIFF
    compiler_labels_future (SND (compile_common_function_body ce args kwvars nr k tr vw ss rt s)).cs_next_label)
    (added_labels s (SND (compile_common_function_body ce args kwvars nr k tr vw ss rt s)))
Proof
  simp[compile_common_function_body_def] >>
  row19_wrap_tac [row19_positional_binds,row19_guarded_binds]
QED

Theorem row19_fallback_binds[local]:
  compile_state_ok s ==>
  cs_extends s (SND (compile_fallback_body ce pay nr k tr vw ss rt s)) /\
  s.cs_next_label <= (SND (compile_fallback_body ce pay nr k tr vw ss rt s)).cs_next_label /\
  compile_state_ok (SND (compile_fallback_body ce pay nr k tr vw ss rt s)) /\
  EVERY (\l. l IN compiler_labels_future s.cs_next_label DIFF
    compiler_labels_future (SND (compile_fallback_body ce pay nr k tr vw ss rt s)).cs_next_label)
    (added_labels s (SND (compile_fallback_body ce pay nr k tr vw ss rt s)))
Proof
  PURE_REWRITE_TAC[compile_fallback_body_def,comp_ignore_bind_def] >> strip_tac >>
  irule row19_empty_bind >> reverse conj_tac
  >- (Cases_on `pay` >>
      fs[comp_return_def, comp_bind_def, emit_op_def, emit_void_def, fresh_id_def,
         fresh_var_def, emit_def, comp_ignore_bind_def, cs_extends_def, added_labels_def,
         all_blocks_def, DROP_LENGTH_TOO_LONG, compile_state_ok_def,bound_labels_def] >>
      REWRITE_TAC[GSYM APPEND_ASSOC] >> simp[]) >>
  simp[row19_guarded_binds, SIMP_RULE (srw_ss()) [] row19_guarded_binds]
QED

Theorem row19_entry_binds[local]:
  compile_state_ok s ==>
  cs_extends s (SND (compile_entry_checks cds pay s)) /\
  s.cs_next_label <= (SND (compile_entry_checks cds pay s)).cs_next_label /\
  compile_state_ok (SND (compile_entry_checks cds pay s)) /\
  EVERY (\l. l IN compiler_labels_future s.cs_next_label DIFF
    compiler_labels_future (SND (compile_entry_checks cds pay s)).cs_next_label)
    (added_labels s (SND (compile_entry_checks cds pay s)))
Proof
  strip_tac >> Cases_on `pay` >> Cases_on `cds > 4` >>
  fs[compile_entry_checks_def, comp_return_def, comp_bind_def, emit_op_def,
    emit_void_def, fresh_id_def, fresh_var_def, emit_def, comp_ignore_bind_def,
    cs_extends_def, added_labels_def, all_blocks_def, DROP_LENGTH_TOO_LONG,
    compile_state_ok_def, bound_labels_def] >>
  REWRITE_TAC[GSYM APPEND_ASSOC] >> simp[]
QED

Theorem row19_external_binds[local]:
  compile_state_ok s ==>
  cs_extends s (SND (compile_external_fn_body pkg s)) /\
  s.cs_next_label <= (SND (compile_external_fn_body pkg s)).cs_next_label /\
  compile_state_ok (SND (compile_external_fn_body pkg s)) /\
  EVERY (\l. l IN compiler_labels_future s.cs_next_label DIFF
    compiler_labels_future (SND (compile_external_fn_body pkg s)).cs_next_label)
    (added_labels s (SND (compile_external_fn_body pkg s)))
Proof
  PairCases_on `pkg` >> simp[compile_external_fn_body_def] >>
  row19_wrap_tac [row19_entry_binds,row19_external_body_binds]
QED

Theorem row19_epilogue_binds[local]:
  compile_state_ok s ==>
  cs_extends s (SND (compile_constructor_epilogue rsz ilen ibuf s)) /\
  s.cs_next_label <= (SND (compile_constructor_epilogue rsz ilen ibuf s)).cs_next_label /\
  compile_state_ok (SND (compile_constructor_epilogue rsz ilen ibuf s)) /\
  EVERY (\l. l IN compiler_labels_future s.cs_next_label DIFF
    compiler_labels_future (SND (compile_constructor_epilogue rsz ilen ibuf s)).cs_next_label)
    (added_labels s (SND (compile_constructor_epilogue rsz ilen ibuf s)))
Proof
  simp[compile_constructor_epilogue_def] >> row19_wrap_tac []
QED

Theorem row19_create_kwargs_binds[local]:
  !specs ce s. compile_state_ok s ==>
  cs_extends s (SND (compile_create_kwarg_allocas ce specs s)) /\
  s.cs_next_label <= (SND (compile_create_kwarg_allocas ce specs s)).cs_next_label /\
  compile_state_ok (SND (compile_create_kwarg_allocas ce specs s)) /\
  EVERY (\l. l IN compiler_labels_future s.cs_next_label DIFF
    compiler_labels_future (SND (compile_create_kwarg_allocas ce specs s)).cs_next_label)
    (added_labels s (SND (compile_create_kwarg_allocas ce specs s)))
Proof
  Induct >- simp[compile_create_kwarg_allocas_def, comp_return_def, cs_extends_def, added_labels_def] >>
  gen_tac >> PairCases_on `h` >> simp[compile_create_kwarg_allocas_def] >>
  row19_wrap_tac []
QED

Theorem row19_empty_revert_binds[local]:
  compile_state_ok s ==>
  cs_extends s (SND (compile_empty_revert s)) /\
  s.cs_next_label <= (SND (compile_empty_revert s)).cs_next_label /\
  compile_state_ok (SND (compile_empty_revert s)) /\
  EVERY (\l. l IN compiler_labels_future s.cs_next_label DIFF
    compiler_labels_future (SND (compile_empty_revert s)).cs_next_label)
    (added_labels s (SND (compile_empty_revert s)))
Proof
  simp[compile_empty_revert_def] >> row19_wrap_tac []
QED

Theorem row19_external_after[local]:
  cs_extends s t /\ s.cs_next_label <= t.cs_next_label /\
  EVERY (\l. l IN X UNION (compiler_labels_future s.cs_next_label DIFF
    compiler_labels_future t.cs_next_label)) (added_labels s t) /\
  label_external s k /\ k NOTIN X ==> label_external t k
Proof
  strip_tac >> drule cs_extends_labels >> disch_then (mp_tac o AP_TERM ``MEM (k:string)``) >>
  drule compiler_labels_future_antimono >>
  fs[label_external_def, bound_labels_def, all_blocks_def, MAP_APPEND,
     MAP_REVERSE, EVERY_MEM, pred_setTheory.SUBSET_DEF] >> metis_tac[]
QED

Theorem row19_partition_bind[local]:
  cs_extends s (SND (m s)) /\
  s.cs_next_label <= (SND (m s)).cs_next_label /\
  compile_state_ok (SND (m s)) /\
  EVERY (\l. l IN X UNION (compiler_labels_future s.cs_next_label DIFF
    compiler_labels_future (SND (m s)).cs_next_label)) (added_labels s (SND (m s))) /\
  DISJOINT X Y /\ (!k. k IN Y ==> label_external s k) /\
  (!x t. compile_state_ok t /\ (!k. k IN Y ==> label_external t k) ==>
    cs_extends t (SND (f x t)) /\ t.cs_next_label <= (SND (f x t)).cs_next_label /\
    compile_state_ok (SND (f x t)) /\
    EVERY (\l. l IN Y UNION (compiler_labels_future t.cs_next_label DIFF
      compiler_labels_future (SND (f x t)).cs_next_label)) (added_labels t (SND (f x t)))) ==>
  cs_extends s (SND (comp_bind m f s)) /\
  s.cs_next_label <= (SND (comp_bind m f s)).cs_next_label /\
  compile_state_ok (SND (comp_bind m f s)) /\
  EVERY (\l. l IN (X UNION Y) UNION (compiler_labels_future s.cs_next_label DIFF
    compiler_labels_future (SND (comp_bind m f s)).cs_next_label))
    (added_labels s (SND (comp_bind m f s)))
Proof
  Cases_on `m s` >> simp[comp_bind_def] >> strip_tac >>
  rename1 `m s = (x,t)` >>
  `!k. k IN Y ==> label_external t k` by
    (rpt strip_tac >> irule row19_external_after >>
     qexistsl_tac [`X`,`s`] >> fs[pred_setTheory.DISJOINT_ALT] >> metis_tac[]) >>
  first_x_assum (qspecl_then [`x`,`t`] mp_tac) >> simp[] >> strip_tac >>
  qabbrev_tac `u = SND (f x t)` >>
  mp_tac (Q.INST [`a` |-> `s`,`b` |-> `t`,`c` |-> `u`] row19_bind_compose) >> simp[]
QED

Theorem row19_new_block_binds[local]:
  compile_state_ok s /\ label_external s k ==>
  cs_extends s (SND (new_block k s)) /\
  s.cs_next_label <= (SND (new_block k s)).cs_next_label /\
  compile_state_ok (SND (new_block k s)) /\
  EVERY (\l. l IN {k} UNION (compiler_labels_future s.cs_next_label DIFF
    compiler_labels_future (SND (new_block k s)).cs_next_label)) (added_labels s (SND (new_block k s)))
Proof
  Cases_on `new_block k s` >> strip_tac >>
  drule_all compile_state_ok_new_block >> strip_tac >>
  drule cs_extends_new_block >> drule added_labels_new_block >> simp[]
QED

Theorem row19_body_at_label[local]:
  compile_state_ok s /\ label_external s k /\
  (!t. compile_state_ok t ==>
    cs_extends t (SND (body_code t)) /\ t.cs_next_label <= (SND (body_code t)).cs_next_label /\
    compile_state_ok (SND (body_code t)) /\
    EVERY (\l. l IN compiler_labels_future t.cs_next_label DIFF
      compiler_labels_future (SND (body_code t)).cs_next_label) (added_labels t (SND (body_code t)))) ==>
  cs_extends s (SND (comp_ignore_bind (new_block k) body_code s)) /\
  s.cs_next_label <= (SND (comp_ignore_bind (new_block k) body_code s)).cs_next_label /\
  compile_state_ok (SND (comp_ignore_bind (new_block k) body_code s)) /\
  EVERY (\l. l IN {k} UNION (compiler_labels_future s.cs_next_label DIFF
     compiler_labels_future (SND (comp_ignore_bind (new_block k) body_code s)).cs_next_label))
     (added_labels s (SND (comp_ignore_bind (new_block k) body_code s)))
Proof
  strip_tac >> simp[comp_ignore_bind_def] >>
  irule (SIMP_RULE (srw_ss()) [] (Q.INST [`X` |-> `{k:string}`,`Y` |-> `{}:string set`]
    row19_partition_bind)) >>
  simp[row19_new_block_binds, SIMP_RULE (srw_ss()) [] row19_new_block_binds] >>
  fs[]
QED

(* U1h.  Internal function list (moduleLowering:816-827): each element
   binds its function label and what it reserves.  Label premises: the
   internal rule (runtime) or the deploy rule in the label-premise comment
   above.  No premise on the packages' environments: the landed body
   lemma (packaged_region_internal_body, runtimePeakMemoryPackage:788)
   asks ce.ce_ctor_exit_label = NONE, so the binds conjunct of
   compile_internal_function is re-proved without it (priced in 13.2e).
   Rests on: runtime_internal_region_segment (:1534, [local]) for the per-element
   step, runtime_region_partition, added_labels_new_block. *)
Theorem row19_internal_list_binds[local]:
  !fns st. compile_state_ok st /\
  ALL_DISTINCT (MAP FST fns) /\ EVERY (label_external st) (MAP FST fns) ==>
  cs_extends st (SND (compile_internal_fn_bodies fns st)) /\
  st.cs_next_label <= (SND (compile_internal_fn_bodies fns st)).cs_next_label /\
  compile_state_ok (SND (compile_internal_fn_bodies fns st)) /\
  EVERY (\l. l IN set (MAP FST fns) UNION
    (compiler_labels_future st.cs_next_label DIFF
     compiler_labels_future (SND (compile_internal_fn_bodies fns st)).cs_next_label))
    (added_labels st (SND (compile_internal_fn_bodies fns st)))
Proof
  Induct >- simp[compile_internal_fn_bodies_def, comp_return_def, cs_extends_def, added_labels_def] >>
  gen_tac >> PairCases_on `h` >> simp[compile_internal_fn_bodies_def] >>
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `body_code = compile_internal_function h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11` >>
  `comp_ignore_bind (new_block h0) (comp_ignore_bind body_code (compile_internal_fn_bodies fns)) =
    comp_ignore_bind (comp_ignore_bind (new_block h0) body_code) (compile_internal_fn_bodies fns)` by
    simp[comp_ignore_bind_def, comp_bind_assoc] >>
  pop_assum SUBST1_TAC >> simp[comp_ignore_bind_def] >>
  irule (SIMP_RULE (srw_ss()) [pred_setTheory.INSERT_UNION_EQ]
    (Q.INST [`X` |-> `{h0:string}`,`Y` |-> `set (MAP FST (fns:(string # compile_env # (string # bool) list # bool # bool # num # bool # bool # bool # num # stmt list # type option) list))`] row19_partition_bind)) >>
  fs[EVERY_MEM,pred_setTheory.DISJOINT_ALT] >>
  `!t. compile_state_ok t ==>
    cs_extends t (SND (body_code t)) /\ t.cs_next_label <= (SND (body_code t)).cs_next_label /\
    compile_state_ok (SND (body_code t)) /\
    EVERY (\l. l IN compiler_labels_future t.cs_next_label DIFF
      compiler_labels_future (SND (body_code t)).cs_next_label) (added_labels t (SND (body_code t)))` by
      simp[Abbr `body_code`, row19_internal_binds, SIMP_RULE (srw_ss()) [] row19_internal_binds] >>
  `cs_extends st (SND (comp_ignore_bind (new_block h0) body_code st)) /\
    st.cs_next_label <= (SND (comp_ignore_bind (new_block h0) body_code st)).cs_next_label /\
    compile_state_ok (SND (comp_ignore_bind (new_block h0) body_code st)) /\
    EVERY (\l. l IN {h0} UNION (compiler_labels_future st.cs_next_label DIFF
      compiler_labels_future (SND (comp_ignore_bind (new_block h0) body_code st)).cs_next_label))
      (added_labels st (SND (comp_ignore_bind (new_block h0) body_code st)))` by
      (irule row19_body_at_label >> simp[]) >>
  fs[comp_ignore_bind_def, EVERY_MEM]
QED

Theorem internal_fn_bodies_binds:
  !fns st r st'.
    compile_state_ok st /\
    ALL_DISTINCT (MAP FST fns) /\ EVERY (label_external st) (MAP FST fns) /\
    compile_internal_fn_bodies fns st = (r,st') ==>
    cs_extends st st' /\ st.cs_next_label <= st'.cs_next_label /\
    EVERY (\l. l IN set (MAP FST fns) UNION
      (compiler_labels_future st.cs_next_label DIFF
       compiler_labels_future st'.cs_next_label)) (added_labels st st')
Proof
  rpt strip_tac >> drule_all row19_internal_list_binds >> simp[]
QED

(* U1f.  Constructor after its body (moduleLowering:911-921): the exit
   label, reserved before the body, and the internal functions' labels.
   iv stands for the view flag the clause projects from
   cenv.ce_nonreentrant.
   Label premises: exit_lbl by the glue rule, the internal labels by the
   deploy rule (externality owed) in the label-premise comment above.
   Rests on: deploy_region_constructor_exit (deployPeakMemoryBound:308,
   [local]), runtime_region_locking, compile_constructor_epilogue_def
   (moduleLowering:439, binds none), U1h, runtime_region_partition. *)
Theorem ctor_tail_binds:
  !exit_lbl nr nkey ut iv rsz ilen ibuf fns st r st'.
    compile_state_ok st /\
    ALL_DISTINCT (exit_lbl :: MAP FST fns) /\
    EVERY (label_external st) (exit_lbl :: MAP FST fns) /\
    (do cs <- comp_get;
        (if block_is_terminated cs then return ()
         else emit_inst JMP [Label exit_lbl] []);
        new_block exit_lbl;
        (if nr then compile_nonreentrant_unlock nkey ut iv else return ());
        compile_constructor_epilogue rsz ilen ibuf;
        compile_internal_fn_bodies fns
     od) st = (r,st') ==>
    cs_extends st st' /\ st.cs_next_label <= st'.cs_next_label /\
    EVERY (\l. l IN (exit_lbl INSERT set (MAP FST fns)) UNION
      (compiler_labels_future st.cs_next_label DIFF
       compiler_labels_future st'.cs_next_label)) (added_labels st st')
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `pre = do cs <- comp_get;
    (if block_is_terminated cs then return () else emit_inst JMP [Label exit_lbl] []);
    new_block exit_lbl;
    (if nr then compile_nonreentrant_unlock nkey ut iv else return ());
    compile_constructor_epilogue rsz ilen ibuf od` >>
  `SND (comp_ignore_bind pre (compile_internal_fn_bodies fns) st) = st'` by
    (qunabbrev_tac `pre` >> fs[comp_ignore_bind_def, comp_bind_assoc]) >>
  `cs_extends st (SND (pre st)) /\ st.cs_next_label <= (SND (pre st)).cs_next_label /\
    compile_state_ok (SND (pre st)) /\
    EVERY (\l. l IN {exit_lbl} UNION (compiler_labels_future st.cs_next_label DIFF
      compiler_labels_future (SND (pre st)).cs_next_label)) (added_labels st (SND (pre st)))` by
    (qunabbrev_tac `pre` >>
     simp[comp_get_def, comp_bind_def, comp_return_def] >>
     qabbrev_tac `a = SND ((if block_is_terminated st then return ()
                        else emit_inst JMP [Label exit_lbl] []) st)` >>
     `cs_extends st a /\ compile_state_ok a /\ a.cs_next_label = st.cs_next_label /\
        bound_labels a = bound_labels st /\ added_labels st a = []` by
        (qunabbrev_tac `a` >> IF_CASES_TAC >>
         fs[comp_return_def, cs_extends_def, added_labels_def, emit_inst_def,
           comp_bind_def, fresh_id_def,emit_def,all_blocks_def,DROP_LENGTH_TOO_LONG,
           compile_state_ok_def,bound_labels_def]) >>
     `label_external a exit_lbl` by fs[label_external_def] >>
     qabbrev_tac `code = comp_ignore_bind
       (if nr then compile_nonreentrant_unlock nkey ut iv else return ())
       (compile_constructor_epilogue rsz ilen ibuf)` >>
     `!t. compile_state_ok t ==>
       cs_extends t (SND (code t)) /\ t.cs_next_label <= (SND (code t)).cs_next_label /\
       compile_state_ok (SND (code t)) /\
       EVERY (\l. l IN compiler_labels_future t.cs_next_label DIFF
          compiler_labels_future (SND (code t)).cs_next_label) (added_labels t (SND (code t)))` by
       (qunabbrev_tac `code` >> PURE_REWRITE_TAC[comp_ignore_bind_def] >>
        row19_wrap_tac [row19_epilogue_binds]) >>
     `cs_extends a (SND (comp_ignore_bind (new_block exit_lbl) code a)) /\
      a.cs_next_label <= (SND (comp_ignore_bind (new_block exit_lbl) code a)).cs_next_label /\
      compile_state_ok (SND (comp_ignore_bind (new_block exit_lbl) code a)) /\
      EVERY (\l. l IN {exit_lbl} UNION (compiler_labels_future a.cs_next_label DIFF
       compiler_labels_future (SND (comp_ignore_bind (new_block exit_lbl) code a)).cs_next_label))
       (added_labels a (SND (comp_ignore_bind (new_block exit_lbl) code a)))` by
       (irule row19_body_at_label >> simp[]) >>
     `SND ((do
         (if block_is_terminated st then return () else emit_inst JMP [Label exit_lbl] []);
         new_block exit_lbl; code od) st) =
       SND (comp_ignore_bind (new_block exit_lbl) code a)` by
       simp[Abbr `a`,Abbr `code`,comp_ignore_bind_def,comp_bind_def,pairTheory.UNCURRY] >>
     qabbrev_tac `d = SND (comp_ignore_bind (new_block exit_lbl) code a)` >>
     fs[comp_ignore_bind_def] >>
     `cs_extends st d /\ added_labels st d = added_labels a d` by
        metis_tac[cs_extends_trans, added_labels_trans, APPEND_NIL] >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  qabbrev_tac `labels = set (MAP FST fns)` >>
  `cs_extends st (SND (comp_bind pre (\x. compile_internal_fn_bodies fns) st)) /\
    st.cs_next_label <= (SND (comp_bind pre (\x. compile_internal_fn_bodies fns) st)).cs_next_label /\
    compile_state_ok (SND (comp_bind pre (\x. compile_internal_fn_bodies fns) st)) /\
    EVERY (\l. l IN ({exit_lbl} UNION labels) UNION (compiler_labels_future st.cs_next_label DIFF
      compiler_labels_future (SND (comp_bind pre (\x. compile_internal_fn_bodies fns) st)).cs_next_label))
      (added_labels st (SND (comp_bind pre (\x. compile_internal_fn_bodies fns) st)))` by
     (irule (Q.INST [`X` |-> `{exit_lbl:string}`,`Y` |-> `labels:string set`] row19_partition_bind) >>
      fs[Abbr `labels`, EVERY_MEM, pred_setTheory.DISJOINT_ALT] >>
      rpt gen_tac >> strip_tac >> mp_tac row19_internal_list_binds >> fs[EVERY_MEM]) >>
  fs[comp_ignore_bind_def, comp_bind_def, pairTheory.UNCURRY, Abbr `labels`,pred_setTheory.INSERT_UNION_EQ] >>
  metis_tac[]
QED

Theorem row19_external_list_binds[local]:
  !efns st. compile_state_ok st /\
  ALL_DISTINCT (MAP FST efns) /\ EVERY (label_external st) (MAP FST efns) ==>
  cs_extends st (SND (compile_external_fn_bodies efns st)) /\
  st.cs_next_label <= (SND (compile_external_fn_bodies efns st)).cs_next_label /\
  compile_state_ok (SND (compile_external_fn_bodies efns st)) /\
  EVERY (\l. l IN set (MAP FST efns) UNION
    (compiler_labels_future st.cs_next_label DIFF
     compiler_labels_future (SND (compile_external_fn_bodies efns st)).cs_next_label))
    (added_labels st (SND (compile_external_fn_bodies efns st)))
Proof
  Induct >- simp[compile_external_fn_bodies_def,comp_return_def,cs_extends_def,added_labels_def] >>
  Cases >> simp[compile_external_fn_bodies_def] >> rpt gen_tac >> strip_tac >>
  rename1 `label_external st k` >>
  qmatch_goalsub_abbrev_tac `compile_external_fn_body pkg` >>
  `comp_ignore_bind (new_block k) (comp_ignore_bind (compile_external_fn_body pkg) (compile_external_fn_bodies efns)) =
    comp_ignore_bind (comp_ignore_bind (new_block k) (compile_external_fn_body pkg)) (compile_external_fn_bodies efns)` by
    simp[comp_ignore_bind_def, comp_bind_assoc] >>
  pop_assum SUBST1_TAC >>
  qabbrev_tac `Y = set (MAP FST efns)` >>
  simp[comp_ignore_bind_def] >>
  irule (SIMP_RULE (srw_ss()) [pred_setTheory.INSERT_UNION_EQ]
    (Q.INST [`X` |-> `{k:string}`,`Y` |-> `Y:string set`] row19_partition_bind)) >>
  fs[Abbr `Y`,EVERY_MEM,pred_setTheory.DISJOINT_ALT] >>
  `cs_extends st (SND (comp_ignore_bind (new_block k) (compile_external_fn_body pkg) st)) /\
    st.cs_next_label <= (SND (comp_ignore_bind (new_block k) (compile_external_fn_body pkg) st)).cs_next_label /\
    compile_state_ok (SND (comp_ignore_bind (new_block k) (compile_external_fn_body pkg) st)) /\
    EVERY (\l. l IN {k} UNION (compiler_labels_future st.cs_next_label DIFF
      compiler_labels_future (SND (comp_ignore_bind (new_block k) (compile_external_fn_body pkg) st)).cs_next_label))
      (added_labels st (SND (comp_ignore_bind (new_block k) (compile_external_fn_body pkg) st)))` by
      (irule row19_body_at_label >> simp[row19_external_binds, SIMP_RULE (srw_ss()) [] row19_external_binds]) >>
  fs[comp_ignore_bind_def,EVERY_MEM]
QED

Theorem row19_selector_binds[local]:
  compile_state_ok s /\ label_external s k /\
  (!t. compile_state_ok t ==>
    cs_extends t (SND (code t)) /\ t.cs_next_label <= (SND (code t)).cs_next_label /\
    compile_state_ok (SND (code t)) /\
    EVERY (\l. l IN compiler_labels_future t.cs_next_label DIFF
      compiler_labels_future (SND (code t)).cs_next_label) (added_labels t (SND (code t)))) ==>
  cs_extends s (SND (compile_selector_case mid sel k code s)) /\
  s.cs_next_label <= (SND (compile_selector_case mid sel k code s)).cs_next_label /\
  compile_state_ok (SND (compile_selector_case mid sel k code s)) /\
  EVERY (\l. l IN {k} UNION (compiler_labels_future s.cs_next_label DIFF
    compiler_labels_future (SND (compile_selector_case mid sel k code s)).cs_next_label))
    (added_labels s (SND (compile_selector_case mid sel k code s)))
Proof
  strip_tac >>
  Cases_on `emit_op EQ [mid; Lit (n2w sel)] s` >>
  rename1 `emit_op EQ _ s = (op,a)` >>
  drule_all compile_state_ok_emit_op >> strip_tac >>
  Cases_on `fresh_label "next" a` >> rename1 `fresh_label "next" a = (next,b)` >>
  drule_all fresh_label_produces_external >> strip_tac >>
  Cases_on `emit_inst JNZ [op;Label k;Label next] [] b` >>
  rename1 `emit_inst JNZ _ [] b = (z,c)` >> Cases_on `z` >>
  drule_all compile_state_ok_emit_inst >> strip_tac >>
  `label_external c k /\ label_external c next /\ k <> next /\
    next IN compiler_labels_future s.cs_next_label DIFF compiler_labels_future c.cs_next_label` by
    (`compiler_labels_future (s.cs_next_label + 1) SUBSET compiler_labels_future s.cs_next_label` by
       simp[compiler_labels_future_antimono] >>
     fs[label_external_def,fresh_label_output_in_future,pred_setTheory.SUBSET_DEF] >>
     metis_tac[fresh_label_output_in_future, arithmeticTheory.LESS_EQ_REFL]) >>
  `cs_extends s a` by
    (mp_tac (Q.SPECL [`EQ`,`[mid; Lit (n2w sel)]`,`s`,`\l:string. T`] emit_op_labels) >> simp[]) >>
  `cs_extends a b /\ cs_extends b c` by metis_tac[cs_extends_fresh_label,cs_extends_emit_inst] >>
  `cs_extends s c /\ added_labels s c = []` by
    (conj_tac >- metis_tac[cs_extends_trans] >>
     fs[added_labels_def,all_blocks_def,DROP_LENGTH_TOO_LONG]) >>
  qabbrev_tac `d = SND (comp_ignore_bind (new_block k) code c)` >>
  `cs_extends c d /\ c.cs_next_label <= d.cs_next_label /\ compile_state_ok d /\
    EVERY (\l. l IN {k} UNION (compiler_labels_future c.cs_next_label DIFF
      compiler_labels_future d.cs_next_label)) (added_labels c d)` by
    (qunabbrev_tac `d` >> irule row19_body_at_label >> simp[]) >>
  `label_external d next` by
    (irule row19_external_after >> qexistsl_tac [`{k}`,`c`] >> simp[]) >>
  Cases_on `new_block next d` >> rename1 `new_block next d = (old,fin)` >>
  drule_all compile_state_ok_new_block >> strip_tac >>
  drule cs_extends_new_block >> strip_tac >>
  drule added_labels_new_block >> strip_tac >>
  `SND (compile_selector_case mid sel k code s) = fin` by
     gvs[compile_selector_case_def,comp_ignore_bind_def,comp_bind_def,comp_return_def,
        pairTheory.UNCURRY,Abbr `d`] >>
  `cs_extends s d /\ cs_extends s fin` by metis_tac[cs_extends_trans] >>
  `added_labels s fin = added_labels c d ++ [next]` by
     metis_tac[added_labels_trans,APPEND_NIL] >>
  `compiler_labels_future c.cs_next_label SUBSET compiler_labels_future s.cs_next_label /\
    compiler_labels_future fin.cs_next_label SUBSET compiler_labels_future c.cs_next_label` by
    (conj_tac >>
     irule compiler_labels_future_antimono >> decide_tac) >>
  `s.cs_next_label <= fin.cs_next_label` by decide_tac >>
  fs[EVERY_MEM,pred_setTheory.SUBSET_DEF] >> metis_tac[]
QED

Theorem row19_linear_checks_binds[local]:
  !sels st. compile_state_ok st /\ ALL_DISTINCT (MAP SND sels) /\
    EVERY (label_external st) (MAP SND sels) ==>
  cs_extends st (SND (compile_linear_fn_checks mid sels efns st)) /\
  st.cs_next_label <= (SND (compile_linear_fn_checks mid sels efns st)).cs_next_label /\
  compile_state_ok (SND (compile_linear_fn_checks mid sels efns st)) /\
  EVERY (\l. l IN set (MAP SND sels) UNION
    (compiler_labels_future st.cs_next_label DIFF
     compiler_labels_future (SND (compile_linear_fn_checks mid sels efns st)).cs_next_label))
    (added_labels st (SND (compile_linear_fn_checks mid sels efns st)))
Proof
  Induct >- simp[compile_linear_fn_checks_def,comp_return_def,cs_extends_def,added_labels_def] >>
  Cases >> simp[compile_linear_fn_checks_def] >> rpt gen_tac >> strip_tac >>
  rename1 `label_external st k` >> qabbrev_tac `Y = set (MAP SND sels)` >>
  simp[comp_ignore_bind_def] >>
  irule (SIMP_RULE (srw_ss()) [pred_setTheory.INSERT_UNION_EQ]
    (Q.INST [`X` |-> `{k:string}`,`Y` |-> `Y:string set`] row19_partition_bind)) >>
  fs[Abbr `Y`,EVERY_MEM,pred_setTheory.DISJOINT_ALT] >>
  Cases_on `ALOOKUP efns k`
  >- simp[comp_return_def,cs_extends_def,added_labels_def,DROP_LENGTH_TOO_LONG] >>
  fs[] >> rename1 `compile_selector_case mid sel k (compile_external_fn_body x) st` >>
  `cs_extends st (SND (compile_selector_case mid sel k (compile_external_fn_body x) st)) /\
    st.cs_next_label <= (SND (compile_selector_case mid sel k (compile_external_fn_body x) st)).cs_next_label /\
    compile_state_ok (SND (compile_selector_case mid sel k (compile_external_fn_body x) st)) /\
    EVERY (\l. l IN {k} UNION (compiler_labels_future st.cs_next_label DIFF
      compiler_labels_future (SND (compile_selector_case mid sel k (compile_external_fn_body x) st)).cs_next_label))
      (added_labels st (SND (compile_selector_case mid sel k (compile_external_fn_body x) st)))` by
     (irule row19_selector_binds >> simp[row19_external_binds, SIMP_RULE (srw_ss()) [] row19_external_binds]) >>
  fs[EVERY_MEM]
QED

Theorem row19_group_entries_binds[local]:
  compile_state_ok s /\ ALL_DISTINCT (MAP (\(_,k,_,_). k) entries) /\
  EVERY (label_external s) (MAP (\(_,k,_,_). k) entries) ==>
  cs_extends s (SND (compile_group_entries method entries common vars off s)) /\
  s.cs_next_label <= (SND (compile_group_entries method entries common vars off s)).cs_next_label /\
  compile_state_ok (SND (compile_group_entries method entries common vars off s)) /\
  EVERY (\l. l IN set (MAP (\(_,k,_,_). k) entries) UNION
    (compiler_labels_future s.cs_next_label DIFF
     compiler_labels_future (SND (compile_group_entries method entries common vars off s)).cs_next_label))
    (added_labels s (SND (compile_group_entries method entries common vars off s)))
Proof
  strip_tac >>
  `!e ct t. compile_state_ok t ==> peak_target_region_step (\c n. T) {} {} t
    (SND (compile_expr common.ec_env ct e t))` by
    (rpt strip_tac >> Cases_on `compile_expr common.ec_env ct e t` >> simp[] >>
     irule peak_compile_expr_from_windows >> simp[] >>
     qexistsl_tac [`common.ec_env`,`e`,`ct`,`q`] >> simp[preserves_dalloca_windows_def] >>
     mp_tac (Q.INST [`window` |-> `\c n. T`] dalloca_windows_compile_expr_all_mutual) >>
     simp[] >> metis_tac[pairTheory.SND]) >>
  mp_tac (Q.SPECL [`entries`,`UNIV:string set`,`s`]
    (Q.INST [`track` |-> `F`,`w` |-> `\c n. T`] runtime_region_group_entries)) >>
  impl_tac >- fs[EVERY_MEM] >>
  simp[peak_target_region_step_def,peak_target_emit_step_def,EVERY_MEM]
QED


Theorem row19_group_key_map[local]:
  MAP (\(sel,k,tz). k) (MAP (\(sel,lbl,min_cds,j). (sel,lbl,sel MOD 256 = 0)) entries) =
  MAP (\(_,k,_,_). k) entries
Proof
  Induct_on `entries` >> simp[] >> gen_tac >> PairCases_on `h` >> simp[]
QED

Theorem row19_group_defaults_binds[local]:
  compile_state_ok s /\ ALL_DISTINCT (MAP (\(_,k,_,_). k) entries) /\
  EVERY (label_external s) (MAP (\(_,k,_,_). k) entries) ==>
  cs_extends s (SND (comp_bind (compile_create_kwarg_allocas common.ec_env (specs:(string # type # expr) list))
      (\vars. compile_group_entries mid entries common vars off) s)) /\
  s.cs_next_label <= (SND (comp_bind (compile_create_kwarg_allocas common.ec_env (specs:(string # type # expr) list))
      (\vars. compile_group_entries mid entries common vars off) s)).cs_next_label /\
  compile_state_ok (SND (comp_bind (compile_create_kwarg_allocas common.ec_env (specs:(string # type # expr) list))
      (\vars. compile_group_entries mid entries common vars off) s)) /\
  EVERY (\l. l IN set (MAP (\(_,k,_,_). k) entries) UNION
    (compiler_labels_future s.cs_next_label DIFF
     compiler_labels_future (SND (comp_bind (compile_create_kwarg_allocas common.ec_env (specs:(string # type # expr) list))
       (\vars. compile_group_entries mid entries common vars off) s)).cs_next_label))
    (added_labels s (SND (comp_bind (compile_create_kwarg_allocas common.ec_env (specs:(string # type # expr) list))
       (\vars. compile_group_entries mid entries common vars off) s)))
Proof
  strip_tac >>
  Cases_on `compile_create_kwarg_allocas common.ec_env (specs:(string # type # expr) list) s` >>
  rename1 `compile_create_kwarg_allocas _ _ s = (vars,t)` >>
  `cs_extends s t /\ s.cs_next_label <= t.cs_next_label /\ compile_state_ok t /\
   EVERY (\l. l IN compiler_labels_future s.cs_next_label DIFF
     compiler_labels_future t.cs_next_label) (added_labels s t)` by
     (mp_tac (ISPECL [``specs:(string # type # expr) list``,``common.ec_env``,``s:compile_state``]
        row19_create_kwargs_binds) >> simp[]) >>
  `EVERY (label_external t) (MAP (\(_,k,_,_). k) entries)` by
    (fs[EVERY_MEM] >> rpt strip_tac >> irule row19_external_after >>
     qexistsl_tac [`{}:string set`,`s`] >> fs[EVERY_MEM]) >>
  qabbrev_tac `u = SND (compile_group_entries mid entries common vars off t)` >>
  `cs_extends t u /\ t.cs_next_label <= u.cs_next_label /\ compile_state_ok u /\
   EVERY (\l. l IN set (MAP (\(_,k,_,_). k) entries) UNION
     (compiler_labels_future t.cs_next_label DIFF compiler_labels_future u.cs_next_label))
       (added_labels t u)` by
    (qunabbrev_tac `u` >> irule row19_group_entries_binds >> simp[]) >>
  simp[comp_bind_def] >>
  qpat_assum `Abbrev (u = _)` (pure_rewrite_tac o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  mp_tac (Q.INST [`X` |-> `{}:string set`,`Y` |-> `set (MAP (\(_,k,_,_). k) (entries:(num # string # num # num) list))`,
     `a` |-> `s`,`b` |-> `t`,`c` |-> `u`] row19_bind_compose) >>
  fs[]
QED

Theorem row19_groups_binds[local]:
  !gs st. compile_state_ok st /\
  ALL_DISTINCT (MAP (\(sel,k,tz). k) (grouped_selectors gs)) /\
  EVERY (label_external st) (MAP (\(sel,k,tz). k) (grouped_selectors gs)) ==>
  cs_extends st (SND (compile_external_groups mid gs st)) /\
  st.cs_next_label <= (SND (compile_external_groups mid gs st)).cs_next_label /\
  compile_state_ok (SND (compile_external_groups mid gs st)) /\
  EVERY (\l. l IN set (MAP (\(sel,k,tz). k) (grouped_selectors gs)) UNION
    (compiler_labels_future st.cs_next_label DIFF
     compiler_labels_future (SND (compile_external_groups mid gs st)).cs_next_label))
    (added_labels st (SND (compile_external_groups mid gs st)))
Proof
  Induct >- simp[grouped_selectors_def,compile_external_groups_def,comp_return_def,
                 cs_extends_def,added_labels_def] >>
  Cases_on `h`
  >- (rename1 `ExternalSingle sel pkg` >> PairCases_on `sel` >> Cases_on `pkg` >>
      simp[compile_external_groups_def,grouped_selectors_def,external_group_selectors_def] >>
      rpt gen_tac >> strip_tac >>
      simp[comp_ignore_bind_def] >>
      qabbrev_tac `Y = set (MAP (\(sel,k,tz). k) (FLAT (MAP external_group_selectors gs)))` >>
      irule (SIMP_RULE (srw_ss()) [pred_setTheory.INSERT_UNION_EQ]
        (Q.INST [`X` |-> `{sel1:string}`,`Y` |-> `Y:string set`] row19_partition_bind)) >>
      fs[Abbr `Y`,grouped_selectors_def,EVERY_MEM,pred_setTheory.DISJOINT_ALT] >>
      qmatch_goalsub_abbrev_tac `compile_selector_case mid sel0 sel1 (compile_external_fn_body pkg)` >>
      `cs_extends st (SND (compile_selector_case mid sel0 sel1 (compile_external_fn_body pkg) st)) /\
       st.cs_next_label <= (SND (compile_selector_case mid sel0 sel1 (compile_external_fn_body pkg) st)).cs_next_label /\
       compile_state_ok (SND (compile_selector_case mid sel0 sel1 (compile_external_fn_body pkg) st)) /\
       EVERY (\l. l IN {sel1} UNION (compiler_labels_future st.cs_next_label DIFF
         compiler_labels_future (SND (compile_selector_case mid sel0 sel1 (compile_external_fn_body pkg) st)).cs_next_label))
         (added_labels st (SND (compile_selector_case mid sel0 sel1 (compile_external_fn_body pkg) st)))` by
        (irule row19_selector_binds >> simp[row19_external_binds, SIMP_RULE (srw_ss()) [] row19_external_binds]) >>
      fs[EVERY_MEM,Abbr `pkg`]) >>
  rename1 `ExternalDefaults common entries specs off` >>
  simp[compile_external_groups_def,grouped_selectors_def,external_group_selectors_def,
       row19_group_key_map,ALL_DISTINCT_APPEND,EVERY_APPEND,MAP_APPEND] >>
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `X = set (MAP (\(_,k,_,_). k) entries)` >>
  qabbrev_tac `Y = set (MAP (\(sel,k,tz). k) (FLAT (MAP external_group_selectors gs)))` >>
  qmatch_goalsub_abbrev_tac `SND (m st)` >>
  `SND (m st) = SND (comp_bind (comp_bind (compile_create_kwarg_allocas common.ec_env specs)
    (\vs. compile_group_entries mid entries common vs off))
     (\x. compile_external_groups mid gs) st)` by
    simp[Abbr `m`,comp_ignore_bind_def,comp_bind_def,comp_return_def,pairTheory.UNCURRY] >>
  pop_assum SUBST1_TAC >>
  simp[LIST_TO_SET_APPEND] >>
  irule (SIMP_RULE (srw_ss()) [] (Q.INST [`X` |-> `X:string set`,`Y` |-> `Y:string set`] row19_partition_bind)) >>
  fs[Abbr `X`, Abbr `Y`, grouped_selectors_def,EVERY_MEM,pred_setTheory.DISJOINT_ALT] >>
  simp[row19_group_defaults_binds, SIMP_RULE (srw_ss()) [] row19_group_defaults_binds,EVERY_MEM] >>
  mp_tac (Q.INST [`s` |-> `st`] row19_group_defaults_binds) >> fs[EVERY_MEM]
QED


Theorem row19_jobs_binds[local]:
  !js st. compile_state_ok st /\
  ALL_DISTINCT (MAP (\j. case j of ExternalLegacyJob pkg => FST pkg
                     | ExternalCommonJob cmn kvs => cmn.ec_common_label) js) /\
  EVERY (label_external st) (MAP (\j. case j of ExternalLegacyJob pkg => FST pkg
                     | ExternalCommonJob cmn kvs => cmn.ec_common_label) js) ==>
  cs_extends st (SND (compile_external_jobs js st)) /\
  st.cs_next_label <= (SND (compile_external_jobs js st)).cs_next_label /\
  compile_state_ok (SND (compile_external_jobs js st)) /\
  EVERY (\l. l IN set (MAP (\j. case j of ExternalLegacyJob pkg => FST pkg
                     | ExternalCommonJob cmn kvs => cmn.ec_common_label) js) UNION
    (compiler_labels_future st.cs_next_label DIFF
     compiler_labels_future (SND (compile_external_jobs js st)).cs_next_label))
    (added_labels st (SND (compile_external_jobs js st)))
Proof
  Induct >- simp[compile_external_jobs_def,comp_return_def,cs_extends_def,added_labels_def] >>
  Cases_on `h`
  >- (rename1 `ExternalLegacyJob pkg` >>
      simp[compile_external_jobs_def] >> rpt gen_tac >> strip_tac >>
      qabbrev_tac `Y = set (MAP (\j. case j of ExternalLegacyJob p => FST p
                    | ExternalCommonJob c v => c.ec_common_label) js)` >>
      qabbrev_tac `k:string = FST pkg` >>
      simp[comp_ignore_bind_def] >>
      irule (SIMP_RULE (srw_ss()) [pred_setTheory.INSERT_UNION_EQ]
        (Q.INST [`X` |-> `{k:string}`,`Y` |-> `Y:string set`] row19_partition_bind)) >>
      fs[Abbr `Y`,EVERY_MEM,pred_setTheory.DISJOINT_ALT] >>
      mp_tac (Q.SPECL [`[pkg]`,`st`] row19_external_list_binds) >>
      fs[Abbr `k`,EVERY_MEM]) >>
  rename1 `ExternalCommonJob common kwvars` >>
  simp[compile_external_jobs_def] >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `body_code = compile_common_function_body common.ec_env common.ec_pos_args kwvars
         common.ec_nonreentrant common.ec_nkey common.ec_transient
         common.ec_view common.ec_body common.ec_return` >>
  `comp_ignore_bind (new_block common.ec_common_label)
      (comp_ignore_bind body_code (compile_external_jobs js)) =
    comp_ignore_bind (comp_ignore_bind (new_block common.ec_common_label) body_code)
      (compile_external_jobs js)` by simp[comp_ignore_bind_def,comp_bind_assoc] >>
  pop_assum SUBST1_TAC >>
  qabbrev_tac `Y = set (MAP (\j. case j of ExternalLegacyJob p => FST p
                    | ExternalCommonJob c v => c.ec_common_label) js)` >>
  simp[comp_ignore_bind_def] >>
  irule (SIMP_RULE (srw_ss()) [pred_setTheory.INSERT_UNION_EQ]
    (Q.INST [`X` |-> `{common.ec_common_label}`,`Y` |-> `Y:string set`] row19_partition_bind)) >>
  fs[Abbr `Y`,EVERY_MEM,pred_setTheory.DISJOINT_ALT] >>
  `cs_extends st (SND (comp_ignore_bind (new_block common.ec_common_label) body_code st)) /\
    st.cs_next_label <= (SND (comp_ignore_bind (new_block common.ec_common_label) body_code st)).cs_next_label /\
    compile_state_ok (SND (comp_ignore_bind (new_block common.ec_common_label) body_code st)) /\
    EVERY (\l. l IN {common.ec_common_label} UNION (compiler_labels_future st.cs_next_label DIFF
      compiler_labels_future (SND (comp_ignore_bind (new_block common.ec_common_label) body_code st)).cs_next_label))
      (added_labels st (SND (comp_ignore_bind (new_block common.ec_common_label) body_code st)))` by
    (irule row19_body_at_label >> simp[Abbr `body_code`,row19_common_binds,
       SIMP_RULE (srw_ss()) [] row19_common_binds]) >>
  fs[comp_ignore_bind_def,EVERY_MEM]
QED

(* U1i.  External lists: entry bodies (moduleLowering:794), linear
   selector checks (:803), grouped dispatch (:1008) and its deferred jobs
   (:1034).  Each binds its entry, match or common labels and what it
   reserves; default expressions inside group entries bind inside R by
   S0b.
   Rests on: runtime_region_external_body (runtimePeakMemoryPackage:727),
   runtime_region_external_entries (:908), runtime_region_linear_fn_checks
   (:881), runtime_region_selector_case (:863), runtime_region_group_entries
   (:1176), runtime_region_create_kwargs (:1048), runtime_region_common_body
   (:745), runtime_region_external_groups (:1204), runtime_region_compile_jobs
   (:1296), all for the binds conjunct only; runtime_region_partition.
   Label premises: the runtime entry rule in the label-premise comment
   above.  No premise on the packages' environments: the landed body
   lemmas (:727, :745) ask ce.ce_ctor_exit_label = NONE, so the binds
   conjuncts of compile_external_function_body and
   compile_common_function_body are re-proved without it (priced in
   13.2e). *)
Theorem external_lists_binds:
  (!efns st r st'.
     compile_state_ok st /\
     ALL_DISTINCT (MAP FST efns) /\ EVERY (label_external st) (MAP FST efns) /\
     compile_external_fn_bodies efns st = (r,st') ==>
     cs_extends st st' /\ st.cs_next_label <= st'.cs_next_label /\
     EVERY (\l. l IN set (MAP FST efns) UNION
       (compiler_labels_future st.cs_next_label DIFF
        compiler_labels_future st'.cs_next_label)) (added_labels st st')) /\
  (!mid sels efns st r st'.
     compile_state_ok st /\
     ALL_DISTINCT (MAP SND sels) /\ EVERY (label_external st) (MAP SND sels) /\
     compile_linear_fn_checks mid sels efns st = (r,st') ==>
     cs_extends st st' /\ st.cs_next_label <= st'.cs_next_label /\
     EVERY (\l. l IN set (MAP SND sels) UNION
       (compiler_labels_future st.cs_next_label DIFF
        compiler_labels_future st'.cs_next_label)) (added_labels st st')) /\
  (!mid gs st r st'.
     compile_state_ok st /\
     ALL_DISTINCT (MAP (\(sel,k,tz). k) (grouped_selectors gs)) /\
     EVERY (label_external st) (MAP (\(sel,k,tz). k) (grouped_selectors gs)) /\
     compile_external_groups mid gs st = (r,st') ==>
     cs_extends st st' /\ st.cs_next_label <= st'.cs_next_label /\
     EVERY (\l. l IN set (MAP (\(sel,k,tz). k) (grouped_selectors gs)) UNION
       (compiler_labels_future st.cs_next_label DIFF
        compiler_labels_future st'.cs_next_label)) (added_labels st st')) /\
  (!js st r st'.
     compile_state_ok st /\
     ALL_DISTINCT (MAP (\j. case j of
                               ExternalLegacyJob job_pkg => FST job_pkg
                             | ExternalCommonJob job_cmn job_kvs =>
                                 job_cmn.ec_common_label) js) /\
     EVERY (label_external st)
       (MAP (\j. case j of
                    ExternalLegacyJob job_pkg => FST job_pkg
                  | ExternalCommonJob job_cmn job_kvs =>
                      job_cmn.ec_common_label) js) /\
     compile_external_jobs js st = (r,st') ==>
     cs_extends st st' /\ st.cs_next_label <= st'.cs_next_label /\
     EVERY (\l. l IN set (MAP (\j. case j of
                                     ExternalLegacyJob job_pkg => FST job_pkg
                                   | ExternalCommonJob job_cmn job_kvs =>
                                       job_cmn.ec_common_label)
                                js) UNION
       (compiler_labels_future st.cs_next_label DIFF
        compiler_labels_future st'.cs_next_label)) (added_labels st st'))
Proof
  rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (drule_all row19_external_list_binds >> simp[])
  >- (drule_all row19_linear_checks_binds >> disch_then (qspecl_then [`mid`,`efns`] mp_tac) >> simp[])
  >- (drule_all row19_groups_binds >> disch_then (qspec_then `mid` mp_tac) >> simp[]) >>
  drule_all row19_jobs_binds >> simp[]
QED

(* U1j.  Runtime drivers after the external part (moduleLowering:862-871,
   :1056-1064): the fallback label, reserved before every body, and the
   internal functions' labels.
   Label premises: fb_lbl by the glue rule, the internal labels by the
   internal rule in the label-premise comment above.
   Rests on: runtime_region_fallback_case (runtimePeakMemoryPackage:931),
   runtime_region_fallback_after (:947, [local]), U1h, runtime_region_partition,
   added_labels_new_block. *)
Theorem runtime_tail_binds:
  !fb_lbl fb ifns st r st'.
    compile_state_ok st /\
    ALL_DISTINCT (fb_lbl :: MAP FST ifns) /\
    EVERY (label_external st) (fb_lbl :: MAP FST ifns) /\
    (do new_block fb_lbl;
        (case fb of
           NONE => compile_empty_revert
         | SOME (fb_ce,fb_pay,fb_nr,fb_nkey,fb_tr,fb_vw,fb_body,fb_rt) =>
             compile_fallback_body fb_ce fb_pay fb_nr fb_nkey fb_tr fb_vw
               fb_body fb_rt);
        _ <- compile_internal_fn_bodies ifns;
        return ()
     od) st = (r,st') ==>
    cs_extends st st' /\ st.cs_next_label <= st'.cs_next_label /\
    EVERY (\l. l IN (fb_lbl INSERT set (MAP FST ifns)) UNION
      (compiler_labels_future st.cs_next_label DIFF
       compiler_labels_future st'.cs_next_label)) (added_labels st st')
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `code = case fb of NONE => compile_empty_revert
     | SOME (ce,pay,nr,k,tr,vw,ss,rt) => compile_fallback_body ce pay nr k tr vw ss rt` >>
  qabbrev_tac `pre = comp_ignore_bind (new_block fb_lbl) code` >>
  `SND (comp_ignore_bind pre (compile_internal_fn_bodies ifns) st) = st'` by
     (qunabbrev_tac `pre` >>
      fs[comp_return_def, comp_ignore_bind_def, comp_bind_def, pairTheory.UNCURRY]) >>
  `!t. compile_state_ok t ==>
     cs_extends t (SND (code t)) /\ t.cs_next_label <= (SND (code t)).cs_next_label /\
     compile_state_ok (SND (code t)) /\
     EVERY (\l. l IN compiler_labels_future t.cs_next_label DIFF
       compiler_labels_future (SND (code t)).cs_next_label) (added_labels t (SND (code t)))` by
     (Cases_on `fb` >- simp[Abbr `code`,row19_empty_revert_binds, SIMP_RULE (srw_ss()) [] row19_empty_revert_binds] >>
      PairCases_on `x` >> simp[Abbr `code`,row19_fallback_binds,
        SIMP_RULE (srw_ss()) [] row19_fallback_binds]) >>
  `cs_extends st (SND (pre st)) /\ st.cs_next_label <= (SND (pre st)).cs_next_label /\
    compile_state_ok (SND (pre st)) /\
    EVERY (\l. l IN {fb_lbl} UNION (compiler_labels_future st.cs_next_label DIFF
      compiler_labels_future (SND (pre st)).cs_next_label)) (added_labels st (SND (pre st)))` by
      (qunabbrev_tac `pre` >> irule row19_body_at_label >> fs[]) >>
  qabbrev_tac `Y = set (MAP FST ifns)` >>
  `cs_extends st (SND (comp_bind pre (\x. compile_internal_fn_bodies ifns) st)) /\
    st.cs_next_label <= (SND (comp_bind pre (\x. compile_internal_fn_bodies ifns) st)).cs_next_label /\
    compile_state_ok (SND (comp_bind pre (\x. compile_internal_fn_bodies ifns) st)) /\
    EVERY (\l. l IN ({fb_lbl} UNION Y) UNION (compiler_labels_future st.cs_next_label DIFF
      compiler_labels_future (SND (comp_bind pre (\x. compile_internal_fn_bodies ifns) st)).cs_next_label))
      (added_labels st (SND (comp_bind pre (\x. compile_internal_fn_bodies ifns) st)))` by
      (irule (Q.INST [`X` |-> `{fb_lbl:string}`,`Y` |-> `Y:string set`] row19_partition_bind) >>
       fs[Abbr `Y`, EVERY_MEM, pred_setTheory.DISJOINT_ALT] >>
       rpt gen_tac >> strip_tac >> mp_tac row19_internal_list_binds >> fs[EVERY_MEM]) >>
  fs[comp_ignore_bind_def, comp_bind_def, pairTheory.UNCURRY, Abbr `Y`,pred_setTheory.INSERT_UNION_EQ] >>
  metis_tac[]
QED

(* U1k.  Selector case after its body (moduleLowering:36-37): it binds
   only next_lbl, reserved before the body.  An external body sits inside
   it in compile_linear_fn_checks (:803-811) and in compile_external_groups'
   single-selector clause (:1010-1014).
   Rests on: added_labels_new_block (externalEntryShape:162). *)
Theorem selector_case_tail_binds:
  !next_lbl st r st'.
    (do new_block next_lbl; return () od) st = (r,st') ==>
    cs_extends st st' /\ st.cs_next_label <= st'.cs_next_label /\
    EVERY (\l. l IN {next_lbl} UNION
      (compiler_labels_future st.cs_next_label DIFF
       compiler_labels_future st'.cs_next_label)) (added_labels st st')
Proof
  rpt strip_tac >>
  fs[comp_ignore_bind_def, comp_bind_def, comp_return_def, pairTheory.UNCURRY] >>
  Cases_on `new_block next_lbl st` >>
  gvs[] >> drule cs_extends_new_block >> drule added_labels_new_block >> simp[] >> gvs[new_block_def]
QED

(* U1l.  Two tails that bind nothing: the jump to the fallback label after
   the linear selector checks (moduleLowering:859) and after the external
   groups inside compile_group_dispatch_linear (:1029-1030).
   Rests on: added_labels_emit (externalEntryShape:170). *)
Theorem fallback_jump_tails_bind_none:
  (!fb_lbl st r st'.
     emit_inst JMP [Label fb_lbl] [] st = (r,st') ==>
     cs_extends st st' /\ st.cs_next_label <= st'.cs_next_label /\
     added_labels st st' = []) /\
  (!fb_lbl (jobs:external_job list) st r st'.
     (do emit_inst JMP [Label fb_lbl] []; return jobs od) st = (r,st') ==>
     cs_extends st st' /\ st.cs_next_label <= st'.cs_next_label /\
     added_labels st st' = [])
Proof
  rpt conj_tac >> rpt strip_tac >>
  fs[comp_ignore_bind_def, comp_bind_def, comp_return_def, pairTheory.UNCURRY] >>
  Cases_on `emit_inst JMP [Label fb_lbl] [] st` >>
  gvs[] >> drule row19_emit_inst_labels >> simp[]
QED

(* ===== Buffer use ===== *)

(* S7.  No use from typing: an initializer typed where id is not in scope
   names no local id, neither as a Name nor as a Pop rooted at it.
   supported_expr_exists does not visit a Pop's root NameTarget
   (supportedExprTraverse:33), so the Pop case is the predicate's second
   disjunct, from type_place_target.
   Rests on: well_typed_expr_def (vyperTypeSystem:926),
   supported_expr_exists_def (supportedExprTraverse:11), target_root_def
   (targetPlaceSim:93), type_place_target_def. *)
Theorem well_typed_no_name_mutual[local]:
  (!env e. well_typed_expr env e /\ id NOTIN FDOM env.var_types ==>
    ~supported_expr_exists (\x. (?t. x = Name t id) \/
      (?t tgt. x = Pop t tgt /\ target_root tgt = NameTarget id)) e) /\
  (!env e vt. type_place_expr env e = SOME vt /\ id NOTIN FDOM env.var_types ==>
    ~supported_expr_exists (\x. (?t. x = Name t id) \/
      (?t tgt. x = Pop t tgt /\ target_root tgt = NameTarget id)) e) /\
  (!env t vt. type_place_target env t = SOME vt /\ id NOTIN FDOM env.var_types ==>
    ~supported_target_exists (\x. (?t. x = Name t id) \/
      (?t tgt. x = Pop t tgt /\ target_root tgt = NameTarget id)) t) /\
  (!env es. well_typed_exprs env es /\ id NOTIN FDOM env.var_types ==>
    ~supported_exprs_exists (\x. (?t. x = Name t id) \/
      (?t tgt. x = Pop t tgt /\ target_root tgt = NameTarget id)) es) /\
  (!env opt. well_typed_opt env opt /\ id NOTIN FDOM env.var_types ==>
    ~supported_opt_exists (\x. (?t. x = Name t id) \/
      (?t tgt. x = Pop t tgt /\ target_root tgt = NameTarget id)) opt) /\
  (!env kes. well_typed_named_exprs env kes /\ id NOTIN FDOM env.var_types ==>
    ~supported_fields_exists (\x. (?t. x = Name t id) \/
      (?t tgt. x = Pop t tgt /\ target_root tgt = NameTarget id)) kes)
Proof
  ho_match_mp_tac well_typed_expr_ind >> rpt conj_tac >> rpt gen_tac >> rpt strip_tac >>
  gvs[well_typed_expr_def, supported_expr_exists_def, AllCaseEqs(), FLOOKUP_DEF] >>
  rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >>
  res_tac >> gvs[] >>
  `type_place_target env (target_root t) = NONE` by
    simp[well_typed_expr_def, FLOOKUP_DEF] >>
  drule target_root_untyped >> simp[]
QED

Theorem well_typed_expr_no_name:
  !env e id.
    well_typed_expr env e /\ id NOTIN FDOM env.var_types ==>
    ~supported_expr_exists
       (\x. (?t. x = Name t id) \/
            (?t tgt. x = Pop t tgt /\ target_root tgt = NameTarget id)) e
Proof
  metis_tac[well_typed_no_name_mutual]
QED

(* S6.  Environment agreement: declare_local changes ce_vars, ce_var_type
   and ce_dynarray_capacity at id only (:709-722), and an initializer that
   names no id (S7) compiles the same under both.  Callee defaults are
   compiled in the caller's environment (omitted_defaults,
   cenv_without_defaults, exprLowering:2983-2998), hence the defaults
   conjunct, with S7's predicate: a Pop rooted at NameTarget id reads the
   binding too (exprLowering:2134-2142, :3482).
   Rests on: S7, type_stmt_annassign (bodyFullAnnAssign:27) at the use;
   a mutual induction over compile_expr like
   runtime_default_compile_vars_module_mods
   (bodyIntCallDefaultCompilePinMods:108), which shows the same for
   constant expressions over all of ce_vars.
   The call-defaults hypothesis: MARKED, one hypothesis like U3,
   discharged at 13.11.  Per callee: only the callees the initializer's
   internal calls name (int_calls_expr, vyperTypeCallGraph:179), at their
   entry in ce_func_defaults (keyed by nsid_to_string, compileUnit:504-510).
   The third exclusion, no internal-call root, is there because the
   emitter compiles a DROP of that entry (omitted_defaults with
   cenv_without_defaults, exprLowering:2983-2998, read from compile_call
   :3041-3071), and a per-callee hypothesis says nothing about a callee
   reached from inside a default (expr_internal_call_root,
   supportedExprTraverse:67).
   Supplier rows at 13.11 (13.3g):
   - a well-typed internal Call gives
     EVERY (runtime_constant_expr mods)
       (subst_consts_exprs_mods (consts_env_mods mods) dflts):
     checked_selected_defaults_domain (lowering/bodyIntCallSuppliedDefaultsPropsScript.sml:51-61
     on main; at ca45930218 with check_contract ... = SOME art /\
     frame_maps env art first); no liveness hypothesis, the artifact's
     signatures are live functions only;
   - runtime-constant implies no Name, no Pop, no internal call: the Pop
     half runtime_constant_expr_no_pop (bodyIntCallDefaultSliceGlobalRootsMods:31,
     [local]), the call half runtime_constant_expr_no_internal_calls
     (groupedDefaultPre:28-29), the Name half OWED (one induction);
   - OWED: the entry at nsid_to_string (src,name) is that declaration's
     substituted defaults (needs distinct keys).
   One read still runs (whether every body reaching the emitter is typed
   in an environment framed by the artifact); until it is back nothing is
   proved toward this supplier.  The per-callee fact has a second consumer
   (the copy-destination supplier) and lands once. *)
Theorem annassign_init_env_agree:
  !env e id typ cenv cenv' st0 st1 ty.
    well_typed_expr env e /\ id NOTIN FDOM env.var_types /\
    (!callee callee_dflts.
       MEM callee (int_calls_expr e) /\
       ALOOKUP cenv.ce_func_defaults (nsid_to_string callee) =
         SOME callee_dflts ==>
       ~supported_exprs_exists
          (\x. (?t. x = Name t id) \/
               (?t tgt. x = Pop t tgt /\ target_root tgt = NameTarget id) \/
               expr_internal_call_root x \/
               (case x of
                  Builtin _ bt args => ~builtin_args_length_ok bt (LENGTH args)
                | TypeBuiltin _ bt _ args =>
                    ~type_builtin_args_length_ok bt (LENGTH args)
                | _ => F)) callee_dflts) /\
    declare_local cenv id typ st0 = (cenv',st1) ==>
    compile_expr cenv' ty e = compile_expr cenv ty e /\
    unwrap_value cenv' = unwrap_value cenv
Proof
  rpt gen_tac >> strip_tac >>
  `cenv' = cenv with <| ce_vars := cenv'.ce_vars;
      ce_var_type := cenv'.ce_var_type;
      ce_dynarray_capacity := cenv'.ce_dynarray_capacity |>` by
    (Cases_on `cenv.ce_alloca_locals` >>
     fs[declare_local_def, fresh_var_def, comp_bind_def, comp_return_def,
        LET_THM] >> gvs[compileEnvTheory.compile_env_component_equality]) >>
  `!nm. nm <> id ==> FLOOKUP cenv'.ce_vars nm = FLOOKUP cenv.ce_vars nm /\
      cenv'.ce_var_type nm = cenv.ce_var_type nm /\
      cenv'.ce_dynarray_capacity nm = cenv.ce_dynarray_capacity nm` by
    (Cases_on `cenv.ce_alloca_locals` >>
     fs[declare_local_def, fresh_var_def, comp_bind_def, comp_return_def,
        LET_THM] >> gvs[] >> rpt strip_tac >> BasicProvers.every_case_tac >>
     gvs[FLOOKUP_UPDATE, combinTheory.APPLY_UPDATE_THM]) >>
  `~supported_expr_exists
      (\x. (?t. x = Name t id) \/
           (?t tgt. x = Pop t tgt /\ target_root tgt = NameTarget id)) e` by
    metis_tac[well_typed_expr_no_name] >>
  conj_tac
  >- (qpat_assum `cenv' = _` SUBST1_TAC >>
      irule compile_expr_env_agree >>
      fs[supported_expr_exists_disj] >> rpt strip_tac >>
      metis_tac[CONJUNCT1 well_typed_expr_builtin_args_length]) >>
  simp[FUN_EQ_THM] >>
  qpat_assum `cenv' = _` SUBST1_TAC >>
  simp[runtime_default_unwrap_vars]
QED
