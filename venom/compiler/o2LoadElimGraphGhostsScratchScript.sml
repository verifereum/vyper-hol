Theory o2LoadElimGraphGhostsScratch
Ancestors
  loadElimRoundHistory loadElimFrozenLattice loadElimCopyGraph loadElimOccurrence
  loadElimSingletonAvailability loadElimAssignSemantics loadElimConfiguredGeneration
  loadElimKeyReadOperational loadElimReachedNormalize loadElimDefs loadElimSites
  loadElimLastWriter o1PassLift cfgTransformProofs cfgTransform
  mem2varBlockSimHelpers loadElimKeyRead
  frameExecutionHistory frameRelocationTaintBounds ptrDiscipline o1FrameLockstep o2Keep2Step
  venomWf venomWfProps venomFnInstsProofs venomInst venomExecProps passSharedDefs
  dfgAnalysisProps dfgDefs list rich_list arithmetic finite_map pred_set words o2DseStale o2HistoryTraceBridge o2FnRowCheck taintAgree
  lowerDloadReachableFloor readonlyInvokeCopyFwdStepsDret ghostSitePlacement frameHistoryWalk

Libs o2RunStageTermsLib

val le_in = subst [``j:num`` |-> ``pos:num``] (fst (dest_imp (o2RunStageTermsLib.stage ``CFP_Simple VP_LoadElimination`` ``[16; 25]`` ``o2_stale_run_ok C vs``)));
val le_lo = ``fixed_region_reserved lo C /\ ptr_discipline_of F o2_ptr_ok lo C vs``;
val le_S = ``wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  le_reachable_ssa fn``;

Definition le_space_taint_def:
  le_space_taint space tn a =
    case space of
      AddrSp_Memory => mem_word_taint tn.t_mem a
    | AddrSp_Storage => key_taint tn.t_stor (n2w a)
    | AddrSp_Transient => key_taint tn.t_trans (n2w a)
    | _ => {}
End

Definition le_op_ghost_def:
  le_op_ghost space (G,tn) a op <=>
    op_prov G op = NONE /\ op_taint tn op = le_space_taint space tn a
End

Definition le_ghost_step_def:
  le_ghost_step fn PG (G,tn) (PhiOcc bb u p) = (entry_prov fn u G, entry_taint_vars fn u tn) /\
  le_ghost_step fn PG (G,tn) (StepOcc bb m k u v) =
    if is_terminator (EL m bb.bb_instructions).inst_opcode then (G,tn)
    else (step_prov PG G (EL m bb.bb_instructions) v,
          step_taint (EL m bb.bb_instructions) u v tn)
End

Definition le_ghost_history_def:
  le_ghost_history fn PG es gs <=>
    LENGTH gs = LENGTH es /\ es <> [] /\
    EVERY (\g. taint_var_bounded (SND g).t_var) gs /\
    (!n bb m k u v.
       SUC n < LENGTH es /\ EL (SUC n) es = StepOcc bb m k u v /\
       (EL m bb.bb_instructions).inst_opcode = INVOKE ==>
       FST (EL (SUC n) gs) =
         DRESTRICT (FST (EL n gs)) (COMPL (set (EL m bb.bb_instructions).inst_outputs)) /\
       (SND (EL (SUC n) gs)).t_var =
         DRESTRICT (SND (EL n gs)).t_var
           (COMPL (set (EL m bb.bb_instructions).inst_outputs))) /\
    (!n.
       SUC n < LENGTH es /\
       (!bb m k u v. EL (SUC n) es = StepOcc bb m k u v ==>
          (EL m bb.bb_instructions).inst_opcode <> INVOKE) ==>
       EL (SUC n) gs = le_ghost_step fn PG (EL n gs) (EL (SUC n) es))
End

Definition le_ghost_visits_def:
  le_ghost_visits vs C stk fn PG es gs <=>
    !n bb m k u v.
      SUC n < LENGTH es /\ EL (SUC n) es = StepOcc bb m k u v ==>
      frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
        vs C stk PG (FST (EL n gs)) (SND (EL n gs)) fn (EL m bb.bb_instructions) u /\
      ~decode_stop (FST (EL n gs)) (SND (EL n gs)) fn u /\
      ?cs. frame_history vs C stk PG (FST (EL n gs)) (SND (EL n gs)) fn
             (EL m bb.bb_instructions) u cs
             (le_occ_visits (TAKE (SUC n) es) ++ [(EL m bb.bb_instructions,u)])
End

Definition le_history_only_visits_def:
  le_history_only_visits vs C stk fn PG es gs <=>
    !n bb m k u v.
      SUC n < LENGTH es /\ EL (SUC n) es = StepOcc bb m k u v ==>
      ?cs. frame_history vs C stk PG (FST (EL n gs)) (SND (EL n gs)) fn
             (EL m bb.bb_instructions) u cs
             (le_occ_visits (TAKE (SUC n) es) ++ [(EL m bb.bb_instructions,u)])
End

Definition le_copy_graph_ghosts_def:
  le_copy_graph_ghosts graph es hs <=>
    !n bb m k u v x op.
      SUC n < LENGTH es /\ EL (SUC n) es = StepOcc bb m k u v /\
      (EL m bb.bb_instructions).inst_outputs = [x] /\
      FLOOKUP graph.dfg_defs x =
        SOME (mk_assign_inst (EL m bb.bb_instructions) op) ==>
      FLOOKUP (FST (EL (SUC n) hs)) x = op_prov (FST (EL n hs)) op /\
      op_taint (SND (EL (SUC n) hs)) (Var x) = op_taint (SND (EL n hs)) op
End

Definition le_frozen_lattice_ghost_sound_def:
  le_frozen_lattice_ghost_sound C original fn sites demanded space result s0 es gs <=>
    (!h tail i s bb orig n key op.
      es = h ++ tail /\ h <> [] /\ le_occ_prefix C fn s0 h i s /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      lookup_block s.vs_current_bb original.fn_blocks = SOME orig /\
      s.vs_inst_idx = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n /\
      FLOOKUP (unwrap_load_lattice (df_at NONE result s.vs_current_bb n)) key =
        SOME [op] /\ demanded h s key ==>
      ?a. le_key_address_at (sites h s) space key s = SOME a /\
          le_op_ghost space (EL (PRE (LENGTH h)) gs) a op) /\
    (!h tail i s bb orig n key vs pre join u p suffix.
      es = h ++ tail /\ h <> [] /\ le_occ_prefix C fn s0 h i s /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      lookup_block s.vs_current_bb original.fn_blocks = SOME orig /\
      s.vs_inst_idx = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n /\
      FLOOKUP (unwrap_load_lattice (df_at NONE result s.vs_current_bb n)) key =
        SOME vs /\ 1 < LENGTH vs /\
      h = pre ++ PhiOcc join u p :: suffix /\ pre <> [] /\
      join.bb_label = find_join_block (cfg_analyze original) {} s.vs_current_bb /\
      (!b x y. MEM (PhiOcc b x y) suffix ==> b.bb_label <> join.bb_label) /\
      demanded h s key ==>
      OPTION_MAP (le_space_taint space (SND (EL (PRE (LENGTH pre)) gs)))
        (le_key_address_at (sites pre u) space key u) =
      OPTION_MAP (le_space_taint space (SND (EL (PRE (LENGTH h)) gs)))
        (le_key_address_at (sites h s) space key s)) /\
    (!h tail i s pre bb u p suffix pred key op.
      es = h ++ tail /\ le_occ_prefix C fn s0 h i s /\
      h = pre ++ PhiOcc bb u p :: suffix /\ pre <> [] /\
      u.vs_prev_bb = SOME pred /\
      FLOOKUP (unwrap_load_lattice (df_boundary NONE result pred)) key =
        SOME [op] /\ demanded pre u key ==>
      ?a. le_key_address_at (sites pre u) space key u = SOME a /\
          le_op_ghost space (EL (PRE (LENGTH pre)) gs) a op)
End

Triviality le_ghost_step_occ_valid:
  le_occ_prefix C fn s0 es j s /\
  at < LENGTH es /\ EL at es = StepOcc bb m k u v ==>
  lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
  m = u.vs_inst_idx /\ m < LENGTH bb.bb_instructions /\
  step_inst k C (EL m bb.bb_instructions) u = OK v /\
  MEM (EL m bb.bb_instructions) (fn_insts fn)
Proof
  strip_tac >>
  `MEM (StepOcc bb m k u v) es` by metis_tac[EL_MEM] >>
  `le_occ_valid C fn (StepOcc bb m k u v)` by metis_tac[le_occ_prefix_member] >>
  fs[le_occ_valid_def] >>
  metis_tac[MEM_fn_insts, EL_MEM, lookup_block_MEM]
QED

Theorem le_copy_graph_ghosts_add:
  wf_function fn /\ le_occ_prefix C fn s0 es j s /\
  le_copy_graph_ghosts graph es hs /\ MEM i (fn_insts fn) /\ i.inst_outputs = [v] /\
  (!n bb m k u t.
    SUC n < LENGTH es /\ EL (SUC n) es = StepOcc bb m k u t /\
    EL m bb.bb_instructions = i ==>
    FLOOKUP (FST (EL (SUC n) hs)) v = op_prov (FST (EL n hs)) op /\
    op_taint (SND (EL (SUC n) hs)) (Var v) = op_taint (SND (EL n hs)) op) ==>
  le_copy_graph_ghosts (dfg_add_defs graph [v] (mk_assign_inst i op)) es hs
Proof
  strip_tac >> simp[le_copy_graph_ghosts_def, dfg_add_defs_def, FLOOKUP_UPDATE] >>
  rpt gen_tac >> IF_CASES_TAC >> simp[]
  >- (strip_tac >>
      drule_all le_ghost_step_occ_valid >> strip_tac >>
      `i.inst_id = (EL m bb.bb_instructions).inst_id` by
        (qpat_x_assum `mk_assign_inst _ _ = mk_assign_inst _ _` mp_tac >>
         simp[mk_assign_inst_def, instruction_component_equality]) >>
      `i = EL m bb.bb_instructions` by metis_tac[fn_insts_id_unique, wf_function_def] >>
      gvs[mk_assign_inst_def, instruction_component_equality] >> metis_tac[]) >>
  fs[le_copy_graph_ghosts_def] >> metis_tac[]
QED

Triviality le_ghost_history_ordinary_step:
  le_ghost_history fn PG es gs /\ SUC ix < LENGTH es /\
  EL (SUC ix) es = StepOcc bb m k u t /\
  (EL m bb.bb_instructions).inst_opcode <> INVOKE ==>
  EL (SUC ix) gs = le_ghost_step fn PG (EL ix gs) (StepOcc bb m k u t)
Proof
  strip_tac >>
  qpat_x_assum `le_ghost_history _ _ _ _`
    (mp_tac o cj 5 o REWRITE_RULE [le_ghost_history_def]) >>
  disch_then (qspec_then `ix` mp_tac) >> simp[]
QED

Triviality le_ghost_phis_lookup_unwritten:
  !insts. x NOTIN le_phi_outputs insts ==>
    FLOOKUP (phis_prov prev G insts) x = FLOOKUP G x
Proof
  Induct >> simp[phis_prov_def, loadElimTargetWritesTheory.le_phi_outputs_cons] >>
  qx_gen_tac `inst` >> Cases_on `inst.inst_opcode = PHI` >>
  simp[FLOOKUP_set_prov]
QED

Triviality le_ghost_history_lookup_next:
  le_occ_prefix C fn s0 es i s /\ le_ghost_history fn PG es gs /\
  SUC n < LENGTH es /\ x NOTIN le_occ_writes (EL (SUC n) es) ==>
  FLOOKUP (FST (EL (SUC n) gs)) x = FLOOKUP (FST (EL n gs)) x
Proof
  strip_tac >>
  `le_occ_valid C fn (EL (SUC n) es)` by
    metis_tac[le_occ_prefix_member, EL_MEM] >>
  Cases_on `EL n gs` >>
  namedCases_on `EL (SUC n) es` ["bb m fuel u t", "bb u t"]
  >- (Cases_on `(EL m bb.bb_instructions).inst_opcode = INVOKE`
      >- (qpat_assum `le_ghost_history _ _ _ _`
            (mp_tac o cj 4 o REWRITE_RULE [le_ghost_history_def]) >>
          disch_then (qspecl_then [`n`, `bb`, `m`, `fuel`, `u`, `t`] mp_tac) >>
          gvs[le_occ_writes_def, FLOOKUP_DRESTRICT]) >>
      drule_all le_ghost_history_ordinary_step >>
      gvs[le_ghost_step_def, le_occ_writes_def, step_prov_def, FLOOKUP_set_prov] >>
      IF_CASES_TAC >> gvs[FLOOKUP_set_prov]) >>
  qpat_assum `le_ghost_history _ _ _ _`
    (mp_tac o cj 5 o REWRITE_RULE [le_ghost_history_def]) >>
  disch_then (qspec_then `n` mp_tac) >>
  gvs[le_ghost_step_def, le_occ_valid_def, le_occ_writes_def, entry_prov_def] >>
  metis_tac[le_ghost_phis_lookup_unwritten]
QED

Triviality le_ghost_history_lookup_interval:
  !k n. le_occ_prefix C fn s0 es i s /\ le_ghost_history fn PG es gs /\
    n + k < LENGTH es /\
    (!j. n < j /\ j <= n + k ==> x NOTIN le_occ_writes (EL j es)) ==>
    FLOOKUP (FST (EL (n + k) gs)) x = FLOOKUP (FST (EL n gs)) x
Proof
  Induct >> simp[ADD_CLAUSES] >> rpt gen_tac >> strip_tac >>
  `n + k < LENGTH es` by decide_tac >>
  `!j. n < j /\ j <= n + k ==> x NOTIN le_occ_writes (EL j es)` by
    (gen_tac >> strip_tac >> `j <= SUC (k + n)` by decide_tac >> metis_tac[]) >>
  `FLOOKUP (FST (EL (n + k) gs)) x = FLOOKUP (FST (EL n gs)) x` by metis_tac[] >>
  `x NOTIN le_occ_writes (EL (SUC (n + k)) es)` by
    (`n < SUC (n + k) /\ SUC (n + k) <= SUC (k + n)` by decide_tac >>
     metis_tac[]) >>
  `SUC (n + k) < LENGTH es` by decide_tac >>
  metis_tac[le_ghost_history_lookup_next, ADD_COMM]
QED

Triviality le_occ_prefix_starts_with_phi:
  !C fn s0 es i s. le_occ_prefix C fn s0 es i s ==>
    ?bb p rest. es = PhiOcc bb s0 p :: rest
Proof
  ho_match_mp_tac le_occ_prefix_ind >> simp[] >> metis_tac[APPEND]
QED

Triviality le_ghost_history_lookup_suffix:
  le_occ_prefix C fn s0 (pre ++ e::suffix) i s /\
  le_ghost_history fn PG (pre ++ e::suffix) gs /\
  EVERY (\q. x NOTIN le_occ_writes q) suffix ==>
  FLOOKUP (FST (LAST gs)) x = FLOOKUP (FST (EL (LENGTH pre) gs)) x
Proof
  strip_tac >>
  `LENGTH gs = LENGTH pre + SUC (LENGTH suffix)` by fs[le_ghost_history_def] >>
  `gs <> []` by (strip_tac >> fs[]) >>
  `PRE (LENGTH gs) = LENGTH pre + LENGTH suffix` by decide_tac >>
  `LAST gs = EL (LENGTH pre + LENGTH suffix) gs` by metis_tac[LAST_EL] >>
  mp_tac (Q.SPECL [`LENGTH (suffix : le_occurrence list)`,
                   `LENGTH (pre : le_occurrence list)`]
    (Q.INST [`es` |-> `pre ++ e::suffix`, `C` |-> `C`, `fn` |-> `fn`,
             `s0` |-> `s0`, `s` |-> `s`, `i` |-> `i`, `PG` |-> `PG`]
      le_ghost_history_lookup_interval)) >>
  simp[ADD_CLAUSES] >> impl_tac
  >- (gen_tac >> strip_tac >>
      `j - LENGTH pre = SUC (j - SUC (LENGTH pre))` by decide_tac >>
      `j - SUC (LENGTH pre) < LENGTH suffix` by decide_tac >>
      `EL j (pre ++ e::suffix) = EL (j - SUC (LENGTH pre)) suffix` by
        (`~(j < LENGTH pre)` by decide_tac >> simp[EL_APPEND_EQN]) >>
      fs[EVERY_EL]) >>
  simp[]
QED

Triviality le_ghost_history_taint_suffix:
  le_occ_prefix C fn s0 (pre ++ e::suffix) i s /\
  le_ghost_history fn PG (pre ++ e::suffix) gs /\
  EVERY (\q. x NOTIN le_occ_writes q) suffix ==>
  op_taint (SND (LAST gs)) (Var x) =
  op_taint (SND (EL (LENGTH pre) gs)) (Var x)
Proof
  strip_tac >> qabbrev_tac `es = pre ++ e::suffix` >>
  `!insts prev tn. x NOTIN le_phi_outputs insts ==>
     FLOOKUP (phis_taint prev tn insts) x = FLOOKUP tn.t_var x` by
    (Induct >> simp[phis_taint_def,loadElimTargetWritesTheory.le_phi_outputs_cons] >>
     qx_gen_tac `inst` >> Cases_on `inst.inst_opcode = PHI` >>
     simp[ptrTaintCleanTheory.set_var_taint_lookup]) >>
  `!n. SUC n < LENGTH es /\ x NOTIN le_occ_writes (EL (SUC n) es) ==>
     op_taint (SND (EL (SUC n) gs)) (Var x) = op_taint (SND (EL n gs)) (Var x)` by
    (rpt strip_tac >> Cases_on `EL n gs` >>
     namedCases_on `EL (SUC n) es` ["bb m fuel u t", "bb u t"]
     >- (Cases_on `(EL m bb.bb_instructions).inst_opcode = INVOKE`
         >- (qpat_assum `le_ghost_history _ _ _ _`
               (mp_tac o cj 4 o REWRITE_RULE [le_ghost_history_def]) >>
             disch_then (qspecl_then [`n`, `bb`, `m`, `fuel`, `u`, `t`] mp_tac) >>
             gvs[le_occ_writes_def,op_taint_def,FLOOKUP_DRESTRICT]) >>
         drule_all le_ghost_history_ordinary_step >>
         gvs[le_ghost_step_def,le_occ_writes_def] >>
         IF_CASES_TAC >> simp[step_taint_def,op_taint_def,ptrTaintCleanTheory.set_var_taint_lookup]) >>
     `?front rest. es = front ++ PhiOcc bb u t :: rest` by metis_tac[EL_MEM,MEM_SPLIT] >>
     `lookup_block u.vs_current_bb fn.fn_blocks = SOME bb` by
       metis_tac[loadElimOccurrenceInversionTheory.le_occ_prefix_phi_semantics] >>
     qpat_assum `le_ghost_history _ _ _ _`
       (mp_tac o cj 5 o REWRITE_RULE [le_ghost_history_def]) >>
     disch_then (qspec_then `n` mp_tac) >>
     impl_tac >- (asm_rewrite_tac[] >> simp[]) >>
     disch_then SUBST1_TAC >> asm_rewrite_tac[] >>
     simp[le_ghost_step_def,entry_taint_vars_def,op_taint_def,
          ASSUME ``lookup_block u.vs_current_bb fn.fn_blocks = SOME bb``] >>
     fs[le_occ_writes_def]) >>
  `!d. d <= LENGTH suffix ==>
     op_taint (SND (EL (LENGTH pre + d) gs)) (Var x) =
     op_taint (SND (EL (LENGTH pre) gs)) (Var x)` by
    (Induct >> simp[] >> strip_tac >>
     `LENGTH pre + SUC d = SUC (LENGTH pre + d) /\ d < LENGTH suffix` by decide_tac >>
     `SUC (LENGTH pre + d) < LENGTH es` by
       (simp[Abbr`es`] >> decide_tac) >>
     `~(SUC (LENGTH pre + d) < LENGTH pre) /\
       SUC (LENGTH pre + d) - LENGTH pre = SUC d` by decide_tac >>
     `EL (SUC (LENGTH pre + d)) es = EL d suffix` by
       asm_simp_tac (srw_ss()) [Abbr`es`,EL_APPEND_EQN] >>
     `x NOTIN le_occ_writes (EL d suffix)` by fs[EVERY_EL] >>
     `d <= LENGTH suffix` by decide_tac >>
     metis_tac[]) >>
  `LENGTH gs = LENGTH pre + SUC (LENGTH suffix)` by fs[le_ghost_history_def,Abbr`es`] >>
  `gs <> [] /\ LENGTH suffix <= LENGTH suffix` by (Cases_on `gs` >> fs[]) >>
  `PRE (LENGTH gs) = LENGTH pre + LENGTH suffix` by decide_tac >>
  metis_tac[LAST_EL]
QED

Triviality le_ghost_copy_definition:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ le_load_copy_graph ctx fn graph /\
  def_available_at fn bb (SOME i) x /\
  FLOOKUP graph.dfg_defs x = SOME copied /\ copied.inst_opcode = ASSIGN /\
  copied.inst_operands = [op] ==>
  ?db di. MEM db fn.fn_blocks /\ MEM di db.bb_instructions /\
    di.inst_outputs = [x] /\ di.inst_opcode <> PHI /\
    copied = mk_assign_inst di op /\
    (!w. op = Var w ==> def_available_at fn db (SOME di) w)
Proof
  strip_tac >>
  `ssa_form fn` by metis_tac[loadElimReachableSSATheory.le_reachable_ssa_unique] >>
  qpat_assum `le_load_copy_graph _ _ _`
    (mp_tac o REWRITE_RULE [le_load_copy_graph_def]) >>
  disch_then (qspecl_then [`x`, `copied`] mp_tac) >> simp[] >> strip_tac
  >- (`dfg_get_def (dfg_build_function fn) x = SOME copied` by simp[dfg_get_def_def] >>
      drule dfg_build_function_correct >> strip_tac >>
      `?db. MEM db fn.fn_blocks /\ MEM copied db.bb_instructions` by
        metis_tac[fn_insts_mem_block] >>
      `inst_wf copied` by metis_tac[fn_inst_wf_def] >>
      `copied.inst_outputs = [x]` by
        (fs[inst_wf_def] >> Cases_on `copied.inst_outputs` >> gvs[] >>
         Cases_on `t` >> gvs[]) >>
      qexistsl_tac [`db`, `copied`] >> simp[mk_assign_inst_def, instruction_component_equality] >>
      `fn_reachable fn db.bb_label` by metis_tac[loadElimReachableNormalizeTheory.le_available_definition_reachable, MEM] >>
      rpt strip_tac >> irule loadElimReachableSSATheory.le_reachable_ssa_ordinary_available >>
      simp[]) >>
  rename1 `copied = mk_assign_inst (EL m db.bb_instructions) src` >>
  `src = op` by
    (qpat_x_assum `copied = mk_assign_inst _ _` SUBST_ALL_TAC >>
     gvs[mk_assign_inst_def]) >>
  qpat_x_assum `src = op` SUBST_ALL_TAC >>
  `(EL m db.bb_instructions).inst_opcode <> PHI` by
    (drule_all le_configured_load_opcode >> simp[] >> strip_tac >> gvs[]) >>
  `MEM (EL m db.bb_instructions) db.bb_instructions` by simp[EL_MEM] >>
  `fn_reachable fn db.bb_label` by metis_tac[loadElimReachableNormalizeTheory.le_available_definition_reachable, MEM] >>
  qexistsl_tac [`db`, `EL m db.bb_instructions`] >> simp[]
QED

Theorem le_occ_available_copy_normalize_prov:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es i s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ i.inst_opcode <> PHI /\
  le_configured_context ctx /\ le_load_copy_graph ctx fn graph /\
  le_copy_graph_sound graph es /\ le_copy_graph_ghosts graph es gs /\
  le_ghost_history fn PG es gs /\ le_ghost_visits vs C stk fn PG es gs /\
  frame_history vs C stk PG (FST (LAST gs)) (SND (LAST gs)) fn i s cs
    (le_occ_visits es ++ [(i,s)]) /\
  MEM x (fn_all_vars fn) /\ def_available_at fn bb (SOME i) x /\
  (!v. normalize_operand graph [] (Var x) = Var v ==> MEM v (fn_all_vars fn)) ==>
  op_prov (FST (LAST gs)) (normalize_operand graph [] (Var x)) =
    op_prov (FST (LAST gs)) (Var x)
Proof
  strip_tac >>
  `!g0 x0 d0 a0.
      le_load_copy_graph ctx fn g0 /\ le_copy_graph_ghosts g0 es gs /\
      def_available_at fn bb (SOME i) x0 /\
      FLOOKUP g0.dfg_defs x0 = SOME d0 /\ d0.inst_opcode = ASSIGN /\
      d0.inst_operands = [a0] ==>
      op_prov (FST (LAST gs)) (Var x0) = op_prov (FST (LAST gs)) a0` by
    (qx_genl_tac [`g0`, `x0`, `d0`, `a0`] >> strip_tac >>
      `ssa_form fn` by metis_tac[loadElimReachableSSATheory.le_reachable_ssa_unique] >>
      drule_all (Q.INST [`x` |-> `x0`, `graph` |-> `g0`] le_ghost_copy_definition) >>
      strip_tac >>
      drule_all (Q.INST [`v` |-> `x0`] le_occ_available_last_writer) >> strip_tac >>
      `MEM x0 di.inst_outputs` by simp[] >>
      drule_all le_occ_writer_static_unique >>
      namedCases_on `e` ["wb m fuel u t", "wb u t"] >> simp[] >> strip_tac
      >- (`wb = db` by
            (drule_all le_occ_writer_instruction >> simp[] >>
             metis_tac[wf_function_instruction_block]) >>
          qpat_x_assum `wb = db` SUBST_ALL_TAC >>
          `pre <> []` by
            (drule le_occ_prefix_starts_with_phi >> Cases_on `pre` >> gvs[]) >>
          `?n. LENGTH pre = SUC n` by (Cases_on `LENGTH pre` >> fs[LENGTH_NIL]) >>
          `EL (SUC n) es = StepOcc db m fuel u t /\ SUC n < LENGTH es` by simp[EL_APPEND_EQN] >>
          `FLOOKUP (FST (EL (SUC n) gs)) x0 = op_prov (FST (EL n gs)) a0` by
            (qpat_assum `le_copy_graph_ghosts _ _ _`
               (mp_tac o REWRITE_RULE [le_copy_graph_ghosts_def]) >>
             disch_then (qspecl_then [`n`, `db`, `m`, `fuel`, `u`, `t`, `x0`, `a0`] mp_tac) >>
             simp[]) >>
          `FLOOKUP (FST (LAST gs)) x0 = FLOOKUP (FST (EL (SUC n) gs)) x0` by
            metis_tac[le_ghost_history_lookup_suffix] >>
          namedCases_on `a0` ["lit", "y", "lbl"]
          >- gvs[op_prov_def]
          >- (simp[op_prov_def] >>
              `def_available_at fn db (SOME (EL m db.bb_instructions)) y` by metis_tac[] >>
              `x0 <> y` by metis_tac[venomSsaAvailabilityTheory.ssa_output_unavailable_at_definition, MEM] >>
              `EVERY (\q. y NOTIN le_occ_writes q) suffix` by
                (simp[EVERY_MEM] >> qx_gen_tac `q` >> strip_tac >>
                 spose_not_then assume_tac >>
                 drule (iffLR MEM_SPLIT) >> strip_tac >>
                 `le_occ_prefix C fn s0 ((pre ++ StepOcc db m fuel u t::l1) ++ q::l2) i s` by
                   (PURE_REWRITE_TAC[GSYM APPEND_ASSOC, APPEND] >>
                    qpat_x_assum `suffix = _` SUBST_ALL_TAC >>
                    qpat_x_assum `es = _` SUBST_ALL_TAC >> first_assum ACCEPT_TAC) >>
                 `le_occ_wrote l2 x0` by metis_tac[loadElimTemporalStabilityTheory.le_occ_available_source_crossing, MEM] >>
                 fs[loadElimOccurrenceCoverageTheory.le_occ_wrote_def, EVERY_MEM] >> metis_tac[]) >>
              `y NOTIN le_occ_writes (EL (SUC n) es)` by simp[le_occ_writes_def] >>
              `FLOOKUP (FST (EL (SUC n) gs)) y = FLOOKUP (FST (EL n gs)) y` by
                metis_tac[le_ghost_history_lookup_next] >>
              metis_tac[le_ghost_history_lookup_suffix, op_prov_def]) >>
          gvs[op_prov_def]) >>
      mp_tac (Q.SPEC `wb.bb_instructions` analysisSimProofsBaseTheory.phi_prefix_all_phi) >>
      simp[EVERY_MEM] >> metis_tac[]) >>
  `!graph visited op.
      le_load_copy_graph ctx fn graph /\ le_copy_graph_ghosts graph es gs /\
      (!v. op = Var v ==> def_available_at fn bb (SOME i) v) ==>
      op_prov (FST (LAST gs)) (normalize_operand graph visited op) =
      op_prov (FST (LAST gs)) op` by
    (recInduct normalize_operand_ind >> rpt conj_tac
     >- (rpt gen_tac >> strip_tac >> strip_tac >>
         Cases_on `MEM v visited` >- (ONCE_REWRITE_TAC[normalize_operand_def] >> fs[]) >>
         Cases_on `FLOOKUP dfg.dfg_defs v` >- (ONCE_REWRITE_TAC[normalize_operand_def] >> fs[]) >>
         rename1 `FLOOKUP dfg.dfg_defs v = SOME copied` >>
         reverse (Cases_on `copied.inst_opcode = ASSIGN`)
         >- (ONCE_REWRITE_TAC[normalize_operand_def] >> fs[]) >>
         Cases_on `copied.inst_operands` >- (ONCE_REWRITE_TAC[normalize_operand_def] >> fs[]) >>
         Cases_on `t` >> ONCE_REWRITE_TAC[normalize_operand_def] >> fs[] >> rename1 `copied.inst_operands = [src]` >>
         `op_prov (FST (LAST gs)) (Var v) = op_prov (FST (LAST gs)) src` by
           metis_tac[] >>
         `op_prov (FST (LAST gs)) (normalize_operand dfg (v::visited) src) =
          op_prov (FST (LAST gs)) src` suffices_by metis_tac[] >>
         first_x_assum irule >> rpt strip_tac >> gvs[] >>
         irule le_copy_graph_source_available >> metis_tac[])
     >- (ONCE_REWRITE_TAC[normalize_operand_def] >> fs[])
     >- (ONCE_REWRITE_TAC[normalize_operand_def] >> fs[])) >>
  first_x_assum (qspecl_then [`graph`, `[]:string list`, `Var x`] mp_tac) >>
  simp[]
QED

Triviality le_ghost_stale_step_append:
  pre <> [] /\ le_ghost_visits vs C stk fn PG (pre ++ StepOcc bb n k u v :: tail) gs ==>
  dse_stale_vars fn PG ((le_occ_visits pre ++ [(EL n bb.bb_instructions,u)]) ++ [(i,s)]) =
  if is_terminator (EL n bb.bb_instructions).inst_opcode then
    case lookup_block s.vs_current_bb fn.fn_blocks of
      NONE => dse_stale_vars fn PG (le_occ_visits pre ++ [(EL n bb.bb_instructions,u)])
    | SOME b => dse_stale_phis s.vs_prev_bb
                  (dse_stale_vars fn PG (le_occ_visits pre ++ [(EL n bb.bb_instructions,u)]))
                  b.bb_instructions
  else dse_stale_step (FST (EL (PRE (LENGTH pre)) gs))
         (dse_stale_vars fn PG (le_occ_visits pre ++ [(EL n bb.bb_instructions,u)]))
         (EL n bb.bb_instructions) u
Proof
  strip_tac >> qpat_x_assum `le_ghost_visits _ _ _ _ _ _ _` (mp_tac o REWRITE_RULE [le_ghost_visits_def]) >>
  disch_then (qspecl_then [`PRE (LENGTH (pre:le_occurrence list))`, `bb`, `n`, `k`, `u`, `v`] mp_tac) >>
  `SUC (PRE (LENGTH pre)) = LENGTH pre` by (Cases_on `pre` >> gvs[]) >>
  simp[EL_APPEND_EQN, TAKE_LENGTH_APPEND] >> strip_tac >>
  drule o2DseStaleTheory.dse_stale_vars_append >> simp[]
QED

Triviality le_occ_cut_last_step:
  le_occ_prefix C fn s0 pre i s /\ LAST pre = StepOcc bb n k u v ==>
  ~is_terminator (EL n bb.bb_instructions).inst_opcode
Proof
  rw[Once le_occ_prefix_cases, LAST_APPEND_CONS] >> fs[]
QED

Triviality le_stale_visit_inst_irrelevant:
  dse_stale_vars fn PG (h ++ [(i,s)]) = dse_stale_vars fn PG (h ++ [(j,s)])
Proof
  Cases_on `FOLDL (dse_stale_observe fn PG) (NONE,FEMPTY,EMPTY) h` >>
  rename1 `FOLDL _ _ _ = (prev,rest)` >> PairCases_on `rest` >>
  simp[dse_stale_vars_def, FOLDL_APPEND, dse_stale_observe_def] >>
  rpt (pairarg_tac >> simp[])
QED

Theorem le_ghost_stale_unwritten_suffix:
  le_occ_prefix C fn s0 pre j u /\
  le_occ_prefix C fn s0 (pre ++ suffix) i s /\
  le_ghost_history fn PG (pre ++ suffix) gs /\
  le_ghost_visits vs C stk fn PG (pre ++ suffix) gs /\
  EVERY (\e. x NOTIN le_occ_writes e) suffix ==>
  (x IN dse_stale_vars fn PG (le_occ_visits pre ++ [(j,u)]) ==>
   x IN dse_stale_vars fn PG (le_occ_visits (pre ++ suffix) ++ [(i,s)])) /\
  (!y bz.
    EVERY (\e. y NOTIN le_occ_writes e) suffix /\
    FLOOKUP (FST (LAST gs)) x = SOME bz /\
    FLOOKUP (FST (LAST gs)) y = SOME bz /\
    (x IN dse_stale_vars fn PG (le_occ_visits pre ++ [(j,u)]) <=>
     y IN dse_stale_vars fn PG (le_occ_visits pre ++ [(j,u)])) ==>
    (x IN dse_stale_vars fn PG (le_occ_visits (pre ++ suffix) ++ [(i,s)]) <=>
     y IN dse_stale_vars fn PG (le_occ_visits (pre ++ suffix) ++ [(i,s)])))
Proof
  strip_tac >>
  `!C fn s0 pre i s j u tail.
      le_occ_prefix C fn s0 pre i s /\ le_occ_prefix C fn s0 pre j u /\
      le_ghost_visits vs C stk fn PG (pre ++ tail) gs ==>
      dse_stale_vars fn PG (le_occ_visits pre ++ [(i,s)]) =
      dse_stale_vars fn PG (le_occ_visits pre ++ [(j,u)])` by
    (rpt (pop_assum (K ALL_TAC)) >> rpt strip_tac >>
     `pre <> []` by metis_tac[le_occ_prefix_starts_with_phi, NOT_CONS_NIL] >>
     `u = s` by metis_tac[le_occ_prefix_chain, loadElimOccurrenceReadTheory.le_occ_chain_end] >>
     Cases_on `le_occ_visits pre = []` >- metis_tac[le_stale_visit_inst_irrelevant] >>
     `PRE (LENGTH (le_occ_visits pre)) < LENGTH (le_occ_visits pre)` by (Cases_on `le_occ_visits pre` >> gvs[]) >>
     drule le_occ_visits_at >> disch_then (qx_choosel_then [`past`, `bb0`, `n0`, `fuel0`, `q0`, `r0`, `rest`] strip_assume_tac) >>
     qpat_x_assum `pre = _` SUBST_ALL_TAC >>
     `le_occ_visits rest = []` by (qpat_x_assum `LENGTH (le_occ_visits past) = _` mp_tac >> simp[le_occ_visits_append, le_occ_visits_def, ADD_CLAUSES] >> Cases_on `le_occ_visits rest` >> simp[] >> decide_tac) >>
     `past <> []` by (drule le_occ_prefix_starts_with_phi >> Cases_on `past` >> gvs[]) >>
     qpat_x_assum `le_ghost_visits _ _ _ _ _ _ _` (assume_tac o REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >>
     drule_all le_ghost_stale_step_append >> simp[le_occ_visits_append, le_occ_visits_def, APPEND_ASSOC] >> metis_tac[]) >>
  `!insts v. v NOTIN le_phi_outputs insts ==>
      !p st. v IN dse_stale_phis p st insts <=> v IN st` by
    (Induct >> simp[dse_stale_phis_def, loadElimTargetWritesTheory.le_phi_outputs_cons] >>
     gen_tac >> Cases_on `h.inst_opcode = PHI` >> simp[dse_stale_phis_def] >>
     rpt strip_tac >> rpt (CASE_TAC >> gvs[])) >>
  `!G st inst u v. v NOTIN set inst.inst_outputs ==>
      (v IN dse_stale_step G st inst u <=>
       v IN st \/ inst.inst_opcode = DALLOCA /\
       ?b z. FLOOKUP G v = SOME (b,z) /\ z <> 0 /\
         w2n u.vs_initial_fmp <= b /\ w2n u.vs_fmp < b + z)` by
    (rw[dse_stale_step_def] >> rpt (CASE_TAC >> gvs[])) >>
  `!C fn s0 h i s. le_occ_prefix C fn s0 h i s ==>
    !pre suffix j u tail x y.
      le_occ_prefix C fn s0 h i s /\ h = pre ++ suffix /\ le_occ_prefix C fn s0 pre j u /\
      le_ghost_visits vs C stk fn PG (h ++ tail) gs /\
      EVERY (\e. x NOTIN le_occ_writes e /\ y NOTIN le_occ_writes e) suffix /\
      (!k. LENGTH pre <= k /\ k < LENGTH h ==>
        FLOOKUP (FST (EL (PRE k) gs)) x = FLOOKUP (FST (EL (PRE k) gs)) y) ==>
      (x IN dse_stale_vars fn PG (le_occ_visits pre ++ [(j,u)]) ==>
       x IN dse_stale_vars fn PG (le_occ_visits h ++ [(i,s)])) /\
      ((x IN dse_stale_vars fn PG (le_occ_visits pre ++ [(j,u)]) <=>
        y IN dse_stale_vars fn PG (le_occ_visits pre ++ [(j,u)])) ==>
       (x IN dse_stale_vars fn PG (le_occ_visits h ++ [(i,s)]) <=>
        y IN dse_stale_vars fn PG (le_occ_visits h ++ [(i,s)])))` by
    (qpat_x_assum `le_occ_prefix C fn s0 pre j u` (K ALL_TAC) >> qpat_x_assum `le_occ_prefix C fn s0 (pre ++ suffix) i s` (K ALL_TAC) >>
     qpat_x_assum `le_ghost_history _ _ _ _` (K ALL_TAC) >> qpat_x_assum `le_ghost_visits _ _ _ _ _ _ _` (K ALL_TAC) >> qpat_x_assum `EVERY _ suffix` (K ALL_TAC) >>
     ho_match_mp_tac le_occ_prefix_strongind >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
     qx_genl_tac [`pre`, `suffix`, `cutinst`, `cutstate`, `tail`, `x`, `y`] >> strip_tac >>
     (Cases_on `suffix` >- (gvs[] >> metis_tac[APPEND]))
     >- (`pre <> []` by metis_tac[le_occ_prefix_starts_with_phi, NOT_CONS_NIL] >>
         Cases_on `pre` >> gvs[])
     >- (rename1 `es ++ [StepOcc bb q.vs_inst_idx k q r] = pre ++ a::suffix` >>
         `?mid. es = pre ++ mid /\ a::suffix = mid ++ [StepOcc bb q.vs_inst_idx k q r]` by
           (qpat_x_assum `es ++ [_] = _` mp_tac >> simp[APPEND_EQ_APPEND] >>
            strip_tac >- metis_tac[] >> Cases_on `l` >> gvs[]) >>
         qpat_assum `!pre suffix j u tail x y. _` (qspecl_then [`pre`, `mid`, `cutinst`, `cutstate`, `StepOcc bb q.vs_inst_idx k q r::tail`, `x`, `y`] mp_tac) >>
         qpat_x_assum `le_ghost_visits _ _ _ _ _ _ _` (assume_tac o REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >>
         qpat_assum `a::suffix = _` (fn eq => qpat_x_assum `EVERY _ (a::suffix)` (assume_tac o REWRITE_RULE [eq, EVERY_APPEND])) >>
         impl_tac >- fs[LENGTH_APPEND] >> strip_tac >>
         `es <> []` by metis_tac[le_occ_prefix_starts_with_phi, NOT_CONS_NIL] >>
         drule_all le_ghost_stale_step_append >>
         `FLOOKUP (FST (EL (PRE (LENGTH es)) gs)) x = FLOOKUP (FST (EL (PRE (LENGTH es)) gs)) y` by
           (qpat_x_assum `!k. LENGTH pre <= k /\ k < LENGTH _ ==> _` (qspec_then `LENGTH es` mp_tac) >> simp[]) >>
         fs[le_occ_visits_append, le_occ_visits_def, le_occ_writes_def, LENGTH_APPEND] >> strip_tac >> gvs[le_occ_visits_append] >> metis_tac[])
     >> rename1 `es ++ [StepOcc bb q.vs_inst_idx k q r; PhiOcc b r p] = pre ++ a::suffix` >>
     `?mid. es = pre ++ mid /\ a::suffix = mid ++ [StepOcc bb q.vs_inst_idx k q r; PhiOcc b r p]` by
       (qpat_x_assum `es ++ [_; _] = _` mp_tac >> simp[APPEND_EQ_APPEND] >>
        strip_tac >- metis_tac[] >> Cases_on `l` >> gvs[] >>
        Cases_on `t` >> gvs[] >>
        `LAST (es ++ [StepOcc bb q.vs_inst_idx k q r]) = StepOcc bb q.vs_inst_idx k q r` by simp[LAST_APPEND_CONS] >>
        drule_all le_occ_cut_last_step >> simp[]) >>
     qpat_assum `!pre suffix j u tail x y. _` (qspecl_then [`pre`, `mid`, `cutinst`, `cutstate`, `StepOcc bb q.vs_inst_idx k q r::PhiOcc b r p::tail`, `x`, `y`] mp_tac) >>
     qpat_x_assum `le_ghost_visits _ _ _ _ _ _ _` (assume_tac o REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >>
     qpat_assum `a::suffix = _` (fn eq => qpat_x_assum `EVERY _ (a::suffix)` (assume_tac o REWRITE_RULE [eq, EVERY_APPEND])) >>
     impl_tac >- fs[LENGTH_APPEND] >> strip_tac >>
     `es <> []` by metis_tac[le_occ_prefix_starts_with_phi, NOT_CONS_NIL] >>
     drule_all le_ghost_stale_step_append >>
     `p.vs_current_bb = r.vs_current_bb` by metis_tac[venomExecProofsTheory.eval_phis_preserves_current_bb] >>
     fs[le_occ_visits_append, le_occ_visits_def, le_occ_writes_def] >> strip_tac >> gvs[le_occ_visits_append] >> metis_tac[]) >>
  conj_tac
  >- (qpat_assum `!C fn s0 h i s. le_occ_prefix _ _ _ _ _ _ ==> _` (qspecl_then [`C`, `fn`, `s0`, `pre ++ suffix`, `i`, `s`] mp_tac) >>
      simp[] >> disch_then (qspecl_then [`pre`, `suffix`, `j`, `u`, `[]`, `x`, `x`] mp_tac) >>
      simp[]) >>
  rpt strip_tac >>
  qpat_assum `!C fn s0 h i s. le_occ_prefix _ _ _ _ _ _ ==> _` (qspecl_then [`C`, `fn`, `s0`, `pre ++ suffix`, `i`, `s`] mp_tac) >>
  simp[] >> disch_then (qspecl_then [`pre`, `suffix`, `j`, `u`, `[]`, `x`, `y`] mp_tac) >>
  fs[EVERY_MEM] >> impl_tac
  >- (rpt strip_tac >>
      `pre <> []` by metis_tac[le_occ_prefix_starts_with_phi, NOT_CONS_NIL] >>
      `SUC (PRE k) = k` by (Cases_on `k` >> Cases_on `pre` >> fs[]) >>
      `pre ++ suffix = TAKE (PRE k) (pre ++ suffix) ++ EL (PRE k) (pre ++ suffix) :: DROP k (pre ++ suffix)` by
        (mp_tac (Q.ISPECL [`(pre:le_occurrence list) ++ suffix`, `PRE k`] rich_listTheory.DROP_EL_CONS) >> simp[GSYM ADD1] >> disch_then (mp_tac o AP_TERM ``APPEND (TAKE (PRE k) ((pre:le_occurrence list) ++ suffix))``) >> REWRITE_TAC[TAKE_DROP] >> simp[]) >>
      `DROP k (pre ++ suffix) = DROP (k - LENGTH pre) suffix` by simp[DROP_APPEND2] >>
      qpat_x_assum `pre ++ suffix = TAKE _ _ ++ _` (fn eq => qpat_x_assum `le_ghost_history _ _ _ _` (assume_tac o ONCE_REWRITE_RULE [eq]) >> qpat_x_assum `le_occ_prefix _ _ _ (pre ++ suffix) i s` (assume_tac o ONCE_REWRITE_RULE [eq])) >>
      `EVERY (\e. x NOTIN le_occ_writes e /\ y NOTIN le_occ_writes e) (DROP k (pre ++ suffix))` by (simp[] >> irule EVERY_DROP >> fs[EVERY_MEM]) >>
      fs[EVERY_CONJ] >> map_every (fn name => mp_tac (Q.INST [`x` |-> name, `pre` |-> `TAKE (PRE k) ((pre:le_occurrence list) ++ suffix)`, `e` |-> `EL (PRE k) ((pre:le_occurrence list) ++ suffix)`, `suffix` |-> `DROP k ((pre:le_occurrence list) ++ suffix)`] le_ghost_history_lookup_suffix)) [`x`, `y`] >> simp[LENGTH_TAKE, MIN_DEF] >> metis_tac[]) >>
  simp[]
QED

Theorem le_occ_available_copy_normalize_stale:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es i s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ i.inst_opcode <> PHI /\
  le_configured_context ctx /\ le_load_copy_graph ctx fn graph /\
  le_copy_graph_sound graph es /\ le_copy_graph_ghosts graph es gs /\
  le_ghost_history fn PG es gs /\ le_ghost_visits vs C stk fn PG es gs /\
  frame_history vs C stk PG (FST (LAST gs)) (SND (LAST gs)) fn i s cs
    (le_occ_visits es ++ [(i,s)]) /\
  MEM x (fn_all_vars fn) /\ def_available_at fn bb (SOME i) x /\
  (!v. normalize_operand graph [] (Var x) = Var v ==> MEM v (fn_all_vars fn)) ==>
  (!v bz.
    normalize_operand graph [] (Var x) = Var v /\
    op_prov (FST (LAST gs)) (Var v) = SOME bz ==>
    (x IN dse_stale_vars fn PG (le_occ_visits es ++ [(i,s)]) <=>
     v IN dse_stale_vars fn PG (le_occ_visits es ++ [(i,s)])))
Proof
  strip_tac >> qx_genl_tac [`final`, `final_site`] >> strip_tac >>
  drule_all le_occ_available_copy_normalize_prov >> strip_tac >>
  `!g x0 copied y bz.
      le_load_copy_graph ctx fn g /\ def_available_at fn bb (SOME i) x0 /\
      FLOOKUP g.dfg_defs x0 = SOME copied /\ copied.inst_opcode = ASSIGN /\
      copied.inst_operands = [Var y] /\ FLOOKUP (FST (LAST gs)) x0 = SOME bz ==>
      FLOOKUP (FST (LAST gs)) y = SOME bz /\
      (x0 IN dse_stale_vars fn PG (le_occ_visits es ++ [(i,s)]) <=>
       y IN dse_stale_vars fn PG (le_occ_visits es ++ [(i,s)]))` by
    (qx_genl_tac [`g`, `x0`, `copied`, `y`, `site`] >> strip_tac >>
     `ssa_form fn` by metis_tac[loadElimReachableSSATheory.le_reachable_ssa_unique] >>
     drule_all (Q.INST [`x` |-> `x0`, `graph` |-> `g`] le_ghost_copy_definition) >>
     strip_tac >>
     `di <> copied ==> di.inst_opcode = ctx.lctx_config.lc_load` by
       (strip_tac >> qpat_assum `le_load_copy_graph ctx fn g` (mp_tac o REWRITE_RULE [le_load_copy_graph_def]) >>
        disch_then (qspecl_then [`x0`, `copied`] mp_tac) >> simp[] >> strip_tac
        >- (`dfg_get_def (dfg_build_function fn) x0 = SOME copied` by simp[dfg_get_def_def] >>
            drule dfg_build_function_correct >> strip_tac >>
            metis_tac[ssa_form_output_unique, fn_insts_mem_block, MEM])
        >> rename1 `n < LENGTH lb.bb_instructions` >>
        `MEM (EL n lb.bb_instructions) lb.bb_instructions` by simp[EL_MEM] >>
        metis_tac[ssa_form_output_unique, MEM]) >>
     qpat_x_assum `copied = mk_assign_inst _ _` (K ALL_TAC) >> drule_all (Q.INST [`v` |-> `x0`] le_occ_available_last_writer) >> strip_tac >>
     `MEM x0 di.inst_outputs` by simp[] >>
     drule_all le_occ_writer_static_unique >>
     reverse (namedCases_on `e` ["wb m fuel u t", "wb u t"]) >> simp[] >> strip_tac
     >- (mp_tac (Q.SPEC `wb.bb_instructions` analysisSimProofsBaseTheory.phi_prefix_all_phi) >>
         simp[EVERY_MEM] >> metis_tac[]) >>
     `pre <> []` by (drule le_occ_prefix_starts_with_phi >> Cases_on `pre` >> gvs[]) >>
     `?ix. LENGTH pre = SUC ix` by (Cases_on `LENGTH pre` >> fs[LENGTH_NIL]) >>
     `EL (SUC ix) es = StepOcc wb m fuel u t /\ SUC ix < LENGTH es` by simp[EL_APPEND_EQN] >>
     `FLOOKUP (FST (EL (SUC ix) gs)) x0 = SOME site` by
       metis_tac[le_ghost_history_lookup_suffix] >>
     `(EL m wb.bb_instructions).inst_opcode <> INVOKE` by
       (Cases_on `di = copied` >> fs[] >> drule_all (Q.INST [`inst` |-> `di`] le_configured_load_opcode) >> rw[] >> fs[]) >>
     drule_all le_ghost_history_ordinary_step >> strip_tac >>
     `di.inst_opcode = ASSIGN /\ di.inst_operands = [Var y]` by
       (Cases_on `di = copied` >> fs[] >>
        drule_all (Q.INST [`inst` |-> `di`] le_configured_load_opcode) >> strip_tac >> Cases_on `EL ix gs` >>
        gvs[le_ghost_step_def, is_terminator_def, step_prov_def, out_prov_def, FLOOKUP_set_prov]) >>
     `FLOOKUP (FST (EL ix gs)) y = SOME site` by
       (Cases_on `EL ix gs` >> rename1 `EL ix gs = (G,TG)` >>
        gvs[le_ghost_step_def, is_terminator_def, step_prov_def, out_prov_def, FLOOKUP_set_prov, first_prov_def, op_prov_def] >>
        Cases_on `FLOOKUP G y` >> gvs[]) >>
     `x0 <> y` by metis_tac[venomSsaAvailabilityTheory.ssa_output_unavailable_at_definition, MEM] >>
     `EVERY (\q. y NOTIN le_occ_writes q) suffix` by
       metis_tac[loadElimTemporalStabilityTheory.le_occ_assign_source_no_write] >>
     `y NOTIN le_occ_writes (EL (SUC ix) es)` by simp[le_occ_writes_def] >>
     `FLOOKUP (FST (LAST gs)) y = SOME site` by
       metis_tac[le_ghost_history_lookup_suffix, le_ghost_history_lookup_next] >>
     simp[] >>
     `?j p. le_occ_prefix C fn s0 (pre ++ [StepOcc wb m fuel u t]) j p` by
       (Cases_on `suffix` >- metis_tac[] >>
        rename1 `es = pre ++ StepOcc wb m fuel u t :: e :: rest` >>
        namedCases_on `e` ["nb nm nk nu nt", "nb nu np"]
        >- (drule le_occ_prefix_step_split >>
            disch_then (qspecl_then [`pre ++ [StepOcc wb m fuel u t]`, `nb`, `nm`, `nk`, `nu`, `nt'`, `rest`] mp_tac) >>
            simp[] >> metis_tac[]) >>
        `le_occ_prefix C fn s0 ((pre ++ [StepOcc wb m fuel u t]) ++ PhiOcc nb nu np::rest) i s` by
          metis_tac[APPEND_ASSOC, APPEND] >>
        drule loadElimOccurrenceInversionTheory.le_occ_prefix_phi_inversion >> strip_tac >> gvs[is_terminator_def]) >>
     `le_ghost_visits vs C stk fn PG (pre ++ StepOcc wb m fuel u t::suffix) gs` by metis_tac[] >>
     `x0 IN dse_stale_vars fn PG (le_occ_visits (pre ++ [StepOcc wb m fuel u t]) ++ [(j,p)]) <=>
      y IN dse_stale_vars fn PG (le_occ_visits (pre ++ [StepOcc wb m fuel u t]) ++ [(j,p)])` by
       (drule_all le_ghost_stale_step_append >>
        simp[le_occ_visits_append, le_occ_visits_def, is_terminator_def, dse_stale_step_def, op_prov_def] >>
        strip_tac >> fs[FIND_thm] >> IF_CASES_TAC >> gvs[]) >>
     mp_tac (Q.INST [`pre` |-> `pre ++ [StepOcc wb m fuel u t]`, `suffix` |-> `suffix`,
                      `x` |-> `x0`, `j` |-> `j`, `u` |-> `p`] le_ghost_stale_unwritten_suffix) >>
     PURE_REWRITE_TAC[GSYM APPEND_ASSOC, APPEND] >> simp[] >> metis_tac[]) >>
  `!g seen op. le_load_copy_graph ctx fn g ==>
       !x0 z site. op = Var x0 /\ def_available_at fn bb (SOME i) x0 /\
         normalize_operand g seen op = Var z /\ FLOOKUP (FST (LAST gs)) x0 = SOME site ==>
         (x0 IN dse_stale_vars fn PG (le_occ_visits es ++ [(i,s)]) <=>
          z IN dse_stale_vars fn PG (le_occ_visits es ++ [(i,s)]))` by
    (recInduct normalize_operand_ind >> rpt conj_tac
     >- (rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
         qpat_x_assum `normalize_operand _ _ _ = _` (assume_tac o ONCE_REWRITE_RULE [normalize_operand_def]) >>
         Cases_on `MEM v visited` >> fs[] >> Cases_on `FLOOKUP dfg.dfg_defs v` >> fs[] >>
         rename1 `FLOOKUP dfg.dfg_defs v = SOME copied` >>
         Cases_on `copied.inst_opcode = ASSIGN` >> Cases_on `copied.inst_operands` >>
         TRY (Cases_on `t`) >> fs[] >>
         rename1 `copied.inst_operands = [src]` >>
         namedCases_on `src` ["lit", "y", "lbl"] >>
         TRY (qpat_x_assum `normalize_operand _ _ _ = _` mp_tac >>
             ONCE_REWRITE_TAC[normalize_operand_def] >> simp[] >> NO_TAC) >>
         `def_available_at fn bb (SOME i) y` by metis_tac[le_copy_graph_source_available] >>
         qpat_x_assum `v = x0` SUBST_ALL_TAC >> qpat_assum `!g x0 copied y bz. _` (qspecl_then [`dfg`, `x0`, `copied`, `y`, `site`] mp_tac) >> simp[] >> strip_tac >>
         qpat_assum `!inst op. _ ==> _` (qspecl_then [`copied`, `Var y`] mp_tac) >> simp[] >>
         disch_then (qspecl_then [`y`, `z`, `site`] mp_tac) >> simp[] >> metis_tac[])
     >> simp[]) >>
  fs[op_prov_def] >> rfs[] >>
  qpat_assum `!g seen op. _` (qspecl_then [`graph`, `[]:string list`, `Var x`] mp_tac) >>
  simp[] >> disch_then (qspec_then `final_site` mp_tac) >> simp[]
QED

Theorem le_lk_op_load_record_bounds:
  ptr_discipline_of F o2_ptr_ok lo C vs /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  ~decode_stop G tn fn s /\ ~in_revert_forward fn s /\
  mem_read_ops inst = SOME ops /\ ops.iao_ofst = addr /\
  MEM (a,addr_space_word_scale AddrSp_Memory) (source_memory_read_ranges inst s) ==>
  (op_prov G addr = NONE /\ a + addr_space_word_scale AddrSp_Memory <= lo) \/
  (?x b z. addr = Var x /\ FLOOKUP G x = SOME (b,z) /\
     b <= a /\ a + addr_space_word_scale AddrSp_Memory <= b + z)
Proof
  strip_tac >>
  `access_ok lo G fn inst s` by
    (fs[taintAgreeReadWindowTheory.ptr_discipline_of_def] >>
     qpat_x_assum `!stk PG G tn fn inst s. _`
       (qspecl_then [`stk`, `PG`, `G`, `tn`, `fn`, `inst`, `s`] mp_tac) >>
     simp[ptr_state_ok_def]) >>
  `addr_space_word_scale AddrSp_Memory <> 0` by
    simp[venomEffectsTheory.addr_space_word_scale_def] >>
  qpat_x_assum `access_ok _ _ _ _ _` (mp_tac o REWRITE_RULE [access_ok_def]) >>
  simp[] >> strip_tac >>
  Cases_on `op_prov G addr = NONE /\ a + addr_space_word_scale AddrSp_Memory <= lo` >>
  simp[] >>
  qpat_x_assum `!off len. MEM (off,len) (source_memory_read_ranges inst s) /\ _ ==> _`
    (qspecl_then [`a`, `addr_space_word_scale AddrSp_Memory`] mp_tac) >>
  simp[] >> impl_tac >- metis_tac[NOT_LESS_EQUAL] >> simp[]
QED

Theorem le_copy_graph_ghosts_build:
  wf_function fn /\ le_occ_prefix C fn s0 es i s /\
  le_ghost_history fn PG es gs ==>
  le_copy_graph_ghosts (dfg_build_function fn) es gs
Proof
  strip_tac >> simp[le_copy_graph_ghosts_def] >> rpt gen_tac >> strip_tac >>
  drule_all le_ghost_step_occ_valid >> strip_tac >>
  qabbrev_tac `di = EL m bb.bb_instructions` >>
  `dfg_get_def (dfg_build_function fn) x = SOME (mk_assign_inst di op)` by
    simp[dfg_get_def_def] >>
  drule dfg_build_function_correct >> strip_tac >>
  `(mk_assign_inst di op).inst_id = di.inst_id` by simp[mk_assign_inst_def] >>
  `mk_assign_inst di op = di` by metis_tac[fn_insts_id_unique, wf_function_def] >>
  `di.inst_opcode = ASSIGN /\ di.inst_operands = [op]` by
    (qpat_x_assum `mk_assign_inst _ _ = _` mp_tac >>
     simp[mk_assign_inst_def, instruction_component_equality]) >>
  drule_all le_step_assign_result >> strip_tac >>
  `(EL m bb.bb_instructions).inst_opcode = ASSIGN` by fs[Abbr `di`] >>
  `(EL m bb.bb_instructions).inst_operands = [op]` by fs[Abbr `di`] >>
  `EL (SUC n) gs = le_ghost_step fn PG (EL n gs) (StepOcc bb m k u v)` by
    (match_mp_tac (Q.INST [`es` |-> `es`] le_ghost_history_ordinary_step) >> simp[]) >>
  Cases_on `EL n gs` >> rename1 `EL n gs = (G,tn)` >>
  gvs[le_ghost_step_def, is_terminator_def, step_prov_def, out_prov_def,
      first_prov_def, FLOOKUP_set_prov, op_taint_def, out_taint_def,
      step_taint_def, FLOOKUP_set_var_taint] >>
  Cases_on `op_prov G op` >> simp[]
QED

Triviality le_read_key_shape:
  inst.inst_operands = [addr] ==>
  (!src. load_get_read_key graph bp space norm inst = LK_Op src ==> src = norm addr) /\
  (!loc. load_get_read_key graph bp space norm inst = LK_Loc loc ==> ml_is_fixed loc)
Proof
  strip_tac >> simp[load_get_read_key_def] >>
  IF_CASES_TAC >> simp[] >> IF_CASES_TAC >> simp[]
QED

Theorem le_lk_op_cut_address:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  ctx.lctx_addr_space = AddrSp_Memory /\
  le_occ_prefix C fn s0 (pre ++ StepOcc bb n k q r :: mid) inst s /\
  le_transfer_generates ctx (EL n bb.bb_instructions) (LK_Op src) gen /\
  EVERY (le_retained_key_occ ctx fn (LK_Op src) (\_. T)) mid /\
  eval_operand (HD (EL n bb.bb_instructions).inst_operands) q = SOME w /\
  inst.inst_opcode = ctx.lctx_config.lc_load /\ inst.inst_operands = [addr] /\
  le_load_copy_graph ctx fn graph /\
  le_copy_graph_sound graph (pre ++ StepOcc bb n k q r :: mid) /\
  le_phi_sink_graph graph live (set (fn_all_vars fn)) rename /\
  (!x. src = Var x ==> MEM x (fn_all_vars fn)) /\
  load_get_read_key live ctx.lctx_bp AddrSp_Memory
    (normalize_operand live []) inst = LK_Op src ==>
  eval_operand addr s = SOME w /\ eval_operand src s = SOME w
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `g = StepOcc bb n k q r` >>
  `MEM g (pre ++ g :: mid)` by simp[] >>
  `le_occ_valid C fn g` by metis_tac[le_occ_prefix_member] >>
  `step_inst k C (EL n bb.bb_instructions) q = OK r` by
    fs[Abbr `g`, le_occ_valid_def] >>
  `le_inst_operands_valid ctx.lctx_dfg (EL n bb.bb_instructions) q` by
    (fs[Abbr `g`] >> irule loadElimStructuralCurrentnessTheory.le_occ_step_operands_valid >>
     simp[] >> qexistsl [`C`, `pre ++ StepOcc bb n k q r :: mid`, `inst`, `k`, `s`, `s0`, `r`] >> simp[]) >>
  `MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\ n < LENGTH bb.bb_instructions` by
    (mp_tac (Q.INST [`es` |-> `pre ++ StepOcc bb n k q r :: mid`, `i` |-> `inst`,
       `fuel` |-> `k`, `u` |-> `q`, `t` |-> `r`] loadElimSingletonSuffixTheory.le_occ_step_static) >>
     fs[Abbr `g`]) >>
  `!v. LK_Op src = LK_Op (Var v) ==> ~MEM v (EL n bb.bb_instructions).inst_outputs` by
    metis_tac[loadElimSingletonSuffixTheory.le_generator_key_output_separate] >>
  mp_tac (Q.INST [`sites` |-> `\_ : num. NONE : (num # num) option`,
    `inst` |-> `EL n bb.bb_instructions`, `s` |-> `q`, `key` |-> `LK_Op src`,
    `op` |-> `gen`, `fuel` |-> `k`, `t` |-> `r`] le_configured_generation_address_at) >>
  impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
  `!v. LK_Op src = LK_Op (Var v) ==> EVERY (\e. v NOTIN le_occ_writes e) mid` by
    (mp_tac (Q.INST [`key` |-> `LK_Op src`, `accept` |-> `\_. T`, `i` |-> `inst`]
       loadElimHomogeneousCurrentnessTheory.le_retained_key_suffix_no_write) >>
     simp[loadElimBoundaryProvenanceTheory.le_analyze_accumulating_fixpoint]) >>
  `le_key_address_at (\_ : num. NONE : (num # num) option) ctx.lctx_addr_space
      (LK_Op src) s = SOME a` by
    (irule EQ_TRANS >> irule_at Any loadElimOccurrenceReadTheory.le_occ_prefix_kept_key_address >>
     simp[] >> qexistsl [`\_ : num. NONE : (num # num) option`, `s0`, `pre`, `mid`,
       `inst`, `g`, `fn`, `C`] >>
     fs[loadElimOccurrenceReadTheory.le_key_address_at_occ_after, Abbr `g`, le_occ_post_def] >>
     metis_tac[]) >>
  `eval_operand src s = SOME w` by
    (Cases_on `eval_operand src s` >> gvs[le_key_address_at_def] >>
     metis_tac[w2n_n2w, w2n_11]) >>
  `normalize_operand live [] addr = src` by metis_tac[le_read_key_shape] >>
  `inst.inst_opcode = MLOAD` by (drule_all le_configured_load_opcode >> simp[]) >>
  `active_inst fn inst s` by metis_tac[le_occ_prefix_active] >>
  drule_all le_active_inst_lookup >> strip_tac >>
  `normalize_operand live [] addr = normalize_operand graph [] addr` by
    (irule le_phi_sink_normalize_present >> simp[] >>
     metis_tac[inst_operand_var_in_fn_all_vars, lookup_block_MEM, EL_MEM, MEM]) >>
  `eval_operand (normalize_operand graph [] addr) s = eval_operand addr s` by
    (irule le_occ_operand_copy_normalize >>
     qexistsl [`C`, `ctx`, `pre ++ g :: mid`, `fn`, `inst`, `s0`] >> simp[]) >>
  metis_tac[]
QED

Triviality le_configured_load_record:
  MEM ((EL m bb.bb_instructions).inst_opcode, space)
    [(MLOAD,AddrSp_Memory); (SLOAD,AddrSp_Storage);
     (TLOAD,AddrSp_Transient); (CALLDATALOAD,AddrSp_Calldata); (DLOAD,AddrSp_Data)] /\
  (EL m bb.bb_instructions).inst_operands = [addr] /\
  (EL m bb.bb_instructions).inst_outputs = [v] /\ eval_operand addr u = SOME w ==>
  FLOOKUP (FST (le_ghost_step fn PG (G,tn) (StepOcc bb m k u t))) v = NONE /\
  op_taint (SND (le_ghost_step fn PG (G,tn) (StepOcc bb m k u t))) (Var v) =
    le_space_taint space tn (w2n w)
Proof
  simp[] >> strip_tac >>
  gvs[le_ghost_step_def, le_space_taint_def, is_terminator_def,
      step_prov_def, out_prov_def, FLOOKUP_set_prov, op_taint_def, out_taint_def,
      step_taint_def, FLOOKUP_set_var_taint]
QED

Triviality le_completed_dalloca_site:
  frame_history vs C stk PG G tn fn inst s hs h /\ SUC i < LENGTH h /\
  EL i h = (root,pre) /\ root.inst_opcode = DALLOCA ==>
  IS_SOME (dyn_alloc_site root pre)
Proof
  strip_tac >>
  drule_all o2PtrProvenanceTheory.frame_history_completed_dalloca_event >>
  simp[basePtrProofsTheory.bp_dynamic_root_event_def] >>
  strip_tac >>
  `step_inst 0 C root pre = OK t` by
    simp[venomExecSemanticsTheory.step_inst_non_invoke] >>
  mp_tac (Q.INST [`i` |-> `root`, `s` |-> `pre`, `s'` |-> `t`,
     `fuel` |-> `0`, `C` |-> `C`] lowerDloadPtrDallocaTheory.dalloca_step_success) >>
  simp[] >> strip_tac >>
  simp[o2DynRootsDefsTheory.dyn_alloc_site_def]
QED

Theorem le_lk_loc_dynamic_retained_no_reissue:
  wf_function fn /\
  frame_history vs C stk PG G tn fn inst s cs h /\
  V = visits ++ rest /\
  LIST_REL (\(i,u) (e,f,j,t). f = fn /\ i = j /\ u = t) h visits /\
  cut <= PRE (LENGTH h) /\
  FLOOKUP (roots_at V cut).re_counts aid =
    FLOOKUP (roots_at V (PRE (LENGTH h))).re_counts aid /\
  SUC p < LENGTH h /\ EL p h = (root,u) /\
  root.inst_id = aid /\ root.inst_opcode = DALLOCA /\
  IS_SOME (dyn_alloc_site root u) ==>
  p < cut /\
  (!r. cut <= r /\ SUC r < LENGTH h ==> (FST (EL r h)).inst_id <> aid)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `hit = \((e,f,i,s) : list_visit). i.inst_id = aid /\ IS_SOME (dyn_alloc_site i s)` >>
  `LENGTH (FILTER hit (TAKE cut V)) =
     LENGTH (FILTER hit (TAKE (PRE (LENGTH h)) V))` by
    (qpat_x_assum `FLOOKUP _ aid = FLOOKUP _ aid`
       (mp_tac o BETA_RULE o AP_TERM ``\n : num option. option_CASE n 0 I``) >>
     simp[o2DynRootsDefsTheory.roots_at_def, o2FmpHandoffDynRootsTheory.fmp_dyn_visit_roots_site_fields,
          loadElimDynRootedTheory.dyn_root_fold_count, Abbr `hit`]) >>
  `LENGTH (FILTER hit (DROP cut (TAKE (PRE (LENGTH h)) V))) = 0` by
    (qpat_x_assum `LENGTH (FILTER hit (TAKE cut V)) = _` mp_tac >>
     mp_tac (Q.ISPECL [`cut:num`, `TAKE (PRE (LENGTH (h:(instruction # venom_state) list)))
                                (V:list_visit list)`] TAKE_DROP) >>
     disch_then (mp_tac o BETA_RULE o AP_TERM ``\xs. LENGTH (FILTER (hit:list_visit -> bool) xs)``) >>
     simp[Excl "TAKE_DROP", Excl "LENGTH_NIL", Excl "LENGTH_NIL_SYM", TAKE_TAKE_T, FILTER_APPEND_DISTRIB] >>
     decide_tac) >>
  `LENGTH h <= LENGTH (visits ++ rest)` by
    metis_tac[LIST_REL_LENGTH, LENGTH_APPEND, LESS_EQ_ADD] >>
  `LENGTH (TAKE (PRE (LENGTH h)) (visits ++ rest)) = PRE (LENGTH h)` by
    (irule LENGTH_TAKE >> decide_tac) >>
  `!i. cut <= i /\ SUC i < LENGTH h ==> ~hit (EL i V)` by
    (rpt strip_tac >>
     `i - cut < LENGTH (DROP cut (TAKE (PRE (LENGTH h)) V)) /\ i - cut + cut = i` by
       (simp[LENGTH_TAKE] >> decide_tac) >>
     `MEM (EL i V) (DROP cut (TAKE (PRE (LENGTH h)) V))` by
       (simp[MEM_EL] >> qexists_tac `i - cut` >> simp[EL_DROP, EL_TAKE, LENGTH_TAKE]) >>
     fs[FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[]) >>
  `!i. i < LENGTH h ==> ?e. EL i V = (e,fn,FST (EL i h),SND (EL i h))` by
    (rpt strip_tac >> drule_all frame_history_trace_prefix_index >> simp[]) >>
  `p < cut` by
    (CCONTR_TAC >> `cut <= p /\ p < LENGTH h` by decide_tac >>
     qpat_assum `!i. i < LENGTH h ==> _` (qspec_then `p` mp_tac) >>
     impl_tac >- (first_assum ACCEPT_TAC) >>
     disch_then (qx_choose_then `e` assume_tac) >>
     `hit (EL p V)` by
       (qpat_assum `EL p V = _` (fn th => PURE_REWRITE_TAC [th]) >>
        simp[Abbr `hit`]) >>
     metis_tac[]) >>
  simp[] >>
  qx_gen_tac `i` >> strip_tac >> strip_tac >>
  `i < LENGTH h /\ p < LENGTH h` by decide_tac >>
  `MEM root (fn_insts fn) /\ MEM (FST (EL i h)) (fn_insts fn)` by
    (Cases_on `EL i h` >>
     metis_tac[o2PtrProvenanceTheory.frame_history_observation_reachable,
       o1LowerDloadGhostTheory.frame_reachable_active_inst,
       contextActiveInstPropsTheory.active_inst_mem_fn_insts, pairTheory.FST]) >>
  `FST (EL i h) = root` by
    metis_tac[venomInstIdsPropsTheory.fn_inst_ids_distinct_inj, wf_function_def] >>
  Cases_on `EL i h` >> rename1 `EL i h = (observed,pre)` >> fs[] >>
  qpat_x_assum `observed = root` SUBST_ALL_TAC >>
  drule_all le_completed_dalloca_site >> strip_tac >>
  qpat_assum `!r. r < LENGTH h ==> _` (qspec_then `i` mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `e` assume_tac) >>
  `hit (EL i V)` by
    (qpat_assum `EL i V = _` (fn th => PURE_REWRITE_TAC [th]) >>
     simp[Abbr `hit`]) >>
  metis_tac[]
QED

Theorem le_operand_stale:
  ^le_in /\ ^le_S /\ le_configured_context ctx /\ le_load_copy_graph ctx fn graph /\
  le_occ_prefix C fn s0 es inst s /\ le_copy_graph_sound graph es /\
  le_ghost_history fn PG es gs /\ le_ghost_visits vs C stk fn PG es gs /\
  frame_reachable_while F (\G tn fn i t. ~decode_stop G tn fn t)
    vs C stk PG (FST (LAST gs)) (SND (LAST gs)) fn inst s /\
  ~decode_stop (FST (LAST gs)) (SND (LAST gs)) fn s /\
  frame_history vs C stk PG (FST (LAST gs)) (SND (LAST gs)) fn inst s cs
    (le_occ_visits es ++ [(inst,s)]) /\
  le_copy_graph_ghosts graph es gs /\
  MEM (Var x) inst.inst_operands /\ inst.inst_opcode <> PHI /\
  normalize_operand graph [] (Var x) = Var v /\ MEM v (fn_all_vars fn) /\
  es = pre ++ StepOcc bb n k q r :: mid /\
  (EL n bb.bb_instructions).inst_opcode = DALLOCA /\
  EVERY (\e. v NOTIN le_occ_writes e) (StepOcc bb n k q r :: mid) /\
  FLOOKUP (FST (LAST gs)) x = SOME (b,z) /\ z <> 0 /\
  w2n q.vs_initial_fmp <= b /\ w2n q.vs_fmp < b + z ==>
  x IN dse_stale_vars fn PG (le_occ_visits es ++ [(inst,s)])
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!C fn s0 es i s. le_occ_prefix C fn s0 es i s ==>
    (SND (HD (le_occ_visits es ++ [(i,s)]))).vs_current_bb = s0.vs_current_bb` by
    (rpt (pop_assum (K ALL_TAC)) >>
     ho_match_mp_tac le_occ_prefix_ind >> rpt conj_tac >> rpt strip_tac >>
     fs[le_occ_visits_append, le_occ_visits_def]
     >- (drule venomExecProofsTheory.eval_phis_only_updates_vs_vars >>
         disch_then SUBST1_TAC >> simp[]) >>
     Cases_on `le_occ_visits es` >> gvs[]) >>
  drule_then strip_assume_tac frame_history_current_endpoint >>
  qabbrev_tac `h = le_occ_visits es ++ [(inst,s)]` >>
  `?i0 s1. HD h = (i0,s1) /\ s1.vs_current_bb = s0.vs_current_bb` by
    (Cases_on `HD h` >> metis_tac[pairTheory.SND]) >>
  `?a p g tn ht. frame_history vs C a p g tn fn i0 s1 ht [(i0,s1)]` by
    (Cases_on `h` >> gvs[] >> drule o2PtrProvenanceTheory.frame_history_prefix >>
     disch_then (qspecl_then [`s1`,`i0`,`0`] mp_tac) >> simp[]) >>
  `EVERY wf_function C.ctx_functions` by metis_tac[dftContractGasTheory.o1_ctx_shape_wf_functions_at] >>
  `fn_entry_label fn = SOME s0.vs_current_bb` by
    (drule_all frameHistoryCfgTheory.frame_history_current_cfg >>
     simp[frameHistoryCfgTheory.frame_history_cfg_def, frameHistoryCfgTheory.history_visits_def]) >>
  `active_inst fn inst s` by metis_tac[le_occ_prefix_active] >>
  drule_all_then strip_assume_tac le_active_inst_lookup >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME read_bb` >>
  `MEM read_bb fn.fn_blocks /\ MEM inst read_bb.bb_instructions /\ MEM x (fn_all_vars fn)` by
    metis_tac[lookup_block_MEM, EL_MEM, inst_operand_var_in_fn_all_vars] >>
  `def_available_at fn read_bb (SOME inst) x` by
    (irule loadElimReachableSSATheory.le_reachable_ssa_ordinary_available >> simp[] >>
     metis_tac[le_occ_prefix_reachable]) >>
  `pre <> []` by
    metis_tac[le_occ_prefix_step_split, le_occ_prefix_starts_with_phi, NOT_CONS_NIL] >>
  `?ix. LENGTH pre = SUC ix` by (Cases_on `LENGTH pre` >> fs[LENGTH_NIL]) >>
  `EL (SUC ix) es = StepOcc bb n k q r /\ SUC ix < LENGTH es` by
    simp[EL_APPEND_EQN] >>
  `?nxt u. le_occ_prefix C fn s0 (pre ++ [StepOcc bb n k q r]) nxt u` by
    (Cases_on `mid` >- metis_tac[APPEND] >>
     namedCases_on `h'` ["nb nm nk nu next_post", "nb nu np"]
     >- (qpat_assum `le_occ_prefix C fn s0 es inst s`
           (mp_tac o MATCH_MP le_occ_prefix_step_split) >>
         disch_then (qspecl_then [`pre ++ [StepOcc bb n k q r]`, `nb`, `nm`,
           `nk`, `nu`, `next_post`, `t`] mp_tac) >> simp[] >> metis_tac[]) >>
     `le_occ_prefix C fn s0 ((pre ++ [StepOcc bb n k q r]) ++ PhiOcc nb nu np::t) inst s` by
       metis_tac[APPEND_ASSOC, APPEND] >>
     qpat_assum `le_occ_prefix C fn s0 ((_ ++ [_]) ++ _) inst s`
       (mp_tac o MATCH_MP loadElimOccurrenceInversionTheory.le_occ_prefix_phi_inversion) >>
     strip_tac >> gvs[is_terminator_def]) >>
  `op_prov (FST (LAST gs)) (Var v) = SOME (b,z)` by
    (mp_tac (Q.INST [`bb` |-> `read_bb`, `i` |-> `inst`] le_occ_available_copy_normalize_prov) >>
     simp[Abbr `h`, op_prov_def]) >>
  `x IN dse_stale_vars fn PG h <=> v IN dse_stale_vars fn PG h` by
    (mp_tac (Q.INST [`bb` |-> `read_bb`, `i` |-> `inst`] le_occ_available_copy_normalize_stale) >>
     simp[Abbr `h`] >> metis_tac[]) >>
  `EVERY (\e. v NOTIN le_occ_writes e) mid /\
    v NOTIN le_occ_writes (EL (SUC ix) es) /\
    v NOTIN set (EL n bb.bb_instructions).inst_outputs` by
    (qpat_assum `EVERY (\e. v NOTIN le_occ_writes e) (_::_)`
       (mp_tac o SIMP_RULE bool_ss [EVERY_DEF]) >> simp[le_occ_writes_def]) >>
  qpat_x_assum `es = _` SUBST_ALL_TAC >>
  `dse_stale_vars fn PG (le_occ_visits (pre ++ [StepOcc bb n k q r]) ++ [(nxt,u)]) =
     dse_stale_step (FST (EL ix gs))
       (dse_stale_vars fn PG (le_occ_visits pre ++ [(EL n bb.bb_instructions,q)]))
       (EL n bb.bb_instructions) q` by
    (mp_tac (Q.INST [`i` |-> `nxt`, `s` |-> `u`, `u` |-> `q`,
       `v` |-> `r`, `tail` |-> `mid`] le_ghost_stale_step_append) >>
     simp[le_occ_visits_append, le_occ_visits_def, is_terminator_def]) >>
  `(v IN dse_stale_vars fn PG (le_occ_visits (pre ++ [StepOcc bb n k q r]) ++ [(nxt,u)]) ==>
    v IN dse_stale_vars fn PG h)` by
    (mp_tac (Q.INST [`x` |-> `v`, `i` |-> `inst`, `j` |-> `nxt`,
       `pre` |-> `pre ++ [StepOcc bb n k q r]`, `suffix` |-> `mid`]
       le_ghost_stale_unwritten_suffix) >>
     simp[Abbr `h`, Excl "APPEND_ASSOC", GSYM APPEND_ASSOC, APPEND] >> metis_tac[]) >>
  `v IN dse_stale_step (FST (EL ix gs))
    (dse_stale_vars fn PG (le_occ_visits pre ++ [(EL n bb.bb_instructions,q)]))
    (EL n bb.bb_instructions) q` suffices_by metis_tac[] >>
  qpat_assum `op_prov (FST (LAST gs)) (Var v) = _` (assume_tac o SIMP_RULE (srw_ss()) [op_prov_def]) >>
  simp[dse_stale_step_def] >> disj2_tac >>
  metis_tac[le_ghost_history_lookup_suffix, le_ghost_history_lookup_next]
QED

Theorem le_lk_op_dynamic_dalloca_no_new_byte:
  ^le_in /\ ^le_S /\
  frame_history vs C stk PG G tn fn inst s cs (le_occ_visits es ++ [(inst,s)]) /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  mem_read_ops inst = SOME ops /\ ops.iao_ofst = Var x /\
  es = pre ++ StepOcc bb n k q r :: mid /\
  (EL n bb.bb_instructions).inst_opcode = DALLOCA /\
  step_inst k C (EL n bb.bb_instructions) q = OK r /\
  FLOOKUP G x = SOME (b,z) /\ z <> 0 /\
  w2n q.vs_initial_fmp <= b /\
  (w2n q.vs_fmp < b + z ==> x IN dse_stale_vars fn PG (le_occ_visits es ++ [(inst,s)])) /\
  b <= a /\ a + addr_space_word_scale AddrSp_Memory <= b + z /\
  a <= j /\ j < a + addr_space_word_scale AddrSp_Memory ==>
  j NOTIN new_site_bytes q r
Proof
  strip_tac >>
  `r.vs_allocas = q.vs_allocas` by
    (mp_tac (Q.INST [`i` |-> `EL n bb.bb_instructions`, `fuel` |-> `k`,
       `s` |-> `q`, `s'` |-> `r`] lowerDloadOwnershipTheory.ld_step_nonallocation_fields) >>
     simp[]) >>
  `j < b + z` by decide_tac >>
  `x NOTIN dse_stale_vars fn PG (le_occ_visits es ++ [(inst,s)])` by
    (qpat_assum `o2_stale_run_ok C vs` (mp_tac o REWRITE_RULE [o2_stale_run_ok_def]) >>
     disch_then (qspecl_then [`stk`, `PG`, `G`, `tn`, `fn`, `inst`, `s`, `cs`,
       `le_occ_visits es ++ [(inst,s)]`] mp_tac) >>
     simp[dse_stale_access_ok_def] >> metis_tac[]) >>
  `j < w2n q.vs_fmp` by
    (CCONTR_TAC >> `w2n q.vs_fmp < b + z` by decide_tac >> metis_tac[]) >>
  simp[new_site_bytes_def, FLOOKUP_DEF] >> metis_tac[NOT_LESS]
QED

Theorem le_lk_op_setfmp_no_new_bytes:
  o2_setfmp_run_ok C vs /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst q /\
  ~decode_stop G tn fn q /\ inst.inst_opcode = SETFMP /\
  step_inst k C inst q = OK r ==>
  new_site_bytes q r = {}
Proof
  strip_tac >>
  `r.vs_allocas = q.vs_allocas` by
    (mp_tac (Q.INST [`i` |-> `inst`, `fuel` |-> `k`, `s` |-> `q`,
       `s'` |-> `r`] lowerDloadOwnershipTheory.ld_step_nonallocation_fields) >> simp[]) >>
  `w2n r.vs_fmp <= w2n q.vs_fmp` by
    (qpat_assum `o2_setfmp_run_ok C vs` (mp_tac o REWRITE_RULE [o2_setfmp_run_ok_def]) >>
     disch_then (qspecl_then [`stk`, `PG`, `G`, `tn`, `fn`, `inst`, `q`, `k`, `r`] mp_tac) >>
     simp[]) >>
  simp[new_site_bytes_def, FLOOKUP_DEF, EXTENSION] >>
  rpt strip_tac >> gvs[] >> decide_tac
QED

Triviality le_reached_dload_headroom:
  ^le_in /\ ctx_has_dalloca C /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst q ==>
  q.vs_alloca_next + 32 * ctx_dload_count C <= w2n q.vs_initial_fmp
Proof
  strip_tac >>
  `EVERY wf_function C.ctx_functions` by
    metis_tac[dftContractGasTheory.o1_ctx_shape_wf_functions_at] >>
  `frame_reachable F vs C stk PG G tn fn inst q` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  `mem_inv dload_headroom_ok C vs` by
    fs[o2PtrRowTheory.src_inv_of_def] >>
  drule_all (Q.INST [`M` |-> `dload_headroom_ok`]
    frameRawEndpointsTheory.frame_reachable_mem_inv) >>
  simp[lowerDloadDefsTheory.dload_headroom_ok_def, GSYM ctx_has_dalloca_def]
QED

Triviality le_reached_allocas_below_fmp:
  ^le_lo /\ ctx_has_dalloca C /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C stk PG G tn fn inst q ==>
  w2n q.vs_initial_fmp <= w2n q.vs_fmp /\
  (!aid b sz. FLOOKUP q.vs_allocas aid = SOME (b,sz) ==> b + sz <= w2n q.vs_initial_fmp)
Proof
  strip_tac >>
  `allocas_below_fmp q` by
    (qpat_assum `ptr_discipline_of F o2_ptr_ok lo C vs`
       (mp_tac o REWRITE_RULE [taintAgreeReadWindowTheory.ptr_discipline_of_def]) >>
     strip_tac >>
     qpat_assum `!stk PG G tn fn inst s. _`
       (qspecl_then [`stk`, `PG`, `G`, `tn`, `fn`, `inst`, `q`] mp_tac) >> simp[]) >>
  qpat_x_assum `allocas_below_fmp q` (ACCEPT_TAC o REWRITE_RULE [allocas_below_fmp_def])
QED

Theorem le_lk_op_static_new_bytes:
  ^le_in /\ ^le_lo /\ o2_setfmp_run_ok C vs /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst q /\
  ~decode_stop G tn fn q /\ inst.inst_opcode <> INVOKE /\
  step_inst k C inst q = OK r /\ ghost_sites_placed C G q /\
  FLOOKUP G x = SOME (b,z) /\
  (~ctx_has_dalloca C \/ b < w2n q.vs_initial_fmp) /\
  b <= a /\ a + addr_space_word_scale AddrSp_Memory <= b + z /\
  a <= j /\ j < a + addr_space_word_scale AddrSp_Memory ==>
  j NOTIN new_site_bytes q r
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `b + z <= q.vs_alloca_next` by
    (qpat_assum `ghost_sites_placed C G q` (mp_tac o REWRITE_RULE [ghost_sites_placed_def]) >>
     disch_then (qspecl_then [`x`, `b`, `z`] mp_tac) >>
     simp[] >> metis_tac[NOT_LESS_EQUAL]) >>
  `j < q.vs_alloca_next` by decide_tac >>
  Cases_on `inst.inst_opcode = SETFMP`
  >- (`new_site_bytes q r = {}` by metis_tac[le_lk_op_setfmp_no_new_bytes] >>
      simp[]) >>
  Cases_on `inst.inst_opcode <> DALLOCA`
  >- (`step_inst_base inst q = OK r` by
        metis_tac[venomExecSemanticsTheory.step_inst_non_invoke] >>
      `inst.inst_opcode <> DRET` by
        (strip_tac >> qpat_x_assum `step_inst_base inst q = OK r` mp_tac >>
         simp[venomExecSemanticsTheory.step_inst_base_DRET, AllCaseEqs()] >> rpt strip_tac >>
         rename1 `pair_dret_words _ = SOME pairs` >>
         qabbrev_tac `packed = pack_dret_dynamic q.vs_call_entry_fmp pairs q` >>
         PairCases_on `packed` >> gvs[]) >>
      metis_tac[step_inst_base_new_site_bytes_frontier]) >>
  `inst.inst_opcode = DALLOCA` by metis_tac[] >>
  `r.vs_allocas = q.vs_allocas` by
    (mp_tac (Q.INST [`i` |-> `inst`, `fuel` |-> `k`, `s` |-> `q`,
       `s'` |-> `r`] lowerDloadOwnershipTheory.ld_step_nonallocation_fields) >> simp[]) >>
  `frame_reachable F vs C stk PG G tn fn inst q` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  `ctx_has_dalloca C` by
    metis_tac[frameAllocationOwnershipTheory.frame_reachable_dalloca,
              o1LowerDloadGhostTheory.frame_reachable_active_inst] >>
  `j < w2n q.vs_fmp` suffices_by
    (strip_tac >> simp[new_site_bytes_def, FLOOKUP_DEF] >> metis_tac[NOT_LESS]) >>
  `q.vs_alloca_next + 32 * ctx_dload_count C <= w2n q.vs_initial_fmp` by
    metis_tac[le_reached_dload_headroom] >>
  `w2n q.vs_initial_fmp <= w2n q.vs_fmp` by metis_tac[le_reached_allocas_below_fmp] >>
  decide_tac
QED

Triviality le_reached_frontier_floor:
  ^le_lo /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C stk PG G tn fn inst q ==>
  lo <= q.vs_alloca_next
Proof
  strip_tac >>
  `lo <= vs.vs_alloca_next` by fs[taintAgreeReadWindowTheory.ptr_discipline_of_def] >>
  `frame_reachable F vs C stk PG G tn fn inst q` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  drule lowerDloadReachableFloorTheory.ld_frame_reachable_frontier_floor >>
  disch_then (qspec_then `lo` mp_tac) >> simp[]
QED

Triviality le_reached_alloca_next_valid:
  o1_run_state_ok vs /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C stk PG G tn fn inst q ==>
  !aid b sz. FLOOKUP q.vs_allocas aid = SOME (b,sz) ==> b + sz <= q.vs_alloca_next
Proof
  strip_tac >>
  `vs.vs_allocas = FEMPTY` by fs[o1PassContractTheory.o1_run_state_ok_def,
                                 unitTransformDefsTheory.o1_initial_state_ok_def] >>
  `frame_reachable F vs C stk PG G tn fn inst q` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  drule_all o1LowerDloadStackFrontierTheory.ld_frame_reachable_current_alloca_inv >>
  simp[venomMemDefsTheory.alloca_inv_def, venomMemDefsTheory.alloca_next_valid_def] >>
  metis_tac[]
QED

Theorem le_lk_op_new_bytes_from_lo:
  ^le_in /\ ^le_lo /\ o2_setfmp_run_ok C vs /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst q /\
  ~decode_stop G tn fn q /\ inst.inst_opcode <> INVOKE /\
  step_inst k C inst q = OK r /\ j IN new_site_bytes q r ==>
  lo <= j
Proof
  strip_tac >>
  `frame_reachable F vs C stk PG G tn fn inst q` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  `lo <= q.vs_alloca_next` suffices_by
    (strip_tac >>
     Cases_on `inst.inst_opcode = SETFMP`
     >- (`new_site_bytes q r = {}` by metis_tac[le_lk_op_setfmp_no_new_bytes] >>
         gvs[]) >>
     Cases_on `inst.inst_opcode = DALLOCA`
     >- (`ctx_has_dalloca C` by
           metis_tac[frameAllocationOwnershipTheory.frame_reachable_dalloca,
                     o1LowerDloadGhostTheory.frame_reachable_active_inst] >>
         `r.vs_allocas = q.vs_allocas` by
           (mp_tac (Q.INST [`i` |-> `inst`, `fuel` |-> `k`, `s` |-> `q`,
              `s'` |-> `r`] lowerDloadOwnershipTheory.ld_step_nonallocation_fields) >> simp[]) >>
         `q.vs_alloca_next + 32 * ctx_dload_count C <= w2n q.vs_initial_fmp` by
           metis_tac[le_reached_dload_headroom] >>
         `w2n q.vs_initial_fmp <= w2n q.vs_fmp` by metis_tac[le_reached_allocas_below_fmp] >>
         qpat_x_assum `j IN new_site_bytes q r` mp_tac >>
         simp[new_site_bytes_def, FLOOKUP_DEF] >>
         strip_tac >> gvs[] >> decide_tac) >>
     `step_inst_base inst q = OK r` by
       metis_tac[venomExecSemanticsTheory.step_inst_non_invoke] >>
     `inst.inst_opcode <> DRET` by
       (strip_tac >> qpat_x_assum `step_inst_base inst q = OK r` mp_tac >>
        simp[venomExecSemanticsTheory.step_inst_base_DRET, AllCaseEqs()] >> rpt strip_tac >>
        rename1 `pair_dret_words _ = SOME pairs` >>
        qabbrev_tac `packed = pack_dret_dynamic q.vs_call_entry_fmp pairs q` >>
        PairCases_on `packed` >> gvs[]) >>
     metis_tac[step_inst_base_new_site_bytes_frontier, LESS_LESS_EQ_TRANS, NOT_LESS]) >>
  metis_tac[le_reached_frontier_floor]
QED

Theorem le_lk_op_unwritten_record_before_step:
  h = pre ++ StepOcc bb n k q r :: suffix /\ pre <> [] /\
  le_occ_prefix C fn s0 h inst s /\ le_ghost_history fn PG h gs /\
  EVERY (\e. x NOTIN le_occ_writes e) (StepOcc bb n k q r :: suffix) ==>
  FLOOKUP (FST (EL (PRE (LENGTH pre)) gs)) x =
  FLOOKUP (FST (LAST gs)) x
Proof
  strip_tac >>
  `?ix. LENGTH pre = SUC ix` by (Cases_on `LENGTH pre` >> fs[LENGTH_NIL]) >>
  `EL (SUC ix) h = StepOcc bb n k q r /\ SUC ix < LENGTH h` by simp[EL_APPEND_EQN] >>
  `x NOTIN le_occ_writes (EL (SUC ix) h) /\
   EVERY (\e. x NOTIN le_occ_writes e) suffix` by fs[] >>
  `FLOOKUP (FST (EL (SUC ix) gs)) x = FLOOKUP (FST (EL ix gs)) x` by
    metis_tac[le_ghost_history_lookup_next] >>
  `FLOOKUP (FST (LAST gs)) x = FLOOKUP (FST (EL (LENGTH pre) gs)) x` by
    metis_tac[le_ghost_history_lookup_suffix] >>
  fs[]
QED

Theorem le_lk_op_alloca_new_bytes_below_initial:
  ^le_in /\ ^le_lo /\ ctx_has_dalloca C /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst q /\
  ~decode_stop G tn fn q /\ active_inst fn inst q /\
  inst.inst_opcode = ALLOCA /\ step_inst k C inst q = OK r /\
  active_inst fn nxt (r with vs_inst_idx := SUC q.vs_inst_idx) /\
  j IN new_site_bytes q r ==>
  j < w2n q.vs_initial_fmp
Proof
  strip_tac >>
  `~is_terminator inst.inst_opcode` by
    (strip_tac >> drule venomInstTheory.terminator_opcode_cases >> fs[]) >>
  `inst.inst_opcode <> INVOKE` by fs[] >>
  `step_inst_base inst q = OK r` by metis_tac[venomExecSemanticsTheory.step_inst_non_invoke] >>
  `r.vs_fmp = q.vs_fmp` by
    (drule taintAgreeTheory.step_inst_base_OK_fmp_frame >> fs[]) >>
  `r.vs_initial_fmp = q.vs_initial_fmp` by
    metis_tac[ctxLookupAgreeHelpersTheory.step_inst_base_initial_fmp] >>
  `frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C stk PG
      (step_prov PG G inst r) (mode_step_taint F inst q r tn) fn nxt
      (r with vs_inst_idx := SUC q.vs_inst_idx)` by
    (irule frame_reachable_while_next >> simp[] >> metis_tac[]) >>
  `!aid b sz. FLOOKUP r.vs_allocas aid = SOME (b,sz) ==> b + sz <= w2n r.vs_initial_fmp` by
    (mp_tac (Q.INST [`q` |-> `r with vs_inst_idx := SUC q.vs_inst_idx`,
       `inst` |-> `nxt`, `G` |-> `step_prov PG G inst r`,
       `tn` |-> `mode_step_taint F inst q r tn`] le_reached_allocas_below_fmp) >>
     simp[] >> metis_tac[]) >>
  qpat_x_assum `j IN new_site_bytes q r` mp_tac >>
  simp[new_site_bytes_def] >> metis_tac[LESS_LESS_EQ_TRANS]
QED

Theorem le_fixed_unattributed_operand_no_provenance:
  ml_is_fixed (operand_to_memloc dfg bp space addr) /\
  (operand_to_memloc dfg bp space addr).ml_alloca = NONE ==>
  op_prov G addr = NONE
Proof
  Cases_on `addr` >> simp[op_prov_def, operand_to_memloc_def] >>
  rename1 `FLOOKUP G v = NONE` >>
  namedCases_on `bp_ptr_from_op bp (Var v)` ["", "segment_ptr"] >>
  simp[basePtrDefsTheory.bp_segment_from_ops_def, memLocDefsTheory.ml_is_fixed_def] >>
  Cases_on `segment_ptr` >> Cases_on `bp_may_include_untracked_root dfg bp [] v` >>
  simp[basePtrDefsTheory.bp_segment_from_ops_def, memLocDefsTheory.ml_is_fixed_def]
QED

Theorem le_occ_keeps_memory_byte:
  le_occ_valid C fn (StepOcc bb n k q r) /\
  le_occ_keeps AddrSp_Memory a (StepOcc bb n k q r) /\
  taint_var_bounded tn.t_var /\
  a <= j /\ j < a + addr_space_word_scale AddrSp_Memory ==>
  (EL n bb.bb_instructions).inst_opcode <> INVOKE /\
  j NOTIN range_bytes (step_writes (EL n bb.bb_instructions) q r) /\
  j NOTIN written_taint tn (EL n bb.bb_instructions) q
Proof
  strip_tac >> qabbrev_tac `inst = EL n bb.bb_instructions` >>
  `step_inst k C inst q = OK r` by fs[le_occ_valid_def, Abbr `inst`] >>
  qpat_x_assum `le_occ_keeps _ _ _` mp_tac >>
  simp[loadElimOccurrenceReadTheory.le_occ_keeps_def,
       venomEffectsTheory.effect_of_addr_space_def, GSYM (ASSUME ``inst = EL n bb.bb_instructions``)] >>
  strip_tac >>
  `inst.inst_opcode <> INVOKE` by
    (strip_tac >> fs[venomEffectsTheory.write_effects_def, venomEffectsTheory.all_effects_def]) >>
  simp[] >>
  `j NOTIN range_bytes (source_memory_write_ranges inst q)` by
    (CCONTR_TAC >> gvs[range_bytes_def] >>
     `source_memory_write_ranges inst q <> []` by (strip_tac >> fs[]) >>
     drule contextCodegenRelPropsTheory.source_memory_write_ranges_opcode_coverage >> strip_tac >>
     `Eff_MEMORY IN write_effects inst.inst_opcode` by
       fs[venomEffectsTheory.write_effects_def, venomEffectsTheory.all_effects_def] >>
     `regions_disjoint (off,len) (a,addr_space_word_scale AddrSp_Memory)` by
       fs[loadElimOccurrenceReadTheory.le_space_write_ranges_def] >>
     fs[venomMemDefsTheory.regions_disjoint_def] >> decide_tac) >>
  conj_tac >- metis_tac[step_writes_source_subset, SUBSET_DEF] >>
  `step_inst_base inst q = OK r` by metis_tac[venomExecSemanticsTheory.step_inst_non_invoke] >>
  `!op b. MEM op inst.inst_operands /\ b IN op_taint tn op ==> b < 32` by
    (rpt strip_tac >> drule taint_var_bounded_operand >> simp[SUBSET_DEF] >> metis_tac[]) >>
  metis_tac[taintAgreeTheory.written_taint_source_subset, SUBSET_DEF]
QED

Definition le_word_kept_def:
  le_word_kept space a occs <=>
    space = AddrSp_Memory ==>
    !bb n k u v j.
      MEM (StepOcc bb n k u v) occs /\ a <= j /\ j < a + addr_space_word_scale space ==>
      j NOTIN new_site_bytes u v
End

Theorem o2_frame_mstore_value_no_provenance:
  frame_reachable F vs C stk PG G tn fn inst s /\
  EVERY (o2_ptr_ok P) C.ctx_functions /\
  inst.inst_opcode = MSTORE /\ inst.inst_operands = [a; v] ==>
  op_prov G v = NONE
Proof
  strip_tac >>
  drule o2PtrProvenanceTheory.o2_frame_reachable_prov_support >>
  disch_then (qspec_then `P` mp_tac) >> simp[] >> strip_tac >>
  irule lowerDloadPtrSupportTheory.op_prov_outside_support >>
  qexists_tac `fn_pv P fn` >> simp[] >>
  qx_gen_tac `x` >> strip_tac >>
  `MEM inst (fn_insts fn)` by
    metis_tac[o1LowerDloadGhostTheory.frame_reachable_active_inst,
              contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  `o2_ptr_ok P fn` by fs[EVERY_MEM] >>
  `ptr_use_o2_ok P (fn_pv P fn) inst` by
    (fs[o2PtrRowTheory.o2_ptr_ok_def] >>
     qpat_x_assum `!j. MEM j (fn_insts fn) ==> j.inst_opcode <> BUMP /\ _`
       (qspec_then `inst` mp_tac) >> simp[]) >>
  `x IN fn_pv P fn ==> ptr_addr_only x inst` by
    fs[o2PtrRowTheory.ptr_use_o2_ok_def,
       pointerConfinedDefsTheory.is_pointer_preserving_op_def] >>
  pop_assum mp_tac >>
  simp[ptrStaticDisciplineTheory.ptr_addr_only_def,
       memLocDefsTheory.mem_write_ops_def, memLocDefsTheory.mem_read_ops_def] >>
  Cases_on `a = Var x` >> simp[]
QED

Theorem le_frame_key_store_value_no_provenance:
  frame_reachable F vs C stk PG G tn fn inst s /\
  EVERY (o2_ptr_ok P) C.ctx_functions /\
  MEM inst.inst_opcode [SSTORE; TSTORE] /\ inst.inst_operands = [a; v] ==>
  op_prov G v = NONE
Proof
  strip_tac >>
  drule o2PtrProvenanceTheory.o2_frame_reachable_prov_support >>
  disch_then (qspec_then `P` mp_tac) >> simp[] >> strip_tac >>
  irule lowerDloadPtrSupportTheory.op_prov_outside_support >>
  qexists_tac `fn_pv P fn` >> simp[] >>
  qx_gen_tac `x` >> strip_tac >>
  `MEM inst (fn_insts fn)` by
    metis_tac[o1LowerDloadGhostTheory.frame_reachable_active_inst,
              contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  `o2_ptr_ok P fn` by fs[EVERY_MEM] >>
  `ptr_use_o2_ok P (fn_pv P fn) inst` by
    (fs[o2PtrRowTheory.o2_ptr_ok_def] >>
     qpat_x_assum `!j. MEM j (fn_insts fn) ==> j.inst_opcode <> BUMP /\ _`
       (qspec_then `inst` mp_tac) >> simp[]) >>
  `x IN fn_pv P fn ==> ptr_addr_only x inst` by
    fs[o2PtrRowTheory.ptr_use_o2_ok_def,
       pointerConfinedDefsTheory.is_pointer_preserving_op_def] >>
  pop_assum mp_tac >>
  Cases_on `inst.inst_opcode = SSTORE` >>
  fs[ptrStaticDisciplineTheory.ptr_addr_only_def,
     memLocDefsTheory.mem_write_ops_def, memLocDefsTheory.mem_read_ops_def]
QED

Theorem mem_word_taint_full_overwrite:
  (!k. k < 32 ==> off + k IN range_bytes (step_writes inst s s')) ==>
  mem_word_taint (mem_taint tn inst s s') off =
    {k | k < 32 /\ off + k IN written_taint tn inst s}
Proof
  strip_tac >>
  simp[mem_word_taint_def, mem_taint_def, EXTENSION] >>
  metis_tac[]
QED

Theorem le_ghost_history_word_kept:
  es = (pre ++ mid) ++ tail /\ pre <> [] /\
  le_occ_prefix C fn s0 (pre ++ mid) i s /\
  le_ghost_history fn PG es gs /\
  EVERY (le_occ_keeps AddrSp_Memory a) mid /\
  le_word_kept AddrSp_Memory a mid ==>
  mem_word_taint (SND (EL (PRE (LENGTH pre)) gs)).t_mem a =
  mem_word_taint (SND (EL (PRE (LENGTH (pre ++ mid))) gs)).t_mem a
Proof
  strip_tac >> qpat_x_assum `es = _` SUBST_ALL_TAC >>
  `?ix. LENGTH pre = SUC ix` by (Cases_on `LENGTH pre` >> fs[LENGTH_NIL]) >>
  `LENGTH gs = LENGTH ((pre ++ mid) ++ tail)` by fs[le_ghost_history_def] >>
  `!d. d < LENGTH mid ==>
    mem_word_taint (SND (EL (SUC (ix + d)) gs)).t_mem a =
    mem_word_taint (SND (EL (ix + d) gs)).t_mem a` by
    (rpt strip_tac >>
     `SUC (ix + d) < LENGTH ((pre ++ mid) ++ tail)` by (simp[] >> decide_tac) >>
     `EL (SUC (ix + d)) ((pre ++ mid) ++ tail) = EL d mid` by
       (`SUC (ix + d) = LENGTH pre + d` by decide_tac >> simp[EL_APPEND_EQN]) >>
     `MEM (EL d mid) mid` by simp[EL_MEM] >>
     `le_occ_valid C fn (EL d mid) /\ le_occ_keeps AddrSp_Memory a (EL d mid)` by
       metis_tac[le_occ_prefix_member, MEM_APPEND, EVERY_MEM] >>
     `taint_var_bounded (SND (EL (ix + d) gs)).t_var` by
       (qpat_assum `le_ghost_history _ _ _ _`
          (mp_tac o cj 3 o REWRITE_RULE [le_ghost_history_def]) >>
        simp[EVERY_EL] >> metis_tac[DECIDE ``SUC k < m ==> k < m:num``]) >>
     namedCases_on `EL d mid` ["bb n k q r", "bb q r"]
     >- (`!byte. a <= byte /\ byte < a + addr_space_word_scale AddrSp_Memory ==>
            (EL n bb.bb_instructions).inst_opcode <> INVOKE /\
            byte NOTIN range_bytes (step_writes (EL n bb.bb_instructions) q r) /\
            byte NOTIN written_taint (SND (EL (ix + d) gs)) (EL n bb.bb_instructions) q` by
           metis_tac[le_occ_keeps_memory_byte] >>
         `(EL n bb.bb_instructions).inst_opcode <> INVOKE` by
           (first_x_assum (qspec_then `a` mp_tac) >> simp[venomEffectsTheory.addr_space_word_scale_def]) >>
         `EL (SUC (ix + d)) gs = le_ghost_step fn PG (EL (ix + d) gs) (StepOcc bb n k q r)` by
           metis_tac[le_ghost_history_ordinary_step] >>
         Cases_on `EL (ix + d) gs` >>
         Cases_on `is_terminator (EL n bb.bb_instructions).inst_opcode` >>
         simp[le_ghost_step_def, step_taint_def, mem_word_taint_def, EXTENSION] >>
         qx_gen_tac `off` >> Cases_on `off < 32` >> simp[] >>
         `a <= a + off /\ a + off < a + addr_space_word_scale AddrSp_Memory` by
           simp[venomEffectsTheory.addr_space_word_scale_def] >>
         `a + off NOTIN new_site_bytes q r` by
           (qpat_assum `le_word_kept _ _ _` (mp_tac o REWRITE_RULE [le_word_kept_def]) >>
            disch_then (qspecl_then [`bb`, `n`, `k`, `q`, `r`, `a + off`] mp_tac) >> simp[]) >>
         qpat_x_assum `!byte. a <= byte /\ _ ==> _` (qspec_then `a + off` mp_tac) >>
         simp[] >> strip_tac >>
         metis_tac[taintAgreeTheory.mem_taint_frame_exact]) >>
     qpat_assum `le_ghost_history _ _ _ _`
       (mp_tac o cj 5 o REWRITE_RULE [le_ghost_history_def]) >>
     disch_then (qspec_then `ix + d` mp_tac) >>
     simp[] >> disch_then SUBST1_TAC >>
     Cases_on `EL (d + ix) gs` >> simp[le_ghost_step_def, entry_taint_vars_def] >>
     BasicProvers.TOP_CASE_TAC >> simp[]) >>
  `!d. d <= LENGTH mid ==>
     mem_word_taint (SND (EL (ix + d) gs)).t_mem a = mem_word_taint (SND (EL ix gs)).t_mem a` by
    (Induct >> simp[] >> strip_tac >> metis_tac[ADD_SUC, DECIDE ``SUC d <= m ==> d <= m /\ d < m:num``]) >>
  qpat_x_assum `!d. d <= LENGTH mid ==> _` (qspec_then `LENGTH mid` mp_tac) >>
  simp[ADD_CLAUSES] >> metis_tac[ADD_COMM]
QED

Theorem le_ghost_history_key_taint_kept:
  MEM space [AddrSp_Storage; AddrSp_Transient] /\ a < dimword (:256) /\
  es = (pre ++ mid) ++ tail /\ pre <> [] /\
  le_occ_prefix C fn s0 es i s /\
  le_ghost_history fn PG es gs /\ EVERY (le_occ_keeps space a) mid ==>
  le_space_taint space (SND (EL (PRE (LENGTH pre)) gs)) a =
  le_space_taint space (SND (EL (PRE (LENGTH (pre ++ mid))) gs)) a
Proof
  strip_tac >> qpat_x_assum `es = _` SUBST_ALL_TAC >>
  `?ix. LENGTH pre = SUC ix` by (Cases_on `LENGTH pre` >> fs[LENGTH_NIL]) >>
  `!d. d < LENGTH mid ==>
    le_space_taint space (SND (EL (SUC (ix + d)) gs)) a =
    le_space_taint space (SND (EL (ix + d) gs)) a` by
    (rpt strip_tac >>
     `SUC (ix + d) < LENGTH ((pre ++ mid) ++ tail)` by (simp[] >> decide_tac) >>
     `EL (SUC (ix + d)) ((pre ++ mid) ++ tail) = EL d mid` by
       (`SUC (ix + d) = LENGTH pre + d` by decide_tac >> simp[EL_APPEND_EQN]) >>
     `le_occ_keeps space a (EL d mid)` by fs[EVERY_EL] >>
     namedCases_on `EL d mid` ["bb n k q r", "bb q r"]
     >- (qabbrev_tac `inst = EL n bb.bb_instructions` >>
         qabbrev_tac `sto = if space = AddrSp_Storage then SSTORE else TSTORE` >>
         qabbrev_tac `eff = if space = AddrSp_Storage then Eff_STORAGE else Eff_TRANSIENT` >>
         `effect_of_addr_space space = SOME eff /\ addr_space_word_scale space = 1` by
           fs[Abbr `eff`, venomEffectsTheory.effect_of_addr_space_def, venomEffectsTheory.addr_space_word_scale_def] >>
         `eff IN write_effects inst.inst_opcode ==>
            inst.inst_opcode <> INVOKE /\
            !off len. MEM (off,len) (le_space_write_ranges space inst q) ==>
              regions_disjoint (off,len) (a,1)` by fs[loadElimOccurrenceReadTheory.le_occ_keeps_def, Abbr `inst`] >>
         `inst.inst_opcode <> INVOKE` by
           (strip_tac >> gvs[Abbr `eff`, venomEffectsTheory.write_effects_def, venomEffectsTheory.all_effects_def]) >>
         `~MEM inst.inst_opcode [CALL; DELEGATECALL; CREATE; CREATE2]` by
           (strip_tac >> gvs[Abbr `eff`, venomEffectsTheory.write_effects_def, venomEffectsTheory.all_effects_def] >>
            qpat_x_assum `!off len. MEM _ _ ==> _`
              (qspecl_then [`0`, `dimword (:256)`] mp_tac) >>
             gvs[Abbr `sto`, loadElimOccurrenceReadTheory.le_space_write_ranges_def,
                 venomMemDefsTheory.regions_disjoint_def] >> decide_tac) >>
         `EL (SUC (ix + d)) gs = le_ghost_step fn PG (EL (ix + d) gs) (StepOcc bb n k q r)` by
           metis_tac[le_ghost_history_ordinary_step, markerTheory.Abbrev_def] >>
         `inst.inst_opcode = sto ==>
            !w. eval_operand (HD inst.inst_operands) q = SOME w ==> n2w a <> w` by
           (rpt strip_tac >>
            `regions_disjoint (w2n w,1) (a,1)` by
              (gvs[Abbr `sto`, Abbr `eff`, venomEffectsTheory.write_effects_def,
                   loadElimOccurrenceReadTheory.le_space_write_ranges_def] >> metis_tac[]) >>
            gvs[venomMemDefsTheory.regions_disjoint_def, wordsTheory.w2n_n2w, LESS_MOD] >> decide_tac) >>
         Cases_on `EL (ix + d) gs` >>
         simp[le_ghost_step_def, GSYM (REWRITE_RULE [markerTheory.Abbrev_def]
           (ASSUME ``Abbrev (inst = EL n bb.bb_instructions)``))] >>
         Cases_on `is_terminator inst.inst_opcode` >> simp[] >>
         Cases_on `inst.inst_opcode = sto` >>
         gvs[le_space_taint_def, step_taint_def, adopt_reset_def, Excl "adopt_guard_def", Abbr `sto`] >>
         simp[store_taint_def] >>
         namedCases_on `inst.inst_operands` ["", "addr operands"] >> simp[] >>
         namedCases_on `operands` ["", "value rest"] >> simp[] >> Cases_on `rest` >> simp[] >>
         Cases_on `eval_operand addr q` >> gvs[maskedStateAlgebraTheory.key_taint_update]) >>
     qpat_assum `le_ghost_history _ _ _ _`
       (mp_tac o cj 5 o REWRITE_RULE [le_ghost_history_def]) >>
     disch_then (qspec_then `ix + d` mp_tac) >>
     simp[] >> disch_then SUBST1_TAC >>
     Cases_on `EL (d + ix) gs` >> simp[le_ghost_step_def, entry_taint_vars_def] >>
     BasicProvers.TOP_CASE_TAC >> simp[le_space_taint_def]) >>
  `!d. d <= LENGTH mid ==>
     le_space_taint space (SND (EL (ix + d) gs)) a = le_space_taint space (SND (EL ix gs)) a` by
    (Induct >> simp[] >> strip_tac >> metis_tac[ADD_SUC, DECIDE ``SUC d <= m ==> d <= m /\ d < m:num``]) >>
  qpat_x_assum `!d. d <= LENGTH mid ==> _` (qspec_then `LENGTH mid` mp_tac) >>
  simp[ADD_CLAUSES] >> metis_tac[ADD_COMM]
QED

Theorem le_lk_loc_static_new_bytes:
  ^le_in /\ ^le_lo /\ o2_setfmp_run_ok C vs /\
  le_occ_prefix C fn s0 (pre ++ g :: mid) inst s /\
  le_ghost_visits vs C stk fn PG (pre ++ g :: mid) gs /\
  FLOOKUP (le_occ_after g).vs_allocas aid = SOME (b,z) /\
  b <= a /\ a + addr_space_word_scale AddrSp_Memory <= b + z /\
  EVERY (le_occ_keeps AddrSp_Memory a) mid ==>
  !bb n k q r j.
    MEM (StepOcc bb n k q r) mid /\
    a <= j /\ j < a + addr_space_word_scale AddrSp_Memory ==>
    j NOTIN new_site_bytes q r
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `?past tail. mid = past ++ StepOcc bb n k q r :: tail` by metis_tac[MEM_SPLIT] >>
  `pre ++ g :: mid = (pre ++ g :: past) ++ StepOcc bb n k q r :: tail` by simp[] >>
  `le_occ_prefix C fn s0 (pre ++ g :: past) (EL n bb.bb_instructions) q` by
    metis_tac[le_occ_prefix_step_split] >>
  `le_occ_chain (le_occ_after g) past q` by
    (drule le_occ_prefix_chain >> simp[le_occ_chain_append, le_occ_chain_def] >> metis_tac[]) >>
  `EVERY (le_occ_valid C fn) past` by
    (qpat_assum `le_occ_prefix C fn s0 (pre ++ g :: past) _ q`
       (mp_tac o MATCH_MP (SPEC_ALL le_occ_prefix_valid)) >> simp[]) >>
  `FLOOKUP q.vs_allocas aid = SOME (b,z)` by
    metis_tac[loadElimStaticRootedTheory.le_occ_chain_static_site_preserved] >>
  `?ix. LENGTH (pre ++ g :: past) = SUC ix` by
    (qexists_tac `LENGTH pre + LENGTH past` >> simp[ADD_CLAUSES]) >>
  `SUC ix < LENGTH (pre ++ g :: mid) /\
   EL (SUC ix) (pre ++ g :: mid) = StepOcc bb n k q r` by
    (qpat_assum `pre ++ g :: mid = _` SUBST1_TAC >>
     qpat_assum `LENGTH (pre ++ g :: past) = SUC ix` (fn th => REWRITE_TAC [GSYM th]) >>
     simp[EL_APPEND_EQN]) >>
  `?G tn. frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
       vs C stk PG G tn fn (EL n bb.bb_instructions) q /\ ~decode_stop G tn fn q` by
    (qpat_assum `le_ghost_visits _ _ _ _ _ _ _` (mp_tac o REWRITE_RULE [le_ghost_visits_def]) >>
     disch_then (qspecl_then [`ix`, `bb`, `n`, `k`, `q`, `r`] mp_tac) >>
     simp[] >> metis_tac[]) >>
  qabbrev_tac `i = EL n bb.bb_instructions` >>
  `frame_reachable F vs C stk PG G tn fn i q` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  `taint_var_bounded tn.t_var` by metis_tac[frame_reachable_taint_var_bounded] >>
  `le_occ_valid C fn (StepOcc bb n k q r) /\ le_occ_keeps AddrSp_Memory a (StepOcc bb n k q r)` by
    metis_tac[le_occ_prefix_member, EVERY_MEM, MEM_APPEND] >>
  `step_inst k C i q = OK r` by fs[le_occ_valid_def, Abbr `i`] >>
  `i.inst_opcode <> INVOKE` by metis_tac[le_occ_keeps_memory_byte, Abbr `i`] >>
  `j < b + z` by decide_tac >>
  Cases_on `i.inst_opcode = SETFMP`
  >- (`new_site_bytes q r = {}` by metis_tac[le_lk_op_setfmp_no_new_bytes] >> simp[]) >>
  Cases_on `i.inst_opcode = DALLOCA`
  >- (`r.vs_allocas = q.vs_allocas` by
        (mp_tac (Q.INST [`i` |-> `i`, `fuel` |-> `k`, `s` |-> `q`, `s'` |-> `r`]
          lowerDloadOwnershipTheory.ld_step_nonallocation_fields) >> simp[]) >>
      `ctx_has_dalloca C` by
        metis_tac[frameAllocationOwnershipTheory.frame_reachable_dalloca,
                  o1LowerDloadGhostTheory.frame_reachable_active_inst] >>
      drule_all le_reached_allocas_below_fmp >> strip_tac >>
      `b + z <= w2n q.vs_initial_fmp` by metis_tac[] >>
      `j < w2n q.vs_fmp` by decide_tac >>
      simp[new_site_bytes_def, FLOOKUP_DEF] >> metis_tac[NOT_LESS]) >>
  `step_inst_base i q = OK r` by metis_tac[venomExecSemanticsTheory.step_inst_non_invoke] >>
  `i.inst_opcode <> DRET` by
    (strip_tac >> qpat_x_assum `step_inst_base i q = OK r` mp_tac >>
     simp[venomExecSemanticsTheory.step_inst_base_DRET, AllCaseEqs()] >> rpt strip_tac >>
     rename1 `pair_dret_words _ = SOME pairs` >>
     qabbrev_tac `packed = pack_dret_dynamic q.vs_call_entry_fmp pairs q` >>
     PairCases_on `packed` >> gvs[]) >>
  `b + z <= q.vs_alloca_next` by metis_tac[le_reached_alloca_next_valid] >>
  `j < q.vs_alloca_next` by decide_tac >>
  metis_tac[step_inst_base_new_site_bytes_frontier]
QED

val le_tab = ``\ctx fn s key. FLOOKUP (unwrap_load_lattice
  (df_at NONE (load_analyze ctx fn) s.vs_current_bb s.vs_inst_idx)) key``;

Theorem le_copy_graph_ghosts_prefix:
  le_copy_graph_ghosts graph es hs /\ es = h ++ rest ==>
  le_copy_graph_ghosts graph h (TAKE (LENGTH h) hs)
Proof
  rw[le_copy_graph_ghosts_def] >>
  qpat_x_assum `!n bb m k u v x op. _`
    (qspecl_then [`n`,`bb`,`m`,`k`,`u`,`v`,`x`,`op`] mp_tac) >>
  `n < LENGTH h /\ SUC n < LENGTH (h ++ rest)` by (simp[] >> decide_tac) >>
  simp[EL_TAKE,EL_APPEND1]
QED

val le_ghost_load_demand = ``
  \ex C original fn s0 ctx es gs h u key.
    le_trace_key_demand ex C original s0 ctx (LENGTH (le_occ_visits h)) key /\
    (ctx.lctx_addr_space = AddrSp_Memory ==>
      ?b k visit_fuel t' suffix inst addr v live graph rename ops.
        es = h ++ StepOcc b k visit_fuel u t' :: suffix /\
        inst = EL k b.bb_instructions /\ le_occ_prefix C fn s0 h inst u /\
        ~in_revert_forward fn u /\
        ~decode_read_at fn inst u /\
        inst.inst_opcode = ctx.lctx_config.lc_load /\ inst.inst_operands = [addr] /\
        inst.inst_outputs = [v] /\ step_inst visit_fuel C inst u = OK t' /\
        le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph h /\
        le_copy_graph_ghosts graph h (TAKE (LENGTH h) gs) /\
        le_phi_sink_graph graph live
          (set (fn_all_vars original) UNION set (fn_all_vars fn)) rename /\
        INJ rename (set (fn_all_vars original) UNION set (fn_all_vars fn)) UNIV /\
        (!x. bp_get_ptrs ctx.lctx_bp x <> [] ==>
          dfg_get_def live x = dfg_get_def (dfg_build_function fn) x) /\
        le_memory_copy_sources fn ctx.lctx_bp graph /\
        (^le_tab ctx fn u key) = SOME ops /\
        key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
          (normalize_operand live []) inst /\
        (!pre gb gn gk gu gv mid gen w.
          h = pre ++ StepOcc gb gn gk gu gv :: mid /\
          le_transfer_generates ctx (EL gn gb.bb_instructions) key gen /\
          EVERY (le_retained_key_occ ctx fn key (\_. T)) mid /\
          eval_operand (HD (EL gn gb.bb_instructions).inst_operands) gu = SOME w ==>
          eval_operand addr u = SOME w))``;

Theorem le_reached_off_decode_prefix:
  frame_reachable F vs C stk PG G tn fn i s /\
  ~in_decode_abort_prefix fn s ==>
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn i s /\ ~decode_stop G tn fn s
Proof
  strip_tac >> conj_tac
  >- (drule decodeStopReachTheory.frame_reachable_until_decode >> strip_tac >> simp[] >>
      `decode_abort_prefix_at bb s` by
        metis_tac[decodeAbortDefsTheory.pure_decode_take_prefix,
                  decodeAbortDefsTheory.pure_decode_run_abort_prefix_at] >>
      metis_tac[decodeAbortDefsTheory.in_decode_abort_prefix_def]) >>
  simp[decode_stop_def]
QED

Theorem le_occ_decode_abort_prefix_persists:
  le_occ_prefix C fn s0 es i s /\
  MEM (StepOcc bb m k u v) es /\ in_decode_abort_prefix fn u ==>
  in_decode_abort_prefix fn s
Proof
  qsuff_tac `!C fn s0 es i s. le_occ_prefix C fn s0 es i s ==>
    !bb m k u v. MEM (StepOcc bb m k u v) es /\ in_decode_abort_prefix fn u ==>
      in_decode_abort_prefix fn s`
  >- metis_tac[] >>
  ho_match_mp_tac le_occ_prefix_ind >> simp[MEM_APPEND] >>
  rpt strip_tac >> gvs[] >>
  rename1 `step_inst fuel C (EL pre_state.vs_inst_idx step_bb.bb_instructions)
            pre_state = OK post_state` >>
  qabbrev_tac `step_i = EL pre_state.vs_inst_idx step_bb.bb_instructions` >>
  `in_decode_abort_prefix fn pre_state` by metis_tac[] >>
  qpat_x_assum `in_decode_abort_prefix fn pre_state`
    (strip_assume_tac o REWRITE_RULE [decodeAbortDefsTheory.in_decode_abort_prefix_def]) >>
  `decode_abort_prefix_at step_bb pre_state` by metis_tac[optionTheory.SOME_11] >>
  `get_instruction step_bb pre_state.vs_inst_idx = SOME step_i` by
    simp[get_instruction_def, Abbr `step_i`] >>
  drule_all_then strip_assume_tac decodeStopReachTheory.decode_abort_prefix_step >>
  qpat_x_assum `!fuel ctx t. step_inst fuel ctx step_i pre_state = OK t ==> _`
    (qspecl_then [`fuel`,`C`,`post_state`] mp_tac) >>
  simp[decodeAbortDefsTheory.in_decode_abort_prefix_def] >> metis_tac[optionTheory.SOME_11]
QED

Theorem le_history_only_visits_guarded:
  le_occ_prefix C fn s0 es i s /\
  le_history_only_visits vs C stk fn PG es gs /\
  ~in_decode_abort_prefix fn s ==>
  le_ghost_visits vs C stk fn PG es gs
Proof
  strip_tac >> PURE_REWRITE_TAC [le_ghost_visits_def] >> rpt gen_tac >> strip_tac >>
  qpat_assum `le_history_only_visits _ _ _ _ _ _ _`
    (qspecl_then [`n`,`bb`,`m`,`k`,`u`,`v`] mp_tac o
     REWRITE_RULE [le_history_only_visits_def]) >>
  impl_tac >- simp[] >> strip_tac >>
  `~in_decode_abort_prefix fn u` by metis_tac[EL_MEM, le_occ_decode_abort_prefix_persists] >>
  drule_then assume_tac frame_history_erasure >>
  drule_all_then strip_assume_tac le_reached_off_decode_prefix >>
  asm_rewrite_tac[] >> qexists_tac `cs` >> asm_rewrite_tac[]
QED

Theorem le_first_memory_round_ghost_history:
  ^le_in /\ ^le_S /\ fn_entry_state fn s0 /\
  enters_block fn s0 entry /\
  frame_reachable F vs C stk PG G0 tn0 fn i0 entry /\
  le_occ_prefix C fn s0 es i s ==>
  ?gs. le_ghost_history fn PG es gs /\ le_history_only_visits vs C stk fn PG es gs
Proof
  strip_tac >>
  `!t. enters_block fn s0 t ==> t = s0` by
    (fs[fn_entry_state_def] >>
     `s0 with <|vs_prev_bb := NONE; vs_current_bb := s0.vs_current_bb;
                vs_inst_idx := 0|> = s0` by simp[venom_state_component_equality] >>
     metis_tac[o1LowerDloadSourceEntryTheory.dload_no_phi_entry]) >>
  `entry = s0` by metis_tac[] >>
  qpat_x_assum `entry = s0` SUBST_ALL_TAC >>
  `?cs. frame_history vs C stk PG G0 tn0 fn i0 s0 cs [(i0,s0)]` by
    (`s0.vs_inst_idx = 0 /\ s0.vs_prev_bb = NONE` by fs[fn_entry_state_def] >>
     drule_then (qx_choosel_then [`cs`,`h`] assume_tac) frame_reachable_has_history >>
     qpat_x_assum `frame_history _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o PURE_ONCE_REWRITE_RULE [frame_history_cases])
     >- (qexists_tac `cs` >> metis_tac[cj 1 frame_history_rules])
     >- fs[]
     >- metis_tac[frameCfgBoundaryTheory.enters_block_control_labels,
                  loadElimOccurrencePredecessorTheory.le_terminator_prev_bb,
                  optionTheory.NOT_NONE_SOME]
     >- (qexists_tac `cs` >> metis_tac[cj 4 frame_history_rules]) >>
     fs[]) >>
  qsuff_tac `!C fn s0 es i s. le_occ_prefix C fn s0 es i s ==>
    !vs stk PG G0 tn0 i0 cs. wf_function fn /\
      (!t. enters_block fn s0 t ==> t = s0) /\
      frame_history vs C stk PG G0 tn0 fn i0 s0 cs [(i0,s0)] ==>
      ?gs. le_ghost_history fn PG es gs /\ le_history_only_visits vs C stk fn PG es gs /\
           frame_history vs C stk PG (FST (LAST gs)) (SND (LAST gs)) fn i s cs
             (le_occ_visits es ++ [(i,s)])`
  >- metis_tac[] >>
  POP_ASSUM_LIST (K ALL_TAC) >>
  `!vs C stk fn PG h gh e g.
    le_ghost_history fn PG h gh /\ le_history_only_visits vs C stk fn PG h gh /\
    taint_var_bounded (SND g).t_var /\
    (!b j f u v. e = StepOcc b j f u v ==>
      (?cs. frame_history vs C stk PG (FST (LAST gh)) (SND (LAST gh)) fn
          (EL j b.bb_instructions) u cs (le_occ_visits h ++ [(EL j b.bb_instructions,u)])) /\
      ((EL j b.bb_instructions).inst_opcode = INVOKE ==>
        FST g = DRESTRICT (FST (LAST gh)) (COMPL (set (EL j b.bb_instructions).inst_outputs)) /\
        (SND g).t_var = DRESTRICT (SND (LAST gh)).t_var
          (COMPL (set (EL j b.bb_instructions).inst_outputs)))) /\
    ((!b j f u v. e = StepOcc b j f u v ==> (EL j b.bb_instructions).inst_opcode <> INVOKE) ==>
      g = le_ghost_step fn PG (LAST gh) e) ==>
    le_ghost_history fn PG (h ++ [e]) (gh ++ [g]) /\
    le_history_only_visits vs C stk fn PG (h ++ [e]) (gh ++ [g])` by
    (rpt gen_tac >> strip_tac >> fs[le_ghost_history_def, le_history_only_visits_def] >>
     `!n. SUC n = LENGTH h ==> EL n gh = LAST gh` by
       (`gh <> []` by (Cases_on `gh` >> fs[]) >> rpt strip_tac >>
        `n = PRE (LENGTH gh)` by decide_tac >> asm_simp_tac (srw_ss()) [LAST_EL]) >>
     simp[le_ghost_history_def, le_history_only_visits_def, EVERY_APPEND] >>
     rpt conj_tac >> rpt gen_tac >> strip_tac >>
     (Cases_on `SUC n < LENGTH h`
      >- (`n < LENGTH gh` by decide_tac >> fs[EL_APPEND_EQN, TAKE_APPEND1] >> metis_tac[]) >>
      `SUC n = LENGTH h /\ n < LENGTH gh` by decide_tac >>
      fs[EL_APPEND_EQN, TAKE_APPEND1] >> metis_tac[])) >>
  ho_match_mp_tac le_occ_prefix_ind >> rpt conj_tac >> rpt strip_tac
  >- (`enters_block fn s0 (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)`
        by (PURE_REWRITE_TAC [contextCodegenRelTheory.enters_block_def] >>
            qexistsl [`bb`,`p`] >> asm_rewrite_tac[]) >>
      `s0 = p with vs_inst_idx := phi_prefix_length bb.bb_instructions` by metis_tac[] >>
      `active_inst fn i0 s0` by
        metis_tac[frame_history_erasure, o1LowerDloadGhostTheory.frame_reachable_active_inst] >>
      `i = i0` by metis_tac[le_active_inst_lookup, optionTheory.SOME_11] >>
      `taint_var_bounded tn0.t_var` by
        metis_tac[frame_history_erasure, frame_reachable_taint_var_bounded] >>
      qpat_x_assum `!t. enters_block fn s0 t ==> t = s0` (K ALL_TAC) >>
      qpat_x_assum `s0 = p with vs_inst_idx := _` (SUBST_ALL_TAC o SYM) >>
      qpat_x_assum `i = i0` SUBST_ALL_TAC >>
      qexists_tac `[(G0,tn0)]` >>
      simp[le_ghost_history_def, le_history_only_visits_def, le_occ_visits_def]) >>
  qpat_x_assum `!vs stk PG G0 tn0 i0 cs. _`
    (qspecl_then [`vs`,`stk`,`PG`,`G0`,`tn0`,`i0`,`cs`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac[] >> strip_tac) >>
  `active_inst fn i s` by metis_tac[frame_history_erasure, o1LowerDloadGhostTheory.frame_reachable_active_inst] >>
  `!G tn j t hist. frame_history vs C stk PG G tn fn j t cs hist ==> taint_var_bounded tn.t_var`
    by metis_tac[frame_history_erasure, frame_reachable_taint_var_bounded]
  >- (drule_all_then strip_assume_tac (cj 1 frameHistoryWalkTheory.history_walk_mutual) >>
      `taint_var_bounded tn'.t_var` by metis_tac[] >>
      qexists_tac `gs ++ [(G',tn')]` >>
      qpat_x_assum `!vs C stk fn PG h gh e g. _`
        (qspecl_then [`vs`,`C`,`stk`,`fn`,`PG`,`es`,`gs`,
                      `StepOcc bb s.vs_inst_idx k s u`,`(G',tn')`] mp_tac) >>
      impl_tac >- (Cases_on `LAST gs` >> Cases_on `i.inst_opcode = INVOKE` >>
                   gvs[le_ghost_step_def] >> metis_tac[]) >>
      simp[le_occ_visits_append, le_occ_visits_def, APPEND_ASSOC] >>
      metis_tac[]) >>
  `enters_block fn u (p with vs_inst_idx := phi_prefix_length next.bb_instructions)` by
    (PURE_REWRITE_TAC [contextCodegenRelTheory.enters_block_def] >>
     qexistsl [`next`,`p`] >> asm_rewrite_tac[]) >>
  drule_all_then assume_tac (cj 3 frame_history_rules) >>
  qpat_assum `!vs C stk fn PG h gh e g. _`
    (qspecl_then [`vs`,`C`,`stk`,`fn`,`PG`,`es`,`gs`,
                  `StepOcc bb s.vs_inst_idx k s u`,`LAST gs`] mp_tac) >>
  impl_tac >- (Cases_on `LAST gs` >> fs[le_ghost_step_def] >>
               metis_tac[venomExecProofsTheory.is_terminator_not_invoke]) >> strip_tac >>
  qabbrev_tac `gt = (entry_prov fn u (FST (LAST gs)),entry_taint_vars fn u (SND (LAST gs)))` >>
  qexists_tac `(gs ++ [LAST gs]) ++ [gt]` >> PURE_REWRITE_TAC[GSYM APPEND_ASSOC, APPEND] >>
  qpat_assum `!vs C stk fn PG h gh e g. _`
    (qspecl_then [`vs`,`C`,`stk`,`fn`,`PG`,`es ++ [StepOcc bb s.vs_inst_idx k s u]`,
                  `gs ++ [LAST gs]`,`PhiOcc next u p`,`gt`] mp_tac) >>
  impl_tac
  >- (simp[LAST_APPEND, le_ghost_step_def, Abbr `gt`] >>
      Cases_on `LAST gs` >> fs[le_ghost_step_def] >> metis_tac[]) >>
  fs[le_occ_visits_append, le_occ_visits_def, Abbr `gt`, APPEND_ASSOC] >> PURE_REWRITE_TAC[GSYM APPEND_ASSOC, APPEND] >> simp[]
QED

Triviality le_memory_demanded_interval:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  fn_entry_state fn s0 /\ FINITE R /\ affine_pointer_ops fn R /\
  (!inst out rest.
    MEM inst (fn_insts fn) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  le_occ_prefix C fn s0 h i s /\
  (^le_ghost_load_demand ex C fn fn s0 ctx es gs) h s key ==>
  ?m V visits rest.
    V = frame_visits [] (trace_function m C fn s0) /\ V = visits ++ rest /\
    LIST_REL (\(j,x) (e,f,l,y). f = fn /\ j = l /\ x = y)
      (le_occ_visits h ++ [(i,s)]) visits /\
    le_key_demanded ex ctx V (LENGTH (le_occ_visits h)) key /\
    EVERY (le_occ_nonexempt ex fn) h /\ le_dyn_rooted fn V
Proof
  BETA_TAC >> strip_tac >>
  drule_all_then strip_assume_tac le_occ_prefix_demand_trace >>
  qexistsl [`m`,`ws`,`pre`,`rest`] >> rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC)
  >- metis_tac[le_occ_nonexempt_from_trace,LESS_EQ_REFL] >>
  qpat_x_assum `ws = frame_visits _ _` SUBST1_TAC >>
  mp_tac (Q.INST [`s` |-> `s0`] loadElimDynRootedTheory.le_dyn_rooted_trace) >>
  impl_tac >- simp[] >> disch_then (qspecl_then [`m`,`C`] match_mp_tac) >>
  mp_tac (Q.INST [`s` |-> `s0`] loadElimDynArithTheory.le_dyn_arith_ok_from_affine) >>
  impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
  disch_then (qspecl_then [`m`,`C`] ACCEPT_TAC)
QED

Triviality le_memory_retained_generation_geometry:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  le_reachable_ssa fn /\ fn_entry_state fn s0 /\ le_sites_at ex C fn s0 /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\ wf_alias_sets ctx.lctx_aliases /\
  ctx.lctx_addr_space = AddrSp_Memory /\ le_dyn_rooted fn V /\
  V = frame_visits [] (trace_function m C fn s0) /\ V = visits ++ rest /\
  LIST_REL (\(j,x) (e,f,l,y). f = fn /\ j = l /\ x = y)
    (le_occ_visits h ++ [(i,s)]) visits /\
  le_key_demanded ex ctx V (LENGTH (le_occ_visits h)) key /\
  EVERY (le_occ_nonexempt ex fn) h /\
  h = front ++ StepOcc bb n k u v :: mid /\ le_occ_prefix C fn s0 h i s /\
  (^le_tab ctx fn s key) = SOME ops /\
  le_transfer_generates ctx (EL n bb.bb_instructions) key gen /\
  EVERY (le_retained_key_occ ctx fn key (\_. T)) mid ==>
  ?w. eval_operand (HD (EL n bb.bb_instructions).inst_operands) u = SOME w /\
      le_key_address_at (le_occ_site ctx.lctx_dfg fn h s) AddrSp_Memory key s =
        SOME (w2n w) /\
      EVERY (le_occ_keeps AddrSp_Memory (w2n w)) mid
Proof
  BETA_TAC >> strip_tac >>
  `fn_entry_label fn = SOME s0.vs_current_bb` by fs[fn_entry_state_def] >>
  drule_then (qspec_then `ctx` assume_tac)
    loadElimBoundaryProvenanceTheory.le_analyze_accumulating_fixpoint >>
  qabbrev_tac `g = StepOcc bb n k u v` >>
  mp_tac (Q.INST [`pre` |-> `front`, `t` |-> `v`, `accept` |-> `\_. T`,
    `vs` |-> `V`, `fuel` |-> `m`, `trace_rest` |-> `rest`,
    `ml` |-> `load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp AddrSp_Memory key`]
    le_occ_memory_generated_range_kept) >>
  impl_tac >- (RULE_ASSUM_TAC BETA_RULE >> rpt conj_tac >>
    TRY (first_assum ACCEPT_TAC) >> fs[Abbr `g`]) >>
  disch_then (qx_choose_then `w` strip_assume_tac) >>
  `le_occ_prefix C fn s0 (front ++ g::mid) i s` by
    (qpat_assum `h = _` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  `!x. key = LK_Op (Var x) ==> EVERY (\q. x NOTIN le_occ_writes q) mid` by
    (mp_tac (Q.INST [`pre` |-> `front`, `accept` |-> `\_. T`]
       loadElimHomogeneousCurrentnessTheory.le_retained_key_suffix_no_write) >>
     impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
  qexists_tac `w` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  irule EQ_TRANS >> irule_at Any loadElimOccurrenceReadTheory.le_occ_prefix_kept_key_address >>
  qexistsl [`le_occ_site ctx.lctx_dfg fn (front ++ [g]) (le_occ_after g)`,
    `s0`,`front`,`mid`,`i`,`g`,`fn`,`C`] >> rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >>
  fs[load_key_to_memloc_def]
QED

Triviality le_memory_join_ghost_taint:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  le_reachable_ssa fn /\ fn_entry_state fn s0 /\ le_sites_at ex C fn s0 /\
  FINITE R /\ affine_pointer_ops fn R /\
  (!inst out rest.
    MEM inst (fn_insts fn) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok fn R /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\ wf_alias_sets ctx.lctx_aliases /\
  ctx.lctx_addr_space = AddrSp_Memory /\ le_ghost_history fn PG es gs /\
  (!pre bb n k u v mid tail i s key gen w.
    es = pre ++ StepOcc bb n k u v :: (mid ++ tail) /\
    le_occ_prefix C fn s0 (pre ++ StepOcc bb n k u v :: mid) i s /\
    le_transfer_generates ctx (EL n bb.bb_instructions) key gen /\
    EVERY (le_retained_key_occ ctx fn key (\_. T)) mid /\
    (^le_ghost_load_demand ex C fn fn s0 ctx es gs)
      (pre ++ StepOcc bb n k u v :: mid) s key /\
    eval_operand (HD (EL n bb.bb_instructions).inst_operands) u = SOME w ==>
    le_word_kept AddrSp_Memory (w2n w) mid) /\
  es = h ++ tail /\ h <> [] /\ le_occ_prefix C fn s0 h i s /\
  (^le_tab ctx fn s key) = SOME ops /\ 1 < LENGTH ops /\
  h = pre ++ PhiOcc join u p :: suffix /\ pre <> [] /\
  join.bb_label = find_join_block (cfg_analyze fn) {} s.vs_current_bb /\
  (!b x y. MEM (PhiOcc b x y) suffix ==> b.bb_label <> join.bb_label) /\
  (^le_ghost_load_demand ex C fn fn s0 ctx es gs) h s key ==>
  OPTION_MAP (le_space_taint AddrSp_Memory (SND (EL (PRE (LENGTH pre)) gs)))
    (le_key_address_at (le_occ_site ctx.lctx_dfg fn pre u) AddrSp_Memory key u) =
  OPTION_MAP (le_space_taint AddrSp_Memory (SND (EL (PRE (LENGTH h)) gs)))
    (le_key_address_at (le_occ_site ctx.lctx_dfg fn h s) AddrSp_Memory key s)
Proof
  BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `fn_entry_label fn = SOME s0.vs_current_bb` by fs[fn_entry_state_def] >>
  drule_then (qspec_then `ctx` assume_tac)
    loadElimBoundaryProvenanceTheory.le_analyze_accumulating_fixpoint >>
  drule_all_then (qx_choosel_then [`m`,`V`,`visits`,`rest`] strip_assume_tac)
    (BETA_RULE le_memory_demanded_interval) >>
  mp_tac (Q.INST [`ops` |-> `ops`] le_occ_latest_join_generation) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[] >>
    qpat_assum `h = _` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`front`,`gb`,`gn`,`gk`,`gu`,`gv`,`mid`,`gen`] strip_assume_tac) >>
  `h = front ++ StepOcc gb gn gk gu gv::(mid ++ PhiOcc join u p::suffix)` by
    (PURE_REWRITE_TAC[GSYM APPEND_ASSOC,APPEND] >> simp[]) >>
  mp_tac (Q.INST [`front` |-> `front`, `bb` |-> `gb`, `n` |-> `gn`,
    `k` |-> `gk`, `u` |-> `gu`, `v` |-> `gv`, `mid` |-> `mid ++ PhiOcc join u p::suffix`]
    (BETA_RULE le_memory_retained_generation_geometry)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `w` strip_assume_tac) >>
  qpat_assum `!pre bb n k u v mid tail i s key gen w. _`
    (qspecl_then [`front`,`gb`,`gn`,`gk`,`gu`,`gv`,
      `mid ++ PhiOcc join u p::suffix`,`tail`,`i`,`s`,`key`,`gen`,`w`] mp_tac) >>
  qpat_assum `h = front ++ StepOcc _ _ _ _ _ :: _` (SUBST1_TAC o SYM) >>
  impl_tac >- (simp[] >> metis_tac[APPEND,APPEND_ASSOC]) >>
  disch_then (assume_tac o REWRITE_RULE [le_word_kept_def]) >>
  mp_tac (Q.INST [`vs` |-> `V`, `fuel` |-> `m`, `trace_rest` |-> `rest`, `ops` |-> `ops`]
    le_memory_join_witness) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >> `a = w2n w` by metis_tac[optionTheory.SOME_11] >>
  mp_tac (Q.INST [`mid` |-> `PhiOcc join u p::suffix`,`a` |-> `a`]
    le_ghost_history_word_kept) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    TRY (qpat_assum `h = pre ++ PhiOcc _ _ _ :: _` (SUBST1_TAC o SYM) >>
      first_assum ACCEPT_TAC) >>
    simp[le_word_kept_def] >> rpt gen_tac >> strip_tac >>
    rename1 `MEM (StepOcc mb mn mk mu mv) suffix` >>
    qpat_assum `!b n k u v j. _ ==> j NOTIN new_site_bytes u v`
      (qspecl_then [`mb`,`mn`,`mk`,`mu`,`mv`,`j`] match_mp_tac) >> simp[MEM_APPEND]) >>
  qpat_assum `h = pre ++ PhiOcc _ _ _ :: _` (SUBST1_TAC o SYM) >>
  simp[le_space_taint_def]
QED

Triviality le_memory_singleton_retained_generation:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\ fn_entry_state fn s0 /\
  le_configured_context ctx /\ le_occ_prefix C fn s0 h i s /\
  (^le_tab ctx fn s key) = SOME [op] ==>
  ?front bb n k u v mid.
    h = front ++ StepOcc bb n k u v :: mid /\ front <> [] /\
    le_transfer_generates ctx (EL n bb.bb_instructions) key op /\
    EVERY (le_retained_key_occ ctx fn key (\_. T)) mid /\
    (!x. op = Var x ==> EVERY (\q. x NOTIN le_occ_writes q) mid)
Proof
  BETA_TAC >> strip_tac >>
  `fn_entry_label fn = SOME s0.vs_current_bb` by fs[fn_entry_state_def] >>
  drule_then (qspec_then `ctx` assume_tac)
    loadElimBoundaryProvenanceTheory.le_analyze_accumulating_fixpoint >>
  drule_then (qspecl_then [`ctx`,`key`,`op`] mp_tac)
    loadElimSingletonSuffixTheory.le_occ_prefix_singleton_suffix >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`front`,`bb`,`n`,`k`,`u`,`v`,`mid`] strip_assume_tac) >>
  `front <> []` by
    (drule_then strip_assume_tac le_occ_prefix_starts_with_phi >> Cases_on `front` >> fs[]) >>
  `!e. MEM e mid ==> MEM e h` by simp[MEM_APPEND] >>
  qexistsl [`front`,`bb`,`n`,`k`,`u`,`v`,`mid`] >>
  asm_rewrite_tac[] >> simp[EVERY_MEM] >> conj_tac
  >- (rpt strip_tac >>
      match_mp_tac loadElimHomogeneousCurrentnessTheory.le_occ_singleton_retains_key >>
      fs[EVERY_MEM] >> metis_tac[]) >>
  rpt strip_tac >> qpat_x_assum `op = Var x` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`es` |-> `h`, `v` |-> `x`, `e` |-> `q`]
    loadElimSingletonSuffixTheory.le_retained_occ_value_no_write) >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Triviality le_memory_retained_ghost_suffix:
  es = (front ++ g :: mid) ++ tail /\
  le_occ_prefix C fn s0 (front ++ g :: mid) i s /\
  le_ghost_history fn PG es gs /\
  EVERY (le_occ_keeps AddrSp_Memory a) mid /\
  le_word_kept AddrSp_Memory a mid /\
  (!x. op = Var x ==> EVERY (\q. x NOTIN le_occ_writes q) mid) /\
  le_op_ghost AddrSp_Memory (EL (LENGTH front) gs) a op ==>
  le_op_ghost AddrSp_Memory (EL (PRE (LENGTH (front ++ g :: mid))) gs) a op
Proof
  strip_tac >> qabbrev_tac `h = front ++ g::mid` >>
  qabbrev_tac `gh = TAKE (LENGTH h) gs` >>
  `LENGTH h <= LENGTH gs /\ LENGTH front < LENGTH h /\ h <> []` by
    (fs[le_ghost_history_def,Abbr `h`] >> decide_tac) >>
  `le_ghost_history fn PG h gh` by
    (qpat_x_assum `es = h ++ tail` SUBST_ALL_TAC >>
     fs[le_ghost_history_def,Abbr `gh`,LENGTH_TAKE,EVERY_EL] >>
     rpt conj_tac >> rpt gen_tac >> strip_tac >>
     fs[EL_TAKE,EL_APPEND1] >> metis_tac[]) >>
  `LAST gh = EL (PRE (LENGTH h)) gs /\ EL (LENGTH front) gh = EL (LENGTH front) gs` by
    (`gh <> [] /\ PRE (LENGTH h) < LENGTH h` by
       (fs[le_ghost_history_def] >> Cases_on `gh` >> fs[] >> decide_tac) >>
     asm_simp_tac (srw_ss()) [LAST_EL] >> simp[Abbr `gh`,LENGTH_TAKE,EL_TAKE]) >>
  `mem_word_taint (SND (EL (LENGTH front) gs)).t_mem a =
   mem_word_taint (SND (EL (PRE (LENGTH h)) gs)).t_mem a` by
    (mp_tac (Q.INST [`pre` |-> `front ++ [g]`] le_ghost_history_word_kept) >>
     PURE_REWRITE_TAC[GSYM APPEND_ASSOC,APPEND] >>
     `PRE (LENGTH front + 1) = LENGTH front` by decide_tac >> simp[Abbr `h`]) >>
  Cases_on `EL (PRE (LENGTH h)) gs` >> Cases_on `EL (LENGTH front) gs` >>
  Cases_on `op` >> fs[le_op_ghost_def,le_space_taint_def,op_prov_def]
  >- fs[op_taint_def]
  >- (rename1 `op_taint _ (Var x) = _` >>
      `EVERY (\q. x NOTIN le_occ_writes q) mid` by metis_tac[] >>
      qpat_x_assum `Abbrev (h = _)` (SUBST_ALL_TAC o REWRITE_RULE[markerTheory.Abbrev_def]) >>
      drule_all_then assume_tac le_ghost_history_lookup_suffix >>
      drule_all_then assume_tac le_ghost_history_taint_suffix >> gvs[] >> metis_tac[]) >>
  fs[op_taint_def]
QED

Triviality le_memory_mload_generator_ghost:
  le_ghost_history fn PG es gs /\ SUC ix < LENGTH es /\
  EL (SUC ix) es = StepOcc bb n k u v /\
  inst = EL n bb.bb_instructions /\
  inst.inst_opcode = MLOAD /\ inst.inst_operands = [addr] /\
  inst.inst_outputs = [x] /\ eval_operand addr u = SOME w /\
  step_inst k C inst u = OK v ==>
  le_op_ghost AddrSp_Memory (EL (SUC ix) gs) (w2n w) (Var x)
Proof
  strip_tac >> qpat_x_assum `inst = _` SUBST_ALL_TAC >>
  `EL (SUC ix) gs = le_ghost_step fn PG (EL ix gs) (StepOcc bb n k u v)` by
    (irule le_ghost_history_ordinary_step >> conj_tac >- simp[] >> qexists_tac `es` >> simp[]) >>
  Cases_on `EL ix gs` >>
  `new_site_bytes u v = {}` by
    (mp_tac (Q.INST [`space` |-> `AddrSp_Memory`, `s` |-> `u`,
       `t` |-> `v`, `fuel` |-> `k`, `ctx` |-> `C`, `out` |-> `x`,
       `inst` |-> `EL n bb.bb_instructions`] loadElimGenerationSoundTheory.le_generating_load_state) >>
     impl_tac >- simp[] >> strip_tac >>
     irule ptrDisciplineEmptyTaintTheory.new_site_bytes_unchanged >>
     gvs[fmpRestorePropsTheory.fmp_restore_frame]) >>
  rename1 `EL ix gs = (G,tn)` >> rename1 `step_inst k C _ u = OK post` >>
  mp_tac (Q.INST [`space` |-> `AddrSp_Memory`, `m` |-> `n`, `v` |-> `x`,
    `t` |-> `post`] le_configured_load_record) >>
  impl_tac >- simp[] >>
  qpat_assum `EL (SUC ix) gs = _` SUBST1_TAC >>
  fs[le_ghost_step_def,le_op_ghost_def,le_space_taint_def,op_prov_def,
     step_taint_def,mem_taint_def,step_writes_def,codegenRelTheory.source_memory_write_ranges_def,
     range_bytes_def,written_taint_def] >>
  Cases_on `is_terminator MLOAD` >> simp[le_op_ghost_def,le_space_taint_def,op_prov_def]
QED

Triviality le_memory_mstore_generator_ghost:
  le_occ_prefix C fn s0 es i s /\
  le_ghost_history fn PG es gs /\ le_history_only_visits vs C stk fn PG es gs /\
  SUC ix < LENGTH es /\ EL (SUC ix) es = StepOcc bb n k u v /\
  EVERY (o2_ptr_ok P) C.ctx_functions /\
  le_configured_context ctx /\ ctx.lctx_config.lc_store = SOME inst.inst_opcode /\
  inst = EL n bb.bb_instructions /\ inst_wf inst /\
  inst.inst_opcode = MSTORE /\ inst.inst_operands = [addr; op] /\
  eval_operand addr u = SOME w ==>
  le_op_ghost AddrSp_Memory (EL (SUC ix) gs) (w2n w) op
Proof
  strip_tac >> qpat_x_assum `inst = _` SUBST_ALL_TAC >>
  rename1 `EL (SUC ix) es = StepOcc bb n k u post` >>
  `step_inst k C (EL n bb.bb_instructions) u = OK post` by
    metis_tac[le_ghost_step_occ_valid] >>
  `?w'. eval_operand op u = SOME w'` by
    (mp_tac (Q.INST [`space` |-> `AddrSp_Memory`, `value` |-> `op`, `s` |-> `u`,
       `t` |-> `post`, `fuel` |-> `k`, `ctx` |-> `C`,
       `inst` |-> `EL n bb.bb_instructions`] loadElimGenerationSoundTheory.le_generating_store_state) >>
     impl_tac >- simp[] >> metis_tac[]) >>
  `(EL n bb.bb_instructions).inst_outputs = []` by
    metis_tac[loadElimReachedStoreTheory.le_configured_store_outputs] >>
  `EL (SUC ix) gs = le_ghost_step fn PG (EL ix gs) (StepOcc bb n k u post)` by
    (irule le_ghost_history_ordinary_step >> simp[] >> qexists_tac `es` >> simp[]) >>
  Cases_on `EL ix gs` >> rename1 `EL ix gs = (G,tn)` >>
  `taint_var_bounded tn.t_var` by
    (qpat_assum `le_ghost_history _ _ _ _` (mp_tac o REWRITE_RULE[le_ghost_history_def]) >>
     simp[EVERY_EL] >> strip_tac >>
     qpat_assum `!n. n < LENGTH gs ==> taint_var_bounded _` (qspec_then `ix` mp_tac) >>
     impl_tac >- decide_tac >>
     qpat_assum `EL ix gs = (G,tn)` (PURE_ONCE_REWRITE_TAC o single) >> simp[]) >>
  `op_prov G op = NONE` by
    (qpat_assum `le_history_only_visits _ _ _ _ _ _ _`
       (mp_tac o REWRITE_RULE[le_history_only_visits_def]) >>
     disch_then (qspecl_then [`ix`,`bb`,`n`,`k`,`u`,`post`] mp_tac) >>
     simp[] >> strip_tac >> drule frame_history_erasure >>
     metis_tac[o2_frame_mstore_value_no_provenance]) >>
  `op_prov (FST (EL (SUC ix) gs)) op = NONE` by
    (Cases_on `op` >> fs[op_prov_def] >>
     mp_tac (Q.INST [`n` |-> `ix`, `x` |-> `s'`] le_ghost_history_lookup_next) >>
     simp[le_occ_writes_def]) >>
  `mem_word_taint (mem_taint tn (EL n bb.bb_instructions) u post) (w2n w) =
   op_taint tn op` by
    (mp_tac (Q.INST [`inst` |-> `EL n bb.bb_instructions`, `s` |-> `u`,
       `s'` |-> `post`, `off` |-> `w2n (w:bytes32)`] mem_word_taint_full_overwrite) >>
     impl_tac >- (gvs[step_writes_def,codegenRelTheory.source_memory_write_ranges_def,
        codegenRelTheory.fixed_source_write_range_def,range_bytes_def] >> decide_tac) >>
     drule_then (qspec_then `op` assume_tac) (GEN_ALL taint_var_bounded_operand) >>
     simp[written_taint_def,EXTENSION] >> fs[SUBSET_DEF] >> metis_tac[]) >>
  Cases_on `EL (SUC ix) gs` >>
  fs[le_op_ghost_def,le_space_taint_def] >>
  qpat_x_assum `(_,_) = le_ghost_step _ _ _ _` mp_tac >>
  simp[le_ghost_step_def,venomInstTheory.is_terminator_def] >>
  strip_tac >> gvs[step_taint_def,set_var_taint_def,DRESTRICT_UNIV] >>
  Cases_on `op` >> gvs[op_taint_def]
QED

Triviality le_ghost_history_prefix:
  le_ghost_history fn PG es gs /\ es = h ++ rest /\ h <> [] ==>
  le_ghost_history fn PG h (TAKE (LENGTH h) gs)
Proof
  strip_tac >> qpat_x_assum `es = h ++ rest` SUBST_ALL_TAC >>
  fs[le_ghost_history_def,LENGTH_TAKE,EVERY_EL] >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >>
  fs[EL_TAKE,EL_APPEND1] >> metis_tac[]
QED

Triviality le_history_only_visits_prefix:
  le_history_only_visits vs C stk fn PG es gs /\ es = h ++ rest ==>
  le_history_only_visits vs C stk fn PG h (TAKE (LENGTH h) gs)
Proof
  rw[le_history_only_visits_def] >>
  qpat_x_assum `!n bb m k u v. _`
    (qspecl_then [`n`,`bb`,`m`,`k`,`u`,`v`] mp_tac) >>
  simp[EL_TAKE,EL_APPEND1,TAKE_APPEND1]
QED

Theorem le_frozen_lattice_ghost_sound_memory:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  le_reachable_ssa fn /\ fn_entry_state fn s0 /\ le_sites_at ex C fn s0 /\
  FINITE R /\ affine_pointer_ops fn R /\
  (!inst out rest.
    MEM inst (fn_insts fn) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok fn R /\
  EVERY (o2_ptr_ok P) C.ctx_functions /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\ wf_alias_sets ctx.lctx_aliases /\
  ctx.lctx_addr_space = AddrSp_Memory /\ o1_run_state_ok vs /\
  le_ghost_history fn PG es gs /\ le_history_only_visits vs C stk fn PG es gs /\
  (!pre bb n k u v mid tail i s key gen w.
    es = pre ++ StepOcc bb n k u v :: (mid ++ tail) /\
    le_occ_prefix C fn s0 (pre ++ StepOcc bb n k u v :: mid) i s /\
    le_transfer_generates ctx (EL n bb.bb_instructions) key gen /\
    EVERY (le_retained_key_occ ctx fn key (\_. T)) mid /\
    (^le_ghost_load_demand ex C fn fn s0 ctx es gs)
      (pre ++ StepOcc bb n k u v :: mid) s key /\
    eval_operand (HD (EL n bb.bb_instructions).inst_operands) u = SOME w ==>
    le_word_kept AddrSp_Memory (w2n w) mid) ==>
  le_frozen_lattice_ghost_sound C fn fn (le_occ_site ctx.lctx_dfg fn)
    (^le_ghost_load_demand ex C fn fn s0 ctx es gs)
    AddrSp_Memory (load_analyze ctx fn) s0 es gs
Proof
  BETA_TAC >> strip_tac >> PURE_REWRITE_TAC[le_frozen_lattice_ghost_sound_def] >> BETA_TAC >>
  rpt conj_tac >~ [`df_boundary`]
  >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      `EL (LENGTH pre) es = PhiOcc bb u p` by
        (qpat_assum `es = h ++ tail` SUBST1_TAC >> qpat_assum `h = _` SUBST1_TAC >> simp[EL_APPEND_EQN]) >>
      qpat_assum `ctx.lctx_addr_space = AddrSp_Memory ==> _` mp_tac >>
      impl_tac >- first_assum ACCEPT_TAC >> strip_tac >> gvs[EL_APPEND_EQN]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `s.vs_inst_idx = n` by (`bb = orig` by metis_tac[optionTheory.SOME_11] >> simp[]) >>
  qpat_x_assum `s.vs_inst_idx = n` (SUBST_ALL_TAC o SYM)
  >~ [`OPTION_MAP _ _ = OPTION_MAP _ _`]
  >- (rename1 `1 < LENGTH ops` >> match_mp_tac (Q.INST [`ops` |-> `ops`] (BETA_RULE le_memory_join_ghost_taint)) >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  drule_all_then (qx_choosel_then [`front`,`gb`,`gn`,`gk`,`gu`,`gv`,`mid`] strip_assume_tac)
    (BETA_RULE le_memory_singleton_retained_generation) >>
  drule_all_then (qx_choosel_then [`m`,`V`,`visits`,`rest`] strip_assume_tac)
    (BETA_RULE le_memory_demanded_interval) >>
  drule_all_then (qx_choose_then `w` strip_assume_tac) (BETA_RULE le_memory_retained_generation_geometry) >>
  `le_word_kept AddrSp_Memory (w2n w) mid` by
    (qpat_assum `!pre bb n k u v mid tail i s key gen w. _`
       (qspecl_then [`front`,`gb`,`gn`,`gk`,`gu`,`gv`,`mid`,`tail`,`i`,`s`,`key`,`op`,`w`] mp_tac) >>
     qpat_assum `h = front ++ _` (SUBST1_TAC o SYM) >> simp[]) >>
  `SUC (PRE (LENGTH front)) = LENGTH front /\ LENGTH front < LENGTH h /\
    EL (LENGTH front) h = StepOcc gb gn gk gu gv` by
    (fs[EL_APPEND_EQN] >> Cases_on `front` >> fs[]) >>
  `le_ghost_history fn PG h (TAKE (LENGTH h) gs) /\
    le_history_only_visits vs C stk fn PG h (TAKE (LENGTH h) gs)` by
    metis_tac[le_ghost_history_prefix,le_history_only_visits_prefix] >>
  drule_all_then strip_assume_tac le_ghost_step_occ_valid >> qexists_tac `w2n w` >> asm_rewrite_tac[] >>
  mp_tac (Q.INST [`g` |-> `StepOcc gb gn gk gu gv`, `a` |-> `w2n (w:bytes32)`]
    le_memory_retained_ghost_suffix) >>
  qpat_assum `h = front ++ _` (SUBST1_TAC o SYM) >> asm_rewrite_tac[] >> disch_then match_mp_tac >>
  `inst_wf (EL gn gb.bb_instructions)` by
    (qpat_assum `fn_inst_wf fn` (mp_tac o REWRITE_RULE[fn_inst_wf_def]) >>
     disch_then (qspecl_then [`gb`,`EL gn gb.bb_instructions`] irule) >>
     metis_tac[lookup_block_MEM,EL_MEM]) >>
  qpat_x_assum `le_transfer_generates _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[loadElimTransferProvenanceTheory.le_transfer_generates_def])
  >| map (fn (opcode,ghost,extra) =>
    mp_tac (Q.INST [`inst` |-> `EL gn gb.bb_instructions`] opcode) >> simp[] >> strip_tac >>
    mp_tac (Q.INST (extra @ [`es` |-> `h`, `gs` |-> `TAKE (LENGTH (h:le_occurrence list)) gs`,
      `ix` |-> `PRE (LENGTH (front:le_occurrence list))`, `inst` |-> `EL gn gb.bb_instructions`, `bb` |-> `gb`,
      `n` |-> `gn`, `k` |-> `gk`, `u` |-> `gu`, `v` |-> `gv`]) ghost) >>
    qpat_x_assum `eval_operand (HD _) gu = SOME w` mp_tac >> simp[EL_TAKE,EL_APPEND_EQN])
    [(le_configured_load_opcode,le_memory_mload_generator_ghost,[`x` |-> `out`]),
     (loadElimConfiguredGenerationTheory.le_configured_store_opcode,le_memory_mstore_generator_ghost,[])]
QED

Theorem le_round_singleton_copy_ghosts_add:
  (!f i t. in_revert_forward f t ==> ex f i t) /\
  (!f i t. decode_read_at f i t ==> ex f i t) /\
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_ssa original /\ first_block_no_phi original /\ le_sites_at ex C original s0 /\
  FINITE R /\ affine_pointer_ops original R /\
  (!inst out rest.
    MEM inst (fn_insts original) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  ctx.lctx_bp = bp_analyze (cfg_analyze original) original /\ wf_alias_sets ctx.lctx_aliases /\
  fn_entry_label fn = fn_entry_label original /\ fn_cfg_edge fn = fn_cfg_edge original /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\ fn_entry_state fn s0 /\
  le_occ_prefix C fn s0 es j s /\
  (ctx.lctx_addr_space = AddrSp_Memory ==>
    fn = original /\ le_occ_prefix C original s0 oes oi os /\
    EVERY (le_occ_nonexempt ex original) oes /\
    LIST_REL (le_round_history_pair original fn H) oes es /\
    le_memory_copy_sources fn ctx.lctx_bp graph) /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  result = load_analyze ctx original /\
  le_ghost_history fn PG es gs /\
  le_frozen_lattice_ghost_sound C original fn (le_occ_site ctx.lctx_dfg fn)
    (^le_ghost_load_demand ex C original fn s0 ctx es gs)
    ctx.lctx_addr_space result s0 es gs /\
  names = set (fn_all_vars original) UNION set (fn_all_vars fn) /\
  MEM b fn.fn_blocks /\ lookup_block b.bb_label original.fn_blocks = SOME ob /\
  n < LENGTH ob.bb_instructions /\ k < LENGTH b.bb_instructions /\
  k = LENGTH b.bb_instructions - LENGTH ob.bb_instructions + n /\
  inst = EL k b.bb_instructions /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  le_copy_graph_ghosts graph es gs /\
  le_phi_sink_graph graph live names rename /\ INJ rename names UNIV /\
  (!x. bp_get_ptrs ctx.lctx_bp x <> [] ==>
    dfg_get_def live x = dfg_get_def (dfg_build_function fn) x) /\
  inst.inst_opcode = ctx.lctx_config.lc_load /\ inst.inst_operands = [addr] /\
  inst.inst_outputs = [v] /\
  key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
    (normalize_operand live []) inst /\
  FLOOKUP (unwrap_load_lattice (df_at NONE result b.bb_label n)) key = SOME [op] /\
  (!pre visit_fuel u t' suffix.
    es = pre ++ StepOcc b k visit_fuel u t' :: suffix /\
    le_occ_prefix C fn s0 pre inst u /\ step_inst visit_fuel C inst u = OK t' ==>
    le_trace_key_demand ex C original s0 ctx (LENGTH (le_occ_visits pre)) key /\
    (!ml w. key = LK_Loc ml /\ eval_operand addr u = SOME w ==>
      le_location_range (le_occ_site ctx.lctx_dfg fn pre u)
        ml (w2n w) (addr_space_word_scale ctx.lctx_addr_space))) ==>
  le_copy_graph_ghosts (dfg_add_defs graph [v] (mk_assign_inst inst op)) es gs
Proof
  BETA_TAC >> strip_tac >>
  `MEM inst (fn_insts fn)` by metis_tac[MEM_fn_insts, EL_MEM] >>
  match_mp_tac (Q.INST [`fn` |-> `fn`, `C` |-> `C`, `s0` |-> `s0`,
    `j` |-> `j`, `s` |-> `s`] le_copy_graph_ghosts_add) >>
  simp[] >> qx_genl_tac [`ix`, `bb`, `m`, `fuel`, `u`, `t`] >> strip_tac >>
  drule_all le_ghost_step_occ_valid >> strip_tac >>
  `bb = b` by
    (irule wf_function_instruction_block >> metis_tac[lookup_block_MEM, EL_MEM]) >>
  `m = k` by
    (qpat_x_assum `bb = b` SUBST_ALL_TAC >>
     metis_tac[wf_bb_EL_inj, wf_function_def]) >>
  qpat_x_assum `bb = b` SUBST_ALL_TAC >>
  qpat_x_assum `m = k` SUBST_ALL_TAC >>
  qabbrev_tac `pre = TAKE (SUC ix) es` >>
  qabbrev_tac `suffix = DROP (SUC (SUC ix)) es` >>
  `es = pre ++ StepOcc b k fuel u t :: suffix` by
    (simp[Abbr `pre`, Abbr `suffix`] >>
     qspecl_then [`SUC ix`, `es`]
       (fn th => CONV_TAC (LAND_CONV (REWR_CONV (GSYM th)))) TAKE_DROP >>
     fs[rich_listTheory.DROP_CONS_EL]) >>
  `le_occ_prefix C fn s0 pre inst u` by metis_tac[le_occ_prefix_step_split] >>
  `step_inst fuel C inst u = OK t` by metis_tac[] >>
  qpat_assum `!pre visit_fuel u t suffix. _ ==> _`
    (qspecl_then [`pre`, `fuel`, `u`, `t`, `suffix`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `u.vs_current_bb = b.bb_label` by metis_tac[lookup_block_label] >>
  `LENGTH pre = SUC ix` by fs[Abbr `pre`, LENGTH_TAKE_EQ, MIN_DEF] >>
  `pre <> [] /\ PRE (LENGTH pre) = ix` by (Cases_on `pre` >> fs[]) >>
  drule_all le_configured_load_opcode >> strip_tac >>
  drule_all le_generating_load_address_exists >> strip_tac >>
  `le_copy_graph_sound graph pre` by
    (irule le_copy_graph_sound_subset >> qexists_tac `es` >> simp[]) >>
  `fn_entry_label fn = SOME s0.vs_current_bb` by fs[fn_entry_state_def] >>
  `inst.inst_opcode <> PHI` by fs[] >>
  `!x. addr = Var x ==> x IN names` by
    (rpt strip_tac >> simp[] >>
     qspecl_then [`fn`, `b`, `inst`, `x`] mp_tac inst_operand_var_in_fn_all_vars >>
     fs[EL_MEM]) >>
  `!x. key = LK_Op (Var x) ==> x IN names` by
    (rpt strip_tac >>
     `fn_reachable fn b.bb_label` by metis_tac[le_occ_prefix_reachable] >>
     `fn_reachable original ob.bb_label` by
       (`ob.bb_label = b.bb_label` by metis_tac[lookup_block_label] >>
        qpat_assum `fn_reachable fn b.bb_label` mp_tac >>
        PURE_REWRITE_TAC [fn_reachable_def] >> metis_tac[]) >>
     `MEM x (fn_all_vars original)` by
       (match_mp_tac (Q.INST [`fn` |-> `original`, `bb` |-> `ob`, `ctx` |-> `ctx`,
          `n` |-> `n`, `vs` |-> `[op]`] le_frozen_point_key_var_source) >>
        `ob.bb_label = b.bb_label` by metis_tac[lookup_block_label] >>
        simp[] >> metis_tac[lookup_block_MEM, LESS_IMP_LESS_OR_EQ]) >>
     simp[]) >>
  `le_key_address_at (le_occ_site ctx.lctx_dfg fn pre u) ctx.lctx_addr_space key u =
    SOME (w2n w)` by
    (Cases_on `key`
     >- (rename1 `LK_Op operand = load_get_read_key _ _ _ _ _` >>
         `operand = normalize_operand live [] addr` by
           metis_tac[le_read_key_shape] >>
         `normalize_operand live [] addr = normalize_operand graph [] addr` by
           (irule le_phi_sink_normalize_present >> metis_tac[]) >>
         `eval_operand operand u = SOME w` by
           metis_tac[le_occ_operand_copy_normalize, MEM] >>
         PURE_REWRITE_TAC [le_key_address_at_def] >> simp[]) >>
     rename1 `LK_Loc ml = load_get_read_key _ _ _ _ _` >>
     `ml_is_fixed ml` by metis_tac[le_read_key_shape] >>
     irule le_segment_key_address >> metis_tac[]) >>
  `(^le_ghost_load_demand ex C original fn s0 ctx es gs) pre u key` by
    (BETA_TAC >> conj_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     qpat_x_assum `ctx.lctx_addr_space = AddrSp_Memory ==> fn = original /\ _` (drule_then strip_assume_tac) >>
     qpat_x_assum `fn = original` SUBST_ALL_TAC >>
     `LENGTH (le_occ_visits pre) < LENGTH (le_occ_visits oes)` by
       (drule le_round_occ_visits_length >> simp[le_occ_visits_append,le_occ_visits_def]) >>
     drule_all (Q.INST [`h` |-> `oes`] le_original_prefix_visits_nonexempt) >>
     disch_then (qx_choosel_then [`depth`,`original_visits`] strip_assume_tac) >>
     `~ex original inst u` by
       (mp_tac (Q.INST [`es` |-> `pre`, `fn` |-> `original`, `i` |-> `inst`, `s` |-> `u`,
          `vs` |-> `original_visits`, `fuel` |-> `depth`] le_occ_prefix_trace_visit_at) >>
        impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[LESS_LESS_EQ_TRANS]) >> metis_tac[]) >>
     `b = ob` by metis_tac[optionTheory.SOME_11] >> qpat_x_assum `b = ob` (SUBST_ALL_TAC o SYM) >>
     `n = u.vs_inst_idx` by fs[] >> qpat_x_assum `n = u.vs_inst_idx` SUBST_ALL_TAC >>
     qpat_x_assum `names = _` SUBST_ALL_TAC >>
     qpat_assum `le_trace_key_demand ex C original s0 ctx (LENGTH (le_occ_visits pre)) key`
       (qx_choosel_then [`trace_fuel`,`trace`] strip_assume_tac) >>
     mp_tac (Q.INST [`h` |-> `pre`, `i` |-> `inst`, `s` |-> `u`, `fn` |-> `original`,
       `vs` |-> `trace`, `fuel` |-> `trace_fuel`, `k` |-> `LENGTH (le_occ_visits pre)`] le_occ_prefix_demand_trace) >>
     impl_tac >- asm_rewrite_tac[] >> disch_then (qx_choosel_then [`depth'`,`V`,`visits`,`rest`] strip_assume_tac) >>
     `EVERY (le_occ_nonexempt ex original) pre` by metis_tac[le_occ_nonexempt_from_trace,LESS_EQ_REFL] >>
     `le_dyn_rooted original V` by
       (qpat_x_assum `V = frame_visits _ _` SUBST1_TAC >>
        mp_tac (Q.INST [`s` |-> `s0`, `fn` |-> `original`] loadElimDynRootedTheory.le_dyn_rooted_trace) >>
        simp[] >> disch_then (qspecl_then [`depth'`,`C`] irule) >>
        mp_tac (Q.INST [`s` |-> `s0`, `fn` |-> `original`] loadElimDynArithTheory.le_dyn_arith_ok_from_affine) >> metis_tac[]) >>
     qexistsl [`b`,`k`,`fuel`,`t`,`suffix`,`inst`,`addr`,`v`,`live`,`graph`,`rename`,`[op]`] >>
     `~in_revert_forward original u /\ ~decode_read_at original inst u` by metis_tac[] >>
     `le_copy_graph_ghosts graph pre (TAKE (LENGTH pre) gs)` by
       metis_tac[le_copy_graph_ghosts_prefix] >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
     >- (qpat_x_assum `FLOOKUP _ key = SOME [op]` mp_tac >> simp[]) >> rpt strip_tac >>
     mp_tac (BETA_RULE (Q.INST [`fn` |-> `original`, `h` |-> `pre`, `i` |-> `inst`,
       `s` |-> `u`, `front` |-> `pre'`, `bb` |-> `gb`, `n` |-> `gn`, `k` |-> `gk`,
       `u` |-> `gu`, `v` |-> `gv`, `m` |-> `depth'`, `ops` |-> `[op]`] le_memory_retained_generation_geometry)) >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs[] >> metis_tac[]) >>
     strip_tac >> metis_tac[optionTheory.SOME_11, w2n_11]) >>
  `?a. le_key_address_at (le_occ_site ctx.lctx_dfg fn pre u)
       ctx.lctx_addr_space key u = SOME a /\
       le_op_ghost ctx.lctx_addr_space (EL ix gs) a op` by
    (qpat_assum `le_frozen_lattice_ghost_sound _ _ _ _ _ _ _ _ _ _`
       (mp_tac o CONJUNCT1 o BETA_RULE o REWRITE_RULE [le_frozen_lattice_ghost_sound_def]) >>
     disch_then (qspecl_then [`pre`, `StepOcc b k fuel u t :: suffix`, `inst`, `u`,
       `b`, `ob`, `n`, `key`, `op`] mp_tac) >>
     RULE_ASSUM_TAC BETA_RULE >> impl_tac
     >- (rpt (FIRST [first_assum ACCEPT_TAC, conj_tac]) >>
         qpat_x_assum `FLOOKUP _ key = SOME [op]` mp_tac >> simp[]) >> simp[]) >>
  pop_assum strip_assume_tac >>
  `inst.inst_opcode <> INVOKE` by fs[] >>
  `EL (SUC ix) gs = le_ghost_step fn PG (EL ix gs) (StepOcc b k fuel u t)` by
    (match_mp_tac (Q.INST [`es` |-> `es`] le_ghost_history_ordinary_step) >>
     rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  Cases_on `EL ix gs` >> rename1 `EL ix gs = (G,tn)` >>
  `a = w2n w` by metis_tac[optionTheory.SOME_11] >>
  `le_op_ghost ctx.lctx_addr_space (G,tn) (w2n w) op` by metis_tac[] >>
  mp_tac (Q.INST [`bb` |-> `b`, `m` |-> `k`, `space` |-> `ctx.lctx_addr_space`,
    `addr` |-> `addr`, `v` |-> `v`, `w` |-> `w`, `u` |-> `u`, `t` |-> `t`,
    `fn` |-> `fn`, `PG` |-> `PG`, `G` |-> `G`, `tn` |-> `tn`, `k` |-> `fuel`]
    le_configured_load_record) >>
  impl_tac >-
    (qpat_assum `inst = EL k b.bb_instructions` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  qpat_assum `le_op_ghost _ (G,tn) _ _`
    (strip_assume_tac o REWRITE_RULE [le_op_ghost_def]) >>
  qpat_assum `EL (SUC ix) gs = _` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `EL ix gs = (G,tn)` (fn th => PURE_REWRITE_TAC [th]) >>
  simp[]
QED

Theorem le_frozen_round_active_step_ghosts_at:
  (!f i t. in_revert_forward f t ==> ex f i t) /\
  (!f i t. decode_read_at f i t ==> ex f i t) /\
  wf_function original /\ fn_inst_wf original /\ wf_ssa original /\ first_block_no_phi original /\
  le_reachable_ssa original /\ fn_entry_state original s0 /\ le_sites_at ex C original s0 /\
  FINITE R /\ affine_pointer_ops original R /\
  (!inst out rest.
    MEM inst (fn_insts original) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok original R /\ non_ptr_store_ok original R /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\ wf_function out /\
  fn_cfg_edge fn = fn_cfg_edge original /\ fn_labels fn = fn_labels original /\
  cfg_analyze fn = cfg_analyze original /\ fn_entry_label fn = fn_entry_label original /\
  fn_entry_state fn s0 /\
  le_round_body_rewrites original fn /\ le_round_preserves_allocations original fn /\
  le_round_alignment ex C original fn s0 H /\
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions /\
    !k. k < LENGTH ob.bb_instructions ==>
      (EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + k)
        bb.bb_instructions).inst_outputs = (EL k ob.bb_instructions).inst_outputs /\
      !u. def_available_at original ob (SOME (EL k ob.bb_instructions)) u ==>
          def_available_at fn bb
            (SOME (EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + k)
              bb.bb_instructions)) u) /\
  le_occ_prefix C original s0 oes oi os /\ le_occ_prefix C fn s0 es i s /\
  EVERY (le_occ_nonexempt ex original) oes /\ ~ex original oi os /\
  LIST_REL (le_round_history_pair original fn H) oes es /\
  le_round_position original fn H os s /\ DISJOINT H (set (fn_all_vars original)) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb original.fn_blocks = SOME orig /\
  lookup_block s.vs_current_bb out.fn_blocks = SOME tb /\
  s.vs_inst_idx = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + os.vs_inst_idx /\
  t.vs_inst_idx + LENGTH bb.bb_instructions = s.vs_inst_idx + LENGTH tb.bb_instructions /\
  active_inst out j t /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  ctx.lctx_bp = bp_analyze (cfg_analyze original) original /\ wf_alias_sets ctx.lctx_aliases /\
  (ctx.lctx_addr_space = AddrSp_Memory ==> fn = original) /\
  result = load_analyze ctx original /\
  visit = (ctx with lctx_dfg := dfg_build_function fn) /\
  m = MAX (fn_max_inst_id fn) (PRE su.irs_next_inst) /\
  collect_phi_actions su m visit (cfg_analyze original) result original fn = (actions,su',blocks) /\
  out = FST (load_elim_one su visit (cfg_analyze original) result original fn) /\
  le_frozen_lattice_sound C original fn (le_occ_site ctx.lctx_dfg fn)
    (\h _. le_trace_key_demand ex C original s0 ctx (LENGTH (le_occ_visits h)))
    ctx.lctx_addr_space result s0 /\
  le_latest_captures m ctx (cfg_analyze original) result actions
    (le_occ_site ctx.lctx_dfg fn)
    (\h _. le_trace_key_demand ex C original s0 ctx (LENGTH (le_occ_visits h))) es t /\
  le_round_name_bound original fn su /\
  le_ghost_history fn PG es gs /\
  le_frozen_lattice_ghost_sound C original fn (le_occ_site ctx.lctx_dfg fn)
    (^le_ghost_load_demand ex C original fn s0 ctx es gs)
    ctx.lctx_addr_space result s0 es gs /\
  DISJOINT G (set (fn_all_vars original) UNION set (fn_all_vars fn)) /\
  le_padded_control G (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
  (s0.vs_call_ctx.cc_static ==>
    !k u. run_blocks k C fn s0 <> Abort ExHalt_abort u) /\
  (!inst. MEM inst (fn_insts fn) ==> inst.inst_opcode <> MEMTOP) /\
  EVERY (\f. EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions ==>
  (is_terminator j.inst_opcode <=> is_terminator i.inst_opcode) /\
  (j = i \/ ?visit_ctx selected ll. j = load_elim_inst visit_ctx selected ll i) /\
  lift_result
    (\u v. le_padded_control G (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
    (padded_exec_equiv G) (padded_exec_equiv G)
    (step_inst fuel C i s) (step_inst fuel C j t) /\
  (?live selected graph rename.
    le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\ le_copy_graph_ghosts graph es gs /\
    le_phi_sink_graph graph live
      (set (fn_all_vars original) UNION set (fn_all_vars fn)) rename /\
    INJ rename (set (fn_all_vars original) UNION set (fn_all_vars fn)) UNIV /\
    (!v. bp_get_ptrs ctx.lctx_bp v <> [] ==>
      dfg_get_def live v = dfg_get_def (dfg_build_function fn) v) /\
    (ctx.lctx_addr_space = AddrSp_Memory ==> le_memory_copy_sources original ctx.lctx_bp graph) /\
    set selected SUBSET set actions /\
    (!pa. MEM pa selected ==>
      ?recv recv'. compute_phi_action recv m (cfg_analyze original) result
        (load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
          (normalize_operand live []) i) s.vs_current_bb i = SOME (pa,recv')) /\
    j = load_elim_inst (ctx with lctx_dfg := live) selected
      (df_at NONE result s.vs_current_bb os.vs_inst_idx) i)
Proof
  BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (BETA_RULE (Q.INST [`Ginv` |-> `\graph. le_copy_graph_ghosts graph es gs`]
    le_frozen_round_active_step_at)) >>
  impl_tac >- (
    rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
    >- metis_tac[le_copy_graph_ghosts_build] >>
    qx_genl_tac [`b`, `ob`, `n`, `k`, `inst`, `v`, `addr`, `op`, `live`, `graph`, `rename`,
      `names`, `key`] >>
    disch_then (map_every assume_tac o CONJUNCTS) >>
    match_mp_tac (Q.INST [`original` |-> `original`, `fn` |-> `fn`,
      `C` |-> `C`, `s0` |-> `s0`, `j` |-> `i`, `s` |-> `s`, `ctx` |-> `ctx`,
      `result` |-> `result`, `PG` |-> `PG`, `b` |-> `b`, `ob` |-> `ob`, `n` |-> `n`,
      `k` |-> `k`, `addr` |-> `addr`, `key` |-> `key`, `live` |-> `live`,
      `names` |-> `names`, `rename` |-> `rename`] le_round_singleton_copy_ghosts_add) >>
    BETA_TAC >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
  disch_then ACCEPT_TAC
QED

Theorem le_lk_loc_dynamic_reader_site:
  frame_history vs C stk PG G tn fn inst s cs h /\
  o1_ctx_shape_at ShapeO2 C /\ mem_inv raw_mem_ok C vs /\
  EVERY (o2_ptr_ok P) C.ctx_functions /\ wf_ssa fn /\
  inst.inst_opcode = MLOAD /\ inst.inst_operands = [addr] /\
  load_get_read_key live (bp_analyze (cfg_analyze fn) fn) AddrSp_Memory
    (normalize_operand live []) inst = LK_Loc ml /\
  (!v. bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v <> [] ==>
    dfg_get_def live v = dfg_get_def (dfg_build_function fn) v) /\
  ml.ml_alloca = SOME (Allocation aid) /\
  allocation_is_dynamic (dfg_build_function fn) (Allocation aid) /\
  eval_operand addr s = SOME w ==>
  ?v off p root u b z.
    addr = Var v /\
    bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v = [Ptr (Allocation aid) off] /\
    ~bp_may_include_untracked_root (dfg_build_function fn)
      (bp_analyze (cfg_analyze fn) fn) [] v /\
    bp_latest_dynamic_root_event h aid = SOME p /\ SUC p < LENGTH h /\
    EL p h = (root,u) /\ root.inst_id = aid /\ root.inst_opcode = DALLOCA /\
    dyn_alloc_site root u = SOME (b,z) /\ FLOOKUP G v = SOME (b,z) /\
    w2n vs.vs_initial_fmp <= b
Proof
  strip_tac >>
  `ml = bp_get_read_location live (bp_analyze (cfg_analyze fn) fn) inst AddrSp_Memory` by
    gvs[load_get_read_key_def, AllCaseEqs()] >>
  `bp_get_read_location live (bp_analyze (cfg_analyze fn) fn) inst AddrSp_Memory =
    operand_to_memloc (dfg_build_function fn) (bp_analyze (cfg_analyze fn) fn)
      AddrSp_Memory addr` by
    (mp_tac (Q.INST [`space` |-> `AddrSp_Memory`,
       `bp` |-> `bp_analyze (cfg_analyze fn) fn`] le_configured_read_location) >>
     disch_then (qspec_then `live` mp_tac) >> simp[] >>
     disch_then SUBST1_TAC >>
     simp[GSYM le_word_segment_location] >>
     match_mp_tac le_segment_tracked_defs_congruent >> simp[]) >>
  `(operand_to_memloc (dfg_build_function fn) (bp_analyze (cfg_analyze fn) fn)
     AddrSp_Memory addr).ml_alloca = SOME (Allocation aid)` by metis_tac[] >>
  drule_then strip_assume_tac le_operand_memloc_allocation >>
  rename1 `addr = Var v` >>
  `bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v = [Ptr (Allocation aid) off]` by
    fs[basePtrDefsTheory.bp_ptr_from_op_def, AllCaseEqs()] >>
  `lookup_var v s = SOME w` by fs[venomStateTheory.eval_operand_def] >>
  mp_tac (Q.INST [`hs` |-> `cs`, `bp` |-> `bp_analyze (cfg_analyze fn) fn`,
    `dfg` |-> `dfg_build_function fn`] o2PtrProvenanceTheory.bp_latest_dalloca_provenance_at_tracked_use) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`v`, `w`, `aid`, `off`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  rename1 `bp_latest_dynamic_root_event h aid = SOME p` >>
  rename1 `EL p h = (root,u)` >>
  qpat_x_assum `!k. off = SOME k ==> w = n2w (b + k)` (K ALL_TAC) >>
  `SUC p < LENGTH h` by
    (drule o2PtrProvenanceTheory.bp_latest_dynamic_root_event_spec >> simp[]) >>
  `IS_SOME (dyn_alloc_site root u)` by metis_tac[le_completed_dalloca_site] >>
  `p < LENGTH h` by decide_tac >>
  drule_all_then strip_assume_tac o2PtrProvenanceTheory.frame_history_observation_reachable >>
  `u.vs_initial_fmp = vs.vs_initial_fmp` by
    metis_tac[ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp] >>
  `EVERY wf_function C.ctx_functions` by
    metis_tac[dftContractGasTheory.o1_ctx_shape_wf_functions_at] >>
  `raw_mem_ok C fn root u` by metis_tac[frameRawEndpointsTheory.frame_reachable_mem_inv] >>
  `w2n vs.vs_initial_fmp <= w2n u.vs_fmp` by
    (qpat_assum `raw_mem_ok C fn root u`
      (mp_tac o REWRITE_RULE [unitMemInvTheory.raw_mem_ok_def]) >> simp[]) >>
  mp_tac (Q.INST [`hs` |-> `cs`, `i` |-> `p`, `b` |-> `b`]
    o2PtrProvenanceTheory.bp_dalloca_event_provenance_seed) >> simp[] >> strip_tac >>
  qpat_assum `bp_dynamic_root_event h p aid b`
    (mp_tac o REWRITE_RULE [basePtrProofsTheory.bp_dynamic_root_event_def]) >>
  simp[Excl "bp_inst_output_non_bump"] >> strip_tac >>
  rename1 `bp_inst_output root = SOME ev_out` >>
  `MEM ev_out root.inst_outputs` by metis_tac[basePtrProofsTheory.bp_inst_output_member] >>
  `(n2w b : 256 word) = u.vs_fmp` by gvs[] >>
  `b = w2n u.vs_fmp` by
    (qpat_assum `(n2w b : 256 word) = u.vs_fmp`
       (mp_tac o AP_TERM ``w2n : 256 word -> num``) >>
     PURE_REWRITE_TAC[wordsTheory.w2n_n2w] >>
     `b MOD dimword (:256) = b` by
       (match_mp_tac arithmeticTheory.LESS_MOD >> first_assum ACCEPT_TAC) >>
     asm_rewrite_tac[]) >>
  Cases_on `dyn_alloc_site root u` >- fs[] >>
  qpat_assum `dyn_alloc_site root u = SOME _`
    (mp_tac o REWRITE_RULE [o2DynRootsDefsTheory.dyn_alloc_site_def]) >>
  simp[] >> strip_tac >> gvs[readonlyInvokeCopyFwdStepsDretTheory.contractABI_ceil32_eq_venomLayout]
QED

Triviality le_input_raw_mem_inv:
  src_inv_of F o2_ptr_ok D C vs ==>
  mem_inv raw_mem_ok C vs
Proof
  simp[o2PtrRowTheory.src_inv_of_def]
QED

Theorem ghost_sites_placed_run:
  ^le_in /\ ^le_lo /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s ==>
  ghost_sites_placed C G s /\
  (!b z. MEM (SOME (b,z)) PG ==>
     b + z <= s.vs_alloca_next \/ ctx_has_dalloca C /\ w2n s.vs_initial_fmp <= b) /\
  EVERY (\f.
    ghost_sites_placed C f.cf_prov f.cf_state /\
    !b z. MEM (SOME (b,z)) f.cf_params ==>
      b + z <= f.cf_state.vs_alloca_next \/
      ctx_has_dalloca C /\ w2n f.cf_state.vs_initial_fmp <= b) stk
Proof
  strip_tac >>
  `vs.vs_allocas = FEMPTY` by
    fs[o1_run_state_ok_def, unitTransformDefsTheory.o1_initial_state_ok_def] >>
  `!Q root K stk PG G tn fn inst s.
    frame_reachable_while F Q root K stk PG G tn fn inst s ==>
    Q = (\G tn fn i s. ~decode_stop G tn fn s) /\ root = vs /\ K = C ==>
    ghost_sites_placed C G s /\
    (!b z. MEM (SOME (b,z)) PG ==>
      b + z <= s.vs_alloca_next \/ ctx_has_dalloca C /\ w2n s.vs_initial_fmp <= b) /\
    EVERY (\f.
      ghost_sites_placed C f.cf_prov f.cf_state /\
      !b z. MEM (SOME (b,z)) f.cf_params ==>
        b + z <= f.cf_state.vs_alloca_next \/
        ctx_has_dalloca C /\ w2n f.cf_state.vs_initial_fmp <= b) stk` suffices_by
    (disch_then (qspecl_then [`\G tn fn i s. ~decode_stop G tn fn s`, `vs`, `C`] mp_tac) >>
     simp[] >> disch_then (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`inst`,`s`] mp_tac) >> simp[]) >>
  qpat_x_assum `frame_reachable_while F _ vs C _ _ _ _ _ _ _` kall_tac >>
  ho_match_mp_tac frame_reachable_while_strongind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >>
  disch_then (map_every SUBST_ALL_TAC o CONJUNCTS) >>
  RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV BETA_CONV))
  >- simp[]
  >- (fs[] >>
      rename1 `step_inst fuel C inst s = OK post` >>
      rename1 `frame_reachable_while F _ vs C stk PG G tn fn inst s` >>
      drule_then assume_tac decodeStopReachTheory.frame_reachable_while_unrestricted >>
      `alloca_inv s` by metis_tac[o1LowerDloadStackFrontierTheory.ld_frame_reachable_current_alloca_inv] >>
      `inst.inst_opcode = DALLOCA ==> ctx_has_dalloca C /\ allocas_below_fmp s` by
        (strip_tac >>
         `ctx_has_dalloca C` by metis_tac[frameAllocationOwnershipTheory.frame_reachable_dalloca] >>
         simp[allocas_below_fmp_def] >>
         metis_tac[le_reached_allocas_below_fmp]) >>
      `ghost_sites_placed C (step_prov PG G inst post) post` by
        metis_tac[ghost_sites_placed_step_prov] >>
      drule lowerDloadFrontierTheory.ld_step_frontier_mono >>
      drule ctxLookupAgreeHelpersTheory.step_inst_initial_fmp >> simp[] >>
      metis_tac[LESS_EQ_TRANS])
  >- (fs[] >>
      rename1 `step_inst fuel C inst s = OK post` >>
      rename1 `frame_reachable_while F _ vs C stk PG G tn fn inst s` >>
      drule_then assume_tac ctxLookupAgreeHelpersTheory.step_inst_initial_fmp >>
      drule_then assume_tac ctxLookupAgreeHelpersTheory.enters_block_initial_fmp >>
      drule_then assume_tac lowerDloadFrontierTheory.ld_step_frontier_mono >>
      drule_then assume_tac lowerDloadFrontierTheory.ld_enters_block_frontier >>
      `ghost_sites_placed C G post` by metis_tac[ghost_sites_placed_mono] >>
      `ghost_sites_placed C (entry_prov fn post G) post` by metis_tac[ghost_sites_placed_entry_prov] >>
      metis_tac[ghost_sites_placed_mono, LESS_EQ_REFL, LESS_EQ_TRANS])
  >- (fs[] >> drule lowerDloadFrontierTheory.ld_enters_block_frontier >>
      drule ctxLookupAgreeHelpersTheory.enters_block_initial_fmp >>
      simp[] >> metis_tac[ghost_sites_placed_params])
  >> fs[] >> drule o1LowerDloadStackFrontierTheory.ld_return_frontier >>
  drule ctxLookupAgreeHelpersTheory.bind_outputs_initial_fmp >> simp[] >>
  metis_tac[ghost_sites_placed_restrict, ghost_sites_placed_mono, LESS_EQ_REFL]
QED

Theorem le_lk_loc_dynamic_dalloca_no_new_byte:
  ^le_in /\ ^le_lo /\ ^le_S /\
  wf_function fn /\ wf_ssa fn /\
  h = le_occ_visits es ++ [(inst,s)] /\
  frame_history vs C stk PG G tn fn inst s cs h /\
  frame_reachable_while F (\G tn fn i t. ~decode_stop G tn fn t)
    vs C stk PG G tn fn inst s /\
  ~decode_stop G tn fn s /\ ~in_revert_forward fn s /\
  inst.inst_opcode = MLOAD /\ inst.inst_operands = [addr] /\
  mem_read_ops inst = SOME ops /\ ops.iao_ofst = addr /\
  eval_operand addr s = SOME w /\
  MEM (w2n w,addr_space_word_scale AddrSp_Memory) (source_memory_read_ranges inst s) /\
  load_get_read_key live (bp_analyze (cfg_analyze fn) fn) AddrSp_Memory
    (normalize_operand live []) inst = LK_Loc ml /\
  (!v. bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v <> [] ==>
    dfg_get_def live v = dfg_get_def (dfg_build_function fn) v) /\
  ml.ml_alloca = SOME (Allocation aid) /\
  allocation_is_dynamic (dfg_build_function fn) (Allocation aid) /\
  V = visits ++ rest /\
  LIST_REL (\(i,u) (e,f,j,t). f = fn /\ i = j /\ u = t) h visits /\
  es = pre ++ g :: (past ++ StepOcc bb n k q r :: tail) /\
  g = StepOcc gb gn gk gu gr /\
  FLOOKUP (roots_at V (LENGTH (le_occ_visits pre))).re_counts aid =
    FLOOKUP (roots_at V (LENGTH (le_occ_visits es))).re_counts aid /\
  (EL n bb.bb_instructions).inst_opcode = DALLOCA /\
  step_inst k C (EL n bb.bb_instructions) q = OK r /\
  w2n w <= j /\ j < w2n w + addr_space_word_scale AddrSp_Memory ==>
  j NOTIN new_site_bytes q r
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `cut = LENGTH (le_occ_visits pre)` >>
  qabbrev_tac `at = cut + SUC (LENGTH (le_occ_visits past))` >>
  `SUC at < LENGTH h /\ EL at h = (EL n bb.bb_instructions,q) /\
   cut <= at /\ PRE (LENGTH h) = LENGTH (le_occ_visits es)` by
    (fs[Abbr `at`, Abbr `cut`, le_occ_visits_append, le_occ_visits_def, EL_APPEND_EQN] >>
     simp[arithmeticTheory.ADD1]) >>
  `?qstk qPG qG qtn. frame_reachable F vs C qstk qPG qG qtn fn (EL n bb.bb_instructions) q` by
    (`at < LENGTH h` by decide_tac >>
     metis_tac[o2PtrProvenanceTheory.frame_history_observation_reachable]) >>
  `q.vs_initial_fmp = vs.vs_initial_fmp` by
    metis_tac[ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp] >>
  `?ptrs. EVERY (o2_ptr_ok ptrs) C.ctx_functions` by
    (qpat_assum `ptr_discipline_of F o2_ptr_ok lo C vs`
       (mp_tac o REWRITE_RULE [o2PtrRowTheory.ptr_discipline_of_run_ok]) >>
     simp[EVERY_MEM] >> metis_tac[]) >>
  `mem_inv raw_mem_ok C vs` by metis_tac[le_input_raw_mem_inv] >>
  mp_tac (Q.INST [`P` |-> `ptrs`] le_lk_loc_dynamic_reader_site) >>
  impl_tac >- simp[] >> strip_tac >>
  rename1 `addr = Var v` >>
  rename1 `FLOOKUP G v = SOME (b,z)` >>
  `b <= w2n w /\ w2n w + addr_space_word_scale AddrSp_Memory <= b + z` by
    (mp_tac (Q.INST [`a` |-> `w2n (w : 256 word)`] le_lk_op_load_record_bounds) >>
     simp[] >> strip_tac >> gvs[op_prov_def]) >>
  `0 < addr_space_word_scale AddrSp_Memory` by
    simp[venomEffectsTheory.addr_space_word_scale_def] >>
  `z <> 0` by decide_tac >>
  `!i. at <= i /\ SUC i < LENGTH h ==> (FST (EL i h)).inst_id <> aid` by
    (mp_tac (Q.INST [`cut` |-> `cut`] le_lk_loc_dynamic_retained_no_reissue) >>
     simp[Abbr `cut`] >> metis_tac[LESS_EQ_TRANS]) >>
  `w2n q.vs_fmp < b + z ==> v IN dse_stale_vars fn PG h` by
    (qpat_assum `frame_history vs C stk PG G tn fn inst s cs h`
      (mp_tac o MATCH_MP (Q.INST [`P` |-> `ptrs`] o2DseStaleTheory.dse_stale_tracked_history)) >>
     impl_tac >- simp[] >>
     disch_then (mp_tac o CONJUNCT1) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`at`, `b`, `z`, `aid`, `v`, `off`, `[]`] mp_tac) >>
     simp[]) >>
  mp_tac (Q.INST [`x` |-> `v`, `a` |-> `w2n (w : 256 word)`, `b` |-> `b`, `z` |-> `z`,
    `pre` |-> `pre ++ g :: past`, `mid` |-> `tail`] le_lk_op_dynamic_dalloca_no_new_byte) >>
  PURE_REWRITE_TAC[GSYM APPEND_ASSOC, APPEND] >> simp[] >> metis_tac[]
QED

Triviality le_used_word_reader:
  wf_function fn /\ le_configured_context ctx /\ ctx.lctx_addr_space = AddrSp_Memory /\
  h = pre ++ StepOcc bb n k u v :: mid /\
  le_occ_prefix C fn s0 h i s /\
  le_transfer_generates ctx (EL n bb.bb_instructions) key gen /\
  EVERY (le_retained_key_occ ctx fn key (\_. T)) mid /\
  eval_operand (HD (EL n bb.bb_instructions).inst_operands) u = SOME w /\
  le_ghost_history fn PG es gs /\ le_history_only_visits vs C stk fn PG es gs /\
  (^le_ghost_load_demand ex C fn fn s0 ctx es gs) h s key ==>
  le_ghost_history fn PG h (TAKE (LENGTH h) gs) /\
  le_ghost_visits vs C stk fn PG h (TAKE (LENGTH h) gs) /\
  ~in_revert_forward fn s /\
  i.inst_opcode = MLOAD /\
  ?addr ops cs.
    i.inst_operands = [addr] /\ eval_operand addr s = SOME w /\
    mem_read_ops i = SOME ops /\ ops.iao_ofst = addr /\
    MEM (w2n w,addr_space_word_scale AddrSp_Memory) (source_memory_read_ranges i s) /\
    frame_history vs C stk PG (FST (LAST (TAKE (LENGTH h) gs)))
      (SND (LAST (TAKE (LENGTH h) gs))) fn i s cs (le_occ_visits h ++ [(i,s)]) /\
    frame_reachable_while F (\G tn fn j t. ~decode_stop G tn fn t) vs C stk PG
      (FST (LAST (TAKE (LENGTH h) gs))) (SND (LAST (TAKE (LENGTH h) gs))) fn i s /\
    ~decode_stop (FST (LAST (TAKE (LENGTH h) gs))) (SND (LAST (TAKE (LENGTH h) gs))) fn s
Proof
  BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `ctx.lctx_addr_space = AddrSp_Memory ==> _` mp_tac >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choosel_then [`rb`,`rn`,`rk`,`post`,`tail`,`rd`,`addr`,`out`,
    `live`,`graph`,`rename`,`ops`] strip_assume_tac) >>
  `rd = i` by metis_tac[le_occ_prefix_active,le_active_inst_lookup,optionTheory.SOME_11] >>
  qpat_x_assum `rd = i` SUBST_ALL_TAC >>
  `i.inst_opcode = MLOAD` by
    (drule_all le_configured_load_opcode >> simp[]) >>
  `eval_operand addr s = SOME w` by
    (first_x_assum match_mp_tac >> metis_tac[]) >>
  `~in_decode_abort_prefix fn s` by
    (drule_then assume_tac le_occ_prefix_active >>
     drule_all_then (qx_choose_then `blk` strip_assume_tac) le_active_inst_lookup >>
     `get_instruction blk s.vs_inst_idx = SOME i` by simp[venomInstTheory.get_instruction_def] >>
     drule_all decodeAbortDefsTheory.decode_read_at_lookup >>
     simp[decodeAbortDefsTheory.in_decode_abort_prefix_def] >> metis_tac[optionTheory.SOME_11]) >>
  qabbrev_tac `gh = TAKE (LENGTH h) gs` >>
  `LENGTH gs = LENGTH es` by fs[le_ghost_history_def] >>
  `LENGTH h < LENGTH es` by (qpat_assum `es = h ++ _` SUBST1_TAC >> simp[]) >>
  `h <> []` by metis_tac[le_occ_prefix_starts_with_phi,NOT_CONS_NIL] >>
  `le_ghost_history fn PG h gh /\ le_history_only_visits vs C stk fn PG h gh` by
    (unabbrev_all_tac >> conj_tac
     >- (drule_all_then ACCEPT_TAC le_ghost_history_prefix) >>
     drule_all_then ACCEPT_TAC le_history_only_visits_prefix) >>
  pop_assum strip_assume_tac >>
  drule_all_then assume_tac le_history_only_visits_guarded >>
  `SUC (PRE (LENGTH h)) = LENGTH h /\ LENGTH h < LENGTH es` by
    (Cases_on `h` >> fs[]) >>
  `EL (LENGTH h) es = StepOcc rb rn rk s post` by
    (qpat_assum `es = h ++ _` SUBST1_TAC >> simp[EL_APPEND_EQN]) >>
  `LAST gh = EL (PRE (LENGTH h)) gs` by
    (`gh <> [] /\ PRE (LENGTH h) < LENGTH h` by
       (fs[le_ghost_history_def] >> Cases_on `gh` >> fs[] >> decide_tac) >>
     asm_simp_tac (srw_ss()) [LAST_EL] >> simp[Abbr `gh`,LENGTH_TAKE,EL_TAKE]) >>
  qpat_assum `le_history_only_visits vs C stk fn PG es gs`
    (mp_tac o REWRITE_RULE[le_history_only_visits_def]) >>
  disch_then (qspecl_then [`PRE (LENGTH h)`,`rb`,`rn`,`rk`,`s`,`post`] mp_tac) >>
  impl_tac >-
    (qpat_assum `SUC (PRE (LENGTH h)) = LENGTH h` (fn th => PURE_REWRITE_TAC [th]) >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  `TAKE (LENGTH h) es = h` by (qpat_assum `es = h ++ _` SUBST1_TAC >> simp[TAKE_APPEND1]) >>
  qpat_assum `SUC (PRE (LENGTH h)) = LENGTH h` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `TAKE (LENGTH h) es = h` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `LAST gh = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >> strip_tac >>
  drule_then assume_tac frame_history_erasure >>
  drule_all_then strip_assume_tac le_reached_off_decode_prefix >>
  unabbrev_all_tac >> qpat_x_assum `i = EL rn rb.bb_instructions` SUBST_ALL_TAC >>
  rpt (FIRST [first_assum ACCEPT_TAC, conj_tac]) >>
  qexistsl [`addr`, `<|iao_ofst := addr; iao_size := SOME (Lit 32w); iao_max_size := SOME (Lit 32w)|>`, `cs`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  fs[memLocDefsTheory.mem_read_ops_def,contextCodegenRelTheory.source_memory_read_ranges_def,
       venomEffectsTheory.addr_space_word_scale_def]
QED

Triviality le_used_word_below_frontier:
  ^le_in /\ ^le_lo /\ o2_setfmp_run_ok C vs /\
  le_occ_prefix C fn s0 (pre ++ g :: mid) i s /\
  le_ghost_visits vs C stk fn PG (pre ++ g :: mid) gs /\
  EVERY (le_occ_keeps AddrSp_Memory a) mid /\
  a + addr_space_word_scale AddrSp_Memory <= lo ==>
  le_word_kept AddrSp_Memory a mid
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  PURE_REWRITE_TAC [le_word_kept_def] >> simp[] >> rpt strip_tac >>
  `?past tail. mid = past ++ StepOcc bb n k u v :: tail` by metis_tac[MEM_SPLIT] >>
  `pre ++ g :: mid = (pre ++ g :: past) ++ StepOcc bb n k u v :: tail` by simp[] >>
  `?ix. LENGTH (pre ++ g :: past) = SUC ix` by
    (qexists_tac `LENGTH pre + LENGTH past` >> simp[ADD_CLAUSES]) >>
  `SUC ix < LENGTH (pre ++ g :: mid) /\
   EL (SUC ix) (pre ++ g :: mid) = StepOcc bb n k u v` by
    (qpat_assum `pre ++ g :: mid = _` SUBST1_TAC >>
     qpat_assum `LENGTH (pre ++ g :: past) = SUC ix` (fn th => REWRITE_TAC [GSYM th]) >>
     simp[EL_APPEND_EQN]) >>
  qpat_assum `le_ghost_visits _ _ _ _ _ _ _`
    (qspecl_then [`ix`,`bb`,`n`,`k`,`u`,`v`] mp_tac o REWRITE_RULE [le_ghost_visits_def]) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `le_occ_valid C fn (StepOcc bb n k u v) /\ le_occ_keeps AddrSp_Memory a (StepOcc bb n k u v)` by
    metis_tac[le_occ_prefix_member, EVERY_MEM, MEM_APPEND, MEM] >>
  `taint_var_bounded (SND (EL ix gs)).t_var` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted, frame_reachable_taint_var_bounded] >>
  `step_inst k C (EL n bb.bb_instructions) u = OK v` by fs[le_occ_valid_def] >>
  `(EL n bb.bb_instructions).inst_opcode <> INVOKE` by metis_tac[le_occ_keeps_memory_byte] >>
  `lo <= j` by metis_tac[le_lk_op_new_bytes_from_lo] >>
  metis_tac[LESS_LESS_EQ_TRANS,NOT_LESS]
QED

Triviality le_used_word_operand_record:
  ^le_in /\ ^le_lo /\ ^le_S /\ o2_setfmp_run_ok C vs /\
  fn_entry_state fn s0 /\ le_occ_prefix C fn s0 (pre ++ g :: mid) i s /\
  le_ghost_history fn PG (pre ++ g :: mid) gs /\
  le_ghost_visits vs C stk fn PG (pre ++ g :: mid) gs /\
  frame_history vs C stk PG (FST (LAST gs)) (SND (LAST gs)) fn i s cs
    (le_occ_visits (pre ++ g :: mid) ++ [(i,s)]) /\
  frame_reachable_while F (\G tn fn j t. ~decode_stop G tn fn t)
    vs C stk PG (FST (LAST gs)) (SND (LAST gs)) fn i s /\
  ~decode_stop (FST (LAST gs)) (SND (LAST gs)) fn s /\
  i.inst_opcode = MLOAD /\ i.inst_operands = [Var x] /\
  mem_read_ops i = SOME ops /\ ops.iao_ofst = Var x /\
  le_configured_context ctx /\ le_load_copy_graph ctx fn graph /\
  le_copy_graph_sound graph (pre ++ g :: mid) /\
  le_copy_graph_ghosts graph (pre ++ g :: mid) gs /\
  normalize_operand graph [] (Var x) = Var v /\ MEM v (fn_all_vars fn) /\
  EVERY (\e. v NOTIN le_occ_writes e) mid /\
  EVERY (le_occ_keeps AddrSp_Memory a) mid /\
  FLOOKUP (FST (LAST gs)) x = SOME (b,z) /\
  b <= a /\ a + addr_space_word_scale AddrSp_Memory <= b + z ==>
  le_word_kept AddrSp_Memory a mid
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `fn_entry_label fn = SOME s0.vs_current_bb` by fs[fn_entry_state_def] >>
  drule_then assume_tac le_occ_prefix_active >>
  drule_all_then (qx_choose_then `reader` strip_assume_tac) le_active_inst_lookup >>
  `MEM reader fn.fn_blocks /\ MEM i reader.bb_instructions /\ MEM x (fn_all_vars fn)` by
    metis_tac[lookup_block_MEM,EL_MEM,inst_operand_var_in_fn_all_vars,MEM] >>
  `def_available_at fn reader (SOME i) x` by
    (irule loadElimReachableSSATheory.le_reachable_ssa_ordinary_available >> simp[] >>
     metis_tac[le_occ_prefix_reachable]) >>
  `FLOOKUP (FST (LAST gs)) v = SOME (b,z)` by
    (mp_tac (Q.INST [`bb` |-> `reader`,`x` |-> `x`,
       `es` |-> `pre ++ g :: mid`] le_occ_available_copy_normalize_prov) >>
     simp[op_prov_def]) >>
  PURE_REWRITE_TAC [le_word_kept_def] >> simp[] >> rpt strip_tac >>
  rename1 `MEM (StepOcc bb n k q r) mid` >>
  `?past tail. mid = past ++ StepOcc bb n k q r :: tail` by metis_tac[MEM_SPLIT] >>
  qabbrev_tac `front = pre ++ g :: past` >>
  `pre ++ g :: mid = front ++ StepOcc bb n k q r :: tail` by simp[Abbr `front`] >>
  `?ix. LENGTH front = SUC ix` by (qexists_tac `LENGTH pre + LENGTH past` >> simp[Abbr `front`,ADD_CLAUSES]) >>
  `SUC ix < LENGTH (pre ++ g :: mid) /\
   EL (SUC ix) (pre ++ g :: mid) = StepOcc bb n k q r` by
    (qpat_assum `pre ++ g :: mid = _` SUBST1_TAC >>
     qpat_assum `LENGTH front = SUC ix` (fn th => REWRITE_TAC [GSYM th]) >>
     simp[EL_APPEND_EQN]) >>
  qpat_assum `le_ghost_visits _ _ _ _ _ _ _`
    (qspecl_then [`ix`,`bb`,`n`,`k`,`q`,`r`] mp_tac o REWRITE_RULE [le_ghost_visits_def]) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `le_occ_valid C fn (StepOcc bb n k q r) /\ le_occ_keeps AddrSp_Memory a (StepOcc bb n k q r)` by
    metis_tac[le_occ_prefix_member,EVERY_MEM,MEM_APPEND,MEM] >>
  qabbrev_tac `inst = EL n bb.bb_instructions` >>
  `step_inst k C inst q = OK r` by fs[le_occ_valid_def,Abbr `inst`] >>
  `frame_reachable F vs C stk PG (FST (EL ix gs)) (SND (EL ix gs)) fn inst q` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted,Abbr `inst`] >>
  `taint_var_bounded (SND (EL ix gs)).t_var` by metis_tac[frame_reachable_taint_var_bounded] >>
  `inst.inst_opcode <> INVOKE` by metis_tac[le_occ_keeps_memory_byte,Abbr `inst`] >>
  `EVERY (\e. v NOTIN le_occ_writes e) (StepOcc bb n k q r :: tail)` by fs[] >>
  Cases_on `~ctx_has_dalloca C \/ b < w2n q.vs_initial_fmp`
  >- (`FLOOKUP (FST (EL ix gs)) v = SOME (b,z)` by
       (mp_tac (Q.INST [`h` |-> `pre ++ g :: mid`, `pre` |-> `front`,
          `x` |-> `v`, `inst` |-> `i`, `suffix` |-> `tail`] le_lk_op_unwritten_record_before_step) >>
        simp[Abbr `front`]) >>
      `ghost_sites_placed C (FST (EL ix gs)) q` by metis_tac[ghost_sites_placed_run,Abbr `inst`] >>
      metis_tac[le_lk_op_static_new_bytes]) >>
  qpat_x_assum `~(~ctx_has_dalloca C \/ b < _)` (strip_assume_tac o SIMP_RULE bool_ss [DE_MORGAN_THM,NOT_LESS]) >>
  Cases_on `inst.inst_opcode = DALLOCA`
  >- (`z <> 0` by (fs[venomEffectsTheory.addr_space_word_scale_def] >> decide_tac) >>
      `w2n q.vs_fmp < b + z ==> x IN dse_stale_vars fn PG (le_occ_visits (pre ++ g :: mid) ++ [(i,s)])` by
        (mp_tac (Q.INST [`es` |-> `pre ++ g :: mid`, `pre` |-> `front`,
           `mid` |-> `tail`, `inst` |-> `i`, `v` |-> `v`] le_operand_stale) >>
         simp[Abbr `inst`,Abbr `front`]) >>
      mp_tac (Q.INST [`es` |-> `pre ++ g :: mid`, `pre` |-> `front`, `mid` |-> `tail`,
        `inst` |-> `i`, `j` |-> `j`, `a` |-> `a`,
        `G` |-> `FST (LAST (gs:((string |-> num # num) # taint) list))`,
        `tn` |-> `SND (LAST (gs:((string |-> num # num) # taint) list))`] le_lk_op_dynamic_dalloca_no_new_byte) >>
      impl_tac >- (rpt (FIRST [first_assum ACCEPT_TAC, conj_tac]) >> fs[Abbr `inst`]) >> simp[]) >>
  Cases_on `inst.inst_opcode = SETFMP`
  >- (`new_site_bytes q r = {}` by metis_tac[le_lk_op_setfmp_no_new_bytes,Abbr `inst`] >> gvs[]) >>
  Cases_on `inst.inst_opcode = ALLOCA`
  >- (`active_inst fn inst q` by metis_tac[o1LowerDloadGhostTheory.frame_reachable_active_inst] >>
      drule_all_then strip_assume_tac o1LowerDloadReadinessTheory.ld_alloca_successor_active >>
      drule_all_then assume_tac le_lk_op_alloca_new_bytes_below_initial >>
      metis_tac[LESS_LESS_EQ_TRANS,LESS_EQ_TRANS,NOT_LESS]) >>
  `inst.inst_opcode <> DRET /\ inst.inst_opcode <> RETFMP` by
    (drule_all_then assume_tac venomExecSemanticsTheory.step_inst_non_invoke >> conj_tac >> strip_tac >>
     FIRST [drule venomExecSemanticsTheory.step_inst_base_DRET, drule venomExecSemanticsTheory.step_inst_base_RETFMP] >>
     disch_then (qspec_then `q` mp_tac) >> fs[AllCaseEqs(),pairTheory.EXISTS_PROD] >> rpt strip_tac >>
     rename1 `pair_dret_words _ = SOME pairs` >>
     qabbrev_tac `packed = pack_dret_dynamic q.vs_call_entry_fmp pairs q` >>
     PairCases_on `packed` >> fs[]) >>
  `new_site_bytes q r = {}` suffices_by (strip_tac >> fs[]) >>
  irule ptrDisciplineEmptyTaintTheory.allocation_free_step_new_site_bytes >>
  simp[ptrDisciplineEmptyTaintTheory.allocation_free_opcode_def] >> metis_tac[]
QED

Triviality le_used_word_location:
  ^le_in /\ ^le_lo /\ ^le_S /\ o2_setfmp_run_ok C vs /\
  EVERY (o2_ptr_ok P) C.ctx_functions /\
  le_occ_prefix C fn s0 (pre ++ g :: mid) i s /\
  le_ghost_visits vs C stk fn PG (pre ++ g :: mid) gs /\
  frame_history vs C stk PG G tn fn i s cs (le_occ_visits (pre ++ g :: mid) ++ [(i,s)]) /\
  frame_reachable_while F (\H t fn j u. ~decode_stop H t fn u) vs C stk PG G tn fn i s /\
  ~decode_stop G tn fn s /\ ~in_revert_forward fn s /\
  i.inst_opcode = MLOAD /\ i.inst_operands = [addr] /\
  mem_read_ops i = SOME ops /\ ops.iao_ofst = addr /\ eval_operand addr s = SOME w /\
  MEM (w2n w,addr_space_word_scale AddrSp_Memory) (source_memory_read_ranges i s) /\
  load_get_read_key live (bp_analyze (cfg_analyze fn) fn) AddrSp_Memory
    (normalize_operand live []) i = LK_Loc ml /\
  (!v. bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v <> [] ==>
    dfg_get_def live v = dfg_get_def (dfg_build_function fn) v) /\
  V = visits ++ rest /\
  LIST_REL (\(j,u) (e,f,k,t). f = fn /\ j = k /\ u = t)
    (le_occ_visits (pre ++ g :: mid) ++ [(i,s)]) visits /\
  g = StepOcc gb gn gk gu gr /\
  le_location_range
    (le_occ_site (dfg_build_function fn) fn (pre ++ [g]) (le_occ_after g))
    ml (w2n w) (addr_space_word_scale AddrSp_Memory) /\
  (!aid. ml.ml_alloca = SOME (Allocation aid) /\
    allocation_is_dynamic (dfg_build_function fn) (Allocation aid) ==>
    FLOOKUP (roots_at V (LENGTH (le_occ_visits pre))).re_counts aid =
      FLOOKUP (roots_at V (LENGTH (le_occ_visits (pre ++ g :: mid)))).re_counts aid) /\
  EVERY (le_occ_keeps AddrSp_Memory (w2n w)) mid ==>
  le_word_kept AddrSp_Memory (w2n w) mid
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `ml.ml_alloca`
  >- (`ml_is_fixed ml /\
       ml = operand_to_memloc (dfg_build_function fn) (bp_analyze (cfg_analyze fn) fn)
         AddrSp_Memory addr` by
        (`ml = bp_get_read_location live (bp_analyze (cfg_analyze fn) fn) i AddrSp_Memory /\
          ml_is_fixed ml` by gvs[load_get_read_key_def, AllCaseEqs()] >>
         mp_tac (Q.INST [`inst` |-> `i`, `space` |-> `AddrSp_Memory`,
           `bp` |-> `bp_analyze (cfg_analyze fn) fn`] le_configured_read_location) >>
         disch_then (qspec_then `live` mp_tac) >> simp[] >>
         disch_then SUBST1_TAC >> simp[GSYM le_word_segment_location] >>
         irule le_segment_tracked_defs_congruent >> simp[]) >>
      `op_prov G addr = NONE` by metis_tac[le_fixed_unattributed_operand_no_provenance] >>
      `w2n w + addr_space_word_scale AddrSp_Memory <= lo` by
        (drule_all (Q.INST [`a` |-> `w2n w`, `inst` |-> `i`] le_lk_op_load_record_bounds) >>
         strip_tac >> gvs[op_prov_def]) >>
      drule_all_then ACCEPT_TAC (Q.INST [`a` |-> `w2n w`] le_used_word_below_frontier)) >>
  rename1 `ml.ml_alloca = SOME allocation` >> Cases_on `allocation` >>
  rename1 `ml.ml_alloca = SOME (Allocation aid)` >>
  Cases_on `allocation_is_dynamic (dfg_build_function fn) (Allocation aid)` >| [ALL_TAC,
    fs[le_location_range_def, le_occ_site_def] >> PURE_REWRITE_TAC [le_word_kept_def] >>
    mp_tac (Q.INST [`a` |-> `w2n (w:256 word)`, `inst` |-> `i`] le_lk_loc_static_new_bytes) >> fs[]] >>
  PURE_REWRITE_TAC [le_word_kept_def] >> simp[] >> rpt strip_tac >>
  `?past tail. mid = past ++ StepOcc bb n k u v :: tail` by metis_tac[MEM_SPLIT] >>
  `pre ++ g :: mid = (pre ++ g :: past) ++ StepOcc bb n k u v :: tail` by simp[] >>
  qabbrev_tac `ix = LENGTH pre + LENGTH past` >>
  `SUC ix = LENGTH (pre ++ g :: past)` by simp[Abbr `ix`, ADD_CLAUSES] >>
  `SUC ix < LENGTH (pre ++ g :: mid) /\
   EL (SUC ix) (pre ++ g :: mid) = StepOcc bb n k u v` by
    (qpat_assum `pre ++ g :: mid = _` SUBST1_TAC >> simp[EL_APPEND_EQN]) >>
  qpat_assum `le_ghost_visits _ _ _ _ _ _ _`
    (qspecl_then [`ix`,`bb`,`n`,`k`,`u`,`v`] mp_tac o REWRITE_RULE [le_ghost_visits_def]) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `le_occ_valid C fn (StepOcc bb n k u v) /\ le_occ_keeps AddrSp_Memory (w2n w) (StepOcc bb n k u v)` by
    metis_tac[le_occ_prefix_member, EVERY_MEM, MEM_APPEND, MEM] >>
  qabbrev_tac `inst = EL n bb.bb_instructions` >>
  `step_inst k C inst u = OK v` by fs[le_occ_valid_def, Abbr `inst`] >>
  `frame_reachable F vs C stk PG (FST (EL ix gs)) (SND (EL ix gs)) fn inst u` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted, Abbr `inst`] >>
  `taint_var_bounded (SND (EL ix gs)).t_var` by metis_tac[frame_reachable_taint_var_bounded] >>
  `inst.inst_opcode <> INVOKE` by metis_tac[le_occ_keeps_memory_byte, ADD_COMM, Abbr `inst`] >>
  Cases_on `inst.inst_opcode = DALLOCA`
  >- (mp_tac (Q.INST [`inst` |-> `i`, `es` |-> `pre ++ g :: mid`, `q` |-> `u`, `r` |-> `v`,
        `h` |-> `le_occ_visits (pre ++ g :: mid) ++ [(i,s)]`] le_lk_loc_dynamic_dalloca_no_new_byte) >>
      fs[Abbr `inst`]) >>
  Cases_on `inst.inst_opcode = SETFMP`
  >- (`new_site_bytes u v = {}` by metis_tac[le_lk_op_setfmp_no_new_bytes, Abbr `inst`] >> gvs[]) >>
  `inst.inst_opcode <> DRET /\ inst.inst_opcode <> RETFMP` by
    (drule_all_then assume_tac venomExecSemanticsTheory.step_inst_non_invoke >> conj_tac >> strip_tac >>
     FIRST [drule venomExecSemanticsTheory.step_inst_base_DRET, drule venomExecSemanticsTheory.step_inst_base_RETFMP] >>
     disch_then (qspec_then `u` mp_tac) >> fs[AllCaseEqs(),pairTheory.EXISTS_PROD] >> rpt strip_tac >>
     rename1 `pair_dret_words _ = SOME pairs` >>
     qabbrev_tac `packed = pack_dret_dynamic u.vs_call_entry_fmp pairs u` >> PairCases_on `packed` >> fs[]) >>
  Cases_on `inst.inst_opcode = ALLOCA`
  >| [ALL_TAC,
      `new_site_bytes u v = {}` by
        (irule ptrDisciplineEmptyTaintTheory.allocation_free_step_new_site_bytes >>
         simp[ptrDisciplineEmptyTaintTheory.allocation_free_opcode_def] >> metis_tac[]) >> gvs[]] >>
  `mem_inv raw_mem_ok C vs` by metis_tac[le_input_raw_mem_inv] >>
  drule_all_then strip_assume_tac (Q.INST [`inst` |-> `i`] le_lk_loc_dynamic_reader_site) >>
  `ctx_has_dalloca C` by
    (`p < LENGTH (le_occ_visits (pre ++ g :: mid) ++ [(i,s)])` by decide_tac >>
     drule_all_then strip_assume_tac o2PtrProvenanceTheory.frame_history_observation_reachable >>
     metis_tac[o1LowerDloadGhostTheory.frame_reachable_active_inst,frameAllocationOwnershipTheory.frame_reachable_dalloca]) >>
  `u.vs_initial_fmp = vs.vs_initial_fmp` by metis_tac[ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp] >>
  `b <= w2n w` by
    (drule_all (Q.INST [`a` |-> `w2n w`, `inst` |-> `i`] le_lk_op_load_record_bounds) >>
     strip_tac >> gvs[op_prov_def]) >>
  `active_inst fn inst u` by metis_tac[o1LowerDloadGhostTheory.frame_reachable_active_inst] >>
  drule_all_then strip_assume_tac o1LowerDloadReadinessTheory.ld_alloca_successor_active >>
  `j < w2n u.vs_initial_fmp` by metis_tac[le_lk_op_alloca_new_bytes_below_initial, Abbr `inst`] >>
  metis_tac[LESS_LESS_EQ_TRANS, LESS_EQ_TRANS, NOT_LESS]
QED

Theorem le_used_word_kept:
  ^le_in /\ ^le_lo /\ ^le_S /\ o2_setfmp_run_ok C vs /\
  fn_entry_state fn s0 /\ le_sites_at ex C fn s0 /\
  FINITE R /\ affine_pointer_ops fn R /\
  (!inst out rest.
    MEM inst (fn_insts fn) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok fn R /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\ wf_alias_sets ctx.lctx_aliases /\
  ctx.lctx_addr_space = AddrSp_Memory /\
  le_ghost_history fn PG es gs /\ le_history_only_visits vs C stk fn PG es gs ==>
  !pre bb n k u v mid tail i s key gen w.
    es = pre ++ StepOcc bb n k u v :: (mid ++ tail) /\
    le_occ_prefix C fn s0 (pre ++ StepOcc bb n k u v :: mid) i s /\
    le_transfer_generates ctx (EL n bb.bb_instructions) key gen /\
    EVERY (le_retained_key_occ ctx fn key (\_. T)) mid /\
    (^le_ghost_load_demand ex C fn fn s0 ctx es gs)
      (pre ++ StepOcc bb n k u v :: mid) s key /\
    eval_operand (HD (EL n bb.bb_instructions).inst_operands) u = SOME w ==>
    le_word_kept AddrSp_Memory (w2n w) mid
Proof
  BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `g = StepOcc bb n k u v` >> qabbrev_tac `h = pre ++ g :: mid` >>
  `es = h ++ tail /\ h = pre ++ StepOcc bb n k u v :: mid` by simp[Abbr `h`,Abbr `g`] >> pop_assum strip_assume_tac >>
  drule_all_then strip_assume_tac (Q.INST [`h` |-> `h`,`s` |-> `s`] (BETA_RULE le_used_word_reader)) >>
  drule_all_then strip_assume_tac (Q.INST [`h` |-> `h`,`s` |-> `s`] (BETA_RULE le_memory_demanded_interval)) >>
  qpat_assum `ctx.lctx_addr_space = AddrSp_Memory ==> _` (drule_then strip_assume_tac) >>
  `inst = i` by metis_tac[le_occ_prefix_active,le_active_inst_lookup,optionTheory.SOME_11] >>
  qpat_x_assum `inst = i` SUBST_ALL_TAC >> qpat_x_assum `i.inst_opcode = ctx.lctx_config.lc_load` kall_tac >>
  qpat_x_assum `i.inst_operands = [addr']` kall_tac >>
  mp_tac (Q.INST [`vs` |-> `V`,`fuel` |-> `m`,`accept` |-> `\_. T`,`trace_rest` |-> `rest`,
     `h` |-> `h`,`g` |-> `g`,`t` |-> `v`,`ops` |-> `ops':operand list`,
     `ml` |-> `load_key_to_memloc ctx.lctx_dfg ctx.lctx_bp AddrSp_Memory key`] le_occ_memory_generated_range_kept) >>
  impl_tac >- (rpt (FIRST [first_assum ACCEPT_TAC,conj_tac]) >> fs[Abbr `h`,Abbr `g`]) >>
  disch_then (qx_choose_then `generated` strip_assume_tac) >>
  `generated = w` by metis_tac[optionTheory.SOME_11] >> qpat_x_assum `generated = w` SUBST_ALL_TAC >>
  qabbrev_tac `gh = TAKE (LENGTH h) gs` >> REVERSE (namedCases_on `key` ["src","ml"])
  >- (`?P. EVERY (o2_ptr_ok P) C.ctx_functions` by
     (qpat_x_assum `ptr_discipline_of F o2_ptr_ok lo C vs` mp_tac >>
      simp[o2PtrRowTheory.ptr_discipline_of_run_ok,EVERY_MEM] >> metis_tac[]) >>
   pop_assum strip_assume_tac >>
   `LENGTH (le_occ_visits pre) <= LENGTH (le_occ_visits h)` by simp[Abbr `h`,le_occ_visits_append] >>
   mp_tac (Q.INST [`w` |-> `w:256 word`,`gs` |-> `gh:((string |-> num # num) # taint) list`,
     `G` |-> `FST (LAST (gh:((string |-> num # num) # taint) list))`,
     `tn` |-> `SND (LAST (gh:((string |-> num # num) # taint) list))`,
     `gb` |-> `bb`,`gn` |-> `n`,`gk` |-> `k`,`gu` |-> `u`,`gr` |-> `v`] le_used_word_location) >>
   fs[Abbr `h`,Abbr `g`,load_key_to_memloc_def,venomEffectsTheory.addr_space_word_scale_def] >> metis_tac[]) >>
  drule_all (Q.INST [`a` |-> `w2n (w:256 word)`,`inst` |-> `i`] le_lk_op_load_record_bounds) >>
  disch_then (DISJ_CASES_THEN2 strip_assume_tac (qx_choosel_then [`x`,`base_addr`,`z`] strip_assume_tac))
  >- (mp_tac (Q.INST [`a` |-> `w2n (w:256 word)`,`gs` |-> `gh:((string |-> num # num) # taint) list`]
        le_used_word_below_frontier) >> unabbrev_all_tac >> asm_rewrite_tac[]) >>
  `fn_entry_label fn = SOME s0.vs_current_bb` by fs[fn_entry_state_def] >>
  drule_then assume_tac (Q.INST [`es` |-> `h`] le_occ_prefix_active) >>
  drule_all_then (qx_choose_then `reader` strip_assume_tac) le_active_inst_lookup >>
  `MEM reader fn.fn_blocks /\ MEM i reader.bb_instructions /\ MEM x (fn_all_vars fn)` by
    metis_tac[lookup_block_MEM,EL_MEM,inst_operand_var_in_fn_all_vars,MEM] >>
  `fn_reachable fn reader.bb_label` by metis_tac[le_occ_prefix_reachable] >>
  `src = normalize_operand live [] (Var x)` by metis_tac[le_read_key_shape] >>
  `!y. src = Var y ==> MEM y (fn_all_vars fn)` by
    metis_tac[le_frozen_point_key_var_source,lookup_block_label,LESS_IMP_LESS_OR_EQ] >>
  `normalize_operand graph [] (Var x) = src` by
    (qpat_assum `le_phi_sink_graph graph live _ rename` (assume_tac o REWRITE_RULE [UNION_IDEMPOT]) >>
     mp_tac (Q.INST [`addr` |-> `Var x`,`names` |-> `set (fn_all_vars fn)`]
       le_phi_sink_normalize_present) >> simp[]) >>
  `def_available_at fn reader (SOME i) x` by (irule loadElimReachableSSATheory.le_reachable_ssa_ordinary_available >> simp[]) >>
  `le_copy_graph_ghosts graph h gh` by simp[Abbr `gh`] >>
  `op_prov (FST (LAST gh)) src = SOME (base_addr,z)` by
    (mp_tac (Q.INST [`es` |-> `h`,`gs` |-> `gh:((string |-> num # num) # taint) list`,
       `bb` |-> `reader`] le_occ_available_copy_normalize_prov) >> simp[op_prov_def]) >>
  namedCases_on `src` ["literal","y","label"] >> fs[op_prov_def] >>
  drule_then (qspec_then `ctx` assume_tac) loadElimBoundaryProvenanceTheory.le_analyze_accumulating_fixpoint >>
  `EVERY (\e. y NOTIN le_occ_writes e) mid` by
    (mp_tac (Q.INST [`g` |-> `g`,`accept` |-> `\_. T`,`key` |-> `LK_Op (Var y)`]
       loadElimHomogeneousCurrentnessTheory.le_retained_key_suffix_no_write) >> simp[Abbr `h`] >> metis_tac[]) >>
  mp_tac (Q.INST [`a` |-> `w2n (w:256 word)`,`v:string` |-> `y:string`,`b:num` |-> `base_addr:num`,
     `gs` |-> `gh:((string |-> num # num) # taint) list`] le_used_word_operand_record) >> unabbrev_all_tac >> fs[ADD_COMM]
QED

Theorem le_memory_join_pred_op_ghost:
  ^le_in /\ ^le_lo /\ ^le_S /\ o2_setfmp_run_ok C vs /\
  fn_entry_state fn s0 /\ le_sites_at ex C fn s0 /\
  FINITE R /\ affine_pointer_ops fn R /\
  (!inst out rest. MEM inst (fn_insts fn) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok fn R /\ EVERY (o2_ptr_ok P) C.ctx_functions /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  ctx.lctx_bp = bp_analyze (cfg_analyze fn) fn /\ wf_alias_sets ctx.lctx_aliases /\
  ctx.lctx_addr_space = AddrSp_Memory /\
  le_ghost_history fn PG es' gs' /\ le_history_only_visits vs C stk fn PG es' gs' /\
  es' = h ++ tail /\ h <> [] /\ le_occ_prefix C fn s0 h i s /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn)
    s.vs_current_bb s.vs_inst_idx)) key = SOME ops /\ 1 < LENGTH ops /\
  h = pre ++ PhiOcc join u p :: suffix /\ pre <> [] /\
  join.bb_label = find_join_block (cfg_analyze fn) {} s.vs_current_bb /\
  (!b x y. MEM (PhiOcc b x y) suffix ==> b.bb_label <> join.bb_label) /\
  u.vs_prev_bb = SOME pred /\
  FLOOKUP (unwrap_load_lattice (df_boundary NONE (load_analyze ctx fn) pred)) key = SOME [op] /\
  (^le_ghost_load_demand ex C fn fn s0 ctx es' gs') h s key ==>
  ?a. le_key_address_at (le_occ_site ctx.lctx_dfg fn h s) AddrSp_Memory key s = SOME a /\
      op_prov (FST (EL (PRE (LENGTH pre)) gs')) op = NONE /\
      op_taint (SND (EL (PRE (LENGTH pre)) gs')) op =
        mem_word_taint (SND (EL (PRE (LENGTH h)) gs')).t_mem a
Proof
  BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `fn_entry_label fn = SOME s0.vs_current_bb` by fs[fn_entry_state_def] >>
  drule_then (qspec_then `ctx` assume_tac)
    loadElimBoundaryProvenanceTheory.le_analyze_accumulating_fixpoint >>
  `le_occ_prefix C fn s0 (pre ++ PhiOcc join u p :: suffix) i s` by metis_tac[] >>
  drule_all_then (qx_choosel_then [`ht`,`pb`,`j`,`t`,`kt`] strip_assume_tac)
    loadElimOccurrencePredecessorTheory.le_occ_prefix_phi_predecessor >>
  `t.vs_current_bb = pred /\ j = EL t.vs_inst_idx pb.bb_instructions` by
    metis_tac[lookup_block_label,le_occ_prefix_active,le_active_inst_lookup,optionTheory.SOME_11] >>
  `(^le_tab ctx fn t key) = SOME [op]` by
    (BETA_TAC >> mp_tac (Q.INST [`es` |-> `ht`,`i` |-> `j`,`s` |-> `t`]
       loadElimExitCurrentnessTheory.le_occ_prefix_exit_singleton_lookup) >> simp[]) >>
  mp_tac (Q.INST [`h` |-> `ht`,`i` |-> `j`,`s` |-> `t`]
    (BETA_RULE le_memory_singleton_retained_generation)) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, fs[]]) >>
  disch_then (qx_choosel_then [`front`,`gb`,`gn`,`gk`,`gu`,`gv`,`mid`] strip_assume_tac) >>
  mp_tac (Q.INST [`ops` |-> `ops`] le_occ_latest_join_generation) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[]]) >>
  disch_then (qx_choosel_then [`cut`,`ob`,`on`,`ok`,`ou`,`ov`,`om`,`gen`] strip_assume_tac) >>
  qabbrev_tac `g = StepOcc gb gn gk gu gv` >>
  qabbrev_tac `other = StepOcc ob on ok ou ov` >>
  qabbrev_tac `term = StepOcc pb t.vs_inst_idx kt t u` >>
  `om = mid ++ [term]` by
    (`front ++ [g] ++ (mid ++ [term]) = cut ++ other :: om` by
       (qpat_assum `pre = cut ++ other :: om` (SUBST1_TAC o SYM) >>
        qpat_assum `pre = ht ++ [term]` SUBST1_TAC >> qpat_assum `ht = front ++ g :: mid` SUBST1_TAC >>
        simp[GSYM APPEND_ASSOC]) >>
     pop_assum (strip_assume_tac o REWRITE_RULE[APPEND_EQ_APPEND_MID])
     >- (`MEM other (mid ++ [term])` by
           (qpat_assum `mid ++ [term] = l ++ other :: om` SUBST1_TAC >> simp[]) >>
         pop_assum mp_tac >> simp[MEM_APPEND] >>
         strip_tac >- (qpat_assum `EVERY _ mid` (qspec_then `other` mp_tac o REWRITE_RULE[EVERY_MEM]) >>
           simp[Abbr `other`,cj 1 loadElimHomogeneousCurrentnessTheory.le_retained_key_occ_def] >> metis_tac[]) >>
         fs[Abbr `other`,Abbr `term`] >>
         metis_tac[loadElimExitCurrentnessTheory.le_configured_terminator_no_generation]) >>
     Cases_on `l` >- fs[] >>
     `MEM g om` by (qpat_x_assum `other :: om = _` mp_tac >> simp[] >> metis_tac[MEM_APPEND,MEM]) >>
     `le_retained_key_occ ctx fn key (\_. T) g` by metis_tac[EVERY_MEM,MEM_APPEND] >>
     pop_assum mp_tac >> simp[Abbr `g`,cj 1 loadElimHomogeneousCurrentnessTheory.le_retained_key_occ_def] >> metis_tac[]) >>
  qabbrev_tac `post = term :: PhiOcc join u p :: suffix` >>
  `h = front ++ StepOcc gb gn gk gu gv :: (mid ++ post) /\
    EVERY (le_retained_key_occ ctx fn key (\_. T)) (mid ++ post)` by
    (conj_tac
     >- (qpat_assum `h = pre ++ _` SUBST1_TAC >> qpat_assum `pre = ht ++ [term]` SUBST1_TAC >>
         qpat_assum `ht = front ++ g :: mid` SUBST1_TAC >> simp[Abbr `g`,Abbr `post`,GSYM APPEND_ASSOC]) >>
     qpat_assum `EVERY _ (om ++ _)` mp_tac >>
     qpat_assum `om = _` SUBST1_TAC >> simp[Abbr `post`,GSYM APPEND_ASSOC]) >>
  drule_all_then (qx_choosel_then [`m`,`V`,`visits`,`rest`] strip_assume_tac)
    (BETA_RULE le_memory_demanded_interval) >>
  drule_all_then (qx_choose_then `w` strip_assume_tac)
    (Q.INST [`mid` |-> `mid ++ post`] (BETA_RULE le_memory_retained_generation_geometry)) >>
  qpat_assum `EVERY (le_occ_keeps _ _) (mid ++ post)` (strip_assume_tac o REWRITE_RULE[EVERY_APPEND]) >>
  `le_word_kept AddrSp_Memory (w2n w) (mid ++ post)` by
    (mp_tac (Q.INST [`es` |-> `es'`,`gs` |-> `gs'`] (BETA_RULE le_used_word_kept)) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [`front`,`gb`,`gn`,`gk`,`gu`,`gv`,`mid ++ post`,
                             `tail`,`i`,`s`,`key`,`op`,`w`] mp_tac) >>
     qpat_assum `h = front ++ _` (SUBST1_TAC o SYM) >> simp[APPEND_ASSOC]) >>
  `le_word_kept AddrSp_Memory (w2n w) mid /\ le_word_kept AddrSp_Memory (w2n w) post` by
    (fs[le_word_kept_def,MEM_APPEND] >> metis_tac[]) >>
  `SUC (PRE (LENGTH front)) = LENGTH front /\ LENGTH front < LENGTH h /\
    EL (LENGTH front) h = StepOcc gb gn gk gu gv` by
    (qpat_assum `h = front ++ _` SUBST1_TAC >> simp[EL_APPEND_EQN] >>
     Cases_on `front` >> fs[]) >>
  `le_ghost_history fn PG h (TAKE (LENGTH h) gs') /\
    le_history_only_visits vs C stk fn PG h (TAKE (LENGTH h) gs')` by
    metis_tac[le_ghost_history_prefix,le_history_only_visits_prefix] >>
  drule_all_then strip_assume_tac
    (Q.INST [`es` |-> `h`,`at` |-> `LENGTH (front:le_occurrence list)`] le_ghost_step_occ_valid) >>
  `le_op_ghost AddrSp_Memory (EL (LENGTH front) gs') (w2n w) op` by
    (`inst_wf (EL gn gb.bb_instructions)` by
       metis_tac[venomExecProofsTheory.fn_inst_wf_every_bb,lookup_block_MEM,EVERY_EL] >>
     qpat_x_assum `le_transfer_generates _ _ _ op`
       (strip_assume_tac o REWRITE_RULE[loadElimTransferProvenanceTheory.le_transfer_generates_def])
     >| map (fn (opcode,ghost,extra) =>
       mp_tac (Q.INST [`inst` |-> `EL gn gb.bb_instructions`] opcode) >> simp[] >> strip_tac >>
       mp_tac (Q.INST (extra @ [`es` |-> `h`, `gs` |-> `TAKE (LENGTH (h:le_occurrence list)) gs'`,
         `ix` |-> `PRE (LENGTH (front:le_occurrence list))`, `inst` |-> `EL gn gb.bb_instructions`, `bb` |-> `gb`,
         `n` |-> `gn`, `k` |-> `gk`, `u` |-> `gu`, `v` |-> `gv`]) ghost) >>
       qpat_x_assum `eval_operand (HD _) gu = SOME w` mp_tac >> simp[EL_TAKE,EL_APPEND_EQN])
       [(le_configured_load_opcode,le_memory_mload_generator_ghost,[`x` |-> `out`]),
        (loadElimConfiguredGenerationTheory.le_configured_store_opcode,le_memory_mstore_generator_ghost,[])]) >>
  `h = ht ++ post` by
    (qpat_assum `h = pre ++ _` SUBST1_TAC >> qpat_assum `pre = ht ++ [term]` SUBST1_TAC >>
     simp[Abbr `post`,GSYM APPEND_ASSOC]) >>
  `le_op_ghost AddrSp_Memory (EL (PRE (LENGTH ht)) gs') (w2n w) op` by
    (mp_tac (Q.INST [`a` |-> `w2n (w:bytes32)`, `tail` |-> `post ++ tail`,
       `es` |-> `es'`,`gs` |-> `gs'`,`i` |-> `j`,`s` |-> `t`] le_memory_retained_ghost_suffix) >>
     `es' = ht ++ (post ++ tail)` by simp[APPEND_ASSOC] >>
     qpat_assum `ht = _` (SUBST1_TAC o SYM) >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[EVERY_APPEND]) >>
     simp[]) >>
  `ht <> [] /\ PRE (LENGTH pre) = LENGTH ht /\ SUC (PRE (LENGTH ht)) = LENGTH ht /\
    LENGTH ht < LENGTH es' /\ EL (LENGTH ht) es' = term` by
    (qpat_assum `es' = _` SUBST1_TAC >> qpat_assum `h = pre ++ _` SUBST1_TAC >>
     qpat_assum `pre = ht ++ _` SUBST1_TAC >> simp[Abbr `term`,EL_APPEND_EQN,LENGTH_NIL] >>
     fs[] >> decide_tac) >> pop_assum strip_assume_tac >>
  `EL (LENGTH ht) es' = StepOcc pb t.vs_inst_idx kt t u` by
    (qpat_assum `EL (LENGTH ht) es' = term` mp_tac >> simp[Abbr `term`]) >>
  `EL (PRE (LENGTH pre)) gs' = EL (PRE (LENGTH ht)) gs'` by
    (mp_tac (Q.INST [`es` |-> `es'`,`gs` |-> `gs'`,`bb` |-> `pb`,`m` |-> `t.vs_inst_idx`,
       `k` |-> `kt`,`u` |-> `t`,`t` |-> `u`,`ix` |-> `PRE (LENGTH (ht:le_occurrence list))`]
       le_ghost_history_ordinary_step) >>
     `is_terminator (EL t.vs_inst_idx pb.bb_instructions).inst_opcode /\
      (EL t.vs_inst_idx pb.bb_instructions).inst_opcode <> INVOKE` by
       metis_tac[venomExecProofsTheory.is_terminator_not_invoke] >> pop_assum strip_assume_tac >>
     impl_tac >- (qpat_assum `SUC (PRE (LENGTH ht)) = LENGTH ht` SUBST1_TAC >>
                  rpt conj_tac >> first_assum ACCEPT_TAC) >>
     Cases_on `EL (PRE (LENGTH ht)) gs'` >> asm_rewrite_tac[le_ghost_step_def]) >>
  `mem_word_taint (SND (EL (PRE (LENGTH ht)) gs')).t_mem (w2n w) =
    mem_word_taint (SND (EL (PRE (LENGTH h)) gs')).t_mem (w2n w)` by
    (mp_tac (Q.INST [`es` |-> `es'`,`gs` |-> `gs'`,`pre` |-> `ht`,`mid` |-> `post`,
       `a` |-> `w2n (w:bytes32)`] le_ghost_history_word_kept) >>
     qpat_assum `h = ht ++ post` (SUBST1_TAC o SYM) >> fs[EVERY_APPEND]) >>
  qexists_tac `w2n w` >> conj_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `EL (PRE (LENGTH pre)) gs' = _` SUBST1_TAC >>
  Cases_on `EL (PRE (LENGTH ht)) gs'` >> fs[le_op_ghost_def,le_space_taint_def]
QED

Triviality le_normalize_empty_dfg:
  !op. normalize_operand dfg_empty [] op = op
Proof
  Cases >> simp[normalize_operand_def, dfg_empty_def]
QED

Triviality le_nonmemory_witness_ghost:
  MEM ctx.lctx_addr_space [AddrSp_Storage; AddrSp_Transient; AddrSp_Calldata; AddrSp_Data] /\
  EVERY (o2_ptr_ok P) C.ctx_functions /\ le_configured_context ctx /\
  fn_inst_wf fn /\
  le_occ_prefix C fn s0 es i s /\ le_ghost_history fn PG es gs /\
  le_history_only_visits vs C stk fn PG es gs /\
  es = h ++ tail /\ le_occ_prefix C fn s0 h obs cut /\
  le_lattice_witness ctx sites dfg_empty key op op a h cut g mid ==>
  le_key_address_at (sites h cut) ctx.lctx_addr_space key cut = SOME a /\
  le_op_ghost ctx.lctx_addr_space (EL (PRE (LENGTH h)) gs) a op
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `le_lattice_witness _ _ _ _ _ _ _ _ _ _ _`
    (qx_choosel_then [`front`,`bb`,`n`,`k`,`u`,`post`] strip_assume_tac o
     REWRITE_RULE [loadElimHomogeneousCurrentnessTheory.le_lattice_witness_def, le_normalize_empty_dfg]) >>
  `front <> []` by
    (strip_tac >> qpat_assum `le_occ_prefix C fn s0 h obs cut`
      (mp_tac o MATCH_MP le_occ_prefix_starts_with_phi) >> gvs[]) >>
  `?j. LENGTH front = SUC j` by (Cases_on `LENGTH front` >> fs[LENGTH_NIL]) >>
  `SUC j < LENGTH es /\ EL (SUC j) es = StepOcc bb n k u post` by gvs[EL_APPEND_EQN] >>
  drule_all le_ghost_step_occ_valid >> strip_tac >>
  qabbrev_tac `inst = EL n bb.bb_instructions` >>
  `le_op_ghost ctx.lctx_addr_space (EL (SUC j) gs) a op` by
    (qpat_assum `le_transfer_generates _ _ _ _`
       (mp_tac o REWRITE_RULE [loadElimTransferProvenanceTheory.le_transfer_generates_def]) >>
     strip_tac
     >- (drule_all (Q.INST [`inst` |-> `inst`] loadElimConfiguredGenerationTheory.le_configured_load_opcode) >> strip_tac >>
         `(EL n bb.bb_instructions).inst_opcode <> INVOKE` by fs[Abbr `inst`] >>
         drule_all le_ghost_history_ordinary_step >> strip_tac >>
         Cases_on `EL j gs` >> rename1 `EL j gs = (G,tn)` >>
         mp_tac (Q.INST [`space` |-> `ctx.lctx_addr_space`, `m` |-> `n`, `k` |-> `k`,
           `fn` |-> `fn`, `t` |-> `post`, `v` |-> `out`, `w` |-> `(n2w a):bytes32`]
           le_configured_load_record) >>
         impl_tac >- gvs[Abbr `inst`] >>
         simp[wordsTheory.w2n_n2w, LESS_MOD] >> strip_tac >>
         gvs[le_ghost_step_def, le_op_ghost_def, op_prov_def, le_space_taint_def,
             is_terminator_def, step_taint_def, store_taint_def, adopt_reset_def,
             Excl "adopt_guard_def", Abbr `inst`]) >>
     `ctx.lctx_config.lc_store = SOME inst.inst_opcode` by simp[] >>
     drule_all loadElimConfiguredGenerationTheory.le_configured_store_opcode >> strip_tac >>
     `MEM inst.inst_opcode [SSTORE; TSTORE] /\ (EL n bb.bb_instructions).inst_opcode <> INVOKE` by gvs[Abbr `inst`] >>
     `inst.inst_outputs = []` by
       metis_tac[loadElimReachedStoreTheory.le_configured_store_outputs,
                 mem2varProofsTheory.fn_inst_wf_MEM, markerTheory.Abbrev_def] >>
     `frame_reachable F vs C stk PG (FST (EL j gs)) (SND (EL j gs)) fn inst u` by
       (qpat_assum `le_history_only_visits _ _ _ _ _ _ _`
          (mp_tac o Q.SPECL [`j`,`bb`,`n`,`k`,`u`,`post`] o REWRITE_RULE [le_history_only_visits_def]) >>
        simp[] >> metis_tac[frame_history_erasure, markerTheory.Abbrev_def]) >>
     drule_all le_frame_key_store_value_no_provenance >> strip_tac >>
     `op_taint (SND (EL j gs)) op SUBSET {k | k < 32}` by
       (irule taint_var_bounded_operand >> fs[le_ghost_history_def, EVERY_EL] >> metis_tac[DECIDE ``SUC n < m ==> n < m:num``]) >>
     `eval_operand addr u = SOME (n2w a)` by fs[Abbr `inst`] >>
     drule_all le_ghost_history_ordinary_step >> strip_tac >> Cases_on `EL j gs` >>
     Cases_on `op` >>
     gvs[le_ghost_step_def, le_op_ghost_def, le_space_taint_def, is_terminator_def,
         step_prov_def, op_prov_def, op_taint_def, FLOOKUP_set_prov, FLOOKUP_set_var_taint,
         step_taint_def, store_taint_def, adopt_reset_def, Excl "adopt_guard_def",
         maskedStateAlgebraTheory.key_taint_update, INTER_SUBSET_EQN, Abbr `inst`]) >>
  `le_space_taint ctx.lctx_addr_space (SND (EL (SUC j) gs)) a =
   le_space_taint ctx.lctx_addr_space (SND (EL (PRE (LENGTH h)) gs)) a` by
    (Cases_on `MEM ctx.lctx_addr_space [AddrSp_Storage; AddrSp_Transient]`
     >- (mp_tac (Q.INST [`pre` |-> `front ++ [g]`, `mid` |-> `mid`, `tail` |-> `tail`,
           `space` |-> `ctx.lctx_addr_space`, `fn` |-> `fn`] le_ghost_history_key_taint_kept) >>
         asm_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[ADD_CLAUSES, GSYM ADD1]) >>
     gvs[le_space_taint_def]) >>
  `le_ghost_history fn PG h (TAKE (LENGTH h) gs)` by metis_tac[le_ghost_history_prefix, le_occ_prefix_starts_with_phi, NOT_CONS_NIL] >>
  `LENGTH gs = LENGTH es` by fs[le_ghost_history_def] >>
  `0 < LENGTH h /\ LENGTH h <= LENGTH gs` by simp[] >>
  `LAST (TAKE (LENGTH h) gs) = EL (PRE (LENGTH h)) gs` by
    (`LENGTH (TAKE (LENGTH h) gs) = LENGTH h` by simp[LENGTH_TAKE] >>
     `TAKE (LENGTH h) gs <> []` by (strip_tac >> gvs[]) >>
     simp[LAST_EL, EL_TAKE, DECIDE ``0 < n ==> PRE n < n``]) >>
  `op_prov (FST (EL (PRE (LENGTH h)) gs)) op = op_prov (FST (EL (SUC j) gs)) op /\
   op_taint (SND (EL (PRE (LENGTH h)) gs)) op = op_taint (SND (EL (SUC j) gs)) op` by
    (namedCases_on `op` ["c", "x", "lbl"] >>
     simp[op_prov_def] >~ [`op_taint _ (Var x) = _`] >-
     (`EVERY (\q. x NOTIN le_occ_writes q) mid` by fs[EVERY_MEM] >>
     MAP_EVERY (fn th => mp_tac (Q.INST [`pre` |-> `front`, `e` |-> `g`, `suffix` |-> `mid`,
       `fn` |-> `fn`, `i` |-> `obs`, `s` |-> `cut`, `gs` |-> `TAKE (LENGTH (h:le_occurrence list)) gs`] th))
       [le_ghost_history_lookup_suffix, le_ghost_history_taint_suffix] >>
     qpat_x_assum `h = front ++ g::mid` SUBST_ALL_TAC >> simp[EL_TAKE]) >>
     simp[op_taint_def]) >>
  Cases_on `EL (SUC j) gs` >> Cases_on `EL (PRE (LENGTH h)) gs` >> gvs[le_op_ghost_def]
QED

val le_shape = “\fn. wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  first_block_no_phi fn /\ le_reachable_ssa fn”;

val le_roots = “\fn R. FINITE R /\ affine_pointer_ops fn R /\
  (!inst out rest.
    MEM inst (fn_insts fn) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok fn R”;

Theorem le_frozen_lattice_ghost_sound_nonmemory:
  ^le_shape original /\ ^le_roots original R /\
  fn_entry_state original s0 /\ le_sites_at ex C original s0 /\
  o2_ptr_ok P original /\ EVERY (o2_ptr_ok P) C.ctx_functions /\
  le_configured_context ctx /\ ctx.lctx_addr_space <> AddrSp_Memory /\
  ctx.lctx_dfg = dfg_build_function original /\
  ctx.lctx_bp = bp_analyze (cfg_analyze original) original /\
  wf_alias_sets ctx.lctx_aliases /\
  le_occ_prefix C original s0 es i s /\ le_ghost_history original PG es gs /\
  le_history_only_visits vs C stk original PG es gs ==>
  le_frozen_lattice_ghost_sound C original original
    (le_occ_site ctx.lctx_dfg original)
    (\h _. le_trace_key_demand ex C original s0 ctx (LENGTH (le_occ_visits h)))
    ctx.lctx_addr_space (load_analyze ctx original) s0 es gs
Proof
  simp[] >> strip_tac >>
  `fn_entry_label original = SOME s0.vs_current_bb` by fs[fn_entry_state_def] >>
  `ssa_form original` by metis_tac[loadElimReachableSSATheory.le_reachable_ssa_unique] >>
  qpat_assum `non_mem_addr_ok _ _` (assume_tac o CONV_RULE (DEPTH_CONV BETA_CONV) o
    REWRITE_RULE [o2DynRootsDefsTheory.non_mem_addr_ok_def, LET_THM]) >>
  `MEM ctx.lctx_addr_space [AddrSp_Storage; AddrSp_Transient; AddrSp_Calldata; AddrSp_Data]` by
    (mp_tac (Q.INST [`inst` |-> `i with inst_opcode := ctx.lctx_config.lc_load`]
      loadElimConfiguredGenerationTheory.le_configured_load_opcode) >> simp[] >> metis_tac[]) >>
  PURE_REWRITE_TAC[le_frozen_lattice_ghost_sound_def] >> BETA_TAC >>
  rpt conj_tac >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS)
  >- (rename1 `le_occ_prefix C original s0 h reader cut` >>
      `n = cut.vs_inst_idx` by metis_tac[optionTheory.SOME_11, DECIDE ``x = y ==> z = x - y + n ==> n = z``] >>
      qpat_x_assum `n = cut.vs_inst_idx` SUBST_ALL_TAC >>
      drule_all le_nonmemory_singleton_witness >>
      disch_then (qspec_then `le_occ_site ctx.lctx_dfg original` strip_assume_tac) >>
      drule_all le_nonmemory_witness_ghost >> metis_tac[])
  >- (rename1 `le_occ_prefix C original s0 h reader cut` >>
      `n = cut.vs_inst_idx` by metis_tac[optionTheory.SOME_11, DECIDE ``x = y ==> z = x - y + n ==> n = z``] >>
      qpat_x_assum `n = cut.vs_inst_idx` SUBST_ALL_TAC >>
      drule_all le_nonmemory_join_witness >>
      disch_then (qspec_then `le_occ_site ctx.lctx_dfg original` strip_assume_tac) >>
      Cases_on `MEM ctx.lctx_addr_space [AddrSp_Storage; AddrSp_Transient]`
      >- (`es = (pre ++ PhiOcc join u p :: suffix) ++ tail` by metis_tac[] >>
          `le_space_taint ctx.lctx_addr_space (SND (EL (PRE (LENGTH pre)) gs)) a =
           le_space_taint ctx.lctx_addr_space (SND (EL (PRE (LENGTH h)) gs)) a` by
            (mp_tac (Q.INST [`es` |-> `es`, `gs` |-> `gs`, `mid` |-> `PhiOcc join u p :: suffix`,
               `fn` |-> `original`, `space` |-> `ctx.lctx_addr_space`,
               `i` |-> `i`, `s` |-> `s`] le_ghost_history_key_taint_kept) >>
             impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
             qpat_assum `h = _` (SUBST1_TAC o SYM) >> simp[]) >>
          gs[optionTheory.OPTION_MAP_DEF]) >>
      gs[optionTheory.OPTION_MAP_DEF, le_space_taint_def]) >>
  rename1 `le_occ_prefix C original s0 h i' s'` >>
  `le_occ_prefix C original s0 (pre ++ PhiOcc bb u p :: suffix) i' s'` by metis_tac[] >>
  drule_all loadElimOccurrencePredecessorTheory.le_occ_prefix_phi_predecessor >> strip_tac >>
  `t.vs_current_bb = pred` by metis_tac[venomExecPropsTheory.lookup_block_label, optionTheory.SOME_11] >>
  `FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx original)
      t.vs_current_bb t.vs_inst_idx)) key = SOME [op]` by
    (irule loadElimExitCurrentnessTheory.le_occ_prefix_exit_singleton_lookup >>
     metis_tac[loadElimBoundaryProvenanceTheory.le_analyze_accumulating_fixpoint]) >>
  drule_all le_nonmemory_singleton_witness >>
  disch_then (qspec_then `le_occ_site ctx.lctx_dfg original` strip_assume_tac) >>
  `j = EL t.vs_inst_idx prev.bb_instructions /\ inst_wf j` by
    metis_tac[le_occ_prefix_active, le_active_inst_lookup, optionTheory.SOME_11,
              simplifyCfgSimToolsTheory.active_inst_wf] >>
  drule_all le_lattice_witness_terminator >> strip_tac >>
  `es = front ++ ([StepOcc prev t.vs_inst_idx k t u] ++ PhiOcc bb u p :: suffix ++ tail)` by
    asm_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
  drule_all le_nonmemory_witness_ghost >> strip_tac >>
  `SUC (PRE (LENGTH front)) = LENGTH front /\ PRE (LENGTH pre) = LENGTH front` by
    (imp_res_tac le_occ_prefix_starts_with_phi >> simp[]) >>
  `LENGTH front < LENGTH es /\ EL (LENGTH front) es = StepOcc prev t.vs_inst_idx k t u` by
    simp[EL_APPEND_EQN] >>
  `EL (LENGTH front) gs = EL (PRE (LENGTH front)) gs` by
    (`is_terminator (EL t.vs_inst_idx prev.bb_instructions).inst_opcode /\
      (EL t.vs_inst_idx prev.bb_instructions).inst_opcode <> INVOKE` by
       metis_tac[venomExecProofsTheory.is_terminator_not_invoke] >> pop_assum strip_assume_tac >>
     mp_tac (Q.INST [`ix` |-> `PRE (LENGTH (front:le_occurrence list))`, `fn` |-> `original`,
       `es` |-> `es`, `gs` |-> `gs`, `bb` |-> `prev`, `m` |-> `t.vs_inst_idx`,
       `u` |-> `t`, `t` |-> `u`] le_ghost_history_ordinary_step) >>
     impl_tac >- (qpat_assum `SUC (PRE (LENGTH front)) = LENGTH front` SUBST1_TAC >>
                  rpt conj_tac >> first_assum ACCEPT_TAC) >>
     Cases_on `EL (PRE (LENGTH front)) gs` >> asm_rewrite_tac[le_ghost_step_def]) >>
  `le_key_address_at (le_occ_site ctx.lctx_dfg original pre u) ctx.lctx_addr_space key u = SOME a` by
    (qpat_assum `le_lattice_witness _ _ _ _ _ _ _ _ u _ _`
       (mp_tac o REWRITE_RULE [loadElimHomogeneousCurrentnessTheory.le_lattice_witness_def]) >>
     qpat_assum `pre = _` SUBST1_TAC >> metis_tac[]) >>
  qexists_tac `a` >> metis_tac[]
QED
