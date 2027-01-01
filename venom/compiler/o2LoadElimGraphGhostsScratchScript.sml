Theory o2LoadElimGraphGhostsScratch
Ancestors
  loadElimRoundHistory loadElimFrozenLattice loadElimCopyGraph loadElimOccurrence
  loadElimSingletonAvailability loadElimAssignSemantics loadElimConfiguredGeneration
  loadElimKeyReadOperational loadElimReachedNormalize loadElimDefs loadElimSites
  loadElimLastWriter o1PassLift cfgTransformProofs cfgTransform
  mem2varBlockSimHelpers loadElimKeyRead
  frameExecutionHistory frameRelocationTaintBounds ptrDiscipline o1FrameLockstep o2Keep2Step
  venomWf venomWfProps venomFnInstsProofs venomInst venomExecProps passSharedDefs
  dfgAnalysisProps dfgDefs list rich_list arithmetic finite_map pred_set words

Definition unstopped_at_def:
  unstopped_at vs C fn i t <=>
    ?stk PG G tn.
      frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
        vs C stk PG G tn fn i t /\
      ~decode_stop G tn fn t
End

(* What the site obligations still leave out. *)
Definition le_excused_def:
  le_excused vs C fn i t <=>
    in_revert_forward fn t \/
    decode_read_at fn i t /\ ~unstopped_at vs C fn i t
End

Theorem le_excused_mem_check_exempt:
  le_excused vs C fn i t ==> mem_check_exempt fn i t
Proof
  simp[le_excused_def, contextCodegenRelTheory.mem_check_exempt_def] >> metis_tac[]
QED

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

Theorem le_round_singleton_copy_ghosts_add:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  fn_entry_label fn = fn_entry_label original /\ fn_cfg_edge fn = fn_cfg_edge original /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\ fn_entry_state fn s0 /\
  le_occ_prefix C fn s0 es j s /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  result = load_analyze ctx original /\
  le_ghost_history fn PG es gs /\
  le_frozen_lattice_ghost_sound C original fn (le_occ_site ctx.lctx_dfg fn)
    (\h _. le_trace_key_demand ex C original s0 ctx (LENGTH (le_occ_visits h)))
    ctx.lctx_addr_space result s0 es gs /\
  names = set (fn_all_vars original) UNION set (fn_all_vars fn) /\
  MEM b fn.fn_blocks /\ lookup_block b.bb_label original.fn_blocks = SOME ob /\
  n < LENGTH ob.bb_instructions /\ k < LENGTH b.bb_instructions /\
  k = LENGTH b.bb_instructions - LENGTH ob.bb_instructions + n /\
  inst = EL k b.bb_instructions /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  le_copy_graph_ghosts graph es gs /\
  le_phi_sink_graph graph live names rename /\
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
  strip_tac >>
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
  strip_tac >>
  `u.vs_current_bb = b.bb_label` by metis_tac[lookup_block_label] >>
  `LENGTH pre = SUC ix` by fs[Abbr `pre`, LENGTH_TAKE_EQ, MIN_DEF] >>
  `pre <> [] /\ PRE (LENGTH pre) = ix` by (Cases_on `pre` >> fs[]) >>
  `?a. le_key_address_at (le_occ_site ctx.lctx_dfg fn pre u)
       ctx.lctx_addr_space key u = SOME a /\
       le_op_ghost ctx.lctx_addr_space (EL ix gs) a op` by
    (qpat_assum `le_frozen_lattice_ghost_sound _ _ _ _ _ _ _ _ _ _`
       (mp_tac o CONJUNCT1 o BETA_RULE o REWRITE_RULE [le_frozen_lattice_ghost_sound_def]) >>
     disch_then (qspecl_then [`pre`, `StepOcc b k fuel u t :: suffix`, `inst`, `u`,
       `b`, `ob`, `n`, `key`, `op`] mp_tac) >>
     simp[] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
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
  le_ghost_history fn PG es gs /\ le_ghost_visits vs C stk fn PG es gs /\
  le_frozen_lattice_ghost_sound C original fn (le_occ_site ctx.lctx_dfg fn)
    (\h _. le_trace_key_demand ex C original s0 ctx (LENGTH (le_occ_visits h)))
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
  disch_then (map_every assume_tac o CONJUNCTS) >>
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
    rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED
