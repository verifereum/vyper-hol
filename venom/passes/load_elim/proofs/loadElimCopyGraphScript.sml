Theory loadElimCopyGraph
Ancestors
  loadElimDefs loadElimOccurrence loadElimReachableSSA loadElimReachableNormalize
  loadElimNormalizeAvailability loadElimKeyShapeInvariant
  loadElimActionFreshness
  passSharedDefs simplifyCfgLabelProps dfgAnalysisProps dfgDefs venomWf venomWfProps
  loadElimBPEmpty loadElimKeyReadOperational basePtrDefs loadElimAssignSemantics
  loadElimRootDominance concretizeAnalysisScan basePtrConvergenceTransfer
  cfgTransform cfgTransformProofs venomFnInstsProofs venomExecProps venomState venomInst
  finite_map list pred_set

Definition le_load_copy_graph_def:
  le_load_copy_graph ctx fn graph <=>
    !v d. FLOOKUP graph.dfg_defs v = SOME d ==>
      FLOOKUP (dfg_build_function fn).dfg_defs v = SOME d \/
      ?bb n op.
        MEM bb fn.fn_blocks /\ n < LENGTH bb.bb_instructions /\
        (EL n bb.bb_instructions).inst_opcode = ctx.lctx_config.lc_load /\
        (EL n bb.bb_instructions).inst_outputs = [v] /\
        FLOOKUP (dfg_build_function fn).dfg_defs v = SOME (EL n bb.bb_instructions) /\
        d = mk_assign_inst (EL n bb.bb_instructions) op /\
        (!u. op = Var u /\ fn_reachable fn bb.bb_label ==>
          def_available_at fn bb (SOME (EL n bb.bb_instructions)) u)
End

Definition le_copy_graph_sound_def:
  le_copy_graph_sound graph (es : le_occurrence list) <=>
    !bb n fuel u t v op.
      MEM (StepOcc bb n fuel u t) es /\
      FLOOKUP graph.dfg_defs v = SOME (mk_assign_inst (EL n bb.bb_instructions) op) /\
      (EL n bb.bb_instructions).inst_outputs = [v] ==>
      lookup_var v t = eval_operand op u
End

Theorem le_copy_graph_sound_subset:
  le_copy_graph_sound graph es /\ (!e. MEM e sub ==> MEM e es) ==>
  le_copy_graph_sound graph sub
Proof
  simp[le_copy_graph_sound_def] >> metis_tac[]
QED

Theorem le_copy_graph_sound_build:
  wf_function fn /\ le_occ_prefix C fn s0 es i s ==>
  le_copy_graph_sound (dfg_build_function fn) es
Proof
  strip_tac >> simp[le_copy_graph_sound_def] >> rpt strip_tac >>
  qabbrev_tac `di = EL n bb.bb_instructions` >>
  `le_occ_valid C fn (StepOcc bb n fuel u t)` by metis_tac[le_occ_prefix_member] >>
  fs[le_occ_valid_def] >>
  `MEM di (fn_insts fn)` by
    (irule MEM_fn_insts >> qexists_tac `bb` >>
     simp[Abbr `di`, EL_MEM] >> metis_tac[lookup_block_MEM]) >>
  `dfg_get_def (dfg_build_function fn) v = SOME (mk_assign_inst di op)` by
    simp[dfg_get_def_def] >>
  drule dfg_build_function_correct >> strip_tac >>
  `(mk_assign_inst di op).inst_id = di.inst_id` by simp[mk_assign_inst_def] >>
  `mk_assign_inst di op = di` by
    metis_tac[fn_insts_id_unique, wf_function_def] >>
  `di.inst_opcode = ASSIGN /\ di.inst_operands = [op]` by
    (qpat_x_assum `mk_assign_inst _ _ = _` mp_tac >>
     simp[mk_assign_inst_def, instruction_component_equality]) >>
  `step_inst fuel C di u = OK t` by gvs[Abbr `di`] >>
  drule_all le_step_assign_result >> strip_tac >>
  simp[lookup_var_def, update_var_def, FLOOKUP_UPDATE]
QED

Theorem le_copy_graph_sound_add:
  wf_function fn /\ le_occ_prefix C fn s0 es j s /\
  le_copy_graph_sound graph es /\ MEM i (fn_insts fn) /\ i.inst_outputs = [v] /\
  (!bb n fuel u t. MEM (StepOcc bb n fuel u t) es /\
    EL n bb.bb_instructions = i ==> lookup_var v t = eval_operand op u) ==>
  le_copy_graph_sound (dfg_add_defs graph [v] (mk_assign_inst i op)) es
Proof
  strip_tac >> simp[le_copy_graph_sound_def, dfg_add_defs_def, FLOOKUP_UPDATE] >>
  rpt gen_tac >> IF_CASES_TAC >> simp[]
  >- (strip_tac >>
      rename1 `MEM (StepOcc bb n fuel u t) es` >>
      qabbrev_tac `di = EL n bb.bb_instructions` >>
      `le_occ_valid C fn (StepOcc bb n fuel u t)` by metis_tac[le_occ_prefix_member] >>
      fs[le_occ_valid_def] >>
      `MEM di (fn_insts fn)` by
        (irule MEM_fn_insts >> qexists_tac `bb` >>
         simp[Abbr `di`, EL_MEM] >> metis_tac[lookup_block_MEM]) >>
      `i.inst_id = di.inst_id` by
        (qpat_x_assum `mk_assign_inst _ _ = mk_assign_inst _ _` mp_tac >>
         simp[mk_assign_inst_def, instruction_component_equality]) >>
      `i = di` by metis_tac[fn_insts_id_unique, wf_function_def] >>
      gvs[mk_assign_inst_def, instruction_component_equality] >> metis_tac[]) >>
  fs[le_copy_graph_sound_def] >> metis_tac[]
QED

Theorem le_copy_graph_source_available:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_load_copy_graph ctx fn graph /\
  FLOOKUP graph.dfg_defs v = SOME copied /\ copied.inst_opcode = ASSIGN /\
  copied.inst_operands = [Var w] /\ def_available_at fn bb point v ==>
  def_available_at fn bb point w
Proof
  strip_tac >>
  `ssa_form fn` by metis_tac[le_reachable_ssa_unique] >>
  fs[le_load_copy_graph_def] >> first_x_assum drule >> strip_tac
  >- (`dfg_get_def (dfg_build_function fn) v = SOME copied` by simp[dfg_get_def_def] >>
      drule dfg_build_function_correct >> strip_tac >>
      `?db. MEM db fn.fn_blocks /\ MEM copied db.bb_instructions` by
        (fs[fn_insts_def, fn_insts_blocks_mem] >> metis_tac[]) >>
      `fn_reachable fn db.bb_label` by
        (irule le_available_definition_reachable >> metis_tac[]) >>
      `def_available_at fn db (SOME copied) w` by
        (irule le_reachable_ssa_ordinary_available >> simp[]) >>
      irule le_available_via_definition >> metis_tac[]) >>
  fs[mk_assign_inst_def] >>
  `MEM (EL n bb'.bb_instructions) bb'.bb_instructions` by simp[EL_MEM] >>
  `fn_reachable fn bb'.bb_label` by
    metis_tac[le_available_definition_reachable, MEM] >>
  irule le_available_via_definition >> simp[] >>
  qexistsl [`bb'`, `EL n bb'.bb_instructions`, `v`] >> fs[]
QED

Theorem le_copy_graph_normalize_available:
  !graph visited op v.
    wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
    le_load_copy_graph ctx fn graph /\
    (!u. op = Var u ==> def_available_at fn bb point u) /\
    normalize_operand graph visited op = Var v ==>
    def_available_at fn bb point v
Proof
  recInduct normalize_operand_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      Cases_on `MEM v visited` >- gvs[Once normalize_operand_def] >>
      Cases_on `FLOOKUP dfg.dfg_defs v` >- gvs[Once normalize_operand_def] >>
      rename1 `FLOOKUP dfg.dfg_defs v = SOME copied` >>
      reverse (Cases_on `copied.inst_opcode = ASSIGN`) >- gvs[Once normalize_operand_def] >>
      Cases_on `copied.inst_operands` >- gvs[Once normalize_operand_def] >>
      Cases_on `t` >> gvs[Once normalize_operand_def] >>
      `normalize_operand dfg (v::visited) h = Var v'` by
        (qpat_x_assum `normalize_operand _ visited _ = _` mp_tac >>
         simp[Once normalize_operand_def]) >>
      first_x_assum irule >> simp[] >> rpt strip_tac >> gvs[] >>
      irule le_copy_graph_source_available >> metis_tac[]) >>
  simp[normalize_operand_def]
QED

Triviality le_copy_graph_allocation_stop:
  normalize_operand graph visited (Var u) = Var v /\
  MEM (Ptr (Allocation aid) off) (bp_get_ptrs bp v) /\
  (!x. bp_get_ptrs bp x <> [] ==>
    dfg_get_def graph x = dfg_get_def (dfg_build_function fn) x) /\
  (case dfg_get_def graph u of NONE => T
   | SOME di => di.inst_opcode <> ASSIGN \/ LENGTH di.inst_operands <> 1) ==>
  normalize_operand (dfg_build_function fn) visited (Var u) = Var v /\
  ?x. Var u = Var x /\ bp_get_ptrs bp x = bp_get_ptrs bp v
Proof
  Cases_on `dfg_get_def graph u` >> strip_tac
  >- (`v = u` by
        (qpat_x_assum `normalize_operand graph _ _ = _` mp_tac >>
         simp[Once normalize_operand_def, GSYM dfg_get_def_def]) >>
      `bp_get_ptrs bp u <> []` by metis_tac[MEM] >>
      `dfg_get_def (dfg_build_function fn) u = NONE` by metis_tac[] >>
      simp[Once normalize_operand_def, GSYM dfg_get_def_def]) >>
  rename1 `dfg_get_def graph u = SOME di` >>
  `di.inst_opcode <> ASSIGN \/ LENGTH di.inst_operands <> 1` by fs[] >>
  `v = u` by
    (qpat_x_assum `normalize_operand graph _ _ = _` mp_tac >>
     simp[Once normalize_operand_def, GSYM dfg_get_def_def] >>
     Cases_on `di.inst_operands` >> fs[] >> Cases_on `t` >> fs[]) >>
  `bp_get_ptrs bp u <> []` by metis_tac[MEM] >>
  `dfg_get_def (dfg_build_function fn) u = SOME di` by metis_tac[] >>
  simp[Once normalize_operand_def, GSYM dfg_get_def_def] >>
  Cases_on `di.inst_operands` >> fs[] >> Cases_on `t` >> fs[]
QED

Theorem le_copy_graph_normalize_allocation:
  !graph visited op v.
    wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
    MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\ fn_reachable fn bb.bb_label /\
    bp = bp_analyze (cfg_analyze fn) fn /\ le_load_copy_graph ctx fn graph /\
    (!u. bp_get_ptrs bp u <> [] ==>
      dfg_get_def graph u = dfg_get_def (dfg_build_function fn) u) /\
    (!u. op = Var u ==> def_available_at fn bb (SOME i) u) /\
    (!u src di.
      def_available_at fn bb (SOME i) u /\
      FLOOKUP graph.dfg_defs u = SOME di /\ di.inst_opcode = ASSIGN /\
      di.inst_operands = [Var src] /\
      dfg_get_def (dfg_build_function fn) u <> SOME di ==>
      !off. ~MEM (Ptr (Allocation aid) off) (bp_get_ptrs bp src)) /\
    normalize_operand graph visited op = Var v /\
    MEM (Ptr (Allocation aid) off) (bp_get_ptrs bp v) ==>
    normalize_operand (dfg_build_function fn) visited op = Var v /\
    ?u. op = Var u /\ bp_get_ptrs bp u = bp_get_ptrs bp v
Proof
  recInduct normalize_operand_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      Cases_on `MEM v visited`
      >- (gvs[Once normalize_operand_def] >> simp[Once normalize_operand_def]) >>
      Cases_on `FLOOKUP dfg.dfg_defs v`
      >- (match_mp_tac (Q.INST [`graph` |-> `dfg`, `bp` |-> `bp`,
          `aid` |-> `aid`, `off` |-> `off`] le_copy_graph_allocation_stop) >>
          simp[dfg_get_def_def]) >>
      rename1 `FLOOKUP dfg.dfg_defs v = SOME di` >>
      reverse (Cases_on `di.inst_opcode = ASSIGN`)
      >- (match_mp_tac (Q.INST [`graph` |-> `dfg`, `bp` |-> `bp`,
          `aid` |-> `aid`, `off` |-> `off`] le_copy_graph_allocation_stop) >>
          simp[dfg_get_def_def]) >>
      Cases_on `di.inst_operands`
      >- (match_mp_tac (Q.INST [`graph` |-> `dfg`, `bp` |-> `bp`,
          `aid` |-> `aid`, `off` |-> `off`] le_copy_graph_allocation_stop) >>
          simp[dfg_get_def_def]) >>
      reverse (Cases_on `t`)
      >- (match_mp_tac (Q.INST [`graph` |-> `dfg`, `bp` |-> `bp`,
          `aid` |-> `aid`, `off` |-> `off`] le_copy_graph_allocation_stop) >>
          simp[dfg_get_def_def]) >>
      `normalize_operand dfg visited (Var v) = normalize_operand dfg (v::visited) h` by
        (SIMP_TAC (srw_ss()) [Once normalize_operand_def] >> simp[]) >>
      qpat_assum `normalize_operand dfg visited (Var v) = normalize_operand dfg (v::visited) h`
        (fn eq => qpat_x_assum `normalize_operand dfg visited (Var v) = Var _`
           (assume_tac o REWRITE_RULE [eq])) >>
      Cases_on `h`
      >- (qpat_x_assum `normalize_operand dfg (v::visited) (Lit _) = Var _` mp_tac >>
          simp[Once normalize_operand_def])
      >- suspend "assign" >>
      qpat_x_assum `normalize_operand dfg (v::visited) (Label _) = Var _` mp_tac >>
      simp[Once normalize_operand_def]) >>
  simp[normalize_operand_def]
QED

Resume le_copy_graph_normalize_allocation[assign]:
  rename1 `di.inst_operands = [Var src]` >>
  rename1 `normalize_operand dfg (v::visited) (Var src) = Var dst` >>
  `def_available_at fn bb (SOME i) v` by metis_tac[] >>
  `def_available_at fn bb (SOME i) src` by
    (irule le_copy_graph_source_available >> metis_tac[]) >>
  `normalize_operand (dfg_build_function fn) (v::visited) (Var src) = Var dst /\
   ?u. Var src = Var u /\ bp_get_ptrs bp u = bp_get_ptrs bp dst` by
    (first_x_assum (qspecl_then [`di`, `Var src`, `[]`] mp_tac) >>
     impl_tac >- simp[] >> disch_then (qspec_then `dst` mp_tac) >> gvs[] >> metis_tac[]) >>
  `dfg_get_def (dfg_build_function fn) v = SOME di` by metis_tac[] >>
  `di.inst_outputs = [v]` by
    (drule dfg_build_function_correct >> strip_tac >>
     `inst_wf di` by (qpat_x_assum `fn_inst_wf fn` mp_tac >> simp[fn_inst_wf_def] >> metis_tac[fn_insts_mem_block]) >>
     fs[inst_wf_def] >> Cases_on `di.inst_outputs` >> gvs[] >>
     Cases_on `t` >> gvs[]) >>
  conj_tac
  >- (fs[dfg_get_def_def] >> simp[Once normalize_operand_def]) >>
  `ssa_form fn` by metis_tac[le_reachable_ssa_unique] >>
  metis_tac[le_bp_available_assign_ptrs]
QED
Finalise le_copy_graph_normalize_allocation

Theorem le_copy_graph_output_source_available:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_load_copy_graph ctx fn graph /\
  MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\ fn_reachable fn bb.bb_label /\
  MEM v i.inst_outputs /\ FLOOKUP graph.dfg_defs v = SOME copied /\
  copied.inst_opcode = ASSIGN /\ copied.inst_operands = [Var w] ==>
  def_available_at fn bb (SOME i) w
Proof
  strip_tac >>
  `ssa_form fn` by metis_tac[le_reachable_ssa_unique] >>
  fs[le_load_copy_graph_def] >> first_x_assum drule >> strip_tac
  >- (`dfg_get_def (dfg_build_function fn) v = SOME copied` by simp[dfg_get_def_def] >>
      drule dfg_build_function_correct >> strip_tac >>
      `?db. MEM db fn.fn_blocks /\ MEM copied db.bb_instructions` by
        (fs[fn_insts_def, fn_insts_blocks_mem] >> metis_tac[]) >>
      `copied = i` by metis_tac[ssa_form_output_unique] >>
      irule le_reachable_ssa_ordinary_available >> gvs[]) >>
  `MEM (EL n bb'.bb_instructions) bb'.bb_instructions` by simp[EL_MEM] >>
  `EL n bb'.bb_instructions = i` by metis_tac[ssa_form_output_unique, MEM] >>
  `bb' = bb` by metis_tac[wf_function_instruction_block] >>
  gvs[mk_assign_inst_def]
QED

Theorem le_copy_graph_normalize_output_available:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_load_copy_graph ctx fn graph /\
  MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\ fn_reachable fn bb.bb_label /\
  MEM v i.inst_outputs /\ normalize_operand graph [] (Var v) = Var w ==>
  MEM w i.inst_outputs \/ def_available_at fn bb (SOME i) w
Proof
  strip_tac >> Cases_on `FLOOKUP graph.dfg_defs v` >- gvs[Once normalize_operand_def] >>
  rename1 `FLOOKUP graph.dfg_defs v = SOME copied` >>
  reverse (Cases_on `copied.inst_opcode = ASSIGN`) >- gvs[Once normalize_operand_def] >>
  Cases_on `copied.inst_operands` >- gvs[Once normalize_operand_def] >>
  Cases_on `t` >> gvs[Once normalize_operand_def] >>
  rename1 `copied.inst_operands = [src]` >>
  disj2_tac >> irule le_copy_graph_normalize_available >> simp[] >>
  qexistsl [`ctx`, `graph`, `src`, `[v]`] >> simp[] >>
  rpt strip_tac >> gvs[] >>
  irule le_copy_graph_output_source_available >> metis_tac[]
QED

Definition le_phi_sink_graph_def:
  le_phi_sink_graph graph live names rename <=>
  (!v. v IN names /\ rename v = v ==>
    FLOOKUP live.dfg_defs v = FLOOKUP graph.dfg_defs v) /\
  (!v. v IN names /\ rename v <> v ==>
    (!d. FLOOKUP graph.dfg_defs v = SOME d ==> d.inst_opcode <> ASSIGN) /\
    rename v NOTIN names /\
    (?d. FLOOKUP live.dfg_defs v = SOME d /\ d.inst_opcode = ASSIGN /\
      d.inst_operands = [Var (rename v)]) /\
    (!d. FLOOKUP live.dfg_defs (rename v) = SOME d ==> d.inst_opcode <> ASSIGN)) /\
  (!v w d. v IN names /\ FLOOKUP graph.dfg_defs v = SOME d /\
    d.inst_opcode = ASSIGN /\ d.inst_operands = [Var w] ==> w IN names)
End

Theorem le_phi_sink_graph_build:
  set (fn_all_vars fn) SUBSET names ==>
  le_phi_sink_graph (dfg_build_function fn) (dfg_build_function fn) names (\v. v)
Proof
  simp[le_phi_sink_graph_def, SUBSET_DEF] >> rpt strip_tac >>
  `dfg_get_def (dfg_build_function fn) v = SOME d` by simp[dfg_get_def_def] >>
  drule dfg_build_function_correct >> strip_tac >>
  fs[fn_insts_def, fn_insts_blocks_mem] >>
  `MEM (Var w) d.inst_operands` by simp[] >>
  metis_tac[inst_operand_var_in_fn_all_vars]
QED

Theorem le_copy_graph_normalize_phi_sinks:
  !graph visited op.
  le_phi_sink_graph graph live names rename /\
  EVERY (\v. v IN names /\ rename v = v) visited /\
  (!v. op = Var v ==> v IN names) ==>
  normalize_operand live visited op =
    (case normalize_operand graph visited op of Var v => Var (rename v) | a => a) /\
  (!v. normalize_operand graph visited op = Var v ==> v IN names)
Proof
  recInduct normalize_operand_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> strip_tac >>
      qpat_x_assum `!w. Var v = Var w ==> _`
        (fn th => assume_tac (MATCH_MP (Q.SPEC `v` th) (REFL ``Var v``))) >>
      Cases_on `rename v = v`
      >- suspend "common"
      >> suspend "sink")
  >> simp[normalize_operand_def]
QED

Resume le_copy_graph_normalize_phi_sinks[common]:
  `FLOOKUP live.dfg_defs v = FLOOKUP dfg.dfg_defs v` by
    (fs[le_phi_sink_graph_def] >> metis_tac[]) >>
  Cases_on `MEM v visited`
  >- (simp[Once normalize_operand_def] >> simp[Once normalize_operand_def] >>
      simp[Once normalize_operand_def]) >>
  Cases_on `FLOOKUP dfg.dfg_defs v`
  >- (simp[Once normalize_operand_def] >> simp[Once normalize_operand_def] >>
      simp[Once normalize_operand_def]) >>
  rename1 `FLOOKUP dfg.dfg_defs v = SOME d` >>
  reverse (Cases_on `d.inst_opcode = ASSIGN`)
  >- (simp[Once normalize_operand_def] >> simp[Once normalize_operand_def] >>
      simp[Once normalize_operand_def]) >>
  Cases_on `d.inst_operands`
  >- (simp[Once normalize_operand_def] >> simp[Once normalize_operand_def] >>
      simp[Once normalize_operand_def]) >>
  reverse (Cases_on `t`)
  >- (simp[Once normalize_operand_def] >> simp[Once normalize_operand_def] >>
      simp[Once normalize_operand_def]) >>
  rename1 `d.inst_operands = [src]` >>
  qpat_x_assum `!inst op tail. _ ==> _`
    (qspecl_then [`d`, `src`, `[]`] mp_tac) >>
  impl_tac >- simp[] >>
  impl_tac
  >- (simp[] >> rpt strip_tac >> fs[le_phi_sink_graph_def] >> metis_tac[]) >>
  strip_tac >>
  `normalize_operand live visited (Var v) = normalize_operand live (v::visited) src` by
    simp[Once normalize_operand_def] >>
  `normalize_operand dfg visited (Var v) = normalize_operand dfg (v::visited) src` by
    simp[Once normalize_operand_def] >>
  asm_rewrite_tac[]
QED

Resume le_copy_graph_normalize_phi_sinks[sink]:
  qpat_x_assum `le_phi_sink_graph _ _ _ _`
    (assume_tac o REWRITE_RULE [le_phi_sink_graph_def]) >>
  RULE_L_ASSUM_TAC CONJUNCTS >>
  qpat_x_assum `!v. v IN names /\ rename v <> v ==> _` (qspec_then `v` mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  `~MEM v visited /\ ~MEM (rename v) (v::visited)` by
    (fs[EVERY_MEM] >> metis_tac[]) >>
  `normalize_operand dfg visited (Var v) = Var v` by
    (Cases_on `FLOOKUP dfg.dfg_defs v` >> fs[Once normalize_operand_def]) >>
  simp[Once normalize_operand_def] >>
  Cases_on `FLOOKUP live.dfg_defs (rename v)` >> simp[Once normalize_operand_def]
QED
Finalise le_copy_graph_normalize_phi_sinks

Theorem le_copy_graph_phi_sink_equiv:
  le_phi_sink_graph graph live names rename /\ INJ rename names UNIV /\
  (!v. a = Var v ==> v IN names) /\ (!v. b = Var v ==> v IN names) ==>
  (normalize_operand live [] a = normalize_operand live [] b <=>
   normalize_operand graph [] a = normalize_operand graph [] b)
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`graph`, `[]`, `a`] le_copy_graph_normalize_phi_sinks) >>
  impl_tac >- simp[] >> strip_tac >>
  mp_tac (Q.SPECL [`graph`, `[]`, `b`] le_copy_graph_normalize_phi_sinks) >>
  impl_tac >- simp[] >> strip_tac >>
  Cases_on `normalize_operand graph [] a` >>
  Cases_on `normalize_operand graph [] b` >>
  fs[INJ_DEF] >> metis_tac[]
QED

Theorem le_copy_graph_phi_sink_store_test:
  le_phi_sink_graph graph live names rename /\ INJ rename names UNIV /\
  (!v. value = Var v ==> v IN names) /\
  (!v. MEM (Var v) vs ==> v IN names) /\
  EVERY (\a. case (a,value) of
    (Var _,Var _) => normalize_operand live [] a = normalize_operand live [] value
    | _ => a = value) vs ==>
  EVERY (\a. normalize_operand graph [] a = normalize_operand graph [] value) vs
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  qpat_x_assum `!a. MEM a vs ==> _` (qspec_then `a` mp_tac) >> simp[] >>
  Cases_on `a` >> Cases_on `value` >> gvs[] >>
  rename1 `normalize_operand live [] (Var u) = normalize_operand live [] (Var v) ==> _` >>
  mp_tac (Q.INST [`a` |-> `Var u`, `b` |-> `Var v`] le_copy_graph_phi_sink_equiv) >>
  simp[] >> metis_tac[]
QED

Theorem le_phi_sink_graph_singleton:
  le_phi_sink_graph graph live names rename /\
  v IN names /\ rename v = v /\ (!w. op = Var w ==> w IN names) ==>
  le_phi_sink_graph (dfg_add_defs graph [v] (mk_assign_inst i op))
    (dfg_add_defs live [v] (mk_assign_inst i op)) names rename
Proof
  rw[le_phi_sink_graph_def] >>
  gvs[dfg_add_defs_def, FLOOKUP_UPDATE, mk_assign_inst_def, AllCaseEqs()] >>
  metis_tac[]
QED

Theorem le_phi_sink_graph_insert:
  le_phi_sink_graph graph live names rename /\ INJ rename names UNIV /\
  v IN names /\ rename v = v /\ p NOTIN names /\
  (!x. x IN names ==> rename x <> p) /\
  (!d. FLOOKUP graph.dfg_defs v = SOME d ==> d.inst_opcode <> ASSIGN) /\
  phi.inst_opcode <> ASSIGN ==>
  le_phi_sink_graph graph
    (dfg_add_defs (dfg_add_defs live [p] phi) [v] (mk_assign_inst i (Var p)))
    names (\x. if x = v then p else rename x) /\
  INJ (\x. if x = v then p else rename x) names UNIV
Proof
  strip_tac >> conj_tac
  >- (pure_rewrite_tac [le_phi_sink_graph_def] >>
      rpt conj_tac >- suspend "unchanged"
      >- suspend "renamed" >>
      fs[le_phi_sink_graph_def]) >>
  qpat_x_assum `INJ _ _ _` (assume_tac o REWRITE_RULE [INJ_DEF]) >>
  SIMP_TAC bool_ss [INJ_DEF, IN_UNIV] >> rpt strip_tac >>
  rename1 `(if x = v then p else rename x) = if y = v then p else rename y` >>
  Cases_on `x = v` >> Cases_on `y = v` >>
  qpat_x_assum `(if x = v then p else rename x) = _` mp_tac >>
  asm_rewrite_tac[] >> metis_tac[]
QED

Resume le_phi_sink_graph_insert[unchanged]:
  qx_gen_tac `x` >> CONV_TAC (DEPTH_CONV BETA_CONV) >> strip_tac >>
  `v <> p` by metis_tac[] >>
  `x <> v` by
    (strip_tac >> qpat_x_assum `(if x = v then p else rename x) = x` mp_tac >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  `x <> p` by metis_tac[] >>
  `rename x = x` by
    (qpat_x_assum `(if x = v then p else rename x) = x` mp_tac >> asm_rewrite_tac[]) >>
  simp[dfg_add_defs_def, FLOOKUP_UPDATE] >>
  fs[le_phi_sink_graph_def]
QED

Resume le_phi_sink_graph_insert[renamed]:
  qx_gen_tac `x` >> CONV_TAC (DEPTH_CONV BETA_CONV) >> strip_tac >>
  Cases_on `x = v`
  >- (gvs[] >>
      simp[dfg_add_defs_def, FLOOKUP_UPDATE, mk_assign_inst_def] >>
      metis_tac[]) >>
  `x <> p` by metis_tac[] >>
  `rename x <> x` by gvs[] >>
  qpat_x_assum `le_phi_sink_graph _ _ _ _`
    (fn th => mp_tac (Q.SPEC `x` (CONJUNCT1 (CONJUNCT2
      (REWRITE_RULE [le_phi_sink_graph_def] th))))) >>
  impl_tac >- simp[] >> strip_tac >>
  `rename x <> p /\ rename x <> v` by metis_tac[] >>
  gvs[dfg_add_defs_def, FLOOKUP_UPDATE]
QED
Finalise le_phi_sink_graph_insert

Theorem le_visit_graph_cases:
  ctx.lctx_config.lc_load <> ASSIGN /\ ctx.lctx_config.lc_load <> INVOKE /\
  load_elim_visit_inst ctx cfg result m lbl (actions,su,live,insts) (n,i) =
    (actions',su',live',insts') ==>
  (su' = su /\ live' = live) \/
  (?addr v op.
     i.inst_opcode = ctx.lctx_config.lc_load /\
     i.inst_operands = [addr] /\ i.inst_outputs = [v] /\
     FLOOKUP (unwrap_load_lattice (df_at NONE result lbl n))
       (load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
         (normalize_operand live []) i) = SOME [op] /\
     su' = su /\ live' = dfg_add_defs live [v] (mk_assign_inst i op)) \/
  (?v pa.
     i.inst_opcode = ctx.lctx_config.lc_load /\ i.inst_outputs = [v] /\
     ~MEM pa.pa_phi_out su.irs_used_vars /\
     su'.irs_used_vars = pa.pa_phi_out :: su.irs_used_vars /\
     live' = dfg_add_defs
       (dfg_add_defs live [pa.pa_phi_out]
         <| inst_id := pa.pa_phi_id; inst_opcode := PHI;
            inst_operands := pa.pa_phi_ops; inst_outputs := [pa.pa_phi_out] |>)
       [v] (mk_assign_inst i (Var pa.pa_phi_out)))
Proof
  strip_tac >>
  qpat_x_assum `load_elim_visit_inst _ _ _ _ _ _ _ = _` mp_tac >>
  Cases_on `i.inst_opcode = ctx.lctx_config.lc_load`
  >- suspend "load" >>
  simp[load_elim_visit_inst_def]
QED

Resume le_visit_graph_cases[load]:
  `i.inst_opcode <> INVOKE /\ i.inst_opcode <> ASSIGN` by metis_tac[] >>
  simp[load_elim_visit_inst_def, load_elim_inst_def] >>
  Cases_on `i.inst_operands` >> simp[] >>
  reverse (Cases_on `t`) >> simp[] >>
  Cases_on `i.inst_outputs` >> simp[] >>
  reverse (Cases_on `t`) >> simp[] >>
  qmatch_goalsub_abbrev_tac `FLOOKUP ll key` >>
  Cases_on `FLOOKUP ll key` >> simp[] >>
  Cases_on `x` >> simp[] >>
  Cases_on `t` >> simp[mk_assign_inst_def] >>
  Cases_on `compute_phi_action su m cfg result key lbl i`
  >- simp[phi_action_lookup_def] >>
  PairCases_on `x` >>
  drule le_compute_phi_action_used_vars >>
  drule loadElimOriginHelpersTheory.compute_phi_action_origin >>
  simp[phi_action_lookup_def, phis_for_block_def, pairTheory.UNCURRY,
       mk_assign_inst_def] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED
Finalise le_visit_graph_cases

Theorem le_analyzed_read_output_untracked:
  ssa_form original /\ MEM i (fn_insts original) /\
  MEM i.inst_opcode [MLOAD; SLOAD; TLOAD; CALLDATALOAD; DLOAD] /\
  i.inst_outputs = [v] ==>
  bp_get_ptrs (bp_analyze (cfg_analyze original) original) v = []
Proof
  CCONTR_TAC >> fs[] >>
  `i.inst_opcode <> PHI /\ i.inst_opcode <> BUMP` by simp[] >>
  `bp_inst_output i = SOME v` by simp[bp_inst_output_def, inst_output_def] >>
  drule_all (SIMP_RULE (srw_ss()) [] (Q.INST [`bp` |->
    `bp_analyze (cfg_analyze original) original`, `cfg` |-> `cfg_analyze original`,
    `fn` |-> `original`] le_bp_analyze_nonphi_write)) >> strip_tac >>
  qpat_x_assum `bp_write _ _ _` mp_tac >> simp[Once bp_write_cases] >>
  gvs[]
QED

Theorem le_analyzed_load_output_untracked:
  ssa_form original /\ le_configured_context ctx /\
  ctx.lctx_bp = bp_analyze (cfg_analyze original) original /\
  MEM i (fn_insts original) /\ i.inst_opcode = ctx.lctx_config.lc_load /\
  i.inst_outputs = [v] ==>
  bp_get_ptrs ctx.lctx_bp v = []
Proof
  strip_tac >> simp[] >> irule le_analyzed_read_output_untracked >> simp[] >>
  qexists `i` >>
  gvs[le_configured_context_def, memory_config_def, storage_config_def,
      transient_config_def, calldataload_config_def, dload_config_def]
QED

Theorem le_analyzed_tracked_var_source:
  ssa_form fn /\ bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v <> [] ==>
  MEM v (fn_all_vars fn)
Proof
  strip_tac >> drule_all le_bp_analyze_scanned_output >> strip_tac >>
  drule bp_scan_insts_member >> simp[fn_insts_def, fn_insts_blocks_mem] >>
  metis_tac[inst_output_in_fn_all_vars]
QED

Theorem le_visit_preserves_tracked_defs:
  ctx.lctx_config.lc_load <> ASSIGN /\ ctx.lctx_config.lc_load <> INVOKE /\
  (!v. i.inst_opcode = ctx.lctx_config.lc_load /\ i.inst_outputs = [v] ==>
    bp_get_ptrs ctx.lctx_bp v = []) /\
  (!v. bp_get_ptrs ctx.lctx_bp v <> [] ==> MEM v su.irs_used_vars) /\
  load_elim_visit_inst ctx cfg result m lbl (actions,su,live,insts) (n,i) =
    (actions',su',live',insts') ==>
  !v. bp_get_ptrs ctx.lctx_bp v <> [] ==>
    MEM v su'.irs_used_vars /\ dfg_get_def live' v = dfg_get_def live v
Proof
  strip_tac >> drule_all le_visit_graph_cases >> strip_tac >> simp[] >>
  qx_gen_tac `u` >> strip_tac >>
  `u <> v` by metis_tac[] >>
  simp[dfg_get_def_def, dfg_add_defs_def, FLOOKUP_UPDATE] >>
  metis_tac[]
QED

Theorem le_load_copy_graph_singleton:
  le_load_copy_graph ctx fn graph /\
  MEM bb fn.fn_blocks /\ n < LENGTH bb.bb_instructions /\
  i = EL n bb.bb_instructions /\
  i.inst_opcode = ctx.lctx_config.lc_load /\ i.inst_outputs = [v] /\
  FLOOKUP (dfg_build_function fn).dfg_defs v = SOME i /\
  (!u. op = Var u /\ fn_reachable fn bb.bb_label ==>
    def_available_at fn bb (SOME i) u) ==>
  le_load_copy_graph ctx fn (dfg_add_defs graph [v] (mk_assign_inst i op))
Proof
  strip_tac >> simp[le_load_copy_graph_def, dfg_add_defs_def, FLOOKUP_UPDATE] >>
  rpt gen_tac >> IF_CASES_TAC
  >- (strip_tac >> disj2_tac >> qexistsl [`bb`, `n`, `op`] >> gvs[]) >>
  fs[le_load_copy_graph_def]
QED

Theorem le_visit_copy_graph:
  ctx.lctx_config.lc_load <> ASSIGN /\ ctx.lctx_config.lc_load <> INVOKE /\
  MEM bb fn.fn_blocks /\ k < LENGTH bb.bb_instructions /\
  i = EL k bb.bb_instructions /\
  le_load_copy_graph ctx fn graph /\ le_phi_sink_graph graph live names rename /\
  INJ rename names UNIV /\ names SUBSET set su.irs_used_vars /\
  (!x. x IN names /\ rename x <> x ==> MEM (rename x) su.irs_used_vars) /\
  (!v. MEM v i.inst_outputs ==> v IN names /\ rename v = v /\
    FLOOKUP graph.dfg_defs v = SOME i /\
    FLOOKUP (dfg_build_function fn).dfg_defs v = SOME i) /\
  (!w. FLOOKUP (unwrap_load_lattice (df_at NONE result lbl n))
       (load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
         (normalize_operand live []) i) = SOME [Var w] ==>
    w IN names /\
    (fn_reachable fn bb.bb_label ==> def_available_at fn bb (SOME i) w)) /\
  P graph /\
  (!v addr op. i.inst_opcode = ctx.lctx_config.lc_load /\
    i.inst_operands = [addr] /\ i.inst_outputs = [v] /\
    FLOOKUP (unwrap_load_lattice (df_at NONE result lbl n))
      (load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
        (normalize_operand live []) i) = SOME [op] ==>
    P (dfg_add_defs graph [v] (mk_assign_inst i op))) /\
  load_elim_visit_inst ctx cfg result m lbl (actions,su,live,insts) (n,i) =
    (actions',su',live',insts') ==>
  ?graph' rename'.
    P graph' /\ le_load_copy_graph ctx fn graph' /\ le_phi_sink_graph graph' live' names rename' /\
    INJ rename' names UNIV /\ names SUBSET set su'.irs_used_vars /\
    (!x. x IN names /\ rename' x <> x ==> MEM (rename' x) su'.irs_used_vars) /\
    (!x. ~MEM x i.inst_outputs ==> rename' x = rename x /\
      FLOOKUP graph'.dfg_defs x = FLOOKUP graph.dfg_defs x)
Proof
  strip_tac >> drule_all le_visit_graph_cases >> strip_tac
  >- (qexistsl [`graph`, `rename`] >> simp[])
  >- suspend "singleton" >>
  suspend "phi"
QED

Resume le_visit_copy_graph[singleton]:
  rename1 `i.inst_outputs = [v]` >>
  rename1 `live' = dfg_add_defs live [v] (mk_assign_inst i op)` >>
  `v IN names /\ rename v = v /\ FLOOKUP (dfg_build_function fn).dfg_defs v = SOME i` by
    (qpat_x_assum `!v. MEM v i.inst_outputs ==> _` (qspec_then `v` mp_tac) >> simp[]) >>
  `!w. op = Var w ==> w IN names /\
    (fn_reachable fn bb.bb_label ==> def_available_at fn bb (SOME i) w)` by
    (rpt strip_tac >> gvs[]) >>
  `P (dfg_add_defs graph [v] (mk_assign_inst i op))` by metis_tac[] >>
  qexistsl [`dfg_add_defs graph [v] (mk_assign_inst i op)`, `rename`] >>
  simp[] >> rpt conj_tac
  >- (irule le_load_copy_graph_singleton >> simp[] >> metis_tac[])
  >- (irule le_phi_sink_graph_singleton >> simp[] >> metis_tac[]) >>
  simp[dfg_add_defs_def, FLOOKUP_UPDATE]
QED

Resume le_visit_copy_graph[phi]:
  rename1 `i.inst_outputs = [v]` >>
  rename1 `~MEM pa.pa_phi_out su.irs_used_vars` >>
  `v IN names /\ rename v = v /\ FLOOKUP graph.dfg_defs v = SOME i` by
    (qpat_x_assum `!v. MEM v i.inst_outputs ==> _` (qspec_then `v` mp_tac) >> simp[]) >>
  `pa.pa_phi_out NOTIN names /\ !x. x IN names ==> rename x <> pa.pa_phi_out` by
    (fs[SUBSET_DEF] >> metis_tac[]) >>
  qexistsl [`graph`, `\x. if x = v then pa.pa_phi_out else rename x`] >>
  `le_phi_sink_graph graph live' names (\x. if x = v then pa.pa_phi_out else rename x) /\
   INJ (\x. if x = v then pa.pa_phi_out else rename x) names UNIV` by
    (qpat_x_assum `live' = _` SUBST1_TAC >>
     irule le_phi_sink_graph_insert >> simp[] >> metis_tac[]) >>
  simp[SUBSET_DEF] >> rpt strip_tac >>
  Cases_on `x = v` >> fs[SUBSET_DEF] >> metis_tac[]
QED
Finalise le_visit_copy_graph

Triviality le_segment_graph_agreement:
  (!v. addr = Var v ==> bp_get_ptrs bp v = [] \/
    !u. bp_get_ptrs bp u <> [] ==> dfg_get_def live u = dfg_get_def graph u) ==>
  bp_segment_from_ops live bp
    <|iao_ofst := addr;
      iao_size := SOME (Lit (n2w (addr_space_word_scale space)));
      iao_max_size := SOME (Lit (n2w (addr_space_word_scale space)))|> =
  bp_segment_from_ops graph bp
    <|iao_ofst := addr;
      iao_size := SOME (Lit (n2w (addr_space_word_scale space)));
      iao_max_size := SOME (Lit (n2w (addr_space_word_scale space)))|>
Proof
  Cases_on `addr`
  >- simp[bp_segment_from_ops_def]
  >- (simp[] >> strip_tac
      >- simp[bp_segment_from_ops_def, bp_ptr_from_op_def] >>
      irule le_segment_tracked_defs_congruent >> simp[]) >>
  simp[bp_segment_from_ops_def]
QED

Theorem le_phi_sink_normalize_present:
  le_phi_sink_graph graph live names rename /\
  (!v. addr = Var v ==> v IN names) /\
  (!v. normalize_operand live [] addr = Var v ==> v IN names) ==>
  normalize_operand live [] addr = normalize_operand graph [] addr
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`graph`, `[]`, `addr`] le_copy_graph_normalize_phi_sinks) >>
  simp[] >> strip_tac >>
  Cases_on `normalize_operand graph [] addr` >> gvs[] >>
  rename1 `normalize_operand graph [] addr = Var v` >>
  CCONTR_TAC >> fs[le_phi_sink_graph_def] >>
  metis_tac[]
QED

Theorem le_read_key_phi_sinks:
  (!v. addr = Var v ==> bp_get_ptrs bp v = [] \/
    !u. bp_get_ptrs bp u <> [] ==> dfg_get_def live u = dfg_get_def graph u) /\
  MEM (i.inst_opcode,space)
    [(MLOAD,AddrSp_Memory); (SLOAD,AddrSp_Storage); (TLOAD,AddrSp_Transient);
     (CALLDATALOAD,AddrSp_Calldata); (DLOAD,AddrSp_Data)] /\
  i.inst_operands = [addr] /\ le_phi_sink_graph graph live names rename /\
  (!v. addr = Var v ==> v IN names) /\
  (!v. load_get_read_key live bp space (normalize_operand live []) i =
    LK_Op (Var v) ==> v IN names) ==>
  load_get_read_key live bp space (normalize_operand live []) i =
  load_get_read_key graph bp space (normalize_operand graph []) i
Proof
  strip_tac >>
  `space = AddrSp_Data ==> ~use_memloc_for_read space` by
    simp[use_memloc_for_read_def] >>
  reverse (Cases_on `use_memloc_for_read space`)
  >- (qpat_x_assum `!v. load_get_read_key _ _ _ _ _ = _ ==> _` mp_tac >>
      simp[load_get_read_key_def] >> strip_tac >>
      irule le_phi_sink_normalize_present >> metis_tac[]) >>
  `space <> AddrSp_Data` by metis_tac[] >>
  `MEM (i.inst_opcode,space)
    [(MLOAD,AddrSp_Memory); (SLOAD,AddrSp_Storage); (TLOAD,AddrSp_Transient);
     (CALLDATALOAD,AddrSp_Calldata)]` by gvs[] >>
  drule_all le_configured_read_location >> strip_tac >>
  `bp_get_read_location live bp i space = bp_get_read_location graph bp i space` by
    (simp[] >> irule le_segment_graph_agreement >> simp[]) >>
  qpat_x_assum `!v. load_get_read_key _ _ _ _ _ = _ ==> _` mp_tac >>
  simp[load_get_read_key_def] >> IF_CASES_TAC >> simp[] >> strip_tac >>
  irule le_phi_sink_normalize_present >> metis_tac[]
QED

Theorem le_write_key_phi_sinks:
  (!v. addr = Var v ==> bp_get_ptrs bp v = [] \/
    !u. bp_get_ptrs bp u <> [] ==> dfg_get_def live u = dfg_get_def graph u) /\
  MEM (i.inst_opcode,space)
    [(MSTORE,AddrSp_Memory); (SSTORE,AddrSp_Storage); (TSTORE,AddrSp_Transient)] /\
  i.inst_operands = [addr;value] /\ le_phi_sink_graph graph live names rename /\
  (!v. addr = Var v ==> v IN names) /\
  (!v. load_get_write_key live bp space (normalize_operand live []) i =
    LK_Op (Var v) ==> v IN names) ==>
  load_get_write_key live bp space (normalize_operand live []) i =
  load_get_write_key graph bp space (normalize_operand graph []) i
Proof
  strip_tac >>
  `use_memloc_for_write space` by gvs[use_memloc_for_write_def] >>
  drule_all le_configured_write_location >> strip_tac >>
  `bp_get_write_location live bp i space = bp_get_write_location graph bp i space` by
    (simp[] >> irule le_segment_graph_agreement >> simp[]) >>
  qpat_x_assum `!v. load_get_write_key _ _ _ _ _ = _ ==> _` mp_tac >>
  simp[load_get_write_key_def] >> IF_CASES_TAC >> simp[] >>
  strip_tac >> irule le_phi_sink_normalize_present >> metis_tac[]
QED

Theorem le_empty_read_key_phi_sinks:
  (!v. bp_get_ptrs bp v = []) /\
  MEM (i.inst_opcode,space)
    [(MLOAD,AddrSp_Memory); (SLOAD,AddrSp_Storage); (TLOAD,AddrSp_Transient);
     (CALLDATALOAD,AddrSp_Calldata); (DLOAD,AddrSp_Data)] /\
  i.inst_operands = [addr] /\ le_phi_sink_graph graph live names rename /\
  (!v. addr = Var v ==> v IN names) /\
  (!v. load_get_read_key live bp space (normalize_operand live []) i =
    LK_Op (Var v) ==> v IN names) ==>
  load_get_read_key live bp space (normalize_operand live []) i =
  load_get_read_key graph bp space (normalize_operand graph []) i
Proof
  strip_tac >>
  match_mp_tac (Q.INST [`addr` |-> `addr`, `names` |-> `names`, `rename` |-> `rename`]
    le_read_key_phi_sinks) >>
  asm_rewrite_tac[] >> metis_tac[]
QED

Theorem le_empty_write_key_phi_sinks:
  (!v. bp_get_ptrs bp v = []) /\
  MEM (i.inst_opcode,space)
    [(MSTORE,AddrSp_Memory); (SSTORE,AddrSp_Storage); (TSTORE,AddrSp_Transient)] /\
  i.inst_operands = [addr;value] /\ le_phi_sink_graph graph live names rename /\
  (!v. addr = Var v ==> v IN names) /\
  (!v. load_get_write_key live bp space (normalize_operand live []) i =
    LK_Op (Var v) ==> v IN names) ==>
  load_get_write_key live bp space (normalize_operand live []) i =
  load_get_write_key graph bp space (normalize_operand graph []) i
Proof
  strip_tac >>
  match_mp_tac (Q.INST [`addr` |-> `addr`, `value` |-> `value`,
    `names` |-> `names`, `rename` |-> `rename`] le_write_key_phi_sinks) >>
  asm_rewrite_tac[] >> metis_tac[]
QED
