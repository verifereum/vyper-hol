Theory loadElimCopyGraph
Ancestors
  loadElimDefs loadElimOccurrence loadElimReachableSSA loadElimReachableNormalize
  loadElimNormalizeAvailability loadElimKeyShapeInvariant
  passSharedDefs simplifyCfgLabelProps dfgAnalysisProps dfgDefs venomWf venomWfProps
  venomInst finite_map list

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
        (!u. op = Var u ==> def_available_at fn bb (SOME (EL n bb.bb_instructions)) u)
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
