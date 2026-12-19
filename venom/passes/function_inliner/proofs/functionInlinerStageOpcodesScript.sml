Theory functionInlinerStageOpcodes
Ancestors
  functionInlinerDefs functionInlinerOrigin functionInlinerSiteLayout
  functionInlinerSiteShape functionInlinerWf
  venomPipelineRunner venomInst unitShapeDefs cfgTransform list pair

Theorem inline_call_site_opcodes[local]:
  P ASSIGN /\ P JMP /\
  EVERY (\inst. P inst.inst_opcode) (fn_insts caller) /\
  EVERY (\inst. P inst.inst_opcode) (fn_insts callee) ==>
  EVERY (\inst. P inst.inst_opcode)
    (fn_insts (SND (inline_call_site prefix ret next caller callee b idx)))
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  Cases_on `inst.inst_opcode = ASSIGN` >> gvs[] >>
  Cases_on `inst.inst_opcode = JMP` >> gvs[] >>
  drule inline_call_site_fields_origin >> strip_tac >> gvs[] >>
  fs[inline_inst_fields_def, MEM_fn_insts_blocks_iff] >>
  `?block. MEM block (clone_function prefix callee).fn_blocks /\
            MEM ri block.bb_instructions` by
    metis_tac[rewrite_inline_blocks_survivor] >>
  `MEM ri (fn_insts (clone_function prefix callee))` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  drule clone_function_inst_origin >> strip_tac >>
  gvs[clone_instruction_def] >> metis_tac[]
QED

Theorem fix_inline_phis_opcodes[local]:
  EVERY (\inst. P inst.inst_opcode) (fn_insts fn) ==>
  EVERY (\inst. P inst.inst_opcode) (fn_insts (fix_inline_phis old new bb fn))
Proof
  simp[fix_inline_phis_def, fn_insts_def, MEM_fn_insts_blocks_iff,
       EVERY_MEM] >> rpt strip_tac >>
  gvs[MEM_MAP, SF boolSimps.COND_elim_ss, subst_label_inst_def] >>
  metis_tac[]
QED

Theorem inline_one_site_opcodes[local]:
  P ASSIGN /\ P JMP /\
  EVERY (\inst. P inst.inst_opcode) (fn_insts caller) /\
  EVERY (\inst. P inst.inst_opcode) (fn_insts callee) /\
  inline_one_site caller callee site ist = SOME (out,ist') ==>
  EVERY (\inst. P inst.inst_opcode) (fn_insts out)
Proof
  strip_tac >> drule inline_one_site_cases >> strip_tac >>
  `EVERY (\inst. P inst.inst_opcode) (fn_insts raw)` by
    metis_tac[inline_call_site_opcodes, SND] >>
  gvs[fix_inline_phis_opcodes]
QED

Theorem inline_sites_every[local]:
  (!caller callee site ist out ist'. P caller /\ P callee /\
    inline_one_site caller callee site ist = SOME (out,ist') ==> P out) ==>
  !sites reach callee fns ist.
    P callee /\ EVERY P fns ==>
    EVERY P
      (FST (FOLDL (\(fs,st) site. inline_at_site reach callee site.inst_id fs st)
        (fns,ist) sites))
Proof
  strip_tac >> Induct >- simp[] >> rpt gen_tac >> strip_tac >>
  simp[] >>
  Cases_on `inline_at_site reach callee h.inst_id fns ist` >>
  qpat_x_assum `!r c fs st. _ ==> _` irule >> simp[] >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  drule_all inline_at_site_function_origin >> strip_tac >>
  gvs[EVERY_MEM] >> metis_tac[]
QED

Theorem function_inliner_round_every[local]:
  function_inliner_round ctx walk threshold ist = SOME (out,walk',ist') /\
  (!caller callee site ist out ist'. P caller /\ P callee /\
    inline_one_site caller callee site ist = SOME (out,ist') ==> P out) /\
  EVERY P ctx.ctx_functions ==>
  EVERY P out.ctx_functions /\ out.ctx_entry = ctx.ctx_entry
Proof
  simp[function_inliner_round_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  `P callee` by
    (drule venomInstTheory.lookup_function_MEM >> strip_tac >>
     qpat_assum `EVERY _ ctx.ctx_functions`
       (qspec_then `callee` mp_tac o REWRITE_RULE[EVERY_MEM]) >>
     simp[EVERY_MEM]) >>
  fs[inline_candidate_def] >>
  qabbrev_tac `reach = (fcg_analyze ctx).fcg_reachable` >>
  qabbrev_tac `sites = fcg_get_call_sites (fcg_analyze ctx) callee.fn_name` >>
  drule inline_sites_every >>
  disch_then (qspecl_then [`sites`, `reach`, `callee`, `ctx.ctx_functions`, `ist`] mp_tac) >>
  Cases_on `FOLDL (\(fs,st) site. inline_at_site reach callee site.inst_id fs st)
    (ctx.ctx_functions,ist) sites` >>
  gvs[remove_function_def, EVERY_MEM, MEM_FILTER] >>
  rpt strip_tac >> res_tac
QED

Theorem function_inliner_loop_every[local]:
  (!caller callee site ist out ist'. P caller /\ P callee /\
    inline_one_site caller callee site ist = SOME (out,ist') ==> P out) ==>
  !fuel ctx walk threshold ist.
    EVERY P ctx.ctx_functions ==>
    EVERY P (function_inliner_loop fuel ctx walk threshold ist).ctx_functions /\
    (function_inliner_loop fuel ctx walk threshold ist).ctx_entry = ctx.ctx_entry
Proof
  strip_tac >> Induct >- simp[function_inliner_loop_def] >>
  rpt strip_tac >> simp[function_inliner_loop_def] >>
  Cases_on `function_inliner_round ctx walk threshold ist` >> gvs[] >>
  PairCases_on `x` >> simp[] >>
  drule_all function_inliner_round_every >> strip_tac >>
  first_x_assum drule >> simp[]
QED

Triviality run_inline_stage_structure:
  (!caller callee site ist out ist'. P caller /\ P callee /\
    inline_one_site caller callee site ist = SOME (out,ist') ==> P out) /\
  EVERY P unit.cu_context.ctx_functions /\
  run_pipeline_stage rp (PS_InlineFunctions threshold) unit supply =
    SOME (unit',supply') ==>
  EVERY P unit'.cu_context.ctx_functions /\
  unit'.cu_context.ctx_entry = unit.cu_context.ctx_entry
Proof
  simp[run_pipeline_stage_def, function_inliner_ctx_def] >> rpt strip_tac >> gvs[] >>
  drule function_inliner_loop_every >> simp[]
QED

Theorem run_inline_stage_preserves_functions:
  (!caller callee site ist out ist'. P caller /\ P callee /\
    inline_one_site caller callee site ist = SOME (out,ist') ==> P out) /\
  EVERY P unit.cu_context.ctx_functions /\
  run_pipeline_stage rp (PS_InlineFunctions threshold) unit supply =
    SOME (unit',supply') ==>
  EVERY P unit'.cu_context.ctx_functions
Proof
  strip_tac >>
  drule_at (Pat `run_pipeline_stage _ _ _ _ = _`) run_inline_stage_structure >>
  disch_then (qspec_then `P` mp_tac) >> simp[] >>
  impl_tac >- first_assum ACCEPT_TAC >> simp[]
QED

Theorem run_inline_stage_selected_opcodes:
  !rp threshold unit supply unit' supply' P.
    P ASSIGN /\ P JMP /\
    EVERY (\fn. EVERY (\inst. P inst.inst_opcode) (fn_insts fn))
      unit.cu_context.ctx_functions /\
    run_pipeline_stage rp (PS_InlineFunctions threshold) unit supply =
      SOME (unit',supply') ==>
    EVERY (\fn. EVERY (\inst. P inst.inst_opcode) (fn_insts fn))
      unit'.cu_context.ctx_functions
Proof
  rpt strip_tac >>
  drule_at (Pat `run_pipeline_stage _ _ _ _ = _`) run_inline_stage_preserves_functions >>
  disch_then (qspec_then `\f. EVERY (\i. P i.inst_opcode) (fn_insts f)` mp_tac) >>
  simp[] >>
  metis_tac[inline_one_site_opcodes]
QED

Theorem inline_one_site_add_label_first[local]:
  EVERY (\i. i.inst_opcode = ADD ==>
    ~?op l. i.inst_operands = [op; Label l]) (fn_insts caller) /\
  EVERY (\i. i.inst_opcode = ADD ==>
    ~?op l. i.inst_operands = [op; Label l]) (fn_insts callee) /\
  inline_one_site caller callee site ist = SOME (out,ist') ==>
  EVERY (\i. i.inst_opcode = ADD ==>
    ~?op l. i.inst_operands = [op; Label l]) (fn_insts out)
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  `i.inst_opcode <> ASSIGN /\ i.inst_opcode <> JMP /\ i.inst_opcode <> PHI` by simp[] >>
  drule_all inline_one_site_nonsynth_origin >> strip_tac >- metis_tac[] >>
  fs[MAP_EQ_CONS] >> rename1 `Label l = clone_operand _ _ last` >>
  Cases_on `last` >> gvs[clone_operand_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem run_inline_stage_add_label_first:
  EVERY (\fn. EVERY (\i. i.inst_opcode = ADD ==>
    ~?op l. i.inst_operands = [op; Label l]) (fn_insts fn))
    unit.cu_context.ctx_functions /\
  run_pipeline_stage rp (PS_InlineFunctions threshold) unit supply =
    SOME (unit',supply') ==>
  EVERY (\fn. EVERY (\i. i.inst_opcode = ADD ==>
    ~?op l. i.inst_operands = [op; Label l]) (fn_insts fn))
    unit'.cu_context.ctx_functions
Proof
  strip_tac >>
  drule_at (Pat `run_pipeline_stage _ _ _ _ = _`) run_inline_stage_preserves_functions >>
  disch_then (qspec_then `\f. EVERY (\i. i.inst_opcode = ADD ==>
    ~?op l. i.inst_operands = [op; Label l]) (fn_insts f)` mp_tac) >> simp[] >>
  impl_tac
  >- (rpt strip_tac >> drule_all (SIMP_RULE bool_ss [NOT_EXISTS_THM]
        inline_one_site_add_label_first) >> simp[]) >>
  simp[]
QED

Triviality inline_one_site_avoids_target:
  ~isPREFIX "inl" entry /\
  inline_one_site caller callee site ist = SOME (out,ist') /\
  (!i args. MEM i (fn_insts caller) /\ i.inst_opcode = INVOKE ==>
     i.inst_operands <> Label entry :: args) /\
  (!i args. MEM i (fn_insts callee) /\ i.inst_opcode = INVOKE ==>
     i.inst_operands <> Label entry :: args) ==>
  !i args. MEM i (fn_insts out) /\ i.inst_opcode = INVOKE ==>
     i.inst_operands <> Label entry :: args
Proof
  rpt strip_tac >> drule_all inline_one_site_invoke_origin >> strip_tac
  >- metis_tac[] >>
  drule clone_function_inst_origin >> strip_tac >> gvs[clone_instruction_def] >>
  rename1 `MEM src (fn_insts callee)` >> Cases_on `src.inst_operands` >> gvs[] >> Cases_on `h` >>
  gvs[clone_operand_def, AllCaseEqs(), inline_prefix_def, isPREFIX_THM] >>
  metis_tac[]
QED

Triviality inline_one_site_djmp_from_caller:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  (!j. MEM j (fn_insts callee) ==> j.inst_opcode <> DJMP) /\
  MEM i (fn_insts out) /\ i.inst_opcode = DJMP ==>
  MEM i (fn_insts caller)
Proof
  strip_tac >>
  `i.inst_opcode <> ASSIGN /\ i.inst_opcode <> JMP /\ i.inst_opcode <> PHI` by simp[] >>
  drule_all inline_one_site_nonsynth_origin >> strip_tac >> metis_tac[]
QED

Theorem run_inline_stage_djmp_origins:
  unit.cu_context.ctx_entry = SOME entry /\ ~isPREFIX "inl" entry /\
  (!f i. MEM f unit.cu_context.ctx_functions /\ MEM i (fn_insts f) /\
    i.inst_opcode = DJMP ==> f.fn_name = entry) /\
  (!f i args. MEM f unit.cu_context.ctx_functions /\ MEM i (fn_insts f) /\
    i.inst_opcode = INVOKE ==> i.inst_operands <> Label entry :: args) /\
  run_pipeline_stage rp (PS_InlineFunctions threshold) unit supply =
    SOME (unit',supply') ==>
  unit'.cu_context.ctx_entry = SOME entry /\
  (!f i. MEM f unit'.cu_context.ctx_functions /\ MEM i (fn_insts f) /\
    i.inst_opcode = DJMP ==>
    f.fn_name = entry /\
    ?old. MEM old unit.cu_context.ctx_functions /\ old.fn_name = f.fn_name /\
          MEM i (fn_insts old)) /\
  (!f i args. MEM f unit'.cu_context.ctx_functions /\ MEM i (fn_insts f) /\
    i.inst_opcode = INVOKE ==> i.inst_operands <> Label entry :: args)
Proof
  strip_tac >>
  drule_at (Pat `run_pipeline_stage _ _ _ _ = _`) run_inline_stage_structure >>
  disch_then (qspec_then `\f.
    (!i args. MEM i (fn_insts f) /\ i.inst_opcode = INVOKE ==>
      i.inst_operands <> Label entry :: args) /\
    (!i. MEM i (fn_insts f) /\ i.inst_opcode = DJMP ==>
      f.fn_name = entry /\ ?old. MEM old unit.cu_context.ctx_functions /\
        old.fn_name = f.fn_name /\ MEM i (fn_insts old))` mp_tac) >>
  PURE_REWRITE_TAC [EVERY_MEM] >> CONV_TAC (DEPTH_CONV BETA_CONV) >> impl_tac
  >- (conj_tac
      >- (rpt gen_tac >> strip_tac >>
          `callee.fn_name <> entry` by
            (drule inline_one_site_selected_call >> strip_tac >> metis_tac[]) >>
          `!j. MEM j (fn_insts callee) ==> j.inst_opcode <> DJMP` by metis_tac[] >>
          drule inline_one_site_name >> strip_tac >> simp[] >>
          conj_tac
          >- (drule_at (Pat `inline_one_site _ _ _ _ = _`) inline_one_site_avoids_target >>
              disch_then (qspec_then `entry` mp_tac) >>
              simp[Excl "isPREFIX", Excl "isPREFIX_def"]) >>
          gen_tac >> strip_tac >>
          `MEM i (fn_insts caller)` by (drule_all inline_one_site_djmp_from_caller >> simp[]) >>
          metis_tac[]) >>
      metis_tac[]) >>
  metis_tac[]
QED

Theorem run_inline_stage_original_label:
  run_pipeline_stage rp (PS_InlineFunctions threshold) unit supply =
    SOME (unit',supply') /\
  MEM f unit'.cu_context.ctx_functions /\ MEM l (fn_labels f) /\ ~isPREFIX "inl" l ==>
  ?old. MEM old unit.cu_context.ctx_functions /\ old.fn_name = f.fn_name /\
        MEM l (fn_labels old)
Proof
  strip_tac >>
  drule_at (Pat `run_pipeline_stage _ _ _ _ = _`) run_inline_stage_preserves_functions >>
  disch_then (qspec_then `\g. MEM l (fn_labels g) ==>
    ?old. MEM old unit.cu_context.ctx_functions /\ old.fn_name = g.fn_name /\
          MEM l (fn_labels old)` mp_tac) >>
  PURE_REWRITE_TAC [EVERY_MEM] >> CONV_TAC (DEPTH_CONV BETA_CONV) >> impl_tac
  >- (conj_tac
      >- (rpt gen_tac >> strip_tac >>
          drule inline_one_site_name >> rpt strip_tac >>
          drule_all inline_one_site_original_label >> metis_tac[]) >>
      metis_tac[]) >>
  metis_tac[]
QED
