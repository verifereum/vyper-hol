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

Theorem inline_sites_opcodes[local]:
  !sites reach callee fns ist.
    P ASSIGN /\ P JMP /\
    EVERY (\inst. P inst.inst_opcode) (fn_insts callee) /\
    EVERY (\fn. EVERY (\inst. P inst.inst_opcode) (fn_insts fn)) fns ==>
    EVERY (\fn. EVERY (\inst. P inst.inst_opcode) (fn_insts fn))
      (FST (FOLDL (\(fs,st) site. inline_at_site reach callee site.inst_id fs st)
        (fns,ist) sites))
Proof
  Induct >- simp[] >> rpt gen_tac >> strip_tac >>
  simp[] >>
  Cases_on `inline_at_site reach callee h.inst_id fns ist` >>
  qpat_x_assum `!r c fs st. _ ==> _` irule >> simp[] >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  drule_all inline_at_site_function_origin >> strip_tac >>
  gvs[] >- (fs[EVERY_MEM] >> metis_tac[]) >>
  `EVERY (\i. P i.inst_opcode) (fn_insts src) /\
   EVERY (\i. P i.inst_opcode) (fn_insts callee)` by
    (fs[EVERY_MEM] >> metis_tac[]) >>
  `EVERY (\i. P i.inst_opcode) (fn_insts fn)` by
    metis_tac[inline_one_site_opcodes] >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem function_inliner_round_opcodes[local]:
  function_inliner_round ctx walk threshold ist = SOME (out,walk',ist') /\
  P ASSIGN /\ P JMP /\
  EVERY (\fn. EVERY (\inst. P inst.inst_opcode) (fn_insts fn))
    ctx.ctx_functions ==>
  EVERY (\fn. EVERY (\inst. P inst.inst_opcode) (fn_insts fn))
    out.ctx_functions
Proof
  simp[function_inliner_round_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  `EVERY (\i. P i.inst_opcode) (fn_insts callee)` by
    (drule venomInstTheory.lookup_function_MEM >> strip_tac >>
     qpat_assum `EVERY _ ctx.ctx_functions`
       (qspec_then `callee` mp_tac o REWRITE_RULE[EVERY_MEM]) >>
     simp[EVERY_MEM]) >>
  fs[inline_candidate_def] >>
  qabbrev_tac `reach = (fcg_analyze ctx).fcg_reachable` >>
  qabbrev_tac `sites = fcg_get_call_sites (fcg_analyze ctx) callee.fn_name` >>
  qspecl_then [`sites`, `reach`, `callee`, `ctx.ctx_functions`, `ist`]
    mp_tac inline_sites_opcodes >>
  Cases_on `FOLDL (\(fs,st) site. inline_at_site reach callee site.inst_id fs st)
    (ctx.ctx_functions,ist) sites` >>
  gvs[remove_function_def, EVERY_MEM, MEM_FILTER] >>
  rpt strip_tac >> res_tac
QED

Theorem function_inliner_loop_opcodes[local]:
  !fuel ctx walk threshold ist.
    P ASSIGN /\ P JMP /\
    EVERY (\fn. EVERY (\inst. P inst.inst_opcode) (fn_insts fn))
      ctx.ctx_functions ==>
    EVERY (\fn. EVERY (\inst. P inst.inst_opcode) (fn_insts fn))
      (function_inliner_loop fuel ctx walk threshold ist).ctx_functions
Proof
  Induct >- simp[function_inliner_loop_def] >>
  rpt strip_tac >> simp[function_inliner_loop_def] >>
  Cases_on `function_inliner_round ctx walk threshold ist` >> gvs[] >>
  PairCases_on `x` >> simp[] >>
  first_x_assum irule >> metis_tac[function_inliner_round_opcodes]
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
  simp[run_pipeline_stage_def, function_inliner_ctx_def] >>
  metis_tac[function_inliner_loop_opcodes]
QED
