Theory o2M2vReturnSiteInlineScratch
Ancestors
  o2M2vReturnSiteScratch o2M2vInlineRetainedMemberScratch
  o2M2vInlineWriterCountScratch functionInlinerOrigin venomInstIdsProps
  functionInlinerWf functionInlinerSiteLayout functionInlinerDefs
  functionInlinerSnapshotFoldShape functionInlinerSiteShape functionInlinerSitePtr
  functionInlinerShapeCheck functionInlinerContract o2PassContract
  venomPipelineRunner callLayoutDefs dretDesugarDefs venomFnInstsProofs
  venomInst venomWf unitShapeDefs list

Triviality inline_return_caller_origin:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  EVERY (\i. i.inst_opcode <> RETURN) (fn_insts callee) /\
  MEM inst (fn_insts out) /\ inst.inst_opcode = RETURN ==>
  MEM inst (fn_insts caller)
Proof
  strip_tac >> `inst.inst_opcode <> PHI` by simp[] >>
  drule_all inline_one_site_nonphi_origin >>
  disch_then (qx_choosel_then [`b`,`idx`] strip_assume_tac) >>
  drule inline_call_site_fields_origin >> simp[] >> strip_tac >>
  fs[inline_inst_fields_def, fn_insts_def, MEM_fn_insts_blocks_iff] >>
  `ri.inst_opcode <> ASSIGN /\ ri.inst_opcode <> JMP` by simp[] >>
  drule_all rewrite_inline_blocks_survivor >> strip_tac >>
  `MEM ri (fn_insts (clone_function (inline_prefix ist.is_inline_count) callee))` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  drule clone_function_inst_origin >> strip_tac >>
  fs[clone_instruction_def, EVERY_MEM, fn_insts_def] >> metis_tac[]
QED

Triviality inline_site_unique_writer:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,idx) /\
  EVERY (\r. raw_return_user_arity r =
    SOME (LENGTH (EL idx (EL b caller.fn_blocks).bb_instructions).inst_outputs))
    (fn_return_insts callee) /\
  wf_function caller /\
  (!i x s. MEM i (fn_insts caller) /\ MEM x i.inst_outputs ==>
           x <> STRCAT (inline_prefix ist.is_inline_count) s) /\
  MEM d (fn_insts caller) /\ MEM x d.inst_outputs /\
  (d.inst_opcode = ALLOCA \/ d.inst_opcode = ADD) /\
  (!i. MEM i (fn_insts caller) /\ MEM x i.inst_outputs ==> i = d) ==>
  MEM d (fn_insts out) /\
  (!i. MEM i (fn_insts out) /\ MEM x i.inst_outputs ==> i = d)
Proof
  strip_tac >>
  `MEM d (fn_insts out)` by
    (irule inline_one_site_retains_caller_nonphi_noninvoke >> simp[] >> metis_tac[]) >>
  qabbrev_tac `call = EL idx (EL b caller.fn_blocks).bb_instructions` >>
  drule find_invoke_site_indices >> simp[] >> strip_tac >>
  `MEM call (fn_insts caller) /\ call.inst_opcode = INVOKE` by
    (simp[Abbr `call`, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[EL_MEM]) >>
  `~MEM x call.inst_outputs` by (strip_tac >> `call = d` by metis_tac[] >> gvs[]) >>
  `ALL_DISTINCT (fn_insts caller)` by
    (fs[wf_function_def] >> metis_tac[fn_inst_ids_distinct_all_distinct, ALL_DISTINCT_MAP]) >>
  `FILTER (\i. MEM x i.inst_outputs) (fn_insts caller) = [d]` by
    (`ALL_DISTINCT (FILTER (\i. MEM x i.inst_outputs) (fn_insts caller))` by
       simp[FILTER_ALL_DISTINCT] >>
     `MEM d (FILTER (\i. MEM x i.inst_outputs) (fn_insts caller))` by simp[MEM_FILTER] >>
     qmatch_asmsub_abbrev_tac `ALL_DISTINCT ws` >>
     `!i. MEM i ws ==> i = d` by fs[Abbr `ws`, MEM_FILTER] >>
     Cases_on `ws` >> fs[] >> Cases_on `t` >> fs[] >> metis_tac[]) >>
  `!s. x <> STRCAT (inline_prefix ist.is_inline_count) s` by metis_tac[] >>
  mp_tac (Q.INST [`x` |-> `x`] m2v_inline_old_writer_count) >>
  impl_tac >- fs[Abbr `call`] >>
  simp[LENGTH_EQ_1] >> strip_tac >>
  rpt strip_tac >>
  `MEM d (FILTER (\i. MEM x i.inst_outputs) (fn_insts out)) /\
   MEM i (FILTER (\i. MEM x i.inst_outputs) (fn_insts out))` by simp[MEM_FILTER] >>
  qpat_assum `FILTER _ (fn_insts out) = [_]`
    (fn th => RULE_ASSUM_TAC (PURE_REWRITE_RULE [th])) >> fs[]
QED

Theorem m2v_return_site_inline_site:
  !caller callee site ist out ist' b idx.
    inline_one_site caller callee site ist = SOME (out,ist') /\
    find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,idx) /\
    EVERY (\r. raw_return_user_arity r =
      SOME (LENGTH (EL idx (EL b caller.fn_blocks).bb_instructions).inst_outputs))
      (fn_return_insts callee) /\
    wf_function caller /\
    EVERY (\i. i.inst_opcode <> RETURN) (fn_insts callee) /\
    (!i x s. MEM i (fn_insts caller) /\ MEM x i.inst_outputs ==>
             x <> STRCAT (inline_prefix ist.is_inline_count) s) /\
    m2v_return_site_fact caller ==>
    m2v_return_site_fact out
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `m2v_return_site_fact caller` mp_tac >>
  REWRITE_TAC[m2v_return_site_fact_def] >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  `MEM inst (fn_insts caller)` by metis_tac[inline_return_caller_origin] >>
  qpat_x_assum `!inst v rest. _` (qspecl_then [`inst`,`v`,`rest`] mp_tac) >>
  simp[] >> disch_then (qx_choose_then `d` strip_assume_tac) >>
  `MEM d (fn_insts out) /\
   (!i. MEM i (fn_insts out) /\ MEM v i.inst_outputs ==> i = d)` by
    (irule inline_site_unique_writer >> simp[] >> metis_tac[]) >>
  qexists `d` >> simp[] >>
  rename1 `d.inst_operands = [Var addrname; Lit c]` >>
  `MEM e (fn_insts out) /\
   (!i. MEM i (fn_insts out) /\ MEM addrname i.inst_outputs ==> i = e)` by
    (irule inline_site_unique_writer >> simp[] >> metis_tac[]) >>
  qexists `e` >> simp[]
QED

Theorem m2v_return_site_inline_stage:
  !rp th unit supply out supply'.
    inliner_shape_ok_at ShapeO2 unit.cu_context /\
    inliner_input_guard unit.cu_context /\
    EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx unit.cu_context).ctx_functions /\
    run_pipeline_stage rp (PS_InlineFunctions th) unit supply = SOME (out,supply') /\
    EVERY m2v_return_site_fact (reachable_ctx unit.cu_context).ctx_functions ==>
    EVERY m2v_return_site_fact (reachable_ctx out.cu_context).ctx_functions
Proof
  rpt gen_tac >> strip_tac >>
  `out.cu_context = function_inliner_ctx th unit.cu_context` by
    gvs[run_pipeline_stage_def] >>
  `EVERY (\fn. EVERY (\l. ~isPREFIX "inl" l) (fn_labels fn ++ fn_all_vars fn))
    (reachable_ctx unit.cu_context).ctx_functions` by
    (simp_tac bool_ss [Once EVERY_MEM] >> metis_tac[inliner_input_guard_names]) >>
  asm_rewrite_tac[] >>
  mp_tac (BETA_RULE (Q.INST [`R` |-> `\ctx. EVERY m2v_return_site_fact ctx.ctx_functions`,
    `C` |-> `unit.cu_context`, `threshold` |-> `th`]
     function_inliner_ctx_reachable_invariant_o2)) >>
  simp_tac bool_ss [] >> impl_tac
  >- (rpt (conj_tac >- first_assum ACCEPT_TAC) >>
      rpt gen_tac >> strip_tac >> simp[EVERY_MEM] >>
      qx_gen_tac `result` >> strip_tac >>
      drule_all inline_at_site_reachable_origin_at >>
      disch_then (qx_choose_then `caller` strip_assume_tac)
      >- fs[EVERY_MEM] >>
      `m2v_return_site_fact caller` by fs[EVERY_MEM] >>
      `?b idx. find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,idx)` by
        metis_tac[inline_one_site_cases] >>
      drule find_invoke_site_indices >> simp[] >> strip_tac >>
      qabbrev_tac `call = EL idx (EL b caller.fn_blocks).bb_instructions` >>
      `MEM call (fn_insts caller)` by
        (simp[Abbr `call`, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[EL_MEM]) >>
      `o1_fn_shape_at ShapeO2 (reachable_ctx A) caller /\
       o1_fn_shape_at ShapeO2 (reachable_ctx A) callee` by
        metis_tac[inliner_reachable_fn_shape_at] >>
      `wf_function caller /\ no_dret callee` by metis_tac[o1_fn_shape_at_components] >>
      `A.ctx_entry <> SOME callee.fn_name` by
        metis_tac[inliner_reachable_invoke_not_entry_at] >>
      `(reachable_ctx A).ctx_entry = A.ctx_entry` by
        simp[functionInlinerContractTheory.reachable_ctx_def] >>
      `EVERY (\i. i.inst_opcode <> RETURN) (fn_insts callee)` by
        (fs[o1_fn_shape_at_components, EVERY_MEM] >> metis_tac[]) >>
      `EVERY (\r. raw_return_user_arity r = SOME (LENGTH call.inst_outputs))
        (fn_return_insts callee)` by
        (simp[EVERY_MEM, fn_return_insts_def, GSYM fn_insts_blocks_flat, GSYM fn_insts_def,
              MEM_FILTER, is_raw_return_opcode_def] >>
         fs[dretDesugarDefsTheory.no_dret_def, EVERY_MEM] >> metis_tac[site_return_arity_at]) >>
      `!i x s. MEM i (fn_insts caller) /\ MEM x i.inst_outputs ==>
        x <> STRCAT (inline_prefix j.is_inline_count) s` by
        metis_tac[inline_ptr_caller_var_fresh] >>
      mp_tac (Q.SPECL [`caller`,`callee`,`site`,`j`,`result`,`k`,`b`,`idx`]
        m2v_return_site_inline_site) >>
      fs[Abbr `call`]) >>
  simp[]
QED
