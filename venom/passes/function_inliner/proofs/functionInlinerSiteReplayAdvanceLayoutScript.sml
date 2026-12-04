Theory functionInlinerSiteReplayAdvanceLayout
Ancestors
  functionInlinerSiteRun functionInlinerContract ptrDiscipline o1ScheduleDecompHelpers
  venomInst venomWf venomExecProofs unitShapeDefs list

Triviality inl_replay_fetched_member:
  get_instruction bb k = SOME i ==> MEM i bb.bb_instructions
Proof
  rw[get_instruction_def, AllCaseEqs()] >> simp[EL_MEM]
QED

(* Even a DALLOCA in unreachable code is part of the context-wide floor
   condition. Use the syntactic layout, not a reachable-position argument. *)
Theorem inl_site_layout_dalloca:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ ctx_has_dalloca C ==>
  ctx_has_dalloca C'
Proof
  simp[ctx_has_dalloca_def, EXISTS_MEM] >> rpt strip_tac >>
  `ALL_DISTINCT (MAP (\f. f.fn_name) C.ctx_functions)` by
    fs[inliner_shape_ok_def, LET_THM] >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    metis_tac[lookup_function_member_iff] >>
  `lookup_function site.site_caller.fn_name C.ctx_functions = SOME site.site_caller /\
   (!nm. lookup_function nm C'.ctx_functions =
     if nm = site.site_caller.fn_name then SOME site.site_target
     else lookup_function nm C.ctx_functions) /\ wf_function site.site_caller /\
   lookup_block site.site_block.bb_label site.site_caller.fn_blocks = SOME site.site_block /\
   (?call. get_instruction site.site_block site.site_index = SOME call /\ call.inst_opcode = INVOKE)` by
    (qpat_x_assum `inl_site_layout _ _ _ _ _ _` mp_tac >> simp[inl_site_layout_def, LET_THM] >> metis_tac[]) >>
  Cases_on `fn.fn_name = site.site_caller.fn_name`
  >- (`fn = site.site_caller` by metis_tac[optionTheory.SOME_11] >> gvs[] >>
      `MEM site.site_target C'.ctx_functions` by metis_tac[venomInstTheory.lookup_function_MEM] >>
      qexists_tac `site.site_target` >> simp[] >>
      qpat_x_assum `MEM inst (fn_insts _)` mp_tac >>
      simp[fn_insts_def, MEM_fn_insts_blocks_iff] >>
      disch_then (qx_choose_then `bb` strip_assume_tac) >>
      qpat_x_assum `MEM inst bb.bb_instructions`
        (qx_choose_then `n` strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
      `lookup_block bb.bb_label site.site_caller.fn_blocks = SOME bb` by
        (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
      `get_instruction bb n = SOME inst` by simp[get_instruction_def] >>
      `(bb.bb_label = site.site_block.bb_label ==> n <> site.site_index)` by
        (rpt strip_tac >> `bb = site.site_block` by metis_tac[optionTheory.SOME_11] >>
         `inst = call` by metis_tac[optionTheory.SOME_11] >> fs[]) >>
      `inst.inst_opcode <> PHI` by simp[] >>
      drule_all inl_site_layout_caller_inst >> simp[LET_THM] >> strip_tac >>
      qexists_tac `inst` >> simp[] >> qexists_tac `tb` >>
      conj_tac >- metis_tac[lookup_block_MEM] >>
      metis_tac[inl_replay_fetched_member]) >>
  `lookup_function fn.fn_name C'.ctx_functions = SOME fn` by metis_tac[] >>
  metis_tac[venomInstTheory.lookup_function_MEM]
QED
