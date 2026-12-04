Theory functionInlinerDallocaClone
Ancestors
  functionInlinerSiteShape
  functionInlinerSiteLayout functionInlinerDefs functionInlinerWf
  unitShapeDefs venomInst list rich_list option

Theorem rewrite_inline_clone_has_dalloca[local]:
  EXISTS (\i. i.inst_opcode = DALLOCA) (fn_insts callee) ==>
  EXISTS (\i. i.inst_opcode = DALLOCA)
    (fn_insts_blocks (FST (rewrite_inline_blocks args outs ret
      (clone_function p callee).fn_blocks k)))
Proof
  simp[fn_insts_def, EXISTS_MEM, MEM_fn_insts_blocks_iff, PULL_EXISTS] >>
  rpt strip_tac >>
  rename1 `MEM bb callee.fn_blocks` >>
  rename1 `MEM inst bb.bb_instructions` >>
  simp[rewrite_inline_blocks_map, clone_function_def, MEM_MAP, PULL_EXISTS] >>
  qexistsl_tac [`clone_instruction p (fn_labels callee) inst`, `bb`] >>
  simp[clone_instruction_def] >>
  simp[rewrite_inline_block_def, pairTheory.UNCURRY] >>
  irule rewrite_inline_insts_keeps_body >>
  simp[clone_basic_block_def, clone_instruction_def, MEM_MAP] >> metis_tac[]
QED

Theorem inline_call_site_copies_dalloca[local]:
  b < LENGTH caller.fn_blocks /\
  EXISTS (\i. i.inst_opcode = DALLOCA) (fn_insts callee) ==>
  EXISTS (\i. i.inst_opcode = DALLOCA)
    (fn_insts (SND (inline_call_site p ret n caller callee b i)))
Proof
  strip_tac >>
  `oEL b caller.fn_blocks = SOME (EL b caller.fn_blocks)` by simp[oEL_THM] >>
  drule inline_call_site_blocks >>
  disch_then (qspecl_then [`ret`, `p`, `n`, `i`, `callee`] assume_tac) >>
  simp[fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
       MAP_APPEND, FLAT_APPEND, EXISTS_APPEND] >>
  disj2_tac >>
  simp[GSYM venomWfPropsTheory.fn_insts_blocks_flat] >>
  qmatch_goalsub_abbrev_tac `renumber_inline_blocks (SUC n) bs` >>
  `EXISTS (\op. op = DALLOCA)
      (MAP (\j. j.inst_opcode) (fn_insts_blocks (SND (renumber_inline_blocks (SUC n) bs))))`
  suffices_by simp[EXISTS_MAP] >>
  `MAP (\j. j.inst_opcode) (fn_insts_blocks (SND (renumber_inline_blocks (SUC n) bs))) =
   MAP (\j. j.inst_opcode) (fn_insts_blocks bs)` by
    (irule inline_renumber_inst_projection >> simp[]) >>
  asm_rewrite_tac[] >> simp[EXISTS_MAP, Abbr `bs`] >>
  irule rewrite_inline_clone_has_dalloca >> simp[]
QED

Theorem inline_one_site_copies_dalloca:
  inline_one_site caller callee site ist = SOME (caller',ist') /\
  EXISTS (\i. i.inst_opcode = DALLOCA) (fn_insts callee) ==>
  EXISTS (\i. i.inst_opcode = DALLOCA) (fn_insts caller')
Proof
  Cases_on `find_invoke_site callee.fn_name site caller.fn_blocks 0` >>
  simp[inline_one_site_def, pairTheory.UNCURRY] >> PairCases_on `x` >>
  rename1 `find_invoke_site _ _ _ 0 = SOME (b,i)` >>
  drule find_invoke_site_indices >> simp[] >> rpt strip_tac >>
  qabbrev_tac `spliced = SND (inline_call_site
    (inline_prefix ist.is_inline_count)
    (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
    ist.is_next_inst_id caller callee b i)` >>
  `EXISTS (\j. j.inst_opcode = DALLOCA) (fn_insts spliced)` by
    (unabbrev_all_tac >> irule inline_call_site_copies_dalloca >> simp[]) >>
  qpat_x_assum `EXISTS _ (fn_insts callee)` kall_tac >>
  gvs[AllCaseEqs()] >>
  fs[EXISTS_MEM] >>
  rename1 `MEM inst (fn_insts spliced)` >>
  qexists_tac `inst` >> simp[] >>
  irule fix_inline_phis_retains_nonphi >> simp[]
QED
