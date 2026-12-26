Theory functionInlinerDallocaClone
Ancestors
  functionInlinerSiteShape functionInlinerSiteInv
  functionInlinerSiteLayout functionInlinerDefs functionInlinerWf
  functionInlinerOrigin unitShapeDefs venomInst list rich_list option

(* These witnesses use list positions, not label lookups: the reachability
   statement does not require the generated labels to be fresh. *)
Theorem inline_call_site_keeps_cloned_body_fields:
  oEL b caller.fn_blocks = SOME source /\
  MEM inst (fn_insts callee) /\ MEM inst.inst_opcode [DALLOCA; INVOKE] ==>
  ?j. MEM j (fn_insts (SND (inline_call_site p r n caller callee b i))) /\
      inline_inst_fields j = inline_inst_fields (clone_instruction p (fn_labels callee) inst)
Proof
  strip_tac >> drule inline_call_site_blocks >>
  disch_then (qspecl_then [`r`, `p`, `n`, `i`, `callee`] assume_tac) >>
  qabbrev_tac `args = rotate_invoke_ops (EL i source.bb_instructions).inst_operands` >>
  qabbrev_tac `outs = (EL i source.bb_instructions).inst_outputs` >>
  qabbrev_tac `rewritten = FST (rewrite_inline_blocks args outs r (clone_function p callee).fn_blocks 0)` >>
  qabbrev_tac `cloned = clone_instruction p (fn_labels callee) inst` >>
  `MEM cloned (fn_insts_blocks rewritten)` by
    (qpat_x_assum `MEM inst (fn_insts callee)` mp_tac >>
     simp[fn_insts_def, MEM_fn_insts_blocks_iff, PULL_EXISTS] >>
     rpt strip_tac >> rename1 `MEM bb callee.fn_blocks` >>
     simp[Abbr `rewritten`, rewrite_inline_blocks_map, clone_function_def,
          MEM_MAP, PULL_EXISTS] >> qexists_tac `bb` >>
     simp[clone_basic_block_def, rewrite_inline_block_def, pairTheory.UNCURRY] >>
     irule rewrite_inline_insts_keeps_body >>
     simp[Abbr `cloned`, clone_instruction_def, MEM_MAP] >>
     conj_tac >- (qexists_tac `inst` >> simp[]) >> fs[]) >>
  `MAP inline_inst_fields (fn_insts_blocks (SND (renumber_inline_blocks (SUC n) rewritten))) =
   MAP inline_inst_fields (fn_insts_blocks rewritten)` by
    (irule inline_renumber_inst_projection >> simp[inline_inst_fields_def]) >>
  `MEM (inline_inst_fields cloned) (MAP inline_inst_fields (fn_insts_blocks rewritten))` by
    (simp[MEM_MAP] >> metis_tac[]) >>
  qpat_x_assum `MEM (inline_inst_fields _) (MAP _ _)` mp_tac >>
  qpat_x_assum `MAP _ _ = MAP _ _` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
  simp[MEM_MAP, MEM_fn_insts_blocks_iff, PULL_EXISTS, fn_insts_def, MEM_APPEND] >>
  metis_tac[]
QED

Theorem inline_one_site_keeps_cloned_dalloca_fields:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  MEM alloc (fn_insts callee) /\ alloc.inst_opcode = DALLOCA ==>
  ?copy. MEM copy (fn_insts out) /\
    inline_inst_fields copy =
    inline_inst_fields (clone_instruction (inline_prefix ist.is_inline_count)
                                           (fn_labels callee) alloc)
Proof
  strip_tac >> drule inline_one_site_cases >>
  disch_then (REPEAT_TCL CHOOSE_THEN (assume_tac o CONJUNCT1)) >>
  drule find_invoke_site_indices >> simp[] >> strip_tac >>
  qabbrev_tac `p = inline_prefix ist.is_inline_count` >>
  qabbrev_tac `ret = return_block_label p ist.is_label_counter` >>
  `?copy. MEM copy (fn_insts (SND (inline_call_site p ret ist.is_next_inst_id caller callee b i))) /\
     inline_inst_fields copy = inline_inst_fields (clone_instruction p (fn_labels callee) alloc)` by
    (irule inline_call_site_keeps_cloned_body_fields >> simp[oEL_THM] >> metis_tac[]) >>
  qexists_tac `copy` >>
  `copy.inst_opcode = DALLOCA` by
    fs[inline_inst_fields_def, clone_instruction_def] >>
  simp[Abbr `p`] >> irule inline_one_site_retains_spliced_nonphi >>
  fs[Abbr `ret`] >> metis_tac[]
QED

Theorem inline_one_site_copies_dalloca:
  inline_one_site caller callee site ist = SOME (caller',ist') /\
  EXISTS (\i. i.inst_opcode = DALLOCA) (fn_insts callee) ==>
  EXISTS (\i. i.inst_opcode = DALLOCA) (fn_insts caller')
Proof
  simp[EXISTS_MEM] >> strip_tac >>
  drule_all inline_one_site_keeps_cloned_dalloca_fields >>
  simp[inline_inst_fields_def, clone_instruction_def] >> metis_tac[]
QED
