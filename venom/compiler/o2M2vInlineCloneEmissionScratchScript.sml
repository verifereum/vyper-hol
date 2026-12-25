(* Forward occurrence transport from a single cloned instruction rewrite. *)
Theory o2M2vInlineCloneEmissionScratch
Ancestors
  functionInlinerSiteShape functionInlinerSiteLayout functionInlinerWf
  functionInlinerDefs unitShapeDefs paramLayout callLayoutDefs venomInst
  list rich_list option arithmetic words string

Theorem rewrite_clone_focus_member[local]:
  MEM bb callee.fn_blocks /\ bb.bb_instructions = pre ++ i::post /\
  MEM j (FST (rewrite_inline_inst ops outs ret
    (clone_instruction p (fn_labels callee) i)
    (SND (rewrite_inline_insts ops outs ret
      (MAP (clone_instruction p (fn_labels callee)) pre) 0)))) ==>
  MEM j (fn_insts_blocks (FST (rewrite_inline_blocks ops outs ret
    (clone_function p callee).fn_blocks 0)))
Proof
  strip_tac >>
  simp[clone_function_def, rewrite_inline_blocks_map, MEM_fn_insts_blocks_iff,
       MEM_MAP] >>
  qexists_tac `FST (rewrite_inline_block ops outs ret
    (clone_basic_block p (fn_labels callee) bb) 0)` >>
  conj_tac >- (qexists_tac `clone_basic_block p (fn_labels callee) bb` >>
               simp[] >> qexists_tac `bb` >> simp[]) >>
  simp[rewrite_inline_block_def, pairTheory.UNCURRY, clone_basic_block_def,
       rewrite_inline_insts_focus, MEM_APPEND]
QED

Theorem inline_clone_emitted_fields[local]:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,idx) /\
  call = EL idx (EL b caller.fn_blocks).bb_instructions /\
  p = inline_prefix ist.is_inline_count /\
  ret = return_block_label p ist.is_label_counter /\
  MEM j (fn_insts_blocks (FST (rewrite_inline_blocks
    (rotate_invoke_ops call.inst_operands) call.inst_outputs ret
    (clone_function p callee).fn_blocks 0))) /\
  j.inst_opcode <> PHI ==>
  ?q. MEM q (fn_insts out) /\ inline_inst_fields q = inline_inst_fields j
Proof
  strip_tac >> qpat_x_assum `call = _` SUBST_ALL_TAC >>
  `b < LENGTH caller.fn_blocks` by (drule find_invoke_site_indices >> simp[]) >>
  `oEL b caller.fn_blocks = SOME (EL b caller.fn_blocks)` by simp[oEL_THM] >>
  drule inline_call_site_blocks >>
  disch_then (qspecl_then [`ret`, `p`, `ist.is_next_inst_id`, `idx`, `callee`]
    assume_tac) >>
  qmatch_asmsub_abbrev_tac `SND (renumber_inline_blocks _ rewritten)` >>
  `MAP inline_inst_fields
    (fn_insts_blocks (SND (renumber_inline_blocks (SUC ist.is_next_inst_id) rewritten))) =
   MAP inline_inst_fields (fn_insts_blocks rewritten)` by
    (irule inline_renumber_inst_projection >> simp[inline_inst_fields_def]) >>
  `MEM (inline_inst_fields j)
     (MAP inline_inst_fields
       (fn_insts_blocks (SND (renumber_inline_blocks (SUC ist.is_next_inst_id) rewritten))))`
    by (asm_rewrite_tac[] >> simp[MEM_MAP] >> metis_tac[]) >>
  pop_assum (strip_assume_tac o REWRITE_RULE [MEM_MAP]) >>
  rename1 `inline_inst_fields j = inline_inst_fields q` >>
  `q.inst_opcode <> PHI` by fs[inline_inst_fields_def] >>
  `MEM q (fn_insts (SND (inline_call_site p ret ist.is_next_inst_id caller callee b idx)))` by
    (asm_rewrite_tac[fn_insts_def] >>
     fs[MEM_fn_insts_blocks_iff, MEM_APPEND] >> metis_tac[]) >>
  qexists_tac `q` >> simp[] >>
  metis_tac[inline_one_site_retains_spliced_nonphi]
QED

Theorem m2v_inline_clone_copy_fields:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,idx) /\
  MEM i (fn_insts callee) /\ MEM i.inst_opcode [ASSIGN; ADD; SUB] ==>
  ?q. MEM q (fn_insts out) /\ q.inst_opcode = i.inst_opcode /\
      q.inst_operands = MAP (clone_operand (inline_prefix ist.is_inline_count)
                               (fn_labels callee)) i.inst_operands /\
      q.inst_outputs = MAP (STRCAT (inline_prefix ist.is_inline_count)) i.inst_outputs
Proof
  strip_tac >>
  qabbrev_tac `p = inline_prefix ist.is_inline_count` >>
  qabbrev_tac `ret = return_block_label p ist.is_label_counter` >>
  qabbrev_tac `call = EL idx (EL b caller.fn_blocks).bb_instructions` >>
  qabbrev_tac `j = clone_instruction p (fn_labels callee) i` >>
  `MEM j (fn_insts_blocks (FST (rewrite_inline_blocks
     (rotate_invoke_ops call.inst_operands) call.inst_outputs ret
     (clone_function p callee).fn_blocks 0)))` by
    (qpat_x_assum `MEM i (fn_insts callee)`
       (strip_assume_tac o REWRITE_RULE [fn_insts_def, MEM_fn_insts_blocks_iff]) >>
     drule (iffLR MEM_SPLIT) >> strip_tac >>
     rename1 `bb.bb_instructions = pre ++ i::post` >>
     irule rewrite_clone_focus_member >> qexistsl_tac [`bb`, `i`, `post`, `pre`] >>
     fs[Abbr `j`, clone_instruction_def, rewrite_inline_inst_def, is_param_opcode_iff]) >>
  `j.inst_opcode <> PHI` by fs[Abbr `j`, clone_instruction_def] >>
  `?q. MEM q (fn_insts out) /\ inline_inst_fields q = inline_inst_fields j` by
    (irule inline_clone_emitted_fields >>
     metis_tac[Abbr `call`, Abbr `p`, Abbr `ret`]) >>
  qexists_tac `q` >>
  fs[inline_inst_fields_def, Abbr `j`, clone_instruction_def] >>
  metis_tac[]
QED

Theorem canonical_all_params_numbered[local]:
  canonical_entry_params_from k is /\ EVERY (\i. is_param_opcode i.inst_opcode) is ==>
  param_insts_from k is
Proof
  strip_tac >> drule_then
    (qx_choosel_then [`users`, `fmp`, `retpc`, `tail_insts`]
       (map_every assume_tac o CONJUNCTS)) canonical_entry_params_from_sound >>
  `tail_insts = []` by
    (Cases_on `tail_insts` >> fs[EVERY_APPEND, no_param_insts_def]) >>
  gvs[]
QED

Theorem layout_param_focus[local]:
  param_layout_ok callee /\ MEM i (fn_insts callee) /\ i.inst_opcode = PARAM ==>
  ?bb pre post. MEM bb callee.fn_blocks /\
    bb.bb_instructions = fn_entry_insts callee /\
    bb.bb_instructions = pre ++ i::post /\
    param_inst_at (LENGTH (FILTER (\j. is_param_opcode j.inst_opcode) pre)) i
Proof
  Cases_on `callee.fn_blocks` >>
  simp[param_layout_ok_def, fn_insts_def, MEM_fn_insts_blocks_iff,
       fn_entry_insts_def, entry_block_def] >>
  strip_tac >> rename1 `callee.fn_blocks = entry::rest` >>
  `MEM i entry.bb_instructions` by
    (fs[no_param_insts_def, EVERY_MEM] >> metis_tac[is_param_opcode_iff]) >>
  drule (iffLR MEM_SPLIT) >> strip_tac >>
  rename1 `entry.bb_instructions = pre ++ i::post` >>
  qexistsl_tac [`entry`, `pre`, `post`] >> simp[] >>
  `param_insts_from 0 (FILTER (\j. is_param_opcode j.inst_opcode) entry.bb_instructions)` by
    (irule canonical_all_params_numbered >> simp[EVERY_MEM, MEM_FILTER]) >>
  qpat_x_assum `param_insts_from _ _` mp_tac >>
  asm_simp_tac bool_ss [FILTER_APPEND_DISTRIB, FILTER, is_param_opcode_iff,
                        param_insts_from_append, param_insts_from_def, ADD_CLAUSES]
QED

Theorem rewrite_inline_cursor[local]:
  !pre k. k + LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) pre) <= LENGTH ops ==>
    SND (rewrite_inline_insts ops outs ret pre k) =
    k + LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) pre)
Proof
  Induct >> simp[rewrite_inline_insts_def, pairTheory.UNCURRY] >>
  gen_tac >> Cases_on `is_param_opcode h.inst_opcode` >> simp[]
  >- (gen_tac >> strip_tac >> `k < LENGTH ops` by decide_tac >>
      simp[rewrite_inline_inst_def] >> first_x_assum (qspec_then `k + 1` mp_tac) >>
      (impl_tac >- decide_tac) >> decide_tac) >>
  Cases_on `h.inst_opcode = RET \/ h.inst_opcode = RETFMP` >>
  simp[rewrite_inline_inst_def]
QED

Theorem clone_param_count[local]:
  !is. LENGTH (FILTER (\i. is_param_opcode i.inst_opcode)
         (MAP (clone_instruction p labs) is)) =
       LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) is)
Proof
  simp[FILTER_MAP, combinTheory.o_DEF, clone_instruction_def]
QED

Theorem m2v_inline_clone_param_assign:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  find_invoke_site callee.fn_name site caller.fn_blocks 0 = SOME (b,idx) /\
  call = EL idx (EL b caller.fn_blocks).bb_instructions /\
  param_layout_ok callee /\ LENGTH (fn_entry_insts callee) < dimword (:256) /\
  call.inst_operands = Label callee.fn_name :: args /\
  LENGTH (rotate_invoke_ops call.inst_operands) =
    LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts callee)) /\
  k < LENGTH args /\ EL k args = Var u /\ MEM i (fn_insts callee) /\
  i.inst_opcode = PARAM /\ param_inst_at k i /\ i.inst_outputs = [p] ==>
  ?q. MEM q (fn_insts out) /\ q.inst_opcode = ASSIGN /\
      q.inst_operands = [Var u] /\
      q.inst_outputs = [STRCAT (inline_prefix ist.is_inline_count) p]
Proof
  strip_tac >>
  drule_all layout_param_focus >> strip_tac >>
  qabbrev_tac `n = LENGTH (FILTER (\j. is_param_opcode j.inst_opcode) pre)` >>
  qabbrev_tac `ops = rotate_invoke_ops call.inst_operands` >>
  `n < LENGTH ops` by
    (qpat_x_assum `bb.bb_instructions = fn_entry_insts callee` (assume_tac o SYM) >>
     fs[Abbr `n`, Abbr `ops`, FILTER_APPEND, is_param_opcode_iff]) >>
  `LENGTH ops < dimword (:256)` by
    (irule LESS_EQ_LESS_TRANS >> qexists_tac `LENGTH (fn_entry_insts callee)` >>
     simp[Abbr `ops`, LENGTH_FILTER_LEQ]) >>
  qpat_x_assum `LENGTH ops = _` kall_tac >>
  `ops = args ++ [Lit 0w]` by simp[Abbr `ops`, rotate_invoke_ops_def] >>
  `k < LENGTH ops` by (simp[] >> decide_tac) >>
  `k < dimword (:256) /\ n < dimword (:256)` by decide_tac >>
  `n = k` by fs[param_inst_at_def, LESS_MOD] >>
  `EL n ops = Var u` by simp[EL_APPEND1] >>
  qabbrev_tac `prefix = inline_prefix ist.is_inline_count` >>
  qabbrev_tac `ret = return_block_label prefix ist.is_label_counter` >>
  qabbrev_tac `j = (clone_instruction prefix (fn_labels callee) i) with
    <|inst_opcode := ASSIGN; inst_operands := [Var u]|>` >>
  `SND (rewrite_inline_insts ops call.inst_outputs ret
     (MAP (clone_instruction prefix (fn_labels callee)) pre) 0) = n` by
    (`LENGTH (FILTER (\j. is_param_opcode j.inst_opcode) pre) <= LENGTH ops`
       by (fs[Abbr `n`] >> decide_tac) >>
     simp[Abbr `n`, rewrite_inline_cursor, clone_param_count]) >>
  `MEM j (fn_insts_blocks (FST (rewrite_inline_blocks ops call.inst_outputs ret
     (clone_function prefix callee).fn_blocks 0)))` by
    (irule rewrite_clone_focus_member >> qexistsl_tac [`bb`, `i`, `post`, `pre`] >>
     simp[Abbr `j`, rewrite_inline_inst_def, clone_instruction_def, is_param_opcode_iff,
          EL_APPEND1]) >>
  `j.inst_opcode <> PHI` by simp[Abbr `j`] >>
  `?q. MEM q (fn_insts out) /\ inline_inst_fields q = inline_inst_fields j` by
    (irule inline_clone_emitted_fields >>
     metis_tac[Abbr `ops`, Abbr `prefix`, Abbr `ret`]) >>
  qexists_tac `q` >>
  fs[inline_inst_fields_def, Abbr `j`, clone_instruction_def]
QED
