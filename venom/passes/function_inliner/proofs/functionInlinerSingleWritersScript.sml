Theory functionInlinerSingleWriters
Ancestors
  icfOutputsSingle functionInlinerDefs functionInlinerWf functionInlinerSiteLayout
  functionInlinerOrigin functionInlinerReturnBoundary functionInlinerSiteFitFreshVars
  o2FunctionInlinerContract o2PassContract o2UnitShapeDefs cfgTransform cfgTransformProofs
  passSharedList venomInst venomWfProps venomWf callLayoutDefs unitShapeDefs
  arithmetic combin list rich_list string

Triviality rewrite_inline_inst_writer_count:
  ~MEM v outs /\
  ((i.inst_opcode = RET \/ i.inst_opcode = RETFMP) ==>
   raw_return_user_arity i = SOME (LENGTH outs)) ==>
  LENGTH (FILTER (\j. MEM v j.inst_outputs) (FST (rewrite_inline_inst args outs ret i k))) <=
  LENGTH (FILTER (\j. MEM v j.inst_outputs) [i])
Proof
  strip_tac >> Cases_on `i.inst_opcode = RET \/ i.inst_opcode = RETFMP`
  >- (`FILTER (\j. MEM v j.inst_outputs) (FST (rewrite_inline_inst args outs ret i k)) = []` by
        (simp[FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[inline_return_static_write_boundary]) >>
      simp[]) >>
  simp[rewrite_inline_inst_def] >> rpt (COND_CASES_TAC >> simp[])
QED

Triviality fix_inline_phis_writer_projection:
  MAP (\i. (i.inst_opcode,i.inst_outputs)) (fn_insts (fix_inline_phis cut ret rb raw)) =
  MAP (\i. (i.inst_opcode,i.inst_outputs)) (fn_insts raw)
Proof
  simp[fix_inline_phis_def, fn_insts_def, fn_insts_blocks_flat, MAP_FLAT, MAP_MAP_o, o_DEF] >>
  AP_TERM_TAC >> irule MAP_CONG >> simp[] >> rpt strip_tac >> CASE_TAC >> simp[MAP_MAP_o, o_DEF] >>
  irule MAP_CONG >> simp[] >> rw[subst_label_inst_def]
QED

Triviality rewrite_inline_insts_writer_count:
  !is k.
    ~MEM v outs /\ EVERY (\i. (i.inst_opcode = RET \/ i.inst_opcode = RETFMP) ==>
      raw_return_user_arity i = SOME (LENGTH outs)) is ==>
    LENGTH (FILTER (\j. MEM v j.inst_outputs) (FST (rewrite_inline_insts args outs ret is k))) <=
    LENGTH (FILTER (\j. MEM v j.inst_outputs) is)
Proof
  Induct >> simp[rewrite_inline_insts_def] >> rpt strip_tac >>
  pairarg_tac >> simp[FILTER_APPEND_DISTRIB] >>
  pairarg_tac >> simp[FILTER_APPEND_DISTRIB] >>
  first_x_assum (qspec_then `pi'` mp_tac) >> simp[] >> strip_tac >>
  mp_tac (Q.INST [`i` |-> `h`] rewrite_inline_inst_writer_count) >>
  impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >>
  Cases_on `MEM v h.inst_outputs` >> simp[] >> strip_tac >> simp[] >> decide_tac
QED

Triviality rewrite_inline_blocks_writer_count:
  !bbs k. ~MEM v outs /\ EVERY (\i. (i.inst_opcode = RET \/ i.inst_opcode = RETFMP) ==>
    raw_return_user_arity i = SOME (LENGTH outs)) (fn_insts_blocks bbs) ==>
  LENGTH (FILTER (\j. MEM v j.inst_outputs)
    (fn_insts_blocks (FST (rewrite_inline_blocks args outs ret bbs k)))) <=
  LENGTH (FILTER (\j. MEM v j.inst_outputs) (fn_insts_blocks bbs))
Proof
  Induct >> simp[rewrite_inline_blocks_map, fn_insts_blocks_def] >>
  rpt strip_tac >>
  `LENGTH (FILTER (\j. MEM v j.inst_outputs)
    (FST (rewrite_inline_block args outs ret h k)).bb_instructions) <=
   LENGTH (FILTER (\j. MEM v j.inst_outputs) h.bb_instructions)` by
    (simp[rewrite_inline_block_def] >> pairarg_tac >> simp[] >>
     metis_tac[rewrite_inline_insts_writer_count, pairTheory.FST]) >>
  first_x_assum (qspec_then `k` mp_tac) >>
  simp[rewrite_inline_blocks_map, FILTER_APPEND_DISTRIB] >> decide_tac
QED

Triviality fn_insts_blocks_append_list:
  fn_insts_blocks (xs ++ ys) = fn_insts_blocks xs ++ fn_insts_blocks ys
Proof
  simp[fn_insts_blocks_flat]
QED

Triviality inline_call_site_writer_count:
  oEL b caller.fn_blocks = SOME bb /\ k < LENGTH bb.bb_instructions /\
  ~MEM v (EL k bb.bb_instructions).inst_outputs ==>
  LENGTH (FILTER (\j. MEM v j.inst_outputs) (fn_insts (SND (inline_call_site p r n caller callee b k)))) =
  LENGTH (FILTER (\j. MEM v j.inst_outputs) (fn_insts caller)) +
  LENGTH (FILTER (\j. MEM v j.inst_outputs) (fn_insts_blocks
    (FST (rewrite_inline_blocks (rotate_invoke_ops (EL k bb.bb_instructions).inst_operands)
      (EL k bb.bb_instructions).inst_outputs r (clone_function p callee).fn_blocks 0))))
Proof
  strip_tac >> drule inline_call_site_blocks >>
  disch_then (qspecl_then [`r`,`p`,`n`,`k`,`callee`] assume_tac) >>
  `b < LENGTH caller.fn_blocks /\ EL b caller.fn_blocks = bb` by fs[oEL_THM] >>
  `LENGTH (FILTER (\j. MEM v j.inst_outputs) bb.bb_instructions) =
   LENGTH (FILTER (\j. MEM v j.inst_outputs) (TAKE k bb.bb_instructions)) +
   LENGTH (FILTER (\j. MEM v j.inst_outputs) (DROP (SUC k) bb.bb_instructions))` by
    (mp_tac (Q.ISPECL [`k:num`,`bb.bb_instructions`] TAKE_DROP_SUC) >> simp[] >>
     disch_then (mp_tac o Q.AP_TERM `\is. LENGTH (FILTER (\j. MEM v j.inst_outputs) is)`) >>
     simp[FILTER_APPEND_DISTRIB]) >>
  `LENGTH (FILTER (\j. MEM v j.inst_outputs) (fn_insts caller)) =
   LENGTH (FILTER (\j. MEM v j.inst_outputs) (fn_insts_blocks (TAKE b caller.fn_blocks))) +
   LENGTH (FILTER (\j. MEM v j.inst_outputs) bb.bb_instructions) +
   LENGTH (FILTER (\j. MEM v j.inst_outputs) (fn_insts_blocks (DROP (SUC b) caller.fn_blocks)))` by
    (mp_tac (Q.ISPECL [`b:num`,`caller.fn_blocks`] TAKE_DROP_SUC) >> simp[] >>
     disch_then (mp_tac o Q.AP_TERM `\bs. LENGTH (FILTER (\j. MEM v j.inst_outputs) (fn_insts_blocks bs))`) >>
     simp[fn_insts_def, fn_insts_blocks_append_list, fn_insts_blocks_def, FILTER_APPEND_DISTRIB] >>
     decide_tac) >>
  `!bs. LENGTH (FILTER (\j. MEM v j.inst_outputs) (fn_insts_blocks (SND (renumber_inline_blocks (SUC n) bs)))) =
    LENGTH (FILTER (\j. MEM v j.inst_outputs) (fn_insts_blocks bs))` by
    (gen_tac >>
     mp_tac (Q.ISPECL [`bs:basic_block list`,`SUC n`,`\j. MEM v j.inst_outputs`] inline_renumber_inst_projection) >>
     simp[] >> disch_then (mp_tac o Q.AP_TERM `\xs. LENGTH (FILTER I xs)`) >>
     simp[FILTER_MAP, o_DEF]) >>
  simp[fn_insts_def, lupdate_take_drop, fn_insts_blocks_append_list, fn_insts_blocks_def,
       FILTER_APPEND_DISTRIB] >>
  fs[fn_insts_def] >> decide_tac
QED

Triviality clone_function_insts:
  fn_insts (clone_function p fn) = MAP (clone_instruction p (fn_labels fn)) (fn_insts fn)
Proof
  simp[fn_insts_def, fn_insts_blocks_flat, clone_function_def, clone_basic_block_def,
       MAP_FLAT, MAP_MAP_o, o_DEF]
QED

Triviality inline_call_site_dalloca_origin:
  MEM i (fn_insts (SND (inline_call_site p r n caller callee b k))) /\
  i.inst_opcode = DALLOCA ==>
  MEM i (fn_insts caller) \/
  ?old. MEM old (fn_insts callee) /\ old.inst_opcode = DALLOCA /\
        i.inst_outputs = MAP (STRCAT p) old.inst_outputs
Proof
  strip_tac >> drule inline_call_site_fields_origin >> simp[] >> strip_tac
  >- simp[] >>
  disj2_tac >> gvs[inline_inst_fields_def, MEM_fn_insts_blocks_iff] >>
  `ri.inst_opcode <> ASSIGN /\ ri.inst_opcode <> JMP` by simp[] >>
  `MEM ri (fn_insts (clone_function p callee))` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >>
     metis_tac[rewrite_inline_blocks_survivor]) >>
  gvs[clone_function_insts, MEM_MAP, clone_instruction_def] >> metis_tac[]
QED

Triviality dalloca_output_singleton:
  fn_inst_wf fn /\ MEM i (fn_insts fn) /\ i.inst_opcode = DALLOCA /\
  MEM v i.inst_outputs ==> i.inst_outputs = [v]
Proof
  strip_tac >> `inst_wf i` by
    metis_tac[fn_inst_wf_def, fn_insts_def, MEM_fn_insts_blocks_iff] >>
  gvs[inst_wf_def, LENGTH_EQ_NUM_compute]
QED

Triviality inline_call_site_dalloca_single_writers:
  oEL b caller.fn_blocks = SOME bb /\ k < LENGTH bb.bb_instructions /\
  call = EL k bb.bb_instructions /\ call.inst_opcode = INVOKE /\
  fn_inst_wf caller /\ fn_inst_wf callee /\
  icf_outputs_single_def {DALLOCA} caller /\ icf_outputs_single_def {DALLOCA} callee /\
  (!v x. MEM v (fn_all_vars caller) ==> v <> STRCAT p x) /\
  (!i. MEM i (fn_insts callee) /\ (i.inst_opcode = RET \/ i.inst_opcode = RETFMP) ==>
    raw_return_user_arity i = SOME (LENGTH call.inst_outputs)) ==>
  icf_outputs_single_def {DALLOCA} (SND (inline_call_site p r n caller callee b k))
Proof
  strip_tac >>
  `MEM call (fn_insts caller)` by
    (fs[oEL_THM, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[EL_MEM]) >>
  `!j v x. MEM j (fn_insts caller) /\ MEM v j.inst_outputs ==> v <> STRCAT p x` by
    metis_tac[inst_output_in_fn_all_vars, fn_insts_def, MEM_fn_insts_blocks_iff] >>
  qabbrev_tac `clone = clone_function p callee` >>
  qabbrev_tac `cloned = fn_insts_blocks (FST (rewrite_inline_blocks
    (rotate_invoke_ops call.inst_operands) call.inst_outputs r clone.fn_blocks 0))` >>
  `!v. ~MEM v call.inst_outputs ==>
    LENGTH (FILTER (\j. MEM v j.inst_outputs) cloned) <=
    LENGTH (FILTER (\j. MEM v j.inst_outputs) (fn_insts clone))` by
    (simp[Abbr `cloned`, fn_insts_def] >> rpt strip_tac >>
     irule rewrite_inline_blocks_writer_count >> simp[GSYM fn_insts_def] >>
     simp[Abbr `clone`, clone_function_insts, EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
     rpt gen_tac >> strip_tac >>
     fs[clone_instruction_def] >> gvs[] >>
     metis_tac[clone_instruction_return_arity, clone_instruction_def,
               venomInstTheory.instruction_accessors]) >>
  irule icf_outputs_single_def_from_singletons >> simp[] >> rpt strip_tac >>
  rename1 `MEM v i.inst_outputs` >>
  `i.inst_outputs = [v] /\ ~MEM v call.inst_outputs /\
   LENGTH (FILTER (\j. MEM v j.inst_outputs) (fn_insts caller)) +
   LENGTH (FILTER (\j. MEM v j.inst_outputs) (fn_insts clone)) = 1` by
    (drule_all inline_call_site_dalloca_origin >> strip_tac
     >- (`i.inst_outputs = [v]` by metis_tac[dalloca_output_singleton] >>
         `FILTER (\j. MEM v j.inst_outputs) (fn_insts caller) = [i]` by
           metis_tac[icf_outputs_single_def_writer_filter, pred_setTheory.IN_SING] >>
         `~MEM v call.inst_outputs` by
           (strip_tac >>
            `call = i` by metis_tac[icf_outputs_single_def_writer, pred_setTheory.IN_SING] >> gvs[]) >>
         simp[Abbr `clone`, clone_function_insts, FILTER_EQ_NIL, EVERY_MAP,
              EVERY_MEM, MEM_MAP, clone_instruction_def] >> metis_tac[])
     >> `?x. MEM x old.inst_outputs /\ v = STRCAT p x` by fs[MEM_MAP] >>
     `old.inst_outputs = [x]` by metis_tac[dalloca_output_singleton] >>
     `FILTER (\j. MEM x j.inst_outputs) (fn_insts callee) = [old]` by
       metis_tac[icf_outputs_single_def_writer_filter, pred_setTheory.IN_SING] >>
     `!j. MEM j (fn_insts caller) ==> ~MEM v j.inst_outputs` by metis_tac[] >>
     `FILTER (\j. MEM v j.inst_outputs) (fn_insts caller) = []` by
       simp[FILTER_EQ_NIL, EVERY_MEM] >>
     gvs[Abbr `clone`, clone_function_insts] >>
     simp[FILTER_MAP, o_DEF, clone_instruction_def, MEM_MAP, STRCAT_11]) >>
  simp[] >>
  `LENGTH (FILTER (\j. MEM v j.inst_outputs) (fn_insts (SND (inline_call_site p r n caller callee b k)))) <= 1` by
    (mp_tac (Q.INST [`b` |-> `b`, `k` |-> `k`, `bb` |-> `bb`, `caller` |-> `caller`,
       `p` |-> `p`, `r` |-> `r`, `n` |-> `n`, `callee` |-> `callee`, `v` |-> `v`]
       inline_call_site_writer_count) >>
     qpat_assum `call = _` (fn th => pure_rewrite_tac[GSYM th]) >>
     simp[GSYM markerTheory.Abbrev_def] >> strip_tac >> gvs[Abbr `cloned`] >>
     qpat_assum `!v. ~MEM v _ ==> LENGTH _ <= LENGTH _`
       (qspec_then `v` (fn th => qpat_assum `~MEM v _` (assume_tac o MATCH_MP th))) >>
     decide_tac) >>
  qabbrev_tac `writers = FILTER (\j. MEM v j.inst_outputs)
    (fn_insts (SND (inline_call_site p r n caller callee b k)))` >>
  `MEM i writers` by simp[Abbr `writers`, MEM_FILTER] >>
  Cases_on `writers` >> gvs[] >> Cases_on `t` >> gvs[]
QED

Theorem inline_one_site_dalloca_single_writers:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\ MEM callee (reachable_ctx C).ctx_functions /\
  icf_outputs_single_def {DALLOCA} caller /\ icf_outputs_single_def {DALLOCA} callee ==>
  icf_outputs_single_def {DALLOCA} out
Proof
  strip_tac >> drule inline_one_site_cases >>
  disch_then (REPEAT_TCL CHOOSE_THEN
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) >>
  `icf_outputs_single_def {DALLOCA} raw` by
    (drule find_invoke_site_indices >> simp[] >> strip_tac >>
     qabbrev_tac `bb = EL b caller.fn_blocks` >>
     qabbrev_tac `call = EL i bb.bb_instructions` >>
     `MEM call (fn_insts caller)` by
       (simp[Abbr `call`, fn_insts_def, MEM_fn_insts_blocks_iff] >>
        qexists_tac `bb` >> simp[Abbr `bb`, EL_MEM]) >>
     `fn_inst_wf caller /\ fn_inst_wf callee` by
       (fs[inliner_shape_ok_at_def, o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
        metis_tac[]) >>
     `!ret. MEM ret (fn_insts callee) /\ (ret.inst_opcode = RET \/ ret.inst_opcode = RETFMP) ==>
       raw_return_user_arity ret = SOME (LENGTH call.inst_outputs)` by
       (fs[inliner_shape_ok_at_def, EVERY_MEM, fn_return_insts_def, MEM_FILTER,
           fn_insts_def, fn_insts_blocks_flat, is_raw_return_opcode_def] >>
        rpt strip_tac >> res_tac >> metis_tac[]) >>
     `!v x. MEM v (fn_all_vars caller) ==> v <> STRCAT (inline_prefix ist.is_inline_count) x` by
       metis_tac[inl_fit_reachable_var_fresh] >>
     qpat_assum `inline_call_site _ _ _ _ _ _ _ = (next,raw)`
       (fn th => pure_once_rewrite_tac[GSYM (AP_TERM ``SND : num # ir_function -> ir_function`` th
         |> SIMP_RULE bool_ss [pairTheory.SND])]) >>
     irule inline_call_site_dalloca_single_writers >> simp[] >>
     conj_tac >- metis_tac[] >> qexists_tac `bb` >> simp[oEL_THM] >>
     fs[Abbr `bb`, Abbr `call`]) >>
  qpat_x_assum `(_ /\ out = raw) \/ _` strip_assume_tac >> gvs[] >>
  irule icf_outputs_single_def_list_rel >> qexists_tac `raw` >> simp[] >>
  mp_tac (GSYM (Q.INST [`cut` |-> `(EL b caller.fn_blocks).bb_label`,
    `ret` |-> `return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter`,
    `rb` |-> `rb`, `raw` |-> `raw`] fix_inline_phis_writer_projection)) >>
  simp[MAP_EQ_LIST_REL, LIST_REL_EL_EQN] >> metis_tac[]
QED
