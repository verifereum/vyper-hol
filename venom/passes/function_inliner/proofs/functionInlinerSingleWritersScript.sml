Theory functionInlinerSingleWriters
Ancestors
  icfOutputsSingle functionInlinerDefs functionInlinerWf functionInlinerSiteLayout
  functionInlinerOrigin functionInlinerReturnBoundary functionInlinerSiteFitFreshVars
  o2FunctionInlinerContract o2PassContract o2UnitShapeDefs cfgTransform cfgTransformProofs
  passSharedList venomInst venomWfProps venomWf callLayoutDefs unitShapeDefs
  venomInstIdsProps readonlyMemoryArgsOrigin finite_map pred_set
  arithmetic combin list rich_list indexedLists string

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
     simp[fn_insts_def, fn_insts_blocks_flat, fn_insts_blocks_def, FILTER_APPEND_DISTRIB] >>
     decide_tac) >>
  `!bs. LENGTH (FILTER (\j. MEM v j.inst_outputs) (fn_insts_blocks (SND (renumber_inline_blocks (SUC n) bs)))) =
    LENGTH (FILTER (\j. MEM v j.inst_outputs) (fn_insts_blocks bs))` by
    (gen_tac >>
     mp_tac (Q.ISPECL [`bs:basic_block list`,`SUC n`,`\j. MEM v j.inst_outputs`] inline_renumber_inst_projection) >>
     simp[] >> disch_then (mp_tac o Q.AP_TERM `\xs. LENGTH (FILTER I xs)`) >>
     simp[FILTER_MAP, o_DEF]) >>
  simp[fn_insts_def, lupdate_take_drop, fn_insts_blocks_flat, fn_insts_blocks_def,
       FILTER_APPEND_DISTRIB] >>
  fs[fn_insts_def] >>
  qpat_assum `!bs. LENGTH (FILTER _ (fn_insts_blocks (SND (renumber_inline_blocks _ bs)))) = _`
    (MATCH_ACCEPT_TAC o REWRITE_RULE [fn_insts_blocks_flat])
QED

Triviality clone_function_insts:
  fn_insts (clone_function p fn) = MAP (clone_instruction p (fn_labels fn)) (fn_insts fn)
Proof
  simp[fn_insts_def, fn_insts_blocks_flat, clone_function_def, clone_basic_block_def,
       MAP_FLAT, MAP_MAP_o, o_DEF]
QED

val single_writers = ``\ops strict fn.
    !inst. MEM inst (fn_insts fn) /\ inst.inst_opcode IN ops /\
           inst.inst_opcode <> ASSIGN ==>
      (strict ==> ALL_DISTINCT inst.inst_outputs) /\
      (!v. MEM v inst.inst_outputs ==>
           LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)) <= 1)``

Triviality single_writer_filter:
  MEM x (FILTER P xs) /\ LENGTH (FILTER P xs) <= 1 ==> FILTER P xs = [x]
Proof
  Cases_on `FILTER P xs` >> gvs[] >> Cases_on `t` >> gvs[]
QED

Triviality inline_call_site_writer_origin:
  oEL b caller.fn_blocks = SOME bb /\ k < LENGTH bb.bb_instructions /\
  ALL_DISTINCT (fn_insts caller) /\
  MEM i (fn_insts (SND (inline_call_site p r n caller callee b k))) /\
  i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs ==>
  (MEM i (fn_insts caller) /\ i <> EL k bb.bb_instructions) \/
  ?old. MEM old (fn_insts callee) /\ i.inst_opcode = old.inst_opcode /\
        i.inst_outputs = MAP (STRCAT p) old.inst_outputs
Proof
  strip_tac >> drule inline_call_site_blocks >>
  disch_then (qspecl_then [`r`,`p`,`n`,`k`,`callee`] assume_tac) >>
  `b < LENGTH caller.fn_blocks /\ EL b caller.fn_blocks = bb` by fs[oEL_THM] >>
  `fn_insts caller = fn_insts_blocks (TAKE b caller.fn_blocks) ++
    TAKE k bb.bb_instructions ++ [EL k bb.bb_instructions] ++
    DROP (SUC k) bb.bb_instructions ++ fn_insts_blocks (DROP (SUC b) caller.fn_blocks)` by
    (mp_tac (Q.ISPECL [`b:num`,`caller.fn_blocks:basic_block list`] TAKE_DROP_SUC) >> simp[] >>
     disch_then (mp_tac o AP_TERM ``fn_insts_blocks``) >>
     simp[fn_insts_def, fn_insts_blocks_flat, fn_insts_blocks_def] >>
     metis_tac[TAKE_DROP_SUC, APPEND_ASSOC]) >>
  qpat_x_assum `MEM i (fn_insts (SND _))` mp_tac >>
  simp[fn_insts_def, lupdate_take_drop, fn_insts_blocks_flat,
       fn_insts_blocks_def, MEM_APPEND] >>
  PURE_REWRITE_TAC [GSYM fn_insts_blocks_flat] >> strip_tac >>
  fs[ALL_DISTINCT_APPEND, MEM_APPEND, GSYM fn_insts_def]
  >- (strip_tac >> gvs[])
  >- (strip_tac >> gvs[])
  >- (strip_tac >> gvs[] >> metis_tac[])
  >- (strip_tac >> gvs[] >> metis_tac[]) >>
  disj2_tac >>
  qmatch_asmsub_abbrev_tac `SND (renumber_inline_blocks (SUC n) bs)` >>
  mp_tac (Q.ISPECL [`bs:basic_block list`,`SUC n`,`\j. (j.inst_opcode,j.inst_outputs)`]
    inline_renumber_inst_projection) >>
  simp[] >> disch_then (mp_tac o Q.AP_TERM `MEM (i.inst_opcode,i.inst_outputs)`) >>
  simp[MEM_MAP] >> strip_tac >>
  `?j. MEM j (fn_insts_blocks bs) /\ j.inst_opcode = i.inst_opcode /\
       j.inst_outputs = i.inst_outputs` by metis_tac[] >>
  fs[Abbr `bs`] >> qpat_x_assum `MEM j (fn_insts_blocks _)`
    (strip_assume_tac o REWRITE_RULE [Once MEM_fn_insts_blocks_iff]) >>
  drule_all rewrite_inline_blocks_mem >> strip_tac >>
  rename1 `MEM j (FST (rewrite_inline_inst _ _ _ src _))` >>
  `j = src` by
    (qpat_x_assum `MEM j (FST (rewrite_inline_inst _ _ _ src _))` mp_tac >>
     simp[rewrite_inline_inst_def, AllCaseEqs(), SF boolSimps.COND_elim_ss, MEM_MAPi] >>
     rpt strip_tac >> gvs[]) >>
  `MEM src (fn_insts (clone_function p callee))` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  gvs[clone_function_insts, MEM_MAP, clone_instruction_def] >> metis_tac[]
QED

Triviality inline_call_site_nonassign_single_writers:
  oEL b caller.fn_blocks = SOME bb /\ k < LENGTH bb.bb_instructions /\
  call = EL k bb.bb_instructions /\ call.inst_opcode = INVOKE /\
  ALL_DISTINCT (fn_insts caller) /\ ^single_writers ops strict_outputs caller /\
  ^single_writers ops strict_outputs callee /\
  (!v x. MEM v (fn_all_vars caller) ==> v <> STRCAT p x) /\
  (!i. MEM i (fn_insts callee) /\ (i.inst_opcode = RET \/ i.inst_opcode = RETFMP) ==>
    raw_return_user_arity i = SOME (LENGTH call.inst_outputs)) ==>
  ^single_writers ops strict_outputs (SND (inline_call_site p r n caller callee b k))
Proof
  BETA_TAC >> strip_tac >>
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
  `!v. ~MEM v call.inst_outputs /\
     LENGTH (FILTER (\j. MEM v j.inst_outputs) (fn_insts caller)) +
     LENGTH (FILTER (\j. MEM v j.inst_outputs) (fn_insts clone)) <= 1 ==>
     LENGTH (FILTER (\j. MEM v j.inst_outputs)
       (fn_insts (SND (inline_call_site p r n caller callee b k)))) <= 1` by
    (rpt strip_tac >>
     mp_tac (Q.INST [`b` |-> `b`, `k` |-> `k`, `bb` |-> `bb`, `caller` |-> `caller`,
       `p` |-> `p`, `r` |-> `r`, `n` |-> `n`, `callee` |-> `callee`]
       inline_call_site_writer_count) >>
     qpat_assum `call = _` (fn th => pure_rewrite_tac[GSYM th]) >>
     simp[GSYM markerTheory.Abbrev_def] >> strip_tac >>
     qpat_assum `!v. ~MEM v _ ==> LENGTH _ <= LENGTH _`
       (qspec_then `v` (fn th => qpat_assum `~MEM v call.inst_outputs` (assume_tac o MATCH_MP th))) >>
     qpat_x_assum `call = _` SUBST_ALL_TAC >>
     qpat_x_assum `Abbrev (cloned = _)`
       (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >> decide_tac) >>
  rpt gen_tac >> strip_tac >>
  Cases_on `inst.inst_outputs = []` >> simp[] >>
  `MEM (HD inst.inst_outputs) inst.inst_outputs` by metis_tac[MEM, HD, list_CASES] >>
  drule_all inline_call_site_writer_origin >> simp[] >> strip_tac
  >- (`strict_outputs ==> ALL_DISTINCT inst.inst_outputs` by metis_tac[] >> simp[] >>
      qx_gen_tac `v'` >> strip_tac >>
      `FILTER (\j. MEM v' j.inst_outputs) (fn_insts caller) = [inst]` by
        (irule single_writer_filter >> simp[MEM_FILTER] >> metis_tac[]) >>
      `~MEM v' call.inst_outputs` by
        (strip_tac >> `MEM call (FILTER (\j. MEM v' j.inst_outputs) (fn_insts caller))` by
           simp[MEM_FILTER] >> gvs[]) >>
      `FILTER (\j. MEM v' j.inst_outputs) (fn_insts clone) = []` by
        (simp[Abbr `clone`, clone_function_insts, FILTER_EQ_NIL, EVERY_MAP] >>
         simp[EVERY_MEM, MEM_MAP, clone_instruction_def] >> metis_tac[]) >>
      qpat_assum `!v. ~MEM v _ /\ _ ==> _` (qspec_then `v'` mp_tac) >> simp[]) >>
  `strict_outputs ==> ALL_DISTINCT inst.inst_outputs` by
    (strip_tac >> simp[] >> irule ALL_DISTINCT_MAP_INJ >> simp[STRCAT_11] >> metis_tac[]) >>
  simp[] >> qx_gen_tac `v'` >> strip_tac >>
  `?x. MEM x old.inst_outputs /\ v' = STRCAT p x` by fs[MEM_MAP] >>
  `~MEM v' call.inst_outputs /\
   FILTER (\j. MEM v' j.inst_outputs) (fn_insts caller) = []` by
    (simp[FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[]) >>
  `LENGTH (FILTER (\j. MEM v' j.inst_outputs) (fn_insts clone)) <= 1` by
    (gvs[Abbr `clone`, clone_function_insts, FILTER_MAP, o_DEF,
         clone_instruction_def, MEM_MAP, STRCAT_11] >> metis_tac[]) >>
  qpat_x_assum `v' = STRCAT _ _` SUBST_ALL_TAC >>
  qpat_assum `!v. ~MEM v _ /\ _ ==> _` (qspec_then `STRCAT p x` mp_tac) >> simp[]
QED

Triviality single_writers_projection:
  MAP (\i. (i.inst_opcode,i.inst_outputs)) (fn_insts fn) =
  MAP (\i. (i.inst_opcode,i.inst_outputs)) (fn_insts fn') ==>
  (^single_writers ops strict_outputs fn <=> ^single_writers ops strict_outputs fn')
Proof
  BETA_TAC >> strip_tac >>
  `!v. LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)) =
       LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn'))` by
    (gen_tac >> qpat_assum `MAP _ _ = MAP _ _`
      (mp_tac o Q.AP_TERM `LENGTH o FILTER (\p. MEM v (SND p))`) >>
     simp[FILTER_MAP, o_DEF]) >>
  eq_tac >> rpt strip_tac >>
  qpat_assum `MAP _ _ = MAP _ _`
    (mp_tac o Q.AP_TERM `MEM (inst.inst_opcode,inst.inst_outputs)`) >>
  simp[MEM_MAP] >> metis_tac[]
QED

Triviality writer_occurrences_at_single:
  !code. FILTER (\i. MEM v i.inst_outputs) code = [i] ==>
    FLAT (MAP (\j. MAP (K j) (FILTER ($= v) j.inst_outputs)) code) =
      MAP (K i) (FILTER ($= v) i.inst_outputs)
Proof
  rewrite_tac[FILTER_EQ_CONS] >> rpt strip_tac >>
  `!is. FILTER (\j. MEM v j.inst_outputs) is = [] ==>
      FLAT (MAP (\j. MAP (K j) (FILTER ($= v) j.inst_outputs)) is) = []` by
    simp[FILTER_EQ_NIL, FLAT_EQ_NIL, EVERY_MAP, EVERY_MEM] >>
  first_x_assum (fn th => mp_tac (Q.SPEC `l1` th) >> mp_tac (Q.SPEC `l2` th)) >>
  simp[MAP_APPEND, FLAT_APPEND]
QED

Theorem nonassign_single_writers_icf_outputs:
  ASSIGN NOTIN ops ==>
  (^single_writers ops T fn <=> icf_outputs_single_def ops fn)
Proof
  BETA_TAC >> strip_tac >> eq_tac
  >- (simp[icf_outputs_single_def_lookup] >> rpt strip_tac >>
      `FILTER (\j. MEM v j.inst_outputs) (fn_insts fn) = [inst]` by
        (irule single_writer_filter >> simp[MEM_FILTER] >> metis_tac[]) >>
      `FILTER ($= v) inst.inst_outputs = [v]` by metis_tac[ALL_DISTINCT_FILTER] >>
      drule writer_occurrences_at_single >> simp[GSYM fn_var_defs_producers] >>
      Cases_on `FLOOKUP (fn_var_defs fn) v` >> simp[]) >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  `!v. MEM v inst.inst_outputs ==> FILTER ($= v) inst.inst_outputs = [v] /\
       FILTER (\j. MEM v j.inst_outputs) (fn_insts fn) = [inst]` by
     (rpt strip_tac >> drule_all icf_outputs_single_def_writer_filter >> simp[] >> strip_tac >>
      drule writer_occurrences_at_single >> simp[GSYM fn_var_defs_producers] >>
      `FLOOKUP (fn_var_defs fn) v = SOME [inst]` by metis_tac[icf_outputs_single_def_lookup] >>
      Cases_on `FILTER ($= v) inst.inst_outputs` >> gvs[MEM_FILTER] >>
      Cases_on `t` >> gvs[] >>
      qpat_x_assum `FILTER ($= v) _ = [_]` (mp_tac o Q.AP_TERM `MEM v`) >>
      simp[MEM_FILTER] >> metis_tac[]) >>
  conj_tac >- metis_tac[ALL_DISTINCT_FILTER] >> simp[]
QED

Theorem inline_one_site_nonassign_single_writers:
  !ops strict caller callee site ist out ist' C.
    inline_one_site caller callee site ist = SOME (out,ist') /\
    inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
    MEM caller (reachable_ctx C).ctx_functions /\
    MEM callee (reachable_ctx C).ctx_functions /\
    ^single_writers ops strict caller /\ ^single_writers ops strict callee ==>
    ^single_writers ops strict out
Proof
  BETA_TAC >> qx_genl_tac [`ops`,`strict_outputs`] >> rpt gen_tac >> strip_tac >> drule inline_one_site_cases >>
  disch_then (REPEAT_TCL CHOOSE_THEN
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) >>
  `^single_writers ops strict_outputs raw` by
    (drule find_invoke_site_indices >> simp[] >> strip_tac >>
     qabbrev_tac `bb = EL b caller.fn_blocks` >>
     qabbrev_tac `call = EL i bb.bb_instructions` >>
     `MEM call (fn_insts caller)` by
       (simp[Abbr `call`, fn_insts_def, MEM_fn_insts_blocks_iff] >>
        qexists_tac `bb` >> simp[Abbr `bb`, EL_MEM]) >>
     `ALL_DISTINCT (fn_insts caller)` by
       (fs[inliner_shape_ok_at_def, o1_ctx_shape_at_def, o1_fn_shape_at_def,
           EVERY_MEM] >>
        metis_tac[wf_function_def, fn_inst_ids_distinct_all_distinct, ALL_DISTINCT_MAP]) >>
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
     `oEL b caller.fn_blocks = SOME bb /\ call = EL i bb.bb_instructions` by
       simp[oEL_THM, Abbr `bb`, Abbr `call`] >>
     mp_tac (Q.INST [`p` |-> `inline_prefix ist.is_inline_count`,
       `r` |-> `return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter`,
       `n` |-> `ist.is_next_inst_id`, `k` |-> `i`]
       (BETA_RULE inline_call_site_nonassign_single_writers)) >>
     asm_rewrite_tac []) >>
  qpat_x_assum `(_ /\ out = raw) \/ _` strip_assume_tac >> gvs[] >>
  mp_tac (Q.INST [`cut` |-> `(EL b caller.fn_blocks).bb_label`,
    `ret` |-> `return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter`,
    `rb` |-> `rb`, `raw` |-> `raw`] fix_inline_phis_writer_projection) >>
  metis_tac[BETA_RULE single_writers_projection]
QED

Theorem inline_one_site_dalloca_single_writers:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
  MEM caller (reachable_ctx C).ctx_functions /\ MEM callee (reachable_ctx C).ctx_functions /\
  icf_outputs_single_def {DALLOCA} caller /\ icf_outputs_single_def {DALLOCA} callee ==>
  icf_outputs_single_def {DALLOCA} out
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`{DALLOCA}`,`T`,`caller`,`callee`,`site`,`ist`,`out`,`ist'`,`C`]
    inline_one_site_nonassign_single_writers) >>
  simp[SIMP_RULE (srw_ss()) [] (Q.INST [`ops` |-> `{DALLOCA}`]
    nonassign_single_writers_icf_outputs)]
QED
