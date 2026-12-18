Theory o1CodeEndSueTransport
Ancestors
  o1ContractSue o1LabelFlowSueNegative o1LabelFlowLateSue singleUseExpansionSupplySim
  singleUseExpansionSupplyProofs singleUseExpansionDefs o1PassContract
  codegenSymRel irSupply venomInst venomFnScheduleRunner venomFnInstsProofs list
  o1PassLift o1ContractCfgNorm lowerDloadSourceInterface
  singleUseExpansionBlockSegments singleUseExpansionJoinFold singleUseExpansionJoinOrigin
  singleUseExpansionJoinEdges

(* At an aligned boundary the copy and its use are linked by the actual
   segment, not by a separate expansion of the whole block. *)
Theorem sue_segment_project_ready[local]:
  i.inst_opcode <> PHI /\ sue_block_seg_rel dfg s g i segment /\
  sue_segment_copies f s i segment /\
  (!v. MEM (Var v) i.inst_operands ==> project v = Var v) /\
  (!a. MEM a segment ==> MEM a (fn_insts g)) /\
  (!a op v. MEM a (fn_insts g) /\ a.inst_opcode = ASSIGN /\
    a.inst_operands = [op] /\ a.inst_outputs = [v] /\
    ~MEM v s.irs_used_vars ==> project v = op) ==>
  MAP (\op. case op of Var x => project x | other => other)
    (LAST segment).inst_operands = i.inst_operands
Proof
  strip_tac >> drule_all sue_block_seg_operand_provenance >> strip_tac >>
  `LIST_REL (\op nop. op = (case nop of Var x => project x | other => other))
    i.inst_operands (LAST segment).inst_operands` suffices_by
    simp[GSYM LIST_REL_MAP2] >>
  qpat_x_assum `LIST_REL _ _ _` mp_tac >>
  simp[LIST_REL_EL_EQN] >> strip_tac >> simp[] >> rpt strip_tac >>
  qpat_x_assum `!n. n < LENGTH _ ==> _ \/ _` (qspec_then `n` mp_tac) >>
  simp[] >> strip_tac >> gvs[]
  >- (Cases_on `EL n i.inst_operands` >> simp[] >> metis_tac[EL_MEM]) >>
  `~MEM v s.irs_used_vars` by
    (fs[sue_segment_copies_def,EVERY_MEM] >> metis_tac[CONS_11]) >>
  `segment <> []` by metis_tac[sue_block_seg_shape] >>
  `MEM a segment` by metis_tac[rich_listTheory.MEM_FRONT_NOT_NIL] >> metis_tac[]
QED

Definition sue_codecopy_old_op_def[local]:
  sue_codecopy_old_op s op <=> (?w. op = Var w /\ MEM w s.irs_used_vars) \/
                              (?c. op = Lit c)
End

Definition sue_codecopy_join_seg_def[local]:
  sue_codecopy_join_seg f s seg <=>
    seg <> [] /\
    EVERY (\a. a.inst_opcode = ASSIGN /\
      ?op. a.inst_operands = [op] /\ sue_codecopy_old_op s op) (FRONT seg) /\
    ((LAST seg).inst_opcode = ASSIGN ==> MEM (LAST seg) (fn_insts f))
End

Definition sue_codecopy_join_map_def[local]:
  sue_codecopy_join_map f s m <=>
    !i. MEM i (fn_insts f) ==> sue_codecopy_join_seg f s (sue_join_segment m i)
End

Theorem sue_codecopy_join_map_update[local]:
  sue_codecopy_join_map f s m /\ sue_codecopy_join_seg f s seg ==>
  sue_codecopy_join_map f s (m |+ (k,seg))
Proof
  simp[sue_codecopy_join_map_def,sue_join_segment_update] >>
  rpt strip_tac >> IF_CASES_TAC >> simp[]
QED

Theorem sue_codecopy_join_map_edge[local]:
  sue_codecopy_join_map f s m /\ MEM v s.irs_used_vars /\
  sue_expand_phi_edge_supply f.fn_blocks ids live (phi,d,m,t) (n,(l,v)) =
    (phi',d',m',t') ==>
  sue_codecopy_join_map f s m' /\ phi'.inst_opcode = phi.inst_opcode
Proof
  strip_tac >>
  qpat_x_assum `sue_expand_phi_edge_supply _ _ _ _ _ = _` mp_tac >>
  simp[sue_expand_phi_edge_supply_def] >> IF_CASES_TAC >> simp[]
  >- (strip_tac >> gvs[]) >>
  Cases_on `lookup_block l f.fn_blocks` >> simp[]
  >- (strip_tac >> gvs[]) >>
  rename1 `lookup_block _ _ = SOME pred` >>
  Cases_on `REVERSE pred.bb_instructions` >> simp[]
  >- (strip_tac >> gvs[]) >>
  rename1 `REVERSE pred.bb_instructions = term::_` >>
  Cases_on `sue_alloc_assign_supply t (Var v)` >> PairCases_on `r` >>
  simp[GSYM sue_join_segment_def] >> strip_tac >> gvs[] >>
  irule sue_codecopy_join_map_update >> simp[] >>
  `MEM term (fn_insts f)` by
    (irule MEM_fn_insts >> qexists_tac `pred` >>
     conj_tac >- metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
     `MEM term (REVERSE pred.bb_instructions)` by asm_rewrite_tac[MEM] >> fs[]) >>
  qpat_x_assum `sue_codecopy_join_map _ _ _` mp_tac >>
  simp[sue_codecopy_join_map_def] >> strip_tac >> first_x_assum drule >>
  drule sue_alloc_assign_supply_copy >> simp[sue_codecopy_join_seg_def,
    rich_listTheory.FRONT_APPEND_NOT_NIL,rich_listTheory.LAST_APPEND_NOT_NIL,
    sue_codecopy_old_op_def] >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem sue_codecopy_join_map_edges[local]:
  !edges phi d m t phi' d' m' t'.
    EVERY (\e. MEM (SND (SND e)) s.irs_used_vars) edges /\
    sue_codecopy_join_map f s m /\
    FOLDL (sue_expand_phi_edge_supply f.fn_blocks ids live) (phi,d,m,t) edges =
      (phi',d',m',t') ==>
    sue_codecopy_join_map f s m' /\ phi'.inst_opcode = phi.inst_opcode
Proof
  Induct >- (simp[] >> rpt strip_tac >> gvs[]) >>
  gen_tac >> PairCases_on `h` >> simp[] >> rpt gen_tac >> strip_tac >>
  Cases_on `sue_expand_phi_edge_supply f.fn_blocks ids live (phi,d,m,t) (h0,h1,h2)` >>
  PairCases_on `r` >> gvs[] >>
  drule_all sue_codecopy_join_map_edge >> strip_tac >>
  first_x_assum drule_all >> simp[]
QED

Theorem sue_codecopy_join_map_step[local]:
  ir_supply_covers_fn s f /\ MEM i (fn_insts f) /\
  sue_codecopy_join_map f s (FST (SND st)) ==>
  sue_codecopy_join_map f s (FST (SND
    (sue_expand_join_inst_supply f.fn_blocks ids live st i)))
Proof
  PairCases_on `st` >> simp[] >> strip_tac >>
  Cases_on `i.inst_opcode = PHI` >> simp[sue_expand_join_inst_supply_def]
  >- (`EVERY (\e. MEM (SND (SND e)) s.irs_used_vars)
          (MAPi (\n e. (n,e)) (phi_pairs i.inst_operands))` by
        (simp[EVERY_MEM,indexedListsTheory.MEM_MAPi] >> rpt strip_tac >> gvs[] >>
         Cases_on `EL n (phi_pairs i.inst_operands)` >> gvs[] >>
         metis_tac[EL_MEM,cfgNormBaseTheory.phi_pairs_mem_var,sue_supply_operand_covered]) >>
      qmatch_goalsub_abbrev_tac `FOLDL _ _ es` >>
      Cases_on `FOLDL (sue_expand_phi_edge_supply f.fn_blocks ids live)
                     (i,st0,st1,st2) es` >> PairCases_on `r` >> simp[] >>
      drule_all sue_codecopy_join_map_edges >> strip_tac >>
      irule sue_codecopy_join_map_update >> simp[sue_codecopy_join_seg_def]) >>
  Cases_on `sue_should_skip i.inst_opcode` >> simp[] >>
  Cases_on `sue_expand_inst_supply st0 st2 i` >>
  simp[GSYM sue_join_segment_front_lookup] >>
  irule sue_codecopy_join_map_update >> simp[] >>
  drule sue_expand_inst_supply_nonempty >> strip_tac >>
  drule sue_expand_inst_supply_last >> strip_tac >>
  drule sue_expand_inst_supply_precise_provenance >> strip_tac >>
  `EVERY (\a. a.inst_opcode = ASSIGN /\ ?op. a.inst_operands = [op] /\
      sue_codecopy_old_op s op) (FRONT (sue_join_segment st1 i))` by
    (fs[sue_codecopy_join_map_def,sue_codecopy_join_seg_def] >> metis_tac[]) >>
  gvs[sue_codecopy_join_seg_def,rich_listTheory.FRONT_APPEND_NOT_NIL,
      rich_listTheory.LAST_APPEND_NOT_NIL] >>
  conj_tac
  >- (simp[EVERY_MEM] >> rpt strip_tac >>
      qpat_x_assum `EVERY _ (FRONT q)` (mp_tac o REWRITE_RULE[EVERY_MEM]) >>
      disch_then drule >> simp[sue_codecopy_old_op_def] >>
      metis_tac[sue_supply_operand_covered]) >>
  strip_tac >> gvs[sue_should_skip_def]
QED

(* Code-end roots and ASSIGNs need only a source witness, not an
   instruction-by-instruction bijection at potentially repeated IDs. *)
Theorem sue_codecopy_join_origins[local]:
  ir_supply_inst_ok s /\ ir_supply_covers_fn s f /\
  ~EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
  sue_expand_function_supply s f = (g,t) /\ MEM a (fn_insts g) ==>
  ((a.inst_opcode = ASSIGN /\ ?op v. a.inst_operands = [op] /\
     sue_codecopy_old_op s op /\ a.inst_outputs = [v] /\ ~MEM v s.irs_used_vars) \/
   (?i. MEM i (fn_insts f) /\ a.inst_opcode = i.inst_opcode /\
      a.inst_outputs = i.inst_outputs /\
      (a.inst_opcode = ASSIGN ==> a = i) /\
      (a.inst_opcode = ADD ==>
       LIST_REL (\x y. !l. y = Label l ==> x = Label l) i.inst_operands a.inst_operands)))
Proof
  strip_tac >>
  `sue_codecopy_join_map f s (FST (SND (sue_join_fold f s)))` by
    (ho_match_mp_tac (BETA_RULE (Q.INST [`P` |->
        `\st. sue_codecopy_join_map f s (FST (SND st))`] sue_join_fold_preserves)) >>
     conj_tac >- simp[sue_codecopy_join_map_def,sue_codecopy_join_seg_def,
                       sue_join_segment_def] >>
     rpt strip_tac >> irule sue_codecopy_join_map_step >> simp[]) >>
  Cases_on `sue_join_fold f s` >> PairCases_on `r` >>
  drule_all sue_expand_function_supply_join >> strip_tac >>
  gvs[sue_join_project_fn_insts,MEM_FLAT,MEM_MAP] >>
  rename1 `MEM i (fn_insts f)` >>
  drule_all sue_join_fold_segment_origin >> strip_tac >>
  `sue_codecopy_join_seg f s (sue_join_segment r0 i)` by
    fs[sue_codecopy_join_map_def] >>
  Cases_on `MEM a pre`
  >- (`MEM a (FRONT (sue_join_segment r0 i))` by simp[rich_listTheory.FRONT_APPEND] >>
      `?v. a.inst_outputs = [v]` by
        (fs[EVERY_MEM] >> metis_tac[]) >>
      `MEM v a.inst_outputs` by simp[] >>
      `~MEM v s.irs_used_vars` by
        (drule_all sue_join_fold_copy_fresh >> simp[]) >>
      disj1_tac >> fs[sue_codecopy_join_seg_def,EVERY_MEM] >> metis_tac[]) >>
  disj2_tac >>
  `a = LAST (sue_join_segment r0 i)` by
    fs[rich_listTheory.FRONT_APPEND,rich_listTheory.LAST_APPEND] >>
  Cases_on `a.inst_opcode = ASSIGN`
  >- (`MEM a (fn_insts f)` by metis_tac[sue_codecopy_join_seg_def] >>
      qexists_tac `a` >> simp[]) >>
  qexists_tac `j` >>
  gvs[rich_listTheory.LAST_APPEND, LIST_REL_EL_EQN] >> metis_tac[]
QED

Theorem sue_codecopy_unjoined_origins[local]:
  ir_supply_inst_ok s /\ ir_supply_covers_fn s f /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
  sue_expand_function_supply s f = (g,t) /\ MEM a (fn_insts g) ==>
  ((a.inst_opcode = ASSIGN /\ ?op v. a.inst_operands = [op] /\
     sue_codecopy_old_op s op /\ a.inst_outputs = [v] /\ ~MEM v s.irs_used_vars) \/
   (?i. MEM i (fn_insts f) /\ a.inst_opcode = i.inst_opcode /\
      a.inst_outputs = i.inst_outputs /\
      (a.inst_opcode = ASSIGN /\ a.inst_outputs <> [] ==> a = i) /\
      (a.inst_opcode = ADD ==>
       LIST_REL (\x y. !l. y = Label l ==> x = Label l) i.inst_operands a.inst_operands)))
Proof
  strip_tac >>
  Cases_on `sue_expand_blocks_supply (dfg_build_function f) s f.fn_blocks` >>
  `sue_expand_insts_supply (dfg_build_function f) s (fn_insts f) = (fn_insts g,t)` by
    (gvs[sue_expand_function_supply_def,fn_insts_def,
         venomWfPropsTheory.fn_insts_blocks_flat] >>
     drule sue_expand_blocks_supply_flat >> simp[]) >>
  drule_at (Pat `sue_expand_insts_supply _ _ _ = _`)
    (Q.INST [`protected` |-> `s.irs_used_vars`] sue_expand_insts_supply_origins) >>
  disch_then (qspec_then `s` mp_tac) >>
  simp[] >> (impl_tac >- metis_tac[sue_supply_operand_covered]) >> strip_tac >>
  qpat_x_assum `!j. MEM j (fn_insts g) ==> _` drule >> strip_tac
  >- (disj1_tac >> simp[sue_codecopy_old_op_def] >> metis_tac[]) >>
  disj2_tac >> Cases_on `a.inst_opcode = ASSIGN /\ a.inst_outputs <> []`
  >- (qexists_tac `a` >> simp[] >> Cases_on `a.inst_outputs` >> fs[] >>
      `MEM h i.inst_outputs` by metis_tac[MEM] >>
      `MEM h s.irs_used_vars` by metis_tac[sue_supply_output_covered] >>
      `MEM h a.inst_outputs` by simp[] >>
      `sue_should_skip a.inst_opcode` by simp[sue_should_skip_def] >>
      metis_tac[sue_expand_insts_supply_old_skip]) >>
  qexists_tac `i` >> simp[] >> strip_tac >>
  irule LIST_REL_mono >> goal_assum (drule_at Any) >>
  simp[] >> metis_tac[venomStateTheory.operand_distinct]
QED

Theorem sue_codecopy_origins[local]:
  ir_supply_inst_ok s /\ ir_supply_covers_fn s f /\
  sue_expand_function_supply s f = (g,t) /\ MEM a (fn_insts g) ==>
  ((a.inst_opcode = ASSIGN /\ ?op v. a.inst_operands = [op] /\
     sue_codecopy_old_op s op /\ a.inst_outputs = [v] /\ ~MEM v s.irs_used_vars) \/
   (?i. MEM i (fn_insts f) /\ a.inst_opcode = i.inst_opcode /\
      a.inst_outputs = i.inst_outputs /\
      (a.inst_opcode = ASSIGN /\ a.inst_outputs <> [] ==> a = i) /\
      (a.inst_opcode = ADD ==>
       LIST_REL (\x y. !l. y = Label l ==> x = Label l) i.inst_operands a.inst_operands)))
Proof
  strip_tac >> Cases_on `EVERY (\i. i.inst_opcode <> PHI) (fn_insts f)`
  >- (drule_all sue_codecopy_unjoined_origins >> simp[]) >>
  drule_all sue_codecopy_join_origins >> metis_tac[]
QED

Definition sue_codecopy_project_def[local]:
  sue_codecopy_project g s v =
    if MEM v s.irs_used_vars then Var v else
      @op. ?a. MEM a (fn_insts g) /\ a.inst_opcode = ASSIGN /\
               a.inst_outputs = [v] /\ a.inst_operands = [op]
End

Theorem sue_codecopy_project_copy[local]:
  ir_supply_inst_ok s /\ ir_supply_covers_fn s f /\
  sue_expand_function_supply s f = (g,t) /\ MEM a (fn_insts g) /\
  a.inst_opcode = ASSIGN /\ a.inst_outputs = [v] /\ a.inst_operands = [op] /\
  ~MEM v s.irs_used_vars ==> sue_codecopy_project g s v = op
Proof
  strip_tac >> simp[sue_codecopy_project_def] >> irule SELECT_UNIQUE >>
  simp[] >> gen_tac >> eq_tac
  >- (strip_tac >>
      `MEM v a.inst_outputs /\ MEM v a'.inst_outputs` by simp[] >>
      `a' = a` by metis_tac[sue_expand_function_supply_fresh_unique] >> gvs[]) >>
  strip_tac >> qexists_tac `a` >> simp[]
QED

Theorem sue_codecopy_seed_back[local]:
  ir_supply_inst_ok s /\ ir_supply_covers_fn s f /\
  sue_expand_function_supply s f = (g,t) /\ MEM a (fn_insts g) /\
  a.inst_opcode = ADD /\ a.inst_operands = [Label "code_end"; offset] /\
  MEM v a.inst_outputs ==> MEM v s.irs_used_vars /\ code_end_var f v
Proof
  strip_tac >> drule_all sue_codecopy_origins >> simp[] >> strip_tac >>
  `?op. i.inst_operands = [op; Label "code_end"]` by
    fs[LIST_REL_CONS2] >>
  metis_tac[sue_supply_output_covered, code_end_var_rules]
QED

Theorem sue_codecopy_assign_back[local]:
  ir_supply_inst_ok s /\ ir_supply_covers_fn s f /\
  sue_expand_function_supply s f = (g,t) /\ MEM a (fn_insts g) /\
  a.inst_opcode = ASSIGN /\ a.inst_operands = [Var y] /\ MEM v a.inst_outputs ==>
  MEM y s.irs_used_vars /\
  ((MEM a (fn_insts f) /\ MEM v s.irs_used_vars) \/
   (~MEM v s.irs_used_vars /\ a.inst_outputs = [v]))
Proof
  strip_tac >> drule_all sue_codecopy_origins >> simp[] >> strip_tac
  >- gvs[sue_codecopy_old_op_def] >>
  `a.inst_outputs <> []` by (Cases_on `a.inst_outputs` >> fs[]) >>
  gvs[] >> metis_tac[sue_supply_operand_covered,sue_supply_output_covered,MEM]
QED

Theorem sue_codecopy_project_code_end[local]:
  !g v. code_end_var g v ==>
    !s f t. ir_supply_inst_ok s /\ ir_supply_covers_fn s f /\
      sue_expand_function_supply s f = (g,t) ==>
    ?x. sue_codecopy_project g s v = Var x /\ code_end_var f x
Proof
  Induct_on `code_end_var` >> rpt strip_tac
  >- (drule_all sue_codecopy_seed_back >> strip_tac >>
      qexists_tac `v` >> simp[sue_codecopy_project_def]) >>
  rename1 `MEM x inst.inst_outputs` >>
  rename1 `inst.inst_operands = [Var y]` >>
  drule_all sue_codecopy_assign_back >> strip_tac >>
  `code_end_var f y` by
    (qpat_x_assum `!s f t. _ ==> _` drule_all >> simp[sue_codecopy_project_def])
  >- (qexists_tac `x` >> simp[sue_codecopy_project_def] >>
      metis_tac[code_end_var_rules]) >>
  qexists_tac `y` >> simp[] >> metis_tac[sue_codecopy_project_copy]
QED

Theorem sue_frame_codecopy_projection:
  ir_supply_inst_ok supply /\ ir_supply_covers_fn supply fn /\
  sue_expand_function_supply supply fn = (fn',supply') /\
  sue_frame_align C C' fn fn' s0 inst' t /\ inst'.inst_opcode = CODECOPY ==>
  ?inst u project.
    frame_reach C fn s0 inst u /\ inst.inst_opcode = CODECOPY /\
    MAP (\op. case op of Var x => project x | other => other)
      inst'.inst_operands = inst.inst_operands /\
    LIST_REL (\op newop. eval_operand newop t = eval_operand op u)
      inst.inst_operands inst'.inst_operands /\
    execution_frame u = execution_frame t /\
    (!v. code_end_var fn' v ==> ?x. project v = Var x /\ code_end_var fn x)
Proof
  strip_tac >>
  qpat_x_assum `sue_expand_function_supply _ _ = _` kall_tac >>
  qpat_x_assum `sue_frame_align _ _ _ _ _ _ _` mp_tac >>
  pure_rewrite_tac[sue_frame_align_def] >>
  disch_then (qx_choosel_then [`bb`,`bb_prime`,`bs`,`segs`,`i`,`j`,`u`,`b`]
    strip_assume_tac) >> gvs[] >>
  drule_all sue_frame_segment_at >> strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `MEM (bb with bb_instructions := FLAT segs) fn'.fn_blocks` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `MEM (EL u.vs_inst_idx bb.bb_instructions) (fn_insts fn)` by
    metis_tac[MEM_fn_insts,EL_MEM] >>
  `!a. MEM a (EL u.vs_inst_idx segs) ==> MEM a (fn_insts fn')` by
    (rpt strip_tac >> irule MEM_fn_insts >>
     qexists_tac `bb with bb_instructions := FLAT segs` >> simp[MEM_FLAT] >>
     qexists_tac `EL u.vs_inst_idx segs` >> simp[EL_MEM]) >>
  qabbrev_tac `inst = EL u.vs_inst_idx bb.bb_instructions` >>
  qabbrev_tac `seg = EL u.vs_inst_idx segs` >>
  `!v. MEM (Var v) inst.inst_operands ==> MEM v (fn_ir_vars fn)` by
    metis_tac[sue_original_operand_covered,MEM_fn_insts,EL_MEM] >>
  drule_all sue_joined_segment_operand_eval >> strip_tac >> gvs[] >>
  `execution_frame u = execution_frame t` by metis_tac[sue_state_rel_def] >>
  qexistsl [`inst`,`u`,`sue_codecopy_project fn' bs`] >> simp[] >> conj_tac
  >- (irule sue_segment_project_ready >> simp[] >> conj_tac
      >- (simp[sue_codecopy_project_def] >> fs[pred_setTheory.SUBSET_DEF]) >>
      qexistsl [`dfg_build_function fn`,`fn`,`fn'`,`bs`] >> simp[] >>
      rpt strip_tac >> irule sue_codecopy_project_copy >> simp[] >> metis_tac[]) >>
  gvs[] >> rpt strip_tac >> drule sue_codecopy_project_code_end >>
  disch_then irule >> metis_tac[]
QED

Theorem sue_code_end_stage_pairs:
  ctx_pass_stage rpolicy (CFP_Simple VP_SingleUseExpansion) view C C' /\
  o1_ctx_shape C /\ EVERY wf_ssa C.ctx_functions /\
  EVERY (o1_fn_row 6) C.ctx_functions ==>
  LIST_REL (\f g. g.fn_name = f.fn_name /\ fn_entry_label g = fn_entry_label f /\
    frame_sim L C C' f g /\
    wf_ssa f /\ fn_inst_wf f /\ wf_function f /\
    EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts f) /\
    ?si sj. ir_supply_inst_ok si /\ ir_supply_covers_fn si f /\
      sue_expand_function_supply si f = (g,sj)) C.ctx_functions C'.ctx_functions
Proof
  strip_tac >> `ctx_bisim C C'` by metis_tac[sue_stage_bisim] >>
  drule sue_stage_functions >> strip_tac >>
  gvs[LIST_REL_EL_EQN] >> rpt strip_tac >>
  rename1 `n < LENGTH C'.ctx_functions` >> first_x_assum drule >> strip_tac >>
  drule sue_expand_function_supply_identity >> strip_tac >> simp[] >>
  `wf_ssa (EL n C.ctx_functions) /\ fn_inst_wf (EL n C.ctx_functions) /\
   wf_function (EL n C.ctx_functions) /\
   EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts (EL n C.ctx_functions))` by
    (gvs[o1_ctx_shape_def, o1_fn_shape_def, o1_fn_row_def, EVERY_EL] >> metis_tac[]) >>
  simp[] >- (irule sue_expand_function_supply_frame_sim >> metis_tac[]) >>
  metis_tac[]
QED

Theorem sue_code_end_stage_preserves_under_requests:
  ctx_pass_stage rpolicy (CFP_Simple VP_SingleUseExpansion) view C C' /\
  o1_ctx_shape C /\ EVERY wf_ssa C.ctx_functions /\
  EVERY (o1_fn_row 6) C.ctx_functions /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  code_end_offset_ok (\ctx fn inst s. raw_reachable vs ctx fn inst s /\ P s.vs_requests) C ==>
  code_end_offset_ok (\ctx fn inst s. raw_reachable vs ctx fn inst s /\ P s.vs_requests) C'
Proof
  strip_tac >>
  `ctx_bisim C C'` by metis_tac[sue_stage_bisim] >>
  drule_all sue_code_end_stage_pairs >>
  disch_then (qspec_then `vs.vs_labels` assume_tac) >>
  simp[code_end_offset_ok_def] >> rpt gen_tac >> strip_tac >>
  rename1 `raw_reachable vs C' fn inst vs'` >>
  `frame_origin vs C C' fn inst vs'` by
    (irule frame_sim_raw_origins >> simp[] >>
     fs[ctx_pass_stage_def] >>
     irule LIST_REL_mono >> goal_assum (drule_at Any) >> simp[]) >>
  qpat_x_assum `frame_origin _ _ _ _ _ _` mp_tac >>
  pure_rewrite_tac[frame_origin_def] >>
  disch_then (qx_choosel_then [`source_fn`, `source_entry`] strip_assume_tac) >>
  rename1 `lookup_function source_name C.ctx_functions = SOME source_fn` >>
  drule list_rel_lookup_function >> simp[] >>
  disch_then (qspec_then `source_name` mp_tac) >> simp[optionTheory.OPTREL_def] >>
  strip_tac >>
  `sue_frame_align C C' source_fn fn source_entry inst vs'` by
    (irule sue_frame_reach_align >> metis_tac[]) >>
  drule_all sue_frame_codecopy_projection >>
  disch_then (qx_choosel_then [`source_inst`, `source_state`, `project`] strip_assume_tac) >>
  `?y. project x = Var y /\ code_end_var source_fn y` by metis_tac[] >>
  `?d z. source_inst.inst_operands = [d; Var y; z]` by
    (qpat_x_assum `MAP _ _ = _` mp_tac >> simp[] >> metis_tac[]) >>
  `eval_operand (Var y) source_state = SOME w` by
    (gvs[LIST_REL_EL_EQN] >> first_x_assum (qspec_then `1` mp_tac) >> simp[]) >>
  `raw_reachable vs C source_fn source_inst source_state` by metis_tac[frame_reach_raw_reachable] >>
  `source_state.vs_labels = vs'.vs_labels` by
    (qpat_x_assum `execution_frame _ = _` mp_tac >> simp[]) >>
  `P source_state.vs_requests` by
    (qpat_assum `execution_frame _ = _`
       (assume_tac o MATCH_MP o1FrameLockstepTheory.execution_frame_fields) >> simp[]) >>
  qpat_x_assum `code_end_offset_ok _ _` mp_tac >>
  simp[code_end_offset_ok_def] >> metis_tac[]
QED

Theorem sue_code_end_stage_preserves:
  ctx_pass_stage rpolicy (CFP_Simple VP_SingleUseExpansion) view C C' /\
  o1_ctx_shape C /\ EVERY wf_ssa C.ctx_functions /\
  EVERY (o1_fn_row 6) C.ctx_functions /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  code_end_offset_ok (raw_reachable vs) C ==>
  code_end_offset_ok (raw_reachable vs) C'
Proof
  `(\ctx fn inst s. raw_reachable vs ctx fn inst s) = raw_reachable vs` by
    simp_tac bool_ss [FUN_EQ_THM] >>
  mp_tac (Q.INST [`P` |-> `\_. T`] sue_code_end_stage_preserves_under_requests) >>
  asm_simp_tac bool_ss []
QED

Theorem sue_code_end_run_contract:
  o1_stage_contract rpolicy D (EL 6 o1_fn_passes)
    (o1_walk_view rpolicy 6) (o1_pre 6)
    (\C s. o1_inv D 6 C s /\ code_end_offset_ok (raw_reachable s) C)
    (\C s. o1_inv D 7 C s /\ code_end_offset_ok (raw_reachable s) C)
Proof
  mp_tac sue_stage_walk >>
  simp[o1_run_contract_def, o1_stage_contract_def] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  `ctx_sim_fuel (pass_fuel (EL 6 o1_fn_passes) C') D C C' s s /\
   o1_inv D 7 C' s` by (first_x_assum irule >> simp[]) >>
  simp[] >>
  `EL 6 o1_fn_passes = CFP_Simple VP_SingleUseExpansion` by EVAL_TAC >>
  fs[o1_inv_def, o1_ssa_inv_def, o1_run_state_ok_def,
     unitTransformDefsTheory.o1_initial_state_ok_def] >>
  irule sue_code_end_stage_preserves >>
  simp[] >> qexistsl [`C`, `rpolicy`, `o1_walk_view rpolicy 6`] >>
  fs[o1_pre_def, o1_fn_row_def, o1_lowered_inv_def]
QED
