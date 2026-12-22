Theory o2WalkSueNames
Ancestors
  singleUseExpansionDefs singleUseExpansionJoinFold singleUseExpansionSupplySim
  venomInst irSupply cfgNormBase venomWfProps venomFnInstsProofs
  finite_map indexedLists list rich_list string

Overload sue_walk_operand_vars[local] = ``
  \P ops. !v. MEM (Var v) ops ==> P v``

Overload sue_walk_inst_vars[local] = ``
  \P i. EVERY P (inst_ir_vars i)``

Triviality sue_walk_alloc_vars:
  sue_alloc_assign_supply s op = (a,new_op,t) /\
  sue_walk_operand_vars P [op] /\ (!v. isPREFIX "formal_var_" v ==> P v) ==>
  sue_walk_inst_vars P a /\ sue_walk_operand_vars P [new_op]
Proof
  strip_tac >>
  qpat_x_assum `sue_alloc_assign_supply _ _ = _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [sue_alloc_assign_supply_def, AllCaseEqs(), PULL_EXISTS]) >>
  drule fresh_ir_var_contract >> strip_tac >>
  rename1 `fresh_ir_var s = (vn,_)` >>
  `isPREFIX "formal_var_" vn` by metis_tac[IS_PREFIX_APPEND] >>
  `P vn` by metis_tac[] >>
  qpat_x_assum `vn = STRCAT _ _` kall_tac >>
  BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >>
  qpat_x_assum `_ = a` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `_ = new_op` (SUBST_ALL_TAC o SYM) >>
  fs[inst_ir_vars_def, inst_uses_def, EVERY_MEM, MEM_operand_vars_eq_Var]
  >> metis_tac[]
QED

Triviality sue_walk_expand_ops_vars:
  !ops s k assigns new_ops t. sue_expand_ops_supply dfg i s ops k = (assigns,new_ops,t) /\
  sue_walk_operand_vars P ops /\ (!v. isPREFIX "formal_var_" v ==> P v) ==>
  EVERY (sue_walk_inst_vars P) assigns /\ sue_walk_operand_vars P new_ops
Proof
  Induct >- simp[sue_expand_ops_supply_def] >>
  rpt gen_tac >> simp_tac bool_ss [Once sue_expand_ops_supply_def] >>
  IF_CASES_TAC
  >- (Cases_on `sue_alloc_assign_supply s h` >> PairCases_on `r` >>
      rename1 `sue_alloc_assign_supply s h = (a,nop,s1)` >>
      Cases_on `sue_expand_ops_supply dfg i s1 ops (k + 1)` >> PairCases_on `r` >>
      asm_simp_tac bool_ss [LET_THM, pairTheory.UNCURRY, pairTheory.PAIR_EQ, EVERY_DEF, MEM] >>
      strip_tac >> gvs[Excl "isPREFIX"] >>
      `!v. Var v = h ==> P v` by (fs[Excl "isPREFIX"] >> metis_tac[]) >>
      drule_all_then strip_assume_tac (SIMP_RULE bool_ss [MEM] sue_walk_alloc_vars) >>
      fs[Excl "isPREFIX"] >> metis_tac[]) >>
  Cases_on `sue_expand_ops_supply dfg i s ops (k + 1)` >> PairCases_on `r` >>
  asm_simp_tac bool_ss [LET_THM, pairTheory.UNCURRY, pairTheory.PAIR_EQ, EVERY_DEF, MEM] >>
  strip_tac >> gvs[Excl "isPREFIX"] >> metis_tac[]
QED

Triviality sue_walk_expand_inst_vars:
  sue_expand_inst_supply dfg s i = (out,t) /\
  sue_walk_inst_vars P i /\ (!v. isPREFIX "formal_var_" v ==> P v) ==>
  EVERY (sue_walk_inst_vars P) out
Proof
  simp[sue_expand_inst_supply_def, Excl "isPREFIX"] >> IF_CASES_TAC >> simp[Excl "isPREFIX"]
  >- (strip_tac >> gvs[]) >>
  pairarg_tac >> fs[] >> strip_tac >> gvs[] >>
  mp_tac (Q.SPECL [`python_stack_operands i.inst_opcode i.inst_operands`, `s`, `0`]
    (Q.INST [`i` |-> `i with inst_operands := python_stack_operands i.inst_opcode i.inst_operands`]
      sue_walk_expand_ops_vars)) >>
  disch_then (qspecl_then [`assigns`, `new_ops`, `s1`] mp_tac) >>
  fs[inst_ir_vars_def, inst_uses_def, EVERY_MEM, MEM_operand_vars_eq_Var] >>
  metis_tac[]
QED

Triviality sue_walk_expand_insts_vars:
  !xs s ys t. sue_expand_insts_supply dfg s xs = (ys,t) /\
  EVERY (sue_walk_inst_vars P) xs /\ (!v. isPREFIX "formal_var_" v ==> P v) ==>
  EVERY (sue_walk_inst_vars P) ys
Proof
  Induct >- simp[sue_expand_insts_supply_def] >>
  rpt gen_tac >> simp[Once sue_expand_insts_supply_def, Excl "isPREFIX"] >>
  Cases_on `sue_expand_inst_supply dfg s h` >> simp[Excl "isPREFIX"] >>
  rename1 `sue_expand_inst_supply dfg s h = (out,s1)` >>
  Cases_on `sue_expand_insts_supply dfg s1 xs` >>
  simp[Excl "isPREFIX"] >> strip_tac >> gvs[Excl "isPREFIX"] >>
  metis_tac[BETA_RULE sue_walk_expand_inst_vars]
QED

Triviality sue_walk_expand_blocks_vars:
  !bbs s bbs' t. sue_expand_blocks_supply dfg s bbs = (bbs',t) /\
  EVERY (\bb. EVERY (sue_walk_inst_vars P) bb.bb_instructions) bbs /\
  (!v. isPREFIX "formal_var_" v ==> P v) ==>
  EVERY (\bb. EVERY (sue_walk_inst_vars P) bb.bb_instructions) bbs'
Proof
  Induct >- simp[sue_expand_blocks_supply_def] >>
  rpt gen_tac >> simp[Once sue_expand_blocks_supply_def, sue_expand_block_supply_def, Excl "isPREFIX"] >>
  Cases_on `sue_expand_insts_supply dfg s h.bb_instructions` >> simp[Excl "isPREFIX"] >>
  rename1 `sue_expand_insts_supply dfg s _ = (out,s1)` >>
  Cases_on `sue_expand_blocks_supply dfg s1 bbs` >>
  simp[Excl "isPREFIX"] >> strip_tac >> gvs[Excl "isPREFIX"] >>
  metis_tac[BETA_RULE sue_walk_expand_insts_vars]
QED

Overload sue_walk_edit_vars[local] = ``
  \P edits. !id xs. FLOOKUP edits id = SOME xs ==>
    xs <> [] /\ EVERY (sue_walk_inst_vars P) xs``

Triviality sue_walk_edit_update:
  sue_walk_edit_vars P edits /\ xs <> [] /\ EVERY (sue_walk_inst_vars P) xs ==>
  sue_walk_edit_vars P ((edits : num |-> instruction list) |+ (id,xs))
Proof
  rpt strip_tac >> fs[FLOOKUP_UPDATE, AllCaseEqs()] >> metis_tac[]
QED

Triviality sue_walk_edit_segment:
  sue_walk_inst_vars P i /\ sue_walk_edit_vars P edits ==>
  sue_join_segment edits i <> [] /\ EVERY (sue_walk_inst_vars P) (sue_join_segment edits i)
Proof
  Cases_on `FLOOKUP edits i.inst_id` >> simp[sue_join_segment_def] >> metis_tac[]
QED

Triviality sue_walk_edit_phi_edge:
  sue_walk_inst_vars P phi /\ sue_walk_edit_vars P edits /\ P v /\
  EVERY (\bb. EVERY (sue_walk_inst_vars P) bb.bb_instructions) bbs /\
  (!v. isPREFIX "formal_var_" v ==> P v) /\
  sue_expand_phi_edge_supply bbs ids live (phi,dfg,edits,s) (idx,(src,v)) =
    (new_phi,new_dfg,new_edits,t) ==>
  sue_walk_inst_vars P new_phi /\ sue_walk_edit_vars P new_edits
Proof
  strip_tac >> fs[sue_expand_phi_edge_supply_def, Excl "isPREFIX"] >>

  qpat_x_assum `(if _ then _ else _) = _` mp_tac >>
  IF_CASES_TAC >> simp[Excl "isPREFIX"] >- metis_tac[] >>
  Cases_on `lookup_block src bbs` >> simp[Excl "isPREFIX"] >- metis_tac[] >>
  rename1 `lookup_block src bbs = SOME pred` >>
  `MEM pred bbs` by metis_tac[selected_block_mem] >>
  Cases_on `REVERSE pred.bb_instructions` >> simp[Excl "isPREFIX"] >- metis_tac[] >>
  rename1 `REVERSE pred.bb_instructions = term :: rest` >>
  `MEM term pred.bb_instructions` by metis_tac[MEM_REVERSE, MEM] >>
  `sue_walk_inst_vars P term` by (fs[EVERY_MEM, Excl "isPREFIX"] >> metis_tac[]) >>
  Cases_on `sue_alloc_assign_supply s (Var v)` >> PairCases_on `r` >>
  strip_tac >> gvs[Excl "isPREFIX"] >>
  `sue_walk_operand_vars P [Var v]` by simp[] >>
  drule_all_then strip_assume_tac (BETA_RULE sue_walk_alloc_vars) >>
  conj_tac
  >- (fs[inst_ir_vars_def, inst_uses_def, EVERY_MEM, MEM_operand_vars_eq_Var] >>
      rpt strip_tac >- metis_tac[] >> drule MEM_LUPDATE_E >> metis_tac[]) >>
  pure_rewrite_tac[GSYM sue_join_segment_def] >>
  `sue_join_segment edits term <> [] /\
    EVERY (sue_walk_inst_vars P) (sue_join_segment edits term)` by
    metis_tac[BETA_RULE sue_walk_edit_segment] >>
  `EVERY (sue_walk_inst_vars P)
    (FRONT (sue_join_segment edits term) ++ [q; LAST (sue_join_segment edits term)])` by
    (Cases_on `sue_join_segment edits term` using SNOC_CASES >> fs[FRONT_APPEND]) >>
  mp_tac (Q.INST [`id` |-> `term.inst_id`,
    `xs` |-> `FRONT (sue_join_segment edits term) ++ [q; LAST (sue_join_segment edits term)]`]
    sue_walk_edit_update) >> simp[] >> metis_tac[]
QED

Triviality sue_walk_phi_edges_vars:
  sue_walk_inst_vars P i /\ sue_walk_edit_vars P edits /\
  EVERY (\bb. EVERY (sue_walk_inst_vars P) bb.bb_instructions) bbs /\
  (!v. isPREFIX "formal_var_" v ==> P v) /\
  FOLDL (sue_expand_phi_edge_supply bbs ids live) (i,dfg,edits,s)
    (MAPi (\k edge. (k,edge)) (phi_pairs i.inst_operands)) = (phi,new_dfg,new_edits,t) ==>
  sue_walk_inst_vars P phi /\ sue_walk_edit_vars P new_edits
Proof
  strip_tac >>
  qmatch_asmsub_abbrev_tac `FOLDL _ _ edges = _` >>
  `case FOLDL (sue_expand_phi_edge_supply bbs ids live) (i,dfg,edits,s) edges of
     (j,_,m,_) => sue_walk_inst_vars P j /\ sue_walk_edit_vars P m`
    suffices_by (simp[] >> metis_tac[]) >>
  match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) (Q.ISPEC
    `\st : instruction # dfg_analysis # (num |-> instruction list) # ir_supply.
       case st of (j,_,m,_) => sue_walk_inst_vars P j /\ sue_walk_edit_vars P m`
    sue_join_foldl_preserves)) >>
  simp[] >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> PairCases_on `st` >> PairCases_on `x` >> simp[] >>
  strip_tac >>
  `MEM (x1,x2) (phi_pairs i.inst_operands)` by
    (qpat_x_assum `MEM _ edges` mp_tac >>
     simp[Abbr `edges`, MEM_EL, PULL_EXISTS] >> rpt strip_tac >>
     qexists_tac `n` >> simp[] >>
     qpat_x_assum `(x0,x1,x2) = _` mp_tac >>
     asm_simp_tac (srw_ss()) [EL_MAPi] >> metis_tac[]) >>
  drule phi_pairs_mem_var >> strip_tac >>
  `P x2` by (fs[inst_ir_vars_def, inst_uses_def, EVERY_MEM, MEM_operand_vars_eq_Var] >>
    metis_tac[]) >>
  Cases_on `sue_expand_phi_edge_supply bbs ids live (st0,st1,st2,st3) (x0,x1,x2)` >>
  PairCases_on `r` >> simp[] >>
  drule_all_then strip_assume_tac (BETA_RULE sue_walk_edit_phi_edge) >> metis_tac[]
QED

Triviality sue_walk_join_inst_vars:
  sue_walk_inst_vars P i /\ sue_walk_edit_vars P edits /\
  EVERY (\bb. EVERY (sue_walk_inst_vars P) bb.bb_instructions) bbs /\
  (!v. isPREFIX "formal_var_" v ==> P v) ==>
  sue_walk_edit_vars P (FST (SND (sue_expand_join_inst_supply bbs ids live (dfg,edits,s) i)))
Proof
  strip_tac >> Cases_on `i.inst_opcode = PHI` >> simp[sue_expand_join_inst_supply_def]
  >- (qmatch_goalsub_abbrev_tac `FOLDL _ _ edges` >>
      Cases_on `FOLDL (sue_expand_phi_edge_supply bbs ids live) (i,dfg,edits,s) edges` >>
      PairCases_on `r` >> simp[] >>
      gvs[Abbr `edges`, Excl "isPREFIX"] >>
      drule_all_then strip_assume_tac (BETA_RULE sue_walk_phi_edges_vars) >>
      match_mp_tac (BETA_RULE sue_walk_edit_update) >> simp[] >>
      first_assum ACCEPT_TAC) >>
  Cases_on `sue_should_skip i.inst_opcode` >> simp[] >- first_assum ACCEPT_TAC >>
  Cases_on `sue_expand_inst_supply dfg s i` >>
  rename1 `sue_expand_inst_supply dfg s i = (out,t)` >>
  drule_then assume_tac sue_expand_inst_supply_nonempty >>
  drule_all_then assume_tac (BETA_RULE sue_walk_expand_inst_vars) >>
  simp[] >> match_mp_tac (BETA_RULE sue_walk_edit_update) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  Cases_on `FLOOKUP edits i.inst_id` >> simp[EVERY_MEM] >>
  fs[EVERY_MEM, Excl "isPREFIX"] >> metis_tac[MEM_FRONT_NOT_NIL]
QED

Triviality sue_walk_expand_function_vars:
  sue_expand_function_supply s f = (g,t) /\
  EVERY (\bb. EVERY (sue_walk_inst_vars P) bb.bb_instructions) f.fn_blocks /\
  (!v. isPREFIX "formal_var_" v ==> P v) ==>
  EVERY (\bb. EVERY (sue_walk_inst_vars P) bb.bb_instructions) g.fn_blocks
Proof
  strip_tac >> Cases_on `EVERY (\i. i.inst_opcode <> PHI) (fn_insts f)`
  >- (qpat_x_assum `sue_expand_function_supply _ _ = _` mp_tac >>
      asm_simp_tac (srw_ss()) [sue_expand_function_supply_def, LET_THM] >>
      Cases_on `sue_expand_blocks_supply (dfg_build_function f) s f.fn_blocks` >>
      simp[] >> strip_tac >> gvs[Excl "isPREFIX"] >>
      metis_tac[BETA_RULE sue_walk_expand_blocks_vars]) >>
  Cases_on `sue_join_fold f s` >> PairCases_on `r` >>
  rename1 `sue_join_fold f s = (dfg,edits,s1)` >>
  `sue_walk_edit_vars P (FST (SND (sue_join_fold f s)))` by
    (match_mp_tac (BETA_RULE (Q.ISPEC
       `\st : dfg_analysis # (num |-> instruction list) # ir_supply.
          sue_walk_edit_vars P (FST (SND st))` (Q.GEN `P` sue_join_fold_preserves))) >>
     simp[] >>
     rpt gen_tac >> PairCases_on `st` >> simp[] >> strip_tac >>
     match_mp_tac (BETA_RULE sue_walk_join_inst_vars) >> simp[Excl "isPREFIX"] >>
     fs[EVERY_MEM] >> metis_tac[fn_insts_mem_block]) >>
  drule_all_then strip_assume_tac sue_expand_function_supply_join >>
  gvs[EVERY_MAP, EVERY_FLAT, Excl "isPREFIX"] >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  rename1 `MEM bb f.fn_blocks` >>
  rename1 `MEM src_inst bb.bb_instructions` >>
  `sue_walk_inst_vars P src_inst` by (fs[EVERY_MEM, Excl "isPREFIX"] >> metis_tac[]) >>
  drule_all_then strip_assume_tac (Q.INST [`i` |-> `src_inst`] (BETA_RULE sue_walk_edit_segment)) >>
  fs[EVERY_MEM, Excl "isPREFIX"] >> metis_tac[]
QED

Theorem sue_expand_function_supply_vars_provenance:
  sue_expand_function_supply s f = (g,t) /\ MEM v (fn_ir_vars g) ==>
  MEM v (fn_ir_vars f) \/ isPREFIX "formal_var_" v
Proof
  strip_tac >>
  qabbrev_tac `P = \w. MEM w (fn_ir_vars f) \/ isPREFIX "formal_var_" w` >>
  `!w. isPREFIX "formal_var_" w ==> P w` by simp[Abbr `P`, Excl "isPREFIX"] >>
  `EVERY (\bb. EVERY (sue_walk_inst_vars P) bb.bb_instructions) f.fn_blocks` by
    (simp[EVERY_MEM, inst_ir_vars_def, Abbr `P`, fn_ir_vars_member, Excl "isPREFIX"] >>
     metis_tac[]) >>
  drule_all_then assume_tac (BETA_RULE sue_walk_expand_function_vars) >>
  `P v` by (fs[fn_ir_vars_member, EVERY_MEM, inst_ir_vars_def] >> metis_tac[]) >>
  fs[Abbr `P`, Excl "isPREFIX"]
QED
