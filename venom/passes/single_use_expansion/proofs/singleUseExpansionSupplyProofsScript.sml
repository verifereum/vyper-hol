(*
 * Supply freshness and structural contracts for configured SUE.
 *)

Theory singleUseExpansionSupplyProofs
Ancestors
  singleUseExpansionOperandSyntax singleUseExpansionDefs irSupply venomInst
  fcgDefs list finite_map dfgDefs
  singleUseExpansionJoinOrigin singleUseExpansionJoinFold venomFnInstsProofs
  basePtrProofs indexedLists rich_list

Theorem sue_alloc_assign_supply_contract:
  ir_supply_inst_ok s /\ sue_alloc_assign_supply s op = (a,newop,s') ==>
  ?v id.
    a.inst_id = id /\ a.inst_outputs = [v] /\ newop = Var v /\
    ~MEM v s.irs_used_vars /\
    s'.irs_used_vars = v::s.irs_used_vars /\
    ~MEM id s.irs_used_inst_ids /\
    s'.irs_used_inst_ids = id::s.irs_used_inst_ids /\
    ir_supply_inst_ok s'
Proof
  rpt strip_tac >>
  Cases_on `fresh_ir_var s` >>
  rename1 `fresh_ir_var s = (v,s1)` >>
  Cases_on `fresh_inst_id s1` >>
  rename1 `fresh_inst_id s1 = (id,s2)` >>
  gvs[sue_alloc_assign_supply_def] >>
  `~MEM v s.irs_used_vars /\
   s1.irs_used_vars = v::s.irs_used_vars /\
   s1.irs_used_inst_ids = s.irs_used_inst_ids /\
   s1.irs_next_inst = s.irs_next_inst` by
    metis_tac[fresh_ir_var_contract] >>
  `ir_supply_inst_ok s1` by
    gvs[ir_supply_inst_ok_def] >>
  `~MEM id s1.irs_used_inst_ids /\
   s'.irs_used_inst_ids = id::s1.irs_used_inst_ids /\
   s'.irs_used_vars = s1.irs_used_vars /\
   ir_supply_inst_ok s'` by
    metis_tac[fresh_inst_id_contract] >>
  gvs[]
QED


Definition sue_supply_extends_def:
  sue_supply_extends s s' <=>
    ?new_vars new_ids.
      s'.irs_used_vars = new_vars ++ s.irs_used_vars /\
      ALL_DISTINCT new_vars /\
      EVERY (\v. ~MEM v s.irs_used_vars) new_vars /\
      s'.irs_used_inst_ids = new_ids ++ s.irs_used_inst_ids /\
      ALL_DISTINCT new_ids /\
      EVERY (\id. ~MEM id s.irs_used_inst_ids) new_ids /\
      ir_supply_inst_ok s'
End

Theorem sue_supply_extends_refl:
  ir_supply_inst_ok s ==> sue_supply_extends s s
Proof
  simp[sue_supply_extends_def] >> metis_tac[]
QED

Theorem sue_supply_extends_members:
  sue_supply_extends s s' ==>
  (!v. MEM v s.irs_used_vars ==> MEM v s'.irs_used_vars) /\
  (!id. MEM id s.irs_used_inst_ids ==> MEM id s'.irs_used_inst_ids)
Proof
  strip_tac >> gvs[sue_supply_extends_def]
QED

Theorem sue_supply_extends_trans:
  sue_supply_extends s s1 /\ sue_supply_extends s1 s2 ==>
  sue_supply_extends s s2
Proof
  simp[sue_supply_extends_def] >>
  rpt strip_tac >>
  qexistsl [`new_vars' ++ new_vars`,`new_ids' ++ new_ids`] >>
  gvs[listTheory.ALL_DISTINCT_APPEND, listTheory.EVERY_MEM] >>
  simp[listTheory.APPEND_ASSOC] >> metis_tac[]
QED

Theorem sue_alloc_assign_supply_extends:
  ir_supply_inst_ok s /\ sue_alloc_assign_supply s op = (a,newop,s') ==>
  sue_supply_extends s s'
Proof
  strip_tac >> drule_all sue_alloc_assign_supply_contract >>
  strip_tac >>
  simp[sue_supply_extends_def] >> metis_tac[]
QED


Theorem sue_supply_extends_inst_ok:
  sue_supply_extends s s' ==> ir_supply_inst_ok s'
Proof
  simp[sue_supply_extends_def] >> metis_tac[]
QED

Theorem sue_expand_ops_supply_extends:
  !dfg inst s ops op_idx assigns new_ops s'.
    ir_supply_inst_ok s /\
    sue_expand_ops_supply dfg inst s ops op_idx = (assigns,new_ops,s') ==>
    sue_supply_extends s s'
Proof
  Induct_on `ops`
  >- simp[sue_expand_ops_supply_def, sue_supply_extends_refl] >>
  rpt gen_tac >> simp[Once sue_expand_ops_supply_def] >>
  Cases_on `sue_needs_assign dfg inst op_idx` >> simp[]
  >- (Cases_on `sue_alloc_assign_supply s h` >> PairCases_on `r` >>
      rename1 `sue_alloc_assign_supply s h = (copy,v,s1)` >>
      Cases_on `sue_expand_ops_supply dfg inst s1 ops (op_idx + 1)` >>
      PairCases_on `r` >>
      simp[] >> strip_tac >> gvs[] >>
      drule_all sue_alloc_assign_supply_extends >> strip_tac >>
      drule sue_supply_extends_inst_ok >> strip_tac >>
      irule sue_supply_extends_trans >> qexists_tac `s1` >> simp[] >>
      metis_tac[]) >>
  Cases_on `sue_expand_ops_supply dfg inst s ops (op_idx + 1)` >>
  PairCases_on `r` >>
  simp[] >> metis_tac[]
QED


Theorem sue_expand_inst_supply_extends:
  ir_supply_inst_ok s /\ sue_expand_inst_supply dfg s inst = (out,s') ==>
  sue_supply_extends s s'
Proof
  rpt strip_tac >> Cases_on `sue_should_skip inst.inst_opcode`
  >- gvs[sue_expand_inst_supply_def, sue_supply_extends_refl] >>
  qabbrev_tac `ops = python_stack_operands inst.inst_opcode inst.inst_operands` >>
  Cases_on `sue_expand_ops_supply dfg (inst with inst_operands := ops)
                 s ops 0` >>
  PairCases_on `r` >>
  gvs[sue_expand_inst_supply_def] >>
  metis_tac[sue_expand_ops_supply_extends]
QED

Theorem sue_expand_insts_supply_extends:
  !dfg s insts outs s'.
    ir_supply_inst_ok s /\
    sue_expand_insts_supply dfg s insts = (outs,s') ==>
    sue_supply_extends s s'
Proof
  Induct_on `insts` >> rpt strip_tac
  >- gvs[sue_expand_insts_supply_def, sue_supply_extends_refl] >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  rename1 `sue_expand_inst_supply dfg s h = (head_out,s1)` >>
  Cases_on `sue_expand_insts_supply dfg s1 insts` >>
  rename1 `sue_expand_insts_supply dfg s1 insts = (tail_out,s2)` >>
  gvs[sue_expand_insts_supply_def] >>
  `sue_supply_extends s s1` by metis_tac[sue_expand_inst_supply_extends] >>
  `ir_supply_inst_ok s1` by gvs[sue_supply_extends_def] >>
  `sue_supply_extends s1 s'` by metis_tac[] >>
  metis_tac[sue_supply_extends_trans]
QED

Theorem sue_expand_block_supply_extends:
  ir_supply_inst_ok s /\ sue_expand_block_supply dfg s bb = (bb',s') ==>
  sue_supply_extends s s'
Proof
  rpt strip_tac >>
  Cases_on `sue_expand_insts_supply dfg s bb.bb_instructions` >>
  gvs[sue_expand_block_supply_def] >>
  metis_tac[sue_expand_insts_supply_extends]
QED

Theorem sue_expand_blocks_supply_extends:
  !dfg s bbs bbs' s'.
    ir_supply_inst_ok s /\
    sue_expand_blocks_supply dfg s bbs = (bbs',s') ==>
    sue_supply_extends s s'
Proof
  Induct_on `bbs` >> rpt strip_tac
  >- gvs[sue_expand_blocks_supply_def, sue_supply_extends_refl] >>
  Cases_on `sue_expand_block_supply dfg s h` >>
  rename1 `sue_expand_block_supply dfg s h = (bb1,s1)` >>
  Cases_on `sue_expand_blocks_supply dfg s1 bbs` >>
  rename1 `sue_expand_blocks_supply dfg s1 bbs = (bbs1,s2)` >>
  gvs[sue_expand_blocks_supply_def] >>
  `sue_supply_extends s s1` by metis_tac[sue_expand_block_supply_extends] >>
  `ir_supply_inst_ok s1` by gvs[sue_supply_extends_def] >>
  `sue_supply_extends s1 s'` by metis_tac[] >>
  metis_tac[sue_supply_extends_trans]
QED

Theorem sue_supply_foldl_extends[local]:
  !advance_sue_state supply xs st.
    (!a x. ir_supply_inst_ok (supply a) ==>
           sue_supply_extends (supply a) (supply (advance_sue_state a x))) /\
    ir_supply_inst_ok (supply st) ==>
    sue_supply_extends (supply st) (supply (FOLDL advance_sue_state st xs))
Proof
  ntac 2 gen_tac >>
  Induct >> simp[FOLDL, sue_supply_extends_refl] >>
  rpt strip_tac >>
  `sue_supply_extends (supply st) (supply (advance_sue_state st h))` by simp[] >>
  `ir_supply_inst_ok (supply (advance_sue_state st h))` by fs[sue_supply_extends_def] >>
  irule sue_supply_extends_trans >>
  qexists_tac `supply (advance_sue_state st h)` >> simp[]
QED

Theorem sue_expand_phi_edge_supply_extends[local]:
  ir_supply_inst_ok s ==>
  sue_supply_extends s
    (SND (SND (SND (sue_expand_phi_edge_supply bbs ids live
      (phi,dfg,edits,s) (idx,(src,v))))))
Proof
  strip_tac >> simp[sue_expand_phi_edge_supply_def] >>
  IF_CASES_TAC >> simp[sue_supply_extends_refl] >>
  Cases_on `lookup_block src bbs` >> simp[sue_supply_extends_refl] >>
  rename1 `lookup_block src bbs = SOME pred` >>
  Cases_on `REVERSE pred.bb_instructions` >> simp[sue_supply_extends_refl] >>
  Cases_on `sue_alloc_assign_supply s (Var v)` >> PairCases_on `r` >>
  simp[] >> metis_tac[sue_alloc_assign_supply_extends]
QED

Theorem sue_expand_join_inst_supply_extends[local]:
  ir_supply_inst_ok s ==>
  sue_supply_extends s
    (SND (SND (sue_expand_join_inst_supply bbs ids live (dfg,edits,s) inst)))
Proof
  strip_tac >> simp[sue_expand_join_inst_supply_def] >>
  Cases_on `inst.inst_opcode = PHI` >> simp[]
  >- (qabbrev_tac `edges = MAPi (\i edge. (i,edge)) (phi_pairs inst.inst_operands)` >>
      `sue_supply_extends s (SND (SND (SND (FOLDL
         (sue_expand_phi_edge_supply bbs ids live) (inst,dfg,edits,s) edges))))` by
        (mp_tac (Q.SPECL [`\st. SND (SND (SND st))`, `edges`, `(inst,dfg,edits,s)`]
           (Q.ISPEC `sue_expand_phi_edge_supply bbs ids live` sue_supply_foldl_extends)) >>
         simp[] >> disch_then irule >>
         rpt gen_tac >> PairCases_on `a` >> PairCases_on `x` >>
         simp[sue_expand_phi_edge_supply_extends]) >>
      Cases_on `FOLDL (sue_expand_phi_edge_supply bbs ids live)
        (inst,dfg,edits,s) edges` >> PairCases_on `r` >> gvs[]) >>
  Cases_on `sue_should_skip inst.inst_opcode` >> simp[sue_supply_extends_refl] >>
  Cases_on `sue_expand_inst_supply dfg s inst` >>
  simp[] >> metis_tac[sue_expand_inst_supply_extends]
QED

Theorem sue_join_block_step_extends[local]:
  ir_supply_inst_ok (SND (SND st)) ==>
  sue_supply_extends (SND (SND st)) (SND (SND (sue_join_block_step fn st bb)))
Proof
  strip_tac >> simp[sue_join_block_step_def] >>
  qmatch_goalsub_abbrev_tac `FOLDL join_inst st _` >>
  mp_tac (Q.SPECL [`\a. SND (SND a)`, `bb.bb_instructions`, `st`]
    (Q.ISPEC `join_inst : (dfg_analysis # (num,instruction list) fmap # ir_supply) ->
                          instruction -> (dfg_analysis # (num,instruction list) fmap # ir_supply)`
      sue_supply_foldl_extends)) >>
  simp[] >> disch_then irule >> rpt gen_tac >> PairCases_on `a` >>
  simp[Abbr `join_inst`, sue_expand_join_inst_supply_extends]
QED

Theorem sue_join_fold_extends[local]:
  ir_supply_inst_ok s /\ sue_join_fold fn s = (g,edits,s') ==>
  sue_supply_extends s s'
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`\a. SND (SND a)`, `fn.fn_blocks`, `(dfg_build_function fn,FEMPTY,s)`]
    (Q.ISPEC `sue_join_block_step fn` sue_supply_foldl_extends)) >>
  simp[sue_join_block_step_extends, GSYM sue_join_fold_def]
QED

Theorem sue_expand_function_supply_extends:
  ir_supply_inst_ok s /\ sue_expand_function_supply s fn = (fn',s') ==>
  sue_supply_extends s s'
Proof
  strip_tac >> Cases_on `EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn)`
  >- (Cases_on `sue_expand_blocks_supply (dfg_build_function fn) s fn.fn_blocks` >>
      gvs[sue_expand_function_supply_def] >>
      metis_tac[sue_expand_blocks_supply_extends]) >>
  Cases_on `sue_join_fold fn s` >> PairCases_on `r` >>
  drule_all sue_expand_function_supply_join >> strip_tac >> gvs[] >>
  drule_all sue_join_fold_extends >> simp[]
QED

Theorem sue_expand_functions_supply_extends:
  !s fns fns' s'.
    ir_supply_inst_ok s /\
    sue_expand_functions_supply s fns = (fns',s') ==>
    sue_supply_extends s s'
Proof
  Induct_on `fns` >> rpt strip_tac
  >- gvs[sue_expand_functions_supply_def, sue_supply_extends_refl] >>
  Cases_on `sue_expand_function_supply s h` >>
  rename1 `sue_expand_function_supply s h = (fn1,s1)` >>
  Cases_on `sue_expand_functions_supply s1 fns` >>
  rename1 `sue_expand_functions_supply s1 fns = (fns1,s2)` >>
  gvs[sue_expand_functions_supply_def] >>
  `sue_supply_extends s s1` by metis_tac[sue_expand_function_supply_extends] >>
  `ir_supply_inst_ok s1` by gvs[sue_supply_extends_def] >>
  `sue_supply_extends s1 s'` by metis_tac[] >>
  metis_tac[sue_supply_extends_trans]
QED

Theorem sue_expand_context_supply_extends:
  ir_supply_inst_ok s /\ sue_expand_context_supply s ctx = (ctx',s') ==>
  sue_supply_extends s s'
Proof
  rpt strip_tac >> Cases_on `sue_expand_functions_supply s ctx.ctx_functions` >>
  gvs[sue_expand_context_supply_def] >>
  metis_tac[sue_expand_functions_supply_extends]
QED

Theorem sue_unit_supply_extends:
  ir_supply_inst_ok s /\ sue_unit_supply s unit = (unit',s') ==>
  sue_supply_extends s s'
Proof
  rpt strip_tac >> Cases_on `sue_expand_context_supply s unit.cu_context` >>
  gvs[sue_unit_supply_def] >>
  metis_tac[sue_expand_context_supply_extends]
QED


Theorem sue_supply_extends_all_distinct:
  sue_supply_extends s s' /\
  ALL_DISTINCT s.irs_used_vars /\
  ALL_DISTINCT s.irs_used_inst_ids ==>
  ALL_DISTINCT s'.irs_used_vars /\
  ALL_DISTINCT s'.irs_used_inst_ids
Proof
  strip_tac >>
  gvs[sue_supply_extends_def, listTheory.ALL_DISTINCT_APPEND,
      listTheory.EVERY_MEM] >> metis_tac[]
QED


Theorem sue_alloc_assign_supply_covered:
  ir_supply_inst_ok s /\
  EVERY (\v. MEM v s.irs_used_vars) (operand_vars [op]) /\
  sue_alloc_assign_supply s op = (a,newop,s') ==>
  EVERY (\v. MEM v s'.irs_used_vars)
    (inst_ir_vars a ++ operand_vars [newop]) /\
  MEM a.inst_id s'.irs_used_inst_ids
Proof
  rpt strip_tac >>
  drule_all sue_alloc_assign_supply_contract >> strip_tac >>
  gvs[sue_alloc_assign_supply_def, AllCaseEqs(), inst_ir_vars_def,
      inst_uses_def, operand_vars_def] >>
  Cases_on `op` >>
  gvs[operand_vars_def, operand_var_def]
QED


Theorem sue_expand_ops_supply_covered:
  !dfg inst s ops op_idx assigns new_ops s'.
    ir_supply_inst_ok s /\
    EVERY (\v. MEM v s.irs_used_vars) (operand_vars ops) /\
    sue_expand_ops_supply dfg inst s ops op_idx = (assigns,new_ops,s') ==>
    EVERY (\v. MEM v s'.irs_used_vars)
      (FLAT (MAP inst_ir_vars assigns) ++ operand_vars new_ops) /\
    EVERY (\i. MEM i.inst_id s'.irs_used_inst_ids) assigns
Proof
  Induct_on `ops`
  >- simp[sue_expand_ops_supply_def, operand_vars_def] >>
  rpt gen_tac >> strip_tac >>
  `EVERY (\v. MEM v s.irs_used_vars) (operand_vars [h]) /\
   EVERY (\v. MEM v s.irs_used_vars) (operand_vars ops)` by
    (Cases_on `operand_var h` >> gvs[operand_vars_def]) >>
  qpat_x_assum `sue_expand_ops_supply dfg inst s (h::ops) op_idx = _` mp_tac >>
  simp[Once sue_expand_ops_supply_def] >>
  Cases_on `sue_needs_assign dfg inst op_idx` >> simp[]
  >- (Cases_on `sue_alloc_assign_supply s h` >> PairCases_on `r` >>
      rename1 `sue_alloc_assign_supply s h = (copy,newop,s1)` >>
      Cases_on `sue_expand_ops_supply dfg inst s1 ops (op_idx + 1)` >>
      PairCases_on `r` >>
      rename1 `sue_expand_ops_supply dfg inst s1 ops (op_idx + 1) = (tail,ops',s2)` >>
      simp[] >> strip_tac >> gvs[] >>
      drule_all sue_alloc_assign_supply_covered >> strip_tac >>
      drule_all sue_alloc_assign_supply_extends >> strip_tac >>
      `ir_supply_inst_ok s1` by fs[sue_supply_extends_def] >>
      `EVERY (\v. MEM v s1.irs_used_vars) (operand_vars ops)` by
        (fs[EVERY_MEM] >> metis_tac[sue_supply_extends_members]) >>
      drule_all sue_expand_ops_supply_extends >> strip_tac >>
      qpat_x_assum `!dfg inst si k assigns new_ops sj. _`
        (qspecl_then [`dfg`, `inst`, `s1`, `op_idx + 1`, `tail`, `ops'`, `s'`] mp_tac) >>
      simp[] >> strip_tac >>
      qpat_assum `sue_supply_extends s1 _`
        (strip_assume_tac o MATCH_MP sue_supply_extends_members) >>
      Cases_on `operand_var newop` >>
      fs[operand_vars_def, EVERY_MEM] >> metis_tac[]) >>
  Cases_on `sue_expand_ops_supply dfg inst s ops (op_idx + 1)` >>
  PairCases_on `r` >>
  rename1 `sue_expand_ops_supply dfg inst s ops (op_idx + 1) = (tail,ops',s1)` >>
  simp[] >> strip_tac >> gvs[] >>
  drule_all sue_expand_ops_supply_extends >> strip_tac >>
  qpat_x_assum `!dfg inst si k assigns new_ops sj. _`
    (qspecl_then [`dfg`, `inst`, `s`, `op_idx + 1`, `assigns`, `ops'`, `s'`] mp_tac) >>
  simp[] >> strip_tac >>
  drule sue_supply_extends_members >> strip_tac >>
  Cases_on `operand_var h` >>
  fs[operand_vars_def, EVERY_MEM] >> metis_tac[]
QED


Theorem sue_expand_inst_supply_covered:
  ir_supply_inst_ok s /\
  EVERY (\v. MEM v s.irs_used_vars) (inst_ir_vars inst) /\
  MEM inst.inst_id s.irs_used_inst_ids /\
  sue_expand_inst_supply dfg s inst = (out,s') ==>
  EVERY (\v. MEM v s'.irs_used_vars) (FLAT (MAP inst_ir_vars out)) /\
  EVERY (\i. MEM i.inst_id s'.irs_used_inst_ids) out
Proof
  rpt strip_tac >> Cases_on `sue_should_skip inst.inst_opcode`
  >- gvs[sue_expand_inst_supply_def] >>
  qabbrev_tac `ops = python_stack_operands inst.inst_opcode inst.inst_operands` >>
  Cases_on `sue_expand_ops_supply dfg (inst with inst_operands := ops) s ops 0` >>
  PairCases_on `r` >>
  rename1 `sue_expand_ops_supply dfg (inst with inst_operands := ops) s ops 0 =
           (assigns,new_ops,s1)` >>
  gvs[sue_expand_inst_supply_def] >>
  `sue_supply_extends s s'` by
    metis_tac[sue_expand_ops_supply_extends] >>
  `EVERY (\v. MEM v s.irs_used_vars)
     (operand_vars ops)` by
    fs[Abbr `ops`, inst_ir_vars_def, inst_uses_def, EVERY_MEM,
       MEM_operand_vars_eq_Var] >>
  `EVERY (\v. MEM v s'.irs_used_vars)
      (FLAT (MAP inst_ir_vars assigns) ++
       operand_vars new_ops) /\
   EVERY (\i. MEM i.inst_id s'.irs_used_inst_ids) assigns` by
    metis_tac[sue_expand_ops_supply_covered] >>
  `(!v. MEM v s.irs_used_vars ==> MEM v s'.irs_used_vars) /\
   (!id. MEM id s.irs_used_inst_ids ==> MEM id s'.irs_used_inst_ids)` by
    metis_tac[sue_supply_extends_members] >>
  gvs[inst_ir_vars_def, inst_uses_def, EVERY_MEM, MEM_operand_vars_eq_Var] >>
  metis_tac[]
QED


Theorem sue_expand_insts_supply_covered:
  !dfg s insts outs s'.
    ir_supply_inst_ok s /\
    EVERY (\v. MEM v s.irs_used_vars)
      (FLAT (MAP inst_ir_vars insts)) /\
    EVERY (\i. MEM i.inst_id s.irs_used_inst_ids) insts /\
    sue_expand_insts_supply dfg s insts = (outs,s') ==>
    EVERY (\v. MEM v s'.irs_used_vars) (FLAT (MAP inst_ir_vars outs)) /\
    EVERY (\i. MEM i.inst_id s'.irs_used_inst_ids) outs
Proof
  Induct_on `insts`
  >- simp[sue_expand_insts_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  rename1 `sue_expand_inst_supply dfg s h = (head_out,s1)` >>
  Cases_on `sue_expand_insts_supply dfg s1 insts` >>
  rename1 `sue_expand_insts_supply dfg s1 insts = (tail_out,s2)` >>
  qpat_x_assum `!dfg s outs s'. _`
    (qspecl_then [`dfg`,`s1`,`tail_out`,`s2`] assume_tac) >>
  qpat_x_assum `sue_expand_insts_supply dfg s (h::insts) = _` mp_tac >>
  simp[Once sue_expand_insts_supply_def] >> strip_tac >>
  gvs[listTheory.EVERY_APPEND] >>
  `sue_supply_extends s s1` by
    metis_tac[sue_expand_inst_supply_extends] >>
  `ir_supply_inst_ok s1` by gvs[sue_supply_extends_def] >>
  `EVERY (\v. MEM v s1.irs_used_vars) (FLAT (MAP inst_ir_vars head_out)) /\
   EVERY (\i. MEM i.inst_id s1.irs_used_inst_ids) head_out` by
    metis_tac[sue_expand_inst_supply_covered] >>
  `(!v. MEM v s.irs_used_vars ==> MEM v s1.irs_used_vars) /\
   (!id. MEM id s.irs_used_inst_ids ==> MEM id s1.irs_used_inst_ids)` by
    metis_tac[sue_supply_extends_members] >>
  `EVERY (\v. MEM v s1.irs_used_vars)
      (FLAT (MAP inst_ir_vars insts)) /\
   EVERY (\i. MEM i.inst_id s1.irs_used_inst_ids) insts` by
    (qpat_assum `EVERY _ (FLAT (MAP inst_ir_vars insts))` mp_tac >>
     qpat_assum `EVERY _ insts` mp_tac >>
     qpat_assum `!v. MEM v s.irs_used_vars ==> MEM v s1.irs_used_vars` mp_tac >>
     qpat_assum `!id. MEM id s.irs_used_inst_ids ==>
                       MEM id s1.irs_used_inst_ids` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp_tac bool_ss [listTheory.EVERY_MEM] >> metis_tac[]) >>
  `EVERY (\v. MEM v s'.irs_used_vars) (FLAT (MAP inst_ir_vars tail_out)) /\
   EVERY (\i. MEM i.inst_id s'.irs_used_inst_ids) tail_out` by
    metis_tac[] >>
  `sue_supply_extends s1 s'` by
    metis_tac[sue_expand_insts_supply_extends] >>
  `(!v. MEM v s1.irs_used_vars ==> MEM v s'.irs_used_vars) /\
   (!id. MEM id s1.irs_used_inst_ids ==> MEM id s'.irs_used_inst_ids)` by
    metis_tac[sue_supply_extends_members] >>
  qpat_assum `EVERY _ (FLAT (MAP inst_ir_vars head_out))` mp_tac >>
  qpat_assum `EVERY _ head_out` mp_tac >>
  qpat_assum `EVERY _ (FLAT (MAP inst_ir_vars tail_out))` mp_tac >>
  qpat_assum `EVERY _ tail_out` mp_tac >>
  qpat_assum `!v. MEM v s1.irs_used_vars ==> MEM v s'.irs_used_vars` mp_tac >>
  qpat_assum `!id. MEM id s1.irs_used_inst_ids ==>
                    MEM id s'.irs_used_inst_ids` mp_tac >>
  POP_ASSUM_LIST (K all_tac) >>
  simp_tac bool_ss [listTheory.EVERY_MEM] >> metis_tac[]
QED


Theorem sue_expand_block_supply_covered:
  ir_supply_inst_ok s /\
  EVERY (\v. MEM v s.irs_used_vars) (block_ir_vars bb) /\
  EVERY (\id. MEM id s.irs_used_inst_ids) (block_ir_inst_ids bb) /\
  sue_expand_block_supply dfg s bb = (bb',s') ==>
  EVERY (\v. MEM v s'.irs_used_vars) (block_ir_vars bb') /\
  EVERY (\id. MEM id s'.irs_used_inst_ids) (block_ir_inst_ids bb')
Proof
  rpt strip_tac >>
  Cases_on `sue_expand_insts_supply dfg s bb.bb_instructions` >>
  gvs[sue_expand_block_supply_def, block_ir_vars_def,
      block_ir_inst_ids_def, listTheory.EVERY_MAP] >>
  metis_tac[sue_expand_insts_supply_covered]
QED

Theorem sue_expand_blocks_supply_covered:
  !dfg s bbs bbs' s'.
    ir_supply_inst_ok s /\
    EVERY (\v. MEM v s.irs_used_vars)
      (FLAT (MAP block_ir_vars bbs)) /\
    EVERY (\id. MEM id s.irs_used_inst_ids)
      (FLAT (MAP block_ir_inst_ids bbs)) /\
    sue_expand_blocks_supply dfg s bbs = (bbs',s') ==>
    EVERY (\v. MEM v s'.irs_used_vars)
      (FLAT (MAP block_ir_vars bbs')) /\
    EVERY (\id. MEM id s'.irs_used_inst_ids)
      (FLAT (MAP block_ir_inst_ids bbs'))
Proof
  Induct_on `bbs`
  >- simp[sue_expand_blocks_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `sue_expand_block_supply dfg s h` >>
  rename1 `sue_expand_block_supply dfg s h = (bb1,s1)` >>
  Cases_on `sue_expand_blocks_supply dfg s1 bbs` >>
  rename1 `sue_expand_blocks_supply dfg s1 bbs = (bbs1,s2)` >>
  qpat_x_assum `!dfg s bbs' s'. _`
    (qspecl_then [`dfg`,`s1`,`bbs1`,`s2`] assume_tac) >>
  qpat_x_assum `sue_expand_blocks_supply dfg s (h::bbs) = _` mp_tac >>
  simp[Once sue_expand_blocks_supply_def] >> strip_tac >>
  gvs[listTheory.EVERY_APPEND] >>
  `sue_supply_extends s s1` by
    metis_tac[sue_expand_block_supply_extends] >>
  `ir_supply_inst_ok s1` by gvs[sue_supply_extends_def] >>
  `EVERY (\v. MEM v s1.irs_used_vars) (block_ir_vars bb1) /\
   EVERY (\id. MEM id s1.irs_used_inst_ids) (block_ir_inst_ids bb1)` by
    metis_tac[sue_expand_block_supply_covered] >>
  `(!v. MEM v s.irs_used_vars ==> MEM v s1.irs_used_vars) /\
   (!id. MEM id s.irs_used_inst_ids ==> MEM id s1.irs_used_inst_ids)` by
    metis_tac[sue_supply_extends_members] >>
  `EVERY (\v. MEM v s1.irs_used_vars) (FLAT (MAP block_ir_vars bbs)) /\
   EVERY (\id. MEM id s1.irs_used_inst_ids)
      (FLAT (MAP block_ir_inst_ids bbs))` by
    (qpat_assum `EVERY _ (FLAT (MAP block_ir_vars bbs))` mp_tac >>
     qpat_assum `EVERY _ (FLAT (MAP block_ir_inst_ids bbs))` mp_tac >>
     qpat_assum `!v. MEM v s.irs_used_vars ==> MEM v s1.irs_used_vars` mp_tac >>
     qpat_assum `!id. MEM id s.irs_used_inst_ids ==>
                       MEM id s1.irs_used_inst_ids` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp_tac bool_ss [listTheory.EVERY_MEM] >> metis_tac[]) >>
  `EVERY (\v. MEM v s'.irs_used_vars)
      (FLAT (MAP block_ir_vars bbs1)) /\
   EVERY (\id. MEM id s'.irs_used_inst_ids)
      (FLAT (MAP block_ir_inst_ids bbs1))` by metis_tac[] >>
  `sue_supply_extends s1 s'` by
    metis_tac[sue_expand_blocks_supply_extends] >>
  `(!v. MEM v s1.irs_used_vars ==> MEM v s'.irs_used_vars) /\
   (!id. MEM id s1.irs_used_inst_ids ==> MEM id s'.irs_used_inst_ids)` by
    metis_tac[sue_supply_extends_members] >>
  qpat_assum `EVERY _ (block_ir_vars bb1)` mp_tac >>
  qpat_assum `EVERY _ (block_ir_inst_ids bb1)` mp_tac >>
  qpat_assum `EVERY _ (FLAT (MAP block_ir_vars bbs1))` mp_tac >>
  qpat_assum `EVERY _ (FLAT (MAP block_ir_inst_ids bbs1))` mp_tac >>
  qpat_assum `!v. MEM v s1.irs_used_vars ==> MEM v s'.irs_used_vars` mp_tac >>
  qpat_assum `!id. MEM id s1.irs_used_inst_ids ==>
                    MEM id s'.irs_used_inst_ids` mp_tac >>
  POP_ASSUM_LIST (K all_tac) >>
  simp_tac bool_ss [listTheory.EVERY_MEM] >> metis_tac[]
QED


Definition sue_inst_supply_covered_def:
  sue_inst_supply_covered s i <=>
    EVERY (\v. MEM v s.irs_used_vars) (inst_ir_vars i) /\
    MEM i.inst_id s.irs_used_inst_ids
End

Theorem sue_inst_supply_covered_extends[local]:
  sue_supply_extends s s' /\ sue_inst_supply_covered s i ==>
  sue_inst_supply_covered s' i
Proof
  strip_tac >> drule sue_supply_extends_members >>
  fs[sue_inst_supply_covered_def, EVERY_MEM] >> metis_tac[]
QED

Theorem sue_supply_covered_collectors[local]:
  EVERY (sue_inst_supply_covered s) (fn_insts fn) <=>
  EVERY (\v. MEM v s.irs_used_vars) (fn_ir_vars fn) /\
  EVERY (\id. MEM id s.irs_used_inst_ids) (fn_ir_inst_ids fn)
Proof
  simp[fn_insts_def, fn_insts_blocks_flat, fn_ir_vars_def, fn_ir_inst_ids_def,
       block_ir_vars_def, block_ir_inst_ids_def, EVERY_FLAT, EVERY_MAP] >>
  simp[EVERY_MEM, sue_inst_supply_covered_def] >> metis_tac[]
QED

Definition sue_join_state_covered_def[local]:
  sue_join_state_covered fn (g : dfg_analysis,edits,s) <=>
    ir_supply_inst_ok s /\ EVERY (sue_inst_supply_covered s) (fn_insts fn) /\
    (!key out. FLOOKUP edits key = SOME out ==>
       out <> [] /\ EVERY (sue_inst_supply_covered s) out)
End

Theorem sue_join_segment_covered[local]:
  sue_join_state_covered fn (g,edits,s) /\ MEM i (fn_insts fn) ==>
  sue_join_segment edits i <> [] /\
  EVERY (sue_inst_supply_covered s) (sue_join_segment edits i)
Proof
  Cases_on `FLOOKUP edits i.inst_id` >>
  simp[sue_join_state_covered_def, sue_join_segment_def, EVERY_MEM] >> metis_tac[]
QED

Theorem sue_join_state_covered_update[local]:
  sue_join_state_covered fn (g,edits,s) /\ sue_supply_extends s s' /\
  out <> [] /\ EVERY (sue_inst_supply_covered s') out ==>
  sue_join_state_covered fn (g',edits |+ (key,out),s')
Proof
  strip_tac >> simp[sue_join_state_covered_def, FLOOKUP_UPDATE] >>
  conj_tac >- metis_tac[sue_supply_extends_inst_ok] >>
  conj_tac
  >- (fs[sue_join_state_covered_def, EVERY_MEM] >>
      metis_tac[sue_inst_supply_covered_extends]) >>
  rpt gen_tac >> IF_CASES_TAC >> simp[] >>
  fs[sue_join_state_covered_def, EVERY_MEM] >>
  metis_tac[sue_inst_supply_covered_extends]
QED

Theorem sue_covered_front_last[local]:
  out <> [] /\ EVERY (sue_inst_supply_covered s) out ==>
  EVERY (sue_inst_supply_covered s) (FRONT out) /\
  sue_inst_supply_covered s (LAST out)
Proof
  strip_tac >> qpat_x_assum `EVERY _ out` mp_tac >>
  drule APPEND_FRONT_LAST >> disch_then (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
  simp[FRONT_APPEND]
QED

Theorem sue_join_phi_operand_covered[local]:
  MEM (idx,(src,v)) (MAPi (\n edge. (n,edge)) (phi_pairs inst.inst_operands)) /\
  sue_inst_supply_covered s inst ==>
  EVERY (\x. MEM x s.irs_used_vars) (operand_vars [Var v])
Proof
  simp[MEM_MAPi, sue_inst_supply_covered_def, inst_ir_vars_def, inst_uses_def,
       operand_vars_def, operand_var_def, EVERY_MEM] >>
  rpt strip_tac >> gvs[] >> first_x_assum irule >>
  disj2_tac >> irule phi_pairs_mem_operand_vars >> simp[MEM_MAP] >>
  qexists `(src,v)` >> simp[] >> metis_tac[EL_MEM]
QED

Theorem sue_inst_supply_covered_lupdate[local]:
  sue_inst_supply_covered s phi /\
  EVERY (\v. MEM v s.irs_used_vars) (operand_vars [op]) ==>
  sue_inst_supply_covered s (phi with inst_operands := LUPDATE op k phi.inst_operands)
Proof
  simp[sue_inst_supply_covered_def, inst_ir_vars_def, inst_uses_def,
       EVERY_MEM, MEM_operand_vars_eq_Var] >>
  metis_tac[MEM_LUPDATE_E]
QED

Theorem sue_join_phi_edge_covered[local]:
  sue_join_state_covered fn (g,edits,s) /\ sue_inst_supply_covered s phi /\
  MEM inst (fn_insts fn) /\
  MEM edge (MAPi (\n e. (n,e)) (phi_pairs inst.inst_operands)) ==>
  case sue_expand_phi_edge_supply fn.fn_blocks ids live (phi,g,edits,s) edge of
    (phi',g',edits',s') =>
      sue_join_state_covered fn (g',edits',s') /\ sue_inst_supply_covered s' phi'
Proof
  PairCases_on `edge` >> strip_tac >> simp[sue_expand_phi_edge_supply_def] >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `lookup_block edge1 fn.fn_blocks` >> simp[] >>
  rename1 `lookup_block _ _ = SOME pred` >>
  Cases_on `REVERSE pred.bb_instructions` >> simp[] >>
  rename1 `REVERSE pred.bb_instructions = term::_` >>
  Cases_on `sue_alloc_assign_supply s (Var edge2)` >> PairCases_on `r` >>
  rename1 `sue_alloc_assign_supply s (Var v) = (copy,newop,s1)` >>
  simp[GSYM sue_join_segment_def] >>
  `ir_supply_inst_ok s /\ sue_inst_supply_covered s inst` by
    fs[sue_join_state_covered_def, EVERY_MEM] >>
  drule_all sue_join_phi_operand_covered >> strip_tac >>
  drule_all sue_alloc_assign_supply_covered >> strip_tac >>
  drule_all sue_alloc_assign_supply_extends >> strip_tac >>
  reverse conj_tac
  >- (irule sue_inst_supply_covered_lupdate >>
      fs[] >> metis_tac[sue_inst_supply_covered_extends]) >>
  `sue_inst_supply_covered s1 copy` by fs[sue_inst_supply_covered_def] >>
  irule sue_join_state_covered_update >> simp[] >>
  reverse conj_tac >- (qexistsl [`g`, `s`] >> simp[]) >>
  `MEM term (fn_insts fn)` by
    (irule MEM_fn_insts >> qexists `pred` >>
     conj_tac >- metis_tac[selected_block_mem] >>
     `MEM term (REVERSE pred.bb_instructions)` suffices_by simp[] >>
     pure_asm_rewrite_tac[] >> simp[]) >>
  drule_all sue_join_segment_covered >> strip_tac >>
  drule_all sue_covered_front_last >> strip_tac >>
  simp[EVERY_MEM] >> metis_tac[sue_inst_supply_covered_extends, EVERY_MEM]
QED

Theorem sue_join_phi_edges_covered[local]:
  sue_join_state_covered fn (g,edits,s) /\ MEM inst (fn_insts fn) /\
  FOLDL (sue_expand_phi_edge_supply fn.fn_blocks ids live) (inst,g,edits,s)
    (MAPi (\n e. (n,e)) (phi_pairs inst.inst_operands)) = (phi',g',edits',s') ==>
  sue_join_state_covered fn (g',edits',s') /\ sue_inst_supply_covered s' phi'
Proof
  strip_tac >>
  `(case FOLDL (sue_expand_phi_edge_supply fn.fn_blocks ids live)
          (inst,g,edits,s) (MAPi (\n e. (n,e)) (phi_pairs inst.inst_operands)) of
      (p,g1,m1,s1) =>
        sue_join_state_covered fn (g1,m1,s1) /\ sue_inst_supply_covered s1 p)`
    suffices_by simp[] >>
  match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) (Q.ISPEC
    `\(st : instruction # dfg_analysis # (num |-> instruction list) # ir_supply).
      case st of (p,g1,m1,s1) =>
      sue_join_state_covered fn (g1,m1,s1) /\ sue_inst_supply_covered s1 p`
    sue_join_foldl_preserves)) >>
  simp[] >> conj_tac
  >- fs[sue_join_state_covered_def, EVERY_MEM] >>
  rpt gen_tac >> PairCases_on `st` >> simp[] >>
  metis_tac[sue_join_phi_edge_covered]
QED

Theorem sue_join_ordinary_covered[local]:
  sue_join_state_covered fn (g,edits,s) /\ MEM inst (fn_insts fn) /\
  sue_expand_inst_supply g s inst = (out,s') ==>
  sue_join_state_covered fn (g',edits |+
    (inst.inst_id, FRONT (sue_join_segment edits inst) ++ out),s')
Proof
  strip_tac >>
  `ir_supply_inst_ok s /\ sue_inst_supply_covered s inst` by
    fs[sue_join_state_covered_def, EVERY_MEM] >>
  drule_all sue_expand_inst_supply_extends >> strip_tac >>
  drule_all sue_join_segment_covered >> strip_tac >>
  drule_all sue_covered_front_last >> strip_tac >>
  `EVERY (sue_inst_supply_covered s') out` by
    (fs[sue_inst_supply_covered_def] >> drule_all sue_expand_inst_supply_covered >>
     simp[EVERY_FLAT, EVERY_MAP] >>
     simp[EVERY_MEM, sue_inst_supply_covered_def] >> metis_tac[]) >>
  `out <> []` by (drule sue_expand_inst_supply_syntax >> strip_tac >> simp[]) >>
  irule sue_join_state_covered_update >> simp[] >>
  reverse conj_tac >- (qexistsl [`g`, `s`] >> simp[]) >>
  simp[EVERY_MEM] >> metis_tac[sue_inst_supply_covered_extends, EVERY_MEM]
QED

Theorem sue_join_inst_covered[local]:
  MEM inst (fn_insts fn) /\ sue_join_state_covered fn st ==>
  sue_join_state_covered fn (sue_expand_join_inst_supply fn.fn_blocks ids live st inst)
Proof
  PairCases_on `st` >> strip_tac >> simp[sue_expand_join_inst_supply_def] >>
  Cases_on `inst.inst_opcode = PHI` >> simp[]
  >- (qmatch_goalsub_abbrev_tac `FOLDL _ _ edges` >>
      Cases_on `FOLDL (sue_expand_phi_edge_supply fn.fn_blocks ids live)
                       (inst,st0,st1,st2) edges` >> PairCases_on `r` >> simp[] >>
      qunabbrev_tac `edges` >> drule_all sue_join_phi_edges_covered >> strip_tac >>
      irule sue_join_state_covered_update >> simp[] >>
      metis_tac[sue_join_state_covered_def, sue_supply_extends_refl]) >>
  Cases_on `sue_should_skip inst.inst_opcode` >> simp[] >>
  Cases_on `sue_expand_inst_supply st0 st2 inst` >> simp[] >>
  `FRONT (sue_join_segment st1 inst) =
    (case FLOOKUP st1 inst.inst_id of NONE => [] | SOME out => FRONT out)` by
    (Cases_on `FLOOKUP st1 inst.inst_id` >> simp[sue_join_segment_def]) >>
  metis_tac[sue_join_ordinary_covered]
QED

Theorem sue_join_fold_covered:
  ir_supply_inst_ok s /\
  EVERY (\v. MEM v s.irs_used_vars) (fn_ir_vars fn) /\
  EVERY (\id. MEM id s.irs_used_inst_ids) (fn_ir_inst_ids fn) /\
  sue_join_fold fn s = (g,edits,s') ==>
  (!key out. FLOOKUP edits key = SOME out ==>
     out <> [] /\ EVERY (sue_inst_supply_covered s') out) /\
  (!i. MEM i (fn_insts fn) ==>
     EVERY (sue_inst_supply_covered s') (sue_join_segment edits i))
Proof
  strip_tac >> `sue_join_state_covered fn (sue_join_fold fn s)` by
    (irule sue_join_fold_preserves >> simp[sue_join_inst_covered] >>
     fs[sue_join_state_covered_def, sue_supply_covered_collectors]) >>
  gvs[] >> metis_tac[sue_join_state_covered_def, sue_join_segment_covered]
QED

Theorem sue_expand_function_supply_covered:
  ir_supply_inst_ok s /\
  EVERY (\v. MEM v s.irs_used_vars) (fn_ir_vars fn) /\
  EVERY (\id. MEM id s.irs_used_inst_ids) (fn_ir_inst_ids fn) /\
  sue_expand_function_supply s fn = (fn',s') ==>
  EVERY (\v. MEM v s'.irs_used_vars) (fn_ir_vars fn') /\
  EVERY (\id. MEM id s'.irs_used_inst_ids) (fn_ir_inst_ids fn')
Proof
  strip_tac >> Cases_on `EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn)`
  >- (Cases_on `sue_expand_blocks_supply (dfg_build_function fn) s fn.fn_blocks` >>
      gvs[sue_expand_function_supply_def, fn_ir_vars_def, fn_ir_inst_ids_def] >>
      drule_all sue_expand_blocks_supply_covered >> simp[]) >>
  Cases_on `sue_join_fold fn s` >> PairCases_on `r` >>
  drule_all sue_join_fold_covered >> strip_tac >>
  drule_all sue_expand_function_supply_join >> strip_tac >> gvs[] >>
  simp[GSYM sue_supply_covered_collectors, sue_join_project_fn_insts,
       EVERY_FLAT, EVERY_MAP] >> simp[EVERY_MEM]
QED

Theorem sue_expand_functions_supply_covered:
  !s fns fns' s'.
    ir_supply_inst_ok s /\
    EVERY (\v. MEM v s.irs_used_vars) (FLAT (MAP fn_ir_vars fns)) /\
    EVERY (\id. MEM id s.irs_used_inst_ids)
      (FLAT (MAP fn_ir_inst_ids fns)) /\
    sue_expand_functions_supply s fns = (fns',s') ==>
    EVERY (\v. MEM v s'.irs_used_vars) (FLAT (MAP fn_ir_vars fns')) /\
    EVERY (\id. MEM id s'.irs_used_inst_ids)
      (FLAT (MAP fn_ir_inst_ids fns'))
Proof
  Induct_on `fns`
  >- simp[sue_expand_functions_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `sue_expand_function_supply s h` >>
  rename1 `sue_expand_function_supply s h = (fn1,s1)` >>
  Cases_on `sue_expand_functions_supply s1 fns` >>
  rename1 `sue_expand_functions_supply s1 fns = (fns1,s2)` >>
  qpat_x_assum `!s fns' s'. _`
    (qspecl_then [`s1`,`fns1`,`s2`] assume_tac) >>
  qpat_x_assum `sue_expand_functions_supply s (h::fns) = _` mp_tac >>
  simp[Once sue_expand_functions_supply_def] >> strip_tac >>
  gvs[listTheory.EVERY_APPEND] >>
  `sue_supply_extends s s1` by
    metis_tac[sue_expand_function_supply_extends] >>
  `ir_supply_inst_ok s1` by gvs[sue_supply_extends_def] >>
  `EVERY (\v. MEM v s1.irs_used_vars) (fn_ir_vars fn1) /\
   EVERY (\id. MEM id s1.irs_used_inst_ids) (fn_ir_inst_ids fn1)` by
    metis_tac[sue_expand_function_supply_covered] >>
  `(!v. MEM v s.irs_used_vars ==> MEM v s1.irs_used_vars) /\
   (!id. MEM id s.irs_used_inst_ids ==> MEM id s1.irs_used_inst_ids)` by
    metis_tac[sue_supply_extends_members] >>
  `EVERY (\v. MEM v s1.irs_used_vars) (FLAT (MAP fn_ir_vars fns)) /\
   EVERY (\id. MEM id s1.irs_used_inst_ids)
      (FLAT (MAP fn_ir_inst_ids fns))` by
    (qpat_assum `EVERY _ (FLAT (MAP fn_ir_vars fns))` mp_tac >>
     qpat_assum `EVERY _ (FLAT (MAP fn_ir_inst_ids fns))` mp_tac >>
     qpat_assum `!v. MEM v s.irs_used_vars ==> MEM v s1.irs_used_vars` mp_tac >>
     qpat_assum `!id. MEM id s.irs_used_inst_ids ==>
                       MEM id s1.irs_used_inst_ids` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp_tac bool_ss [listTheory.EVERY_MEM] >> metis_tac[]) >>
  `EVERY (\v. MEM v s'.irs_used_vars) (FLAT (MAP fn_ir_vars fns1)) /\
   EVERY (\id. MEM id s'.irs_used_inst_ids)
      (FLAT (MAP fn_ir_inst_ids fns1))` by metis_tac[] >>
  `sue_supply_extends s1 s'` by
    metis_tac[sue_expand_functions_supply_extends] >>
  `(!v. MEM v s1.irs_used_vars ==> MEM v s'.irs_used_vars) /\
   (!id. MEM id s1.irs_used_inst_ids ==> MEM id s'.irs_used_inst_ids)` by
    metis_tac[sue_supply_extends_members] >>
  (* Only coverage and membership transport remain; do not rewrite the IH. *)
  qpat_assum `EVERY _ (fn_ir_vars fn1)` mp_tac >>
  qpat_assum `EVERY _ (fn_ir_inst_ids fn1)` mp_tac >>
  qpat_assum `EVERY _ (FLAT (MAP fn_ir_vars fns1))` mp_tac >>
  qpat_assum `EVERY _ (FLAT (MAP fn_ir_inst_ids fns1))` mp_tac >>
  qpat_assum `!v. MEM v s1.irs_used_vars ==> MEM v s'.irs_used_vars` mp_tac >>
  qpat_assum `!id. MEM id s1.irs_used_inst_ids ==>
                    MEM id s'.irs_used_inst_ids` mp_tac >>
  POP_ASSUM_LIST (K all_tac) >>
  simp_tac bool_ss [listTheory.EVERY_MEM] >> metis_tac[]
QED

Theorem sue_expand_context_supply_covered:
  ir_supply_inst_ok s /\
  EVERY (\v. MEM v s.irs_used_vars)
    (FLAT (MAP fn_ir_vars ctx.ctx_functions)) /\
  EVERY (\id. MEM id s.irs_used_inst_ids)
    (FLAT (MAP fn_ir_inst_ids ctx.ctx_functions)) /\
  sue_expand_context_supply s ctx = (ctx',s') ==>
  EVERY (\v. MEM v s'.irs_used_vars)
    (FLAT (MAP fn_ir_vars ctx'.ctx_functions)) /\
  EVERY (\id. MEM id s'.irs_used_inst_ids)
    (FLAT (MAP fn_ir_inst_ids ctx'.ctx_functions))
Proof
  rpt strip_tac >> Cases_on `sue_expand_functions_supply s ctx.ctx_functions` >>
  gvs[sue_expand_context_supply_def] >>
  metis_tac[sue_expand_functions_supply_covered]
QED

Theorem sue_unit_supply_covered:
  ir_supply_inst_ok s /\
  EVERY (\v. MEM v s.irs_used_vars) (unit_ir_vars unit) /\
  EVERY (\id. MEM id s.irs_used_inst_ids) (unit_ir_inst_ids unit) /\
  sue_unit_supply s unit = (unit',s') ==>
  EVERY (\v. MEM v s'.irs_used_vars) (unit_ir_vars unit') /\
  EVERY (\id. MEM id s'.irs_used_inst_ids) (unit_ir_inst_ids unit')
Proof
  rpt strip_tac >> Cases_on `sue_expand_context_supply s unit.cu_context` >>
  gvs[sue_unit_supply_def, unit_ir_vars_def, unit_ir_inst_ids_def] >>
  metis_tac[sue_expand_context_supply_covered]
QED


Theorem sue_configured_with_supply_contract:
  sue_configured_with_supply unit = (unit',s') ==>
  ?new_vars new_ids.
    s'.irs_used_vars = new_vars ++ unit_ir_vars unit /\
    ALL_DISTINCT new_vars /\
    EVERY (\v. ~MEM v (unit_ir_vars unit)) new_vars /\
    s'.irs_used_inst_ids = new_ids ++ unit_ir_inst_ids unit /\
    ALL_DISTINCT new_ids /\
    EVERY (\id. ~MEM id (unit_ir_inst_ids unit)) new_ids /\
    EVERY (\v. MEM v s'.irs_used_vars) (unit_ir_vars unit') /\
    EVERY (\id. MEM id s'.irs_used_inst_ids) (unit_ir_inst_ids unit')
Proof
  strip_tac >>
  `sue_unit_supply (init_ir_supply unit) unit = (unit',s')` by
    gvs[sue_configured_with_supply_def] >>
  `sue_supply_extends (init_ir_supply unit) s'` by
    metis_tac[sue_unit_supply_extends, init_ir_supply_inst_ok] >>
  `EVERY (\v. MEM v (init_ir_supply unit).irs_used_vars)
      (unit_ir_vars unit)` by
    simp[init_ir_supply_fields, listTheory.EVERY_MEM] >>
  `EVERY (\id. MEM id (init_ir_supply unit).irs_used_inst_ids)
      (unit_ir_inst_ids unit)` by
    simp[init_ir_supply_fields, listTheory.EVERY_MEM] >>
  `EVERY (\v. MEM v s'.irs_used_vars) (unit_ir_vars unit') /\
   EVERY (\id. MEM id s'.irs_used_inst_ids) (unit_ir_inst_ids unit')` by
    metis_tac[sue_unit_supply_covered, init_ir_supply_inst_ok] >>
  gvs[sue_supply_extends_def, init_ir_supply_fields] >>
  metis_tac[]
QED

Theorem sue_configured_used_vars_all_distinct:
  ALL_DISTINCT (unit_ir_vars unit) /\
  sue_configured_with_supply unit = (unit',s') ==>
  ALL_DISTINCT s'.irs_used_vars
Proof
  rpt strip_tac >>
  `sue_unit_supply (init_ir_supply unit) unit = (unit',s')` by
    gvs[sue_configured_with_supply_def] >>
  `sue_supply_extends (init_ir_supply unit) s'` by
    metis_tac[sue_unit_supply_extends, init_ir_supply_inst_ok] >>
  gvs[sue_supply_extends_def, init_ir_supply_fields,
      listTheory.ALL_DISTINCT_APPEND, listTheory.EVERY_MEM]
QED

Theorem sue_configured_used_inst_ids_all_distinct:
  ALL_DISTINCT (unit_ir_inst_ids unit) /\
  sue_configured_with_supply unit = (unit',s') ==>
  ALL_DISTINCT s'.irs_used_inst_ids
Proof
  rpt strip_tac >>
  `sue_unit_supply (init_ir_supply unit) unit = (unit',s')` by
    gvs[sue_configured_with_supply_def] >>
  `sue_supply_extends (init_ir_supply unit) s'` by
    metis_tac[sue_unit_supply_extends, init_ir_supply_inst_ok] >>
  gvs[sue_supply_extends_def, init_ir_supply_fields,
      listTheory.ALL_DISTINCT_APPEND, listTheory.EVERY_MEM]
QED


Definition sue_ids_supply_ok_def:
  sue_ids_supply_ok s old_ids new_ids s' <=>
    sue_supply_extends s s' /\
    ALL_DISTINCT new_ids /\
    EVERY (\id. MEM id s'.irs_used_inst_ids) new_ids /\
    (!id. MEM id new_ids /\ MEM id s.irs_used_inst_ids ==>
          MEM id old_ids)
End

Theorem sue_ids_supply_ok_append:
  ALL_DISTINCT (old1 ++ old2) /\
  EVERY (\id. MEM id s.irs_used_inst_ids) (old1 ++ old2) /\
  sue_ids_supply_ok s old1 new1 s1 /\
  sue_ids_supply_ok s1 old2 new2 s2 ==>
  sue_ids_supply_ok s (old1 ++ old2) (new1 ++ new2) s2
Proof
  rpt strip_tac >>
  qpat_x_assum `sue_ids_supply_ok s old1 new1 s1` mp_tac >>
  simp[sue_ids_supply_ok_def] >> strip_tac >>
  qpat_x_assum `sue_ids_supply_ok s1 old2 new2 s2` mp_tac >>
  simp[sue_ids_supply_ok_def] >> strip_tac >>
  `!id. MEM id new1 ==> ~MEM id new2` by
    (rpt strip_tac >>
     `MEM id s1.irs_used_inst_ids` by
       (qpat_assum `EVERY (\x. MEM x s1.irs_used_inst_ids) new1` mp_tac >>
        pure_rewrite_tac[listTheory.EVERY_MEM] >>
        disch_then (qspec_then `id` mp_tac) >> simp[]) >>
     `MEM id old2` by metis_tac[] >>
     `MEM id s.irs_used_inst_ids` by
       (qpat_assum
          `EVERY (\x. MEM x s.irs_used_inst_ids) (old1 ++ old2)` mp_tac >>
        pure_rewrite_tac[listTheory.EVERY_MEM] >>
        disch_then (qspec_then `id` mp_tac) >> simp[]) >>
     gvs[listTheory.ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  `EVERY (\id. MEM id s2.irs_used_inst_ids) new1` by
    (gvs[listTheory.EVERY_MEM] >>
     metis_tac[sue_supply_extends_members]) >>
  gvs[sue_ids_supply_ok_def, listTheory.ALL_DISTINCT_APPEND,
      listTheory.EVERY_MEM] >>
  metis_tac[sue_supply_extends_trans, sue_supply_extends_members]
QED


Theorem sue_ids_supply_ok_nil_append:
  sue_ids_supply_ok s [] new1 s1 /\
  sue_ids_supply_ok s1 [] new2 s2 ==>
  sue_ids_supply_ok s [] (new1 ++ new2) s2
Proof
  rpt strip_tac >>
  gvs[sue_ids_supply_ok_def] >>
  `!id. MEM id new1 ==> ~MEM id new2` by
    (gvs[listTheory.EVERY_MEM] >> metis_tac[]) >>
  `EVERY (\id. MEM id s2.irs_used_inst_ids) new1` by
    (gvs[listTheory.EVERY_MEM] >>
     metis_tac[sue_supply_extends_members]) >>
  gvs[sue_ids_supply_ok_def, listTheory.ALL_DISTINCT_APPEND,
      listTheory.EVERY_MEM] >>
  metis_tac[sue_supply_extends_trans, sue_supply_extends_members]
QED

Theorem sue_alloc_assign_supply_ids_ok:
  ir_supply_inst_ok s /\
  sue_alloc_assign_supply s op = (a,newop,s') ==>
  sue_ids_supply_ok s [] [a.inst_id] s'
Proof
  rpt strip_tac >>
  drule_all sue_alloc_assign_supply_contract >> strip_tac >>
  `sue_supply_extends s s'` by
    metis_tac[sue_alloc_assign_supply_extends] >>
  gvs[sue_ids_supply_ok_def]
QED


Theorem sue_ids_supply_ok_nil_rev_append:
  sue_ids_supply_ok s [] new1 s1 /\
  sue_ids_supply_ok s1 [] new2 s2 ==>
  sue_ids_supply_ok s [] (new2 ++ new1) s2
Proof
  rpt strip_tac >>
  gvs[sue_ids_supply_ok_def] >>
  `!id. MEM id new1 ==> ~MEM id new2` by
    (gvs[listTheory.EVERY_MEM] >> metis_tac[]) >>
  `EVERY (\id. MEM id s2.irs_used_inst_ids) new1` by
    (gvs[listTheory.EVERY_MEM] >>
     metis_tac[sue_supply_extends_members]) >>
  gvs[sue_ids_supply_ok_def, listTheory.ALL_DISTINCT_APPEND,
      listTheory.EVERY_MEM] >>
  metis_tac[sue_supply_extends_trans, sue_supply_extends_members]
QED

Theorem sue_expand_ops_supply_ids_ok:
  !dfg inst s ops op_idx assigns new_ops s'.
    ir_supply_inst_ok s /\
    sue_expand_ops_supply dfg inst s ops op_idx = (assigns,new_ops,s') ==>
    sue_ids_supply_ok s [] (MAP (\i. i.inst_id) assigns) s'
Proof
  Induct_on `ops`
  >- simp[sue_expand_ops_supply_def, sue_ids_supply_ok_def,
          sue_supply_extends_refl] >>
  rpt gen_tac >> simp[Once sue_expand_ops_supply_def] >>
  Cases_on `sue_needs_assign dfg inst op_idx` >> simp[]
  >- (Cases_on `sue_alloc_assign_supply s h` >> PairCases_on `r` >>
      rename1 `sue_alloc_assign_supply s h = (copy,newop,s1)` >>
      Cases_on `sue_expand_ops_supply dfg inst s1 ops (op_idx + 1)` >>
      PairCases_on `r` >> simp[] >> strip_tac >> gvs[] >>
      `ir_supply_inst_ok s1` by
        (drule_all sue_alloc_assign_supply_extends >>
         disch_then (ACCEPT_TAC o MATCH_MP sue_supply_extends_inst_ok)) >>
      drule_all sue_alloc_assign_supply_ids_ok >> strip_tac >>
      rename1 `sue_expand_ops_supply _ _ s1 ops _ = (tail,_,sf)` >>
      `sue_ids_supply_ok s1 [] (MAP (\i. i.inst_id) tail) sf` by metis_tac[] >>
      drule_all sue_ids_supply_ok_nil_append >> simp[]) >>
  Cases_on `sue_expand_ops_supply dfg inst s ops (op_idx + 1)` >>
  PairCases_on `r` >> simp[] >> metis_tac[]
QED

Theorem sue_expand_inst_supply_ids_ok:
  ir_supply_inst_ok s /\
  MEM inst.inst_id s.irs_used_inst_ids /\
  sue_expand_inst_supply dfg s inst = (out,s') ==>
  sue_ids_supply_ok s [inst.inst_id] (MAP (\i. i.inst_id) out) s'
Proof
  rpt strip_tac >> Cases_on `sue_should_skip inst.inst_opcode`
  >- gvs[sue_expand_inst_supply_def, sue_ids_supply_ok_def,
          sue_supply_extends_refl] >>
  qabbrev_tac `stored = python_stack_operands inst.inst_opcode inst.inst_operands` >>
  Cases_on `sue_expand_ops_supply dfg (inst with inst_operands := stored) s stored 0` >>
  PairCases_on `r` >>
  rename1 `sue_expand_ops_supply _ _ _ _ _ = (assigns,new_ops,s1)` >>
  gvs[sue_expand_inst_supply_def] >>
  `sue_ids_supply_ok s [] (MAP (\i. i.inst_id) assigns) s'` by
    metis_tac[sue_expand_ops_supply_ids_ok] >>
  gvs[sue_ids_supply_ok_def, listTheory.ALL_DISTINCT_APPEND,
      listTheory.EVERY_MEM] >>
  metis_tac[sue_supply_extends_members]
QED


Theorem sue_expand_insts_supply_ids_ok:
  !dfg s insts outs s'.
    ir_supply_inst_ok s /\
    ALL_DISTINCT (MAP (\i. i.inst_id) insts) /\
    EVERY (\i. MEM i.inst_id s.irs_used_inst_ids) insts /\
    sue_expand_insts_supply dfg s insts = (outs,s') ==>
    sue_ids_supply_ok s (MAP (\i. i.inst_id) insts)
      (MAP (\i. i.inst_id) outs) s'
Proof
  Induct_on `insts`
  >- simp[sue_expand_insts_supply_def, sue_ids_supply_ok_def,
          sue_supply_extends_refl] >>
  rpt strip_tac >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  rename1 `sue_expand_inst_supply dfg s h = (head_out,s1)` >>
  Cases_on `sue_expand_insts_supply dfg s1 insts` >>
  rename1 `sue_expand_insts_supply dfg s1 insts = (tail_out,s2)` >>
  gvs[sue_expand_insts_supply_def] >>
  `sue_ids_supply_ok s [h.inst_id]
      (MAP (\i. i.inst_id) head_out) s1` by
    metis_tac[sue_expand_inst_supply_ids_ok] >>
  `sue_supply_extends s s1` by gvs[sue_ids_supply_ok_def] >>
  `ir_supply_inst_ok s1` by gvs[sue_supply_extends_def] >>
  `EVERY (\i. MEM i.inst_id s1.irs_used_inst_ids) insts` by
    (gvs[listTheory.EVERY_MEM] >>
     metis_tac[sue_supply_extends_members]) >>
  `sue_ids_supply_ok s1 (MAP (\i. i.inst_id) insts)
      (MAP (\i. i.inst_id) tail_out) s'` by metis_tac[] >>
  `ALL_DISTINCT ([h.inst_id] ++ MAP (\i. i.inst_id) insts)` by simp[] >>
  `EVERY (\id. MEM id s.irs_used_inst_ids)
      ([h.inst_id] ++ MAP (\i. i.inst_id) insts)` by
    gvs[listTheory.EVERY_MAP] >>
  drule_all sue_ids_supply_ok_append >> simp[]
QED


Theorem sue_expand_block_supply_ids_ok:
  ir_supply_inst_ok s /\
  ALL_DISTINCT (block_ir_inst_ids bb) /\
  EVERY (\id. MEM id s.irs_used_inst_ids) (block_ir_inst_ids bb) /\
  sue_expand_block_supply dfg s bb = (bb',s') ==>
  sue_ids_supply_ok s (block_ir_inst_ids bb) (block_ir_inst_ids bb') s'
Proof
  rpt strip_tac >>
  Cases_on `sue_expand_insts_supply dfg s bb.bb_instructions` >>
  gvs[sue_expand_block_supply_def, block_ir_inst_ids_def,
      listTheory.EVERY_MAP] >>
  metis_tac[sue_expand_insts_supply_ids_ok]
QED

Theorem sue_expand_blocks_supply_ids_ok:
  !dfg s bbs bbs' s'.
    ir_supply_inst_ok s /\
    ALL_DISTINCT (FLAT (MAP block_ir_inst_ids bbs)) /\
    EVERY (\id. MEM id s.irs_used_inst_ids)
      (FLAT (MAP block_ir_inst_ids bbs)) /\
    sue_expand_blocks_supply dfg s bbs = (bbs',s') ==>
    sue_ids_supply_ok s (FLAT (MAP block_ir_inst_ids bbs))
      (FLAT (MAP block_ir_inst_ids bbs')) s'
Proof
  Induct_on `bbs`
  >- simp[sue_expand_blocks_supply_def, sue_ids_supply_ok_def,
          sue_supply_extends_refl] >>
  rpt strip_tac >>
  Cases_on `sue_expand_block_supply dfg s h` >>
  rename1 `sue_expand_block_supply dfg s h = (bb1,s1)` >>
  Cases_on `sue_expand_blocks_supply dfg s1 bbs` >>
  rename1 `sue_expand_blocks_supply dfg s1 bbs = (bbs1,s2)` >>
  gvs[sue_expand_blocks_supply_def, listTheory.ALL_DISTINCT_APPEND,
      listTheory.EVERY_APPEND] >>
  `sue_ids_supply_ok s (block_ir_inst_ids h)
      (block_ir_inst_ids bb1) s1` by
    metis_tac[sue_expand_block_supply_ids_ok] >>
  `sue_supply_extends s s1` by gvs[sue_ids_supply_ok_def] >>
  `ir_supply_inst_ok s1` by gvs[sue_supply_extends_def] >>
  `EVERY (\id. MEM id s1.irs_used_inst_ids)
      (FLAT (MAP block_ir_inst_ids bbs))` by
    (gvs[listTheory.EVERY_MEM] >>
     metis_tac[sue_supply_extends_members]) >>
  `sue_ids_supply_ok s1 (FLAT (MAP block_ir_inst_ids bbs))
      (FLAT (MAP block_ir_inst_ids bbs1)) s'` by metis_tac[] >>
  `ALL_DISTINCT
      (block_ir_inst_ids h ++ FLAT (MAP block_ir_inst_ids bbs))` by
    simp[listTheory.ALL_DISTINCT_APPEND] >>
  `EVERY (\id. MEM id s.irs_used_inst_ids)
      (block_ir_inst_ids h ++ FLAT (MAP block_ir_inst_ids bbs))` by
    simp[listTheory.EVERY_APPEND] >>
  drule_all sue_ids_supply_ok_append >> simp[]
QED


Definition sue_join_prefix_ids_def:
  sue_join_prefix_ids edits key =
    case FLOOKUP edits key of
      NONE => []
    | SOME out => MAP (\i. i.inst_id) (FRONT out)
End

Theorem sue_join_segment_prefix_ids[local]:
  MAP (\i. i.inst_id) (FRONT (sue_join_segment edits i)) =
  sue_join_prefix_ids edits i.inst_id
Proof
  Cases_on `FLOOKUP edits i.inst_id` >> simp[sue_join_segment_def, sue_join_prefix_ids_def]
QED

(* A prefix only contains newly allocated IDs, each with one map key.
   Overwriting a key may discard some of them without invalidating either fact. *)
Definition sue_join_prefixes_ok_def:
  sue_join_prefixes_ok s0 s edits <=>
    (!key. sue_ids_supply_ok s0 [] (sue_join_prefix_ids edits key) s) /\
    (!id k1 k2. MEM id (sue_join_prefix_ids edits k1) /\
               MEM id (sue_join_prefix_ids edits k2) ==> k1 = k2)
End

Theorem sue_join_prefixes_ok_extends[local]:
  sue_join_prefixes_ok s0 s edits ==> sue_supply_extends s0 s
Proof
  simp[sue_join_prefixes_ok_def, sue_ids_supply_ok_def] >> metis_tac[]
QED

Theorem sue_join_prefixes_ok_store[local]:
  sue_join_prefixes_ok s0 s edits /\ sue_ids_supply_ok s [] new s' /\
  MAP (\i. i.inst_id) (FRONT out) =
    (if keep then sue_join_prefix_ids edits key else []) ++ new ==>
  sue_join_prefixes_ok s0 s' (edits |+ (key,out))
Proof
  strip_tac >>
  `!k. sue_ids_supply_ok s0 [] (sue_join_prefix_ids edits k) s'` by
    (fs[sue_join_prefixes_ok_def] >> gen_tac >>
     `sue_ids_supply_ok s [] [] s'` by fs[sue_ids_supply_ok_def] >>
     metis_tac[sue_ids_supply_ok_nil_append, APPEND_NIL]) >>
  `sue_ids_supply_ok s0 [] (MAP (\i. i.inst_id) (FRONT out)) s'` by
    (fs[sue_join_prefixes_ok_def] >> Cases_on `keep` >> fs[]
     >- metis_tac[sue_ids_supply_ok_nil_append] >>
     `sue_ids_supply_ok s0 [] [] s` by fs[sue_ids_supply_ok_def] >>
     metis_tac[sue_ids_supply_ok_nil_append, APPEND]) >>
  `!id k. MEM id new ==> ~MEM id (sue_join_prefix_ids edits k)` by
    (fs[sue_join_prefixes_ok_def, sue_ids_supply_ok_def, EVERY_MEM] >> metis_tac[]) >>
  simp[sue_join_prefixes_ok_def] >> conj_tac
  >- (qpat_x_assum `MAP _ (FRONT out) = _` kall_tac >>
      qx_gen_tac `k` >> Cases_on `key = k` >>
      fs[sue_join_prefix_ids_def, FLOOKUP_UPDATE]) >>
  rpt gen_tac >>
  Cases_on `key = k1` >> Cases_on `key = k2` >>
  simp[sue_join_prefix_ids_def, FLOOKUP_UPDATE] >>
  Cases_on `keep` >> fs[sue_join_prefixes_ok_def, sue_join_prefix_ids_def] >> metis_tac[]
QED

Theorem sue_expand_inst_supply_prefix_ids_ok[local]:
  ir_supply_inst_ok s /\ MEM inst.inst_id s.irs_used_inst_ids /\
  sue_expand_inst_supply g s inst = (out,s') ==>
  out <> [] /\ sue_ids_supply_ok s [] (MAP (\i. i.inst_id) (FRONT out)) s'
Proof
  strip_tac >> drule_all sue_expand_inst_supply_ids_ok >> strip_tac >>
  drule sue_expand_inst_supply_syntax >> strip_tac >>
  gvs[FRONT_APPEND, sue_ids_supply_ok_def, ALL_DISTINCT_APPEND, EVERY_MEM] >>
  metis_tac[]
QED

Theorem sue_join_phi_edge_prefix_ids[local]:
  sue_join_prefixes_ok s0 s edits ==>
  case sue_expand_phi_edge_supply bbs ids live (phi,g,edits,s) edge of
    (_,_,edits',s') => sue_join_prefixes_ok s0 s' edits'
Proof
  PairCases_on `edge` >> strip_tac >> simp[sue_expand_phi_edge_supply_def] >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `lookup_block edge1 bbs` >> simp[] >>
  rename1 `lookup_block _ _ = SOME pred` >>
  Cases_on `REVERSE pred.bb_instructions` >> simp[] >>
  rename1 `REVERSE pred.bb_instructions = term::_` >>
  Cases_on `sue_alloc_assign_supply s (Var edge2)` >> PairCases_on `r` >>
  rename1 `sue_alloc_assign_supply s (Var v) = (copy,newop,s1)` >>
  simp[GSYM sue_join_segment_def] >>
  `ir_supply_inst_ok s` by metis_tac[sue_join_prefixes_ok_extends, sue_supply_extends_inst_ok] >>
  drule_all sue_alloc_assign_supply_ids_ok >> strip_tac >>
  irule sue_join_prefixes_ok_store >> qexistsl [`T`, `[copy.inst_id]`, `s`] >>
  simp[FRONT_APPEND, sue_join_segment_prefix_ids]
QED

Theorem sue_join_phi_edges_prefix_ids[local]:
  sue_join_prefixes_ok s0 s edits /\
  FOLDL (sue_expand_phi_edge_supply bbs ids live) (phi,g,edits,s) edges =
    (phi',g',edits',s') ==>
  sue_join_prefixes_ok s0 s' edits'
Proof
  strip_tac >>
  `(case FOLDL (sue_expand_phi_edge_supply bbs ids live) (phi,g,edits,s) edges of
      (_,_,m1,s1) => sue_join_prefixes_ok s0 s1 m1)` suffices_by simp[] >>
  match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) (Q.ISPEC
    `\(st : instruction # dfg_analysis # (num |-> instruction list) # ir_supply).
      case st of (_,_,m1,s1) => sue_join_prefixes_ok s0 s1 m1`
    sue_join_foldl_preserves)) >>
  simp[] >> rpt gen_tac >> PairCases_on `st` >> simp[] >>
  metis_tac[sue_join_phi_edge_prefix_ids]
QED

Theorem sue_join_inst_prefix_ids[local]:
  sue_join_prefixes_ok s0 s edits /\ MEM inst.inst_id s0.irs_used_inst_ids ==>
  case sue_expand_join_inst_supply bbs ids live (g,edits,s) inst of
    (_,edits',s') => sue_join_prefixes_ok s0 s' edits'
Proof
  strip_tac >> simp[sue_expand_join_inst_supply_def] >>
  Cases_on `inst.inst_opcode = PHI` >> simp[]
  >- (qmatch_goalsub_abbrev_tac `FOLDL _ _ edges` >>
      Cases_on `FOLDL (sue_expand_phi_edge_supply bbs ids live) (inst,g,edits,s) edges` >>
      PairCases_on `r` >> simp[] >> drule_all sue_join_phi_edges_prefix_ids >> strip_tac >>
      irule sue_join_prefixes_ok_store >> qexistsl [`F`, `[]`, `r2`] >>
      simp[sue_ids_supply_ok_def, sue_supply_extends_refl] >>
      irule sue_supply_extends_refl >>
      metis_tac[sue_join_prefixes_ok_extends, sue_supply_extends_inst_ok]) >>
  Cases_on `sue_should_skip inst.inst_opcode` >> simp[] >>
  Cases_on `sue_expand_inst_supply g s inst` >> simp[] >>
  rename1 `sue_expand_inst_supply g s inst = (out,s')` >>
  `ir_supply_inst_ok s /\ MEM inst.inst_id s.irs_used_inst_ids` by
    metis_tac[sue_join_prefixes_ok_extends, sue_supply_extends_inst_ok,
              sue_supply_extends_members] >>
  drule_all sue_expand_inst_supply_prefix_ids_ok >> strip_tac >>
  irule sue_join_prefixes_ok_store >>
  qexistsl [`T`, `MAP (\i. i.inst_id) (FRONT out)`, `s`] >>
  simp[FRONT_APPEND_NOT_NIL] >>
  Cases_on `FLOOKUP edits inst.inst_id` >> simp[sue_join_prefix_ids_def]
QED

Theorem sue_fn_ir_inst_ids_from_insts[local]:
  fn_ir_inst_ids fn = MAP (\i. i.inst_id) (fn_insts fn)
Proof
  pure_rewrite_tac[fn_ir_inst_ids_def, fn_insts_def, fn_insts_blocks_map_id] >>
  simp[GSYM block_ir_inst_ids_def, ETA_THM]
QED

Theorem sue_join_fold_prefix_ids:
  ir_supply_inst_ok s /\
  EVERY (\id. MEM id s.irs_used_inst_ids) (fn_ir_inst_ids fn) /\
  sue_join_fold fn s = (g,edits,s') ==>
  sue_join_prefixes_ok s s' edits
Proof
  strip_tac >>
  `(case sue_join_fold fn s of (_,m1,s1) => sue_join_prefixes_ok s s1 m1)`
    suffices_by simp[] >>
  match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) (Q.INST
    [`P` |-> `\st. case st of (_,m1,s1) => sue_join_prefixes_ok s s1 m1`]
    sue_join_fold_preserves)) >>
  simp[] >> conj_tac
  >- simp[sue_join_prefixes_ok_def, sue_join_prefix_ids_def, sue_ids_supply_ok_def,
          sue_supply_extends_refl] >>
  rpt gen_tac >> PairCases_on `st` >> simp[] >> strip_tac >>
  `MEM i.inst_id s.irs_used_inst_ids` by
    (fs[sue_fn_ir_inst_ids_from_insts, EVERY_MAP] >> fs[EVERY_MEM]) >>
  metis_tac[sue_join_inst_prefix_ids]
QED

Theorem sue_join_key_ids_mem[local]:
  MEM id (FLAT (MAP (\k. sue_join_prefix_ids edits k ++ [k]) keys)) <=>
  MEM id keys \/ (?k. MEM k keys /\ MEM id (sue_join_prefix_ids edits k))
Proof
  simp[MEM_FLAT, MEM_MAP] >> metis_tac[MEM_APPEND, MEM]
QED

Theorem sue_join_key_ids_distinct[local]:
  !keys. sue_join_prefixes_ok s s' edits /\ ALL_DISTINCT keys /\
     EVERY (\k. MEM k s.irs_used_inst_ids) keys ==>
     ALL_DISTINCT (FLAT (MAP (\k. sue_join_prefix_ids edits k ++ [k]) keys))
Proof
  Induct >> simp[ALL_DISTINCT_APPEND, sue_join_key_ids_mem] >>
  rpt strip_tac >>
  fs[sue_join_prefixes_ok_def, sue_ids_supply_ok_def, EVERY_MEM] >>
  metis_tac[]
QED

Theorem sue_join_key_ids_ok[local]:
  sue_join_prefixes_ok s s' edits /\ ALL_DISTINCT keys /\
  EVERY (\k. MEM k s.irs_used_inst_ids) keys ==>
  sue_ids_supply_ok s keys
    (FLAT (MAP (\k. sue_join_prefix_ids edits k ++ [k]) keys)) s'
Proof
  strip_tac >> drule_all sue_join_key_ids_distinct >> strip_tac >>
  drule sue_join_prefixes_ok_extends >> strip_tac >> simp[sue_ids_supply_ok_def] >>
  drule sue_supply_extends_members >> strip_tac >>
  fs[sue_join_prefixes_ok_def, sue_ids_supply_ok_def, EVERY_MEM, sue_join_key_ids_mem] >>
  metis_tac[]
QED

Theorem sue_join_segment_ids[local]:
  MEM i (fn_insts fn) /\ sue_join_fold fn s = (g,edits,s') ==>
  MAP (\a. a.inst_id) (sue_join_segment edits i) =
    sue_join_prefix_ids edits i.inst_id ++ [i.inst_id]
Proof
  strip_tac >> drule_all sue_join_fold_segment_origin >> strip_tac >>
  qpat_assum `sue_join_segment edits i = _` mp_tac >>
  qspec_then `i` mp_tac (Q.GEN `i` sue_join_segment_prefix_ids) >>
  simp[FRONT_APPEND] >> metis_tac[]
QED

Theorem sue_join_projection_ids[local]:
  sue_join_fold fn s = (g,edits,s') ==>
  fn_ir_inst_ids (fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
    FLAT (MAP (sue_join_segment edits) bb.bb_instructions)) fn.fn_blocks) =
  FLAT (MAP (\k. sue_join_prefix_ids edits k ++ [k]) (fn_ir_inst_ids fn))
Proof
  strip_tac >> simp[sue_fn_ir_inst_ids_from_insts, sue_join_project_fn_insts, MAP_FLAT, MAP_MAP_o] >>
  AP_TERM_TAC >> simp[MAP_EQ_f] >>
  rpt strip_tac >> drule_all sue_join_segment_ids >> simp[]
QED

Theorem sue_expand_function_supply_ids_ok:
  ir_supply_inst_ok s /\
  ALL_DISTINCT (fn_ir_inst_ids fn) /\
  EVERY (\id. MEM id s.irs_used_inst_ids) (fn_ir_inst_ids fn) /\
  sue_expand_function_supply s fn = (fn',s') ==>
  sue_ids_supply_ok s (fn_ir_inst_ids fn) (fn_ir_inst_ids fn') s'
Proof
  strip_tac >> Cases_on `EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn)`
  >- (Cases_on `sue_expand_blocks_supply (dfg_build_function fn) s fn.fn_blocks` >>
      gvs[sue_expand_function_supply_def, fn_ir_inst_ids_def] >>
      drule_all sue_expand_blocks_supply_ids_ok >> simp[]) >>
  Cases_on `sue_join_fold fn s` >> PairCases_on `r` >>
  drule_all sue_join_fold_prefix_ids >> strip_tac >>
  drule_all sue_expand_function_supply_join >> strip_tac >> gvs[] >>
  drule sue_join_projection_ids >> disch_then (simp o single) >>
  irule sue_join_key_ids_ok >> simp[]
QED

Theorem sue_expand_functions_supply_ids_ok:
  !s fns fns' s'.
    ir_supply_inst_ok s /\
    ALL_DISTINCT (FLAT (MAP fn_ir_inst_ids fns)) /\
    EVERY (\id. MEM id s.irs_used_inst_ids)
      (FLAT (MAP fn_ir_inst_ids fns)) /\
    sue_expand_functions_supply s fns = (fns',s') ==>
    sue_ids_supply_ok s (FLAT (MAP fn_ir_inst_ids fns))
      (FLAT (MAP fn_ir_inst_ids fns')) s'
Proof
  Induct_on `fns`
  >- simp[sue_expand_functions_supply_def, sue_ids_supply_ok_def,
          sue_supply_extends_refl] >>
  rpt strip_tac >>
  Cases_on `sue_expand_function_supply s h` >>
  rename1 `sue_expand_function_supply s h = (fn1,s1)` >>
  Cases_on `sue_expand_functions_supply s1 fns` >>
  rename1 `sue_expand_functions_supply s1 fns = (fns1,s2)` >>
  gvs[sue_expand_functions_supply_def, listTheory.ALL_DISTINCT_APPEND,
      listTheory.EVERY_APPEND] >>
  `sue_ids_supply_ok s (fn_ir_inst_ids h) (fn_ir_inst_ids fn1) s1` by
    metis_tac[sue_expand_function_supply_ids_ok] >>
  `sue_supply_extends s s1` by gvs[sue_ids_supply_ok_def] >>
  `ir_supply_inst_ok s1` by gvs[sue_supply_extends_def] >>
  `EVERY (\id. MEM id s1.irs_used_inst_ids)
      (FLAT (MAP fn_ir_inst_ids fns))` by
    (gvs[listTheory.EVERY_MEM] >>
     metis_tac[sue_supply_extends_members]) >>
  `sue_ids_supply_ok s1 (FLAT (MAP fn_ir_inst_ids fns))
      (FLAT (MAP fn_ir_inst_ids fns1)) s'` by metis_tac[] >>
  `ALL_DISTINCT (fn_ir_inst_ids h ++ FLAT (MAP fn_ir_inst_ids fns))` by
    simp[listTheory.ALL_DISTINCT_APPEND] >>
  `EVERY (\id. MEM id s.irs_used_inst_ids)
      (fn_ir_inst_ids h ++ FLAT (MAP fn_ir_inst_ids fns))` by
    simp[listTheory.EVERY_APPEND] >>
  drule_all sue_ids_supply_ok_append >> simp[]
QED

Theorem sue_expand_context_supply_ids_ok:
  ir_supply_inst_ok s /\
  ALL_DISTINCT (FLAT (MAP fn_ir_inst_ids ctx.ctx_functions)) /\
  EVERY (\id. MEM id s.irs_used_inst_ids)
    (FLAT (MAP fn_ir_inst_ids ctx.ctx_functions)) /\
  sue_expand_context_supply s ctx = (ctx',s') ==>
  sue_ids_supply_ok s (FLAT (MAP fn_ir_inst_ids ctx.ctx_functions))
    (FLAT (MAP fn_ir_inst_ids ctx'.ctx_functions)) s'
Proof
  rpt strip_tac >>
  Cases_on `sue_expand_functions_supply s ctx.ctx_functions` >>
  gvs[sue_expand_context_supply_def] >>
  metis_tac[sue_expand_functions_supply_ids_ok]
QED

Theorem sue_unit_supply_ids_ok:
  ir_supply_inst_ok s /\
  ALL_DISTINCT (unit_ir_inst_ids unit) /\
  EVERY (\id. MEM id s.irs_used_inst_ids) (unit_ir_inst_ids unit) /\
  sue_unit_supply s unit = (unit',s') ==>
  sue_ids_supply_ok s (unit_ir_inst_ids unit)
    (unit_ir_inst_ids unit') s'
Proof
  rpt strip_tac >>
  Cases_on `sue_expand_context_supply s unit.cu_context` >>
  gvs[sue_unit_supply_def, unit_ir_inst_ids_def] >>
  metis_tac[sue_expand_context_supply_ids_ok]
QED


Theorem sue_configured_inst_ids_all_distinct:
  ALL_DISTINCT (unit_ir_inst_ids unit) /\
  sue_configured_with_supply unit = (unit',s') ==>
  ALL_DISTINCT (unit_ir_inst_ids unit')
Proof
  rpt strip_tac >>
  `sue_unit_supply (init_ir_supply unit) unit = (unit',s')` by
    gvs[sue_configured_with_supply_def] >>
  `sue_ids_supply_ok (init_ir_supply unit) (unit_ir_inst_ids unit)
      (unit_ir_inst_ids unit') s'` by
    (irule sue_unit_supply_ids_ok >>
     gvs[init_ir_supply_inst_ok, init_ir_supply_fields,
         listTheory.EVERY_MEM]) >>
  gvs[sue_ids_supply_ok_def]
QED


(* ===== Structural preservation for the configured adapter ===== *)

Definition sue_operand_label_def:
  sue_operand_label op =
    case op of Label l => SOME l | _ => NONE
End

Definition sue_fn_invoke_labels_def:
  sue_fn_invoke_labels fn =
    FLAT (MAP (\bb. MAP FST (get_invoke_targets bb.bb_instructions))
              fn.fn_blocks)
End

Theorem sue_alloc_assign_supply_shape:
  sue_alloc_assign_supply s op = (a,newop,s') ==>
  a.inst_opcode = ASSIGN /\ sue_operand_label newop = NONE
Proof
  Cases_on `fresh_ir_var s` >>
  Cases_on `fresh_inst_id r` >>
  rpt strip_tac >>
  gvs[sue_alloc_assign_supply_def, sue_operand_label_def]
QED

Theorem sue_label_rel_map[local]:
  !ops new_ops.
    LIST_REL (\x y. !l. x = Label l <=> y = Label l) ops new_ops ==>
    MAP sue_operand_label new_ops = MAP sue_operand_label ops
Proof
  Induct >> Cases_on `new_ops` >> simp[] >> rpt strip_tac >>
  rename1 `sue_operand_label new = sue_operand_label old` >>
  Cases_on `old` >> Cases_on `new` >> fs[sue_operand_label_def] >>
  first_x_assum (qspec_then `s` mp_tac) >> simp[]
QED

Theorem sue_expand_ops_supply_operand_labels:
  !dfg inst s ops k assigns new_ops s'.
    ops = DROP k inst.inst_operands /\
    sue_expand_ops_supply dfg inst s ops k = (assigns,new_ops,s') ==>
    MAP sue_operand_label new_ops = MAP sue_operand_label ops
Proof
  rpt strip_tac >> irule sue_label_rel_map >>
  metis_tac[sue_ops_syntax_label_rel]
QED

Theorem sue_expand_ops_supply_assigns_no_invokes:
  !dfg inst s ops k assigns new_ops s'.
    sue_expand_ops_supply dfg inst s ops k = (assigns,new_ops,s') ==>
    get_invoke_targets assigns = []
Proof
  rpt strip_tac >> irule sue_assign_prefix_no_invokes >>
  drule sue_expand_ops_supply_syntax >> simp[]
QED

Theorem sue_expand_inst_supply_invoke_labels:
  sue_expand_inst_supply dfg s inst = (out,s') ==>
  MAP FST (get_invoke_targets out) =
  MAP FST (get_invoke_targets [inst])
Proof
  strip_tac >> drule sue_expand_inst_supply_syntax >> strip_tac >>
  `get_invoke_targets pre = []` by
    (irule sue_assign_prefix_no_invokes >> fs[EVERY_MEM] >> metis_tac[]) >>
  simp[cfg_invoke_labels_append] >>
  irule sue_label_rel_get_invoke_labels >> simp[]
QED

Theorem sue_expand_insts_supply_invoke_labels:
  !dfg s insts out s'.
    sue_expand_insts_supply dfg s insts = (out,s') ==>
    MAP FST (get_invoke_targets out) =
    MAP FST (get_invoke_targets insts)
Proof
  Induct_on `insts`
  >- simp[sue_expand_insts_supply_def, get_invoke_targets_def] >>
  rpt strip_tac >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  rename1 `sue_expand_inst_supply dfg s h = (head_out,s1)` >>
  Cases_on `sue_expand_insts_supply dfg s1 insts` >>
  rename1 `sue_expand_insts_supply dfg s1 insts = (tail_out,s2)` >>
  gvs[sue_expand_insts_supply_def] >>
  `MAP FST (get_invoke_targets head_out) =
   MAP FST (get_invoke_targets [h])` by
    metis_tac[sue_expand_inst_supply_invoke_labels] >>
  `MAP FST (get_invoke_targets tail_out) =
   MAP FST (get_invoke_targets insts)` by metis_tac[] >>
  once_rewrite_tac[cfg_invoke_labels_append] >>
  once_rewrite_tac[cfg_invoke_labels_cons] >> simp[]
QED

Theorem sue_expand_block_supply_invoke_labels:
  sue_expand_block_supply dfg s bb = (bb',s') ==>
  MAP FST (get_invoke_targets bb'.bb_instructions) =
  MAP FST (get_invoke_targets bb.bb_instructions)
Proof
  rpt strip_tac >>
  Cases_on `sue_expand_insts_supply dfg s bb.bb_instructions` >>
  gvs[sue_expand_block_supply_def] >>
  metis_tac[sue_expand_insts_supply_invoke_labels]
QED

Theorem sue_expand_blocks_supply_invoke_labels:
  !dfg s bbs bbs' s'.
    sue_expand_blocks_supply dfg s bbs = (bbs',s') ==>
    MAP (\bb. MAP FST (get_invoke_targets bb.bb_instructions)) bbs' =
    MAP (\bb. MAP FST (get_invoke_targets bb.bb_instructions)) bbs
Proof
  Induct_on `bbs`
  >- simp[sue_expand_blocks_supply_def] >>
  rpt strip_tac >>
  Cases_on `sue_expand_block_supply dfg s h` >>
  rename1 `sue_expand_block_supply dfg s h = (bb1,s1)` >>
  Cases_on `sue_expand_blocks_supply dfg s1 bbs` >>
  rename1 `sue_expand_blocks_supply dfg s1 bbs = (bbs1,s2)` >>
  gvs[sue_expand_blocks_supply_def] >>
  `MAP FST (get_invoke_targets bb1.bb_instructions) =
   MAP FST (get_invoke_targets h.bb_instructions)` by
    metis_tac[sue_expand_block_supply_invoke_labels] >>
  `MAP (\bb. MAP FST (get_invoke_targets bb.bb_instructions)) bbs1 =
   MAP (\bb. MAP FST (get_invoke_targets bb.bb_instructions)) bbs` by
    metis_tac[] >>
  simp[]
QED

Theorem sue_invoke_labels_flat[local]:
  !iss. MAP FST (get_invoke_targets (FLAT iss)) =
        FLAT (MAP (\is. MAP FST (get_invoke_targets is)) iss)
Proof
  Induct >> simp[cfg_invoke_labels_append, get_invoke_targets_def]
QED

Theorem sue_invoke_labels_singletons[local]:
  MAP FST (get_invoke_targets insts) =
  FLAT (MAP (\i. MAP FST (get_invoke_targets [i])) insts)
Proof
  Induct_on `insts` >- simp[get_invoke_targets_def] >>
  simp[SimpLHS, Once cfg_invoke_labels_cons] >> simp[]
QED

Theorem sue_fn_invoke_labels_insts[local]:
  sue_fn_invoke_labels fn = MAP FST (get_invoke_targets (fn_insts fn))
Proof
  simp[sue_fn_invoke_labels_def, fn_insts_def, fn_insts_blocks_flat,
       sue_invoke_labels_flat, MAP_MAP_o, combinTheory.o_DEF]
QED

Theorem sue_join_prefix_invoke_labels[local]:
  EVERY (\a. a.inst_opcode = ASSIGN) pre /\
  (j.inst_opcode <> PHI ==>
   LIST_REL (\x y. !l. x = Label l <=> y = Label l) j.inst_operands ops) ==>
  MAP FST (get_invoke_targets (pre ++ [j with inst_operands := ops])) =
  MAP FST (get_invoke_targets [j])
Proof
  strip_tac >> drule sue_assign_prefix_no_invokes >>
  simp[cfg_invoke_labels_append] >> strip_tac >>
  Cases_on `j.inst_opcode = PHI` >- simp[get_invoke_targets_def] >>
  irule sue_label_rel_get_invoke_labels >> simp[]
QED

Theorem sue_join_invoke_labels_origin[local]:
  sue_join_fold fn s = (g,edits,s') /\ MEM i (fn_insts fn) ==>
  ?j. MEM j (fn_insts fn) /\
      MAP FST (get_invoke_targets (sue_join_segment edits i)) =
      MAP FST (get_invoke_targets [j])
Proof
  strip_tac >> drule_all sue_join_fold_segment_origin >> strip_tac >>
  qexists `j` >> simp[] >> irule sue_join_prefix_invoke_labels >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem sue_join_invoke_labels_exact[local]:
  fn_inst_ids_distinct fn /\ sue_join_fold fn s = (g,edits,s') ==>
  MAP FST (get_invoke_targets (FLAT (MAP (sue_join_segment edits) (fn_insts fn)))) =
  MAP FST (get_invoke_targets (fn_insts fn))
Proof
  strip_tac >>
  simp[SimpLHS, sue_invoke_labels_flat, MAP_MAP_o, combinTheory.o_DEF] >>
  simp[SimpRHS, Once sue_invoke_labels_singletons] >>
  AP_TERM_TAC >> irule MAP_CONG >> simp[] >> rpt strip_tac >>
  drule_all sue_join_fold_segment_source >> strip_tac >>
  simp[] >> irule sue_join_prefix_invoke_labels >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem sue_expand_function_supply_nonphi_invokes[local]:
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
  sue_expand_function_supply s fn = (fn',s') ==>
  sue_fn_invoke_labels fn' = sue_fn_invoke_labels fn
Proof
  strip_tac >>
  Cases_on `sue_expand_blocks_supply (dfg_build_function fn) s fn.fn_blocks` >>
  gvs[sue_expand_function_supply_def, sue_fn_invoke_labels_def] >>
  drule sue_expand_blocks_supply_invoke_labels >> simp[]
QED

Theorem sue_invoke_labels_flat_mem[local]:
  MEM l (MAP FST (get_invoke_targets (FLAT (MAP f xs)))) <=>
  ?x. MEM x xs /\ MEM l (MAP FST (get_invoke_targets (f x)))
Proof
  pure_once_rewrite_tac[sue_invoke_labels_flat] >>
  simp[MAP_MAP_o, combinTheory.o_DEF, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  metis_tac[]
QED

Theorem sue_invoke_labels_singletons_mem[local]:
  MEM l (MAP FST (get_invoke_targets xs)) <=>
  ?x. MEM x xs /\ MEM l (MAP FST (get_invoke_targets [x]))
Proof
  qspec_then `xs` SUBST1_TAC (GEN_ALL sue_invoke_labels_singletons) >>
  simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac[]
QED

Theorem sue_expand_function_supply_invoke_labels_subset:
  sue_expand_function_supply s fn = (fn',s') /\
  MEM l (sue_fn_invoke_labels fn') ==>
  MEM l (sue_fn_invoke_labels fn)
Proof
  strip_tac >> Cases_on `EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn)`
  >- (drule_all sue_expand_function_supply_nonphi_invokes >> metis_tac[]) >>
  Cases_on `sue_join_fold fn s` >> PairCases_on `r` >>
  drule_all sue_expand_function_supply_join >> disch_then SUBST_ALL_TAC >>
  qpat_x_assum `(_,_) = (_,_)` (strip_assume_tac o REWRITE_RULE[pairTheory.PAIR_EQ]) >>
  qpat_x_assum `_ = fn'` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `MEM l _` mp_tac >>
  pure_rewrite_tac[sue_fn_invoke_labels_insts, sue_join_project_fn_insts] >>
  pure_once_rewrite_tac[sue_invoke_labels_flat_mem] >>
  strip_tac >> drule_all sue_join_invoke_labels_origin >> strip_tac >>
  pure_once_rewrite_tac[sue_invoke_labels_singletons_mem] >> metis_tac[]
QED

Theorem sue_expand_function_supply_structural:
  sue_expand_function_supply s fn = (fn',s') ==>
  fn_identity_metadata_eq fn' fn /\
  fn_static_input_eq fn' fn /\
  fn_static_layout_eq fn' fn /\
  fn_fmp_convention_eq fn' fn /\
  (fn_inst_ids_distinct fn ==> sue_fn_invoke_labels fn' = sue_fn_invoke_labels fn)
Proof
  strip_tac >> Cases_on `EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn)`
  >- (drule_all sue_expand_function_supply_nonphi_invokes >> strip_tac >>
      Cases_on `sue_expand_blocks_supply (dfg_build_function fn) s fn.fn_blocks` >>
      gvs[sue_expand_function_supply_def, fn_identity_metadata_eq_def,
          fn_static_input_eq_def, fn_static_layout_eq_def, fn_fmp_convention_eq_def]) >>
  Cases_on `sue_join_fold fn s` >> PairCases_on `r` >>
  drule_all sue_expand_function_supply_join >> strip_tac >>
  gvs[fn_identity_metadata_eq_def, fn_static_input_eq_def,
      fn_static_layout_eq_def, fn_fmp_convention_eq_def,
      sue_fn_invoke_labels_insts, sue_join_project_fn_insts] >>
  strip_tac >> drule_all sue_join_invoke_labels_exact >> simp[]
QED

Theorem sue_expand_functions_supply_structural:
  !s fns fns' s'.
    sue_expand_functions_supply s fns = (fns',s') ==>
    LIST_REL
      (\fn' fn.
         fn_identity_metadata_eq fn' fn /\
         fn_static_input_eq fn' fn /\
         fn_static_layout_eq fn' fn /\
         fn_fmp_convention_eq fn' fn) fns' fns /\
    (EVERY fn_inst_ids_distinct fns ==>
     MAP sue_fn_invoke_labels fns' = MAP sue_fn_invoke_labels fns)
Proof
  Induct_on `fns`
  >- simp[sue_expand_functions_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `sue_expand_function_supply s h` >>
  rename1 `sue_expand_function_supply s h = (fn1,s1)` >>
  Cases_on `sue_expand_functions_supply s1 fns` >>
  gvs[sue_expand_functions_supply_def] >>
  first_x_assum drule >> strip_tac >>
  drule sue_expand_function_supply_structural >> strip_tac >>
  simp[] >> strip_tac >> simp[]
QED

Theorem sue_configured_structural:
  sue_configured_with_supply unit = (unit',s') ==>
  LIST_REL
    (\fn' fn.
       fn_identity_metadata_eq fn' fn /\
       fn_static_input_eq fn' fn /\
       fn_static_layout_eq fn' fn /\
       fn_fmp_convention_eq fn' fn)
    unit'.cu_context.ctx_functions unit.cu_context.ctx_functions /\
  (EVERY fn_inst_ids_distinct unit.cu_context.ctx_functions ==>
   MAP sue_fn_invoke_labels unit'.cu_context.ctx_functions =
   MAP sue_fn_invoke_labels unit.cu_context.ctx_functions)
Proof
  rpt strip_tac >>
  Cases_on `sue_expand_functions_supply (init_ir_supply unit)
              unit.cu_context.ctx_functions` >>
  gvs[sue_configured_with_supply_def, sue_unit_supply_def,
      sue_expand_context_supply_def] >>
  metis_tac[sue_expand_functions_supply_structural]
QED


(* Raw FMP opcode preservation for the supply-aware implementation. *)
Theorem sue_expand_ops_supply_assign_opcodes[local]:
  !dfg inst s ops k assigns new_ops s'.
    sue_expand_ops_supply dfg inst s ops k = (assigns,new_ops,s') ==>
    EVERY (\a. a.inst_opcode = ASSIGN) assigns
Proof
  rpt strip_tac >> drule sue_expand_ops_supply_syntax >> simp[]
QED

Theorem sue_expand_inst_supply_no_raw[local]:
  ~is_raw_fmp_opcode inst.inst_opcode /\
  sue_expand_inst_supply dfg s inst = (out,s') ==>
  EVERY (\i. ~is_raw_fmp_opcode i.inst_opcode) out
Proof
  rpt strip_tac >> drule sue_expand_inst_supply_syntax >> strip_tac >>
  simp[EVERY_MEM] >>
  qpat_x_assum `EVERY _ pre` mp_tac >> simp[EVERY_MEM] >>
  rpt strip_tac >> res_tac >> gvs[is_raw_fmp_opcode_def]
QED

Theorem sue_expand_insts_supply_no_raw[local]:
  !dfg s insts out s'.
    EVERY (\i. ~is_raw_fmp_opcode i.inst_opcode) insts /\
    sue_expand_insts_supply dfg s insts = (out,s') ==>
    EVERY (\i. ~is_raw_fmp_opcode i.inst_opcode) out
Proof
  Induct_on `insts`
  >- simp[sue_expand_insts_supply_def] >>
  rpt strip_tac >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  rename1 `sue_expand_inst_supply dfg s h = (head_out,s1)` >>
  Cases_on `sue_expand_insts_supply dfg s1 insts` >>
  rename1 `sue_expand_insts_supply dfg s1 insts = (tail_out,s2)` >>
  gvs[sue_expand_insts_supply_def, listTheory.EVERY_APPEND] >>
  metis_tac[sue_expand_inst_supply_no_raw]
QED

Theorem sue_expand_block_supply_no_raw[local]:
  EVERY (\i. ~is_raw_fmp_opcode i.inst_opcode) bb.bb_instructions /\
  sue_expand_block_supply dfg s bb = (bb',s') ==>
  EVERY (\i. ~is_raw_fmp_opcode i.inst_opcode) bb'.bb_instructions
Proof
  rpt strip_tac >>
  Cases_on `sue_expand_insts_supply dfg s bb.bb_instructions` >>
  gvs[sue_expand_block_supply_def] >>
  metis_tac[sue_expand_insts_supply_no_raw]
QED

Theorem sue_expand_blocks_supply_no_raw[local]:
  !dfg s bbs bbs' s'.
    EVERY (\bb. EVERY (\i. ~is_raw_fmp_opcode i.inst_opcode)
                      bb.bb_instructions) bbs /\
    sue_expand_blocks_supply dfg s bbs = (bbs',s') ==>
    EVERY (\bb. EVERY (\i. ~is_raw_fmp_opcode i.inst_opcode)
                      bb.bb_instructions) bbs'
Proof
  Induct_on `bbs`
  >- simp[sue_expand_blocks_supply_def] >>
  rpt strip_tac >>
  Cases_on `sue_expand_block_supply dfg s h` >>
  rename1 `sue_expand_block_supply dfg s h = (bb1,s1)` >>
  Cases_on `sue_expand_blocks_supply dfg s1 bbs` >>
  rename1 `sue_expand_blocks_supply dfg s1 bbs = (bbs1,s2)` >>
  gvs[sue_expand_blocks_supply_def] >>
  metis_tac[sue_expand_block_supply_no_raw]
QED

Theorem sue_blocks_no_raw_iff[local]:
  EVERY (\bb. EVERY (\i. ~is_raw_fmp_opcode i.inst_opcode)
                    bb.bb_instructions) bbs <=>
  !inst. MEM inst (fn_insts_blocks bbs) ==>
         ~is_raw_fmp_opcode inst.inst_opcode
Proof
  Induct_on `bbs` >>
  simp[fn_insts_blocks_def, listTheory.EVERY_MEM,
       listTheory.MEM_APPEND, DISJ_IMP_THM, FORALL_AND_THM]
QED

Theorem sue_expand_function_supply_no_raw_fmp_ops:
  no_raw_fmp_ops fn ==>
  no_raw_fmp_ops (FST (sue_expand_function_supply s fn))
Proof
  strip_tac >> Cases_on `EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn)`
  >- (Cases_on `sue_expand_blocks_supply (dfg_build_function fn) s fn.fn_blocks` >>
      fs[no_raw_fmp_ops_def, fn_insts_def, GSYM sue_blocks_no_raw_iff] >>
      simp[sue_expand_function_supply_def, no_raw_fmp_ops_def, fn_insts_def,
           GSYM sue_blocks_no_raw_iff] >>
      drule_all sue_expand_blocks_supply_no_raw >> simp[]) >>
  Cases_on `sue_join_fold fn s` >> PairCases_on `r` >>
  drule_all sue_expand_function_supply_join >> strip_tac >>
  gvs[no_raw_fmp_ops_def, sue_join_project_fn_insts, MEM_FLAT, MEM_MAP,
      PULL_EXISTS] >>
  rpt strip_tac >> drule_all sue_join_fold_segment_origin >> strip_tac >>
  gvs[MEM_APPEND]
  >- (fs[EVERY_MEM] >> first_x_assum drule >>
      rpt strip_tac >> gvs[is_raw_fmp_opcode_def]) >>
  metis_tac[]
QED

(* ===== The traversal ignores irs_used_inst_ids =====
   Fresh instruction ids come from irs_next_inst alone, so running from a
   supply with a different used-id list gives the same output and a final
   supply that differs only in that list. *)

Theorem sue_alloc_assign_supply_used_inst_ids:
  sue_alloc_assign_supply s op = (a,newop,s') ==>
  sue_alloc_assign_supply (s with irs_used_inst_ids := ids) op =
    (a,newop,s' with irs_used_inst_ids := s.irs_next_inst :: ids)
Proof
  simp[sue_alloc_assign_supply_def, fresh_ir_var_def, fresh_inst_id_def] >>
  Cases_on `seek_fresh_name "formal_var_" s.irs_used_vars s.irs_next_var
              (LENGTH s.irs_used_vars)` >>
  simp[] >> strip_tac >> gvs[]
QED

Theorem sue_expand_ops_supply_used_inst_ids:
  !ops op_idx s ids assigns new_ops s'.
    sue_expand_ops_supply dfg inst s ops op_idx = (assigns,new_ops,s') ==>
    ?ids'.
      sue_expand_ops_supply dfg inst (s with irs_used_inst_ids := ids) ops
        op_idx = (assigns,new_ops,s' with irs_used_inst_ids := ids')
Proof
  Induct >> rpt gen_tac
  >- (simp[sue_expand_ops_supply_def] >> strip_tac >> gvs[] >> metis_tac[]) >>
  simp[Once sue_expand_ops_supply_def] >>
  Cases_on `sue_needs_assign dfg inst op_idx` >> simp[]
  >- (Cases_on `sue_alloc_assign_supply s h` >> PairCases_on `r` >>
      rename1 `sue_alloc_assign_supply s h = (copy,newop,s1)` >>
      Cases_on `sue_expand_ops_supply dfg inst s1 ops (op_idx + 1)` >>
      PairCases_on `r` >> simp[] >> strip_tac >> gvs[] >>
      drule sue_alloc_assign_supply_used_inst_ids >>
      disch_then (qspec_then `ids` assume_tac) >>
      first_x_assum (drule_then
        (qspec_then `s.irs_next_inst :: ids` strip_assume_tac)) >>
      qexists_tac `ids'` >> simp[Once sue_expand_ops_supply_def]) >>
  Cases_on `sue_expand_ops_supply dfg inst s ops (op_idx + 1)` >>
  PairCases_on `r` >> simp[] >> strip_tac >> gvs[] >>
  first_x_assum (drule_then (qspec_then `ids` strip_assume_tac)) >>
  qexists_tac `ids'` >> simp[Once sue_expand_ops_supply_def]
QED

Theorem sue_expand_inst_supply_used_inst_ids:
  sue_expand_inst_supply dfg s inst = (out,s') ==>
  ?ids'.
    sue_expand_inst_supply dfg (s with irs_used_inst_ids := ids) inst =
      (out,s' with irs_used_inst_ids := ids')
Proof
  Cases_on `sue_should_skip inst.inst_opcode` >>
  simp[sue_expand_inst_supply_def]
  >- (strip_tac >> gvs[] >> qexists_tac `ids` >> simp[]) >>
  qabbrev_tac `stored = python_stack_operands inst.inst_opcode inst.inst_operands` >>
  Cases_on `sue_expand_ops_supply dfg (inst with inst_operands := stored) s stored 0` >>
  PairCases_on `r` >>
  drule sue_expand_ops_supply_used_inst_ids >>
  disch_then (qspec_then `ids` strip_assume_tac) >>
  simp[] >> strip_tac >> gvs[] >>
  qexists_tac `ids'` >> simp[]
QED

Theorem sue_expand_insts_supply_used_inst_ids:
  !insts s ids out s'.
    sue_expand_insts_supply dfg s insts = (out,s') ==>
    ?ids'.
      sue_expand_insts_supply dfg (s with irs_used_inst_ids := ids) insts =
        (out,s' with irs_used_inst_ids := ids')
Proof
  Induct >> rpt gen_tac
  >- (simp[sue_expand_insts_supply_def] >> strip_tac >> gvs[] >>
      qexists_tac `ids` >> simp[]) >>
  simp[sue_expand_insts_supply_def] >>
  Cases_on `sue_expand_inst_supply dfg s h` >>
  rename1 `sue_expand_inst_supply dfg s h = (out1,s1)` >>
  Cases_on `sue_expand_insts_supply dfg s1 insts` >>
  rename1 `sue_expand_insts_supply dfg s1 insts = (outs,s2)` >>
  simp[] >> strip_tac >> gvs[] >>
  drule sue_expand_inst_supply_used_inst_ids >>
  disch_then (qspec_then `ids` strip_assume_tac) >>
  first_x_assum (drule_then (qspec_then `ids'` strip_assume_tac)) >>
  simp[] >> qexists_tac `ids''` >> simp[]
QED

Theorem sue_expand_block_supply_used_inst_ids:
  sue_expand_block_supply dfg s bb = (bb',s') ==>
  ?ids'.
    sue_expand_block_supply dfg (s with irs_used_inst_ids := ids) bb =
      (bb',s' with irs_used_inst_ids := ids')
Proof
  simp[sue_expand_block_supply_def] >>
  Cases_on `sue_expand_insts_supply dfg s bb.bb_instructions` >>
  drule sue_expand_insts_supply_used_inst_ids >>
  disch_then (qspec_then `ids` strip_assume_tac) >>
  simp[] >> strip_tac >> gvs[] >>
  qexists_tac `ids'` >> simp[]
QED

Theorem sue_expand_blocks_supply_used_inst_ids:
  !bbs s ids bbs' s'.
    sue_expand_blocks_supply dfg s bbs = (bbs',s') ==>
    ?ids'.
      sue_expand_blocks_supply dfg (s with irs_used_inst_ids := ids) bbs =
        (bbs',s' with irs_used_inst_ids := ids')
Proof
  Induct >> rpt gen_tac
  >- (simp[sue_expand_blocks_supply_def] >> strip_tac >> gvs[] >>
      qexists_tac `ids` >> simp[]) >>
  simp[sue_expand_blocks_supply_def] >>
  Cases_on `sue_expand_block_supply dfg s h` >>
  rename1 `sue_expand_block_supply dfg s h = (bb1,s1)` >>
  Cases_on `sue_expand_blocks_supply dfg s1 bbs` >>
  rename1 `sue_expand_blocks_supply dfg s1 bbs = (bbs1,s2)` >>
  simp[] >> strip_tac >> gvs[] >>
  drule sue_expand_block_supply_used_inst_ids >>
  disch_then (qspec_then `ids` strip_assume_tac) >>
  first_x_assum (drule_then (qspec_then `ids'` strip_assume_tac)) >>
  simp[] >> qexists_tac `ids''` >> simp[]
QED

(* Positional syntax provenance: every changed operand has a corresponding
   copy in the prefix, and no label operand is ever copied. *)
Theorem sue_alloc_assign_supply_copy:
  sue_alloc_assign_supply s op = (a,newop,s') ==>
  ?v. a.inst_opcode = ASSIGN /\ a.inst_operands = [op] /\
      a.inst_outputs = [v] /\ newop = Var v
Proof
  strip_tac >> drule sue_alloc_assign_supply_payload >> simp[]
QED

Theorem sue_expand_ops_supply_provenance:
  !dfg inst s ops k assigns new_ops s'.
    ops = DROP k inst.inst_operands /\
    sue_expand_ops_supply dfg inst s ops k = (assigns,new_ops,s') ==>
    LIST_REL (\op newop. newop = op \/
      ?a v. MEM a assigns /\ a.inst_opcode = ASSIGN /\
            a.inst_operands = [op] /\ a.inst_outputs = [v] /\
            newop = Var v /\
            ((?w. op = Var w) \/ (?w. op = Lit w))) ops new_ops
Proof
  rpt strip_tac >> drule sue_expand_ops_supply_syntax >> simp[]
QED

Theorem sue_expand_ops_supply_length:
  sue_expand_ops_supply dfg inst s ops k = (assigns,new_ops,s') ==>
  LENGTH new_ops = LENGTH ops
Proof
  strip_tac >> drule sue_expand_ops_supply_syntax >> simp[]
QED

Theorem sue_expand_ops_supply_copies:
  !dfg inst s ops k assigns new_ops s'.
    ops = DROP k inst.inst_operands /\
    sue_expand_ops_supply dfg inst s ops k = (assigns,new_ops,s') ==>
    EVERY (\a. ?op v. MEM op ops /\
      ((?w. op = Var w) \/ (?w. op = Lit w)) /\
      a.inst_opcode = ASSIGN /\ a.inst_operands = [op] /\
      a.inst_outputs = [v]) assigns
Proof
  rpt strip_tac >> drule sue_expand_ops_supply_syntax >> simp[]
QED
