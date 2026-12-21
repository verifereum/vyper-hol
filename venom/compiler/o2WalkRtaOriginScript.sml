Theory o2WalkRtaOrigin
Ancestors
  rtaDefs rtaSupplyProofs venomInst venomWf venomExecProps cfgTransform cfgDefs
  irSupply finite_map list rich_list pair

Theorem rta_walk_rewrite:
  rta_transform_inst_supply drop_label s i = (out,t) /\ out <> [i] ==>
  ?cond pos neg.
    i.inst_opcode = JNZ /\ i.inst_operands = [cond; Label pos; Label neg] /\
    ((pos = drop_label /\
      ?tmp s1 iz s2 aid.
        fresh_ir_var s = (tmp,s1) /\ fresh_inst_id s1 = (iz,s2) /\
        fresh_inst_id s2 = (aid,t) /\
        out = [mk_iszero_inst iz cond tmp; mk_assert_inst aid (Var tmp);
               mk_jmp_inst i.inst_id neg]) \/
     (neg = drop_label /\ ?aid.
        fresh_inst_id s = (aid,t) /\
        out = [mk_assert_inst aid cond; mk_jmp_inst i.inst_id pos]))
Proof
  Cases_on `i.inst_opcode = JNZ` >> simp[rta_transform_inst_supply_def] >>
  Cases_on `?cond pos neg. i.inst_operands = [cond; Label pos; Label neg]`
  >- (gvs[] >> rw[] >> gvs[AllCaseEqs()] >> metis_tac[]) >>
  BasicProvers.EVERY_CASE_TAC >> gvs[]
QED

Theorem rta_walk_changed_insts[local]:
  rta_transform_insts_supply drop_label s insts = (out,t) /\ out <> insts ==>
  ?prefix i tail.
    insts = prefix ++ [i] /\ out = prefix ++ tail /\ i.inst_opcode = JNZ /\
    rta_transform_inst_supply drop_label s i = (tail,t) /\ tail <> [i] /\
    tail <> [] /\ (LAST tail).inst_opcode = JMP
Proof
  qspec_then `insts` strip_assume_tac SNOC_CASES >>
  gvs[rta_transform_insts_supply_def, SNOC_APPEND, REVERSE_APPEND] >>
  Cases_on `rta_transform_inst_supply drop_label s x` >>
  simp[] >> strip_tac >> gvs[] >>
  `q <> [x]` by metis_tac[] >>
  drule_all_then strip_assume_tac rta_walk_rewrite >>
  simp[mk_jmp_inst_def]
QED

val rta_fold_invariant =
  let
    val th = FOLDL_CONG_invariant
    val [pred,step,_,items,initial] = fst (strip_forall (concl th))
  in
    GENL [pred,step,items,initial]
      (SIMP_RULE (srw_ss()) [] (SPECL [pred,step,step,items,initial] th))
  end

Theorem rta_walk_fold[local]:
  P bbs /\
  (!blocks sp pred bb rev insts sp'.
     P blocks /\ lookup_block pred blocks = SOME bb /\
     MEM rev fn.fn_blocks /\ is_simple_revert_block rev /\
     rta_transform_insts_supply rev.bb_label sp bb.bb_instructions = (insts,sp') /\
     insts <> bb.bb_instructions ==>
     P (replace_block pred (bb with bb_instructions := insts) blocks)) ==>
  P (FST (rta_transform_blocks_supply fn s bbs))
Proof
  strip_tac >> Cases_on `FILTER is_simple_revert_block fn.fn_blocks` >>
  simp[rta_transform_blocks_supply_def, Excl "FOLDL"] >>
  irule (BETA_RULE (Q.ISPEC `(\a. P (FST a)) : basic_block list # ir_supply -> bool`
    rta_fold_invariant)) >>
  asm_simp_tac bool_ss [FST] >>
  rpt gen_tac >> strip_tac >> PairCases_on `a` >>
  `MEM x fn.fn_blocks /\ is_simple_revert_block x` by
    (qpat_assum `FILTER _ _ = h::t` (mp_tac o AP_TERM ``MEM (x:basic_block)``) >>
     asm_simp_tac bool_ss [MEM_FILTER]) >>
  fs[UNCURRY] >>
  irule (BETA_RULE (Q.ISPEC `(\a. P (FST a)) : basic_block list # ir_supply -> bool`
    rta_fold_invariant)) >> simp[] >>
  rpt strip_tac >> PairCases_on `a` >> gvs[] >>
  BasicProvers.TOP_CASE_TAC >> gvs[] >>
  IF_CASES_TAC >> gvs[] >>
  metis_tac[PAIR]
QED

Overload rta_walk_block_origin[local] =
  ``\fn b.
    ?source. MEM source fn.fn_blocks /\ source.bb_label = b.bb_label /\
      (b.bb_instructions = source.bb_instructions \/
       ?prefix i tail rev s t.
         source.bb_instructions = prefix ++ [i] /\ b.bb_instructions = prefix ++ tail /\
         MEM rev fn.fn_blocks /\ is_simple_revert_block rev /\
         rta_transform_inst_supply rev.bb_label s i = (tail,t) /\ tail <> [i])``

Theorem rta_walk_function_block_origin:
  MEM b (FST (rta_transform_function_supply s fn)).fn_blocks ==>
  rta_walk_block_origin fn b
Proof
  `EVERY (rta_walk_block_origin fn)
     (FST (rta_transform_blocks_supply fn s fn.fn_blocks))` by
    (match_mp_tac (Q.INST [`P` |-> `EVERY (rta_walk_block_origin fn)`] rta_walk_fold) >>
     conj_tac >- (simp[EVERY_MEM] >> metis_tac[]) >>
     rpt gen_tac >> strip_tac >>
     `MEM bb blocks /\ bb.bb_label = pred` by metis_tac[lookup_block_MEM, lookup_block_label] >>
     drule_all_then strip_assume_tac rta_walk_changed_insts >>
     qpat_assum `EVERY _ blocks`
       (mp_tac o Q.SPEC `bb` o ONCE_REWRITE_RULE [EVERY_MEM]) >> simp[] >> strip_tac
     >- (simp[replace_block_def, EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
         rpt gen_tac >> strip_tac >> IF_CASES_TAC >> simp[] >-
           (qexists `source` >> simp[] >> disj2_tac >>
            qexistsl [`prefix`, `i`, `tail`, `rev`, `sp`, `sp'`] >> metis_tac[]) >>
         fs[EVERY_MEM]) >>
     qpat_x_assum `rta_transform_inst_supply rev.bb_label sp i = (tail,sp')` (K ALL_TAC) >>
     drule_all_then strip_assume_tac rta_walk_rewrite >>
     qpat_x_assum `prefix ++ [i] = _ ++ _`
       (mp_tac o AP_TERM ``\xs:instruction list. (LAST xs).inst_opcode``) >>
     gvs[LAST_APPEND, mk_jmp_inst_def]) >>
  Cases_on `rta_transform_blocks_supply fn s fn.fn_blocks` >>
  fs[rta_transform_function_supply_def, EVERY_MEM]
QED
