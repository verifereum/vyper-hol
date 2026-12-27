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

Theorem rta_walk_fold_supply[local]:
  P bbs s /\
  (!blocks sp pred bb rev insts sp'.
     P blocks sp /\ lookup_block pred blocks = SOME bb /\
     MEM rev fn.fn_blocks /\ is_simple_revert_block rev /\
     rta_transform_insts_supply rev.bb_label sp bb.bb_instructions = (insts,sp') ==>
     P (if insts = bb.bb_instructions then blocks
        else replace_block pred (bb with bb_instructions := insts) blocks) sp') ==>
  P (FST (rta_transform_blocks_supply fn s bbs))
    (SND (rta_transform_blocks_supply fn s bbs))
Proof
  strip_tac >> Cases_on `FILTER is_simple_revert_block fn.fn_blocks` >>
  simp[rta_transform_blocks_supply_def, Excl "FOLDL"] >>
  irule (BETA_RULE (Q.ISPEC `(\a. P (FST a) (SND a)) : basic_block list # ir_supply -> bool`
    rta_fold_invariant)) >>
  asm_simp_tac bool_ss [FST, SND] >>
  rpt gen_tac >> strip_tac >> PairCases_on `a` >>
  `MEM x fn.fn_blocks /\ is_simple_revert_block x` by
    (qpat_assum `FILTER _ _ = h::t` (mp_tac o AP_TERM ``MEM (x:basic_block)``) >>
     asm_simp_tac bool_ss [MEM_FILTER]) >>
  fs[UNCURRY] >>
  irule (BETA_RULE (Q.ISPEC `(\a. P (FST a) (SND a)) : basic_block list # ir_supply -> bool`
    rta_fold_invariant)) >> simp[] >>
  rpt strip_tac >> PairCases_on `a` >> gvs[] >>
  BasicProvers.TOP_CASE_TAC >> gvs[] >>
  IF_CASES_TAC >> gvs[] >> metis_tac[PAIR]
QED

Overload rta_walk_block_origin[local] =
  ``\fn b.
    ?source. MEM source fn.fn_blocks /\ source.bb_label = b.bb_label /\
      (b.bb_instructions = source.bb_instructions \/
       ?prefix i tail rev s t.
         source.bb_instructions = prefix ++ [i] /\ b.bb_instructions = prefix ++ tail /\
         MEM rev fn.fn_blocks /\ is_simple_revert_block rev /\
         rta_transform_inst_supply rev.bb_label s i = (tail,t) /\ tail <> [i])``

Overload rta_walk_block_origin_from[local] =
  ``\used fn b.
    ?source. MEM source fn.fn_blocks /\ source.bb_label = b.bb_label /\
      (b.bb_instructions = source.bb_instructions \/
       ?prefix i tail rev s t.
         source.bb_instructions = prefix ++ [i] /\ b.bb_instructions = prefix ++ tail /\
         MEM rev fn.fn_blocks /\ is_simple_revert_block rev /\
         rta_transform_inst_supply rev.bb_label s i = (tail,t) /\ tail <> [i] /\
         (!v. MEM v used ==> MEM v s.irs_used_vars))``;

Theorem rta_walk_function_block_fresh_origin:
  MEM b (FST (rta_transform_function_supply s fn)).fn_blocks ==>
  rta_walk_block_origin_from s.irs_used_vars fn b
Proof
  qabbrev_tac `P = \blocks sp.
    (!v. MEM v s.irs_used_vars ==> MEM v sp.irs_used_vars) /\
    EVERY (rta_walk_block_origin_from s.irs_used_vars fn) blocks` >>
  `P (FST (rta_transform_blocks_supply fn s fn.fn_blocks))
     (SND (rta_transform_blocks_supply fn s fn.fn_blocks))` by
    (irule rta_walk_fold_supply >> simp[Abbr `P`, EVERY_MEM] >>
     conj_tac
     >~ [`!b. MEM b fn.fn_blocks ==> rta_walk_block_origin_from s.irs_used_vars fn b`]
     >- (rpt strip_tac >> rename1 `MEM src fn.fn_blocks` >> qexists `src` >> simp[]) >>
     rpt gen_tac >> strip_tac >>
     `MEM bb blocks /\ bb.bb_label = pred` by metis_tac[lookup_block_MEM, lookup_block_label] >>
     drule rta_transform_insts_supply_fresh >> strip_tac >>
     conj_tac >- metis_tac[rta_fresh_ext_def] >>
     IF_CASES_TAC >- simp[] >>
     drule_all_then strip_assume_tac rta_walk_changed_insts >>
     qpat_assum `!e. MEM e blocks ==> _`
       (qspec_then `bb` (fn th =>
          qpat_assum `MEM bb blocks` (strip_assume_tac o BETA_RULE o MATCH_MP th)))
     >- (simp[replace_block_def, MEM_MAP, PULL_EXISTS] >>
         rpt gen_tac >> strip_tac >> IF_CASES_TAC >> simp[] >-
           (qexists `source` >> simp[] >> disj2_tac >>
            qexistsl [`prefix`, `i`, `tail`, `rev`, `sp`, `sp'`] >> metis_tac[]) >>
         metis_tac[]) >>
     qpat_x_assum `rta_transform_inst_supply rev.bb_label sp i = (tail,sp')` (K ALL_TAC) >>
     drule_all_then strip_assume_tac rta_walk_rewrite >>
     `prefix ++ [i] = prefix' ++ tail'` by metis_tac[] >>
     qpat_x_assum `prefix ++ [i] = prefix' ++ tail'`
       (mp_tac o AP_TERM ``\xs:instruction list. (LAST xs).inst_opcode``) >>
     gvs[LAST_APPEND, mk_jmp_inst_def]) >>
  Cases_on `rta_transform_blocks_supply fn s fn.fn_blocks` >>
  fs[rta_transform_function_supply_def, Abbr `P`, EVERY_MEM]
QED

Theorem rta_walk_function_block_fresh_id_origin:
  ir_supply_inst_ok supply /\ ir_supply_covers_fn supply fn /\
  MEM b (FST (rta_transform_function_supply supply fn)).fn_blocks ==>
  ?source. MEM source fn.fn_blocks /\ source.bb_label = b.bb_label /\
    (b.bb_instructions = source.bb_instructions \/
     ?prefix i tail. source.bb_instructions = prefix ++ [i] /\
       b.bb_instructions = prefix ++ tail /\
       (!j. MEM j tail /\ j.inst_opcode <> JMP ==>
         ~MEM j.inst_id (fn_ir_inst_ids fn)))
Proof
  strip_tac >>
  qabbrev_tac `Q = \b. ?source. MEM source fn.fn_blocks /\ source.bb_label = b.bb_label /\
    (b.bb_instructions = source.bb_instructions \/
     ?prefix i tail. source.bb_instructions = prefix ++ [i] /\
       b.bb_instructions = prefix ++ tail /\ tail <> [] /\ (LAST tail).inst_opcode = JMP /\
       (!j. MEM j tail /\ j.inst_opcode <> JMP ==> ~MEM j.inst_id (fn_ir_inst_ids fn)))` >>
  qabbrev_tac `P = \blocks sp. ir_supply_inst_ok sp /\
    (!id. MEM id (fn_ir_inst_ids fn) ==> MEM id sp.irs_used_inst_ids) /\ EVERY Q blocks` >>
  `P (FST (rta_transform_blocks_supply fn supply fn.fn_blocks))
     (SND (rta_transform_blocks_supply fn supply fn.fn_blocks))` by
    (irule rta_walk_fold_supply >> conj_tac
     >- (rpt gen_tac >> strip_tac >>
         `ir_supply_inst_ok sp' /\ (!id. MEM id (fn_ir_inst_ids fn) ==> MEM id sp'.irs_used_inst_ids)` by
           (drule rta_transform_insts_supply_fresh >> fs[Abbr`P`, rta_fresh_ext_def] >> metis_tac[]) >>
         Cases_on `insts = bb.bb_instructions` >- fs[Abbr`P`] >>
         drule_all rta_walk_changed_insts >> strip_tac >>
         `MEM bb blocks` by metis_tac[lookup_block_MEM] >>
         `Q bb` by (fs[Abbr`P`, EVERY_MEM] >> metis_tac[]) >>
         `!j. MEM j tail /\ j.inst_opcode <> JMP ==> ~MEM j.inst_id (fn_ir_inst_ids fn)` by
           (drule_all rta_walk_rewrite >> strip_tac >>
            fs[Abbr`P`, mk_iszero_inst_def, mk_assert_inst_def, mk_jmp_inst_def]
            >- (`ir_supply_inst_ok s1 /\ s1.irs_used_inst_ids = sp.irs_used_inst_ids` by
                  metis_tac[fresh_ir_var_inst_ok, fresh_ir_var_contract] >>
                `~MEM iz s1.irs_used_inst_ids /\ ir_supply_inst_ok s2 /\
                   s2.irs_used_inst_ids = iz::s1.irs_used_inst_ids` by metis_tac[fresh_inst_id_contract] >>
                `~MEM aid s2.irs_used_inst_ids` by metis_tac[fresh_inst_id_contract] >>
                rw[] >> fs[] >> metis_tac[MEM]) >>
            `~MEM aid sp.irs_used_inst_ids` by metis_tac[fresh_inst_id_contract] >>
            rw[] >> fs[] >> metis_tac[]) >>
         `Q (bb with bb_instructions := insts)` by
           (qpat_x_assum `Q bb` mp_tac >> simp[Abbr`Q`] >> strip_tac
            >- (qexists_tac `source` >> simp[] >> metis_tac[]) >>
            qpat_x_assum `prefix ++ [i] = prefix' ++ tail'`
              (mp_tac o AP_TERM ``\xs:instruction list. (LAST xs).inst_opcode``) >>
            fs[LAST_APPEND_NOT_NIL]) >>
         fs[Abbr`P`, replace_block_def, EVERY_MEM, MEM_MAP] >>
         rpt strip_tac >> Cases_on `bb'.bb_label = pred` >> gvs[] >> metis_tac[]) >>
     fs[Abbr`P`, Abbr`Q`, venomFnScheduleRunnerTheory.ir_supply_covers_fn_def,
        venomFnScheduleRunnerTheory.list_subset_def, EVERY_MEM] >> metis_tac[]) >>
  Cases_on `rta_transform_blocks_supply fn supply fn.fn_blocks` >>
  fs[rta_transform_function_supply_def, Abbr`P`, Abbr`Q`, EVERY_MEM] >> metis_tac[]
QED

Theorem rta_walk_function_block_origin:
  MEM b (FST (rta_transform_function_supply s fn)).fn_blocks ==>
  rta_walk_block_origin fn b
Proof
  strip_tac >> drule (BETA_RULE rta_walk_function_block_fresh_origin) >> metis_tac[]
QED
