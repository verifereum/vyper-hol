Theory acMergeCursorProofs
Ancestors
  acMergeCursorDefs acSupplyProofs acChainProofs acBaseProofs assertCombinerDefs venomInst
  irSupplyFreshProps irSupply venomFnScheduleRunner list rich_list alist pred_set arithmetic

(* Prefix reachability records the actual supply, not arbitrary historical
   association-list values. *)
Theorem ac_merge_prefix_bounds:
  !xs cs su0 n mp su.
    ac_merge_prefix_reachable xs cs su0 n mp su ==>
    n <= LENGTH xs /\ ir_supply_extends su0 su
Proof
  ho_match_mp_tac ac_merge_prefix_reachable_ind >>
  simp[ir_supply_extends_refl] >> rpt gen_tac >> strip_tac >>
  drule ac_merge_inst_fresh >> strip_tac >>
  metis_tac[ir_supply_extends_trans]
QED

Theorem ac_merge_prefix_completion:
  !xs cs su0 n mp su.
    ac_merge_prefix_reachable xs cs su0 n mp su ==>
    SND (ac_merge_insts cs [] su0 xs) =
    SND (ac_merge_insts cs mp su (DROP n xs))
Proof
  ho_match_mp_tac ac_merge_prefix_reachable_ind >> rpt strip_tac
  >- simp[] >>
  `DROP n xs = EL n xs :: DROP (SUC n) xs` by
    simp[DROP_CONS_EL] >>
  gvs[Once ac_merge_insts_def] >>
  Cases_on `ac_merge_insts cs mp' su' (DROP (SUC n) xs)` >> gvs[]
QED

Theorem ac_merge_prefix_remaining_supply:
  ac_merge_prefix_reachable xs cs su0 n mp su ==>
  ir_supply_extends su (SND (ac_merge_insts cs [] su0 xs))
Proof
  strip_tac >> drule ac_merge_prefix_completion >> strip_tac >>
  Cases_on `ac_merge_insts cs mp su (DROP n xs)` >> gvs[] >>
  drule ac_merge_insts_fresh >> simp[]
QED

Theorem ac_merge_static_initial:
  ir_supply_extends (SND (ac_merge_insts cs [] su0 xs)) su_end ==>
  ac_merge_static xs cs su0 su_end 0 [] su0
Proof
  strip_tac >> simp[ac_merge_static_def, ac_merge_prefix_zero] >>
  irule ir_supply_extends_trans >>
  qexists `SND (ac_merge_insts cs [] su0 xs)` >> simp[] >>
  irule ac_merge_prefix_remaining_supply >>
  qexistsl [`[]`,`0`] >> simp[ac_merge_prefix_zero]
QED

Theorem ac_merge_static_step:
  ir_supply_extends (SND (ac_merge_insts cs [] su0 xs)) su_end /\
  ac_merge_static xs cs su0 su_end n mp su /\ n < LENGTH xs /\
  ac_merge_inst cs mp su (EL n xs) = (mp',out,su') ==>
  ac_merge_static xs cs su0 su_end (SUC n) mp' su' /\
  ir_supply_extends su su'
Proof
  rpt strip_tac
  >- (simp[ac_merge_static_def] >>
      `ac_merge_prefix_reachable xs cs su0 (SUC n) mp' su'` by
        (irule ac_merge_prefix_step >> fs[ac_merge_static_def] >> metis_tac[]) >>
      simp[] >> irule ir_supply_extends_trans >>
      qexists `SND (ac_merge_insts cs [] su0 xs)` >> simp[] >>
      irule ac_merge_prefix_remaining_supply >> metis_tac[]) >>
  drule ac_merge_inst_fresh >> simp[]
QED

Theorem ac_merge_inst_accumulator_step:
  ac_merge_inst cs mp su inst = (mp',out,su') ==>
  mp' = mp \/ (?p. mp' = (inst.inst_id,p)::mp)
Proof
  simp[ac_merge_inst_def] >>
  Cases_on `FIND (\mc. mc.mc_second_id = inst.inst_id) cs` >> simp[]
  >- (strip_tac >> gvs[AllCaseEqs()]) >>
  rename1 `FIND _ _ = SOME mc` >>
  `mc.mc_second_id = inst.inst_id` by (imp_res_tac FIND_P >> fs[]) >>
  Cases_on `ALOOKUP mp mc.mc_first_id` >> simp[] >>
  rpt (pairarg_tac >> gvs[]) >>
  rpt strip_tac >> gvs[AllCaseEqs()]
QED

Theorem ac_merge_prefix_keys:
  !xs cs su0 n mp su.
    ac_merge_prefix_reachable xs cs su0 n mp su ==>
    !k p. MEM (k,p) mp ==> ?a. a < n /\ a < LENGTH xs /\
      (EL a xs).inst_id = k
Proof
  ho_match_mp_tac ac_merge_prefix_reachable_ind >> simp[] >>
  rpt gen_tac >> strip_tac >>
  drule ac_merge_inst_accumulator_step >> strip_tac >> gvs[] >>
  rpt gen_tac >> strip_tac
  >- (first_x_assum drule >> strip_tac >> qexists `a` >> simp[]) >>
  gvs[] >- (qexists `n` >> simp[]) >>
  first_x_assum drule >> strip_tac >> qexists `a` >> simp[]
QED

Theorem ac_merge_prefix_unprocessed:
  ac_merge_prefix_reachable xs cs su0 n mp su /\
  ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\
  n <= b /\ b < LENGTH xs ==>
  ALOOKUP mp (EL b xs).inst_id = NONE
Proof
  rpt strip_tac >>
  Cases_on `ALOOKUP mp (EL b xs).inst_id` >> simp[] >>
  drule ALOOKUP_MEM >> strip_tac >>
  drule_all ac_merge_prefix_keys >> strip_tac >>
  `a = b` by
    (qpat_x_assum `ALL_DISTINCT _`
       (mp_tac o REWRITE_RULE [EL_ALL_DISTINCT_EL_EQ]) >>
     disch_then (qspecl_then [`a`,`b`] mp_tac) >> simp[EL_MAP]) >>
  decide_tac
QED

Theorem ac_merge_static_used_vars:
  ac_merge_static xs cs su0 su_end n mp su /\
  (set su_end.irs_used_vars DIFF set su0.irs_used_vars) SUBSET X ==>
  !v. MEM v su.irs_used_vars ==> MEM v su0.irs_used_vars \/ v IN X
Proof
  simp[ac_merge_static_def, ir_supply_extends_def,
       list_subset_def, EVERY_MEM, SUBSET_DEF] >> metis_tac[]
QED

Theorem ac_merge_inst_accumulator_origin:
  ac_merge_inst cs mp su inst = (mp',out,su') ==>
  !k p. MEM (k,p) mp' ==>
    MEM (k,p) mp \/
    (?mc. MEM mc cs /\ mc.mc_second_id = inst.inst_id /\
          p = ac_merge_resolve mp mc) \/
    (?v. p = Var v /\ MEM v su'.irs_used_vars /\ ~MEM v su.irs_used_vars)
Proof
  simp[ac_merge_inst_def] >>
  Cases_on `FIND (\mc. mc.mc_second_id = inst.inst_id) cs` >> simp[]
  >- (rpt strip_tac >> gvs[AllCaseEqs()]) >>
  rename1 `FIND _ _ = SOME mc` >>
  `MEM mc cs /\ mc.mc_second_id = inst.inst_id` by
    (imp_res_tac FIND_P >> imp_res_tac FIND_MEM >> fs[]) >>
  Cases_on `ALOOKUP mp mc.mc_first_id` >> simp[] >>
  rpt (pairarg_tac >> gvs[]) >>
  rpt strip_tac >> gvs[AllCaseEqs(), ac_merge_resolve_def] >>
  imp_res_tac fresh_ir_var_contract >>
  gvs[fresh_inst_id_def] >> metis_tac[]
QED

Theorem ac_merge_operand_origin_mono:
  ac_merge_operand_origin xs dfg X n p /\ n <= m ==>
  ac_merge_operand_origin xs dfg X m p
Proof
  simp[ac_merge_operand_origin_def] >> metis_tac[LESS_LESS_EQ_TRANS]
QED

Theorem ac_merge_prefix_operand_origin:
  !xs cs su0 n mp su.
    ac_merge_prefix_reachable xs cs su0 n mp su ==>
    !dfg X su_end.
    ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\
    (!mc. MEM mc cs ==> ?i j c.
      i < j /\ j < LENGTH xs /\
      (EL i xs).inst_id = mc.mc_first_id /\
      (EL j xs).inst_id = mc.mc_second_id /\
      (EL i xs).inst_opcode = ASSERT /\
      (EL i xs).inst_operands = [c] /\
      ac_get_iszero_operand dfg {} c = SOME mc.mc_first_pred) /\
    ir_supply_extends su su_end /\
    (set su_end.irs_used_vars DIFF set su0.irs_used_vars) SUBSET X ==>
    !k p. MEM (k,p) mp ==> ac_merge_operand_origin xs dfg X n p
Proof
  ho_match_mp_tac ac_merge_prefix_reachable_strongind >> simp[] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `ir_supply_extends su su'` by metis_tac[ac_merge_inst_fresh] >>
  `ir_supply_extends su su_end` by metis_tac[ir_supply_extends_trans] >>
  `!k p. MEM (k,p) mp ==> ac_merge_operand_origin xs dfg X n p` by
    metis_tac[] >>
  rpt gen_tac >> strip_tac >>
  drule ac_merge_inst_accumulator_origin >>
  disch_then (qspecl_then [`k`,`p`] mp_tac) >> simp[] >> strip_tac
  >- metis_tac[ac_merge_operand_origin_mono, LESS_EQ_SUC_REFL]
  >- (rename1 `MEM mc cs` >>
      first_x_assum drule >> strip_tac >>
      `j = n` by
        (qpat_x_assum `ALL_DISTINCT _`
           (mp_tac o REWRITE_RULE [EL_ALL_DISTINCT_EL_EQ]) >>
         disch_then (qspecl_then [`j`,`n`] mp_tac) >> simp[EL_MAP]) >>
      gvs[ac_merge_resolve_def, AllCaseEqs()]
      >- (simp[ac_merge_operand_origin_def] >> disj2_tac >>
          qexistsl [`i`,`c`] >> simp[]) >>
      drule ALOOKUP_MEM >> strip_tac >>
      metis_tac[ac_merge_operand_origin_mono, LESS_EQ_SUC_REFL]) >>
  `ir_supply_extends su0 su` by metis_tac[ac_merge_prefix_bounds] >>
  fs[ir_supply_extends_def, list_subset_def, EVERY_MEM, SUBSET_DEF] >>
  simp[ac_merge_operand_origin_def] >> metis_tac[]
QED

Theorem ac_merge_pending_operand_origin:
  ac_merge_static xs cs su0 su_end n mp su /\
  ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\
  (!mc. MEM mc cs ==> ?i j c.
    i < j /\ j < LENGTH xs /\
    (EL i xs).inst_id = mc.mc_first_id /\
    (EL j xs).inst_id = mc.mc_second_id /\
    (EL i xs).inst_opcode = ASSERT /\
    (EL i xs).inst_operands = [c] /\
    ac_get_iszero_operand dfg {} c = SOME mc.mc_first_pred) /\
  (set su_end.irs_used_vars DIFF set su0.irs_used_vars) SUBSET X /\
  ac_merge_pending xs cs n mp su = SOME (k,p) ==>
  ac_merge_operand_origin xs dfg X n p
Proof
  simp[ac_merge_static_def, ac_merge_pending_def] >> rpt strip_tac >>
  gvs[AllCaseEqs()] >> rename1 `FIND _ cs = SOME mc` >>
  `MEM mc cs /\ ac_merge_crossing xs n mc` by
    (imp_res_tac FIND_P >> imp_res_tac FIND_MEM >> fs[]) >>
  Cases_on `ALOOKUP mp mc.mc_first_id`
  >- (gvs[ac_merge_resolve_def] >>
      qpat_x_assum `!mc. MEM mc cs ==> _` drule >> strip_tac >>
      fs[ac_merge_crossing_def] >>
      rename1 `a < n` >>
      `i < LENGTH xs /\ a < LENGTH xs` by decide_tac >>
      `i = a` by
        (qpat_x_assum `ALL_DISTINCT _`
           (mp_tac o REWRITE_RULE [EL_ALL_DISTINCT_EL_EQ]) >>
         disch_then (qspecl_then [`i`,`a`] mp_tac) >> simp[EL_MAP]) >>
      simp[ac_merge_operand_origin_def] >> disj2_tac >>
      qexistsl [`i`,`c`] >> simp[] >> decide_tac) >>
  gvs[ac_merge_resolve_def] >>
  drule ALOOKUP_MEM >> strip_tac >>
  drule ac_merge_prefix_operand_origin >>
  disch_then (qspecl_then [`dfg`,`X`,`su_end`] mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem ac_merge_safe_gap_crossing_indices:
  i < n /\ n <= j /\ i' < n /\ n <= j' /\
  (EL i xs).inst_opcode = ASSERT /\ (EL j xs).inst_opcode = ASSERT /\
  (EL i' xs).inst_opcode = ASSERT /\ (EL j' xs).inst_opcode = ASSERT /\
  (!k. i < k /\ k < j ==> ac_is_safe_between (EL k xs)) /\
  (!k. i' < k /\ k < j' ==> ac_is_safe_between (EL k xs)) ==>
  i = i' /\ j = j'
Proof
  strip_tac >>
  `!k. ac_is_safe_between (EL k xs) ==> (EL k xs).inst_opcode <> ASSERT` by
    simp[ac_safe_between_not_assert] >>
  `i = i'` by
    (Cases_on `i < i'`
     >- (`i' < j` by decide_tac >> metis_tac[]) >>
     Cases_on `i' < i`
     >- (`i < j'` by decide_tac >> metis_tac[]) >> decide_tac) >>
  gvs[] >> Cases_on `j < j'`
  >- (`i < j` by decide_tac >> metis_tac[]) >>
  Cases_on `j' < j`
  >- (`i < j'` by decide_tac >> metis_tac[]) >> simp[]
QED

Theorem ac_merge_crossing_unique_conditional:
  ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\
  (!mc. MEM mc cs ==> ?i j c d.
    i < j /\ j < LENGTH xs /\
    (EL i xs).inst_id = mc.mc_first_id /\
    (EL j xs).inst_id = mc.mc_second_id /\
    (EL i xs).inst_opcode = ASSERT /\ (EL i xs).inst_operands = [c] /\
    ac_get_iszero_operand dfg {} c = SOME mc.mc_first_pred /\
    (EL j xs).inst_opcode = ASSERT /\ (EL j xs).inst_operands = [d] /\
    ac_get_iszero_operand dfg {} d = SOME mc.mc_second_pred /\
    (!k. i < k /\ k < j ==> ac_is_safe_between (EL k xs))) ==>
  !n mc mc'. MEM mc cs /\ MEM mc' cs /\
    ac_merge_crossing xs n mc /\ ac_merge_crossing xs n mc' ==> mc = mc'
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `!a b. a < LENGTH xs /\ b < LENGTH xs /\
          (EL a xs).inst_id = (EL b xs).inst_id ==> a = b` by
    metis_tac[LENGTH_MAP, EL_MAP, ALL_DISTINCT_EL_IMP] >>
  qpat_assum `!mc. MEM mc cs ==> _` (qspec_then `mc` mp_tac) >>
  qpat_x_assum `!mc. MEM mc cs ==> _` (qspec_then `mc'` mp_tac) >>
  simp[] >> rpt strip_tac >>
  `?a b. a < n /\ n <= b /\ b < LENGTH xs /\
     (EL a xs).inst_id = mc.mc_first_id /\
     (EL b xs).inst_id = mc.mc_second_id` by metis_tac[ac_merge_crossing_def] >>
  `?a' b'. a' < n /\ n <= b' /\ b' < LENGTH xs /\
     (EL a' xs).inst_id = mc'.mc_first_id /\
     (EL b' xs).inst_id = mc'.mc_second_id` by metis_tac[ac_merge_crossing_def] >>
  `a = i' /\ b = j' /\ a' = i /\ b' = j` by
    (rpt conj_tac >> first_x_assum irule >> simp[] >> decide_tac) >>
  qpat_x_assum `!a b. _ ==> a = b` kall_tac >>
  gvs[] >>
  `a = a' /\ b = b'` by
    metis_tac[ac_merge_safe_gap_crossing_indices] >>
  gvs[] >> Cases_on `mc` >> Cases_on `mc'` >> gvs[]
QED

Theorem ac_merge_endpoint_crossing:
  ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\
  i < j /\ j < LENGTH xs /\ n < LENGTH xs /\
  (EL i xs).inst_id = mc.mc_first_id /\
  (EL j xs).inst_id = mc.mc_second_id ==>
  (((EL n xs).inst_id = mc.mc_second_id ==> ac_merge_crossing xs n mc) /\
   ((EL n xs).inst_id = mc.mc_first_id ==> ac_merge_crossing xs (SUC n) mc))
Proof
  strip_tac >>
  `!a b. a < LENGTH xs /\ b < LENGTH xs /\
          (EL a xs).inst_id = (EL b xs).inst_id ==> a = b` by
    metis_tac[LENGTH_MAP, EL_MAP, ALL_DISTINCT_EL_IMP] >>
  conj_tac >> strip_tac
  >- (`n = j` by (first_x_assum irule >> simp[]) >>
      simp[ac_merge_crossing_def] >> qexistsl [`i`,`j`] >> simp[]) >>
  `n = i` by (first_x_assum irule >> simp[] >> decide_tac) >>
  simp[ac_merge_crossing_def] >> qexistsl [`i`,`j`] >> simp[]
QED

Theorem ac_merge_endpoint_find_conditional:
  ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\
  (!mc. MEM mc cs ==> ?i j c d.
    i < j /\ j < LENGTH xs /\
    (EL i xs).inst_id = mc.mc_first_id /\
    (EL j xs).inst_id = mc.mc_second_id /\
    (EL i xs).inst_opcode = ASSERT /\ (EL i xs).inst_operands = [c] /\
    ac_get_iszero_operand dfg {} c = SOME mc.mc_first_pred /\
    (EL j xs).inst_opcode = ASSERT /\ (EL j xs).inst_operands = [d] /\
    ac_get_iszero_operand dfg {} d = SOME mc.mc_second_pred /\
    (!k. i < k /\ k < j ==> ac_is_safe_between (EL k xs))) ==>
  !n mc. n < LENGTH xs /\ MEM mc cs ==>
    (((EL n xs).inst_id = mc.mc_second_id ==>
       FIND (ac_merge_crossing xs n) cs = SOME mc /\
       FIND (\c. c.mc_second_id = (EL n xs).inst_id) cs = SOME mc) /\
     ((EL n xs).inst_id = mc.mc_first_id ==>
       FIND (ac_merge_crossing xs (SUC n)) cs = SOME mc))
Proof
  strip_tac >>
  `!n mc mc'. MEM mc cs /\ MEM mc' cs /\
     ac_merge_crossing xs n mc /\ ac_merge_crossing xs n mc' ==> mc = mc'` by
    (rpt strip_tac >> irule ac_merge_crossing_unique_conditional >>
     simp[] >> metis_tac[]) >>
  `!n mc. n < LENGTH xs /\ MEM mc cs ==>
    (((EL n xs).inst_id = mc.mc_second_id ==> ac_merge_crossing xs n mc) /\
     ((EL n xs).inst_id = mc.mc_first_id ==> ac_merge_crossing xs (SUC n) mc))` by
    (rpt strip_tac >>
     qpat_x_assum `!mc. MEM mc cs ==> _` drule >> strip_tac >>
     metis_tac[ac_merge_endpoint_crossing]) >>
  qpat_x_assum `!mc. MEM mc cs ==> _` kall_tac >>
  rpt gen_tac >> strip_tac >> conj_tac >> strip_tac
  >- (`ac_merge_crossing xs n mc` by metis_tac[] >>
      `!c. MEM c cs /\ c.mc_second_id = (EL n xs).inst_id ==> c = mc` by
        metis_tac[] >>
      qpat_x_assum `!n mc. _` kall_tac >>
      `!c. MEM c cs /\ ac_merge_crossing xs n c ==> c = mc` by metis_tac[] >>
      qpat_x_assum `!n mc mc'. _` kall_tac >>
      Induct_on `cs` >> simp[FIND_thm] >> rpt strip_tac >> metis_tac[]) >>
  `ac_merge_crossing xs (SUC n) mc` by metis_tac[] >>
  qpat_x_assum `!n mc. _` kall_tac >>
  Induct_on `cs` >> simp[FIND_thm] >> rpt strip_tac >> metis_tac[]
QED

Theorem ac_merge_crossing_interval:
  ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\ i < j /\ j < LENGTH xs /\
  (EL i xs).inst_id = mc.mc_first_id /\
  (EL j xs).inst_id = mc.mc_second_id ==>
  !n. ac_merge_crossing xs n mc <=> i < n /\ n <= j
Proof
  strip_tac >> gen_tac >> eq_tac
  >- (simp[ac_merge_crossing_def] >> rpt strip_tac >>
      `i < LENGTH xs /\ i' < LENGTH xs` by decide_tac >>
      `i = i' /\ j = j'` by
        (qpat_x_assum `ALL_DISTINCT _`
           (mp_tac o REWRITE_RULE [EL_ALL_DISTINCT_EL_EQ]) >>
         simp[EL_MAP] >> metis_tac[]) >> simp[]) >>
  strip_tac >> simp[ac_merge_crossing_def] >>
  qexistsl [`i`,`j`] >> simp[]
QED

Theorem ac_merge_crossing_carry:
  ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\ i < j /\ j < LENGTH xs /\
  (EL i xs).inst_id = mc.mc_first_id /\
  (EL j xs).inst_id = mc.mc_second_id /\
  (!k. i < k /\ k < j ==> ac_is_safe_between (EL k xs)) /\
  (EL n xs).inst_id <> mc.mc_first_id /\
  (EL n xs).inst_id <> mc.mc_second_id ==>
  (ac_merge_crossing xs n mc <=> ac_merge_crossing xs (SUC n) mc) /\
  (ac_merge_crossing xs n mc ==> ac_is_safe_between (EL n xs))
Proof
  strip_tac >>
  `!m. ac_merge_crossing xs m mc <=> i < m /\ m <= j` by
    (gen_tac >> irule ac_merge_crossing_interval >> simp[] >> metis_tac[]) >>
  `n <> i /\ n <> j` by metis_tac[] >>
  simp[]
QED

Theorem ac_merge_carry_find_conditional:
  ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\
  (!mc. MEM mc cs ==> ?i j c d.
    i < j /\ j < LENGTH xs /\
    (EL i xs).inst_id = mc.mc_first_id /\
    (EL j xs).inst_id = mc.mc_second_id /\
    (EL i xs).inst_opcode = ASSERT /\ (EL i xs).inst_operands = [c] /\
    ac_get_iszero_operand dfg {} c = SOME mc.mc_first_pred /\
    (EL j xs).inst_opcode = ASSERT /\ (EL j xs).inst_operands = [d] /\
    ac_get_iszero_operand dfg {} d = SOME mc.mc_second_pred /\
    (!k. i < k /\ k < j ==> ac_is_safe_between (EL k xs))) /\
  (!mc. MEM mc cs ==> mc.mc_first_id <> (EL n xs).inst_id /\
                         mc.mc_second_id <> (EL n xs).inst_id) ==>
  FIND (ac_merge_crossing xs n) cs = FIND (ac_merge_crossing xs (SUC n)) cs /\
  (!mc. FIND (ac_merge_crossing xs n) cs = SOME mc ==>
        ac_is_safe_between (EL n xs))
Proof
  strip_tac >>
  `!mc. MEM mc cs ==>
    (ac_merge_crossing xs n mc <=> ac_merge_crossing xs (SUC n) mc) /\
    (ac_merge_crossing xs n mc ==> ac_is_safe_between (EL n xs))` by
    (rpt strip_tac >>
     qpat_x_assum `!mc. MEM mc cs ==> ?i j c d. _` drule >> strip_tac >>
     qpat_x_assum `!mc. MEM mc cs ==> _` drule >> strip_tac >>
     metis_tac[ac_merge_crossing_carry]) >>
  qpat_x_assum `!mc. MEM mc cs ==> ?i j c d. _` kall_tac >>
  qpat_x_assum `!mc. MEM mc cs ==> mc.mc_first_id <> _ /\ _` kall_tac >>
  conj_tac
  >- (Induct_on `cs` >> simp[FIND_thm] >> rpt strip_tac >>
      Cases_on `ac_merge_crossing xs n h` >> simp[] >> metis_tac[]) >>
  metis_tac[FIND_MEM, FIND_P]
QED

Theorem ac_merge_assert_crossing_conditional:
  ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\
  (!mc. MEM mc cs ==> ?i j c d.
    i < j /\ j < LENGTH xs /\
    (EL i xs).inst_id = mc.mc_first_id /\
    (EL j xs).inst_id = mc.mc_second_id /\
    (EL i xs).inst_opcode = ASSERT /\ (EL i xs).inst_operands = [c] /\
    ac_get_iszero_operand dfg {} c = SOME mc.mc_first_pred /\
    (EL j xs).inst_opcode = ASSERT /\ (EL j xs).inst_operands = [d] /\
    ac_get_iszero_operand dfg {} d = SOME mc.mc_second_pred /\
    (!k. i < k /\ k < j ==> ac_is_safe_between (EL k xs))) ==>
  !n mc. n < LENGTH xs /\ (EL n xs).inst_opcode = ASSERT /\ MEM mc cs ==>
    (ac_merge_crossing xs n mc <=> mc.mc_second_id = (EL n xs).inst_id) /\
    (ac_merge_crossing xs (SUC n) mc <=> mc.mc_first_id = (EL n xs).inst_id)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!mc. MEM mc cs ==> _` drule >> strip_tac >>
  `!m. ac_merge_crossing xs m mc <=> i < m /\ m <= j` by
    (gen_tac >> irule ac_merge_crossing_interval >> simp[] >> metis_tac[]) >>
  `~(i < n /\ n < j)` by
    (strip_tac >> `ac_is_safe_between (EL n xs)` by metis_tac[] >>
     metis_tac[ac_safe_between_not_assert]) >>
  `((EL n xs).inst_id = mc.mc_second_id ==> ac_merge_crossing xs n mc) /\
   ((EL n xs).inst_id = mc.mc_first_id ==> ac_merge_crossing xs (SUC n) mc)` by
    (irule ac_merge_endpoint_crossing >> simp[] >> metis_tac[]) >>
  `!m. i < m /\ m <= j ==> m = j \/ i < m /\ m < j` by decide_tac >>
  conj_tac >> eq_tac >> strip_tac
  >- (`n = j` by (gvs[] >> decide_tac) >> simp[])
  >- metis_tac[]
  >- (`n = i` by (gvs[] >> decide_tac) >> simp[]) >> metis_tac[]
QED

Theorem ac_merge_assert_find_conditional:
  ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\
  (!mc. MEM mc cs ==> ?i j c d.
    i < j /\ j < LENGTH xs /\
    (EL i xs).inst_id = mc.mc_first_id /\
    (EL j xs).inst_id = mc.mc_second_id /\
    (EL i xs).inst_opcode = ASSERT /\ (EL i xs).inst_operands = [c] /\
    ac_get_iszero_operand dfg {} c = SOME mc.mc_first_pred /\
    (EL j xs).inst_opcode = ASSERT /\ (EL j xs).inst_operands = [d] /\
    ac_get_iszero_operand dfg {} d = SOME mc.mc_second_pred /\
    (!k. i < k /\ k < j ==> ac_is_safe_between (EL k xs))) ==>
  !n. n < LENGTH xs /\ (EL n xs).inst_opcode = ASSERT ==>
    FIND (ac_merge_crossing xs n) cs =
      FIND (\mc. mc.mc_second_id = (EL n xs).inst_id) cs /\
    FIND (ac_merge_crossing xs (SUC n)) cs =
      FIND (\mc. mc.mc_first_id = (EL n xs).inst_id) cs
Proof
  strip_tac >> gen_tac >> strip_tac >>
  `!mc. MEM mc cs ==>
    (ac_merge_crossing xs n mc <=> mc.mc_second_id = (EL n xs).inst_id) /\
    (ac_merge_crossing xs (SUC n) mc <=> mc.mc_first_id = (EL n xs).inst_id)` by
    (gen_tac >> disch_tac >> irule ac_merge_assert_crossing_conditional >>
     simp[] >> metis_tac[]) >>
  qpat_x_assum `!mc. MEM mc cs ==> ?i j c d. _` kall_tac >>
  Induct_on `cs` >> simp[FIND_thm] >> rpt strip_tac >>
  `ac_merge_crossing xs n h <=> h.mc_second_id = (EL n xs).inst_id` by metis_tac[] >>
  `ac_merge_crossing xs (SUC n) h <=> h.mc_first_id = (EL n xs).inst_id` by metis_tac[] >>
  simp[] >> metis_tac[]
QED

Theorem ac_merge_inst_emission_pointwise:
  !cs mp su inst mp' out su' dfg X pin pout.
  ac_merge_inst cs mp su inst = (mp',out,su') /\
  (!v. MEM v su'.irs_used_vars /\ ~MEM v su.irs_used_vars ==> v IN X) /\
  (!mc. FIND (\c. c.mc_second_id = inst.inst_id) cs = SOME mc ==>
    inst.inst_opcode = ASSERT /\
    (?c. inst.inst_operands = [c] /\
         ac_get_iszero_operand dfg {} c = SOME mc.mc_second_pred) /\
    pin = SOME (mc.mc_first_id,ac_merge_resolve mp mc)) /\
  (!mc. FIND (\c. c.mc_first_id = inst.inst_id) cs = SOME mc ==>
    inst.inst_opcode = ASSERT /\
    (?c. inst.inst_operands = [c] /\
         ac_get_iszero_operand dfg {} c = SOME mc.mc_first_pred) /\
    pout = SOME (inst.inst_id,ac_merge_resolve mp' mc)) /\
  (FIND (\c. c.mc_second_id = inst.inst_id) cs = NONE /\
   FIND (\c. c.mc_first_id = inst.inst_id) cs <> NONE ==>
   pin = NONE /\ ALOOKUP mp inst.inst_id = NONE) /\
  (FIND (\c. c.mc_second_id = inst.inst_id) cs <> NONE /\
   FIND (\c. c.mc_first_id = inst.inst_id) cs = NONE ==> pout = NONE) /\
  (FIND (\c. c.mc_second_id = inst.inst_id) cs = NONE /\
   FIND (\c. c.mc_first_id = inst.inst_id) cs = NONE ==>
   pout = pin /\ (pin <> NONE ==> ac_is_safe_between inst)) ==>
  ac_merge_emission_form dfg X inst pin pout out
Proof
  rpt gen_tac >> strip_tac >>
  `EXISTS (\mc. mc.mc_first_id = inst.inst_id) cs <=>
   FIND (\mc. mc.mc_first_id = inst.inst_id) cs <> NONE` by
    (POP_ASSUM_LIST (K ALL_TAC) >> Induct_on `cs` >> simp[FIND_thm] >>
     Cases_on `h.mc_first_id = inst.inst_id` >> simp[]) >>
  Cases_on `FIND (\mc. mc.mc_second_id = inst.inst_id) cs`
  >- (Cases_on `FIND (\mc. mc.mc_first_id = inst.inst_id) cs`
      >- (gvs[ac_merge_inst_def, ac_merge_emission_form_def]) >>
      rename1 `FIND _ cs = SOME mc` >>
      `mc.mc_first_id = inst.inst_id` by (imp_res_tac FIND_P >> fs[]) >>
      gvs[ac_merge_inst_def, ac_merge_emission_form_def, ac_merge_resolve_def]) >>
  rename1 `FIND _ cs = SOME mc` >>
  `mc.mc_second_id = inst.inst_id` by (imp_res_tac FIND_P >> fs[]) >>
  fs[] >>
  Cases_on `ac_merge_resolve mp mc = mc.mc_second_pred`
  >- suspend "equal" >>
  suspend "allocate"
QED

Resume ac_merge_inst_emission_pointwise[equal]:
  Cases_on `FIND (\mc. mc.mc_first_id = inst.inst_id) cs`
  >- (gvs[ac_merge_inst_def, GSYM ac_merge_resolve_def] >>
      simp[ac_merge_emission_form_def] >> metis_tac[]) >>
  rename1 `FIND _ cs = SOME next` >>
  `next.mc_first_id = inst.inst_id` by (imp_res_tac FIND_P >> fs[]) >>
  gvs[ac_merge_inst_def, GSYM ac_merge_resolve_def] >>
  gvs[ac_merge_resolve_def, ac_merge_emission_form_def] >> metis_tac[]
QED

Resume ac_merge_inst_emission_pointwise[allocate]:
  Cases_on `fresh_inst_id su` >> rename1 `fresh_inst_id su = (oi,s1)` >>
  Cases_on `fresh_ir_var s1` >> rename1 `fresh_ir_var s1 = (ov,s2)` >>
  Cases_on `fresh_inst_id s2` >> rename1 `fresh_inst_id s2 = (zi,s3)` >>
  Cases_on `fresh_ir_var s3` >> rename1 `fresh_ir_var s3 = (zv,s4)` >>
  fs[ac_merge_inst_def, GSYM ac_merge_resolve_def, venomInstTheory.mk_inst_def] >>
  `~MEM ov s1.irs_used_vars /\ s2.irs_used_vars = ov::s1.irs_used_vars` by
    metis_tac[fresh_ir_var_contract] >>
  `~MEM zv s3.irs_used_vars /\ s4.irs_used_vars = zv::s3.irs_used_vars` by
    metis_tac[fresh_ir_var_contract] >>
  gvs[fresh_inst_id_def] >>
  Cases_on `FIND (\mc. mc.mc_first_id = inst.inst_id) cs`
  >- (gvs[] >> simp[ac_merge_emission_form_def] >> metis_tac[]) >>
  rename1 `FIND _ cs = SOME next` >>
  `next.mc_first_id = inst.inst_id` by (imp_res_tac FIND_P >> fs[]) >>
  gvs[ac_merge_resolve_def, ac_merge_emission_form_def] >>
  metis_tac[]
QED

Finalise ac_merge_inst_emission_pointwise


Theorem ac_merge_emission_conditional:
  ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\
  (!mc. MEM mc cs ==> ?i j c d.
    i < j /\ j < LENGTH xs /\
    (EL i xs).inst_id = mc.mc_first_id /\
    (EL j xs).inst_id = mc.mc_second_id /\
    (EL i xs).inst_opcode = ASSERT /\ (EL i xs).inst_operands = [c] /\
    ac_get_iszero_operand dfg {} c = SOME mc.mc_first_pred /\
    (EL j xs).inst_opcode = ASSERT /\ (EL j xs).inst_operands = [d] /\
    ac_get_iszero_operand dfg {} d = SOME mc.mc_second_pred /\
    (!k. i < k /\ k < j ==> ac_is_safe_between (EL k xs))) /\
  ir_supply_extends (SND (ac_merge_insts cs [] su0 xs)) su_end /\
  (set su_end.irs_used_vars DIFF set su0.irs_used_vars) SUBSET X /\
  n < LENGTH xs /\ ac_merge_static xs cs su0 su_end n mp su /\
  ac_merge_inst cs mp su (EL n xs) = (mp',out,su') ==>
  ac_merge_static xs cs su0 su_end (SUC n) mp' su' /\
  ir_supply_extends su su' /\
  ac_merge_emission_form dfg X (EL n xs)
    (ac_merge_pending xs cs n mp su)
    (ac_merge_pending xs cs (SUC n) mp' su') out
Proof
  strip_tac >>
  `ac_merge_static xs cs su0 su_end (SUC n) mp' su' /\
   ir_supply_extends su su'` by metis_tac[ac_merge_static_step] >>
  simp[] >> irule ac_merge_inst_emission_pointwise >>
  qexistsl [`cs`,`mp`,`mp'`,`su`,`su'`] >> simp[] >>
  conj_tac >- suspend "fresh" >>
  conj_tac >- suspend "outgoing" >>
  conj_tac >- suspend "incoming" >>
  conj_tac >- suspend "end" >>
  conj_tac >- suspend "start" >>
  suspend "carry"
QED

Resume ac_merge_emission_conditional[fresh]:
  `ir_supply_extends su0 su` by
    (fs[ac_merge_static_def] >> metis_tac[ac_merge_prefix_bounds]) >>
  fs[ac_merge_static_def, ir_supply_extends_def, list_subset_def,
     EVERY_MEM, SUBSET_DEF] >> metis_tac[]
QED
Resume ac_merge_emission_conditional[incoming]:
  gen_tac >> disch_tac >>
  `MEM mc cs /\ mc.mc_second_id = (EL n xs).inst_id` by
    (imp_res_tac FIND_MEM >> imp_res_tac FIND_P >> fs[]) >>
  ` (EL n xs).inst_opcode = ASSERT /\
    ?c. (EL n xs).inst_operands = [c] /\
        ac_get_iszero_operand dfg {} c = SOME mc.mc_second_pred` by
    (qpat_x_assum `!mc. MEM mc cs ==> _` drule >> strip_tac >>
     `j = n` by
       (qpat_x_assum `ALL_DISTINCT _`
         (mp_tac o REWRITE_RULE [EL_ALL_DISTINCT_EL_EQ]) >>
        simp[EL_MAP] >> metis_tac[]) >> gvs[]) >>
  simp[] >>
  `FIND (ac_merge_crossing xs n) cs =
   FIND (\mc. mc.mc_second_id = (EL n xs).inst_id) cs` by
    (irule (cj 1 ac_merge_assert_find_conditional) >> simp[] >>
     qexists `dfg` >> simp[]) >>
  simp[ac_merge_pending_def]
QED
Resume ac_merge_emission_conditional[outgoing]:
  gen_tac >> disch_tac >>
  `MEM mc cs /\ mc.mc_first_id = (EL n xs).inst_id` by
    (imp_res_tac FIND_MEM >> imp_res_tac FIND_P >> fs[]) >>
  `(EL n xs).inst_opcode = ASSERT /\
    ?c. (EL n xs).inst_operands = [c] /\
        ac_get_iszero_operand dfg {} c = SOME mc.mc_first_pred` by
    (qpat_x_assum `!mc. MEM mc cs ==> _` drule >> strip_tac >>
     `i < LENGTH xs` by decide_tac >>
     `i = n` by
       (qpat_x_assum `ALL_DISTINCT _`
         (mp_tac o REWRITE_RULE [EL_ALL_DISTINCT_EL_EQ]) >>
        simp[EL_MAP] >> metis_tac[]) >> gvs[]) >>
  simp[] >>
  `FIND (ac_merge_crossing xs (SUC n)) cs =
   FIND (\mc. mc.mc_first_id = (EL n xs).inst_id) cs` by
    (irule (cj 2 ac_merge_assert_find_conditional) >> simp[] >>
     qexists `dfg` >> simp[]) >>
  simp[ac_merge_pending_def]
QED
Resume ac_merge_emission_conditional[start]:
  strip_tac >> reverse conj_tac
  >- (irule ac_merge_prefix_unprocessed >>
      fs[ac_merge_static_def] >> metis_tac[LESS_EQ_REFL]) >>
  Cases_on `FIND (\c. c.mc_first_id = (EL n xs).inst_id) cs` >> fs[] >>
  rename1 `FIND _ cs = SOME mc` >>
  `MEM mc cs /\ mc.mc_first_id = (EL n xs).inst_id` by
    (imp_res_tac FIND_MEM >> imp_res_tac FIND_P >> fs[]) >>
  `(EL n xs).inst_opcode = ASSERT` by
    (qpat_x_assum `!mc. MEM mc cs ==> _` drule >> strip_tac >>
     `i < LENGTH xs` by decide_tac >>
     `i = n` by
       (qpat_x_assum `ALL_DISTINCT _`
         (mp_tac o REWRITE_RULE [EL_ALL_DISTINCT_EL_EQ]) >>
        simp[EL_MAP] >> metis_tac[]) >> gvs[]) >>
  `FIND (ac_merge_crossing xs n) cs = NONE` by
    (irule EQ_TRANS >>
     qexists `FIND (\mc. mc.mc_second_id = (EL n xs).inst_id) cs` >>
     reverse conj_tac >- simp[] >>
     irule (cj 1 ac_merge_assert_find_conditional) >> simp[] >>
     qexists `dfg` >> simp[]) >>
  simp[ac_merge_pending_def]
QED
Resume ac_merge_emission_conditional[end]:
  strip_tac >>
  Cases_on `FIND (\c. c.mc_second_id = (EL n xs).inst_id) cs` >> fs[] >>
  rename1 `FIND _ cs = SOME mc` >>
  `MEM mc cs /\ mc.mc_second_id = (EL n xs).inst_id` by
    (imp_res_tac FIND_MEM >> imp_res_tac FIND_P >> fs[]) >>
  `(EL n xs).inst_opcode = ASSERT` by
    (qpat_x_assum `!mc. MEM mc cs ==> _` drule >> strip_tac >>
     `j = n` by
       (qpat_x_assum `ALL_DISTINCT _`
         (mp_tac o REWRITE_RULE [EL_ALL_DISTINCT_EL_EQ]) >>
        simp[EL_MAP] >> metis_tac[]) >> gvs[]) >>
  `FIND (ac_merge_crossing xs (SUC n)) cs =
   FIND (\mc. mc.mc_first_id = (EL n xs).inst_id) cs` by
    (irule (cj 2 ac_merge_assert_find_conditional) >> simp[] >>
     qexists `dfg` >> simp[]) >>
  simp[ac_merge_pending_def]
QED
Resume ac_merge_emission_conditional[carry]:
  strip_tac >>
  `!mc. MEM mc cs ==> mc.mc_first_id <> (EL n xs).inst_id /\
                         mc.mc_second_id <> (EL n xs).inst_id` by
    (qpat_x_assum `FIND (\c. c.mc_first_id = _) cs = NONE` mp_tac >>
     qpat_x_assum `FIND (\c. c.mc_second_id = _) cs = NONE` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     Induct_on `cs` >- simp[] >>
     Cases_on `h.mc_first_id = (EL n xs).inst_id` >>
     Cases_on `h.mc_second_id = (EL n xs).inst_id` >>
     gvs[FIND_thm] >> metis_tac[]) >>
  `FIND (ac_merge_crossing xs n) cs = FIND (ac_merge_crossing xs (SUC n)) cs /\
   (!mc. FIND (ac_merge_crossing xs n) cs = SOME mc ==>
         ac_is_safe_between (EL n xs))` by
    (irule ac_merge_carry_find_conditional >> simp[] >> qexists `dfg` >> simp[]) >>
  `mp' = mp` by (fs[ac_merge_inst_def] >>
    Cases_on `EXISTS (\mc. mc.mc_first_id = (EL n xs).inst_id) cs` >> gvs[]) >>
  gvs[ac_merge_pending_def] >>
  Cases_on `FIND (ac_merge_crossing xs (SUC n)) cs` >> gvs[]
QED
Finalise ac_merge_emission_conditional

(* Concrete scanner instance of the static interface.  X contains generated
   names and is disjoint from all variables occurring in the source list. *)
Theorem ac_merge_cursor_laws_scan:
  ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\
  ir_supply_extends
    (SND (ac_merge_insts (ac_scan_block dfg xs NONE) [] su0 xs)) su_end /\
  (set su_end.irs_used_vars DIFF set su0.irs_used_vars) SUBSET X /\
  (!i v. MEM i xs /\ (MEM (Var v) i.inst_operands \/ MEM v i.inst_outputs)
    ==> v NOTIN X) ==>
  ac_merge_cursor_laws xs dfg (ac_scan_block dfg xs NONE) X su0
    (ac_merge_static xs (ac_scan_block dfg xs NONE) su0 su_end)
    (ac_merge_pending xs (ac_scan_block dfg xs NONE))
Proof
  strip_tac >>
  simp[ac_merge_cursor_laws_def, ac_merge_static_initial,
       ac_merge_pending_zero] >>
  conj_tac >- suspend "bounds" >>
  conj_tac >- suspend "unique" >>
  conj_tac >- suspend "find" >>
  suspend "emission"
QED

Resume ac_merge_cursor_laws_scan[bounds]:
  rpt gen_tac >> strip_tac >>
  `ac_merge_prefix_reachable xs (ac_scan_block dfg xs NONE) su0 n mp su` by
    fs[ac_merge_static_def] >>
  drule ac_merge_prefix_bounds >> strip_tac >> simp[] >>
  conj_tac >- metis_tac[ac_merge_static_used_vars] >>
  conj_tac
  >- (rpt strip_tac >> irule ac_merge_pending_operand_origin >>
      simp[] >>
      qexistsl [`ac_scan_block dfg xs NONE`,`j`,`mp`,`su`,`su0`,`su_end`] >>
      simp[] >> metis_tac[ac_scan_indexed_edge]) >>
  strip_tac >> simp[ac_merge_pending_end]
QED

Resume ac_merge_cursor_laws_scan[unique]:
  rpt strip_tac >> irule ac_merge_crossing_unique_conditional >> simp[] >>
  qexistsl [`ac_scan_block dfg xs NONE`,`dfg`,`n`] >>
  simp[] >> metis_tac[ac_scan_indexed_edge]
QED

Resume ac_merge_cursor_laws_scan[find]:
  rpt strip_tac >>
  `!mc. MEM mc (ac_scan_block dfg xs NONE) ==> ?i j c d.
    i < j /\ j < LENGTH xs /\
    (EL i xs).inst_id = mc.mc_first_id /\
    (EL j xs).inst_id = mc.mc_second_id /\
    (EL i xs).inst_opcode = ASSERT /\ (EL i xs).inst_operands = [c] /\
    ac_get_iszero_operand dfg {} c = SOME mc.mc_first_pred /\
    (EL j xs).inst_opcode = ASSERT /\ (EL j xs).inst_operands = [d] /\
    ac_get_iszero_operand dfg {} d = SOME mc.mc_second_pred /\
    (!k. i < k /\ k < j ==> ac_is_safe_between (EL k xs))` by
    metis_tac[ac_scan_indexed_edge] >>
  drule_all ac_merge_endpoint_find_conditional >> simp[]
QED

Resume ac_merge_cursor_laws_scan[emission]:
  reverse conj_tac >- gvs[] >>
  rpt gen_tac >> strip_tac >> irule ac_merge_emission_conditional >>
  simp[] >> metis_tac[ac_scan_indexed_edge]
QED

Finalise ac_merge_cursor_laws_scan
