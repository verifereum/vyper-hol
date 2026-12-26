Theory o2WalkAlgebraicNames
Ancestors
  o2WalkAlgebraic algebraicOptDefs algebraicOptMainShapeProofs
  algebraicOptSupplyProofs algebraicOptSsaCmpProofs algebraicOptShapeProofs
  algebraicOptWfProofs algebraicOptCmpCoherenceProofs algebraicOptCmpScanProofs
  irSupply venomFnScheduleRunner venomInst unitLabelMapIdentity rtaSupplyProofs venomWf
  list rich_list pair pred_set string alist option arithmetic

Theorem ao_alloc_prefix[local]:
  ao_alloc_fresh s = (fr,t) ==>
  isPREFIX "formal_var_" (SND (fr "not")) /\
  isPREFIX "formal_var_" (SND (fr "iz"))
Proof
  simp[ao_alloc_fresh_def, pair_case_eq] >> rpt strip_tac >>
  imp_res_tac fresh_ir_var_contract >>
  gvs[IS_PREFIX_APPEND]
QED

Theorem ao_named_prefix[local]:
  !inserts s named t. ao_name_inserts_supply s inserts = (named,t) ==>
  EVERY (\(a,v,id,z). isPREFIX "formal_var_" z) named
Proof
  Induct >> simp[Once ao_name_inserts_supply_def] >>
  rpt gen_tac >> PairCases_on `h` >>
  Cases_on `fresh_inst_id s` >>
  rename1 `fresh_inst_id s = (id,s1)` >>
  Cases_on `fresh_ir_var s1` >>
  rename1 `fresh_ir_var s1 = (z,s2)` >>
  Cases_on `ao_name_inserts_supply s2 inserts` >> simp[Once ao_name_inserts_supply_def] >>
  strip_tac >> gvs[] >>
  drule fresh_ir_var_contract >> strip_tac >> gvs[IS_PREFIX_APPEND] >> metis_tac[]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  strip_tac >>
  `fn_insts fn0 = MAP ao_handle_offset_inst (fn_insts fn)` by
    metis_tac[ao_offset_function_insts] >>
  qabbrev_tac `V = {v | MEM v (fn_ir_vars fn) \/ isPREFIX "formal_var_" v}` >>
  `EVERY (\i. set (inst_ir_vars i) SUBSET V) (fn_insts fn0)` by
    (asm_simp_tac (srw_ss()) [EVERY_MAP, combinTheory.o_DEF] >>
     simp[EVERY_MEM, inst_ir_vars_def, ao_handle_offset_inst_shape, SUBSET_DEF,
          Abbr `V`, fn_ir_vars_member, fn_insts_MEM] >>
     metis_tac[]) >>
  `!k chn op. ALOOKUP (ao_compute_fn_iszero_targets fn0) k = SOME chn /\ MEM op chn ==>
        set (operand_vars [op]) SUBSET V` by
    metis_tac[ao_compute_fn_iszero_targets_def, ao_compute_iszero_targets_support] >>
  `fn_insts mid = fn_insts_blocks bbs` by simp[fn_insts_def] >>
  asm_rewrite_tac[] >>
  irule ao_transform_blocks_supply_every >>
  qexistsl_tac [`fn0.fn_blocks`, `dfg`, `ra`, `s`, `t`,
    `ao_compute_fn_iszero_targets fn0`] >>
  asm_simp_tac bool_ss [GSYM fn_insts_def, EVERY_MEM] >>
  rpt strip_tac >>
  drule ao_alloc_fresh_props >> strip_tac >>
  drule ao_alloc_prefix >> strip_tac >>
  `SND (fr "not") IN V /\ SND (fr "iz") IN V` by simp[Abbr `V`] >>
  irule ao_transform_inst_ir_vars_support >>
  qexistsl_tac [`dfg`, `fr`, `i`, `idx`, `lbl`, `ra`,
    `ao_compute_fn_iszero_targets fn0`] >>
  fs[EVERY_MEM] >> rpt strip_tac >> metis_tac[]
QED
*)
Theorem ao_main_var_origin[local]:
  fn0 = fn with fn_blocks :=
      MAP (\bb. bb with bb_instructions :=
        MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks /\
  FOLDL (ao_visit ra (ao_compute_fn_iszero_targets fn0)) (fn0,s)
    (ao_places fn0) = (mid,t) ==>
  EVERY (\i. set (inst_ir_vars i) SUBSET
    {v | MEM v (fn_ir_vars fn) \/ isPREFIX "formal_var_" v}) (fn_insts mid)
Proof
  strip_tac >> drule ao_offset_function_insts >> strip_tac >>
  qabbrev_tac `V = {v | MEM v (fn_ir_vars fn) \/ isPREFIX "formal_var_" v}` >>
  `EVERY (\i. set (inst_ir_vars i) SUBSET V) (fn_insts fn0)` by
    (qpat_x_assum `fn_insts fn0 = _` SUBST1_TAC >>
     simp[EVERY_MAP, EVERY_MEM, inst_ir_vars_def, ao_handle_offset_inst_shape,
          SUBSET_DEF, Abbr `V`, fn_ir_vars_member, fn_insts_MEM] >> metis_tac[]) >>
  `!d k chn op. ALOOKUP (ao_live_targets d (ao_compute_fn_iszero_targets fn0)) k = SOME chn /\
     MEM op chn ==> set (operand_vars [op]) SUBSET V` by
    (mp_tac (Q.INST [`P` |-> `\op. set (operand_vars [op]) SUBSET V`,
       `insts` |-> `fn_insts fn0`] ao_compute_iszero_targets_member_property) >>
     impl_tac >- (gvs[EVERY_MEM, inst_ir_vars_def, UNION_SUBSET] >> rpt strip_tac >> res_tac
       >- (qpat_x_assum `set (inst_uses _) SUBSET V` mp_tac >>
           simp_tac bool_ss [inst_uses_def, Once ao_operand_support] >> disch_then drule >> simp[]) >>
       fs[combinTheory.o_DEF, operand_vars_def, operand_var_def, SUBSET_DEF]) >>
     simp[EVERY_MEM, ao_compute_fn_iszero_targets_def, ao_live_targets_def] >>
     metis_tac[ALOOKUP_MEM, MEM_FILTER]) >>
  qpat_x_assum `fn0 = _` kall_tac >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `\i. set (inst_ir_vars i) SUBSET V`,
    `fn` |-> `fn0`, `fn'` |-> `mid`, `s'` |-> `t`, `s` |-> `s`, `ra` |-> `ra`,
    `ps` |-> `ao_places fn0`, `targets` |-> `ao_compute_fn_iszero_targets fn0`] ao_transform_blocks_supply_every)) >>
  asm_simp_tac bool_ss [] >> impl_tac >- (conj_tac
  >- (simp_tac bool_ss [EVERY_MEM] >> rpt strip_tac >>
      drule ao_alloc_fresh_props >> drule ao_alloc_prefix >> strip_tac >> strip_tac >>
      irule ao_transform_inst_ir_vars_support >>
      qexistsl_tac [`d`,`fr`,`i`,`idx`,`lbl`,`ra`,`ao_live_targets d1 (ao_compute_fn_iszero_targets fn0)`] >>
      gvs[Abbr `V`] >> rpt strip_tac >> res_tac) >>
  rpt gen_tac >> strip_tac >> Cases_on `ALOOKUP flips i.inst_id`
  >- (Cases_on `MEM i.inst_id removes` >- gvs[ao_cmp_flip_apply_inst_def, inst_ir_vars_def, inst_uses_def] >>
      Cases_on `ALOOKUP named i.inst_id` >> gvs[ao_cmp_flip_apply_inst_def] >>
      rename1 `ALOOKUP named _ = SOME hit` >> PairCases_on `hit` >>
      imp_res_tac ALOOKUP_MEM >> drule_all ao_cmp_named_origin >> strip_tac >>
      drule_all ao_cmp_flip_scan_insert_origin >> strip_tac >>
      drule ao_named_prefix >> simp[EVERY_MEM, FORALL_PROD] >> strip_tac >>
      fs[EVERY_MEM, inst_ir_vars_def, inst_uses_def, SUBSET_DEF, Abbr `V`] >>
      rpt strip_tac >> gvs[operand_vars_def, operand_var_def] >> res_tac >> gvs[]) >>
  rename1 `ALOOKUP flips _ = SOME hit` >> PairCases_on `hit` >>
  imp_res_tac ALOOKUP_MEM >> drule_all ao_cmp_flip_scan_flip_origin >> strip_tac >>
  fs[ao_cmp_flip_apply_inst_def, EVERY_MEM, inst_ir_vars_def, inst_uses_def, MEM_operand_vars_eq_Var, SUBSET_DEF] >>
  rpt strip_tac >> gvs[] >> res_tac >> gvs[] >> res_tac) >>
  simp[Abbr `V`]
QED

(* TO DELETE - nothing cites it once the pass is one fold.
Theorem ao_cmp_inst_vars[local]:
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts mid)) /\
  MEM i (fn_insts mid) /\
  ao_cmp_flip_scan (dfg_build_function mid) (fn_insts mid) = (fs,rs,ins) /\
  ao_name_inserts_supply s ins = (ns,t) /\
  (!v. MEM v (inst_ir_vars i) ==> P v) /\
  (!v. isPREFIX "formal_var_" v ==> P v) /\
  (i.inst_opcode = ASSERT ==> LENGTH i.inst_operands = 1) /\
  MEM out (ao_cmp_flip_apply_inst fs rs ns i) ==>
  !v. MEM v (inst_ir_vars out) ==> P v
Proof
  strip_tac >>
  Cases_on `ALOOKUP fs i.inst_id`
  >- (Cases_on `MEM i.inst_id rs` >> fs[ao_cmp_flip_apply_inst_def]
      >- (fs[inst_ir_vars_def, inst_uses_def] >> metis_tac[]) >>
      Cases_on `ALOOKUP ns i.inst_id` >> fs[ao_cmp_flip_apply_inst_def] >>
      PairCases_on `x` >>
      rename1 `ALOOKUP ns i.inst_id = SOME (cmp_out,id,z)` >>
      `MEM (i.inst_id,cmp_out,id,z) ns` by metis_tac[ALOOKUP_MEM] >>
      `P z` by
        (drule ao_named_prefix >> simp[EVERY_MEM, FORALL_PROD] >> metis_tac[]) >>
      `i.inst_opcode = ASSERT` by
        (`?c. MEM (i.inst_id,cmp_out,c) ins` by metis_tac[ao_cmp_named_origin] >>
         drule_all ao_cmp_insert_lookup_cert >> simp[] >> metis_tac[]) >>
      `i.inst_operands = [Var cmp_out]` by
        (mp_tac (Q.SPECL [`mid`,`fs`,`rs`,`ins`,`s`,`ns`,`t`,
            `i`,`cmp_out`,`id`,`z`] ao_cmp_named_shape) >> simp[]) >>
      gvs[inst_ir_vars_def, inst_uses_def, operand_vars_def, operand_var_def] >>
      metis_tac[]) >>
  PairCases_on `x` >>
  drule_all ao_cmp_flip_lookup_cert >>
  simp[ao_cmp_flip_cert_def, ao_cmp_source_def] >> strip_tac >>
  fs[ao_cmp_flip_apply_inst_def] >> gvs[] >>
  gvs[inst_ir_vars_def, inst_uses_def, MEM_operand_vars_eq_Var] >>
  metis_tac[]
QED
*)

(* TO DELETE - nothing cites it once the pass is one fold.
Theorem ao_cmp_function_vars_ids[local]:
  fn_inst_ids_distinct mid /\ ir_supply_inst_ok s /\
  EVERY (\i. i.inst_opcode = ASSERT ==> LENGTH i.inst_operands = 1) (fn_insts mid) /\
  EVERY (\i. !v. MEM v (inst_ir_vars i) ==> P v) (fn_insts mid) /\
  (!v. isPREFIX "formal_var_" v ==> P v) /\
  ao_cmp_flip_function_supply (dfg_build_function mid) s mid = (dst,t) ==>
  EVERY (\i. !v. MEM v (inst_ir_vars i) ==> P v) (fn_insts dst) /\
  (!i. MEM i (fn_insts dst) ==>
    MEM i.inst_id (MAP (\j. j.inst_id) (fn_insts mid)) \/ s.irs_next_inst <= i.inst_id) /\
  ir_supply_inst_ok t
Proof
  strip_tac >>
  Cases_on `ao_cmp_flip_scan (dfg_build_function mid) (fn_insts mid)` >>
  PairCases_on `r` >>
  fs[ao_cmp_flip_function_supply_def] >>
  Cases_on `NULL q`
  >- (gvs[MEM_MAP] >> metis_tac[]) >>
  Cases_on `ao_name_inserts_supply s r1` >>
  gvs[ao_cmp_flip_apply_fn_insts] >>
  conj_tac
  >- (simp_tac bool_ss [EVERY_MEM, MEM_FLAT, MEM_MAP] >>
      rpt strip_tac >> gvs[] >>
      mp_tac (Q.INST [`i` |-> `y`, `out` |-> `i`, `fs` |-> `q`,
        `rs` |-> `r0`, `ins` |-> `r1`, `ns` |-> `q'`, `t` |-> `r`]
        ao_cmp_inst_vars) >>
      fs[EVERY_MEM, ao_fn_inst_ids_distinct_alt] >>
      metis_tac[]) >>
  conj_tac
  >- (simp[MEM_MAP, MEM_FLAT] >>
      rpt strip_tac >> gvs[] >>
      drule ao_cmp_flip_apply_inst_id_origin >>
      strip_tac >- metis_tac[] >>
      drule_all ao_name_inserts_supply_lookup_bound >> simp[]) >>
  metis_tac[ao_cmp_named_supply_contract]
QED
*)

Theorem ao_post_cmp_inst_vars_ids[local]:
  (ao_post_flip_cmp_inst i).inst_id = i.inst_id /\
  (!v. MEM v (inst_ir_vars (ao_post_flip_cmp_inst i)) <=> MEM v (inst_ir_vars i))
Proof
  simp[ao_post_flip_cmp_inst_def] >>
  rpt CASE_TAC >>
  gvs[inst_ir_vars_def, inst_uses_def, MEM_operand_vars_eq_Var] >>
  metis_tac[]
QED

Theorem ao_transform_function_supply_names:
  wf_function fn /\ fn_inst_wf fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  ao_transform_function_supply s fn = (dst,t) ==>
  (!i. MEM i (fn_insts dst) ==>
       MEM i.inst_id (fn_ir_inst_ids fn) \/ ~MEM i.inst_id s.irs_used_inst_ids) /\
  (!v. MEM v (fn_ir_vars dst) ==> MEM v (fn_ir_vars fn) \/ isPREFIX "formal_var_" v) /\
  ir_supply_inst_ok t
Proof
  strip_tac >>

  qabbrev_tac `fn0 = fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
    MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks` >>
  Cases_on `FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets fn0))
    (fn0,s) (ao_places fn0)` >>
  rename1 `_ = (mid,s1)` >>
  `dst = ao_post_flip_cmp_function mid /\ t = s1` by
    fs[ao_transform_function_supply_def, Abbr `fn0`] >>
  `ir_supply_inst_ok t` by metis_tac[ao_transform_blocks_supply_mono] >>
  `MAP (\i. i.inst_id) (fn_insts fn0) = fn_ir_inst_ids fn` by
    (`MAP (\i. i.inst_id) (fn_insts fn0) = MAP (\i. i.inst_id) (fn_insts fn)` by
       (irule (cj 1 ao_offset_function_ids_outputs) >> simp[Abbr `fn0`]) >>
     simp[fn_insts_def, fn_ir_inst_ids_def, fn_insts_blocks_inst_ids]) >>
  `!id. MEM id (MAP (\i. i.inst_id) (fn_insts mid)) ==>
    MEM id (fn_ir_inst_ids fn) \/ s.irs_next_inst <= id` by
    (drule ao_transform_blocks_supply_id_origin >> simp[]) >>
  `EVERY (\i. set (inst_ir_vars i) SUBSET
    {v | MEM v (fn_ir_vars fn) \/ isPREFIX "formal_var_" v}) (fn_insts mid)` by
    (irule ao_main_var_origin >>
     qexistsl_tac [`fn0`, `range_analyze fn`, `s`, `s1`] >> simp[Abbr `fn0`]) >>
  `fn_insts dst = MAP ao_post_flip_cmp_inst (fn_insts mid)` by
    simp[algebraicOptSsaCmpProofsTheory.ao_post_cmp_function_insts] >>
  simp[] >> conj_tac
  >- (simp[MEM_MAP, PULL_EXISTS, ao_post_cmp_inst_vars_ids] >>
      rpt strip_tac >>
      fs[ir_supply_inst_ok_def, EVERY_MEM] >>
      metis_tac[MEM_MAP, arithmeticTheory.LESS_EQ_TRANS,
        arithmeticTheory.NOT_LESS_EQUAL]) >>
  simp_tac bool_ss [fn_ir_vars_member] >> gen_tac >>
  disch_then (qx_choosel_then [`bb`, `i`] strip_assume_tac) >>
  `MEM v (inst_ir_vars i)` by simp[inst_ir_vars_def] >>
  `MEM i (fn_insts dst)` by metis_tac[fn_insts_MEM] >>
  `?j. i = ao_post_flip_cmp_inst j /\ MEM j (fn_insts mid)` by
    (qpat_x_assum `MEM i (fn_insts dst)` mp_tac >> asm_simp_tac bool_ss [MEM_MAP]) >>
  `MEM v (inst_ir_vars j)` by
    (qpat_x_assum `MEM v (inst_ir_vars i)` mp_tac >>
     asm_simp_tac bool_ss [cj 2 ao_post_cmp_inst_vars_ids]) >>
  qpat_x_assum `EVERY _ (fn_insts mid)`
    (mp_tac o REWRITE_RULE [EVERY_MEM, SUBSET_DEF, GSPECIFICATION]) >>
  disch_then (qspec_then `j` mp_tac) >>
  asm_simp_tac bool_ss [] >>
  disch_then (qspec_then `v` mp_tac) >>
  simp[fn_ir_vars_member]
QED
