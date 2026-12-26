Theory algebraicOptWfProofs
Ancestors
  algebraicOptDefs passSharedDefs venomInst venomWf venomFnScheduleRunner unitShapeDefs
  dfgAnalysisProps algebraicOptSupplyProofs algebraicOptShapeProofs algebraicOptMainShapeProofs
  stackPlanTypes o2UnitShapeDefs
  list pred_set alist

Theorem ao_transform_inst_fresh_ids:
  inst.inst_id < s.irs_next_inst /\
  ao_alloc_fresh s = (fr, s') ==>
  ALL_DISTINCT (MAP (\i. i.inst_id)
    (ao_transform_inst dfg ra lbl idx targets fr inst)) /\
  EVERY (\id. id < s'.irs_next_inst)
    (MAP (\i. i.inst_id) (ao_transform_inst dfg ra lbl idx targets fr inst)) /\
  (!id. MEM id (MAP (\i. i.inst_id)
    (ao_transform_inst dfg ra lbl idx targets fr inst)) ==>
    id = inst.inst_id \/ s.irs_next_inst <= id)
Proof
  strip_tac >> drule ao_alloc_fresh_props >> strip_tac >>
  drule ao_transform_inst_layout >>
  disch_then (qspecl_then [`targets`,`ra`,`lbl`,`inst`,`idx`,`dfg`] mp_tac) >>
  simp[ao_rewrite_layout_def] >> strip_tac >>
  gvs[MAP_EQ_CONS]
QED

Theorem ao_transform_inst_supply_id_origin:
  ao_alloc_fresh s = (fr,s') /\
  MEM id (MAP (\i. i.inst_id)
    (ao_transform_inst dfg ra lbl idx targets fr inst)) ==>
  id = inst.inst_id \/ s.irs_next_inst <= id
Proof
  strip_tac >> drule ao_alloc_fresh_props >> strip_tac >>
  drule ao_transform_inst_layout >>
  disch_then (qspecl_then [`targets`,`ra`,`lbl`,`inst`,`idx`,`dfg`] mp_tac) >>
  simp[ao_rewrite_layout_def] >> strip_tac >>
  gvs[MAP_EQ_CONS]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  map_every qid_spec_tac [`s'`, `outs`, `idx`, `s`] >>
  Induct_on `insts` >> simp[ao_transform_insts_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `ao_alloc_fresh s` >>
  Cases_on `ao_transform_insts_supply dfg ra lbl targets r (SUC idx) insts` >>
  gvs[] >> gen_tac >> strip_tac
  >- metis_tac[ao_transform_inst_supply_id_origin] >>
  first_x_assum drule >> disch_then (qspec_then `id` mp_tac) >>
  simp[] >> strip_tac >- simp[] >>
  drule ao_alloc_fresh_props >> strip_tac >> gvs[] >>
  disj2_tac >> decide_tac
QED
*)
Theorem ao_transform_insts_supply_id_origin:
  ao_visit ra targets (fn,s) p = (fn',s') ==>
  !id. MEM id (MAP (\i. i.inst_id) (fn_insts fn')) ==>
    MEM id (MAP (\i. i.inst_id) (fn_insts fn)) \/ s.irs_next_inst <= id
Proof
  PairCases_on `p` >> strip_tac >>
  Cases_on `FIND (\i. i.inst_id = p2) (fn_insts fn)` >- gvs[ao_visit_def] >> rename1 `FIND _ _ = SOME i` >>
  Cases_on `ao_alloc_fresh s` >> rename1 `ao_alloc_fresh s = (fr,next)` >>
  qpat_x_assum `ao_visit _ _ _ _ = _` mp_tac >> simp[ao_visit_def, LET_THM] >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function fn) targets` >>
  qabbrev_tac `d = dfg_build_function (ao_put p2 [ao_resolve_iszero_inst live i] fn)` >>
  qabbrev_tac `out = ao_transform_inst d ra p0 p1 live fr i` >> qabbrev_tac `mid = ao_put p2 out fn` >> strip_tac >>
  drule_then strip_assume_tac ao_alloc_fresh_props >> drule_then assume_tac venomInstTheory.FIND_MEM >>
  `!j. MEM j (fn_insts mid) ==> MEM j.inst_id (MAP (\i. i.inst_id) (fn_insts fn)) \/ s.irs_next_inst <= j.inst_id` by
    (simp[Abbr `mid`, ao_put_def, fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat,
          MAP_MAP_o, combinTheory.o_DEF, MAP_FLAT, rich_listTheory.FLAT_FLAT, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
     rpt strip_tac >> rename1 `MEM k _.bb_instructions` >> Cases_on `k.inst_id = p2` >> fs[]
     >- (mp_tac (Q.INST [`targets` |-> `live`, `dfg` |-> `d`, `lbl` |-> `p0`, `idx` |-> `p1`,
           `id` |-> `j.inst_id`, `inst` |-> `i`, `s'` |-> `next`] ao_transform_inst_supply_id_origin) >>
         fs[MEM_MAP, Abbr `out`, fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat, MEM_FLAT, PULL_EXISTS] >> metis_tac[]) >>
     metis_tac[]) >>
  Cases_on `ao_cmp_flip_scan d out` >> PairCases_on `r` >>
  Cases_on `NULL q` >- (gvs[ao_cmp_flip_function_supply_def, MEM_MAP] >> metis_tac[]) >>
  Cases_on `ao_name_inserts_supply next r1` >> gvs[ao_cmp_flip_function_supply_def] >>
  simp[algebraicOptSsaCmpProofsTheory.ao_cmp_flip_apply_fn_insts, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> drule_then strip_assume_tac ao_cmp_flip_apply_inst_id_origin
  >- (fs[MEM_MAP] >> metis_tac[]) >>
  drule_all ao_name_inserts_supply_lookup_bound >> simp[] >> decide_tac
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  map_every qid_spec_tac [`s'`, `bbs'`, `s`] >>
  Induct_on `bbs` >> simp[ao_transform_blocks_supply_def, fn_insts_blocks_def] >>
  rpt gen_tac >> strip_tac >>
  gvs[ao_transform_block_supply_def, pairTheory.pair_case_eq] >>
  simp[fn_insts_blocks_def] >> rpt strip_tac
  >- metis_tac[ao_transform_insts_supply_id_origin] >>
  first_x_assum drule >> disch_then (qspec_then `id` mp_tac) >>
  simp[] >> strip_tac >- simp[] >>
  drule ao_transform_insts_supply_used_vars >> strip_tac >> gvs[] >>
  disj2_tac >> decide_tac
QED
*)
Theorem ao_transform_blocks_supply_id_origin:
  FOLDL (ao_visit ra targets) (fn,s) ps = (fn',s') ==>
  !id. MEM id (MAP (\i. i.inst_id) (fn_insts fn')) ==>
    MEM id (MAP (\i. i.inst_id) (fn_insts fn)) \/ s.irs_next_inst <= id
Proof
  map_every qid_spec_tac [`s`, `fn`, `ps`] >> Induct >> simp[] >>
  rpt gen_tac >> Cases_on `ao_visit ra targets (fn,s) h` >> simp[] >>
  rename1 `ao_visit _ _ _ _ = (g,t)` >> strip_tac >>
  last_x_assum (qspecl_then [`g`, `t`] drule) >> strip_tac >>
  drule ao_transform_insts_supply_id_origin >> strip_tac >>
  drule ao_transform_insts_supply_used_vars >> strip_tac >>
  metis_tac[arithmeticTheory.LESS_EQ_TRANS]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  map_every qid_spec_tac [`s'`, `bbs'`, `s`] >>
  Induct_on `bbs` >> simp[ao_transform_blocks_supply_def, fn_insts_blocks_def] >>
  rpt gen_tac >> strip_tac >>
  gvs[ao_transform_block_supply_def, pairTheory.pair_case_eq] >>
  drule ao_transform_insts_supply_used_vars >> strip_tac >>
  `EVERY (\i. i.inst_id < s1.irs_next_inst) (fn_insts_blocks bbs)` by
    (gvs[EVERY_MEM] >> rpt strip_tac >>
     first_x_assum drule >> simp[]) >>
  `EVERY (\i. i.inst_id < s'.irs_next_inst) (fn_insts_blocks bbs'')`
    by metis_tac[] >>
  `EVERY (\i. i.inst_id < s1.irs_next_inst) insts`
    by metis_tac[ao_transform_insts_supply_bound] >>
  drule ao_transform_blocks_supply_used_vars >> strip_tac >>
  gvs[fn_insts_blocks_def, EVERY_MEM] >>
  rpt strip_tac >> first_x_assum drule >> simp[]
QED
*)
Theorem ao_transform_blocks_supply_bound:
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn) /\
  FOLDL (ao_visit ra targets) (fn,s) ps = (fn',s') ==>
  EVERY (\i. i.inst_id < s'.irs_next_inst) (fn_insts fn')
Proof
  map_every qid_spec_tac [`s`, `fn`, `ps`] >> Induct >> simp[] >>
  rpt gen_tac >> Cases_on `ao_visit ra targets (fn,s) h` >> simp[] >>
  rename1 `ao_visit _ _ _ _ = (g,t)` >> strip_tac >>
  drule_all ao_transform_insts_supply_bound >> strip_tac >>
  first_x_assum (qspecl_then [`g`, `t`] mp_tac) >> simp[]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  map_every qid_spec_tac [`s'`, `bbs'`, `s`] >>
  Induct_on `bbs` >> simp[ao_transform_blocks_supply_def, fn_insts_blocks_def,
    ALL_DISTINCT_APPEND] >>
  rpt gen_tac >> strip_tac >>
  gvs[ao_transform_block_supply_def, pairTheory.pair_case_eq] >>
  drule ao_transform_insts_supply_used_vars >> strip_tac >>
  `EVERY (\i. i.inst_id < s1.irs_next_inst) (fn_insts_blocks bbs)` by
    (gvs[EVERY_MEM] >> rpt strip_tac >>
     first_x_assum drule >> simp[]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts_blocks bbs''))`
    by metis_tac[] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) insts)`
    by metis_tac[ao_transform_insts_supply_distinct_ids] >>
  `EVERY (\i. i.inst_id < s1.irs_next_inst) insts`
    by metis_tac[ao_transform_insts_supply_bound] >>
  simp[fn_insts_blocks_def, ALL_DISTINCT_APPEND] >>
  gen_tac >> strip_tac >> strip_tac >>
  `MEM e (MAP (\i. i.inst_id) (fn_insts_blocks bbs)) \/ s1.irs_next_inst <= e`
    by metis_tac[ao_transform_blocks_supply_id_origin] >>
  `MEM e (MAP (\i. i.inst_id) h.bb_instructions) \/ s.irs_next_inst <= e`
    by metis_tac[ao_transform_insts_supply_id_origin] >>
  gvs[EVERY_MEM, MEM_MAP] >>
  metis_tac[arithmeticTheory.NOT_LESS, arithmeticTheory.LESS_TRANS]
QED
*)
Theorem ao_transform_blocks_supply_distinct_ids:
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn)) /\
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn) /\
  FOLDL (ao_visit ra targets) (fn,s) ps = (fn',s') ==>
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn'))
Proof
  strip_tac >> simp[GSYM ao_fn_inst_ids_distinct_alt] >>
  mp_tac (Q.INST [`Q` |-> `\ps fn supply. T`] (SPEC_ALL ao_fold_ids)) >>
  fs[ao_fn_inst_ids_distinct_alt]
QED

Theorem ao_bb_cons_well_formed:
  tail <> [] ==>
  (bb_well_formed (bb with bb_instructions := h::tail) <=>
   bb_well_formed (bb with bb_instructions := tail) /\
   ~is_terminator h.inst_opcode /\
   (h.inst_opcode = PHI \/ EVERY (\i. i.inst_opcode <> PHI) tail))
Proof
  strip_tac >> simp[bb_well_formed_def, LAST_DEF] >>
  eq_tac
  >- (strip_tac >> rpt conj_tac
      >- simp[]
      >- (rpt strip_tac >>
          qpat_x_assum `!i. _ ==> i = _`
            (qspec_then `SUC i` mp_tac) >> simp[])
      >- (rpt strip_tac >>
          first_x_assum (qspecl_then [`SUC i`, `SUC j`] mp_tac) >> simp[])
      >- (strip_tac >>
          qpat_x_assum `!i. _ ==> i = _` (qspec_then `0` mp_tac) >>
          Cases_on `tail` >> gvs[]) >>
      Cases_on `h.inst_opcode = PHI` >> simp[EVERY_EL] >>
      rpt strip_tac >>
      qpat_x_assum `!i j. _` (qspecl_then [`0`, `SUC n`] mp_tac) >> simp[]) >>
  strip_tac >>
  (simp[] >> conj_tac
   >- (gen_tac >> Cases_on `i` >> simp[] >> rpt strip_tac >> gvs[] >>
       qpat_x_assum `!i. _ ==> i = _` (qspec_then `n` mp_tac) >>
       Cases_on `tail` >> gvs[]) >>
   rpt gen_tac >> Cases_on `i` >> Cases_on `j` >> simp[] >>
   rpt strip_tac >> gvs[EVERY_EL] >> metis_tac[])
QED

Theorem ao_bb_prefix_well_formed:
  bb_well_formed (bb with bb_instructions := tail) /\
  EVERY (\i. ~is_terminator i.inst_opcode) pre /\
  (EVERY (\i. i.inst_opcode = PHI) pre \/
   EVERY (\i. i.inst_opcode <> PHI) (pre ++ tail)) ==>
  bb_well_formed (bb with bb_instructions := pre ++ tail)
Proof
  Induct_on `pre` >> simp[] >> rpt strip_tac >>
  `tail <> []` by gvs[bb_well_formed_def] >>
  `bb_well_formed (bb with bb_instructions := pre ++ tail)`
    by (first_x_assum irule >> simp[]) >>
  `pre ++ tail <> []` by simp[] >>
  simp[ao_bb_cons_well_formed] >> gvs[]
QED

Theorem ao_flip_comparison_comparator:
  is_comparator opc ==> is_comparator (flip_comparison_opcode opc)
Proof
  Cases_on `opc` >> simp[is_comparator_def, flip_comparison_opcode_def]
QED

Theorem ao_cmp_flip_scan_opcodes:
  ao_cmp_flip_scan dfg insts = (flips,removes,inserts) ==>
  EVERY (\(id,opc,w,op). is_comparator opc /\ opc <> ADD) flips
Proof
  simp[EVERY_MEM, pairTheory.FORALL_PROD] >> rpt strip_tac >>
  drule_all algebraicOptCmpScanProofsTheory.ao_cmp_flip_scan_flip_origin >> strip_tac >>
  imp_res_tac ao_flip_comparison_comparator >> gvs[is_comparator_def]
QED

Theorem ao_cmp_flip_scan_provenance:
  EVERY (\i. MEM i (fn_insts fn)) insts /\
  ao_cmp_flip_scan (dfg_build_function fn) insts = (flips,removes,inserts) ==>
  EVERY (\(id,opc,w,op).
    is_comparator opc /\
    ?i. MEM i (fn_insts fn) /\ i.inst_id = id /\ is_comparator i.inst_opcode) flips /\
  EVERY (\id. ?i. MEM i (fn_insts fn) /\ i.inst_id = id /\
                  i.inst_opcode = ISZERO) removes /\
  EVERY (\(id,v,c). ?i. MEM i (fn_insts fn) /\ i.inst_id = id /\
                        i.inst_opcode = ASSERT) inserts
Proof
  map_every qid_spec_tac [`inserts`, `removes`, `flips`] >>
  Induct_on `insts`
  >- simp[ao_cmp_flip_scan_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `ao_cmp_flip_scan (dfg_build_function fn) insts` >>
  PairCases_on `r` >>
  gvs[] >>
  gvs[Once ao_cmp_flip_scan_def, AllCaseEqs()] >>
  pairarg_tac >> gvs[AllCaseEqs()] >>
  `MEM (HD (dfg_get_uses (dfg_build_function fn) out_var)) (fn_insts fn)` by
    (irule (cj 1 dfg_build_function_uses_sound) >>
     qexists `out_var` >>
     Cases_on `dfg_get_uses (dfg_build_function fn) out_var` >> gvs[]) >>
  simp[ao_flip_comparison_comparator] >> metis_tac[]
QED

Theorem ao_cmp_flip_scan_lookup_safety:
  fn_inst_ids_distinct fn /\
  set insts SUBSET set (fn_insts fn) /\
  ao_cmp_flip_scan (dfg_build_function fn) insts = (flips,removes,inserts) ==>
  (!i opc w op. MEM i (fn_insts fn) /\
     ALOOKUP flips i.inst_id = SOME (opc,w,op) ==>
     is_comparator i.inst_opcode /\ is_comparator opc) /\
  (!i. MEM i (fn_insts fn) /\ MEM i.inst_id removes ==> i.inst_opcode = ISZERO) /\
  (!i v c. MEM i (fn_insts fn) /\
     ALOOKUP inserts i.inst_id = SOME (v,c) ==> i.inst_opcode = ASSERT)
Proof
  strip_tac >>
  `EVERY (\i. MEM i (fn_insts fn)) insts` by fs[EVERY_MEM, SUBSET_DEF] >>
  drule_all ao_cmp_flip_scan_provenance >>
  simp[EVERY_MEM, pairTheory.FORALL_PROD] >> strip_tac >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >>
  imp_res_tac ALOOKUP_MEM >>
  metis_tac[ao_fn_inst_id_injective]
QED

Theorem ao_cmp_flip_apply_inst_structure:
  (!opc w op. ALOOKUP flips inst.inst_id = SOME (opc,w,op) ==>
    is_comparator inst.inst_opcode /\ is_comparator opc) /\
  (MEM inst.inst_id removes ==> inst.inst_opcode = ISZERO) /\
  (!out id v. ALOOKUP named inst.inst_id = SOME (out,id,v) ==> inst.inst_opcode = ASSERT) ==>
  ao_cmp_flip_apply_inst flips removes named inst <> [] /\
  EVERY (\j. (j.inst_opcode = PHI <=> inst.inst_opcode = PHI) /\
             (is_terminator j.inst_opcode = is_terminator inst.inst_opcode) /\
             get_successors j = get_successors inst)
    (ao_cmp_flip_apply_inst flips removes named inst) /\
  (is_terminator inst.inst_opcode ==> ao_cmp_flip_apply_inst flips removes named inst = [inst])
Proof
  strip_tac >>
  Cases_on `ALOOKUP flips inst.inst_id`
  >- (simp[ao_cmp_flip_apply_inst_def] >>
      Cases_on `MEM inst.inst_id removes` >> gvs[]
      >- simp[is_terminator_def, get_successors_def] >>
      Cases_on `ALOOKUP named inst.inst_id` >> simp[] >>
      PairCases_on `x` >> gvs[] >>
      simp[is_terminator_def, get_successors_def]) >>
  PairCases_on `x` >> gvs[] >>
  simp[ao_cmp_flip_apply_inst_def] >>
  gvs[is_comparator_def] >> simp[is_terminator_def, get_successors_def]
QED

(* The all-cases form: ao_cmp_inserted_wf (algebraicOptFoldStepScratch) is its
   instance at an instruction that carries a named insert. *)
Theorem ao_cmp_flip_apply_inst_wf:
  fn_inst_ids_distinct fn /\ MEM inst (fn_insts fn) /\
  set insts SUBSET set (fn_insts fn) /\
  ao_cmp_flip_scan (dfg_build_function fn) insts = (flips,removes,inserts) /\
  ao_name_inserts_supply supply inserts = (named,supply') /\
  inst_wf inst ==>
  EVERY inst_wf (ao_cmp_flip_apply_inst flips removes named inst)
Proof
  strip_tac >> drule_all ao_cmp_flip_scan_lookup_safety >> strip_tac >>
  Cases_on `ALOOKUP flips inst.inst_id`
  >- (Cases_on `MEM inst.inst_id removes`
      >- (`inst.inst_opcode = ISZERO` by res_tac >>
          gvs[ao_cmp_flip_apply_inst_def, inst_wf_def]) >>
      Cases_on `ALOOKUP named inst.inst_id` >> simp[ao_cmp_flip_apply_inst_def] >>
      rename1 `ALOOKUP named _ = SOME hit` >> PairCases_on `hit` >>
      drule_all ao_name_inserts_supply_lookup_key >> simp[MEM_MAP] >>
      disch_then (qx_choose_then `entry` strip_assume_tac) >> PairCases_on `entry` >> gvs[] >>
      `ALOOKUP inserts inst.inst_id <> NONE` by (simp[ALOOKUP_NONE, MEM_MAP] >> goal_assum (drule_at Any) >> simp[]) >>
      Cases_on `ALOOKUP inserts inst.inst_id` >> gvs[] >>
      rename1 `ALOOKUP inserts _ = SOME request` >> PairCases_on `request` >>
      `inst.inst_opcode = ASSERT` by res_tac >> gvs[inst_wf_def]) >>
  rename1 `ALOOKUP flips _ = SOME hit` >> PairCases_on `hit` >>
  res_tac >> fs[is_comparator_def] >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >>
  gvs[ao_cmp_flip_apply_inst_def, inst_wf_def]
QED

Theorem ao_transform_inst_comparator_wf:
  inst_wf i /\ is_comparator i.inst_opcode ==>
  EVERY inst_wf (ao_transform_inst dfg ra lbl idx live fr i)
Proof
  strip_tac >>
  `LENGTH i.inst_operands = 2 /\ LENGTH i.inst_outputs = 1` by
    (Cases_on `i.inst_opcode` >> fs[is_comparator_def, inst_wf_def]) >>
  qabbrev_tac `r = ao_resolve_iszero_inst live i` >>
  qabbrev_tac `p = ao_pre_flip_inst r` >>
  `LENGTH r.inst_outputs = 1 /\ is_comparator r.inst_opcode /\
    LENGTH p.inst_outputs = 1 /\ LENGTH p.inst_operands = 2 /\ is_comparator p.inst_opcode` by
    simp[Abbr `p`, Abbr `r`, ao_resolve_iszero_inst_fields, ao_pre_flip_inst_shape] >>
  `r.inst_outputs <> [] /\ p.inst_outputs <> []` by (PURE_REWRITE_TAC [GSYM LENGTH_NIL] >> asm_simp_tac bool_ss [DECIDE ``(1:num) <> 0``]) >>
  `r.inst_opcode <> ASSIGN /\ r.inst_opcode <> PHI /\ r.inst_opcode <> PARAM /\
    ao_opt_producer dfg r = NONE /\ ao_peephole_inst dfg ra lbl idx fr p = ao_opt_comparator dfg ra lbl idx fr p` by
    (fs[is_comparator_def] >> rpt (first_x_assum DISJ_CASES_TAC) >> simp[ao_opt_producer_def, ao_peephole_inst_def]) >>
  simp_tac bool_ss [ao_transform_inst_def, LET_THM] >>
  qpat_assum `Abbrev (r = _)` (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_assum `Abbrev (p = _)` (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  asm_simp_tac (srw_ss()) [LET_THM] >>
  `?a b. p.inst_operands = [a;b]` by
    (Cases_on `p.inst_operands` >> fs[] >> Cases_on `t` >> fs[]) >>
  simp[ao_opt_comparator_def] >> Cases_on `a = b` >>
  simp[ao_post_flip_result_def, inst_wf_def, ao_post_flip_inst_shape] >>
  Cases_on `ao_opt_cmp_range ra lbl idx p (p.inst_opcode = GT \/ p.inst_opcode = SGT)
    (p.inst_opcode = SGT \/ p.inst_opcode = SLT)` >>
  simp[ao_post_flip_result_def, inst_wf_def, ao_post_flip_inst_shape] >>
  Cases_on `fr "not"` >> Cases_on `fr "xor"` >> Cases_on `fr "iz"` >>
  pairarg_tac >> simp[] >>
  rpt (IF_CASES_TAC >> simp[ao_cmp_prefer_iz_zero_def, ao_cmp_prefer_iz_max_def, ao_cmp_prefer_iz_general_def,
     ao_post_flip_result_def, inst_wf_def, ao_post_flip_inst_shape]) >>
  Cases_on `p.inst_opcode` >> fs[is_comparator_def]
QED

Theorem ao_peephole_scalar_wf:
  inst_wf p /\
  MEM p.inst_opcode
    [SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND; MUL;
     Div; SDIV; Mod; SMOD; OR; EQ] ==>
  EVERY inst_wf (ao_peephole_inst dfg ra lbl idx fr p)
Proof
  strip_tac >>
  `?a b x. p.inst_operands = [a;b] /\ p.inst_outputs = [x]` by
    (qpat_x_assum `MEM p.inst_opcode _` mp_tac >> simp[] >> strip_tac >>
     fs[inst_wf_def, LENGTH_EQ_NUM_compute]) >>
  Cases_on `fr "not"` >> Cases_on `fr "xor"` >>
  qpat_x_assum `MEM p.inst_opcode _` mp_tac >> simp[] >> strip_tac >>
  asm_simp_tac (srw_ss()) [ao_peephole_inst_def, LET_THM, ao_opt_shift_def,
     ao_opt_signextend_def, ao_opt_exp_def, ao_opt_addsub_def, ao_opt_and_def,
     ao_opt_muldiv_def, ao_opt_or_def, ao_opt_eq_def] >>>
  SPLIT_LT 4 (ALLGOALS (rpt (CASE_TAC >> asm_simp_tac (srw_ss()) [inst_wf_def])), ALL_LT) >>>
  SPLIT_LT 4 (ALLGOALS (rpt (CASE_TAC >> asm_simp_tac (srw_ss()) [inst_wf_def])), ALL_LT) >>>
  SPLIT_LT 4 (ALLGOALS (rpt (CASE_TAC >> asm_simp_tac (srw_ss()) [inst_wf_def])), ALL_LT) >>
  rpt (CASE_TAC >> asm_simp_tac (srw_ss()) [inst_wf_def])
QED

Theorem ao_expand_insts_well_formed:
  (!i. MEM i insts ==>
    f i <> [] /\
    EVERY (\j. (j.inst_opcode = PHI <=> i.inst_opcode = PHI) /\
               (is_terminator j.inst_opcode = is_terminator i.inst_opcode)) (f i) /\
    (is_terminator i.inst_opcode ==> f i = [i])) /\
  bb_well_formed (bb with bb_instructions := insts) ==>
  bb_well_formed (bb with bb_instructions := FLAT (MAP f insts))
Proof
  Induct_on `insts`
  >- simp[bb_well_formed_def] >>
  rpt strip_tac >>
  Cases_on `insts = []`
  >- (gvs[bb_well_formed_def] >> metis_tac[]) >>
  gvs[ao_bb_cons_well_formed] >>
  (`bb_well_formed (bb with bb_instructions := FLAT (MAP f insts))` by metis_tac[] >>
   simp[] >> irule ao_bb_prefix_well_formed >> simp[] >>
   conj_tac
   >- (gvs[EVERY_MEM] >> metis_tac[]) >>
   Cases_on `h.inst_opcode = PHI`
   >- (disj1_tac >> gvs[EVERY_MEM] >> metis_tac[]) >>
   disj2_tac >>
   gvs[EVERY_FLAT, EVERY_MAP, EVERY_MEM] >>
   metis_tac[])
QED

(* The wide form: a terminator may be rewritten, not only kept. *)
Theorem ao_expand_insts_well_formed_wide:
  (!i. MEM i insts ==>
    f i <> [] /\
    EVERY (\j. (j.inst_opcode = PHI <=> i.inst_opcode = PHI) /\
               (is_terminator j.inst_opcode = is_terminator i.inst_opcode)) (f i) /\
    (is_terminator i.inst_opcode ==> LENGTH (f i) = 1)) /\
  bb_well_formed (bb with bb_instructions := insts) ==>
  bb_well_formed (bb with bb_instructions := FLAT (MAP f insts))
Proof
  Induct_on `insts`
  >- simp[bb_well_formed_def] >>
  rpt strip_tac >>
  Cases_on `insts = []`
  >- (gvs[bb_well_formed_def] >>
      `LENGTH (f h) = 1` by metis_tac[] >>
      gvs[LENGTH_EQ_1, bb_well_formed_def]) >>
  gvs[ao_bb_cons_well_formed] >>
  (`bb_well_formed (bb with bb_instructions := FLAT (MAP f insts))` by metis_tac[] >>
   simp[] >> irule ao_bb_prefix_well_formed >> simp[] >>
   conj_tac
   >- (gvs[EVERY_MEM] >> metis_tac[]) >>
   Cases_on `h.inst_opcode = PHI`
   >- (disj1_tac >> gvs[EVERY_MEM] >> metis_tac[]) >>
   disj2_tac >> gvs[EVERY_FLAT, EVERY_MAP, EVERY_MEM] >>
   metis_tac[])
QED

Theorem ao_expand_insts_last:
  insts <> [] /\ is_terminator (LAST insts).inst_opcode /\
  (!i. MEM i insts ==> f i <> [] /\ (is_terminator i.inst_opcode ==> f i = [i])) ==>
  FLAT (MAP f insts) <> [] /\ LAST (FLAT (MAP f insts)) = LAST insts
Proof
  Induct_on `insts` >> simp[] >> rpt strip_tac >>
  Cases_on `insts = []`
  >- (gvs[] >> metis_tac[]) >>
  gvs[LAST_DEF] >>
  `FLAT (MAP f insts) <> [] /\ LAST (FLAT (MAP f insts)) = LAST insts` by metis_tac[] >>
  Cases_on `FLAT (MAP f insts)` >> gvs[LAST_APPEND_CONS]
QED

Theorem ao_cmp_flip_apply_block_structure:
  bb_well_formed bb /\
  (!i. MEM i bb.bb_instructions ==>
    (!opc w op. ALOOKUP flips i.inst_id = SOME (opc,w,op) ==>
      is_comparator i.inst_opcode /\ is_comparator opc) /\
    (MEM i.inst_id removes ==> i.inst_opcode = ISZERO) /\
    (!out id v. ALOOKUP named i.inst_id = SOME (out,id,v) ==> i.inst_opcode = ASSERT)) ==>
  bb_well_formed (bb with bb_instructions :=
    FLAT (MAP (ao_cmp_flip_apply_inst flips removes named) bb.bb_instructions)) /\
  bb_succs (bb with bb_instructions :=
    FLAT (MAP (ao_cmp_flip_apply_inst flips removes named) bb.bb_instructions)) = bb_succs bb
Proof
  strip_tac >>
  `!i. MEM i bb.bb_instructions ==>
    ao_cmp_flip_apply_inst flips removes named i <> [] /\
    EVERY (\j. (j.inst_opcode = PHI <=> i.inst_opcode = PHI) /\
      (is_terminator j.inst_opcode = is_terminator i.inst_opcode) /\
      get_successors j = get_successors i) (ao_cmp_flip_apply_inst flips removes named i) /\
    (is_terminator i.inst_opcode ==> ao_cmp_flip_apply_inst flips removes named i = [i])`
    by (gen_tac >> disch_tac >>
        first_x_assum drule >> strip_tac >>
        irule ao_cmp_flip_apply_inst_structure >> simp[]) >>
  conj_tac
  >- (irule ao_expand_insts_well_formed >> simp[] >>
      gvs[EVERY_MEM] >> metis_tac[]) >>
  `bb.bb_instructions <> [] /\ is_terminator (LAST bb.bb_instructions).inst_opcode`
    by gvs[bb_well_formed_def] >>
  `FLAT (MAP (ao_cmp_flip_apply_inst flips removes named) bb.bb_instructions) <> [] /\
   LAST (FLAT (MAP (ao_cmp_flip_apply_inst flips removes named) bb.bb_instructions)) =
   LAST bb.bb_instructions` by
    (irule ao_expand_insts_last >> simp[] >> metis_tac[]) >>
  simp[bb_succs_def] >>
  Cases_on `bb.bb_instructions` >> gvs[] >>
  Cases_on `FLAT (MAP (ao_cmp_flip_apply_inst flips removes named) (h::t))` >> gvs[]
QED

Theorem ao_cmp_flip_apply_fn_well_formed:
  wf_function fn /\ EVERY (\i. i.inst_id < n) (fn_insts fn) /\
  ALL_DISTINCT (MAP (\(a,out,id,v). id) named) /\
  EVERY (\(a,out,id,v). n <= id) named /\
  (!i. MEM i (fn_insts fn) ==>
    (!opc w op. ALOOKUP flips i.inst_id = SOME (opc,w,op) ==>
      is_comparator i.inst_opcode /\ is_comparator opc) /\
    (MEM i.inst_id removes ==> i.inst_opcode = ISZERO) /\
    (!out id v. ALOOKUP named i.inst_id = SOME (out,id,v) ==> i.inst_opcode = ASSERT)) ==>
  wf_function (ao_cmp_flip_apply_fn flips removes named fn)
Proof
  strip_tac >>
  `!bb. MEM bb fn.fn_blocks ==>
    bb_well_formed (bb with bb_instructions :=
      FLAT (MAP (ao_cmp_flip_apply_inst flips removes named) bb.bb_instructions)) /\
    bb_succs (bb with bb_instructions :=
      FLAT (MAP (ao_cmp_flip_apply_inst flips removes named) bb.bb_instructions)) = bb_succs bb` by
    (gen_tac >> disch_tac >> irule ao_cmp_flip_apply_block_structure >>
     reverse conj_tac >- metis_tac[wf_function_def] >>
     gen_tac >> disch_tac >> first_x_assum irule >>
     simp[fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  gvs[wf_function_def, fn_labels_def, fn_has_entry_def] >>
  simp[ao_cmp_flip_apply_fn_def, wf_function_def, fn_labels_def,
       fn_has_entry_def, MAP_MAP_o, combinTheory.o_DEF, MEM_MAP] >>
  conj_tac >- (rpt strip_tac >> gvs[] >> metis_tac[]) >>
  conj_tac
  >- (gvs[fn_succs_closed_def, fn_labels_def] >>
      simp[MEM_MAP, MAP_MAP_o, combinTheory.o_DEF] >>
      rpt strip_tac >> gvs[] >>
      `MEM succ (MAP (\bb. bb.bb_label) fn.fn_blocks)` by metis_tac[] >>
      gvs[MEM_MAP] >>
      qexists `bb with bb_instructions :=
        FLAT (MAP (ao_cmp_flip_apply_inst flips removes named) bb.bb_instructions)` >>
      simp[] >> metis_tac[]) >>
  `!bbs. fn_insts_blocks (MAP (\bb. bb with bb_instructions :=
      FLAT (MAP (ao_cmp_flip_apply_inst flips removes named) bb.bb_instructions)) bbs) =
    FLAT (MAP (ao_cmp_flip_apply_inst flips removes named) (fn_insts_blocks bbs))` by
    (Induct >> simp[fn_insts_blocks_def, MAP_APPEND, FLAT_APPEND]) >>
  gvs[ao_fn_inst_ids_distinct_alt, fn_insts_def] >>
  irule ao_cmp_flip_apply_insts_distinct >> simp[] >> metis_tac[]
QED

Theorem ao_cmp_flip_function_supply_well_formed:
  wf_function fn /\ EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn) /\
  set insts SUBSET set (fn_insts fn) /\
  ao_cmp_flip_function_supply (dfg_build_function fn) s insts fn = (fn',s') ==>
  wf_function fn'
Proof
  strip_tac >>
  Cases_on `ao_cmp_flip_scan (dfg_build_function fn) insts` >>
  PairCases_on `r` >>
  gvs[ao_cmp_flip_function_supply_def] >>
  Cases_on `NULL q` >> gvs[] >>
  Cases_on `ao_name_inserts_supply s r1` >> gvs[] >>
  rename1 `ao_name_inserts_supply s inserts = (named,s')` >>
  drule ao_name_inserts_supply_numeric >> strip_tac >>
  `fn_inst_ids_distinct fn` by gvs[wf_function_def] >>
  drule_all ao_cmp_flip_scan_lookup_safety >> strip_tac >>
  `EVERY (\i. MEM i (fn_insts fn)) insts` by fs[EVERY_MEM, SUBSET_DEF] >>
  drule_all ao_cmp_flip_scan_provenance >> strip_tac >>
  irule ao_cmp_flip_apply_fn_well_formed >>
  reverse conj_tac
  >- (simp[] >> qexists `s.irs_next_inst` >>
      gvs[EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[]) >>
  gen_tac >> disch_tac >>
  conj_tac >- metis_tac[] >>
  conj_tac >- metis_tac[] >>
  rpt strip_tac >> drule_all ao_name_inserts_supply_lookup_key >>
  simp[MEM_MAP, pairTheory.EXISTS_PROD] >> strip_tac >>
  gvs[EVERY_MEM, pairTheory.FORALL_PROD] >>
  metis_tac[ao_fn_inst_id_injective]
QED

Theorem ao_cmp_flip_function_supply_successors:
  fn_inst_ids_distinct fn /\ set insts SUBSET set (fn_insts fn) /\
  ao_cmp_flip_function_supply (dfg_build_function fn) s insts fn = (fn',s') ==>
  MAP (\bb. (bb.bb_label,bb_succs bb)) fn'.fn_blocks =
  MAP (\bb. (bb.bb_label,bb_succs bb)) fn.fn_blocks
Proof
  strip_tac >> drule algebraicOptSsaCmpProofsTheory.ao_cmp_flip_function_supply_cases >> strip_tac >- gvs[] >>
  drule_all ao_cmp_flip_scan_lookup_safety >> strip_tac >>
  simp[MAP_MAP_o, combinTheory.o_DEF, MAP_EQ_f] >> rpt strip_tac >>
  rename1 `MEM bb fn.fn_blocks` >>
  `!b. bb_succs b = if b.bb_instructions = [] then [] else
         REVERSE (nub (get_successors (LAST b.bb_instructions)))` by
    (gen_tac >> Cases_on `b.bb_instructions` >> simp[bb_succs_def]) >>
  qspec_then `bb.bb_instructions` strip_assume_tac SNOC_CASES >- simp[] >>
  rename1 `bb.bb_instructions = SNOC last front` >>
  `MEM last (fn_insts fn)` by
    metis_tac[venomFnInstsProofsTheory.MEM_fn_insts, SNOC_APPEND, MEM_APPEND, MEM] >>
  qabbrev_tac `out = ao_cmp_flip_apply_inst flips removes named last` >>
  `out <> [] /\ EVERY (\j. get_successors j = get_successors last) out` by
    (mp_tac (Q.INST [`inst` |-> `last`] ao_cmp_flip_apply_inst_structure) >>
     simp[Abbr `out`, EVERY_MEM] >> impl_tac >-
       (conj_tac >- metis_tac[] >> rpt strip_tac >>
        drule_all ao_name_inserts_supply_lookup_key >> strip_tac >>
        Cases_on `ALOOKUP inserts last.inst_id` >> fs[ALOOKUP_NONE] >>
        PairCases_on `x` >> metis_tac[]) >> metis_tac[]) >>
  simp[SNOC_APPEND, MAP_APPEND, FLAT_APPEND] >>
  qpat_assum `Abbrev (out = _)` (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  fs[rich_listTheory.LAST_APPEND_NOT_NIL, EVERY_MEM] >> metis_tac[rich_listTheory.LAST_MEM]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  strip_tac >>
  `bb.bb_instructions <> []` by fs[bb_well_formed_def] >>
  drule_all ao_transform_block_supply_last >> strip_tac >>
  Cases_on `ao_transform_insts_supply dfg ra bb.bb_label targets s 0
    bb.bb_instructions` >>
  gvs[ao_transform_block_supply_def, bb_well_formed_def] >>
  gvs[ao_last_only_front] >>
  conj_tac >- metis_tac[ao_transform_insts_supply_front] >>
  metis_tac[ao_transform_insts_supply_phi_prefix]
QED
*)
Theorem ao_transform_block_supply_well_formed:
  fn_inst_ids_distinct fn /\
  EVERY bb_well_formed fn.fn_blocks /\
  ao_visit ra targets (fn,s) p = (fn',s') ==>
  EVERY bb_well_formed fn'.fn_blocks
Proof
  strip_tac >> PairCases_on `p` >> Cases_on `FIND (\i. i.inst_id = p2) (fn_insts fn)`
  >- gvs[ao_visit_def] >> rename1 `FIND _ _ = SOME i` >>
  Cases_on `ao_alloc_fresh s` >> rename1 `ao_alloc_fresh s = (fr,t)` >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function fn) targets` >>
  qabbrev_tac `dfg = dfg_build_function (ao_put p2 [ao_resolve_iszero_inst live i] fn)` >>
  qabbrev_tac `out = ao_transform_inst dfg ra p0 p1 live fr i` >>
  qabbrev_tac `mid = ao_put p2 out fn` >>
  `p2 = i.inst_id` by (drule venomInstTheory.FIND_P >> simp[]) >>
  `EVERY bb_well_formed mid.fn_blocks` by
    (simp[Abbr `mid`, ao_put_def, EVERY_MEM, MEM_MAP, PULL_EXISTS] >> rpt strip_tac >> gvs[] >>
     irule ao_expand_insts_well_formed_wide >> fs[EVERY_MEM] >> rpt gen_tac >> strip_tac >>
     Cases_on `i'.inst_id = i.inst_id` >> simp[] >> `i' = i` by
       (irule ao_fn_inst_id_injective >> simp[] >> qexists_tac `fn` >>
        drule venomInstTheory.FIND_MEM >> fs[fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
     gvs[Abbr `out`] >> Cases_on `is_terminator i.inst_opcode \/ i.inst_opcode = PHI`
     >- gvs[ao_transform_inst_control_owner, ao_resolve_iszero_inst_fields] >>
     gvs[] >> drule_all ao_transform_inst_noncontrol >> simp[EVERY_MEM] >> metis_tac[]) >>
  Cases_on `is_comparator i.inst_opcode`
  >- (`ao_cmp_flip_function_supply dfg t out mid = (fn',s')` by
        fs[ao_visit_def, LET_THM, Abbr `mid`, Abbr `out`, Abbr `dfg`, Abbr `live`] >>
      `ao_cmp_flip_function_supply (dfg_build_function mid) t out mid = (fn',s')` by
        metis_tac[algebraicOptCmpScanProofsTheory.ao_visit_flip_dfg, markerTheory.Abbrev_def] >>
      Cases_on `ao_cmp_flip_scan (dfg_build_function mid) out` >> PairCases_on `r` >>
      Cases_on `NULL q` >- gvs[ao_cmp_flip_function_supply_def] >>
      `?u. out = [u] /\ u.inst_id = i.inst_id` by
        (Cases_on `q` >> fs[] >> PairCases_on `h` >>
         `MEM (h0,h1,h2,h3) ((h0,h1,h2,h3)::t')` by simp[] >> drule_all algebraicOptCmpScanProofsTheory.ao_cmp_flip_scan_flip_origin >> strip_tac >>
         `out = [inst]` by fs[Abbr `out`, ao_transform_inst_comparator_singleton] >>
         `ao_rewrite_layout i fr out` by (qpat_assum `Abbrev (out = _)` (PURE_REWRITE_TAC o single o REWRITE_RULE [markerTheory.Abbrev_def]) >> drule ao_alloc_fresh_props >> simp[ao_transform_inst_layout]) >>
         qexists_tac `inst` >> gvs[ao_rewrite_layout_def]) >>
      `fn_insts mid = MAP (\j. if j.inst_id = i.inst_id then u else j) (fn_insts fn)` by
        (simp[Abbr `mid`, ao_put_def, fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat, MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF] >>
         AP_TERM_TAC >> irule MAP_CONG >> simp[] >> rpt strip_tac >> qabbrev_tac `xs = x.bb_instructions` >> pop_assum kall_tac >> Induct_on `xs` >> simp[] >> gen_tac >> CASE_TAC >> simp[]) >>
      `fn_inst_ids_distinct mid /\ set out SUBSET set (fn_insts mid)` by
        (drule venomInstTheory.FIND_MEM >> fs[ao_fn_inst_ids_distinct_alt, MEM_MAP, MAP_MAP_o, combinTheory.o_DEF, COND_RAND] >>
         strip_tac >> conj_tac >- (`MAP (\j. if j.inst_id = i.inst_id then i.inst_id else j.inst_id) (fn_insts fn) = MAP (\j. j.inst_id) (fn_insts fn)` by (irule MAP_CONG >> simp[] >> rw[]) >> simp[]) >>
         qexists_tac `i` >> simp[]) >>
      qpat_x_assum `fn_insts mid = _` kall_tac >> drule_all ao_cmp_flip_scan_lookup_safety >> strip_tac >>
      Cases_on `ao_name_inserts_supply t r1` >> gvs[ao_cmp_flip_function_supply_def, ao_cmp_flip_apply_fn_def, EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
      rpt strip_tac >> gvs[] >> irule (DISCH_ALL (cj 1 (UNDISCH ao_cmp_flip_apply_block_structure))) >>
      fs[] >> rpt strip_tac >> imp_res_tac venomFnInstsProofsTheory.MEM_fn_insts >> res_tac >> drule_all ao_name_inserts_supply_lookup_key >> Cases_on `ALOOKUP r1 i'.inst_id` >- fs[ALOOKUP_NONE] >> strip_tac >> rename1 `ALOOKUP r1 _ = SOME entry` >> PairCases_on `entry` >> res_tac) >>
  `live = ao_live_targets (dfg_build_function fn) targets` by simp[Abbr `live`] >> drule_all ao_visit_one_put >> disch_then (qspecl_then [`ra`,`p0`,`p1`] assume_tac) >> gvs[Abbr `live`, Abbr `dfg`, Abbr `out`, Abbr `mid`]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Induct >> simp[Once ao_transform_blocks_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `ao_transform_block_supply dfg ra targets s h` >>
  rename1 `ao_transform_block_supply dfg ra targets s h = (bb,s1)` >>
  Cases_on `ao_transform_blocks_supply dfg ra targets s1 bbs` >>
  gvs[Once ao_transform_blocks_supply_def] >>
  metis_tac[ao_transform_block_supply_well_formed]
QED
*)
Theorem ao_transform_blocks_supply_well_formed:
  fn_inst_ids_distinct fn /\
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn) /\
  EVERY bb_well_formed fn.fn_blocks /\
  FOLDL (ao_visit ra targets) (fn,s) ps = (fn',s') ==>
  EVERY bb_well_formed fn'.fn_blocks
Proof
  strip_tac >>
  mp_tac (Q.INST [`ra` |-> `ra`, `targets` |-> `targets`, `Q` |->
    `\ps f t. EVERY bb_well_formed f.fn_blocks`]
    (Q.SPECL [`ps`, `fn`, `s`, `fn'`, `s'`] ao_fold_ids)) >>
  simp[] >> impl_tac >- (rpt strip_tac >> drule_all ao_transform_block_supply_well_formed >> simp[]) >>
  simp[]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Cases_on `ao_transform_insts_supply dfg ra bb.bb_label targets s 0
    bb.bb_instructions` >>
  gvs[ao_transform_block_supply_def] >> strip_tac >> gvs[] >>
  drule ao_transform_insts_supply_nonempty >> strip_tac >>
  Cases_on `bb.bb_instructions = []` >> gvs[bb_succs_def] >>
  drule_all ao_transform_insts_supply_successors >> strip_tac >>
  Cases_on `q` >> Cases_on `bb.bb_instructions` >> gvs[]
QED
*)
Theorem ao_transform_block_supply_successors:
  fn_inst_ids_distinct fn /\
  (!v chain op. MEM (v,chain) targets /\ MEM op chain ==>
     ~is_label_operand op) /\
  ao_visit ra targets (fn,s) p = (fn',s') ==>
  MAP (\bb. (bb.bb_label,bb_succs bb)) fn'.fn_blocks =
  MAP (\bb. (bb.bb_label,bb_succs bb)) fn.fn_blocks
Proof
  `!bb f. (!i. MEM i bb.bb_instructions ==> f i <> [] /\
           get_successors (LAST (f i)) = get_successors i) ==>
    bb_succs (bb with bb_instructions := FLAT (MAP f bb.bb_instructions)) = bb_succs bb` by
    (`!b. bb_succs b = if b.bb_instructions = [] then [] else
          REVERSE (nub (get_successors (LAST b.bb_instructions)))` by
       (gen_tac >> Cases_on `b.bb_instructions` >> simp[bb_succs_def]) >>
     rpt gen_tac >> qspec_then `bb.bb_instructions` strip_assume_tac SNOC_CASES
     >- simp[] >>
     simp[SNOC_APPEND, MAP_APPEND, FLAT_APPEND, MEM_APPEND] >> strip_tac >>
     first_x_assum (qspec_then `x` mp_tac) >> simp[] >> strip_tac >> simp[rich_listTheory.LAST_APPEND_NOT_NIL]) >>
  strip_tac >> PairCases_on `p` >> Cases_on `FIND (\i. i.inst_id = p2) (fn_insts fn)`
  >- gvs[ao_visit_def] >> rename1 `FIND _ _ = SOME i` >>
  Cases_on `ao_alloc_fresh s` >> rename1 `ao_alloc_fresh s = (fr,t)` >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function fn) targets` >>
  qabbrev_tac `d = dfg_build_function (ao_put p2 [ao_resolve_iszero_inst live i] fn)` >>
  qabbrev_tac `out = ao_transform_inst d ra p0 p1 live fr i` >>
  qabbrev_tac `mid = ao_put p2 out fn` >>
  `p2 = i.inst_id` by (drule FIND_P >> simp[]) >>
  `MAP (\bb. (bb.bb_label,bb_succs bb)) mid.fn_blocks =
    MAP (\bb. (bb.bb_label,bb_succs bb)) fn.fn_blocks` by
    (simp[Abbr `mid`, ao_put_def, MAP_MAP_o, combinTheory.o_DEF] >>
     irule MAP_CONG >> simp[] >> rpt strip_tac >> first_x_assum irule >>
     gen_tac >> strip_tac >> Cases_on `i'.inst_id = i.inst_id` >> simp[] >>
     `i' = i` by (irule ao_fn_inst_id_injective >> simp[] >> qexists_tac `fn` >>
       drule venomInstTheory.FIND_MEM >> metis_tac[venomFnInstsProofsTheory.MEM_fn_insts]) >>
     simp[Abbr `out`, ao_transform_inst_nonempty] >> irule ao_transform_inst_successors >>
     simp[Abbr `live`] >> rpt strip_tac >> drule_then assume_tac ALOOKUP_MEM >> fs[ao_live_targets_def, MEM_FILTER] >> res_tac) >>
  Cases_on `~is_comparator i.inst_opcode` >-
    (mp_tac (Q.INST [`g` |-> `fn`, `supply` |-> `s`, `supply' ` |-> `t`, `id` |-> `p2`,
        `lbl` |-> `p0`, `idx` |-> `p1`] ao_visit_one_put) >>
     gvs[Abbr `mid`, Abbr `out`, Abbr `d`, Abbr `live`]) >>
  `ao_cmp_flip_function_supply (dfg_build_function mid) t out mid = (fn',s')` by
    (fs[ao_visit_def, LET_THM, Abbr `mid`] >> metis_tac[algebraicOptCmpScanProofsTheory.ao_visit_flip_dfg, markerTheory.Abbrev_def]) >>
  Cases_on `ao_cmp_flip_scan (dfg_build_function mid) out` >> PairCases_on `r` >>
  Cases_on `NULL q` >- gvs[ao_cmp_flip_function_supply_def] >>
  `?u. out = [u] /\ u.inst_id = i.inst_id` by
    (Cases_on `q` >> fs[] >> PairCases_on `h` >>
     `MEM (h0,h1,h2,h3) ((h0,h1,h2,h3)::t')` by simp[] >> drule_all algebraicOptCmpScanProofsTheory.ao_cmp_flip_scan_flip_origin >> strip_tac >>
     `out = [inst]` by fs[Abbr `out`, ao_transform_inst_comparator_singleton] >>
     `ao_rewrite_layout i fr out` by metis_tac[ao_alloc_fresh_props, ao_transform_inst_layout, markerTheory.Abbrev_def] >>
     qexists_tac `inst` >> gvs[ao_rewrite_layout_def]) >>
  `fn_insts mid = MAP (\j. if j.inst_id = i.inst_id then u else j) (fn_insts fn)` by
    (simp[Abbr `mid`, ao_put_def, fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat, MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF] >>
     AP_TERM_TAC >> irule MAP_CONG >> simp[] >> rpt strip_tac >> qabbrev_tac `xs = x.bb_instructions` >>
     pop_assum kall_tac >> Induct_on `xs` >> simp[] >> gen_tac >> CASE_TAC >> simp[]) >>
  `MAP (\j. j.inst_id) (fn_insts mid) = MAP (\j. j.inst_id) (fn_insts fn)` by
    (simp[MAP_MAP_o, combinTheory.o_DEF, MAP_EQ_f] >> rw[]) >>
  `set out SUBSET set (fn_insts mid)` by
    (drule FIND_P >> drule venomInstTheory.FIND_MEM >> fs[SUBSET_DEF, MEM_MAP] >> metis_tac[]) >>
  `fn_inst_ids_distinct mid` by fs[ao_fn_inst_ids_distinct_alt] >>
  drule_all ao_cmp_flip_function_supply_successors >> simp[]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  Induct >> simp[Once ao_transform_blocks_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `ao_transform_block_supply dfg ra targets s h` >>
  rename1 `ao_transform_block_supply dfg ra targets s h = (bb,s1)` >>
  Cases_on `ao_transform_blocks_supply dfg ra targets s1 bbs` >>
  gvs[Once ao_transform_blocks_supply_def] >>
  metis_tac[ao_transform_block_supply_successors, ao_transform_block_supply_label]
QED
*)
Theorem ao_transform_blocks_supply_successors:
  fn_inst_ids_distinct fn /\
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn) /\
  (!v chain op. MEM (v,chain) targets /\ MEM op chain ==>
     ~is_label_operand op) /\
  FOLDL (ao_visit ra targets) (fn,s) ps = (fn',s') ==>
  MAP (\bb. (bb.bb_label,bb_succs bb)) fn'.fn_blocks =
  MAP (\bb. (bb.bb_label,bb_succs bb)) fn.fn_blocks
Proof
  strip_tac >>
  mp_tac (Q.INST [`ra` |-> `ra`, `targets` |-> `targets`, `Q` |->
    `\p f t. MAP (\bb. (bb.bb_label,bb_succs bb)) f.fn_blocks = MAP (\bb. (bb.bb_label,bb_succs bb)) fn.fn_blocks`]
    (Q.SPECL [`ps`, `fn`, `s`, `fn'`, `s'`] ao_fold_ids)) >>
  simp[] >> impl_tac >- (rpt strip_tac >> drule_all ao_transform_block_supply_successors >> simp[]) >>
  simp[]
QED

Theorem ao_main_function_successors:
  !fn fn0 sup mid sup1.
    fn_inst_ids_distinct fn /\
    EVERY (\i. i.inst_id < sup.irs_next_inst) (fn_insts fn) /\
    EVERY o2_label_positions_ok (fn_insts fn) /\
    fn0 = fn with fn_blocks :=
      MAP (\bb. bb with bb_instructions :=
        MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks /\
    FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets fn0))
      (fn0,sup) (ao_places fn0) = (mid,sup1) ==>
    MAP (\bb. (bb.bb_label,bb_succs bb)) mid.fn_blocks =
    MAP (\bb. (bb.bb_label,bb_succs bb)) fn.fn_blocks
Proof
  map_every qx_gen_tac [`fn`, `fn0`, `s0`, `mid`, `s1`] >> strip_tac >>
  drule ao_offset_function_ids_outputs >> strip_tac >>
  `fn_inst_ids_distinct fn0` by fs[ao_fn_inst_ids_distinct_alt] >>
  `EVERY (\i. i.inst_id < s0.irs_next_inst) (fn_insts fn0)` by
    (qpat_x_assum `MAP _ (fn_insts fn0) = _`
       (mp_tac o AP_TERM ``EVERY (\id. id < s0.irs_next_inst)``) >>
     simp[EVERY_MAP, combinTheory.o_DEF]) >>
  drule_all ao_offset_function_label_contract >>
  disch_then (assume_tac o cj 1) >>
  `!v chain op. MEM (v,chain) (ao_compute_fn_iszero_targets fn0) /\ MEM op chain ==>
    ~is_label_operand op` by
    (simp[ao_compute_fn_iszero_targets_def] >>
     mp_tac (Q.INST [`P` |-> `\op. ~is_label_operand op`, `insts` |-> `fn_insts fn0`]
       ao_compute_iszero_targets_member_property) >>
     impl_tac
     >- (simp[EVERY_MEM, combinTheory.o_DEF, is_label_operand_def] >> rpt strip_tac >>
         rename1 `inst.inst_opcode = ISZERO` >>
         `o2_label_positions_ok inst` by metis_tac[EVERY_MEM] >>
         qpat_x_assum `o2_label_positions_ok inst` mp_tac >>
         simp[Once o2_label_positions_ok_def] >>
         simp[Once label_positions_ok_def] >>
         rpt (CASE_TAC >> gvs[]) >>
         simp[EXISTS_MEM, combinTheory.o_DEF] >> metis_tac[]) >>
     simp[EVERY_MEM] >> metis_tac[]) >>
  drule_all ao_transform_blocks_supply_successors >> strip_tac >>
  gvs[MAP_MAP_o, combinTheory.o_DEF, ao_offset_block_successors]
QED

Theorem ao_main_function_wf_and_bound:
  !fn fn0 s mid s1.
    wf_function fn /\
    EVERY o2_label_positions_ok (fn_insts fn) /\
    ir_supply_covers_fn s fn /\
    fn0 = fn with fn_blocks :=
      MAP (\bb. bb with bb_instructions :=
        MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks /\
    FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets fn0))
      (fn0,s) (ao_places fn0) = (mid,s1) ==>
    wf_function mid /\
    EVERY (\i. i.inst_id < s1.irs_next_inst) (fn_insts mid)
Proof
  map_every qx_gen_tac [`fn`, `fn0`, `s`, `mid`, `s1`] >> strip_tac >>
  drule ao_initial_inst_id_bound >> strip_tac >>
  drule ao_initial_inst_ids_distinct >> strip_tac >>
  drule ao_offset_function_ids_outputs >> strip_tac >>
  `EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn0)` by
    (qpat_x_assum `MAP _ (fn_insts fn0) = _`
       (mp_tac o AP_TERM ``EVERY (\id. id < s.irs_next_inst)``) >>
     simp[EVERY_MAP, combinTheory.o_DEF]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn0))` by simp[] >>
  `fn_inst_ids_distinct fn0` by fs[ao_fn_inst_ids_distinct_alt] >>
  drule_all ao_transform_blocks_supply_bound >> strip_tac >>
  drule_all ao_transform_blocks_supply_distinct_ids >> strip_tac >>
  drule_all ao_main_function_labels >> strip_tac >>
  `fn_inst_ids_distinct fn` by fs[wf_function_def] >>
  drule_all ao_main_function_successors >> strip_tac >>
  `EVERY bb_well_formed fn0.fn_blocks` by
    (gvs[EVERY_MEM, MEM_MAP] >> rpt strip_tac >> gvs[] >>
     irule ao_offset_block_well_formed >> fs[wf_function_def]) >>
  drule_all ao_transform_blocks_supply_well_formed >> strip_tac >>
  `fn_succs_closed mid` by
    (fs[fn_succs_closed_def] >> rpt strip_tac >>
     `MEM (bb.bb_label,bb_succs bb)
       (MAP (\bb. (bb.bb_label,bb_succs bb)) mid.fn_blocks)` by
       (simp[MEM_MAP] >> metis_tac[]) >>
     `MEM (bb.bb_label,bb_succs bb)
       (MAP (\bb. (bb.bb_label,bb_succs bb)) fn.fn_blocks)` by gvs[] >>
     qpat_x_assum `MEM _ (MAP _ fn.fn_blocks)` mp_tac >>
     simp[MEM_MAP] >> strip_tac >> gvs[] >>
     metis_tac[wf_function_def, fn_succs_closed_def]) >>
  gvs[wf_function_def, ao_fn_inst_ids_distinct_alt, EVERY_MEM, fn_has_entry_def] >>
  Cases_on `mid.fn_blocks` >> gvs[]
QED

Theorem ao_post_flip_cmp_block_shape[local]:
  (bb_well_formed (bb with bb_instructions :=
    MAP ao_post_flip_cmp_inst bb.bb_instructions) <=> bb_well_formed bb) /\
  bb_succs (bb with bb_instructions :=
    MAP ao_post_flip_cmp_inst bb.bb_instructions) = bb_succs bb
Proof
  conj_tac
  >- (Cases_on `bb.bb_instructions = []` >>
      simp[bb_well_formed_def, ao_post_flip_cmp_inst_shape] >>
      `!i. i < LENGTH bb.bb_instructions ==>
        (is_terminator (EL i (MAP ao_post_flip_cmp_inst bb.bb_instructions)).inst_opcode =
         is_terminator (EL i bb.bb_instructions).inst_opcode) /\
        ((EL i (MAP ao_post_flip_cmp_inst bb.bb_instructions)).inst_opcode = PHI <=>
         (EL i bb.bb_instructions).inst_opcode = PHI)` by
        simp[EL_MAP, ao_post_flip_cmp_inst_shape] >>
      eq_tac >> rw[] >> metis_tac[arithmeticTheory.LESS_TRANS]) >>
  Cases_on `bb.bb_instructions` >> simp[bb_succs_def] >>
  pure_once_rewrite_tac[GSYM (CONJUNCT2 MAP)] >>
  simp[ao_post_flip_cmp_inst_shape]
QED

Theorem ao_post_flip_cmp_function_wf:
  wf_function (ao_post_flip_cmp_function fn) <=> wf_function fn
Proof
  simp[wf_function_def, ao_post_flip_cmp_function_def,
       fn_labels_def, fn_has_entry_def, fn_succs_closed_def,
       fn_inst_ids_distinct_def, MAP_MAP_o, combinTheory.o_DEF,
       ao_post_flip_cmp_inst_shape, MEM_MAP, ao_post_flip_cmp_block_shape] >>
  metis_tac[ao_post_flip_cmp_block_shape]
QED
