Theory algebraicOptWfSsa
Ancestors
  algebraicOptDefs algebraicOptChainProofs algebraicOptChainAvailabilityProofs
  algebraicOptFreshnessProofs algebraicOptMainShapeProofs
  algebraicOptChunkDominance algebraicOptSsaTransport algebraicOptShapeProofs
  arithmetic cfgWf algebraicOptSupplyProofs
  algebraicOptWfProofs algebraicOptSsaProofs passSimulationProps passTransform
  algebraicOptCmpCoherenceProofs algebraicOptCmpLayoutProofs
  algebraicOptCmpScanProofs dfgAnalysisProps passSharedDefs
  algebraicOptOffsetProofs venomWf venomInst venomFnInstsProofs list rich_list stackPlanTypes

Theorem ao_chain_available:
  !chn.
    wf_function fn /\ wf_ssa fn /\ chn <> [] /\
    ao_chain_edges (fn_insts fn) chn /\
    (!v. LAST chn = Var v ==> def_available_at fn target use_opt v) ==>
    !v. MEM (Var v) chn ==> def_available_at fn target use_opt v
Proof
  Induct_on `chn` using SNOC_INDUCT >> simp[] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `chn = []` >- gvs[] >>
  drule_all ao_chain_edges_unsnoc >> strip_tac >> gvs[] >>
  `?bp. MEM bp fn.fn_blocks /\ MEM prod bp.bb_instructions`
    by metis_tac[fn_insts_mem_block] >>
  rename1 `prod.inst_outputs = [out]` >>
  `!z. LAST chn = Var z ==> def_available_at fn target use_opt z` by
    (rpt strip_tac >> irule ao_available_through_producer >> simp[] >>
     qexistsl [`bp`,`prod`,`out`] >> simp[] >>
     fs[wf_ssa_def, def_dominates_uses_def] >>
     qpat_x_assum `!bb inst. _ ==> _` (qspecl_then [`bp`,`prod`] mp_tac) >> simp[]) >>
  rpt strip_tac >> fs[MEM_SNOC] >> metis_tac[]
QED

Theorem ao_post_flip_dominance:
  wf_function fn /\ def_dominates_uses fn ==>
  def_dominates_uses (ao_post_flip_cmp_function fn)
Proof
  strip_tac >>
  mp_tac (Q.INST [`g` |-> `ao_post_flip_cmp_inst`,
    `fn'` |-> `ao_post_flip_cmp_function fn`] instruction_map_dominance) >>
  simp[ao_post_flip_cmp_function_def, ao_post_flip_cmp_inst_shape] >>
  impl_tac >-
    (rpt strip_tac >>
     Cases_on `i.inst_operands` >> gvs[ao_post_flip_cmp_inst_def] >>
     rename1 `i.inst_operands = a::rest` >>
     Cases_on `rest` >> gvs[ao_post_flip_cmp_inst_def] >>
     rename1 `i.inst_operands = a::b::rest` >>
     Cases_on `rest` >> gvs[ao_post_flip_cmp_inst_def] >>
     Cases_on `is_lit_op a` >> Cases_on `is_lit_op b` >>
     Cases_on `is_comparator i.inst_opcode` >> gvs[is_comparator_def]) >>
  simp[]
QED

Theorem ao_cmp_chunk_use:
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn)) /\
  MEM inst (fn_insts fn) /\
  set insts SUBSET set (fn_insts fn) /\
  ao_cmp_flip_scan (dfg_build_function fn) insts = (flips,removes,inserts) /\
  ir_supply_inst_ok supply /\ ao_name_inserts_supply supply inserts = (named,supply') /\
  j < LENGTH (ao_cmp_flip_apply_inst flips removes named inst) /\
  MEM (Var v) (EL j (ao_cmp_flip_apply_inst flips removes named inst)).inst_operands ==>
  MEM (Var v) inst.inst_operands \/
  ?h. h < j /\ MEM v (EL h (ao_cmp_flip_apply_inst flips removes named inst)).inst_outputs
Proof
  strip_tac >>
  Cases_on `ALOOKUP flips inst.inst_id`
  >- (Cases_on `MEM inst.inst_id removes`
      >- gvs[ao_cmp_flip_apply_inst_def] >>
      Cases_on `ALOOKUP named inst.inst_id` >- gvs[ao_cmp_flip_apply_inst_def] >>
      rename1 `ALOOKUP named inst.inst_id = SOME insertion` >>
      PairCases_on `insertion` >>
      rename1 `ALOOKUP named inst.inst_id = SOME (out,id,z)` >>
      drule_all ao_cmp_named_lookup >> strip_tac >>
      drule_all ao_cmp_insert_lookup_cert >> strip_tac >>
      `MEM (Var out) inst.inst_operands` by
        (fs[ao_cmp_source_def] >>
         mp_tac (Q.SPECL [`fn`,`out`,`inst`] dfg_build_function_uses_sound) >>
         simp[MEM_operand_vars_eq_Var]) >>
      fs[ao_cmp_flip_apply_inst_def] >>
      `j = 0 \/ j = 1` by decide_tac >> gvs[] >>
      qexists_tac `0` >> simp[]) >>
  rename1 `ALOOKUP flips inst.inst_id = SOME action` >>
  PairCases_on `action` >> drule alistTheory.ALOOKUP_MEM >> strip_tac >>
  drule_all ao_cmp_flip_scan_flip_origin >> strip_tac >>
  rename1 `MEM producer insts` >>
  `producer = inst` by
    (irule fn_insts_id_unique >> simp[] >> qexists_tac `fn` >>
     fs[pred_setTheory.SUBSET_DEF, GSYM ao_fn_inst_ids_distinct_alt] >>
     metis_tac[]) >>
  qpat_x_assum `producer = inst` SUBST_ALL_TAC >>
  gvs[ao_cmp_flip_apply_inst_def]
QED
