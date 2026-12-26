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

(* TO DELETE - it is stated over a removed definition.
Triviality ao_inst_supply_chunks:
  !insts supply idx outs supply'.
    ao_transform_insts_supply dfg ra lbl targets supply idx insts = (outs,supply') ==>
    ?chunks. outs = FLAT chunks /\ LENGTH chunks = LENGTH insts /\
      !i. i < LENGTH insts ==>
        ?fr. fr "xor" = fr "not" /\
          EL i chunks = ao_transform_inst dfg ra lbl (idx+i) targets fr (EL i insts)
Proof
  Induct_on `insts` >- simp[ao_transform_insts_supply_def] >>
  qx_gen_tac `inst` >>
  simp[ao_transform_insts_supply_def] >>
  rpt gen_tac >>
  Cases_on `ao_alloc_fresh supply` >>
  rename1 `ao_alloc_fresh supply = (fr,sup1)` >>
  Cases_on `ao_transform_insts_supply dfg ra lbl targets sup1 (SUC idx) insts` >>
  gvs[ao_transform_insts_supply_def] >>
  strip_tac >> gvs[] >>
  first_x_assum drule >> strip_tac >>
  rename1 `LENGTH segs = LENGTH insts` >>
  qexists_tac `ao_transform_inst dfg ra lbl idx targets fr inst :: segs` >>
  simp[] >> rpt strip_tac >> Cases_on `i` >> simp[]
  >- (qexists_tac `fr` >> drule ao_alloc_fresh_tags >>
      disch_then (fn th => simp[Q.SPEC `"xor"` th, Q.SPEC `"not"` th])) >>
  rename1 `SUC k < SUC (LENGTH insts)` >>
  first_x_assum (qspec_then `k` mp_tac) >> simp[ADD_CLAUSES, ADD_COMM]
QED
*)

(* TO DELETE - it is stated over a removed definition.
Triviality ao_block_supply_chunks:
  !bbs supply outs supply'.
    ALL_DISTINCT bbs /\
    ao_transform_blocks_supply dfg ra targets supply bbs = (outs,supply') ==>
    ?chunkf. outs = MAP (\bb. bb with bb_instructions := FLAT (chunkf bb)) bbs /\
      !bb. MEM bb bbs ==>
        LENGTH (chunkf bb) = LENGTH bb.bb_instructions /\
        !i. i < LENGTH bb.bb_instructions ==>
          ?fr. fr "xor" = fr "not" /\
            EL i (chunkf bb) =
              ao_transform_inst dfg ra bb.bb_label i targets fr (EL i bb.bb_instructions)
Proof
  Induct_on `bbs` >- simp[ao_transform_blocks_supply_def] >>
  qx_gen_tac `bb` >>
  simp[ao_transform_blocks_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `ao_transform_insts_supply dfg ra bb.bb_label targets supply 0 bb.bb_instructions` >>
  rename1 `ao_transform_insts_supply dfg ra bb.bb_label targets supply 0 bb.bb_instructions =
    (insts,sup1)` >>
  Cases_on `ao_transform_blocks_supply dfg ra targets sup1 bbs` >>
  gvs[ao_transform_blocks_supply_def, ao_transform_block_supply_def] >>
  first_x_assum drule >> strip_tac >>
  drule ao_inst_supply_chunks >> strip_tac >>
  rename1 `LENGTH segs = LENGTH bb.bb_instructions` >>
  qexists_tac `\block. if block = bb then segs else chunkf block` >>
  simp[] >> conj_tac
  >- (irule LIST_EQ >> simp[EL_MAP] >>
      rpt strip_tac >> rename1 `index < LENGTH bbs` >>
      `EL index bbs <> bb` by metis_tac[EL_MEM] >> simp[]) >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED
*)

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
