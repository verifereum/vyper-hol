Theory algebraicOptWfSsa
Ancestors
  algebraicOptDefs algebraicOptChainProofs algebraicOptChainAvailabilityProofs
  algebraicOptFreshnessProofs algebraicOptMainShapeProofs
  algebraicOptChunkDominance algebraicOptSsaTransport algebraicOptShapeProofs
  arithmetic cfgWf algebraicOptSupplyProofs
  algebraicOptWfProofs algebraicOptSsaProofs passSimulationProps passTransform
  algebraicOptCmpCoherenceProofs algebraicOptCmpLayoutProofs
  algebraicOptCmpScanProofs dfgAnalysisProps passSharedDefs
  venomWf venomInst venomFnInstsProofs list rich_list stackPlanTypes

Triviality ao_chain_available:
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

Triviality ao_resolved_available:
  wf_function fn /\ wf_ssa fn /\
  (!v. op = Var v ==> def_available_at fn bb use_opt v) /\
  ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn) opc op = Var z ==>
  def_available_at fn bb use_opt z
Proof
  Cases_on `op` >> simp[ao_resolve_iszero_op_def] >>
  rename1 `ALOOKUP (ao_compute_fn_iszero_targets fn) name` >>
  Cases_on `ALOOKUP (ao_compute_fn_iszero_targets fn) name` >>
  simp[] >> rpt strip_tac >> gvs[AllCaseEqs()] >>
  fs[ao_compute_fn_iszero_targets_def] >>
  drule ao_compute_iszero_targets_witnesses >> strip_tac >>
  irule ao_chain_available >> simp[] >>
  rename1 `ao_chain_edges (fn_insts fn) operands` >>
  qexists_tac `operands` >> simp[] >> metis_tac[EL_MEM]
QED

Triviality ao_targets_label_free:
  EVERY (\i. i.inst_opcode = ISZERO ==>
      EVERY (\op. ~is_label_operand op) i.inst_operands) (fn_insts fn) ==>
  !v chain op. ALOOKUP (ao_compute_fn_iszero_targets fn) v = SOME chain /\
    MEM op chain ==> ~is_label_operand op
Proof
  simp[ao_compute_fn_iszero_targets_def] >>
  strip_tac >>
  mp_tac (Q.INST [`P` |-> `\op. ~is_label_operand op`,
    `insts` |-> `fn_insts fn`]
    ao_compute_iszero_targets_chain_property) >>
  simp[combinTheory.o_DEF, is_label_operand_def, EVERY_MEM] >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Triviality ao_resolved_phi_var:
  ?z. ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn) PHI (Var v) =
      Var z
Proof
  simp[ao_resolve_iszero_op_def, ao_compute_fn_iszero_targets_def] >>
  Cases_on `ALOOKUP (ao_compute_iszero_targets (fn_insts fn)) v` >> simp[] >>
  rename1 `ALOOKUP (ao_compute_iszero_targets (fn_insts fn)) v = SOME (chn:operand list)` >>
  drule ao_compute_iszero_targets_witnesses >> strip_tac >>
  IF_CASES_TAC >> simp[] >>
  qabbrev_tac `k = 2 - (LENGTH chn - 1) MOD 2` >>
  `(LENGTH chn - 1) MOD 2 < 2` by simp[] >>
  `0 < k /\ k < LENGTH chn` by (unabbrev_all_tac >> decide_tac) >>
  Cases_on `k` >- fs[] >>
  fs[ao_chain_edges_def] >>
  rename1 `SUC h < LENGTH chn` >> first_x_assum (qspec_then `h` mp_tac) >>
  simp[] >> metis_tac[]
QED

Triviality ao_resolved_phi_pairs:
  !ops. phi_well_formed ops ==>
    phi_well_formed
      (MAP (ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn) PHI) ops) /\
    MAP FST (phi_pairs
      (MAP (ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn) PHI) ops)) =
    MAP FST (phi_pairs ops) /\
    !pred z. MEM (pred,z) (phi_pairs
      (MAP (ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn) PHI) ops)) ==>
      ?v. MEM (pred,v) (phi_pairs ops) /\
        ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn) PHI (Var v) = Var z
Proof
  ho_match_mp_tac phi_pairs_ind >> simp[phi_well_formed_def, phi_pairs_def] >>
  rpt strip_tac >>
  rename1 `ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn) PHI (Var v)` >>
  rename1 `ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn) PHI (Label lbl)` >>
  mp_tac (Q.INST [`v` |-> `v`] ao_resolved_phi_var) >>
  strip_tac >>
  `ao_resolve_iszero_op (ao_compute_fn_iszero_targets fn) PHI (Label lbl) =
    Label lbl` by simp[ao_resolve_iszero_op_def] >>
  gvs[phi_well_formed_def,
      phi_pairs_def] >> metis_tac[]
QED

Triviality ao_resolved_phi_edges:
  wf_function fn /\ wf_ssa fn /\ inst.inst_opcode = PHI /\
  phi_edge_uses_wf fn bb inst ==>
  phi_edge_uses_wf fn bb
    (ao_resolve_iszero_inst (ao_compute_fn_iszero_targets fn) inst)
Proof
  simp[phi_edge_uses_wf_def, ao_resolve_iszero_inst_def] >>
  strip_tac >>
  drule ao_resolved_phi_pairs >> strip_tac >>
  qpat_x_assum `!fn. phi_well_formed _ /\ _` (qspec_then `fn` strip_assume_tac) >>
  simp[] >>
  conj_tac >-
    (rpt gen_tac >>
     qpat_x_assum `!pred. _ <=> _` (qspec_then `pred` mp_tac) >>
     metis_tac[MEM_MAP]) >>
  rpt strip_tac >>
  first_x_assum drule >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  qexists_tac `pred_bb` >> simp[] >>
  conj_tac >- metis_tac[pairTheory.FST] >>
  irule ao_resolved_available >> simp[] >>
  rename1 `ao_resolve_iszero_op _ PHI (Var src) = Var v` >>
  qexistsl [`Var src`,`PHI`] >> simp[]
QED

Triviality ao_main_chunk_dominance:
  wf_function fn /\ wf_ssa fn /\ all_reachable fn /\
  MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
  j < LENGTH (ao_transform_inst dfg ra bb.bb_label idx
    (ao_compute_fn_iszero_targets fn) fr inst) ==>
  if (EL j (ao_transform_inst dfg ra bb.bb_label idx
       (ao_compute_fn_iszero_targets fn) fr inst)).inst_opcode = PHI then
    phi_edge_uses_wf fn bb (EL j (ao_transform_inst dfg ra bb.bb_label idx
       (ao_compute_fn_iszero_targets fn) fr inst))
  else !v. MEM (Var v) (EL j (ao_transform_inst dfg ra bb.bb_label idx
       (ao_compute_fn_iszero_targets fn) fr inst)).inst_operands ==>
    def_available_at fn bb (SOME inst) v \/
    (fn_reachable fn bb.bb_label /\
      ?h. h < j /\
        MEM v (EL h (ao_transform_inst dfg ra bb.bb_label idx
          (ao_compute_fn_iszero_targets fn) fr inst)).inst_outputs)
Proof
  strip_tac >>
  `if inst.inst_opcode = PHI then phi_edge_uses_wf fn bb inst
    else !v. MEM (Var v) inst.inst_operands ==>
      def_available_at fn bb (SOME inst) v` by
    metis_tac[wf_ssa_def, def_dominates_uses_def] >>
  Cases_on `inst.inst_opcode = PHI`
  >- (imp_res_tac ao_transform_inst_control_owner >> gvs[ao_resolve_iszero_inst_fields] >>
      metis_tac[ao_resolved_phi_edges]) >>
  `(EL j (ao_transform_inst dfg ra bb.bb_label idx
       (ao_compute_fn_iszero_targets fn) fr inst)).inst_opcode <> PHI` by
    (mp_tac (Q.INST [`targets` |-> `ao_compute_fn_iszero_targets fn`,
         `lbl` |-> `bb.bb_label`] ao_transform_inst_phis) >>
     simp[FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[EL_MEM]) >>
  simp[] >> rpt strip_tac >>
  drule_all ao_transform_inst_chunk_use >> strip_tac
  >- (fs[ao_resolve_iszero_inst_def, MEM_MAP] >>
      DISJ1_TAC >> irule ao_resolved_available >> metis_tac[]) >>
  fs[all_reachable_def] >> metis_tac[]
QED

Triviality ao_inst_supply_chunks:
  !insts supply idx outs supply'.
    ao_transform_insts_supply dfg ra lbl targets supply idx insts = (outs,supply') ==>
    ?chunks. outs = FLAT chunks /\ LENGTH chunks = LENGTH insts /\
      !i. i < LENGTH insts ==>
        ?fr. fr "xor" = fr "not" /\
          EL i chunks = ao_transform_inst dfg ra lbl (idx+i) targets fr (EL i insts)
Proof
  Induct >> simp[ao_transform_insts_supply_def] >>
  rpt gen_tac >>
  Cases_on `ao_alloc_fresh supply` >>
  rename1 `ao_alloc_fresh supply = (fr,sup1)` >>
  Cases_on `ao_transform_insts_supply dfg ra lbl targets sup1 (SUC idx) insts` >>
  gvs[ao_transform_insts_supply_def] >>
  strip_tac >> gvs[] >>
  first_x_assum drule >> strip_tac >>
  rename1 `LENGTH segs = LENGTH insts` >>
  qexists_tac `ao_transform_inst dfg ra lbl idx targets fr h :: segs` >>
  simp[] >> rpt strip_tac >> Cases_on `i` >> simp[]
  >- (qexists_tac `fr` >> drule ao_alloc_fresh_tags >>
      disch_then (fn th => simp[Q.SPEC `"xor"` th, Q.SPEC `"not"` th])) >>
  rename1 `SUC k < SUC (LENGTH insts)` >>
  first_x_assum (qspec_then `k` mp_tac) >> simp[ADD_CLAUSES, ADD_COMM]
QED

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
  Induct >> simp[ao_transform_blocks_supply_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `ao_transform_insts_supply dfg ra h.bb_label targets supply 0 h.bb_instructions` >>
  rename1 `ao_transform_insts_supply dfg ra h.bb_label targets supply 0 h.bb_instructions =
    (insts,sup1)` >>
  Cases_on `ao_transform_blocks_supply dfg ra targets sup1 bbs` >>
  gvs[ao_transform_blocks_supply_def, ao_transform_block_supply_def] >>
  first_x_assum drule >> strip_tac >>
  drule ao_inst_supply_chunks >> strip_tac >>
  rename1 `LENGTH segs = LENGTH h.bb_instructions` >>
  qexists_tac `\bb. if bb = h then segs else chunkf bb` >>
  simp[] >> conj_tac
  >- (irule LIST_EQ >> simp[EL_MAP] >>
      rpt strip_tac >> `EL x bbs <> h` by metis_tac[EL_MEM] >> simp[]) >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Triviality ao_chunk_has_owner:
  fr "xor" = fr "not" ==>
  ?new. MEM new (ao_transform_inst dfg ra lbl idx targets fr inst) /\
    new.inst_outputs = inst.inst_outputs
Proof
  strip_tac >> drule ao_transform_inst_layout >>
  disch_then (qspecl_then [`targets`,`ra`,`lbl`,`inst`,`idx`,`dfg`] mp_tac) >>
  simp[ao_rewrite_layout_def] >>
  strip_tac >>
  `MEM (inst.inst_id,inst.inst_outputs)
    (MAP (\i. (i.inst_id,i.inst_outputs))
      (ao_transform_inst dfg ra lbl idx targets fr inst))` by simp[] >>
  fs[MEM_MAP] >> metis_tac[]
QED

Triviality ao_main_dominance:
  wf_function fn /\ wf_ssa fn /\ all_reachable fn /\
  EVERY (\i. i.inst_opcode = ISZERO ==>
      EVERY (\op. ~is_label_operand op) i.inst_operands) (fn_insts fn) /\
  ao_transform_blocks_supply dfg ra (ao_compute_fn_iszero_targets fn)
    supply fn.fn_blocks = (bbs,supply') ==>
  def_dominates_uses (fn with fn_blocks := bbs)
Proof
  strip_tac >>
  `ALL_DISTINCT fn.fn_blocks` by
    (fs[wf_function_def, fn_labels_def] >> metis_tac[ALL_DISTINCT_MAP]) >>
  drule_all ao_block_supply_chunks >> strip_tac >>
  `fn_cfg_edge (fn with fn_blocks := bbs) = fn_cfg_edge fn` by
    (irule o1MakeSsaCfgTheory.cfg_blocks_edges >> simp[] >>
     drule ao_targets_label_free >> strip_tac >>
     metis_tac[ao_transform_blocks_supply_successors]) >>
  irule expansion_def_dominates_uses >>
  qexistsl [`chunkf`,`fn`] >> simp[] >>
  rpt conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `!bb. MEM bb _ ==> _` (qspec_then `bb` mp_tac) >>
      simp[] >> strip_tac >> first_x_assum drule >> strip_tac >>
      gvs[] >> irule ao_main_chunk_dominance >> simp[EL_MEM]) >>
  rpt strip_tac >>
  qpat_x_assum `!bb. MEM bb _ ==> _` (qspec_then `bb` mp_tac) >>
  simp[] >> strip_tac >> first_x_assum drule >> strip_tac >>
  metis_tac[ao_chunk_has_owner]
QED

Triviality ao_offset_shape:
  wf_function fn /\ wf_ssa fn /\ all_reachable fn /\
  EVERY (\i. i.inst_opcode = ISZERO ==>
      EVERY (\op. ~is_label_operand op) i.inst_operands) (fn_insts fn) /\
  fn0 = fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
    MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks ==>
  wf_function fn0 /\ wf_ssa fn0 /\ all_reachable fn0 /\
  EVERY (\i. i.inst_opcode = ISZERO ==>
      EVERY (\op. ~is_label_operand op) i.inst_operands) (fn_insts fn0)
Proof
  strip_tac >>
  `!i. i.inst_opcode <> ADD ==> ao_handle_offset_inst i = i` by
    simp[ao_handle_offset_inst_def] >>
  `!i. (ao_handle_offset_inst i).inst_opcode = ISZERO ==> i.inst_opcode = ISZERO` by
    (rpt strip_tac >> Cases_on `i.inst_opcode = ADD` >>
     gvs[ao_handle_offset_inst_def] >>
     Cases_on `i.inst_operands` >> gvs[] >>
     rename1 `i.inst_operands = a::rest` >> Cases_on `a` >> gvs[] >>
     Cases_on `rest` >> gvs[] >>
     rename1 `i.inst_operands = a::b::rest` >> Cases_on `b` >> gvs[] >>
     Cases_on `rest` >> gvs[]) >>
  `fn0 = function_map_transform (block_map_transform ao_handle_offset_inst) fn` by
    simp[function_map_transform_def, block_map_transform_def, ir_function_component_equality, MAP_EQ_f] >>
  imp_res_tac ao_offset_function_insts >>
  `wf_function fn0` by
    (qpat_x_assum `fn0 = function_map_transform _ _` (fn th => REWRITE_TAC[th]) >>
     irule map_transform_preserves_wf >>
     simp[ao_handle_offset_inst_shape] >> metis_tac[is_terminator_def]) >>
  `ssa_form fn0` by
    (qpat_x_assum `fn0 = function_map_transform _ _` (fn th => REWRITE_TAC[th]) >>
     irule map_transform_preserves_ssa >> simp[ao_handle_offset_inst_shape] >>
     fs[wf_ssa_def]) >>
  `def_dominates_uses fn0 /\ all_reachable fn0` by
    (mp_tac (Q.INST [`g` |-> `ao_handle_offset_inst`,
       `fn'` |-> `fn0`] instruction_map_dominance) >>
     simp[ao_handle_offset_inst_shape, wf_ssa_def] >>
     fs[wf_ssa_def] >>
     impl_tac >- (rpt strip_tac >>
       `MEM v (inst_uses (ao_handle_offset_inst i))` by
         simp[inst_uses_def, MEM_operand_vars_eq_Var] >>
       fs[ao_handle_offset_inst_shape, inst_uses_def, MEM_operand_vars_eq_Var]) >>
     simp[]) >>
  simp[wf_ssa_def, EVERY_MAP] >> fs[EVERY_MEM] >> metis_tac[]
QED

Triviality ao_post_flip_dominance:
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

Triviality ao_main_shape:
  wf_function fn /\ all_reachable fn /\
  EVERY (\i. i.inst_opcode = ISZERO ==>
      EVERY (\op. ~is_label_operand op) i.inst_operands) (fn_insts fn) /\
  EVERY (\i. i.inst_id < supply.irs_next_inst) (fn_insts fn) /\
  ao_transform_blocks_supply dfg ra (ao_compute_fn_iszero_targets fn)
    supply fn.fn_blocks = (bbs,supply') /\
  mid = fn with fn_blocks := bbs ==>
  wf_function mid /\ all_reachable mid /\
  EVERY (\i. i.inst_id < supply'.irs_next_inst) (fn_insts mid)
Proof
  strip_tac >>
  `ALL_DISTINCT fn.fn_blocks` by
    (fs[wf_function_def, fn_labels_def] >> metis_tac[ALL_DISTINCT_MAP]) >>
  drule ao_targets_label_free >> strip_tac >>
  drule_all ao_transform_blocks_supply_successors >> strip_tac >>
  `fn_cfg_edge mid = fn_cfg_edge fn` by
    (irule o1MakeSsaCfgTheory.cfg_blocks_edges >> fs[]) >>
  drule_all ao_block_supply_chunks >> strip_tac >>
  `all_reachable mid` by
    (irule expansion_all_reachable >> qexistsl [`chunkf`,`fn`] >> simp[]) >>
  `fn_labels mid = fn_labels fn` by
    (drule ao_transform_blocks_supply_labels >> simp[fn_labels_def]) >>
  `fn_has_entry mid` by
    (fs[fn_has_entry_def, wf_function_def] >> simp[]) >>
  `fn_succs_closed mid` by
    (fs[fn_succs_closed_def, wf_function_def] >> rpt strip_tac >>
     `fn_cfg_edge fn bb.bb_label succ` by
       (qpat_x_assum `fn_cfg_edge mid = fn_cfg_edge fn`
          (fn th => REWRITE_TAC[GSYM th]) >>
        simp[fn_cfg_edge_def] >> metis_tac[]) >>
     fs[fn_cfg_edge_def] >> metis_tac[]) >>
  `EVERY bb_well_formed bbs` by
    (irule ao_transform_blocks_supply_well_formed >>
     fs[wf_function_def, EVERY_MEM] >> metis_tac[]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts_blocks fn.fn_blocks))` by
    fs[wf_function_def, ao_fn_inst_ids_distinct_alt, fn_insts_def] >>
  fs[fn_insts_def] >>
  drule_all ao_transform_blocks_supply_bound >>
  drule_all ao_transform_blocks_supply_distinct_ids >>
  gvs[wf_function_def, ao_fn_inst_ids_distinct_alt, EVERY_MEM, fn_insts_def]
QED

Triviality ao_cmp_chunk_use:
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn)) /\
  MEM inst (fn_insts fn) /\
  ao_cmp_flip_scan (dfg_build_function fn) (fn_insts fn) = (flips,removes,inserts) /\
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
      PairCases_on `x` >>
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
  PairCases_on `x` >> drule_all ao_cmp_producer_apply >>
  simp[ao_cmp_flip_cert_def, ao_cmp_source_def] >>
  disch_then (qspec_then `named` strip_assume_tac) >> gvs[]
QED

Triviality ao_cmp_chunk_owner:
  ?new. MEM new (ao_cmp_flip_apply_inst flips removes named inst) /\
    new.inst_outputs = inst.inst_outputs
Proof
  Cases_on `ALOOKUP flips inst.inst_id` >>
  simp[ao_cmp_flip_apply_inst_def]
  >- (Cases_on `MEM inst.inst_id removes` >> simp[] >>
      Cases_on `ALOOKUP named inst.inst_id` >> simp[] >>
      PairCases_on `x` >> simp[] >>
      rename1 `ALOOKUP named inst.inst_id = SOME (out,id,z)` >>
      qexists_tac `inst with inst_operands := [Var z]` >> simp[]) >>
  PairCases_on `x` >> simp[]
QED

Triviality ao_cmp_apply_dominance:
  wf_function fn /\ def_dominates_uses fn /\ all_reachable fn /\
  ao_cmp_flip_scan (dfg_build_function fn) (fn_insts fn) = (flips,removes,inserts) /\
  ir_supply_inst_ok supply /\ ao_name_inserts_supply supply inserts = (named,supply') ==>
  def_dominates_uses (ao_cmp_flip_apply_fn flips removes named fn)
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn))` by
    fs[wf_function_def, ao_fn_inst_ids_distinct_alt] >>
  `!bb i. MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions ==> MEM i (fn_insts fn)` by
    (simp[fn_insts_def, fn_insts_blocks_flat, MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
  `!i. MEM i (fn_insts fn) ==>
     (!opc w op. ALOOKUP flips i.inst_id = SOME (opc,w,op) ==>
       is_comparator i.inst_opcode /\ is_comparator opc) /\
     (MEM i.inst_id removes ==> i.inst_opcode = ISZERO) /\
     (!out id v. ALOOKUP named i.inst_id = SOME (out,id,v) ==> i.inst_opcode = ASSERT)` by
    (rpt strip_tac >> imp_res_tac ao_cmp_flip_scan_lookup_safety >>
     metis_tac[ao_cmp_named_lookup, ao_cmp_insert_lookup_cert, wf_function_def]) >>
  `fn_cfg_edge (ao_cmp_flip_apply_fn flips removes named fn) = fn_cfg_edge fn` by
    (irule o1MakeSsaCfgTheory.cfg_blocks_edges >>
     simp[ao_cmp_flip_apply_fn_def, MAP_MAP_o, combinTheory.o_DEF, MAP_EQ_f] >>
     rpt strip_tac >>
     metis_tac[ao_cmp_flip_apply_block_structure, wf_function_def]) >>
  irule expansion_def_dominates_uses >>
  qexistsl [`\bb. MAP (ao_cmp_flip_apply_inst flips removes named) bb.bb_instructions`,`fn`] >>
  simp[ao_cmp_flip_apply_fn_def, EL_MAP] >>
  rpt conj_tac
  >- (rpt strip_tac >>
      `j < LENGTH (ao_cmp_flip_apply_inst flips removes named (EL i bb.bb_instructions))` by
        (qpat_x_assum `j < LENGTH (EL i (MAP _ _))` mp_tac >> simp[EL_MAP]) >>
      `MEM (EL i bb.bb_instructions) (fn_insts fn)` by metis_tac[EL_MEM] >>
      `if (EL i bb.bb_instructions).inst_opcode = PHI then
         phi_edge_uses_wf fn bb (EL i bb.bb_instructions)
       else !v. MEM (Var v) (EL i bb.bb_instructions).inst_operands ==>
         def_available_at fn bb (SOME (EL i bb.bb_instructions)) v` by
        metis_tac[def_dominates_uses_def, EL_MEM] >>
      Cases_on `(EL i bb.bb_instructions).inst_opcode = PHI`
      >- (drule_all ao_cmp_phi_chunk >> simp[] >> strip_tac >> gvs[EL_MAP]) >>
      `(EL j (ao_cmp_flip_apply_inst flips removes named (EL i bb.bb_instructions))).inst_opcode <>
        PHI` by
        (drule_all ao_cmp_nonphi_chunk >> disch_then (qspec_then `named` mp_tac) >>
         simp[EVERY_MEM] >> metis_tac[EL_MEM]) >>
      simp[] >> rpt strip_tac >>
      drule_all ao_cmp_chunk_use >> strip_tac >> fs[all_reachable_def] >> metis_tac[]) >>
  metis_tac[ao_cmp_chunk_owner]
QED

Triviality ao_cmp_supply_dominance:
  wf_function fn /\ def_dominates_uses fn /\ all_reachable fn /\
  ir_supply_inst_ok supply /\
  ao_cmp_flip_function_supply (dfg_build_function fn) supply fn = (fn',supply') ==>
  def_dominates_uses fn'
Proof
  strip_tac >>
  Cases_on `ao_cmp_flip_scan (dfg_build_function fn) (fn_insts fn)` >>
  PairCases_on `r` >>
  rename1 `ao_cmp_flip_scan (dfg_build_function fn) (fn_insts fn) =
    (flips,removes,inserts)` >>
  Cases_on `NULL flips` >> gvs[ao_cmp_flip_function_supply_def] >>
  Cases_on `ao_name_inserts_supply supply inserts` >>
  gvs[] >> metis_tac[ao_cmp_apply_dominance]
QED

Theorem ao_preserves_wf_ssa:
  !sup fn fn' sup'.
    wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ all_reachable fn /\
    EVERY (\i. i.inst_opcode = ISZERO ==>
      EVERY (\op. ~is_label_operand op) i.inst_operands) (fn_insts fn) /\
    ir_supply_inst_ok sup /\ ir_supply_covers_fn sup fn /\
    ao_transform_function_supply sup fn = (fn',sup') ==> wf_ssa fn'
Proof
  map_every qx_gen_tac [`supply`,`fn`,`fn'`,`supply'`] >> strip_tac >>
  `ssa_form fn'` by metis_tac[wf_ssa_def, ao_preserves_ssa_form_proof] >>
  simp[wf_ssa_def] >>
  qpat_x_assum `ao_transform_function_supply _ _ = _` mp_tac >>
  simp[ao_transform_function_supply_def] >>
  qmatch_goalsub_abbrev_tac `dfg_build_function fn0` >>
  qmatch_goalsub_abbrev_tac `ao_transform_blocks_supply (dfg_build_function fn0)
    (range_analyze fn0) (ao_compute_fn_iszero_targets fn0) supply bbs0` >>
  Cases_on `ao_transform_blocks_supply (dfg_build_function fn0) (range_analyze fn0)
    (ao_compute_fn_iszero_targets fn0) supply bbs0` >>
  rename1 `ao_transform_blocks_supply _ _ _ supply _ = (bbs,supply1)` >>
  simp[] >>
  qmatch_goalsub_abbrev_tac `ao_cmp_flip_function_supply dfg1 supply1 mid` >>
  Cases_on `ao_cmp_flip_function_supply dfg1 supply1 mid` >>
  rename1 `ao_cmp_flip_function_supply dfg1 supply1 mid = (cmp,supply2)` >>
  simp[] >> strip_tac >> gvs[] >>
  `bbs0 = fn0.fn_blocks` by simp[Abbr `bbs0`, Abbr `fn0`] >>
  `ao_transform_blocks_supply (dfg_build_function fn0) (range_analyze fn0)
    (ao_compute_fn_iszero_targets fn0) supply fn0.fn_blocks = (bbs,supply1)` by
    (qpat_x_assum `bbs0 = fn0.fn_blocks` (fn th => REWRITE_TAC[GSYM th]) >> simp[]) >>
  `wf_function fn0 /\ wf_ssa fn0 /\ all_reachable fn0 /\
    EVERY (\i. i.inst_opcode = ISZERO ==>
      EVERY (\op. ~is_label_operand op) i.inst_operands) (fn_insts fn0)` by
    (irule ao_offset_shape >> qexists_tac `fn` >> simp[Abbr `fn0`]) >>
  `EVERY (\i. i.inst_id < supply.irs_next_inst) (fn_insts fn0)` by
    (drule ao_initial_inst_id_bound >> strip_tac >>
     mp_tac (Q.INST [`fn0` |-> `fn0`,`fn` |-> `fn`] ao_offset_function_insts) >>
     impl_tac >- simp[Abbr `fn0`, Abbr `bbs0`] >>
     simp[EVERY_MAP, ao_handle_offset_inst_shape]) >>
  `mid = fn0 with fn_blocks := bbs` by simp[Abbr `mid`, Abbr `fn0`] >>
  `wf_function mid /\ all_reachable mid /\
    EVERY (\i. i.inst_id < supply1.irs_next_inst) (fn_insts mid)` by
    (irule ao_main_shape >> simp[] >>
     qexistsl [`bbs`,`dfg_build_function fn0`,`fn0`,`range_analyze fn0`,`supply`] >>
     simp[]) >>
  `def_dominates_uses mid` by
    (qpat_x_assum `mid = fn0 with fn_blocks := bbs` (fn th => REWRITE_TAC[th]) >>
     irule ao_main_dominance >>
     metis_tac[]) >>
  `ir_supply_inst_ok supply1` by metis_tac[ao_transform_blocks_supply_mono] >>
  `wf_function cmp` by
    (irule ao_cmp_flip_function_supply_well_formed >>
     qexistsl [`mid`,`supply1`,`supply'`] >> simp[Abbr `dfg1`]) >>
  irule ao_post_flip_dominance >> simp[] >>
  irule ao_cmp_supply_dominance >>
  qexistsl [`mid`,`supply1`,`supply'`] >> simp[Abbr `dfg1`]
QED
