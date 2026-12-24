Theory o2StaticChargeMakeSSA
Ancestors
  o2StaticChargeTransform o1ContractMakeSsaSrcOpcodes o1MakeSsaStructuralShape
  makeSsaDefs makeSsaCurrentPlacementDefs makeSsaCurrentOrigin
  makeSsaOriginInvariant makeSsaOriginInsert makeSsaOriginCleanup makeSsaOrder
  venomWf venomInst o1PassContract dftPipelineInvar vyperCompiler list rich_list sorting arithmetic

Overload literal_alloca[local] =
  ``\i. i.inst_opcode = ALLOCA ==> ?sz. i.inst_operands = [Lit sz]``

Overload alloca_keys[local] =
  ``\fn. MAP (\i. (i.inst_id, i.inst_operands))
           (FILTER (\i. i.inst_opcode = ALLOCA) (fn_insts fn))``

Triviality make_ssa_charge_origin:
  wf_function f /\ fn_inst_wf f /\ ir_supply_covers_fn s f /\
  ir_supply_inst_ok s /\ make_ssa_current_fn s f = (f',s') ==>
  ?orig. !i. MEM i (fn_insts f') /\ i.inst_opcode = ALLOCA ==>
    origin_ordinary f orig i
Proof
  rpt strip_tac >>
  qpat_x_assum `make_ssa_current_fn _ _ = _` mp_tac >>
  simp[make_ssa_current_fn_def] >> Cases_on `fn_entry_label f` >> simp[]
  >- (strip_tac >> gvs[] >> qexists_tac `I` >>
      rpt strip_tac >> drule_all origin_input_identity >> simp[origin_before_cleanup_def]) >>
  pairarg_tac >> gvs[] >> pairarg_tac >> gvs[] >> strip_tac >> gvs[] >>
  drule_all make_ssa_current_rename_origins >> strip_tac >>
  drule origin_cleanup_blocks >>
  disch_then (qspec_then `blocks_have_leading_phi f.fn_blocks` mp_tac) >>
  strip_tac >> qexists_tac `orig` >>
  simp[fn_insts_def, make_ssa_order_blocks_insts_mem] >>
  fs[EVERY_MEM, fn_insts_blocks_MEM, origin_after_cleanup_def] >>
  rpt strip_tac >>
  qpat_x_assum `!bb. MEM bb (simplify_current_phis_if _ _) ==> _`
    (qspec_then `bb` mp_tac) >>
  simp[] >> disch_then (qspec_then `i` mp_tac) >> simp[]
QED

Triviality make_ssa_literal_alloca_origin:
  EVERY literal_alloca (fn_insts f) /\
  i.inst_opcode = ALLOCA /\ origin_ordinary f orig i ==>
  ?j sz. MEM j (fn_insts f) /\ j.inst_opcode = ALLOCA /\
    i.inst_id = j.inst_id /\ i.inst_operands = [Lit sz] /\
    j.inst_operands = [Lit sz]
Proof
  simp[origin_ordinary_def, EVERY_MEM] >> rpt strip_tac >>
  `?sz. inst.inst_operands = [Lit sz]` by metis_tac[] >>
  Cases_on `i.inst_operands` >> gvs[] >>
  rename1 `hd::tl` >> Cases_on `hd` >> Cases_on `tl` >> gvs[] >> qexists_tac `inst` >> simp[]
QED

Triviality static_alloca_key_distinct:
  wf_function f ==> ALL_DISTINCT (alloca_keys f)
Proof
  strip_tac >> drule algebraicOptSupplyProofsTheory.ao_initial_inst_ids_distinct >>
  simp[all_distinct_map_filter] >> strip_tac >>
  irule (Q.ISPEC `FST:num # operand list -> num` ALL_DISTINCT_MAP) >>
  simp[MAP_MAP_o, combinTheory.o_DEF] >> metis_tac[all_distinct_map_filter]
QED

Triviality static_alloca_key_sum:
  SUM (MAP (\(id,ops).
    case ops of [Lit sz] => w2n sz | _ => 0) (alloca_keys f)) =
  SUM (MAP alloca_size (FILTER (\i. i.inst_opcode = ALLOCA) (fn_insts f)))
Proof
  simp[MAP_MAP_o, combinTheory.o_DEF] >> AP_TERM_TAC >> irule MAP_CONG >>
  simp[alloca_size_def]
QED

Theorem make_ssa_static_carry:
  wf_function f /\ fn_inst_wf f /\ ir_supply_covers_fn s f /\
  ir_supply_inst_ok s /\ make_ssa_current_fn s f = (f',s') ==>
  o2_static_list_carry (fn_insts f) (fn_insts f')
Proof
  strip_tac >> simp[o2_static_list_carry_def] >> strip_tac >>
  drule_all make_ssa_charge_origin >> strip_tac >>
  `!i. MEM i (fn_insts f') /\ i.inst_opcode = ALLOCA ==>
    ?j sz. MEM j (fn_insts f) /\ j.inst_opcode = ALLOCA /\
      i.inst_id = j.inst_id /\ i.inst_operands = [Lit sz] /\
      j.inst_operands = [Lit sz]` by metis_tac[make_ssa_literal_alloca_origin] >>
  conj_tac >- (simp[EVERY_MEM] >> metis_tac[]) >>
  `wf_function f'` by metis_tac[make_ssa_current_fn_wf_function] >>
  `ALL_DISTINCT (alloca_keys f) /\ ALL_DISTINCT (alloca_keys f')` by
    simp[static_alloca_key_distinct] >>
  `!k. MEM k (alloca_keys f') ==> MEM k (alloca_keys f)` by
    (simp[MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
  `ALL_DISTINCT (fn_labels f)` by fs[wf_function_def] >>
  drule_all make_ssa_current_fn_dload_count >> simp[] >> strip_tac >>
  simp[Once (GSYM static_alloca_key_sum), Once (GSYM static_alloca_key_sum)] >>
  irule o2_static_distinct_subset_sum >> simp[]
QED
