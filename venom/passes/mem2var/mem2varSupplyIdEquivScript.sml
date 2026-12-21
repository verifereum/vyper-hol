Theory mem2varSupplyIdEquiv
Ancestors
  mem2varCorrectness mem2varDefs venomRunIdEquiv venomExecSemantics venomInst
  venomWf venomState irSupply ptrDiscipline unitMemInv passSimulationDefs
  contextCodegenRel mem2varBlockSimHelpers mem2varProofs passTransform
  unitTransformDefs mem2varInvariant stateEquiv list

Theorem m2v_promote_supply_id_eq[local]:
  LIST_REL nonalloc_id_eq (FST (m2v_promote_inst_supply pv ao sz s i))
    (m2v_promote_inst pv ao sz i)
Proof
  simp[m2v_promote_inst_supply_def, m2v_promote_inst_def] >>
  rpt (CASE_TAC >> gvs[nonalloc_id_eq_def, fresh_inst_id_def])
QED

Theorem m2v_rewrite_supply_id_eq[local]:
  LIST_REL nonalloc_id_eq
    (FST (m2v_rewrite_inst_supply (m2v_promo_list fn) s i))
    (m2v_rewrite_inst fn i)
Proof
  simp[m2v_rewrite_inst_supply_def, m2v_rewrite_inst_def] >>
  CASE_TAC >- simp[nonalloc_id_eq_def] >>
  PairCases_on `x` >> simp[m2v_promote_supply_id_eq]
QED

Theorem m2v_rewrite_insts_supply_id_eq[local]:
  !xs fn s xs' s'.
    m2v_rewrite_insts_supply (m2v_promo_list fn) s xs = (xs', s') ==>
    LIST_REL nonalloc_id_eq xs' (FLAT (MAP (m2v_rewrite_inst fn) xs))
Proof
  Induct >> simp[m2v_rewrite_insts_supply_def] >> rpt gen_tac >>
  Cases_on `m2v_rewrite_inst_supply (m2v_promo_list fn) s h` >>
  Cases_on `m2v_rewrite_insts_supply (m2v_promo_list fn) r xs` >>
  simp[] >> strip_tac >> gvs[] >>
  irule LIST_REL_APPEND_suff >> simp[] >>
  metis_tac[m2v_rewrite_supply_id_eq, pairTheory.FST]
QED

Theorem m2v_rewrite_blocks_supply_id_eq[local]:
  !bbs fn s bbs' s'.
    m2v_rewrite_blocks_supply (m2v_promo_list fn) s bbs = (bbs', s') ==>
    LIST_REL block_id_eq bbs' (MAP (m2v_bt fn) bbs)
Proof
  Induct >> simp[m2v_rewrite_blocks_supply_def] >> rpt gen_tac >>
  Cases_on `m2v_rewrite_insts_supply (m2v_promo_list fn) s h.bb_instructions` >>
  Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list fn) r bbs` >>
  simp[m2v_bt_instructions, m2v_bt_preserves_label] >>
  strip_tac >> gvs[] >> metis_tac[m2v_rewrite_insts_supply_id_eq]
QED

Theorem m2v_supply_id_eq_raw:
  m2v_transform_function_supply s fn = SOME (out, s') ==>
  m2v_transform_function_checked fn = SOME (m2v_transform_function_raw fn) /\
  function_id_eq out (m2v_transform_function_raw fn)
Proof
  simp[m2v_transform_function_supply_def, m2v_transform_function_supply_checked_def,
       m2v_transform_function_checked_def, m2v_transform_function_supply_raw_def] >>
  Cases_on `m2v_promo_sizes_bounded fn` >> simp[] >>
  Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list fn) s fn.fn_blocks` >>
  simp[m2v_transform_eq_fmt, function_map_transform_def] >> rpt strip_tac >> gvs[] >>
  metis_tac[m2v_rewrite_blocks_supply_id_eq]
QED

Theorem m2v_transform_function_supply_correct:
  !fuel ctx name fn vs s fn' s'.
    ctx.ctx_entry = SOME name /\
    lookup_function name ctx.ctx_functions = SOME fn /\
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    o1_initial_state_ok vs /\
    ptr_discipline F vs.vs_alloca_next ctx vs /\
    raw_unit_memory_ok ctx vs /\
    m2v_promotable_wf fn /\ m2v_fresh_names_disjoint fn /\
    m2v_return_size_bounded fn /\
    EVERY (\i. i.inst_opcode <> INVOKE) (fn_insts fn) /\
    m2v_transform_function_supply s fn = SOME (fn', s') ==>
    (?e. run_function fuel ctx fn (vs with vs_prev_bb := NONE) = Error e) \/
    lift_result (m2v_public_rel fn) (m2v_public_rel fn) revert_equiv
      (run_function fuel ctx fn (vs with vs_prev_bb := NONE))
      (run_function fuel ctx fn' (vs with vs_prev_bb := NONE))
Proof
  rpt strip_tac >> drule m2v_supply_id_eq_raw >> strip_tac >>
  `context_id_eq ctx ctx` by
    simp[LIST_REL_EL_EQN, nonalloc_id_eq_def] >>
  `run_function fuel ctx fn' (vs with vs_prev_bb := NONE) =
   run_function fuel ctx (m2v_transform_function_raw fn) (vs with vs_prev_bb := NONE)`
    by metis_tac[nonalloc_id_run_eq] >>
  simp[] >> irule m2v_transform_function_correct >> simp[]
QED
