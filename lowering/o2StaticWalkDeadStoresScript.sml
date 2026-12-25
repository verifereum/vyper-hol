Theory o2StaticWalkDeadStores
Ancestors
  o2StaticChargeScalar o2StaticChargeTransform o2StaticWalkBudget
  venomPassSchedule venomPassDispatcher o1PassContract deadStoreElimDefs
  deadStoreElimRefProps passSharedDefs passTransform
  venomInst staticLayoutDefs finite_map arithmetic list While

Overload unplaced[local] =
  ``\fn. fn.fn_eom = NONE /\ fn.fn_forced_alloc_positions = FEMPTY /\
    fn.fn_mems_used = [] /\ EVERY
      (\i. i.inst_opcode = ALLOCA ==> ?sz. i.inst_operands = [Lit sz]) (fn_insts fn)``

Triviality dse_iterate_blocks_only:
  !fn out. dse_iterate analyze sp fn = SOME out ==>
  out = fn with fn_blocks := out.fn_blocks
Proof
  pure_rewrite_tac[dse_iterate_def] >> ho_match_mp_tac OWHILE_IND >>
  rpt strip_tac >> gvs[] >>
  qpat_x_assum `out = _` (fn th => once_rewrite_tac[th]) >>
  simp[dse_single_pass_def, function_map_transform_def]
QED

Theorem o2_dead_store_space_carry:
  unplaced fn ==>
  (dse_function_space analysis_fn sp fn).fn_name = fn.fn_name /\
  unplaced (dse_function_space analysis_fn sp fn) /\
  o2_fn_static_charge (dse_function_space analysis_fn sp fn) <= o2_fn_static_charge fn
Proof
  strip_tac >>
  `o2_static_list_carry (fn_insts fn)
     (fn_insts (dse_function_space analysis_fn sp fn))` by simp[dse_static_carry] >>
  drule_all o2_static_list_carry_function >> strip_tac >>
  Cases_on `dse_iterate (analysis_fn sp) sp fn` >>
  gvs[dse_function_space_def, clear_nops_function_def] >>
  drule dse_iterate_blocks_only >> simp[ir_function_component_equality]
QED

Theorem o2_dead_store_prefix_carry:
  unplaced fn ==>
  TAKE 3 (DROP 28 o2_fn_passes) =
    [CFP_DeadStoreElimination AddrSp_Memory;
     CFP_DeadStoreElimination AddrSp_Storage;
     CFP_DeadStoreElimination AddrSp_Transient] /\
  (dse_function analysis_fn fn).fn_name = fn.fn_name /\
  unplaced (dse_function analysis_fn fn) /\
  o2_fn_static_charge (dse_function analysis_fn fn) <= o2_fn_static_charge fn
Proof
  simp[EVAL ``TAKE 3 (DROP 28 o2_fn_passes)``, dse_function_def] >>
  strip_tac >>
  mp_tac (Q.INST [`sp` |-> `AddrSp_Memory`] o2_dead_store_space_carry) >> simp[] >>
  strip_tac >>
  mp_tac (Q.INST [`sp` |-> `AddrSp_Storage`,
                  `fn` |-> `dse_function_space analysis_fn AddrSp_Memory fn`]
    o2_dead_store_space_carry) >> simp[] >> strip_tac >>
  mp_tac (Q.INST [`sp` |-> `AddrSp_Transient`,
                  `fn` |-> `dse_function_space analysis_fn AddrSp_Storage
                    (dse_function_space analysis_fn AddrSp_Memory fn)`]
    o2_dead_store_space_carry) >> simp[] >> strip_tac >> simp[] >>
  decide_tac
QED

Triviality dead_store_nop_list_charge:
  !src dst. LIST_REL (\i j. i = j \/ i = mk_nop_inst j) dst src ==>
  o2_static_list_carry src dst
Proof
  Induct >> Cases_on `dst` >> simp[] >> rpt strip_tac >>
  rename1 `o2_static_list_carry (i::src) (j::dst)` >>
  `o2_static_list_carry src dst` by metis_tac[] >>
  mp_tac (Q.INST [`i` |-> `i`, `head` |-> `[j]`,
    `rest` |-> `src`, `tail` |-> `dst`] o2_static_list_carry_cons) >>
  simp[] >> gvs[o2_static_list_carry_def, mk_nop_inst_def]
QED

Triviality dead_store_block_list_charge:
  !src dst. LIST_REL
    (\dst src. o2_static_list_carry src.bb_instructions dst.bb_instructions)
    dst src ==>
  o2_static_list_carry (fn_insts_blocks src) (fn_insts_blocks dst)
Proof
  Induct >> Cases_on `dst` >> simp[fn_insts_blocks_def] >> rpt strip_tac >>
  irule o2_static_list_carry_append >> simp[]
QED

Theorem o2_dead_store_configured_step_carry:
  fn_pass_step rp (CFP_DeadStoreElimination sp) obs su fn out /\
  unplaced fn ==>
  unplaced out.fpo_function /\
  o2_fn_static_charge out.fpo_function <= o2_fn_static_charge fn
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_dead_store,
       AllCaseEqs(), fn_pass_output_def] >>
  strip_tac >>
  qabbrev_tac `ref_fn = dse_ref_function_space sp fn` >>
  `o2_static_list_carry (fn_insts fn) (fn_insts ref_fn)` by
    (simp[fn_insts_def] >> irule dead_store_block_list_charge >>
     mp_tac (Q.SPECL [`sp`, `fn`] dse_ref_function_space_block_origin) >>
     simp[Abbr `ref_fn`] >> strip_tac >>
     irule LIST_REL_mono >> goal_assum (drule_at Any) >>
     simp[dead_store_nop_list_charge]) >>
  drule_all o2_static_list_carry_function >> strip_tac >>
  mp_tac (Q.SPECL [`sp`, `fn`] dse_ref_function_space_blocks_only) >>
  simp[Abbr `ref_fn`, ir_function_component_equality] >>
  gvs[]
QED
