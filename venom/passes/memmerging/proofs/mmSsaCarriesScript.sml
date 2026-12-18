Theory mmSsaCarries
Ancestors
  mmLocalStructureProofs mmLocalPrefix mmDloadProofs
  mmSupplyWalkWfProofs mmSupplyWfProofs mmTransformSupply mmTransform
  mmWfProofs venomFnInstsProofs makeSsaCurrentCfg cfgWf venomWf venomInst
  irSupply list rich_list pred_set pair

Triviality mm_dload_fold_structure:
  !ids fn supply fn' supply'.
    fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ all_reachable fn /\
    ir_supply_covers_fn supply fn /\ index < LENGTH fn.fn_blocks /\
    ALL_DISTINCT ids /\
    (!id. MEM id ids ==> ?li. MEM li (EL index fn.fn_blocks).bb_instructions /\
      li.inst_id = id /\ li.inst_opcode = DLOAD) /\
    FOLDL (mm_merge_dload
      (\_ st. (\(id,u). (\(v,t). (id,v,t)) (fresh_ir_var u)) (fresh_inst_id st)) index)
      (fn,supply) ids = (fn',supply') ==>
    fn_inst_wf fn' /\ wf_function fn' /\ wf_ssa fn' /\ all_reachable fn' /\
    ir_supply_covers_fn supply' fn' /\ LENGTH fn'.fn_blocks = LENGTH fn.fn_blocks
Proof
  Induct >- simp[] >>
  pure_rewrite_tac[FOLDL, ALL_DISTINCT, MEM] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!id. _ ==> ?li. _` (qspec_then `h` (strip_assume_tac o SIMP_RULE bool_ss [])) >>
  Cases_on `mm_merge_dload
      (\_ st. (\(id,u). (\(v,t). (id,v,t)) (fresh_ir_var u)) (fresh_inst_id st))
      index (fn,supply) h` >>
  rename1 `mm_merge_dload _ _ _ _ = (mid,st)` >> gvs[] >>
  drule_all_then strip_assume_tac mm_merge_dload_correct >>
  `mm_supply_wf_inv supply fn` by metis_tac[wf_ssa_def, mm_supply_wf_inv_init] >>
  `MEM li (fn_insts fn)` by metis_tac[MEM_fn_insts, EL_MEM] >>
  drule_all_then strip_assume_tac mm_merge_dload_supply_wf >>
  qpat_x_assum `!fn supply fn' supply'. _` (qspecl_then [`mid`,`st`,`fn'`,`supply'`] mp_tac) >>
  impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >> simp[]
QED

Triviality mm_supply_step_structure:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ all_reachable fn /\
  ir_supply_covers_fn supply fn /\ supply_step (fn,supply) index = (fn',supply') ==>
  fn_inst_wf fn' /\ wf_function fn' /\ wf_ssa fn' /\ all_reachable fn' /\
  ir_supply_covers_fn supply' fn'
Proof
  strip_tac >> qpat_x_assum `supply_step _ _ = _` mp_tac >>
  reverse (Cases_on `index < LENGTH fn.fn_blocks`) >> simp[supply_step_def]
  >- (strip_tac >> gvs[]) >>
  pairarg_tac >> simp[] >>
  Cases_on `transform_block_supply (dfg_build_function updated) s1 (EL index updated.fn_blocks)` >>
  rename1 `transform_block_supply _ _ _ = (bb,sk)` >> simp[] >> strip_tac >> gvs[] >>
  `fn_inst_wf updated /\ wf_function updated /\ wf_ssa updated /\ all_reachable updated /\
   ir_supply_covers_fn s1 updated /\ LENGTH updated.fn_blocks = LENGTH fn.fn_blocks` by
    (irule mm_dload_fold_structure >> simp[] >>
     qexistsl [`MAP (\i. i.inst_id) (FILTER (\i. i.inst_opcode = DLOAD) (EL index fn.fn_blocks).bb_instructions)`,
               `index`,`supply`] >> simp[MEM_MAP, MEM_FILTER] >> conj_tac
     >- metis_tac[] >>
     fs[wf_function_def] >>
     metis_tac[fn_inst_ids_block_distinct, EL_MEM, sublist_ALL_DISTINCT, MAP_SUBLIST, FILTER_sublist]) >>
  `mm_local_prefix updated s1 index 4 = (bb,sk)` by metis_tac[mm_local_supply_prefix] >>
  qabbrev_tac `out = updated with fn_blocks := LUPDATE bb index updated.fn_blocks` >>
  `fn_inst_wf out /\ wf_function out /\ wf_ssa out /\ all_reachable out /\
    ir_supply_covers_fn sk out /\ fn_entry_label out = fn_entry_label updated` by
    (irule mm_local_prefix_structure >> simp[Abbr `out`] >>
     qexistsl [`bb`,`index`,`4`,`s1`] >> simp[]) >> simp[]
QED

Triviality mm_supply_fold_structure:
  !ns fn supply fn' supply'.
    fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ all_reachable fn /\
    ir_supply_covers_fn supply fn /\ FOLDL supply_step (fn,supply) ns = (fn',supply') ==>
    fn_inst_wf fn' /\ wf_function fn' /\ wf_ssa fn' /\ all_reachable fn' /\
    ir_supply_covers_fn supply' fn'
Proof
  Induct >- simp[] >> simp[] >> rpt gen_tac >> strip_tac >>
  Cases_on `supply_step (fn,supply) h` >>
  drule_all mm_supply_step_structure >> strip_tac >>
  first_x_assum irule >> goal_assum (drule_at Any) >> simp[]
QED

Theorem mm_preserves_all_reachable:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ all_reachable fn /\
  ir_supply_covers_fn supply fn /\ transform_function_supply supply fn = (fn',supply') ==>
  all_reachable fn'
Proof
  simp[transform_function_supply_fold] >> metis_tac[mm_supply_fold_structure]
QED

Theorem mm_preserves_wf_ssa:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ all_reachable fn /\
  ir_supply_covers_fn supply fn /\ transform_function_supply supply fn = (fn',supply') ==>
  wf_ssa fn'
Proof
  simp[transform_function_supply_fold] >> metis_tac[mm_supply_fold_structure]
QED
