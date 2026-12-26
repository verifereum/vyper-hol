Theory fmpRestoreEraseShape
Ancestors
  fmpRestoreErase fmpRestoreEraseProps fmpRestoreCheck fmpStepList fmpStepChunk
  o1PassContract o2PassContract o2UnitShapeDefs o2UnitShapeProps unitShapeDefs dretDesugarDefs venomFnScheduleRunner irSupply
  venomWfProps venomWf venomInst callLayoutDefs fmpStepSupply
  list rich_list

Theorem fmp_strip_fn_labels[simp]:
  fn_labels (strip_dalloca_restores fn) = fn_labels fn
Proof
  simp[strip_dalloca_restores_def, fn_labels_def, MAP_MAP_o, combinTheory.o_DEF]
QED

Theorem fmp_strip_entry_label[simp]:
  fn_entry_label (strip_dalloca_restores fn) = fn_entry_label fn
Proof
  Cases_on `fn.fn_blocks` >>
  simp[strip_dalloca_restores_def, fn_entry_label_def, entry_block_def]
QED

Theorem fmp_strip_fn_name[simp]:
  (strip_dalloca_restores fn).fn_name = fn.fn_name
Proof
  simp[strip_dalloca_restores_def]
QED

Theorem fmp_strip_user_params[simp]:
  fn_user_param_insts (strip_dalloca_restores fn) = fn_user_param_insts fn
Proof
  Cases_on `fn.fn_blocks` >>
  simp[fn_user_param_insts_def, fn_entry_insts_def, entry_block_def,
       strip_dalloca_restores_def, rich_listTheory.FILTER_FILTER, SF CONJ_ss]
QED

Theorem fmp_strip_pre_fmp_syntax:
  pre_fmp_syntax_ok fn ==> pre_fmp_syntax_ok (strip_dalloca_restores fn)
Proof
  rw[pre_fmp_syntax_ok_def, strip_dalloca_restores_insts, EVERY_MEM, MEM_FILTER] >>
  metis_tac[]
QED

Theorem fmp_strip_has_source_var:
  pre_fmp_syntax_ok fn /\ MEM v (fn_ir_vars fn) ==>
  MEM v (fn_ir_vars (strip_dalloca_restores fn))
Proof
  `!g. MEM v (fn_ir_vars g) <=> ?i. MEM i (fn_insts g) /\
      (MEM v i.inst_outputs \/ MEM v (inst_uses i))` by
    (simp[fn_ir_vars_member, fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
  strip_tac >>
  qpat_assum `!g. MEM v (fn_ir_vars g) <=> _` (fn th =>
    qpat_assum `MEM v (fn_ir_vars fn)` (mp_tac o REWRITE_RULE [th])) >>
  disch_then (qx_choose_then `i` (fn th => map_every assume_tac (CONJUNCTS th))) >>
  simp[strip_dalloca_restores_insts, MEM_FILTER] >>
  Cases_on `i.inst_opcode = SETFMP`
  >- (drule_all pre_fmp_syntax_ok_restore >> strip_tac >>
      fs[inst_uses_def, MEM_operand_vars_eq_Var] >>
      qexists_tac `alloc` >> simp[] >>
      qpat_assum `FILTER _ _ = [alloc]` (mp_tac o AP_TERM ``MEM (alloc:instruction)``) >>
      simp[MEM_FILTER]) >>
  qexists_tac `i` >> simp[]
QED

Theorem fmp_strip_fn_ids_distinct:
  fn_inst_ids_distinct fn ==> fn_inst_ids_distinct (strip_dalloca_restores fn)
Proof
  `!fn. fn_inst_ids_distinct fn <=> ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn))` by
    simp[fn_inst_ids_distinct_def, fn_insts_def, fn_insts_blocks_flat,
         MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF] >>
  simp[strip_dalloca_restores_insts] >>
  qspec_tac (`fn_insts fn`, `insts`) >>
  Induct >> simp[] >> gen_tac >>
  Cases_on `h.inst_opcode = SETFMP` >> simp[MEM_MAP, MEM_FILTER] >>
  metis_tac[]
QED

Theorem fmp_strip_supply_covers:
  ir_supply_covers_fn s fn ==> ir_supply_covers_fn s (strip_dalloca_restores fn)
Proof
  simp[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM,
       fn_ir_inst_ids_def, fn_ir_vars_def, fn_ir_labels_def,
       block_ir_inst_ids_def, block_ir_vars_def, block_ir_labels_def,
       MEM_FLAT, MEM_MAP, MEM_FILTER, PULL_EXISTS, strip_dalloca_restores_def] >>
  rpt strip_tac >> gvs[MEM_FLAT, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
  metis_tac[]
QED

Triviality list_prefix_filter:
  list_prefix P xs ==> list_prefix P (FILTER keep xs)
Proof
  Induct_on `xs` >> simp[list_prefix_def] >> gen_tac >>
  Cases_on `keep h` >> simp[list_prefix_def, EVERY_MEM, MEM_FILTER] >>
  metis_tac[]
QED

Triviality fmp_strip_bb_structure:
  bb_well_formed bb ==>
  bb_well_formed (bb with bb_instructions :=
    FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions) /\
  bb_succs (bb with bb_instructions :=
    FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions) = bb_succs bb
Proof
  `!is. (case is of [] => [] | h::t =>
      REVERSE (nub (get_successors (LAST (h::t))))) =
    if is = [] then [] else REVERSE (nub (get_successors (LAST is)))` by
    (Cases >> simp[]) >>
  strip_tac >>
  `list_prefix (\i. i.inst_opcode = PHI)
    (FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions)` by
    (irule list_prefix_filter >> gvs[bb_well_formed_list]) >>
  mp_tac (Q.ISPEC `bb.bb_instructions` SNOC_CASES) >>
  strip_tac >- gvs[bb_well_formed_def] >>
  rename1 `bb.bb_instructions = SNOC last rest` >>
  `last.inst_opcode <> SETFMP` by
    (gvs[bb_well_formed_def] >> CCONTR_TAC >> gvs[is_terminator_def]) >>
  asm_simp_tac (srw_ss()) [bb_well_formed_list, bb_succs_def, FILTER_SNOC] >>
  fs[bb_well_formed_list, SNOC_APPEND, list_terminal_append, list_terminal_def,
     FILTER_APPEND, EVERY_MEM, MEM_FILTER] >> metis_tac[]
QED

Theorem fmp_strip_wf_function:
  wf_function fn ==> wf_function (strip_dalloca_restores fn)
Proof
  strip_tac >>
  `fn_inst_ids_distinct (strip_dalloca_restores fn)` by
    metis_tac[wf_function_def, fmp_strip_fn_ids_distinct] >>
  gvs[wf_function_def, fn_has_entry_def, fn_succs_closed_def] >>
  simp[strip_dalloca_restores_def, MEM_MAP, PULL_EXISTS] >>
  metis_tac[fmp_strip_bb_structure]
QED

Theorem fmp_strip_first_block_no_phi:
  first_block_no_phi fn ==> first_block_no_phi (strip_dalloca_restores fn)
Proof
  Cases_on `fn.fn_blocks` >>
  simp[first_block_no_phi_def, strip_dalloca_restores_def, EVERY_MEM, MEM_FILTER] >>
  metis_tac[]
QED

Theorem fmp_strip_cfg:
  wf_function fn ==> fn_cfg_edge (strip_dalloca_restores fn) = fn_cfg_edge fn
Proof
  strip_tac >> simp[FUN_EQ_THM, fn_cfg_edge_def, strip_dalloca_restores_def,
                   MEM_MAP, PULL_EXISTS] >>
  gvs[wf_function_def] >> metis_tac[fmp_strip_bb_structure]
QED

Triviality fmp_strip_reachable_insts:
  wf_function fn ==>
  (MEM i (fn_insts (reachable_fn (strip_dalloca_restores fn))) <=>
   MEM i (fn_insts (reachable_fn fn)) /\ i.inst_opcode <> SETFMP)
Proof
  strip_tac >>
  `fn_cfg_edge (strip_dalloca_restores fn) = fn_cfg_edge fn` by
    metis_tac[fmp_strip_cfg] >>
  `fn_reachable (strip_dalloca_restores fn) = fn_reachable fn` by
    simp[FUN_EQ_THM, fn_reachable_def] >>
  `reachable_preds (strip_dalloca_restores fn) = reachable_preds fn` by
    simp[FUN_EQ_THM, reachable_preds_def, GSYM fn_labels_def] >>
  `reachable_inst (strip_dalloca_restores fn) = reachable_inst fn` by
    simp[FUN_EQ_THM, reachable_inst_def] >>
  simp[MEM_reachable_fn_insts, strip_dalloca_restores_def, MEM_MAP,
       PULL_EXISTS, MEM_FILTER, SF CONJ_ss, reachable_inst_fields] >>
  metis_tac[reachable_inst_fields]
QED

Triviality copy_phi_var_kept:
  !origin src v. copy_phi_var origin src v ==>
  !dst. origin <> SETFMP /\
    (!i. MEM i (fn_insts src) /\ i.inst_opcode <> SETFMP ==> MEM i (fn_insts dst)) ==>
    copy_phi_var origin dst v
Proof
  Induct_on `copy_phi_var` >> rpt strip_tac >> gvs[] >>
  rename1 `MEM inst (fn_insts src)` >>
  `MEM inst (fn_insts dst)` by
    (qpat_assum `!i. MEM i (fn_insts _) /\ _ ==> MEM i (fn_insts _)`
       (qspec_then `inst` mp_tac) >> simp[])
  >- metis_tac[copy_phi_var_seed]
  >- metis_tac[copy_phi_var_assign] >>
  metis_tac[copy_phi_var_phi]
QED

Theorem fmp_strip_opaque_at:
  wf_function fn /\ fn_shape_ok_at shape fn ==>
  opaque_use_ok (strip_dalloca_restores fn) /\ retpc_shape_ok (strip_dalloca_restores fn)
Proof
  strip_tac >>
  `!x. retpc_var (strip_dalloca_restores fn) x <=> retpc_var fn x` by
    (simp[retpc_var_def] >> gen_tac >> eq_tac >> strip_tac
     >- metis_tac[strip_dalloca_restores_insts, MEM_FILTER, copy_phi_var_mono] >>
     drule copy_phi_var_kept >> simp[strip_dalloca_restores_insts, MEM_FILTER]) >>
  `!x. retpc_var (reachable_fn (strip_dalloca_restores fn)) x <=>
        retpc_var (reachable_fn fn) x` by
    (simp[retpc_var_def] >> gen_tac >> eq_tac >> strip_tac
     >- metis_tac[fmp_strip_reachable_insts, copy_phi_var_mono] >>
     drule copy_phi_var_kept >> simp[fmp_strip_reachable_insts]) >>
  fs[fn_shape_ok_at_components, opaque_use_ok_def, retpc_shape_ok_def,
     strip_dalloca_restores_insts, fmp_strip_reachable_insts, MEM_FILTER] >>
  rpt conj_tac >> rpt strip_tac >> metis_tac[]
QED

Triviality fmp_strip_opaque:
  wf_function fn /\ fn_shape_ok fn ==>
  opaque_use_ok (strip_dalloca_restores fn) /\ retpc_shape_ok (strip_dalloca_restores fn)
Proof
  ACCEPT_TAC (REWRITE_RULE [o1_fn_shape_at_o1, fn_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] fmp_strip_opaque_at))
QED

Triviality fmp_strip_first_block_no_preds:
  wf_function fn /\ first_block_no_preds fn ==>
  first_block_no_preds (strip_dalloca_restores fn)
Proof
  Cases_on `fn.fn_blocks` >>
  simp[first_block_no_preds_def, wf_function_def, fn_has_entry_def, EVERY_MEM] >>
  strip_tac >> simp[strip_dalloca_restores_def, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[fmp_strip_bb_structure]
QED

Theorem fmp_strip_ctx_shape_fn_at:
  o1_fn_shape_at shape (strip_ctx_dalloca_restores ctx) fn <=> o1_fn_shape_at shape ctx fn
Proof
  simp[o1_fn_shape_at_components, strip_ctx_dalloca_restores_def, ctx_fn_names_def,
       strip_dalloca_restores_def, MAP_MAP_o, combinTheory.o_DEF]
QED

Theorem fmp_strip_ctx_shape_fn:
  o1_fn_shape (strip_ctx_dalloca_restores ctx) fn <=> o1_fn_shape ctx fn
Proof
  ACCEPT_TAC (REWRITE_RULE [o1_fn_shape_at_o1, fn_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] fmp_strip_ctx_shape_fn_at))
QED

Theorem fmp_strip_fn_shape_at:
  wf_function fn /\ fn_shape_ok_at shape fn ==> fn_shape_ok_at shape (strip_dalloca_restores fn)
Proof
  strip_tac >> drule_all fmp_strip_opaque_at >> strip_tac >>
  gvs[fn_shape_ok_at_components, strip_dalloca_restores_insts, EVERY_MEM, MEM_FILTER] >>
  simp[strip_dalloca_restores_def, MEM_MAP, PULL_EXISTS] >> metis_tac[]
QED

Triviality fmp_strip_fn_shape:
  wf_function fn /\ fn_shape_ok fn ==> fn_shape_ok (strip_dalloca_restores fn)
Proof
  ACCEPT_TAC (REWRITE_RULE [o1_fn_shape_at_o1, fn_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] fmp_strip_fn_shape_at))
QED

Theorem fmp_strip_o1_fn_shape_at:
  o1_fn_shape_at shape ctx fn ==> o1_fn_shape_at shape ctx (strip_dalloca_restores fn)
Proof
  simp[o1_fn_shape_at_components] >> strip_tac >>
  drule fmp_strip_wf_function >> strip_tac >>
  drule_all fmp_strip_fn_shape_at >> strip_tac >>
  drule_all fmp_strip_first_block_no_preds >> strip_tac >>
  drule fmp_strip_first_block_no_phi >> strip_tac >>
  `fn_inst_wf (strip_dalloca_restores fn)` by
    (fs[fn_inst_wf_def, strip_dalloca_restores_def, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
     metis_tac[]) >>
  `!origin x. copy_phi_var origin (strip_dalloca_restores fn) x ==>
               copy_phi_var origin fn x` by
    (rpt strip_tac >> drule copy_phi_var_mono >> simp[strip_dalloca_restores_insts, MEM_FILTER]) >>
  simp[fn_invoke_ok_def, fn_label_refs_ok_at_cases, no_dret_def,
       entry_fn_no_return_def, entry_fn_no_params_def, strip_dalloca_restores_insts,
       EVERY_MEM, MEM_FILTER] >>
  fs[fn_invoke_ok_def, fn_label_refs_ok_at_cases, no_dret_def,
     entry_fn_no_return_def, entry_fn_no_params_def, retpc_var_def, gas_var_def, EVERY_MEM] >>
  `(strip_dalloca_restores fn).fn_name = fn.fn_name` by simp[strip_dalloca_restores_def] >>
  rpt conj_tac >> rpt strip_tac >> gvs[] >>
  metis_tac[]
QED

Theorem fmp_strip_o1_fn_shape:
  o1_fn_shape ctx fn ==> o1_fn_shape ctx (strip_dalloca_restores fn)
Proof
  ACCEPT_TAC (REWRITE_RULE [o1_fn_shape_at_o1, fn_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] fmp_strip_o1_fn_shape_at))
QED

Theorem fmp_strip_fresh_names:
  fresh_names_ok s (strip_dalloca_restores fn) fn' ==> fresh_names_ok s fn fn'
Proof
  simp[fresh_names_ok_def, fn_ir_inst_ids_def, block_ir_inst_ids_def, MEM_FLAT,
       MEM_MAP, MEM_FILTER, PULL_EXISTS, strip_dalloca_restores_def] >>
  rpt strip_tac >> gvs[MEM_FLAT, MEM_MAP, MEM_FILTER, PULL_EXISTS] >> metis_tac[]
QED

Theorem fmp_erased_index_insts:
  n < LENGTH xs /\ (EL n xs).inst_opcode <> SETFMP ==>
  fmp_erased_index xs n < LENGTH (FILTER (\i. i.inst_opcode <> SETFMP) xs) /\
  EL (fmp_erased_index xs n) (FILTER (\i. i.inst_opcode <> SETFMP) xs) = EL n xs
Proof
  strip_tac >>
  `xs = TAKE n xs ++ EL n xs :: DROP (SUC n) xs` by
    metis_tac[TAKE_DROP, DROP_EL_CONS, arithmeticTheory.ADD1] >>
  `FILTER (\i. i.inst_opcode <> SETFMP) xs =
   FILTER (\i. i.inst_opcode <> SETFMP) (TAKE n xs) ++
     EL n xs :: FILTER (\i. i.inst_opcode <> SETFMP) (DROP (SUC n) xs)` by
    (pop_assum (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
     simp[FILTER_APPEND]) >>
  simp[fmp_erased_index_def, EL_LENGTH_APPEND]
QED
