Theory loweringFirstRepeatPackage
Ancestors
  loweringPackageInsts loweringFirstRepeatWalk firstRepeatCfgWalk firstRepeatCfg
  vyperCompiler loweringShapeDefs simplifyCfgDataflow cfgTransform venomWf venomInst
  list rich_list sorting arithmetic

Triviality reordered_first_repeat_label:
  PERM func.fn_blocks other.fn_blocks /\
  fn_entry_label func = fn_entry_label other ==>
  (fn_first_repeat_label func lbl <=> fn_first_repeat_label other lbl)
Proof
  strip_tac >>
  `!a b. fn_cfg_edge func a b <=> fn_cfg_edge other a b` by
    (drule PERM_MEM_EQ >> simp[fn_cfg_edge_def] >> metis_tac[]) >>
  `!path. is_fn_path func path <=> is_fn_path other path` by
    (rpt gen_tac >> eq_tac >> metis_tac[is_fn_path_edge_mono]) >>
  simp[fn_first_repeat_label_def]
QED

Theorem permuted_blocks_first_repeat_preds:
  PERM func.fn_blocks other.fn_blocks /\
  fn_entry_label func = fn_entry_label other /\
  (!lbl. fn_first_repeat_label func lbl ==> num_preds func lbl = 2) ==>
  !lbl. fn_first_repeat_label other lbl ==> num_preds other lbl = 2
Proof
  strip_tac >> rpt strip_tac >>
  `fn_first_repeat_label func lbl` by metis_tac[reordered_first_repeat_label] >>
  `PERM (block_preds func lbl) (block_preds other lbl)` by
    simp[block_preds_def, PERM_FILTER] >>
  metis_tac[PERM_LENGTH, num_preds_def]
QED

Theorem block_segment_first_repeat_preds:
  whole.fn_blocks = pre ++ segment.fn_blocks ++ post /\
  (!src entry. fn_entry_label segment = SOME entry ==> ~fn_cfg_edge segment src entry) /\
  (!src dst. fn_cfg_edge whole src dst /\ (rank dst : num) <= rank src ==>
     num_preds whole dst <= 2 /\
     ?inside. inside src /\
       (!entry. fn_entry_label segment = SOME entry ==> ~inside entry) /\
       (!p q. fn_cfg_edge whole p q /\ inside q /\ q <> dst ==> inside p)) ==>
  !lbl. fn_first_repeat_label segment lbl ==> num_preds segment lbl = 2
Proof
  strip_tac >> rpt strip_tac >>
  `!src dst. fn_cfg_edge segment src dst ==> fn_cfg_edge whole src dst` by
    (simp[fn_cfg_edge_def] >> metis_tac[MEM_APPEND]) >>
  `?src. fn_cfg_edge segment src lbl /\ rank lbl <= rank src` by
    (irule first_repeat_label_closing_edge >> simp[] >>
     rpt strip_tac >>
     qpat_x_assum `!src dst. _ /\ _ ==> _`
       (qspecl_then [`LAST path`,`dst`] mp_tac) >>
     impl_tac >- metis_tac[] >> strip_tac >>
     irule path_to_single_entry_region >> simp[] >>
     qexistsl [`segment`, `inside`] >> simp[] >> metis_tac[]) >>
  `num_preds whole lbl <= 2` by metis_tac[] >>
  `num_preds segment lbl <= num_preds whole lbl` by
    simp[num_preds_def, block_preds_def, FILTER_APPEND] >>
  `2 <= num_preds segment lbl` by metis_tac[fn_first_repeat_label_num_preds_lower_bound] >>
  decide_tac
QED

Triviality package_internal_blocks_segments_contiguous:
  !descs blocks entry funcs.
    package_internal_blocks descs blocks = SOME (entry,funcs) ==>
    (?rest. blocks = entry ++ rest) /\
    !func. MEM func funcs ==> ?pre post. blocks = pre ++ func.fn_blocks ++ post
Proof
  Induct >- simp[package_internal_blocks_def] >>
  gen_tac >> PairCases_on `h` >>
  simp[package_internal_blocks_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[mk_internal_function_metadata] >>
  drule split_blocks_at_partition >> strip_tac >>
  first_x_assum drule >> strip_tac
  >- (qexists_tac `suffix` >> simp[])
  >- (qexistsl_tac [`entry`,`rest`] >> simp[]) >>
  qpat_x_assum `!func. MEM func _ ==> _` drule >> strip_tac >>
  rename1 `suffix = pre ++ _ ++ post` >>
  qexistsl_tac [`entry ++ pre`,`post`] >> simp[APPEND_ASSOC]
QED

Triviality fn_entry_label_order_abi_encode_blocks:
  func.fn_blocks = blocks /\ other.fn_blocks = order_abi_encode_blocks blocks ==>
  fn_entry_label func = fn_entry_label other
Proof
  Cases_on `blocks` >>
  simp[fn_entry_label_def, entry_block_def, NULL_EQ, order_abi_encode_blocks_entry]
QED

Theorem extracted_function_segment:
  extract_context_with_internals entry_label ints st = SOME (ctx,data) /\
  MEM func ctx.ctx_functions ==>
  ?pre raw post.
    all_blocks st = pre ++ raw.fn_blocks ++ post /\
    PERM raw.fn_blocks func.fn_blocks /\
    fn_entry_label raw = fn_entry_label func
Proof
  simp[extract_context_with_internals_def, GSYM all_blocks_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  drule package_internal_blocks_segments_contiguous >> strip_tac >>
  fs[mk_venom_context_def, MEM_MAP]
  >- (qexistsl_tac [`[]`,`mk_raw_function entry_label entry_blocks`,`rest`] >>
      simp[mk_raw_function_def, Once PERM_SYM, order_abi_encode_blocks_perm] >>
      irule fn_entry_label_order_abi_encode_blocks >>
      qexists_tac `entry_blocks` >> simp[mk_raw_function_def]) >>
  rename1 `MEM raw funcs` >>
  qpat_x_assum `!func. MEM func funcs ==> _` drule >> strip_tac >>
  rename1 `all_blocks st = pre ++ raw.fn_blocks ++ post` >>
  qexistsl_tac [`pre`,`raw`,`post`] >>
  simp[Once PERM_SYM, order_abi_encode_blocks_perm] >>
  conj_tac >- metis_tac[] >>
  irule fn_entry_label_order_abi_encode_blocks >>
  qexists_tac `raw.fn_blocks` >> simp[]
QED

Theorem extracted_functions_first_repeat_preds:
  extract_context_with_internals entry_label ints st = SOME (ctx,data) /\
  (!pre segment suffix func. all_blocks st = pre ++ segment ++ suffix /\
    func.fn_blocks = segment ==>
    !lbl. fn_first_repeat_label func lbl ==> num_preds func lbl = 2) ==>
  !func lbl. MEM func ctx.ctx_functions /\ fn_first_repeat_label func lbl ==>
    num_preds func lbl = 2
Proof
  rpt strip_tac >> drule_all extracted_function_segment >> strip_tac >>
  irule (MP_CANON permuted_blocks_first_repeat_preds) >> simp[] >>
  qexists_tac `raw` >> simp[] >> metis_tac[]
QED
