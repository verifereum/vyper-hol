Theory mem2varDefiniteAssignment
Ancestors
  mem2varCorrectness mem2varBlockSimHelpers mem2varProofs mem2varDefs
  mem2varSupplyIdEquiv mem2varRawRecordDistinct venomRunIdEquiv
  passTransform venomWf venomWfProps venomInst
  venomExecProofs venomFnInstsProofs list rich_list arithmetic option pair

Theorem raw_blocks[local,simp]:
  (m2v_transform_function_raw fn).fn_blocks = MAP (m2v_bt fn) fn.fn_blocks
Proof
  simp[m2v_transform_eq_fmt, function_map_transform_def]
QED

Theorem raw_entry_label[local,simp]:
  fn_entry_label (m2v_transform_function_raw fn) = fn_entry_label fn
Proof
  Cases_on ‘fn.fn_blocks’ >>
  simp[fn_entry_label_def, entry_block_def, m2v_bt_preserves_label]
QED

Theorem raw_cfg_edge[local,simp]:
  wf_function fn ==>
  (fn_cfg_edge (m2v_transform_function_raw fn) a b <=> fn_cfg_edge fn a b)
Proof
  strip_tac >>
  simp[fn_cfg_edge_def, MEM_MAP, PULL_EXISTS, m2v_bt_preserves_label] >>
  ‘!bb. MEM bb fn.fn_blocks ==> bb_succs (m2v_bt fn bb) = bb_succs bb’ by
    metis_tac[wf_function_def, m2v_bt_succs] >>
  metis_tac[]
QED

Theorem raw_cfg_path[local,simp]:
  !path. wf_function fn ==>
  (is_fn_path (m2v_transform_function_raw fn) path <=> is_fn_path fn path)
Proof
  Induct >> simp[is_fn_path_def] >>
  Cases_on ‘path’ >> simp[is_fn_path_def]
QED

Theorem rewrite_block_mem[local]:
  MEM out (m2v_bt fn bb).bb_instructions <=>
  ?inst. MEM inst bb.bb_instructions /\ MEM out (m2v_rewrite_inst fn inst)
Proof
  simp[m2v_bt_instructions, MEM_FLAT, MEM_MAP, PULL_EXISTS]
QED

Theorem flat_map_order[local]:
  i < j /\ j < LENGTH xs /\
  MEM d (f (EL i xs)) /\ MEM u (f (EL j xs)) ==>
  ?k l. k < l /\ l < LENGTH (FLAT (MAP f xs)) /\
        EL k (FLAT (MAP f xs)) = d /\ EL l (FLAT (MAP f xs)) = u
Proof
  strip_tac >> drule_all EL_SPLIT_2 >>
  disch_then (qx_choosel_then [‘p’, ‘m’, ‘s’] assume_tac) >>
  qpat_x_assum ‘MEM d _’
    (qx_choosel_then [‘dp’, ‘ds’] assume_tac o REWRITE_RULE [MEM_SPLIT]) >>
  qpat_x_assum ‘MEM u _’
    (qx_choosel_then [‘up’, ‘us’] assume_tac o REWRITE_RULE [MEM_SPLIT]) >>
  ‘FLAT (MAP f xs) =
    (FLAT (MAP f p) ++ dp) ++ d::((ds ++ FLAT (MAP f m) ++ up) ++
      u::(us ++ FLAT (MAP f s)))’ by
    (qpat_assum ‘xs = _’ (fn th => CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [th]))) >>
     simp[MAP_APPEND, FLAT_APPEND, APPEND_ASSOC]) >>
  qabbrev_tac ‘prefix = FLAT (MAP f p) ++ dp’ >>
  qabbrev_tac ‘middle = ds ++ FLAT (MAP f m) ++ up’ >>
  qexistsl_tac [‘LENGTH prefix’, ‘LENGTH prefix + SUC (LENGTH middle)’] >>
  qpat_x_assum ‘FLAT (MAP f xs) = _’ SUBST1_TAC >>
  simp[EL_APPEND_EQN, EL]
QED

Theorem rewrite_writes_on_paths[local]:
  wf_function fn /\ MEM bb fn.fn_blocks /\
  OPTREL (\inst out. MEM out (m2v_rewrite_inst fn inst)) point point' /\
  (!inst. MEM inst (fn_insts fn) /\ P inst ==>
          ?out. MEM out (m2v_rewrite_inst fn inst) /\ MEM v out.inst_outputs) /\
  writes_on_all_paths P fn bb point ==>
  def_on_all_paths (m2v_transform_function_raw fn) (m2v_bt fn bb) point' v
Proof
  strip_tac >>
  simp[def_on_all_paths_def, m2v_bt_preserves_label] >> rpt strip_tac >>
  qpat_x_assum ‘writes_on_all_paths _ _ _ _’
    (mp_tac o Q.SPEC ‘path’ o REWRITE_RULE [writes_on_all_paths_def]) >>
  simp[] >> strip_tac
  >- (disj1_tac >>
      ‘MEM w_inst (fn_insts fn)’ by metis_tac[MEM_fn_insts] >>
      qpat_assum ‘!inst. MEM inst (fn_insts fn) /\ _ ==> _’
        (qspec_then ‘w_inst’ mp_tac) >>
      impl_tac >- simp[] >> strip_tac >>
      qexistsl_tac [‘k’, ‘m2v_bt fn w_bb’, ‘out’] >>
      simp[MEM_MAP, PULL_EXISTS, rewrite_block_mem, m2v_bt_preserves_label] >>
      metis_tac[]) >>
  disj2_tac >>
  ‘MEM (EL i bb.bb_instructions) (fn_insts fn)’ by metis_tac[MEM_fn_insts, EL_MEM] >>
  qpat_assum ‘!inst. MEM inst (fn_insts fn) /\ _ ==> _’
    (qspec_then ‘EL i bb.bb_instructions’ mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  Cases_on ‘point’ >> Cases_on ‘point'’ >> gvs[OPTREL_def]
  >- (‘MEM out (m2v_bt fn bb).bb_instructions’ by
        metis_tac[rewrite_block_mem, EL_MEM] >>
      fs[MEM_EL] >> metis_tac[]) >>
  ‘?k l. k < l /\ l < LENGTH (m2v_bt fn bb).bb_instructions /\
         EL k (m2v_bt fn bb).bb_instructions = out /\
         EL l (m2v_bt fn bb).bb_instructions = x'’ by
     (simp[m2v_bt_instructions] >>
      irule flat_map_order >> metis_tac[]) >>
  qexists_tac ‘k’ >> simp[] >>
  ‘k < LENGTH (m2v_bt fn bb).bb_instructions’ by decide_tac >>
  simp[] >> metis_tac[]
QED

Theorem rewrite_preserves_outputs[local]:
  inst_wf inst /\ MEM v inst.inst_outputs ==>
  ?out. MEM out (m2v_rewrite_inst fn inst) /\ MEM v out.inst_outputs
Proof
  strip_tac >>
  ‘inst.inst_opcode <> MSTORE’ by
    (strip_tac >> gvs[Once inst_wf_def]) >>
  simp[m2v_rewrite_inst_def] >>
  Cases_on ‘FIND (\(ao, _, _). MEM (Var ao) inst.inst_operands)
                 (m2v_promo_list fn)’ >> simp[] >>
  PairCases_on ‘x’ >>
  simp[m2v_promote_inst_def] >>
  rpt (CASE_TAC >> gvs[]) >> metis_tac[]
QED

Theorem rewrite_operand_source[local]:
  m2v_promo_sizes_bounded fn /\
  MEM out (m2v_rewrite_inst fn inst) /\ MEM (Var v) out.inst_operands ==>
  MEM (Var v) inst.inst_operands \/
  (?ao. MEM (ao,v,32) (m2v_promo_list fn) /\
        (inst.inst_opcode = MLOAD \/ inst.inst_opcode = RETURN) /\
        MEM (Var ao) inst.inst_operands)
Proof
  simp[m2v_rewrite_inst_def] >>
  Cases_on ‘FIND (\(ao, _, _). MEM (Var ao) inst.inst_operands)
                 (m2v_promo_list fn)’ >> simp[] >> strip_tac >> gvs[] >>
  PairCases_on ‘x’ >> gvs[] >>
  ‘MEM (x0,x1,x2) (m2v_promo_list fn)’ by metis_tac[FIND_MEM] >>
  ‘MEM (Var x0) inst.inst_operands’ by (drule FIND_P >> simp[]) >>
  ‘32 <= x2’ by
    (qpat_assum ‘m2v_promo_sizes_bounded fn’
       (mp_tac o Q.SPEC ‘(x0,x1,x2)’ o
        REWRITE_RULE [m2v_promo_sizes_bounded_def, EVERY_MEM]) >> simp[]) >>
  pop_assum mp_tac >>
  qpat_x_assum ‘MEM out (m2v_promote_inst _ _ _ _)’ mp_tac >>
  simp[m2v_promote_inst_def] >>
  rpt (CASE_TAC >> gvs[]) >> rpt strip_tac >> gvs[] >>
  metis_tac[LESS_EQUAL_ANTISYM]
QED

Theorem rewrite_defs_on_paths[local]:
  wf_function fn /\ fn_inst_wf fn /\ MEM bb fn.fn_blocks /\
  OPTREL (\inst out. MEM out (m2v_rewrite_inst fn inst)) point point' /\
  def_on_all_paths fn bb point v ==>
  def_on_all_paths (m2v_transform_function_raw fn) (m2v_bt fn bb) point' v
Proof
  strip_tac >> irule rewrite_writes_on_paths >> simp[] >>
  qexistsl_tac [‘\i. MEM v i.inst_outputs’, ‘point’] >>
  simp[] >> conj_tac
  >- (rpt strip_tac >> irule rewrite_preserves_outputs >>
      metis_tac[fn_inst_wf_MEM]) >>
  qpat_x_assum ‘def_on_all_paths _ _ _ _’ mp_tac >>
  simp[def_on_all_paths_writes_def]
QED

Theorem rewrite_promo_def_on_paths[local]:
  wf_function fn /\ ssa_form fn /\ MEM bb fn.fn_blocks /\
  m2v_promotable_wf fn /\ MEM (ao,pvar,32) (m2v_promo_list fn) /\
  MEM inst bb.bb_instructions /\ MEM out (m2v_rewrite_inst fn inst) /\
  (inst.inst_opcode = MLOAD \/ inst.inst_opcode = RETURN) /\
  MEM (Var ao) inst.inst_operands ==>
  def_on_all_paths (m2v_transform_function_raw fn) (m2v_bt fn bb) (SOME out) pvar
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  ‘m2v_stores_dominate_loads fn ao’ by metis_tac[m2v_promo_stores_dominate] >>
  irule rewrite_writes_on_paths >> simp[] >>
  qexistsl_tac [‘\st. st.inst_opcode = MSTORE /\ MEM (Var ao) st.inst_operands’,
                ‘SOME inst’] >>
  simp[OPTREL_def] >> conj_tac
  >- (rpt strip_tac >> drule fn_insts_mem_block >> strip_tac >>
      drule_all m2v_rewrite_promoted_store >> strip_tac >> simp[]) >>
  fs[m2v_stores_dominate_loads_def] >> metis_tac[]
QED

Theorem rewrite_phi_uses[local]:
  wf_function fn /\ fn_inst_wf fn /\ fn_defs_reach_uses fn /\
  MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
  MEM out (m2v_rewrite_inst fn inst) /\ out.inst_opcode = PHI ==>
  !v pred_bb.
    MEM ((m2v_bt fn pred_bb).bb_label,v) (phi_pairs out.inst_operands) /\
    MEM pred_bb fn.fn_blocks /\
    fn_cfg_edge fn (m2v_bt fn pred_bb).bb_label (m2v_bt fn bb).bb_label ==>
    def_on_all_paths (m2v_transform_function_raw fn) (m2v_bt fn pred_bb) NONE v
Proof
  strip_tac >>
  ‘inst.inst_opcode = PHI’ by metis_tac[m2v_rewrite_inst_preserves_phi] >>
  fs[m2v_rewrite_inst_phi] >>
  simp[m2v_bt_preserves_label] >> rpt strip_tac >>
  irule rewrite_defs_on_paths >> simp[OPTREL_def] >>
  qpat_assum ‘fn_defs_reach_uses fn’
    (mp_tac o Q.SPECL [‘bb’, ‘inst’] o REWRITE_RULE [fn_defs_reach_uses_def]) >>
  simp[] >> metis_tac[]
QED

Theorem rewrite_ordinary_uses[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ fn_defs_reach_uses fn /\
  m2v_promotable_wf fn /\ m2v_promo_sizes_bounded fn /\
  MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
  MEM out (m2v_rewrite_inst fn inst) /\ out.inst_opcode <> PHI /\
  MEM (Var v) out.inst_operands ==>
  def_on_all_paths (m2v_transform_function_raw fn) (m2v_bt fn bb) (SOME out) v
Proof
  strip_tac >>
  ‘inst.inst_opcode <> PHI’ by (strip_tac >> gvs[m2v_rewrite_inst_phi]) >>
  drule_all rewrite_operand_source >> strip_tac
  >- (irule rewrite_defs_on_paths >> simp[] >> qexists_tac ‘SOME inst’ >>
      simp[OPTREL_def] >>
      qpat_assum ‘fn_defs_reach_uses fn’
        (mp_tac o Q.SPECL [‘bb’, ‘inst’] o REWRITE_RULE [fn_defs_reach_uses_def]) >>
      simp[] >> metis_tac[]) >>
  fs[wf_ssa_def] >> irule rewrite_promo_def_on_paths >> simp[] >>
  qexistsl_tac [‘ao’, ‘inst’] >> simp[]
QED

Theorem m2v_transform_defs_reach_uses_raw[local]:
  !fn.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ m2v_promotable_wf fn /\
    m2v_fresh_names_disjoint fn /\ m2v_promo_sizes_bounded fn ==>
    fn_defs_reach_uses (m2v_transform_function_raw fn)
Proof
  rpt strip_tac >>
  ‘fn_defs_reach_uses fn’ by metis_tac[wf_ssa_defs_reach_uses] >>
  simp[fn_defs_reach_uses_def, MEM_MAP, PULL_EXISTS, rewrite_block_mem] >>
  rpt strip_tac >> CASE_TAC
  >- metis_tac[rewrite_phi_uses] >>
  metis_tac[rewrite_ordinary_uses]
QED

Theorem m2v_transform_defs_reach_uses:
  !s fn fn' s'.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ m2v_promotable_wf fn /\
    m2v_fresh_names_disjoint fn /\
    m2v_transform_function_supply s fn = SOME (fn',s') ==>
    fn_defs_reach_uses fn'
Proof
  rpt strip_tac >> drule m2v_supply_id_eq_raw >> strip_tac >>
  irule nonalloc_id_defs_reach_uses >>
  qexists_tac ‘m2v_transform_function_raw fn’ >>
  simp[m2v_raw_distinct_block_insts] >>
  irule m2v_transform_defs_reach_uses_raw >>
  gvs[m2v_transform_function_checked_def]
QED
