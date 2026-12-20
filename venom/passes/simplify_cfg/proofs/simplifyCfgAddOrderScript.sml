Theory simplifyCfgAddOrder
Ancestors
  simplifyCfgInvariant simplifyCfgDefs simplifyCfgPhiRepair
  simplifyCfgShape simplifyCfgStruct simplifyCfgCorrectness simplifyCfgLabelProps
  icfOutputsSingle cfgTransform venomInst venomWf venomFnInstsProofs list rich_list pred_set

Theorem simplify_cfg_fn_add_label_first:
  EVERY (\i. i.inst_opcode = ADD ==>
    ~?op l. i.inst_operands = [op; Label l]) (fn_insts fn) ==>
  EVERY (\i. i.inst_opcode = ADD ==>
    ~?op l. i.inst_operands = [op; Label l]) (fn_insts (simplify_cfg_fn fn))
Proof
  strip_tac >> simp[simplify_cfg_fn_def] >>
  irule simplify_cfg_fn_with_labels_every >>
  simp[fix_phi_inst_def, subst_label_inst_def, update_phi_bypass_def,
       canon_jnz_inst_def, subst_block_labels_inst_def, subst_label_map_inst_def] >>
  rpt conj_tac >> rpt gen_tac >>
  rpt (CASE_TAC >> gvs[]) >> gvs[]
  >- (strip_tac >> strip_tac >> qx_genl_tac [`op`, `label`] >> strip_tac >>
      fs[MAP_EQ_CONS] >> rename1 `Label label = subst_label_op al bl last` >>
      Cases_on `last` >> gvs[subst_label_op_def]) >>
  strip_tac >> strip_tac >> gvs[is_block_label_opcode_def, is_terminator_def]
QED

Triviality simplify_cfg_fn_writer_origins:
  JMP NOTIN ops /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) ==>
  !i. MEM i (fn_insts (simplify_cfg_fn fn)) ==>
    ?old. MEM old (fn_insts fn) /\ i.inst_id = old.inst_id /\
          i.inst_outputs = old.inst_outputs /\
          (i.inst_opcode IN ops ==> i.inst_opcode = old.inst_opcode)
Proof
  strip_tac >>
  `EVERY (\i. i.inst_opcode <> PHI /\
    ?old. MEM old (fn_insts fn) /\ i.inst_id = old.inst_id /\
          i.inst_outputs = old.inst_outputs /\
          (i.inst_opcode IN ops ==> i.inst_opcode = old.inst_opcode))
    (fn_insts (FST (simplify_cfg_fn_with_labels fn)))` suffices_by
    (simp[simplify_cfg_fn_def, EVERY_MEM] >> metis_tac[]) >>
  irule simplify_cfg_fn_with_labels_every >>
  simp[fix_phi_inst_def, update_phi_bypass_def, subst_label_inst_def, canon_jnz_inst_shape] >>
  rpt conj_tac
  >- (rpt strip_tac >> Cases_on `(canon_jnz_inst i).inst_opcode = JMP` >>
      gvs[] >> metis_tac[canon_jnz_inst_not_jmp])
  >- (rpt gen_tac >> Cases_on `is_block_label_opcode i.inst_opcode` >>
      simp[subst_block_labels_inst_def, subst_label_map_inst_def]) >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem simplify_cfg_fn_singleton_writers:
  JMP NOTIN ops /\ wf_function fn /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
  EVERY (\i. i.inst_opcode IN ops ==> LENGTH i.inst_outputs = 1) (fn_insts fn) /\
  icf_outputs_single_def ops fn ==>
  EVERY (\i. i.inst_opcode IN ops ==> LENGTH i.inst_outputs = 1)
    (fn_insts (simplify_cfg_fn fn)) /\
  icf_outputs_single_def ops (simplify_cfg_fn fn)
Proof
  strip_tac >>
  `wf_function (simplify_cfg_fn fn)` by metis_tac[simplify_cfg_preserves_wf_function] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts (simplify_cfg_fn fn)))` by
    fs[wf_function_def, fn_inst_ids_distinct_def, fn_insts_def, fn_insts_blocks_map_id] >>
  mp_tac simplify_cfg_fn_writer_origins >> asm_rewrite_tac [] >>
  strip_tac >>
  `EVERY (\i. i.inst_opcode IN ops ==> LENGTH i.inst_outputs = 1)
     (fn_insts (simplify_cfg_fn fn))` by (fs[EVERY_MEM] >> metis_tac[]) >>
  simp[] >> irule icf_outputs_single_def_from_singletons >> simp[] >> rpt strip_tac >>
  rename1 `MEM v i.inst_outputs` >>
  `?old. MEM old (fn_insts fn) /\ i.inst_id = old.inst_id /\
         i.inst_outputs = old.inst_outputs /\ old.inst_opcode = i.inst_opcode` by metis_tac[] >>
  `i.inst_outputs = [v]` by
    (`?x. i.inst_outputs = [x]` by (gvs[EVERY_MEM, LENGTH_EQ_NUM_compute] >> metis_tac[]) >>
     gvs[]) >>
  qabbrev_tac `writers = FILTER (\j. MEM v j.inst_outputs) (fn_insts (simplify_cfg_fn fn))` >>
  `MEM i writers` by simp[Abbr `writers`, MEM_FILTER] >>
  `EVERY (\j. j.inst_id = i.inst_id) writers` by
    (simp[Abbr `writers`, EVERY_MEM, MEM_FILTER] >> rpt strip_tac >>
     `?orig. MEM orig (fn_insts fn) /\ j.inst_id = orig.inst_id /\
             j.inst_outputs = orig.inst_outputs` by metis_tac[] >>
     `orig = old` by metis_tac[icf_outputs_single_def_writer, IN_SING] >> gvs[]) >>
  `ALL_DISTINCT (MAP (\j. j.inst_id) writers)` by
    (simp[Abbr `writers`] >> metis_tac[sublist_ALL_DISTINCT, MAP_SUBLIST, FILTER_sublist]) >>
  Cases_on `writers` >> gvs[] >> Cases_on `t` >> gvs[]
QED

Theorem simplify_cfg_fn_dalloca_writers:
  wf_function fn /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
  EVERY (\i. i.inst_opcode = DALLOCA ==> LENGTH i.inst_outputs = 1) (fn_insts fn) /\
  icf_outputs_single_def {DALLOCA} fn ==>
  EVERY (\i. i.inst_opcode = DALLOCA ==> LENGTH i.inst_outputs = 1)
    (fn_insts (simplify_cfg_fn fn)) /\
  icf_outputs_single_def {DALLOCA} (simplify_cfg_fn fn)
Proof
  mp_tac (Q.INST [`ops` |-> `{DALLOCA}`] simplify_cfg_fn_singleton_writers) >>
  simp[]
QED

Theorem simplify_cfg_fn_single_writers:
  wf_function fn /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
  fn_inst_wf fn /\ icf_outputs_single_def {DALLOCA} fn ==>
  icf_outputs_single_def {DALLOCA} (simplify_cfg_fn fn)
Proof
  strip_tac >> irule (cj 2 simplify_cfg_fn_dalloca_writers) >> simp[] >>
  fs[fn_inst_wf_def, fn_insts_def, fn_insts_blocks_mem, EVERY_MEM] >>
  rpt strip_tac >> rename1 `inst.inst_opcode = DALLOCA` >>
  `inst_wf inst` by metis_tac[] >> gvs[inst_wf_def]
QED
