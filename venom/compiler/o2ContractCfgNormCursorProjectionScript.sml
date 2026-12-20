Theory o2ContractCfgNormCursorProjection
Ancestors
  o2DataLabelRefs
  o2CfgNormShape o2DataLayout o2CfgNormCut o2CfgNormOneSplit
  o2CfgNormFrameObservations unitTransformDefs
  o2ContractCfgNormCursors o1ContractCfgNorm cfgNormSupplySim cfgNormDefs
  o1PassLift simplifyCfgSimTools venomExecSemantics venomExecProofs
  venomInst venomState venomWf unitShapeDefs unitMemInv contextCodegenRel
  stateFrame ctxLookupAgreeHelpers list rich_list pair option

Theorem cfg_norm_cursors_head_projection_o2[local]:
  cfg_norm_cursors_o2 P C
    ((s,fn,meta)::(s1,next_fn,meta1)::rounds)
    (((inst,a),pending)::((next,v),other)::cursors) ==>
  mem_corr inst a next v /\
  (inst_mem_ranges next v <> [] /\ ~in_revert_forward next_fn v ==>
    ~in_revert_forward fn a)
Proof
  simp[Once cfg_norm_cursors_o2_cases] >> strip_tac >> gvs[]
  >- suspend "body" >>
  suspend "split"
QED

Resume cfg_norm_cursors_head_projection_o2[body]:
  qabbrev_tac `edge = <|ocs_pred := pred; ocs_target := target;
                       ocs_forward := split; ocs_repls := repls|>` >>
  qabbrev_tac `i = EL v.vs_inst_idx bb.bb_instructions` >>
  qabbrev_tac `j = EL v.vs_inst_idx
    (supply_block_image pred target split repls bb).bb_instructions` >>
  `!op. MEM op (inst_value_operands i) ==> eval_operand op a = eval_operand op v` by
    (`MEM i bb.bb_instructions` by simp[Abbr `i`, EL_MEM] >>
     metis_tac[o2_edge_value_operands, value_operands_subset]) >>
  Cases_on `inst_mem_ranges j v = []` >> simp[]
  >- (`dalloca_no_wrap i a ==> dalloca_no_wrap j v` by
       (`j.inst_opcode = i.inst_opcode` by
          simp[Abbr `i`, Abbr `j`, supply_block_image_index] >>
        reverse (Cases_on `j.inst_opcode = DALLOCA`)
        >- simp[dalloca_no_wrap_def] >>
        `i.inst_opcode = DALLOCA` by metis_tac[] >>
        `j = i` by
          (`supply_inst_image pred.bb_label target.bb_label split.bb_label repls i j` by
             simp[Abbr `i`, Abbr `j`, supply_block_image_index_image] >>
           qpat_x_assum `supply_inst_image _ _ _ _ i j` mp_tac >>
           simp[supply_inst_image_def, is_terminator_def]) >>
        `a.vs_fmp = v.vs_fmp` by fs[supply_state_agree_def, execution_frame_def] >>
        `inst_value_operands i = i.inst_operands` by simp[inst_value_operands_def] >>
        simp[dalloca_no_wrap_def] >> metis_tac[MEM]) >>
      fs[mem_corr_def, supply_state_agree_def, execution_frame_def]) >>
  `get_instruction bb v.vs_inst_idx = SOME i` by
    simp[get_instruction_def, Abbr `i`] >>
  `get_instruction (o2_split_image edge bb) v.vs_inst_idx = SOME j` by
    simp[get_instruction_def, o2_split_image_def, Abbr `edge`,
         supply_block_image_length, Abbr `j`] >>
  `i = j` by (drule_all o2_split_frame_mem_index >> simp[]) >>
  conj_tac
  >- (gvs[] >> irule o2_frame_mem_same_inst >> simp[] >> metis_tac[]) >>
  `o2_cfg_split_shape (s,fn) edge (s1,next_fn)` by fs[o2_cfg_split_edge_def] >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
    fs[o2_cfg_split_shape_def, supply_norm_inv_def, wf_function_def, fn_labels_def] >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by metis_tac[MEM_lookup_block] >>
  `lookup_block bb.bb_label next_fn.fn_blocks = SOME (o2_split_image edge bb)` by
    (drule_all o2_split_image_lookup >> simp[]) >>
  strip_tac >> strip_tac >>
  `in_revert_forward next_fn v` by (irule o2_split_frame_revert_forward >> metis_tac[]) >>
  gvs[]
QED

Resume cfg_norm_cursors_head_projection_o2[split]:
  qabbrev_tac `j = EL v.vs_inst_idx split.bb_instructions` >>
  `MEM j split.bb_instructions` by simp[Abbr `j`, EL_MEM] >>
  `build_split_block_supply s pred target = (split,repls,s1)` by
    fs[o2_cfg_split_edge_def, o2_cfg_split_shape_def] >>
  `j.inst_opcode = ASSIGN \/ j.inst_opcode = JMP` by
    (drule supply_split_opcodes >> simp[EVERY_MEM] >> disch_then drule >> simp[]) >>
  `inst_mem_ranges j v = []` by (irule supply_inst_mem_ranges_empty >> gvs[]) >>
  gvs[mem_corr_def, supply_state_agree_def, execution_frame_def, dalloca_no_wrap_def]
QED

Finalise cfg_norm_cursors_head_projection_o2[local]

(* A nonempty last footprint forces a nonempty footprint at the next cell. *)
Theorem cfg_norm_cursors_projection_cons_o2[local]:
  cfg_norm_cursors_o2 P C
    ((s,fn,meta)::(s1,next_fn,meta1)::rounds)
    (((inst,a),pending)::((next,v),other)::cursors) /\
  mem_corr next v j w /\
  (inst_mem_ranges j w <> [] ==> ~in_revert_forward g w ==>
    ~in_revert_forward next_fn v) ==>
  mem_corr inst a j w /\
  (inst_mem_ranges j w <> [] ==> ~in_revert_forward g w ==>
    ~in_revert_forward fn a)
Proof
  strip_tac >> drule cfg_norm_cursors_head_projection_o2 >> strip_tac >>
  conj_tac >- metis_tac[mem_corr_trans] >>
  ntac 2 strip_tac >>
  `inst_mem_ranges next v <> []` by
    (qpat_x_assum `mem_corr next v j w` mp_tac >> simp[mem_corr_def] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem cfg_norm_cursors_projection_o2:
  !P rounds C cursors s f meta t g i a pending j v.
  cfg_norm_cursors_o2 P C rounds cursors /\
  HD rounds = (s,f,meta) /\ LAST rounds = (t,g,NONE) /\
  HD cursors = ((i,a),pending) /\ LAST cursors = ((j,v),NONE) ==>
  mem_corr i a j v /\
  (inst_mem_ranges j v <> [] /\ ~in_revert_forward g v ==>
    ~in_revert_forward f a)
Proof
  pure_rewrite_tac[GSYM AND_IMP_INTRO] >> rpt gen_tac >> disch_tac >>
  map_every qid_spec_tac [`v`,`j`,`pending`,`a`,`i`,`g`,`t`,`meta`,`f`,`s`] >>
  pop_assum mp_tac >> map_every qid_spec_tac [`cursors`,`rounds`,`C`,`P`] >>
  ho_match_mp_tac cfg_norm_cursors_o2_strongind >>
  simp[supply_mem_corr_refl] >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `cfg_norm_cursors_o2 P C
        ((s,fn,SOME(pred,target,split,repls))::(s1,next_fn,meta)::rounds)
        (((EL a.vs_inst_idx bb.bb_instructions,a),NONE)::
         ((EL v.vs_inst_idx (supply_block_image pred target split repls bb).bb_instructions,v),
           pending)::cursors)` by
        (irule cfg_norm_cursors_o2_body >> simp[] >> qexists_tac `bb` >> simp[]) >>
      rpt gen_tac >> ntac 2 strip_tac >>
      qpat_assum `!t g j w. LAST _ = _ ==> _` (drule_all_then strip_assume_tac) >>
      drule_all cfg_norm_cursors_projection_cons_o2 >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  `cfg_norm_cursors_o2 P C
    ((s,fn,SOME(pred,target,split,repls))::(s1,next_fn,meta)::rounds)
    (((inst,a),SOME(u,k))::((EL v.vs_inst_idx split.bb_instructions,v),pending)::cursors)` by
    (irule cfg_norm_cursors_o2_split >> simp[]) >>
  rpt gen_tac >> ntac 2 strip_tac >>
  qpat_assum `!t g j w. LAST _ = _ ==> _` (drule_all_then strip_assume_tac) >>
  drule_all cfg_norm_cursors_projection_cons_o2 >> simp[]
QED
