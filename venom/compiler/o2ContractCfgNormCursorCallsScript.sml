Theory o2ContractCfgNormCursorCalls
Ancestors
  o2DataLabelRefs
  o2CfgNormShape o2DataLayout o2CfgNormOneSplit o2CfgNormFrameFuel
  o2ContractCfgNormCursors cfgNormSupplySim
  o1PassLift venomExecSemantics venomInst venomState stateFrame calleeTransport
  list rich_list pair option

Theorem cfg_norm_cursors_call_head_o2[local]:
  cfg_norm_cursors_o2 P C (round::rounds)
    (((inst,a),pending)::((callinst,v),other)::cursors) /\
  callinst.inst_opcode = INVOKE /\ decode_invoke callinst = SOME(nm,ops) /\
  eval_operands ops v = SOME args /\ setup_callee callee args v = SOME cs ==>
  inst = callinst /\ pending = NONE /\ eval_operands ops a = SOME args /\
  setup_callee callee args a = SOME (cs with vs_labels := a.vs_labels)
Proof
  strip_tac >>
  qpat_x_assum `cfg_norm_cursors_o2 P C (_::_) (_::_)` mp_tac >>
  simp[Once cfg_norm_cursors_o2_cases] >> strip_tac >> gvs[]
  >- (rename1 `MEM (supply_block_image pred target split repls bb) next_fn.fn_blocks` >>
      `(EL v.vs_inst_idx bb.bb_instructions).inst_opcode = INVOKE` by
        metis_tac[supply_block_image_index] >>
      `EL v.vs_inst_idx (supply_block_image pred target split repls bb).bb_instructions =
       EL v.vs_inst_idx bb.bb_instructions` by
        simp[supply_block_image_body_index, is_terminator_def] >>
      simp[] >> conj_tac
      >- (`inst_value_operands (EL v.vs_inst_idx bb.bb_instructions) = ops` by
            fs[decode_invoke_def, inst_value_operands_def, AllCaseEqs()] >>
          `eval_operands ops a = eval_operands ops v` suffices_by simp[] >>
          irule eval_operands_agree >> rpt strip_tac >>
          metis_tac[o2_edge_value_operands, value_operands_subset, EL_MEM]) >>
      `setup_callee callee args a = setup_callee callee args (v with vs_labels := a.vs_labels)` by
        (irule setup_callee_execution_frame >> fs[supply_state_agree_def]) >>
      qpat_assum `setup_callee callee args a = _`
        (fn th => pure_once_rewrite_tac [th]) >>
      mp_tac (Q.INST [`f` |-> `callee`, `s` |-> `v`, `m` |-> `v.vs_labels`,
                       `n` |-> `a.vs_labels`, `u` |-> `cs`]
                o2_setup_callee_relabel) >>
      simp[]) >>
  fs[o2_cfg_split_edge_def, o2_cfg_split_shape_def] >>
  imp_res_tac supply_norm_inv_projections >>
  drule_all supply_split_index_shape >> simp[]
QED

Theorem cfg_norm_cursors_execution_frame_o2:
  !P C rounds cursors. cfg_norm_cursors_o2 P C rounds cursors ==>
  !inst v pending. LAST cursors = ((inst,v),pending) ==>
    EVERY (\((i,a),other). frame_agree_at ShapeO2 a v) cursors
Proof
  ho_match_mp_tac cfg_norm_cursors_o2_ind >> rpt strip_tac >> gvs[]
  >- simp[frame_agree_at_o2_mask] >>
  `frame_agree_at ShapeO2 a v` by
    fs[frame_agree_at_def, supply_state_agree_def, Excl "execution_frame_def"] >>
  fs[frame_agree_at_o2_mask, Excl "execution_frame_def"]
QED

Theorem cfg_norm_cursors_invoke_o2:
  !P rounds C cursors callinst v nm ops args callee cs.
    cfg_norm_cursors_o2 P C rounds cursors /\
    LAST cursors = ((callinst,v),NONE) /\ callinst.inst_opcode = INVOKE /\
    decode_invoke callinst = SOME(nm,ops) /\ eval_operands ops v = SOME args /\
    setup_callee callee args v = SOME cs ==>
    EVERY (\((i,a),pending). i = callinst /\ pending = NONE /\
      eval_operands ops a = SOME args /\ setup_callee callee args a = SOME (cs with vs_labels := a.vs_labels))
      cursors
Proof
  rpt gen_tac >> pure_once_rewrite_tac [GSYM AND_IMP_INTRO] >> disch_tac >>
  map_every qid_spec_tac [`cs`, `callee`, `args`, `ops`, `nm`, `v`, `callinst`] >>
  pop_assum mp_tac >> map_every qid_spec_tac [`cursors`, `rounds`, `C`, `P`] >>
  ho_match_mp_tac cfg_norm_cursors_o2_strongind >>
  pure_rewrite_tac [LAST_CONS, NOT_CONS_NIL, LAST_DEF] >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac
  >- (gvs[] >> drule calleeTransportTheory.setup_callee_shared_fields >>
      simp[venom_state_component_equality]) >>
  qpat_x_assum `!callinst v nm ops args callee cs. _`
    (drule_all_then mp_tac) >>
  pure_rewrite_tac [Once EVERY_DEF] >> simp[] >> strip_tac
  >- (drule_all_then assume_tac cfg_norm_cursors_o2_body >>
      gvs[] >> drule_all cfg_norm_cursors_call_head_o2 >>
      simp[venom_state_fupdcanon]) >>
  fs[o2_cfg_split_edge_def, o2_cfg_split_shape_def] >>
  imp_res_tac supply_norm_inv_projections >>
  drule_all supply_split_index_shape >> simp[]
QED

Theorem cfg_norm_cursors_call_o2:
  cfg_norm_cursors_o2 P C rounds cursors /\
  HD cursors = ((first,a),pending) /\ LAST cursors = ((callinst,v),NONE) /\
  callinst.inst_opcode = INVOKE /\ decode_invoke callinst = SOME(nm,ops) /\
  eval_operands ops v = SOME args /\ setup_callee callee9 args v = SOME cs /\
  fn_entry_label callee8 = fn_entry_label callee9 ==>
  first = callinst /\ pending = NONE /\ eval_operands ops a = SOME args /\
  setup_callee callee8 args a = SOME (cs with vs_labels := a.vs_labels) /\
  fn_entry_state callee8 (cs with vs_labels := a.vs_labels) /\ fn_entry_state callee9 cs
Proof
  strip_tac >> Cases_on `cursors`
  >- fs[Once cfg_norm_cursors_o2_cases] >>
  drule_all cfg_norm_cursors_invoke_o2 >> gvs[] >>
  metis_tac[setup_callee_entry_label, setup_callee_fn_entry_state]
QED
