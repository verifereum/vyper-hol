Theory o2ContractCfgNormCursorReturns
Ancestors o1ContractCfgNormCursors[qualified,ignore_grammar]
  o2CfgNormShape o2DataLayout o2CfgNormPrimitive o2CfgNormCallOracle
  o2CfgNormOneSplit passSimulationDefs
  o2ContractCfgNormCursors o1ContractCfgNorm
  cfgNormSupplySim cfgNormDefs o1PassLift simplifyCfgSimTools
  venomExecSemantics venomExecProofs venomStepProps venomInst venomState
  venomWf unitShapeDefs contextCodegenRel stateFrame stateEquiv opcodeClass
  ctxLookupAgreeHelpers venomRetProps callLayoutDefs list rich_list pair option

Theorem cfg_norm_cursors_return_final_o2[local]:
  o2_cfg_reads P s fn /\
  active_inst fn callinst a /\ supply_prefix_defined fn a /\ ~a.vs_halted /\
  bind_outputs callinst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state a e)) = SOME w /\
  active_inst fn next (w with vs_inst_idx := SUC a.vs_inst_idx) ==>
  cfg_norm_cursors_o2 P C [(s,fn,NONE)]
    [((next,w with vs_inst_idx := SUC a.vs_inst_idx),NONE)]
Proof
  strip_tac >> `wf_function fn` by gvs[o2_cfg_reads_def, supply_norm_inv_def] >>
  `supply_prefix_defined fn (w with vs_inst_idx := SUC a.vs_inst_idx)` by
    (qpat_x_assum `active_inst fn callinst a` mp_tac >> simp[active_inst_def] >>
     disch_then (qx_choose_then `bb` strip_assume_tac) >>
     irule supply_prefix_defined_return >> metis_tac[]) >>
  `~w.vs_halted` by
    (drule bind_outputs_ok_halted >> simp[]) >>
  irule cfg_norm_cursors_o2_final >> simp[]
QED

Theorem cfg_return_split_opcode[local]:
  o2_cfg_split_edge P (s,f) m edge (t,g) n /\
  k < LENGTH edge.ocs_forward.bb_instructions ==>
  MEM (EL k edge.ocs_forward.bb_instructions).inst_opcode [ASSIGN; JMP]
Proof
  simp[o2_cfg_split_edge_def, o2_cfg_split_shape_def] >> strip_tac >>
  drule supply_split_opcodes >> rewrite_tac[EVERY_EL] >>
  disch_then (qspec_then `k` mp_tac) >> simp[]
QED

Theorem cfg_return_merge_frame[local]:
  frame_agree_at ShapeO2 e e' ==> merge_callee_state a e = merge_callee_state a e'
Proof
  rewrite_tac[frame_agree_at_def] >> disch_tac >>
  drule execution_frame_merge_callee >>
  simp[merge_callee_state_def]
QED

Theorem cfg_norm_cursors_body_return_o2[local]:
  cfg_norm_cursors_o2 P C
    ((s,fn,SOME(pred,target,split,repls))::(s1,next_fn,meta)::rounds)
    (((inst,a),pending)::((callinst,v),other)::cursors) /\
  cfg_norm_cursors_o2 P C ((s1,next_fn,meta)::rounds)
    (((next,w with vs_inst_idx := SUC v.vs_inst_idx),other')::cursors') /\
  callinst.inst_opcode = INVOKE /\ frame_agree_at ShapeO2 e e' /\
  bind_outputs callinst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state v e')) = SOME w ==>
  ?u first. inst.inst_opcode = INVOKE /\
    bind_outputs inst.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state a e)) = SOME u /\
    cfg_norm_cursors_o2 P C
      ((s,fn,SOME(pred,target,split,repls))::(s1,next_fn,meta)::rounds)
      (((first,u with vs_inst_idx := SUC a.vs_inst_idx),NONE)::
        ((next,w with vs_inst_idx := SUC v.vs_inst_idx),other')::cursors')
Proof
  strip_tac >>
  qpat_x_assum `cfg_norm_cursors_o2 P C (_::_::_) (((inst,a),pending)::_)` mp_tac >>
  simp[Once cfg_norm_cursors_o2_cases] >> strip_tac >> gvs[]
  >- (rename1 `supply_state_agree fn a (v with vs_labels := a.vs_labels)` >>
      `wf_function fn /\ wf_function next_fn` by
        fs[o2_cfg_split_edge_def,o2_cfg_split_shape_def,supply_norm_inv_def] >>
      qpat_assum `cfg_norm_cursors_o2 P C _ (((next,w with vs_inst_idx := _),_)::_)`
        (strip_assume_tac o MATCH_MP cfg_norm_cursors_head_o2) >>
      `(EL v.vs_inst_idx bb.bb_instructions).inst_opcode = INVOKE /\
       (EL v.vs_inst_idx (supply_block_image pred target split repls bb).bb_instructions).inst_outputs =
       (EL v.vs_inst_idx bb.bb_instructions).inst_outputs` by
        metis_tac[supply_block_image_index] >>
      qabbrev_tac `v0 = v with vs_labels := a.vs_labels` >>
      qabbrev_tac `w0 = w with vs_labels := a.vs_labels` >>
      qabbrev_tac `e0 = e' with vs_labels := e.vs_labels` >>
      `execution_frame e = execution_frame e0` by
        fs[Excl "execution_frame_def",Abbr `e0`,frame_agree_at_def] >>
      `v0.vs_current_bb = bb.bb_label /\ v0.vs_inst_idx = v.vs_inst_idx` by
        simp[Abbr `v0`] >>
      `active_inst next_fn next (w0 with vs_inst_idx := SUC v0.vs_inst_idx)` by
        (qpat_assum `active_inst next_fn next _` mp_tac >>
         pure_rewrite_tac[active_inst_def] >> simp[Abbr `v0`,Abbr `w0`]) >>
      qabbrev_tac `outs = (EL v.vs_inst_idx bb.bb_instructions).inst_outputs` >>
      `bind_outputs outs ret.iret_values
        (adopt_return_fmp ret (merge_callee_state v0 e0)) = SOME w0` by
        (qabbrev_tac `ret_in = adopt_return_fmp ret (merge_callee_state v e')` >>
         qabbrev_tac `ret_in0 = adopt_return_fmp ret (merge_callee_state v0 e0)` >>
         `ret_in0 = ret_in with vs_labels := a.vs_labels` by
           (Cases_on `ret.iret_adopt_fmp` >>
            simp[Abbr `ret_in`,Abbr `ret_in0`,Abbr `v0`,Abbr `e0`,
                 adopt_return_fmp_def,merge_callee_state_def]) >>
         `bind_outputs outs ret.iret_values ret_in = SOME w` by fs[Abbr `ret_in`] >>
         fs[o2_bind_outputs_label_update, Abbr `w0`]) >>
      qunabbrev_tac `outs` >>
      `a.vs_inst_idx = v0.vs_inst_idx /\ a.vs_inst_idx < LENGTH bb.bb_instructions /\
       bind_outputs (EL a.vs_inst_idx bb.bb_instructions).inst_outputs ret.iret_values
        (adopt_return_fmp ret (merge_callee_state v0 e0)) = SOME w0` by simp[] >>
      drule_all supply_body_return_prefix >> strip_tac >>
      rename1 `bind_outputs _ _ (adopt_return_fmp _ (merge_callee_state a e)) = SOME u` >>
      `u.vs_labels = a.vs_labels /\ ~u.vs_halted` by
        (drule o1FrameLockstepTheory.bind_outputs_labels >> drule bind_outputs_ok_halted >>
         simp[o1FrameLockstepTheory.return_state_labels]) >>
      `w.vs_labels = v.vs_labels` by
        (qpat_assum `bind_outputs _ _ (adopt_return_fmp _ (merge_callee_state v e')) = _`
           (mp_tac o MATCH_MP o1FrameLockstepTheory.bind_outputs_labels) >>
         simp[o1FrameLockstepTheory.return_state_labels]) >>
      `phi_prefix_length bb.bb_instructions <= SUC v.vs_inst_idx` by decide_tac >>
      qexistsl [`u`, `EL (SUC v.vs_inst_idx) bb.bb_instructions`] >>
      gvs[Excl "execution_frame_def",Abbr `v0`,Abbr `w0`] >>
      irule cfg_norm_cursors_o2_body >> simp[venom_state_fupdcanon] >>
      qexists_tac `bb` >> simp[] >> decide_tac) >>
  drule cfg_return_split_opcode >> simp[] >> disch_then drule >> simp[]
QED

Theorem cfg_raw_return_step_o2[local]:
  o2_cfg_split_edge P (s,f) a.vs_labels
    <|ocs_pred := pred; ocs_target := target; ocs_forward := split; ocs_repls := repls|>
    (t,g) v.vs_labels /\
  supply_state_agree f a (v with vs_labels := a.vs_labels) /\
  a.vs_current_bb = v.vs_current_bb /\ a.vs_inst_idx = v.vs_inst_idx /\
  MEM bb f.fn_blocks /\ k < LENGTH bb.bb_instructions /\
  i = EL k bb.bb_instructions /\
  j = EL k (supply_block_image pred target split repls bb).bb_instructions /\
  is_raw_return_opcode j.inst_opcode /\ step_inst fuel D j v = IntRet ret e ==>
  ?u. step_inst fuel C i a = IntRet ret u /\ frame_agree_at ShapeO2 u e
Proof
  strip_tac >>
  `i.inst_opcode = j.inst_opcode` by metis_tac[supply_block_image_index] >>
  `is_raw_return_opcode i.inst_opcode` by metis_tac[] >>
  `i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> JMP /\
   i.inst_opcode <> JNZ /\ i.inst_opcode <> DJMP` by
    (qpat_x_assum `is_raw_return_opcode i.inst_opcode` mp_tac >>
     simp[is_raw_return_opcode_def] >> strip_tac >> simp[]) >>
  `MEM i bb.bb_instructions` by metis_tac[EL_MEM] >>
  `~MEM (Label target.bb_label) (inst_value_operands i) /\
   (!op. MEM op (inst_value_operands i) /\ MEM op i.inst_operands ==>
         eval_operand op a = eval_operand op v)` by
    (drule (REWRITE_RULE [GSYM AND_IMP_INTRO] o2_edge_value_operands) >>
     disch_then (qspecl_then [`v`, `a`, `i`, `bb`] mp_tac) >>
     simp[]) >>
  `supply_inst_image pred.bb_label target.bb_label split.bb_label repls i j` by
    simp[supply_block_image_index_image] >>
  `j = i` by (drule_all o2_plain_inst_image >> simp[]) >>
  `inst_value_operands i = i.inst_operands` by simp[o2_plain_value_operands] >>
  `!op. MEM op i.inst_operands ==> eval_operand op a = eval_operand op v` by
    metis_tac[] >>
  `!x. MEM (Var x) i.inst_operands ==> MEM x (irSupply$fn_ir_vars f)` by
    metis_tac[supply_operand_in_fn] >>
  `step_inst_base i v = IntRet ret e` by metis_tac[step_inst_non_invoke] >>
  qpat_x_assum `i = EL _ _` kall_tac >> qpat_x_assum `j = EL _ _` kall_tac >>
  `?R. o2_cut_result_rel R (step_inst_base i a) (step_inst_base i v)` by
    (irule_at Any o2_relabel_base_step >> simp[terminates_def] >>
     qexists_tac `f` >> simp[]) >>
  pop_assum mp_tac >>
  Cases_on `step_inst_base i a` >>
  simp[step_inst_non_invoke,o2_cut_result_rel_def,frame_result_rel_def,result_with_labels_def,
       frame_agree_at_o2_mask,Excl "execution_frame_def"] >> metis_tac[]
QED

Theorem cfg_norm_cursors_intret_head_o2[local]:
  cfg_norm_cursors_o2 P C (round::rounds)
    (((inst,a),pending)::((next,v),other)::cursors) /\
  step_inst fuel D next v = IntRet ret e ==>
  ?u. step_inst fuel C inst a = IntRet ret u /\ frame_agree_at ShapeO2 u e
Proof
  strip_tac >> drule step_inst_IntRet_opcode >> strip_tac >>
  qpat_x_assum `cfg_norm_cursors_o2 P C (_::_) (_::_)` mp_tac >>
  simp[Once cfg_norm_cursors_o2_cases] >> strip_tac >> gvs[]
  >- (irule cfg_raw_return_step_o2 >> metis_tac[]) >>
  drule cfg_return_split_opcode >> simp[] >> disch_then drule >>
  fs[is_raw_return_opcode_def] >> metis_tac[]
QED

Theorem cfg_norm_cursors_callee_ret_o2:
  !P rounds C cursors inst v fuel D ret e.
  cfg_norm_cursors_o2 P C rounds cursors /\ LAST cursors = ((inst,v),NONE) /\
  step_inst fuel D inst v = IntRet ret e ==>
  ?first a u pending. HD cursors = ((first,a),pending) /\
    step_inst fuel C first a = IntRet ret u /\ frame_agree_at ShapeO2 u e
Proof
  pure_rewrite_tac[GSYM AND_IMP_INTRO] >> rpt gen_tac >> disch_tac >>
  map_every qid_spec_tac [`e`,`ret`,`D`,`fuel`,`v`,`inst`] >>
  pop_assum mp_tac >> map_every qid_spec_tac [`cursors`,`rounds`,`C`,`P`] >>
  ho_match_mp_tac cfg_norm_cursors_o2_strongind >>
  pure_rewrite_tac[HD,LAST_CONS,FST,SND,NOT_CONS_NIL] >> rpt conj_tac
  >- (rpt strip_tac >> gvs[] >> qexists_tac `e` >>
      drule step_inst_IntRet_opcode >> simp[is_raw_return_opcode_def] >>
      strip_tac >> fs[step_inst_non_invoke,frame_agree_at_o2_mask])
  >- (rpt strip_tac >>
      `cfg_norm_cursors_o2 P C
         ((s,fn,SOME(pred,target,split,repls))::(s1,next_fn,meta)::rounds)
         (((inst,a),NONE)::((next,v),pending)::cursors)` by
        (irule cfg_norm_cursors_o2_body >> simp[] >> qexists_tac `bb` >> simp[]) >>
      qpat_assum `!i v k D ret e. LAST _ = _ ==> _`
        (drule_all_then strip_assume_tac) >> gvs[] >>
      drule_all cfg_norm_cursors_intret_head_o2 >>
      qpat_x_assum `frame_agree_at ShapeO2 _ _` mp_tac >>
      pure_rewrite_tac[frame_agree_at_o2_mask] >> metis_tac[]) >>
  rpt strip_tac >>
  qpat_assum `!i v k D ret e. LAST _ = _ ==> _`
    (drule_all_then strip_assume_tac) >> gvs[] >>
  drule step_inst_IntRet_opcode >> simp[is_raw_return_opcode_def] >>
  drule cfg_return_split_opcode >> simp[] >> disch_then drule >> strip_tac >> simp[]
QED

Theorem cfg_norm_cursors_extend_return_o2[local]:
  cfg_norm_cursors_o2 P C (round::rounds)
    (cursor::((callinst,v),pending)::tail) /\
  cfg_norm_cursors_o2 P C rounds
    (((next,w with vs_inst_idx := SUC v.vs_inst_idx),NONE)::new_tail) /\
  callinst.inst_opcode = INVOKE /\ frame_agree_at ShapeO2 e8 e /\
  bind_outputs callinst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state v e)) = SOME w ==>
  ?cursor' inst a u after old_pending.
    cursor = ((inst,a),old_pending) /\ inst.inst_opcode = INVOKE /\
    bind_outputs inst.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state a e8)) = SOME u /\
    cursor' = ((after,u with vs_inst_idx := SUC a.vs_inst_idx),NONE) /\
    cfg_norm_cursors_o2 P C (round::rounds)
      (cursor'::((next,w with vs_inst_idx := SUC v.vs_inst_idx),NONE)::new_tail)
Proof
  strip_tac >>
  qpat_assum `cfg_norm_cursors_o2 P C (_::_) (_::_::_)`
    (strip_assume_tac o ONCE_REWRITE_RULE[cfg_norm_cursors_o2_cases]) >> gvs[]
  >- (drule_all cfg_norm_cursors_body_return_o2 >> strip_tac >> metis_tac[]) >>
  drule cfg_return_split_opcode >> simp[] >> disch_then drule >> simp[]
QED

Theorem cfg_norm_cursors_return_o2:
  !P rounds C saved t fn callinst v ret e8 e9 w next.
  cfg_norm_cursors_o2 P C rounds saved /\ LAST rounds = (t,fn,NONE) /\
  LAST saved = ((callinst,v),NONE) /\ callinst.inst_opcode = INVOKE /\
  frame_agree_at ShapeO2 e8 e9 /\
  bind_outputs callinst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state v e9)) = SOME w /\
  active_inst fn next (w with vs_inst_idx := SUC v.vs_inst_idx) ==>
  ?saved' first a u after pending.
    cfg_norm_cursors_o2 P C rounds saved' /\
    LAST saved' = ((next,w with vs_inst_idx := SUC v.vs_inst_idx),NONE) /\
    HD saved = ((first,a),pending) /\ first.inst_opcode = INVOKE /\
    bind_outputs first.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state a e8)) = SOME u /\
    HD saved' = ((after,u with vs_inst_idx := SUC a.vs_inst_idx),NONE)
Proof
  pure_rewrite_tac[GSYM AND_IMP_INTRO] >> rpt gen_tac >> disch_tac >>
  map_every qid_spec_tac [`next`,`w`,`e9`,`e8`,`ret`,`v`,`callinst`,`fn`,`t`] >>
  pop_assum mp_tac >> map_every qid_spec_tac [`saved`,`rounds`,`C`,`P`] >>
  ho_match_mp_tac cfg_norm_cursors_o2_strongind >>
  pure_rewrite_tac[HD,LAST_CONS,FST,SND,NOT_CONS_NIL] >> rpt conj_tac
  >- (rpt strip_tac >> gvs[] >>
      rename1 `active_inst fn next (w with vs_inst_idx := SUC a.vs_inst_idx)` >>
      drule cfg_return_merge_frame >> disch_then (qspec_then `a` assume_tac) >>
      `cfg_norm_cursors_o2 P C [(s,fn,NONE)]
         [((next,w with vs_inst_idx := SUC a.vs_inst_idx),NONE)]` by
        (irule cfg_norm_cursors_return_final_o2 >> simp[] >> metis_tac[]) >>
      qexists_tac `[((next,w with vs_inst_idx := SUC a.vs_inst_idx),NONE)]` >>
      simp[] >> metis_tac[])
  >- (rpt strip_tac >>
      `cfg_norm_cursors_o2 P C
        ((s,fn,SOME(pred,target,split,repls))::(s1,next_fn,meta)::rounds)
        (((inst,a),NONE)::((next,v),pending)::cursors)` by
        (irule cfg_norm_cursors_o2_body >> simp[] >> qexists_tac `bb` >> simp[]) >>
      qpat_assum `!t f i v ret e8 e9 w next. LAST _ = _ ==> _`
        (drule_all_then (qx_choose_then `new_tail` strip_assume_tac)) >>
      Cases_on `new_tail`
      >- (qpat_x_assum `cfg_norm_cursors_o2 P C _ []` mp_tac >>
          simp[Once cfg_norm_cursors_o2_cases]) >>
      gvs[] >>
      rename1 `bind_outputs middle.inst_outputs ret.iret_values
        (adopt_return_fmp ret (merge_callee_state b e8)) = SOME x` >>
      `bind_outputs middle.inst_outputs ret.iret_values
        (adopt_return_fmp ret (merge_callee_state b e9)) = SOME x` by
        (drule cfg_return_merge_frame >> disch_then (qspec_then `b` assume_tac) >>
         metis_tac[]) >>
      drule_all cfg_norm_cursors_extend_return_o2 >> strip_tac >> gvs[] >>
      rename1 `cfg_norm_cursors_o2 P C _
        (((done,y with vs_inst_idx := SUC b.vs_inst_idx),NONE)::
         ((after,x with vs_inst_idx := SUC b.vs_inst_idx),NONE)::tail)` >>
      qexists_tac `((done,y with vs_inst_idx := SUC b.vs_inst_idx),NONE)::
                   ((after,x with vs_inst_idx := SUC b.vs_inst_idx),NONE)::tail` >>
      simp[] >> metis_tac[]) >>
  rpt strip_tac >>
  qpat_assum `!t f i v ret e8 e9 w next. LAST _ = _ ==> _`
    (drule_all_then strip_assume_tac) >> gvs[] >>
  drule cfg_return_split_opcode >> simp[] >> disch_then drule >> simp[]
QED

Theorem cfg_norm_cursors_ret_o2:
  cfg_norm_cursors_o2 P C callee_rounds callee_cursors /\
  HD callee_cursors = ((rinst8,s8),ret_pending) /\
  LAST callee_cursors = ((rinst9,s9),NONE) /\
  cfg_norm_cursors_o2 P C rounds saved /\ LAST rounds = (t,fn,NONE) /\
  HD saved = ((call8,a8),pending) /\ LAST saved = ((call9,a9),NONE) /\
  call9.inst_opcode = INVOKE /\ step_inst fuel D rinst9 s9 = IntRet ret e9 /\
  bind_outputs call9.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state a9 e9)) = SOME w9 /\
  active_inst fn next9 (w9 with vs_inst_idx := SUC a9.vs_inst_idx) ==>
  ?e8 saved' w8 next8.
    step_inst fuel C rinst8 s8 = IntRet ret e8 /\
    frame_agree_at ShapeO2 e8 e9 /\
    bind_outputs call8.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state a8 e8)) = SOME w8 /\
    cfg_norm_cursors_o2 P C rounds saved' /\
    LAST saved' = ((next9,w9 with vs_inst_idx := SUC a9.vs_inst_idx),NONE) /\
    HD saved' = ((next8,w8 with vs_inst_idx := SUC a8.vs_inst_idx),NONE)
Proof
  strip_tac >> drule_all cfg_norm_cursors_callee_ret_o2 >>
  disch_then (qx_choosel_then
    [`source_inst`, `source_state`, `source_end`, `child_pending`] strip_assume_tac) >>
  gvs[Excl "execution_frame_def"] >>
  drule_all cfg_norm_cursors_return_o2 >> strip_tac >>
  gvs[Excl "execution_frame_def"] >> metis_tac[]
QED
