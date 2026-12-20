Theory o2ContractCfgNormCursors
Ancestors
  o2DataLabelRefs
  o1ContractCfgNormJointCursors o1ContractCfgNormCursors o1ContractCfgNorm o2CfgNormShape
  o2DataLayout o2UnitShapeDefs o2CfgNormCut o2CfgNormPrimitive
  cfgNormSupplySim frameJointTransition venomFnInstsProofs
  o1PassLift cfgNormSupplyProofs cfgNormDefs venomExecProofs venomStepProps
  venomWf venomWfProps unitShapeDefs stateEquiv contextCodegenRel
  rich_list arithmetic option ctxLookupAgreeHelpers cfgNormSupplyCritical relation
  venomExecSemantics venomInst venomState stateFrame finite_map list pair

(* Used only at visits whose stage 9 instruction is not PHI, ASSIGN, JMP or JNZ
   and not in a split block: a split rewrites JNZ targets and PHI operands. *)

Definition cfg_norm_inst_match_def:
  cfg_norm_inst_match ShapeO1 rels i j = (j = i) /\
  cfg_norm_inst_match ShapeO2 rels i j =
    if i.inst_opcode = DJMP then
      ?sel ls. i.inst_operands = sel :: MAP Label ls /\
               j = i with inst_operands :=
                     sel :: MAP Label (MAP (relabel_label rels) ls)
    else j = i
End

Definition frame_agree_at_def:
  frame_agree_at ShapeO1 s t = (execution_frame s = execution_frame t) /\
  frame_agree_at ShapeO2 s t =
    (execution_frame s = execution_frame (t with vs_labels := s.vs_labels))
End

Theorem frame_agree_at_o1[simp]:
  frame_agree_at ShapeO1 = (\s t. execution_frame s = execution_frame t)
Proof
  simp[FUN_EQ_THM, frame_agree_at_def]
QED

Theorem frame_agree_at_o2_mask:
  frame_agree_at ShapeO2 a v <=>
  execution_frame (a with vs_labels := FEMPTY) =
  execution_frame (v with vs_labels := FEMPTY)
Proof
  simp[frame_agree_at_def, execution_frame_def, venom_state_fupdcanon]
QED

Definition cfg_rounds_relabels_def:
  cfg_rounds_relabels rounds =
    FLAT (MAP (\(s,fn,meta).
                 case meta of
                   NONE => []
                 | SOME (pred,target,split,repls) =>
                     o2_cfg_split_relabels
                       <| ocs_pred := pred; ocs_target := target;
                          ocs_forward := split; ocs_repls := repls |>)
              rounds)
End

Definition cfg_rows_rounds_def:
  cfg_rows_rounds x [] = [(FST x,SND x,NONE)] /\
  cfg_rows_rounds x ((e,z,p)::rows) =
    (FST x,SND x,SOME (e.ocs_pred,e.ocs_target,e.ocs_forward,e.ocs_repls)) ::
    cfg_rows_rounds z rows
End

Definition cfg_entry_pair_at_def:
  cfg_entry_pair_at ShapeO1 (unit8,unit9) rels C8 C9 vs8 vs9 = (vs8 = vs9) /\
  cfg_entry_pair_at ShapeO2 (unit8,unit9) rels C8 C9 vs8 vs9 =
    (unit8.cu_context = C8 /\ unit9.cu_context = C9 /\
     labels_relabeled unit8 rels vs8 vs9 /\ unit_data_layout unit8 vs8 /\
     unit_data_refs_ok unit9 /\ unit_data_layout unit9 vs9)
End

Inductive cfg_norm_cursors_o2:
[~final:]
  (!P C s fn inst a.
    o2_cfg_reads P s fn /\
    active_inst fn inst a /\ supply_prefix_defined fn a /\ ~a.vs_halted ==>
    cfg_norm_cursors_o2 P C [(s,fn,NONE)] [((inst,a),NONE)])
[~body:]
  (!P C s fn pred target split repls s1 next_fn meta rounds
      inst a next v pending cursors bb.
    cfg_norm_cursors_o2 P C ((s1,next_fn,meta)::rounds) (((next,v),pending)::cursors) /\
    o2_cfg_split_edge P (s,fn) a.vs_labels
      <| ocs_pred := pred; ocs_target := target;
         ocs_forward := split; ocs_repls := repls |>
      (s1,next_fn) v.vs_labels /\
    active_inst fn inst a /\ supply_prefix_defined fn a /\ ~a.vs_halted /\
    MEM bb fn.fn_blocks /\
    MEM (supply_block_image pred target split repls bb) next_fn.fn_blocks /\
    a.vs_current_bb = bb.bb_label /\ v.vs_current_bb = bb.bb_label /\
    a.vs_inst_idx = v.vs_inst_idx /\ a.vs_inst_idx < LENGTH bb.bb_instructions /\
    phi_prefix_length bb.bb_instructions <= a.vs_inst_idx /\
    inst = EL a.vs_inst_idx bb.bb_instructions /\
    next = EL v.vs_inst_idx
      (supply_block_image pred target split repls bb).bb_instructions /\
    supply_state_agree fn a (v with vs_labels := a.vs_labels) ==>
    cfg_norm_cursors_o2 P C
      ((s,fn,SOME(pred,target,split,repls))::(s1,next_fn,meta)::rounds)
      (((inst,a),NONE)::((next,v),pending)::cursors))
[~split:]
  (!P C s fn pred target split repls s1 next_fn meta rounds
      inst a next v pending cursors u k.
    cfg_norm_cursors_o2 P C ((s1,next_fn,meta)::rounds) (((next,v),pending)::cursors) /\
    o2_cfg_split_edge P (s,fn) a.vs_labels
      <| ocs_pred := pred; ocs_target := target;
         ocs_forward := split; ocs_repls := repls |>
      (s1,next_fn) v.vs_labels /\
    active_inst fn inst a /\ supply_prefix_defined fn a /\ ~a.vs_halted /\
    a.vs_current_bb = pred.bb_label /\ is_terminator inst.inst_opcode /\
    step_inst k C inst a = OK u /\ ~u.vs_halted /\ supply_entry_defined fn u /\
    u.vs_current_bb = target.bb_label /\ u.vs_prev_bb = SOME pred.bb_label /\
    v.vs_current_bb = split.bb_label /\ v.vs_inst_idx < LENGTH split.bb_instructions /\
    next = EL v.vs_inst_idx split.bb_instructions /\
    supply_state_agree fn a (v with vs_labels := a.vs_labels) /\
    (!n ctx. ?m. exec_block n ctx split v = OK m /\
      supply_ready fn pred target split repls u (m with vs_labels := u.vs_labels)) ==>
    cfg_norm_cursors_o2 P C
      ((s,fn,SOME(pred,target,split,repls))::(s1,next_fn,meta)::rounds)
      (((inst,a),SOME(u,k))::((next,v),pending)::cursors))
End

Definition cfg_norm_cursors_at_def:
  cfg_norm_cursors_at ShapeO1 P C rounds cursors = cfg_norm_cursors C rounds cursors /\
  cfg_norm_cursors_at ShapeO2 P C rounds cursors = cfg_norm_cursors_o2 P C rounds cursors
End

Definition cfg_norm_joint_cursors_o2_def:
  cfg_norm_joint_cursors_o2 unit rels C9 (schedules,(rounds,cells),saved)
    (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 h8)
    (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 h9) <=>
  unit_data_refs_ok unit /\
  labels_relabeled unit rels s8 (s8 with vs_labels := s9.vs_labels) /\
  djmp_targets_resolve s8.vs_labels unit.cu_context /\
  djmp_targets_resolve s9.vs_labels C9 /\
  EVERY (\f. f.cf_state.vs_labels = s8.vs_labels) stk8 /\
  EVERY (\f. f.cf_state.vs_labels = s9.vs_labels) stk9 /\
  C9.ctx_entry = unit.cu_context.ctx_entry /\
  ALL_DISTINCT (MAP (\fn. fn.fn_name) unit.cu_context.ctx_functions) /\
  MAP FST schedules = unit.cu_context.ctx_functions /\
  MAP (FST o SND) schedules = C9.ctx_functions /\
  EVERY (\(sf,tf,rs).
    ?s t rows.
      o2_cfg_split_trace (o2_cfg_protected unit) (s,sf) s8.vs_labels rows
        (t,tf) s9.vs_labels /\
      rs = cfg_rows_rounds (s,sf) rows /\
      (?s0 t0. cfg_norm_function_supply s0 sf = SOME (tf,cfg_rounds_relabels rs,t0)) /\
      (!l. MEM l (fn_labels tf) ==>
           relabel_label rels l = relabel_label (cfg_rounds_relabels rs) l) /\
      sf.fn_name = tf.fn_name /\ fn_entry_label sf = fn_entry_label tf /\
      LENGTH rs = SUC (LENGTH tf.fn_blocks - LENGTH sf.fn_blocks) /\
      !C cs v inst.
        fn_entry_state sf cs /\ cs.vs_labels = s8.vs_labels /\
        enters_block tf (cs with vs_labels := s9.vs_labels) v /\
        active_inst tf inst v ==>
        ?cur first a w.
          cfg_norm_cursors_o2 (o2_cfg_protected unit) C rs cur /\
          LAST cur = ((inst,w),NONE) /\ w = v with vs_labels := w.vs_labels /\
          o2_cfg_maps (o2_cfg_protected unit) (o2_cfg_djmp_targets tf) I
            w.vs_labels s9.vs_labels /\
          HD cur = ((first,a),NONE) /\ enters_block sf cs a) schedules /\
  MEM (fn8,fn9,rounds) schedules /\
  cfg_norm_cursors_o2 (o2_cfg_protected unit) unit.cu_context rounds cells /\
  (?pending. HD cells = ((inst8,s8),pending)) /\
  (?w. LAST cells = ((inst9,w),NONE) /\ w = s9 with vs_labels := w.vs_labels /\
       o2_cfg_maps (o2_cfg_protected unit) (o2_cfg_djmp_targets fn9) I
         w.vs_labels s9.vs_labels) /\
  LENGTH stk8 = LENGTH stk9 /\
  LENGTH oms8 = LENGTH stk8 /\ LENGTH hs8 = LENGTH stk8 /\
  LENGTH oms9 = LENGTH stk9 /\ LENGTH hs9 = LENGTH stk9 /\
  LIST_REL (\(rs,cur) (f8,f9).
    MEM (f8.cf_fn,f9.cf_fn,rs) schedules /\
    cfg_norm_cursors_o2 (o2_cfg_protected unit) unit.cu_context rs cur /\
    (?pending. HD cur = ((f8.cf_inst,f8.cf_state),pending)) /\
    (?w. LAST cur = ((f9.cf_inst,w),NONE) /\
         w = f9.cf_state with vs_labels := w.vs_labels /\
         o2_cfg_maps (o2_cfg_protected unit) (o2_cfg_djmp_targets f9.cf_fn) I
           w.vs_labels f9.cf_state.vs_labels) /\
    f8.cf_inst.inst_opcode = INVOKE /\ f9.cf_inst.inst_opcode = INVOKE)
    saved (ZIP (stk8,stk9))
End

Definition cfg_norm_joint_cursors_at_def:
  cfg_norm_joint_cursors_at ShapeO1 (unit,rels) C8 C9 tr q8 q9 =
    cfg_norm_joint_cursors C8 C9 tr q8 q9 /\
  cfg_norm_joint_cursors_at ShapeO2 (unit,rels) C8 C9 tr q8 q9 =
    (C8 = unit.cu_context /\ cfg_norm_joint_cursors_o2 unit rels C9 tr q8 q9)
End

Theorem cfg_rows_rounds_relabels[local]:
  !rows x. cfg_rounds_relabels (cfg_rows_rounds x rows) =
    FLAT (MAP (o2_cfg_split_relabels o FST) rows)
Proof
  Induct >> simp[cfg_rows_rounds_def, cfg_rounds_relabels_def] >>
  Cases >> rename1 `cfg_rows_rounds _ ((edge,row)::tail)` >>
  Cases_on `row` >> Cases_on `edge` >>
  gvs[cfg_rows_rounds_def, cfg_rounds_relabels_def, o2_cfg_split_relabels_def]
QED

Theorem cfg_rows_rounds_length[local]:
  !rows x. LENGTH (cfg_rows_rounds x rows) = SUC (LENGTH rows)
Proof
  Induct >> simp[cfg_rows_rounds_def] >>
  PairCases >> simp[cfg_rows_rounds_def]
QED

Theorem o2_cfg_norm_stage_cursor_rounds:
  cfg_norm_stage_step unit relss ctx /\ unit_data_refs_ok unit /\
  EVERY wf_ssa unit.cu_context.ctx_functions /\
  EVERY fn_inst_wf unit.cu_context.ctx_functions /\
  EVERY wf_function unit.cu_context.ctx_functions /\
  EVERY first_block_no_preds unit.cu_context.ctx_functions /\
  i < LENGTH unit.cu_context.ctx_functions /\
  labels_relabeled unit (FLAT relss) vs ws /\
  djmp_targets_resolve vs.vs_labels unit.cu_context /\
  djmp_targets_resolve ws.vs_labels ctx ==>
  ?s t rows.
    o2_cfg_split_trace (o2_cfg_protected unit)
      (s,EL i unit.cu_context.ctx_functions) vs.vs_labels rows
      (t,EL i ctx.ctx_functions) ws.vs_labels /\
    cfg_rounds_relabels (cfg_rows_rounds (s,EL i unit.cu_context.ctx_functions) rows) =
      EL i relss /\
    LENGTH (cfg_rows_rounds (s,EL i unit.cu_context.ctx_functions) rows) =
      SUC (LENGTH (EL i ctx.ctx_functions).fn_blocks -
           LENGTH (EL i unit.cu_context.ctx_functions).fn_blocks)
Proof
  strip_tac >> drule_all o2_cfg_norm_stage_trace >> strip_tac >>
  qexistsl_tac [`s`, `t`, `rows`] >>
  simp[cfg_rows_rounds_relabels, cfg_rows_rounds_length] >> decide_tac
QED

Theorem cfg_norm_cursors_head_o2:
  cfg_norm_cursors_o2 P C ((s,fn,meta)::rounds) (((inst,a),pending)::cursors) ==>
  o2_cfg_reads P s fn /\
  active_inst fn inst a /\ supply_prefix_defined fn a /\ ~a.vs_halted
Proof
  simp[Once cfg_norm_cursors_o2_cases] >> metis_tac[o2_cfg_split_edge_def]
QED

Theorem cfg_norm_cursors_last_o2:
  !P C rounds cursors. cfg_norm_cursors_o2 P C rounds cursors ==>
  ?s fn inst a. LAST rounds = (s,fn,NONE) /\ LAST cursors = ((inst,a),NONE) /\
    o2_cfg_reads P s fn /\
    active_inst fn inst a /\ supply_prefix_defined fn a /\ ~a.vs_halted
Proof
  ho_match_mp_tac cfg_norm_cursors_o2_ind >> simp[] >> metis_tac[]
QED

Theorem cover_cfg_cursors_frame_o2:
  !P C rounds cursors. cfg_norm_cursors_o2 P C rounds cursors ==>
  frame_agree_at ShapeO2 (SND (FST (HD cursors))) (SND (FST (LAST cursors))) /\
  !l. l IN P ==>
    FLOOKUP (SND (FST (LAST cursors))).vs_labels l =
    FLOOKUP (SND (FST (HD cursors))).vs_labels l
Proof
  ho_match_mp_tac cfg_norm_cursors_o2_ind >>
  simp[frame_agree_at_def, execution_frame_def] >>
  rpt strip_tac >> fs[supply_state_agree_def, execution_frame_def,
                      o2_cfg_split_edge_def, o2_cfg_maps_def] >>
  metis_tac[]
QED

Theorem cfg_norm_cursors_admin_opcode_o2:
  !P C rs cs. cfg_norm_cursors_o2 P C rs cs /\
    MEM (FST (FST (HD cs))).inst_opcode [ASSIGN; JMP; JNZ; DJMP] ==>
    MEM (FST (FST (LAST cs))).inst_opcode [ASSIGN; JMP; JNZ; DJMP]
Proof
  pure_rewrite_tac [GSYM AND_IMP_INTRO] >>
  ho_match_mp_tac cfg_norm_cursors_o2_ind >>
  pure_rewrite_tac [HD, LAST_CONS, FST, NOT_CONS_NIL] >> rpt strip_tac
  >- (first_x_assum irule >>
      metis_tac[supply_block_image_index]) >>
  first_x_assum irule >>
  fs[o2_cfg_split_edge_def, o2_cfg_split_shape_def] >>
  drule supply_split_opcodes >> rewrite_tac[EVERY_EL] >>
  disch_then (qspec_then `v.vs_inst_idx` mp_tac) >> simp[] >>
  strip_tac >> simp[]
QED

Theorem cfg_norm_cursors_entry_final_o2:
  o2_cfg_reads P s fn /\
  fn_entry_state fn cs /\ enters_block fn cs v /\ active_inst fn inst v ==>
  cfg_norm_cursors_o2 P C [(s,fn,NONE)] [((inst,v),NONE)]
Proof
  strip_tac >>
  `wf_function fn` by gvs[o2_cfg_reads_def, supply_norm_inv_def] >>
  `supply_entry_defined fn cs` by
    (irule supply_entry_defined_entry >> gvs[fn_entry_state_def]) >>
  `supply_prefix_defined fn v` by metis_tac[supply_prefix_enters_block] >>
  `~v.vs_halted` by
    (gvs[enters_block_def, fn_entry_state_def] >>
     metis_tac[eval_phis_preserves_halted]) >>
  irule cfg_norm_cursors_o2_final >> simp[]
QED

Theorem cfg_cursor_enters_block_labels[local]:
  fn_inst_wf fn /\ enters_block fn v z ==>
  enters_block fn (v with vs_labels := m) (z with vs_labels := m)
Proof
  simp[enters_block_def] >> strip_tac >>
  rename1 `eval_phis v bb.bb_instructions = OK phis` >>
  `EVERY inst_wf bb.bb_instructions` by
    metis_tac[fn_inst_wf_def, lookup_block_MEM, EVERY_MEM] >>
  qexistsl_tac [`bb`, `phis with vs_labels := m`] >>
  gvs[o2_eval_phis_labels, result_with_labels_def, venom_state_fupdcanon]
QED

Theorem cfg_norm_cursors_ready_body_o2:
  cfg_norm_cursors_o2 P C ((s1,next_fn,meta)::rounds) (((next,z),pending)::cursors) /\
  o2_cfg_split_edge P (s,fn) u.vs_labels
    <|ocs_pred := pred; ocs_target := target; ocs_forward := split; ocs_repls := repls|>
    (s1,next_fn) z.vs_labels /\
  supply_ready fn pred target split repls u (v with vs_labels := u.vs_labels) /\ enters_block next_fn v z ==>
  ?inst a. enters_block fn u a /\
    cfg_norm_cursors_o2 P C
      ((s,fn,SOME(pred,target,split,repls))::(s1,next_fn,meta)::rounds)
      (((inst,a),NONE)::((next,z),pending)::cursors)
Proof
  strip_tac >> drule cfg_norm_cursors_head_o2 >> strip_tac >>
  `fn_inst_wf next_fn` by fs[o2_cfg_reads_def, supply_norm_inv_def] >>
  `enters_block next_fn (v with vs_labels := u.vs_labels)
                        (z with vs_labels := u.vs_labels)` by
    (irule cfg_cursor_enters_block_labels >> simp[]) >>
  `active_inst next_fn next (z with vs_labels := u.vs_labels)` by
    (qpat_assum `active_inst next_fn next z`
       (strip_assume_tac o REWRITE_RULE [active_inst_def]) >>
     simp[active_inst_def] >> metis_tac[]) >>
  qpat_assum `o2_cfg_split_edge _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss ())
      [o2_cfg_split_edge_def, o2_cfg_split_shape_def]) >>
  `wf_function fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s` by
    gvs[o2_cfg_reads_def, supply_norm_inv_def] >>
  drule_all supply_ready_body_entry >> strip_tac >>
  `a.vs_labels = u.vs_labels` by
    metis_tac[o1FrameLockstepTheory.enters_block_labels] >>
  `~a.vs_halted` by (drule supply_state_agree_halted >> simp[]) >>
  `MEM (supply_block_image pred target split repls bb) next_fn.fn_blocks` by
    metis_tac[insert_split_supply_image_mem] >>
  `a.vs_inst_idx < LENGTH bb.bb_instructions` by
    (qpat_x_assum `active_inst fn _ a` mp_tac >> simp[active_inst_def] >>
     disch_then (qx_choose_then `active_bb` strip_assume_tac) >>
     `active_bb = bb` by metis_tac[same_label_same_block] >> gvs[]) >>
  qexistsl [`EL a.vs_inst_idx bb.bb_instructions`, `a`] >> simp[] >>
  irule cfg_norm_cursors_o2_body >> gvs[] >> qexists_tac `bb` >> simp[]
QED

Theorem cfg_norm_cursors_entry_body_o2:
  cfg_norm_cursors_o2 P C ((s1,next_fn,meta)::rounds) (((next,v),pending)::cursors) /\
  o2_cfg_split_edge P (s,fn) cs.vs_labels
    <|ocs_pred := pred; ocs_target := target; ocs_forward := split; ocs_repls := repls|>
    (s1,next_fn) v.vs_labels /\
  fn_entry_state fn cs /\ enters_block next_fn (cs with vs_labels := v.vs_labels) v ==>
  ?inst a. enters_block fn cs a /\
    cfg_norm_cursors_o2 P C
      ((s,fn,SOME(pred,target,split,repls))::(s1,next_fn,meta)::rounds)
      (((inst,a),NONE)::((next,v),pending)::cursors)
Proof
  strip_tac >> irule cfg_norm_cursors_ready_body_o2 >> simp[] >>
  qexists_tac `cs with vs_labels := v.vs_labels` >>
  simp[supply_ready_entry]
QED

(* The terminal cursor uses the source map of the empty suffix, which can
   differ from the destination map of the full trace. *)
Theorem cfg_norm_trace_entry_cursors[local]:
  !rows s fn t fn' cs v inst.
  o2_cfg_split_trace P (s,fn) cs.vs_labels rows (t,fn') v.vs_labels /\
  fn_entry_state fn cs /\
  enters_block fn' (cs with vs_labels := v.vs_labels) v /\
  active_inst fn' inst v ==>
  ?cur first a w.
    cfg_norm_cursors_o2 P C (cfg_rows_rounds (s,fn) rows) cur /\
    LAST cur = ((inst,w),NONE) /\ w = v with vs_labels := w.vs_labels /\
    o2_cfg_maps P (o2_cfg_djmp_targets fn') I w.vs_labels v.vs_labels /\
    HD cur = ((first,a),NONE) /\ enters_block fn cs a
Proof
  Induct
  >- (simp[o2_cfg_split_trace_def, cfg_rows_rounds_def] >> rpt gen_tac >> strip_tac >>
      gvs[] >>
      `fn_inst_wf fn` by fs[o2_cfg_reads_def, supply_norm_inv_def] >>
      `enters_block fn cs (v with vs_labels := cs.vs_labels)` by
        (drule_all cfg_cursor_enters_block_labels >>
         disch_then (qspec_then `cs.vs_labels` mp_tac) >> simp[venom_state_fupdcanon]) >>
      `active_inst fn inst (v with vs_labels := cs.vs_labels)` by
        (fs[active_inst_def] >> metis_tac[]) >>
      qexistsl_tac [`[((inst,v with vs_labels := cs.vs_labels),NONE)]`,
                   `inst`, `v with vs_labels := cs.vs_labels`,
                   `v with vs_labels := cs.vs_labels`] >>
      simp[] >> irule cfg_norm_cursors_entry_final_o2 >> simp[] >>
      qexists_tac `cs` >> simp[]) >>
  PairCases >> rpt gen_tac >>
  simp[o2_cfg_split_trace_def, cfg_rows_rounds_def] >> strip_tac >>
  rename1 `o2_cfg_split_edge P (s,fn) cs.vs_labels edge (sm,mid) m` >>
  `fn_entry_state mid (cs with vs_labels := m)` by
    (simp[fn_entry_state_def] >>
     fs[o2_cfg_split_edge_def, o2_cfg_split_shape_def] >>
     drule_all insert_split_supply_entry_state >> simp[fn_entry_state_def]) >>
  qpat_x_assum `!s fn t fn' cs v inst. _`
    (qspecl_then [`sm`, `mid`, `t`, `fn'`, `cs with vs_labels := m`, `v`, `inst`] mp_tac) >>
  simp[venom_state_fupdcanon] >>
  disch_then (qx_choosel_then [`cur`, `next`, `z`, `w`] strip_assume_tac) >>
  `z.vs_labels = m` by (drule o1FrameLockstepTheory.enters_block_labels >> simp[]) >>
  `?meta rounds. cfg_rows_rounds (sm,mid) rows = (sm,mid,meta)::rounds` by
    (Cases_on `rows` >- simp[cfg_rows_rounds_def] >>
     rename1 `cfg_rows_rounds (sm,mid) (row::rest)` >>
     PairCases_on `row` >> simp[cfg_rows_rounds_def]) >>
  Cases_on `cur`
  >- fs[Once cfg_norm_cursors_o2_cases] >>
  gvs[] >>
  rename1 `cfg_norm_cursors_o2 P C ((sm,mid,meta)::rounds) (((next,z),NONE)::cells)` >>
  `?first a. enters_block fn cs a /\
     cfg_norm_cursors_o2 P C
       ((s,fn,SOME (edge.ocs_pred,edge.ocs_target,edge.ocs_forward,edge.ocs_repls))::
        (sm,mid,meta)::rounds)
       (((first,a),NONE)::((next,z),NONE)::cells)` suffices_by
    (disch_then (qx_choosel_then [`first`, `a`] strip_assume_tac) >>
     qexistsl_tac [`((first,a),NONE)::((next,z),NONE)::cells`, `first`, `a`, `w`] >>
     simp[]) >>
  irule cfg_norm_cursors_entry_body_o2 >> simp[] >>
  `<|ocs_pred := edge.ocs_pred; ocs_target := edge.ocs_target;
     ocs_forward := edge.ocs_forward; ocs_repls := edge.ocs_repls|> = edge` by
    simp[o2_cfg_split_component_equality] >>
  simp[]
QED

Theorem cfg_norm_function_supply_cursors_o2:
  o2_cfg_split_trace P (s,fn) cs.vs_labels rows (t,fn') v.vs_labels /\
  fn_entry_state fn cs /\
  enters_block fn' (cs with vs_labels := v.vs_labels) v /\
  active_inst fn' inst v ==>
  ?rounds cur first a w.
    rounds = cfg_rows_rounds (s,fn) rows /\
    LENGTH rounds = SUC (LENGTH fn'.fn_blocks - LENGTH fn.fn_blocks) /\
    cfg_norm_cursors_o2 P C rounds cur /\
    LAST cur = ((inst,w),NONE) /\ w = v with vs_labels := w.vs_labels /\
    o2_cfg_maps P (o2_cfg_djmp_targets fn') I w.vs_labels v.vs_labels /\
    HD cur = ((first,a),NONE) /\ enters_block fn cs a
Proof
  strip_tac >> drule_all cfg_norm_trace_entry_cursors >>
  disch_then (qspec_then `C` strip_assume_tac) >>
  qexistsl_tac [`cfg_rows_rounds (s,fn) rows`, `cur`, `first`, `a`, `w`] >>
  simp[cfg_rows_rounds_length] >>
  drule o2_cfg_split_trace_length >> simp[] >> decide_tac
QED
