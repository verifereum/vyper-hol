Theory o2ForwardingFnShape
Ancestors
  o2RowCopyForwarding o2ForwardingPreSsa o2PassContract o2UnitShapeDefs
  o1PassContract o2WalkCert unitShapeDefs venomInst venomWf passSharedDefs
  copyFwdLabels irSupply rtaSupplyProofs pred_set list

val origins = ``\f g.
  !new. MEM new (fn_insts g) ==>
    ?old. MEM old (fn_insts f) /\ new.inst_id = old.inst_id /\
      new.inst_outputs = old.inst_outputs /\
      (new.inst_opcode = old.inst_opcode /\
       MAP get_label new.inst_operands = MAP get_label old.inst_operands \/
       old.inst_opcode = MCOPY /\ new = mk_nop_inst old)``

Triviality forwarding_entry_from_cfg:
  MAP (\bb. (bb.bb_label,bb_succs bb)) g.fn_blocks =
    MAP (\bb. (bb.bb_label,bb_succs bb)) f.fn_blocks /\
  fn_entry_label f = SOME f.fn_name /\ first_block_no_preds f /\
  EVERY (\bb. ~reserved_label bb.bb_label) f.fn_blocks /\
  g.fn_name = f.fn_name ==>
  fn_entry_label g = SOME g.fn_name /\ first_block_no_preds g /\
  EVERY (\bb. ~reserved_label bb.bb_label) g.fn_blocks
Proof
  strip_tac >>
  `f.fn_blocks <> [] /\ g.fn_blocks <> [] /\
   (HD g.fn_blocks).bb_label = (HD f.fn_blocks).bb_label` by
    (Cases_on `f.fn_blocks` >> Cases_on `g.fn_blocks` >>
     fs[fn_entry_label_def, entry_block_def]) >>
  conj_tac >- fs[fn_entry_label_def, entry_block_def, NULL_EQ] >>
  conj_tac
  >- (qpat_assum `MAP _ _ = _` (mp_tac o AP_TERM
        ``EVERY (\p : string # string list. ~MEM (HD f.fn_blocks).bb_label (SND p))``) >>
      fs[first_block_no_preds_def, EVERY_MAP, combinTheory.o_DEF]) >>
  qpat_assum `MAP _ _ = _`
    (mp_tac o AP_TERM ``EVERY (\p : string # string list. ~reserved_label (FST p))``) >>
  simp[EVERY_MAP, combinTheory.o_DEF]
QED

Triviality forwarding_fn_opcode_property:
  ^origins f g /\ P NOP /\ EVERY (\i. P i.inst_opcode) (fn_insts f) ==>
  EVERY (\i. P i.inst_opcode) (fn_insts g)
Proof
  BETA_TAC >> simp[EVERY_MEM] >> rpt strip_tac >>
  res_tac >> gvs[mk_nop_inst_def]
QED

Triviality forwarding_fn_label_shape:
  ^origins f g /\ fn_labels g = fn_labels f /\
  EVERY (inst_shape_ok_at ShapeO2) (fn_insts g) /\
  fn_invoke_ok names f /\ fn_label_refs_ok_at ShapeO2 f ==>
  fn_invoke_ok names g /\ fn_label_refs_ok_at ShapeO2 g
Proof
  BETA_TAC >>
  `!h. (fn_invoke_ok names h /\ fn_label_refs_ok_at ShapeO2 h) <=>
      !i. MEM i (fn_insts h) ==>
        inst_label_refs_ok_at ShapeO2 (fn_labels h) i /\
        (i.inst_opcode = INVOKE ==>
          ?l rest. i.inst_operands = Label l :: rest /\ MEM l names)` by
    (simp[fn_invoke_ok_def, fn_label_refs_ok_at_def, inst_label_refs_ok_at_def] >>
     metis_tac[]) >>
  pop_assum (fn th => simp[th, EVERY_MEM]) >>
  strip_tac >> gen_tac >> disch_tac >>
  qpat_assum `!new. MEM new (fn_insts g) ==> ?old. _`
    (qspec_then `i` (fn rule =>
      qpat_assum `MEM i (fn_insts g)` (strip_assume_tac o MATCH_MP rule))) >>
  mp_tac (Q.INST [`j` |-> `i`, `i` |-> `old`, `labels` |-> `fn_labels f`]
    copy_row_inst_label_projection) >> simp[] >> metis_tac[]
QED

Triviality forwarding_fn_dalloca_shape:
  o1_fn_shape_at ShapeO2 ctx f /\ ^origins f g /\ retpc_shape_ok g /\
  (!x. gas_var g x ==> gas_var f x) ==>
  !i x. MEM i (fn_insts g) /\ i.inst_opcode = DALLOCA /\
        MEM x i.inst_outputs ==> ~gas_var g x /\ ~retpc_var g x
Proof
  BETA_TAC >> simp[o1_fn_shape_at_def, retpc_shape_ok_def] >>
  rpt strip_tac
  >- (qpat_x_assum `!new. MEM new (fn_insts g) ==> ?old. _`
        (qspec_then `i` (fn rule =>
          qpat_assum `MEM i (fn_insts g)` (strip_assume_tac o MATCH_MP rule))) >>
      gvs[mk_nop_inst_def] >>
      metis_tac[]) >>
  res_tac >> fs[]
QED

Triviality forwarding_fn_shape_from_projection:
  o1_fn_shape_at ShapeO2 ctx f /\ wf_function g /\ fn_inst_wf g /\
  no_dret g /\ opaque_use_ok g /\ retpc_shape_ok g /\ first_block_no_phi g /\
  g.fn_name = f.fn_name /\ ^origins f g /\
  MAP (\bb. (bb.bb_label,bb_succs bb)) g.fn_blocks =
    MAP (\bb. (bb.bb_label,bb_succs bb)) f.fn_blocks /\
  EVERY (inst_shape_ok_at ShapeO2) (fn_insts g) /\
  (!x. gas_var g x ==> gas_var f x) ==>
  o1_fn_shape_at ShapeO2 ctx g
Proof
  BETA_TAC >> strip_tac >>
  drule_then strip_assume_tac (BETA_RULE copy_row_cfg_labels_edges) >>
  mp_tac (BETA_RULE forwarding_fn_dalloca_shape) >> simp[] >> strip_tac >>
  fs[o1_fn_shape_at_def, fn_shape_ok_at_def] >>
  drule_all_then strip_assume_tac forwarding_entry_from_cfg >>
  mp_tac (BETA_RULE (Q.INST [`names` |-> `ctx_fn_names ctx`] forwarding_fn_label_shape)) >>
  simp[] >> strip_tac >>
  `entry_fn_no_return f ==> entry_fn_no_return g` by
    (mp_tac (BETA_RULE (Q.INST [`P` |-> `\op. ~MEM op [RET; RETFMP; DRET]`]
       forwarding_fn_opcode_property)) >> simp[entry_fn_no_return_def]) >>
  `entry_fn_no_params f ==> entry_fn_no_params g` by
    (mp_tac (BETA_RULE (Q.INST [`P` |-> `\op. ~is_param_opcode op`]
       forwarding_fn_opcode_property)) >> simp[is_param_opcode_def, entry_fn_no_params_def]) >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `\op. ~MEM op [STOP; RETURN]`]
    forwarding_fn_opcode_property)) >>
  simp[] >> rpt strip_tac >> res_tac >> fs[]
QED

val stage_shape = ``\ctx f g.
  o1_fn_shape_at ShapeO2 ctx g /\ o1_fn_row 0 g /\
  g.fn_name = f.fn_name /\ set (fn_ir_inst_ids g) SUBSET set (fn_ir_inst_ids f)``

Triviality forwarding_stage_shape_intro:
  o1_fn_shape_at ShapeO2 ctx f /\ wf_function g /\ fn_inst_wf g /\
  no_dret g /\ first_block_no_phi g /\ g.fn_name = f.fn_name /\ ^origins f g /\
  MAP (\bb. (bb.bb_label,bb_succs bb)) g.fn_blocks =
    MAP (\bb. (bb.bb_label,bb_succs bb)) f.fn_blocks /\
  EVERY (inst_shape_ok_at ShapeO2) (fn_insts g) /\
  make_ssa_input_ok g /\ pre_fmp_syntax_ok g /\ retpc_shape_ok g /\ opaque_use_ok g /\
  (!x. gas_var g x ==> gas_var f x) ==>
  ^stage_shape ctx f g
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE forwarding_fn_shape_from_projection) >> simp[o1_fn_row_def] >>
  simp[SUBSET_DEF, fn_ir_inst_ids_def, GSYM fn_insts_blocks_inst_ids,
       GSYM fn_insts_def, MEM_MAP] >> metis_tac[]
QED

Theorem ircf_pre_walk_fn_shape:
  o1_fn_shape_at ShapeO2 ctx f /\ o1_fn_row 0 f ==>
  ^stage_shape ctx f (ircf_transform_function meta fns rma f)
Proof
  strip_tac >>
  qabbrev_tac `g = ircf_transform_function meta fns rma f` >>
  `g.fn_name = f.fn_name` by
    (markerLib.UNABBREV_TAC "g" >> once_rewrite_tac[ircf_transform_function_with_blocks] >> simp[]) >>
  `f.fn_blocks <> [] /\ first_block_no_phi f` by
    fs[o1_fn_shape_at_def, wf_function_def, fn_has_entry_def] >>
  `make_ssa_input_ok f /\ pre_fmp_syntax_ok f /\ retpc_shape_ok f /\ opaque_use_ok f` by
    fs[o1_fn_row_def, o1_fn_shape_at_def, fn_shape_ok_at_def] >>
  mp_tac (BETA_RULE (Q.INST [`input_ctx` |-> `ctx`] ircf_transform_shape_phis)) >>
  mp_tac (BETA_RULE (Q.INST [`input_ctx` |-> `ctx`, `extra` |-> `K (K T)`]
    ircf_transform_shape_with)) >>
  mp_tac (BETA_RULE (Q.INST [`input_ctx` |-> `ctx`] ircf_pre_ssa_facts_gas)) >>
  qpat_assum `Abbrev (g = _)` (fn th => simp[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  ntac 3 (disch_then strip_assume_tac) >>
  drule_all_then assume_tac (BETA_RULE copy_row_first_block_no_phi) >>
  mp_tac (BETA_RULE forwarding_stage_shape_intro) >>
  simp[]
QED

Theorem ricf_pre_walk_fn_shape:
  o1_fn_shape_at ShapeO2 ctx f /\ o1_fn_row 0 f ==>
  ^stage_shape ctx f (ricf_transform_function rule meta fns rma f)
Proof
  strip_tac >>
  qabbrev_tac `g = ricf_transform_function rule meta fns rma f` >>
  `g.fn_name = f.fn_name` by
    (markerLib.UNABBREV_TAC "g" >> once_rewrite_tac[ricf_transform_function_with_blocks] >> simp[]) >>
  `f.fn_blocks <> [] /\ first_block_no_phi f` by
    fs[o1_fn_shape_at_def, wf_function_def, fn_has_entry_def] >>
  `make_ssa_input_ok f /\ pre_fmp_syntax_ok f /\ retpc_shape_ok f /\ opaque_use_ok f` by
    fs[o1_fn_row_def, o1_fn_shape_at_def, fn_shape_ok_at_def] >>
  mp_tac (BETA_RULE (Q.INST [`input_ctx` |-> `ctx`] ricf_transform_shape_phis)) >>
  mp_tac (BETA_RULE (Q.INST [`input_ctx` |-> `ctx`, `extra` |-> `K (K T)`]
    ricf_transform_shape_with)) >>
  mp_tac (BETA_RULE (Q.INST [`input_ctx` |-> `ctx`] ricf_pre_ssa_facts_gas)) >>
  qpat_assum `Abbrev (g = _)` (fn th => simp[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  ntac 3 (disch_then strip_assume_tac) >>
  drule_all_then assume_tac (BETA_RULE copy_row_first_block_no_phi) >>
  mp_tac (BETA_RULE forwarding_stage_shape_intro) >>
  simp[]
QED
