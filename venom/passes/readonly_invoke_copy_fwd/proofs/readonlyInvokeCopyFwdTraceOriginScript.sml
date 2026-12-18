(* Source correspondence before NOP clearing.  Validation remains attached
   to the edited block; correspondence is not validation transport. *)
Theory readonlyInvokeCopyFwdTraceOrigin
Ancestors
  readonlyInvokeCopyFwdPlan readonlyInvokeCopyFwdProtectionOrigin
  readonlyInvokeCopyFwdProtectionSelected list
  readonlyInvokeCopyFwdDefs invokeCopyFwdCommonDefs internalReturnCopyFwdPlan
  invokeCopyFwdTransport option

Theorem ricf_two_event_source_copy:
  ricf_event_ok e bb /\ ricf_event_ok f (ricf_event_apply e bb) /\
  e.rfe_ctx.icf_dfg = dfg_build_function fn /\
  f.rfe_ctx.icf_dfg = dfg_build_function fn /\
  MEM bb fn.fn_blocks /\
  ALL_DISTINCT (MAP (\inst. inst.inst_id) (fn_insts fn)) ==>
  ricf_event_copy f (ricf_event_apply e bb) = ricf_event_copy f bb
Proof
  strip_tac >>
  `ricf_block_edit bb (ricf_event_apply e bb)` by
    (irule ricf_event_block_edit >> simp[] >>
     metis_tac[ricf_event_current_sites, ricf_block_edit_refl]) >>
  drule ricf_block_edit_EL >> strip_tac >>
  `f.rfe_index < LENGTH (ricf_event_apply e bb).bb_instructions /\
   (ricf_event_copy f (ricf_event_apply e bb)).inst_opcode = MCOPY` by
    metis_tac[ricf_event_copy_shape] >>
  fs[ricf_event_copy_def] >>
  metis_tac[ricf_inst_edit_def]
QED

Theorem ricf_two_event_source_roots:
  ricf_event_ok e bb /\ ricf_event_ok f (ricf_event_apply e bb) /\
  e.rfe_ctx.icf_dfg = dfg_build_function fn /\
  f.rfe_ctx.icf_dfg = dfg_build_function fn /\
  MEM bb fn.fn_blocks /\
  ALL_DISTINCT (MAP (\inst. inst.inst_id) (fn_insts fn)) ==>
  ricf_event_roots f (ricf_event_apply e bb) = ricf_event_roots f bb
Proof
  strip_tac >> drule_all ricf_two_event_source_copy >>
  simp[ricf_event_roots_def]
QED

(* At a rebuilt DFG, surviving copies and ASSIGN roots still refer back to
   the source.  Neither the INVOKE use lists nor validation are equated. *)
Theorem ricf_later_round_source_descriptor:
  ricf_function_trace ctx0 fn round /\ ssa_form fn /\
  ALL_DISTINCT (MAP (\inst. inst.inst_id) (fn_insts fn)) /\
  ricf_block_edit original current /\
  ricf_event_ok e current /\
  e.rfe_ctx.icf_dfg = dfg_build_function round ==>
  ricf_event_copy e current = ricf_event_copy e original /\
  ?dst src sz d s.
    (ricf_event_copy e original).inst_operands = [Var dst;src;sz] /\
    ricf_event_roots e current = SOME (d,s,sz) /\
    icf_assign_root {} (dfg_build_function fn) {} dst = SOME d /\
    icf_assign_root_op {} (dfg_build_function fn) src = SOME s /\
    !md. icf_collect_aliases md (dfg_build_function round) d =
         icf_collect_aliases md (dfg_build_function fn) d
Proof
  strip_tac >>
  drule ricf_block_edit_EL >> strip_tac >>
  drule ricf_event_copy_shape >> strip_tac >>
  `ricf_event_copy e current = ricf_event_copy e original` by
    (fs[ricf_event_copy_def] >> metis_tac[ricf_inst_edit_def]) >>
  drule_all ricf_event_root_checks >> strip_tac >>
  simp[] >> qexistsl_tac [`dst`,`src`] >>
  drule_all ricf_function_trace_assign_root >> strip_tac >>
  drule_all ricf_function_trace_assign_root_op >> strip_tac >>
  drule_all ricf_function_trace_collect_aliases >> strip_tac >>
  metis_tac[icf_assign_root_some_empty, icf_assign_root_op_some_empty]
QED

(* Only destination validation is transported from the round.  Full sizes
   and source allocation are obtained from the original function. *)
Theorem ricf_later_round_alloca_witnesses:
  ricf_function_trace ctx0 original round /\ ssa_form original /\
  ALL_DISTINCT (MAP (\inst. inst.inst_id) (fn_insts original)) /\
  ricf_block_edit bb current /\ ricf_event_ok e current /\
  e.rfe_ctx.icf_dfg = dfg_build_function round /\
  MEM bb original.fn_blocks /\ fn_inst_wf original /\
  ricf_full_alloca_copies original /\ ricf_src_alloca original ==>
  e.rfe_index < LENGTH bb.bb_instructions /\
  (ricf_event_copy e bb).inst_opcode = MCOPY /\
  ?dst sv dr sz da sa.
    (ricf_event_copy e bb).inst_operands = [Var dst;Var sv;Lit sz] /\
    ricf_event_roots e current = SOME (dr,Var sv,Lit sz) /\
    MEM da (fn_insts original) /\ da.inst_opcode = ALLOCA /\
    da.inst_outputs = [dr] /\ da.inst_operands = [Lit sz] /\
    MEM sa (fn_insts original) /\ sa.inst_opcode = ALLOCA /\
    sa.inst_outputs = [sv] /\ sa.inst_operands = [Lit sz] /\
    ircf_alias original dr dst /\ ircf_alias original sv sv
Proof
  strip_tac >>
  drule_all ricf_later_round_source_descriptor >> strip_tac >>
  drule ricf_event_copy_shape >> strip_tac >>
  drule ricf_block_edit_EL >> strip_tac >>
  `e.rfe_index < LENGTH bb.bb_instructions /\
   (ricf_event_copy e bb).inst_opcode = MCOPY` by metis_tac[] >>
  `(ricf_event_copy e current).inst_operands = [Var dst;src;sz]` by metis_tac[] >>
  drule_all ricf_event_root_checks >> strip_tac >> gvs[] >>
  `dfg_get_def (dfg_build_function original) d = SOME di` by
    metis_tac[ricf_function_trace_alloca_defs, icf_is_alloca_def] >>
  `icf_multi_defined_vars original = {}` by simp[icf_multi_defined_vars_ssa] >>
  `?sv z da sa.
    src = Var sv /\ sz = Lit z /\
    MEM da (fn_insts original) /\ da.inst_opcode = ALLOCA /\
    da.inst_outputs = [d] /\ da.inst_operands = [Lit z] /\
    MEM sa (fn_insts original) /\ sa.inst_opcode = ALLOCA /\
    sa.inst_outputs = [sv] /\ sa.inst_operands = [Lit z] /\
    ircf_alias original d dst /\
    icf_assign_root (icf_multi_defined_vars original)
      (dfg_build_function original) {} sv = SOME sv` by
    (irule ricf_source_alloca_witnesses >> simp[] >>
     qexistsl_tac [`bb`,`e.rfe_index`] >> gvs[ricf_event_copy_def]) >>
  gvs[icf_assign_root_op_def, ircf_alias_refl] >> metis_tac[]
QED
