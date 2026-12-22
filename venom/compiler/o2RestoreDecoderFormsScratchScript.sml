Theory o2RestoreDecoderFormsScratch
Ancestors
  compileVyper compileUnit functionInlinerRestoreDiscipline
  simplifyCfgStaticInterface simplifyCfgDefs venomWf cfgTransform
  venomPipelineRunner venomPassSchedule dretDesugarDefs irSupply
  venomInst list pred_set o1PassContract venomCompilerWf extendRestoreGeometry

val universal_windows = ``
  \fn. !opening a mids closing r. extend_decode_window_ok fn opening a mids closing r
``;

(* The destination root walk in icf_assign_root_def follows only ASSIGN.
   A selected writer other than ASSIGN stays at the destination. The
   icf_is_alloca clause in ircf_try_forward_def and the ALLOCA opcode clause
   in ricf_try_forward_def then reject it. *)
val forward_safe_window = ``
  \fn opening a mids closing r.
    EVERY (\i. i.inst_opcode <> NOP /\
      (i.inst_opcode = MCOPY ==>
        !dst src size. i.inst_operands = [Var dst;src;size] ==>
          !writer. MEM writer (fn_insts fn) /\ MEM dst writer.inst_outputs ==>
            writer.inst_opcode <> ASSIGN /\ writer.inst_opcode <> ALLOCA))
      (inl_restore_interior opening a mids closing r)
``;

val witness_windows = ``
  \fn. !closing r.
    MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
    (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
    ?opening a mids v.
      extend_restore_ok fn.fn_blocks opening a mids closing r /\
      inl_restore_confined fn opening a mids closing r /\
      (EL a opening.bb_instructions).inst_outputs = [v] /\
      inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {v}) /\
      extend_decode_window_ok fn opening a mids closing r /\
      ^forward_safe_window fn opening a mids closing r
``;

val prune_input = ``
  \fn. wf_function fn /\
    EVERY (\bb. bb_well_formed bb /\
      extend_window_targets (LAST bb.bb_instructions) =
        get_successors (LAST bb.bb_instructions)) fn.fn_blocks
``;

val dret_input = ``
  \fn supply.
    wf_function fn /\ ir_supply_inst_ok supply /\
    set (fn_ir_inst_ids fn) SUBSET set supply.irs_used_inst_ids /\
    set (fn_ir_vars fn) SUBSET set supply.irs_used_vars
``;

val forwarding_pair = ``
  PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                   CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]
``;

val pre_inliner_runs = ``
  \rp raw st cfg st1 copied st2 src st3.
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      raw st = SOME (cfg,st1) /\
    run_pipeline_stage rp ^forwarding_pair cfg st1 = SOME (copied,st2) /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_DretDesugar])
      copied st2 = SOME (src,st3)
``;

val same_window_endpoints = ``
  \opening a mids closing r opening' a' mids' closing' r'.
    (EL a opening.bb_instructions).inst_id = (EL a' opening'.bb_instructions).inst_id /\
    (EL r closing.bb_instructions).inst_id = (EL r' closing'.bb_instructions).inst_id /\
    set (MAP (\bb. bb.bb_label) mids) = set (MAP (\bb. bb.bb_label) mids')
``;

Theorem forwarding_decode_window_origin:
  run_pipeline_stage rp ^forwarding_pair unit supply = SOME (out,supply') /\
  EVERY wf_function unit.cu_context.ctx_functions /\
  MEM fn' out.cu_context.ctx_functions /\
  extend_restore_ok fn'.fn_blocks opening' a' mids' closing' r' ==>
  ?fn opening a mids closing r.
    MEM fn unit.cu_context.ctx_functions /\ fn.fn_name = fn'.fn_name /\
    extend_restore_ok fn.fn_blocks opening a mids closing r /\
    ^same_window_endpoints opening a mids closing r opening' a' mids' closing' r'
Proof
  cheat
QED

Theorem dret_decode_window_origin:
  ^dret_input fn supply /\ dret_desugar_function target supply fn = SOME (fn',supply') /\
  extend_restore_ok fn'.fn_blocks opening' a' mids' closing' r' ==>
  ?opening a mids closing r.
    extend_restore_ok fn.fn_blocks opening a mids closing r /\
    ^same_window_endpoints opening a mids closing r opening' a' mids' closing' r'
Proof
  cheat
QED

Theorem lowered_unit_witness_decode_windows:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit ==>
  EVERY ^witness_windows unit.cu_context.ctx_functions
Proof
  cheat
QED

Theorem witness_decode_windows_prune:
  ^prune_input fn /\ ^witness_windows fn ==>
  ^witness_windows (remove_unreachable_blocks fn)
Proof
  cheat
QED

Theorem witness_decode_windows_simplify_cfg:
  scfg_static fn /\ EVERY no_phis fn.fn_blocks /\ ^witness_windows fn ==>
  ^witness_windows (simplify_cfg_fn fn)
Proof
  cheat
QED

Theorem witness_decode_windows_internal_return_copy_forwarding:
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding])
    unit supply = SOME (out,supply') /\
  EVERY wf_function unit.cu_context.ctx_functions /\
  EVERY ^witness_windows unit.cu_context.ctx_functions ==>
  EVERY ^witness_windows out.cu_context.ctx_functions
Proof
  cheat
QED

Theorem witness_decode_windows_readonly_invoke_arg_copy_forwarding:
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
    unit supply = SOME (out,supply') /\
  EVERY wf_function unit.cu_context.ctx_functions /\
  EVERY ^witness_windows unit.cu_context.ctx_functions ==>
  EVERY ^witness_windows out.cu_context.ctx_functions
Proof
  cheat
QED

Theorem witness_decode_windows_forwarding:
  run_pipeline_stage rp ^forwarding_pair unit supply = SOME (out,supply') /\
  EVERY wf_function unit.cu_context.ctx_functions /\
  EVERY ^witness_windows unit.cu_context.ctx_functions ==>
  EVERY ^witness_windows out.cu_context.ctx_functions
Proof
  cheat
QED

Theorem witness_decode_windows_dret:
  no_dret fn /\
  dret_desugar_function target supply fn = SOME (fn',supply') /\
  ^witness_windows fn ==> ^witness_windows fn'
Proof
  cheat
QED

val reachable_restore_geometry = ``
  \fn. ^prune_input fn /\
    (!bb. MEM bb fn.fn_blocks ==> fn_reachable fn bb.bb_label) /\
    (!i j v. MEM i (fn_insts fn) /\ MEM j (fn_insts fn) /\
      i.inst_opcode = DALLOCA /\ j.inst_opcode = DALLOCA /\
      i.inst_outputs = [v] /\ j.inst_outputs = [v] ==> i = j)
``;

Theorem reachable_restore_window_unique:
  ^reachable_restore_geometry fn /\
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  extend_restore_ok fn.fn_blocks other b extra closing r ==>
  other = opening /\ b = a /\ set extra = set mids
Proof
  cheat
QED

Theorem witness_decode_windows_guard:
  ^witness_windows fn /\
  (!opening a mids other b extra closing r.
    extend_restore_ok fn.fn_blocks opening a mids closing r /\
    extend_restore_ok fn.fn_blocks other b extra closing r ==>
    other = opening /\ b = a /\ set extra = set mids) ==>
  ^universal_windows fn
Proof
  simp_tac bool_ss [] >> strip_tac >> rpt gen_tac >>
  simp_tac bool_ss [extend_decode_window_ok_def] >> disch_tac >>
  `MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
   (EL r closing.bb_instructions).inst_opcode = SETFMP` by
    (qpat_assum `extend_restore_ok _ opening a mids closing r`
       (strip_assume_tac o SIMP_RULE bool_ss [loweringCallBudgetHistoryTheory.extend_restore_ok_def, LET_THM]) >>
     asm_rewrite_tac[]) >>
  qpat_assum `!c r. _ ==> ?b a ms v. _` (qspecl_then [`closing`,`r`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qpat_assum `!b a ms b' a' ms' c r. _` (qspecl_then
    [`opening`,`a`,`mids`,`opening'`,`a'`,`mids'`,`closing`,`r`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >> gvs[] >>
  qpat_x_assum `extend_decode_window_ok _ _ _ _ _ _`
    (qspec_then `v` mp_tac o UNDISCH o REWRITE_RULE [extend_decode_window_ok_def]) >>
  asm_simp_tac bool_ss [] >>
  Cases_on `opening = closing` >>
  asm_simp_tac bool_ss [LET_THM, EVERY_APPEND, EVERY_MAP, EVERY_MEM, combinTheory.o_DEF, MEM_APPEND, MEM_MAP, MEM, DISJ_ASSOC] >>
  disch_then (MATCH_ACCEPT_TAC o BETA_RULE)
QED

(* The 19 December O2 walk-input supplier provides the SimplifyCFG input
   context shape, distinct unit labels and valid instruction supply here. *)
Theorem witness_decode_windows_pre_inliner:
  ^pre_inliner_runs rp raw st cfg st1 copied st2 src st3 /\
  o1_ctx_shape raw.cu_context /\ ALL_DISTINCT (unit_label_namespace raw) /\
  ir_supply_inst_ok st /\
  EVERY (\fn. scfg_static fn /\ EVERY no_phis fn.fn_blocks)
    raw.cu_context.ctx_functions /\
  EVERY wf_function cfg.cu_context.ctx_functions /\
  EVERY no_dret copied.cu_context.ctx_functions /\
  EVERY ^witness_windows raw.cu_context.ctx_functions /\
  EVERY ^reachable_restore_geometry src.cu_context.ctx_functions ==>
  EVERY ^universal_windows src.cu_context.ctx_functions
Proof
  cheat
QED
