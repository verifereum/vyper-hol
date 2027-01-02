Theory o2RestoreDecoderFormsScratch
Ancestors
  compileVyper compileUnit vyperTypeContract functionInlinerRestoreDiscipline
  o2LoweringNamesUsersScratch o2RestoreTypedChildScopeScratch
  simplifyCfgStaticInterface simplifyCfgDefs venomWf cfgTransform
  simplifyCfgMergePaths simplifyCfgBypassClosure simplifyCfgStruct
  venomPipelineRunner venomPassSchedule dretDesugarDefs irSupply
  venomInst list pred_set o1PassContract venomCompilerWf extendRestoreGeometry loweringCallBudgetHistory
  venomInstructionPositionProps venomFnInstsProofs venomExecProofs[qualified] relation
  dretDesugarProofs
  o1FnScheduleDecomp o1FnScheduleDecompHelpers o1ContractSimplifyCfgStep
  fnScheduleContextShape fnScheduleReplaceProps o1ContractSimplifyCfgSrcFrame
  venomFnScheduleRunner venomFnScheduleRunnerProps venomPipelineRunnerProps
  unitLabelMapIdentity
  functionInlinerContract firstRepeatPhi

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

Theorem forward_safe_window_image:
  ^forward_safe_window fn opening a mids closing r /\
  (!i. MEM i (inl_restore_interior op' a' mids' cl' r') /\
       MEM i.inst_opcode [NOP; MCOPY] ==>
       MEM i (inl_restore_interior opening a mids closing r)) /\
  (!writer. MEM writer (fn_insts out) /\
            MEM writer.inst_opcode [ASSIGN; ALLOCA] ==>
            MEM writer (fn_insts fn)) ==>
  ^forward_safe_window out op' a' mids' cl' r'
Proof
  simp_tac bool_ss [EVERY_MEM] >> strip_tac >> gen_tac >> strip_tac >>
  conj_tac
  >- (strip_tac >> `MEM i (inl_restore_interior opening a mids closing r)` by metis_tac[MEM] >>
      metis_tac[]) >>
  rpt strip_tac >>
  `MEM i (inl_restore_interior opening a mids closing r)` by metis_tac[MEM] >>
  metis_tac[MEM]
QED

val prune_input = ``
  \fn. wf_function fn /\
    EVERY (\bb. bb_well_formed bb /\
      extend_window_targets (LAST bb.bb_instructions) =
        get_successors (LAST bb.bb_instructions)) fn.fn_blocks
``;

Theorem witness_decode_windows_prune:
  ^prune_input fn /\ ^witness_windows fn ==>
  ^witness_windows (remove_unreachable_blocks fn)
Proof
  BETA_TAC >> rpt strip_tac >>
  `MEM closing fn.fn_blocks` by metis_tac[remove_unreachable_blocks_member] >>
  qpat_assum `!closing r. _ ==> ?opening a mids v. _` (qspecl_then [`closing`,`r`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  rename1 `extend_restore_ok fn.fn_blocks opening a mids closing r` >>
  qabbrev_tac `kept = FILTER (\bb. fn_reachable fn bb.bb_label) mids` >>
  assume_tac (Q.INST [`v` |-> `v:string`] inl_restore_remove_unreachable_derived) >>
  qexistsl_tac [`opening`,`a`,`kept`,`v`] >> asm_rewrite_tac[] >>
  rpt conj_tac
  >- (mp_tac (Q.INST [`fn` |-> `remove_unreachable_blocks fn`, `mids` |-> `kept:basic_block list`] scfg_wide_window_landed) >>
      impl_tac >- (fs[EVERY_MEM] >> metis_tac[remove_unreachable_blocks_member]) >>
      disch_then (irule o iffRL) >>
      mp_tac (Q.INST [`fn` |-> `fn:ir_function`] scfg_wide_window_landed) >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then (fn th => qpat_assum `extend_restore_ok _ _ _ _ _ _` (mp_tac o MATCH_MP (iffLR th))) >>
      disch_then (qx_choose_then `u` assume_tac) >>
      qexists_tac `u` >> qunabbrev_tac `kept` >> irule scfg_wide_remove_unreachable_window >> asm_rewrite_tac[])
  >- (qpat_x_assum `inl_restore_confined fn _ _ _ _ _` mp_tac >>
      simp[functionInlinerRestoreContractTheory.inl_restore_confined_def, fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff, PULL_EXISTS] >>
      rpt strip_tac >>
      `MEM bb fn.fn_blocks /\ w IN pointer_derived_vars fn {v}` by
        metis_tac[remove_unreachable_blocks_member, SUBSET_DEF] >>
      `i = EL r closing.bb_instructions \/ MEM i (inl_restore_interior opening a mids closing r)` by metis_tac[] >>
      fs[extend_restore_ok_def, LET_THM] >> metis_tac[Abbr `kept`, inl_restore_filtered_use])
  >- metis_tac[inl_restore_remove_unreachable_redefined, wf_function_def]
  >- metis_tac[Abbr `kept`, restore_decode_slices_prune] >>
  mp_tac (Q.INST [`op'` |-> `opening:basic_block`, `a'` |-> `a:num`, `mids'` |-> `kept:basic_block list`,
     `cl'` |-> `closing:basic_block`, `r'` |-> `r:num`, `out` |-> `remove_unreachable_blocks fn`]
     (BETA_RULE forward_safe_window_image)) >>
  asm_rewrite_tac[] >> impl_tac >- (conj_tac
    >- (mp_tac (Q.INST [`P` |-> `\bb. fn_reachable fn bb.bb_label`] inl_restore_interior_filter) >>
        simp[Abbr `kept`, SUBSET_DEF]) >>
    mp_tac (Q.INST [`fn` |-> `fn:ir_function`] inl_restore_remove_unreachable_insts) >> simp[SUBSET_DEF]) >> simp_tac bool_ss []
QED
