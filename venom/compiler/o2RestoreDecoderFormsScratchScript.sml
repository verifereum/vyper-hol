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
  passSharedDefs pointerClosure decodeAbortDefs rich_list compilerInstructionSuffix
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

val fwd_inst = ``\fn i j.
        j.inst_id = i.inst_id /\
        ((i.inst_opcode = MCOPY /\ j = mk_nop_inst i /\
          ?dst src sz writer.
            i.inst_operands = [Var dst;src;sz] /\
            MEM writer (fn_insts fn) /\ MEM dst writer.inst_outputs /\
            MEM writer.inst_opcode [ASSIGN;ALLOCA]) \/
         (j.inst_opcode = i.inst_opcode /\ j.inst_outputs = i.inst_outputs /\
          LENGTH j.inst_operands = LENGTH i.inst_operands /\
          ((is_pointer_preserving_op i.inst_opcode \/
            MEM i.inst_opcode [DALLOCA;SETFMP;ASSERT;LT;GT;ISZERO;JMP;JNZ;DJMP]) ==>
            j = i) /\
          extend_window_targets j = extend_window_targets i /\
          (is_terminator j.inst_opcode <=> is_terminator i.inst_opcode) /\
          (!p. i.inst_opcode <> INVOKE /\ p < LENGTH i.inst_operands /\
               EL p i.inst_operands <> EL p j.inst_operands ==>
             ?u v di si.
               EL p i.inst_operands = Var u /\ EL p j.inst_operands = Var v /\
               MEM di (fn_insts fn) /\ MEM u di.inst_outputs /\
               MEM di.inst_opcode [ASSIGN;ALLOCA] /\
               FILTER (\w. MEM v w.inst_outputs) (fn_insts fn) = [si] /\
               si.inst_opcode = ALLOCA)))
``;

Definition fwd_window_step_def:
  fwd_window_step fn fn' <=>
    ?pre bb post bb'.
      fn.fn_blocks = pre ++ [bb] ++ post /\
      fn'.fn_blocks = pre ++ [bb'] ++ post /\
      bb'.bb_label = bb.bb_label /\
      LENGTH bb'.bb_instructions = LENGTH bb.bb_instructions /\
      !k i j.
        k < LENGTH bb.bb_instructions /\ i = EL k bb.bb_instructions /\
        j = EL k bb'.bb_instructions ==>
        ^fwd_inst fn i j
End

val decode_safe_windows = ``
  \fn. !closing r.
    MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
    (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
    ?opening a mids.
      extend_restore_ok fn.fn_blocks opening a mids closing r /\
      extend_decode_window_ok fn opening a mids closing r /\
      ^forward_safe_window fn opening a mids closing r
``;

val fwd_bb = ``\fn b c. c.bb_label = b.bb_label /\
  LIST_REL (^fwd_inst fn) b.bb_instructions c.bb_instructions``;

Triviality fwd_align:
  fwd_window_step fn fn' ==>
  fn_labels fn' = fn_labels fn /\ LIST_REL (^fwd_bb fn) fn.fn_blocks fn'.fn_blocks
Proof
  rw[fwd_window_step_def,fn_labels_def] >> simp[] >>
  irule LIST_REL_APPEND_suff >> simp[LIST_REL_EL_EQN] >> metis_tac[]
QED

Triviality fwd_flat:
  !xs ys. LIST_REL (^fwd_bb fn) xs ys ==>
    LIST_REL (^fwd_inst fn) (fn_insts_blocks xs) (fn_insts_blocks ys)
Proof
  ho_match_mp_tac LIST_REL_ind >> simp[fn_insts_blocks_def] >>
  rpt strip_tac >> irule LIST_REL_APPEND_suff >> simp[]
QED

Triviality fwd_pointer:
  LIST_REL (^fwd_inst fn) (fn_insts fn) (fn_insts fn') ==>
  pointer_derived_vars fn' {root} SUBSET pointer_derived_vars fn {root}
Proof
  strip_tac >> MATCH_MP_TAC ptr_derived_least >> conj_tac >- simp[] >> conj_tac
  >- metis_tac[pointer_derived_vars_roots,FINITE_SING] >> rpt strip_tac >>
  qspecl_then [`fn_insts fn`,`fn_insts fn'`,`^fwd_inst fn`,`inst`] mp_tac LIST_REL_MEM_IMP_R >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> BETA_TAC >>
  strip_tac
  >- gvs[mk_nop_inst_def] >>
  rename1 `MEM orig (fn_insts fn)` >> `inst = orig` by metis_tac[] >> gvs[] >>
  metis_tac[pointer_derived_vars_closed,FINITE_SING]
QED

Triviality fwd_alloc_root:
  MEM alloc (fn_insts fn) /\ alloc.inst_opcode = DALLOCA /\ alloc.inst_outputs = [root] /\
  FILTER (\w. MEM v w.inst_outputs) (fn_insts fn) = [si] /\ si.inst_opcode = ALLOCA ==>
  v NOTIN pointer_derived_vars fn {root}
Proof
  strip_tac >> `!i. MEM i (fn_insts fn) /\ MEM v i.inst_outputs ==> i = si` by
    (rpt strip_tac >> `MEM i (FILTER (\w. MEM v w.inst_outputs) (fn_insts fn))` by simp[MEM_FILTER] >>
     qpat_x_assum `MEM i (FILTER _ _)` mp_tac >> asm_rewrite_tac[MEM]) >>
  `pointer_derived_vars fn {root} SUBSET (UNIV DELETE v)` suffices_by
    simp[SUBSET_DEF] >>
  MATCH_MP_TAC ptr_derived_least >> conj_tac >- simp[] >> conj_tac
  >- (simp[] >> strip_tac >> gvs[] >> first_x_assum (qspec_then `alloc` mp_tac) >> simp[] >> strip_tac >> gvs[]) >> rpt strip_tac >> gvs[] >>
  strip_tac >> gvs[pointerConfinedDefsTheory.is_pointer_preserving_op_def] >> fs[pointerConfinedDefsTheory.is_pointer_preserving_op_def]
QED

val fwd_usable = ``\fn i. i.inst_opcode <> NOP /\
  (i.inst_opcode = MCOPY ==> !dst src sz. i.inst_operands = [Var dst;src;sz] ==>
    !w. MEM w (fn_insts fn) /\ MEM dst w.inst_outputs ==>
      w.inst_opcode <> ASSIGN /\ w.inst_opcode <> ALLOCA)``;

Triviality fwd_writer:
  LIST_REL (^fwd_inst fn) (fn_insts fn) (fn_insts fn') /\
  MEM w (fn_insts fn') /\ MEM w.inst_opcode [ASSIGN;ALLOCA] ==>
  ?i. MEM i (fn_insts fn) /\ i.inst_opcode = w.inst_opcode /\ i.inst_outputs = w.inst_outputs
Proof
  strip_tac >> qspecl_then [`fn_insts fn`,`fn_insts fn'`,`^fwd_inst fn`,`w`] mp_tac LIST_REL_MEM_IMP_R >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> BETA_TAC >>
  strip_tac >- gvs[mk_nop_inst_def] >> metis_tac[]
QED

Triviality fwd_inside:
  LIST_REL (^fwd_inst fn) (fn_insts fn) (fn_insts fn') /\ ^fwd_usable fn i /\ ^fwd_inst fn i j ==>
  ^fwd_usable fn' j /\ j.inst_opcode = i.inst_opcode /\ j.inst_outputs = i.inst_outputs /\
  extend_window_targets j = extend_window_targets i /\
  (MEM i.inst_opcode [ASSERT;LT;GT;ISZERO] \/ is_pointer_preserving_op i.inst_opcode ==> j = i)
Proof
  BETA_TAC >> strip_tac
  >- metis_tac[MEM] >>
  asm_rewrite_tac[] >> conj_tac
  >- (strip_tac >> rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
      Cases_on `MEM w.inst_opcode [ASSIGN;ALLOCA]` >> fs[] >>
      qpat_x_assum `!p. _ ==> _` (qspec_then `0` mp_tac) >>
      Cases_on `i.inst_operands` >> gvs[] >> Cases_on `t` >> gvs[] >>
      Cases_on `t'` >> gvs[DECIDE ``!n. (SUC (SUC (SUC n)) = 3) <=> n = 0``] >> rpt strip_tac >> gvs[] >>
      mp_tac (Q.INST [`fn` |-> `fn`,`fn'` |-> `fn'`,`w` |-> `w`] fwd_writer) >> asm_rewrite_tac[MEM] >> metis_tac[]) >>
  qpat_x_assum `_ ==> j = i` mp_tac
  >- (fs[EVERY_MEM] >> metis_tac[MEM_MAP_f]) >>
  POP_ASSUM_LIST (K ALL_TAC) >> simp[] >> metis_tac[]
QED

val observes = ``\fn root i. ?x. x IN pointer_derived_vars fn {root} /\ MEM (Var x) i.inst_operands``;

Triviality fwd_reads:
  LIST_REL (^fwd_inst fn) (fn_insts fn) (fn_insts fn') /\
  MEM alloc (fn_insts fn) /\ alloc.inst_opcode = DALLOCA /\ alloc.inst_outputs = [root] /\
  ^fwd_inst fn i j /\ i.inst_opcode <> INVOKE /\ ^observes fn' root j ==>
  ^observes fn root i
Proof
  BETA_TAC >> strip_tac >- gvs[mk_nop_inst_def] >>
  qpat_x_assum `MEM (Var _) j.inst_operands` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  `x IN pointer_derived_vars fn {root}` by metis_tac[fwd_pointer,SUBSET_DEF] >>
  Cases_on `EL n i.inst_operands = Var x`
  >- metis_tac[MEM_EL] >>
  qpat_x_assum `!p. _ ==> _` (qspec_then `n` mp_tac) >>
  impl_tac >- gvs[] >> strip_tac >> gvs[] >>
  metis_tac[fwd_alloc_root]
QED

Triviality fwd_safe_interior:
  LIST_REL (^fwd_inst fn) (fn_insts fn) (fn_insts fn') /\
  LIST_REL (^fwd_inst fn) xs ys /\ EVERY (^fwd_usable fn) xs ==>
  EVERY (^fwd_usable fn') ys
Proof
  rewrite_tac[EVERY_MEM] >> strip_tac >> qx_gen_tac `j` >> strip_tac >>
  qspecl_then [`xs`,`ys`,`^fwd_inst fn`,`j`] mp_tac LIST_REL_MEM_IMP_R >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `i` strip_assume_tac) >>
  mp_tac (Q.INST [`i` |-> `i`,`j` |-> `j`,`fn'` |-> `fn'`] fwd_inside) >>
  impl_tac >- (rpt conj_tac >> first_assum (fn th => ACCEPT_TAC th ORELSE MATCH_MP_TAC th) >> first_assum ACCEPT_TAC) >>
  disch_then (ACCEPT_TAC o CONJUNCT1)
QED

val abort_cut = ``\i. ~(pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT \/
  (i.inst_opcode = NOP /\ i.inst_operands = [] /\ i.inst_outputs = []))``;
val safe_slice = ``\fn v (bb,lo,hi).
  let at = \j. EL j bb.bb_instructions in
  let reads = \j. ^observes fn v (at j) in
  let barrier = \j. ^abort_cut (at j) in
        (!j. lo <= j /\ j < hi /\ (at j).inst_opcode = ASSERT ==>
             ?b. lo <= b /\ b < j /\ barrier b /\
                 !p. b < p /\ p <= j ==> ~reads p) /\
        (!k j. lo <= k /\ k < j /\ j < hi /\
               MEM (at k).inst_opcode [MLOAD; ILOAD; SHA3] /\ reads k /\
               (at j).inst_opcode = ASSERT /\
               (!p. k < p /\ p < j ==> ~barrier p) ==>
           ?len other total fits w.
             j = k + 3 /\
             (at k).inst_opcode = MLOAD /\
             (at k).inst_operands = [Var v] /\
             (at k).inst_outputs = [len] /\
             (at (k + 1)).inst_opcode = ADD /\
             (at (k + 1)).inst_operands = [other; Var len] /\
             (at (k + 1)).inst_outputs = [total] /\
             (at (k + 2)).inst_opcode = LT /\
             (at (k + 2)).inst_operands = [Var total; Lit w] /\
             (at (k + 2)).inst_outputs = [fits] /\
             (at j).inst_operands = [Var fits] /\
             (at j).inst_outputs = [])``;

Triviality fwd_slice_item:
  LIST_REL (^fwd_inst fn) (fn_insts fn) (fn_insts fn') /\
  MEM alloc (fn_insts fn) /\ alloc.inst_opcode = DALLOCA /\ alloc.inst_outputs = [root] /\
  ^fwd_inst fn i j /\ ^fwd_usable fn i ==>
  j.inst_opcode = i.inst_opcode /\ (^abort_cut j <=> ^abort_cut i) /\
  j.inst_outputs = i.inst_outputs /\
  (MEM i.inst_opcode [ASSERT;LT;ADD] ==> j = i) /\
  ((pure_decode_opcode i.inst_opcode \/ MEM i.inst_opcode [MLOAD;ILOAD;SHA3;ASSERT]) /\
    ^observes fn' root j ==> ^observes fn root i) /\
  (i.inst_opcode = MLOAD /\ i.inst_operands = [Var root] /\ ^observes fn' root j ==> j.inst_operands = i.inst_operands)
Proof
  disch_then (fn th => (strip_assume_tac o BETA_RULE o MATCH_MP fwd_inside o LIST_CONJ)
    [el 1 (CONJUNCTS th),el 6 (CONJUNCTS th),el 5 (CONJUNCTS th)] >>
    map_every assume_tac (CONJUNCTS th)) >>
  BETA_TAC >> rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- (asm_rewrite_tac[] >> metis_tac[LENGTH_NIL])
  >- first_assum ACCEPT_TAC
  >- (qpat_x_assum `_ ==> j = i` mp_tac >>
  POP_ASSUM_LIST (K ALL_TAC) >> simp[] >> metis_tac[MEM,pointerConfinedDefsTheory.is_pointer_preserving_op_def])
  >- (disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >> `i.inst_opcode <> INVOKE` by metis_tac[decode_window_opcode_facts] >>
      mp_tac (Q.INST [`fn` |-> `fn`,`fn'` |-> `fn'`,`alloc` |-> `alloc`,`root` |-> `root`,`j` |-> `j`,`i` |-> `i`] fwd_reads) >>
      asm_rewrite_tac[] >> BETA_TAC >> asm_rewrite_tac[]) >>
  strip_tac >> qpat_x_assum `(\fn i j. _) fn i j` (strip_assume_tac o BETA_RULE) >> gvs[]
  >> qpat_x_assum `_ <> HD _ ==> _` mp_tac >>
  Cases_on `j.inst_operands` >> gvs[DECIDE ``!n. (SUC n = 1) <=> n = 0``] >>
  rpt strip_tac >> gvs[] >> `pointer_derived_vars fn' {root} SUBSET pointer_derived_vars fn {root}` by (irule fwd_pointer >> fs[]) >> fs[SUBSET_DEF] >> CCONTR_TAC >> fs[] >> metis_tac[fwd_alloc_root]
QED

Triviality fwd_slice:
  LIST_REL (^fwd_inst fn) (fn_insts fn) (fn_insts fn') /\
  MEM alloc (fn_insts fn) /\ alloc.inst_opcode = DALLOCA /\ alloc.inst_outputs = [v] /\
  LIST_REL (^fwd_inst fn) bb.bb_instructions cc.bb_instructions /\ hi <= LENGTH bb.bb_instructions /\
  EVERY (^fwd_usable fn) (TAKE (hi-lo) (DROP lo bb.bb_instructions)) /\
  ^safe_slice fn v (bb,lo,hi) ==> ^safe_slice fn' v (cc,lo,hi)
Proof
  simp_tac bool_ss [LET_THM,pairTheory.UNCURRY,pairTheory.FST,pairTheory.SND] >>
  strip_tac >>
  `!p. lo <= p /\ p < hi ==> ^fwd_usable fn (EL p bb.bb_instructions)` by
    (rpt strip_tac >> qpat_x_assum `EVERY _ _` (mp_tac o REWRITE_RULE[EVERY_EL]) >>
     disch_then (qspec_then `p-lo` mp_tac) >>
     simp[LENGTH_TAKE,EL_TAKE,EL_DROP,arithmeticTheory.MIN_DEF] >> rw[] >> gvs[]) >>
  `!p. lo <= p /\ p < hi ==> ^fwd_inst fn (EL p bb.bb_instructions) (EL p cc.bb_instructions)` by
    (rpt strip_tac >> fs[LIST_REL_EL_EQN] >> first_x_assum irule >> simp[]) >>
  `!p. lo <= p /\ p < hi ==>
     (EL p cc.bb_instructions).inst_opcode = (EL p bb.bb_instructions).inst_opcode /\
     (^abort_cut (EL p cc.bb_instructions) <=> ^abort_cut (EL p bb.bb_instructions)) /\
     (EL p cc.bb_instructions).inst_outputs = (EL p bb.bb_instructions).inst_outputs /\
     (MEM (EL p bb.bb_instructions).inst_opcode [ASSERT;LT;ADD] ==> EL p cc.bb_instructions = EL p bb.bb_instructions) /\
     ((pure_decode_opcode (EL p bb.bb_instructions).inst_opcode \/ MEM (EL p bb.bb_instructions).inst_opcode [MLOAD;ILOAD;SHA3;ASSERT]) /\
      ^observes fn' v (EL p cc.bb_instructions) ==> ^observes fn v (EL p bb.bb_instructions)) /\
     ((EL p bb.bb_instructions).inst_opcode = MLOAD /\ (EL p bb.bb_instructions).inst_operands = [Var v] /\
      ^observes fn' v (EL p cc.bb_instructions) ==> (EL p cc.bb_instructions).inst_operands = (EL p bb.bb_instructions).inst_operands)` by
    (qx_gen_tac `p` >> strip_tac >>
     qspecl_then [`fn`,`fn'`,`alloc`,`v`,`EL p bb.bb_instructions`,`EL p cc.bb_instructions`] mp_tac
       (Q.GENL [`fn`,`fn'`,`alloc`,`root`,`i`,`j`] fwd_slice_item) >>
     impl_tac >- (rpt (qpat_x_assum `!x. lo <= x /\ x < hi ==> _` (qspec_then `p` mp_tac)) >> BETA_TAC >> fs[] >> metis_tac[]) >> BETA_TAC >> simp[]) >>
  pop_assum (fn th => let val p = fst (dest_forall (concl th))
    in map_every (assume_tac o GEN p o DISCH (fst (dest_imp (concl (SPEC p th)))) o BETA_RULE) (CONJUNCTS (UNDISCH (SPEC p th))) end) >>
  rpt (qpat_x_assum `LIST_REL _ _ _` kall_tac) >>
  conj_tac
  >- (qx_gen_tac `j` >> strip_tac >>
      qpat_x_assum `!j. _ ==> ?b. _` (qspec_then `j` mp_tac) >>
      impl_tac >- (qpat_assum `!p. _ ==> _.inst_opcode = _` (qspec_then `j` mp_tac) >> simp[]) >> strip_tac >>
      `?m. (lo <= m /\ m < j /\ ^abort_cut (EL m bb.bb_instructions)) /\
           !x. lo <= x /\ x < j /\ ^abort_cut (EL x bb.bb_instructions) ==> x <= m` by
        (BETA_TAC >> qspecl_then [`\x. lo <= x /\ x < j /\ ^abort_cut (EL x bb.bb_instructions)`] (fn th => MATCH_MP_TAC (fst (EQ_IMP_RULE (BETA_RULE th)))) arithmeticTheory.num_MAX >> conj_tac
         >- (qexists_tac `b` >> simp[]) >> qexists_tac `j` >> simp[]) >>
      qexists_tac `m` >> asm_rewrite_tac[] >> conj_tac
       >- (qpat_assum `!p. _ ==> (_ <=> _)` (qspec_then `m` mp_tac) >> `m < hi` by decide_tac >> asm_rewrite_tac[] >> metis_tac[]) >>
      qx_gen_tac `p` >> strip_tac >>
      `lo <= p /\ p < hi /\ b < p` by (qpat_x_assum `!x. _ ==> x <= m` (qspec_then `b` mp_tac) >> fs[] >> decide_tac) >>
      `~(^abort_cut (EL p bb.bb_instructions))` by
        (BETA_TAC >> Cases_on `p = j` >- (gvs[] >> metis_tac[]) >>
         qpat_x_assum `!x. _ ==> x <= m` (qspec_then `p` mp_tac) >> `lo <= p /\ p < hi` by decide_tac >> simp[] >> metis_tac[]) >>
      qpat_x_assum `!p. _ ==> _ ==> ?x. _` (qspec_then `p` mp_tac) >>
      qpat_x_assum `!p. b < p /\ p <= j ==> _` (qspec_then `p` mp_tac) >>
      qpat_assum `!p. _ ==> _ fn _` (qspec_then `p` mp_tac) >> simp[] >> metis_tac[])
  >> qx_genl_tac [`k`,`j`] >> disch_tac
  >> pop_assum (fn th => map_every assume_tac (CONJUNCTS th)) >>
  `lo <= j /\ k < hi` by simp[] >>
  qpat_x_assum `!k j. _ ==> _` (qspecl_then [`k`,`j`] mp_tac) >> impl_tac
  >- (qpat_assum `!p. _ ==> _.inst_opcode = _` (fn th => map_every (fn x => mp_tac (Q.SPEC x th) >> impl_tac >- simp[] >> strip_tac) [`k`,`j`]) >>
      asm_rewrite_tac[] >> conj_tac >- metis_tac[] >> conj_tac
      >- (qpat_assum `!p. _ ==> _ ==> ?x. _` (qspec_then `k` mp_tac) >> simp[] >> fs[] >> first_x_assum MATCH_MP_TAC >> simp[]) >>
      conj_tac >- fs[] >> qx_gen_tac `p` >> strip_tac >> qpat_assum `!p. _ ==> (_ <=> _)` (qspec_then `p` mp_tac) >>
      qpat_assum `!p. k < p /\ p < j ==> _` (qspec_then `p` mp_tac) >> `lo <= p /\ p < hi` by decide_tac >> simp[] >> metis_tac[]) >>
  strip_tac >> gvs[] >>
  qpat_assum `!p. _ ==> (_.inst_opcode = _ \/ _) ==> _ = _` (fn th => map_every (fn x => mp_tac (Q.SPEC x th)) [`k+1`,`k+2`,`k+3`]) >>
  qpat_assum `!p. _ ==> _ ==> _.inst_operands = _` (qspec_then `k` mp_tac) >>
  impl_tac >- simp[] >> disch_then (fn th => mp_tac th >> impl_tac >- (simp[] >> metis_tac[]) >> simp[])
QED

Triviality fwd_layout:
  fwd_window_step fn fn' /\ ALL_DISTINCT (fn_labels fn) ==>
  ?f. fn'.fn_blocks = MAP f fn.fn_blocks /\ HD fn'.fn_blocks = f (HD fn.fn_blocks) /\
    (!bb. MEM bb fn.fn_blocks ==> ^fwd_bb fn bb (f bb)) /\
    (!b c. MEM b fn.fn_blocks /\ MEM c fn.fn_blocks ==> (f b = f c <=> b = c))
Proof
  rw[fwd_window_step_def,fn_labels_def] >> gvs[ALL_DISTINCT_APPEND] >>
  qexists_tac `\b. if b = bb then bb' else b` >>
  `!b. MEM b pre \/ MEM b post ==> b.bb_label <> bb.bb_label` by
    (fs[MEM_MAP] >> metis_tac[]) >>
  `!ls. (ls = pre \/ ls = post) ==> MAP (\b. if b = bb then bb' else b) ls = ls` by
    (rpt strip_tac >> CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [GSYM MAP_ID])) >> irule MAP_CONG >> rw[] >> metis_tac[]) >>
  simp[] >> conj_tac >- (Cases_on `pre` >> fs[] >> metis_tac[]) >>
  conj_tac >- (rw[] >> simp[LIST_REL_EL_EQN] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> rw[] >> metis_tac[]
QED

Triviality fwd_targets:
  LIST_REL (^fwd_inst fn) xs ys /\ EVERY (\i. P (extend_window_targets i)) xs /\ P [] ==>
  EVERY (\i. P (extend_window_targets i)) ys
Proof
  rewrite_tac[EVERY_MEM] >> strip_tac >> rpt strip_tac >>
  drule_all LIST_REL_MEM_IMP_R >> BETA_TAC >> strip_tac
  >- (`extend_window_targets (mk_nop_inst x) = []` by (irule inl_restore_nonterm_targets >> simp[mk_nop_inst_def,is_terminator_def]) >> simp[]) >>
  metis_tac[]
QED

Triviality fwd_every:
  LIST_REL (^fwd_inst fn) xs ys /\ P NOP [] /\
  EVERY (\i. P i.inst_opcode i.inst_outputs) xs ==>
  EVERY (\i. P i.inst_opcode i.inst_outputs) ys
Proof
  rewrite_tac[EVERY_MEM] >> strip_tac >> rpt strip_tac >>
  drule_all LIST_REL_MEM_IMP_R >> BETA_TAC >> strip_tac >> gvs[mk_nop_inst_def] >> metis_tac[]
QED

Triviality fwd_geometry:
  MEM opening blocks /\ MEM closing blocks /\ EVERY (\b. MEM b blocks) mids /\
  (!b. MEM b blocks ==> ^fwd_bb fn b (f b)) /\ (f opening = f closing <=> opening = closing) ==>
  LIST_REL (^fwd_inst fn) (inl_restore_interior opening a mids closing r)
    (inl_restore_interior (f opening) a (MAP f mids) (f closing) r)
Proof
  strip_tac >> asm_rewrite_tac[inl_restore_interior_def] >>
  `LIST_REL (^fwd_bb fn) mids (MAP f mids)` by
    (fs[EVERY_MEM] >> simp_tac bool_ss[Once LIST_REL_EL_EQN,EL_MAP,LENGTH_MAP] >> gen_tac >> strip_tac >> first_x_assum MATCH_MP_TAC >> first_x_assum MATCH_MP_TAC >> simp[MEM_EL] >> metis_tac[]) >>
  drule fwd_flat >> rewrite_tac[fn_insts_blocks_flat] >> strip_tac >>
  Cases_on `opening = closing` >> simp[] >> fs[EVERY_MEM] >>
  rpt (irule LIST_REL_APPEND_suff >> conj_tac) >>
  metis_tac[rich_listTheory.EVERY2_TAKE,rich_listTheory.EVERY2_DROP]
QED

Triviality fwd_fixed:
  LIST_REL (^fwd_inst fn) xs ys /\ i < LENGTH xs /\
  MEM (EL i xs).inst_opcode [DALLOCA;SETFMP] ==>
  EL i ys = EL i xs
Proof
  simp_tac bool_ss [LIST_REL_EL_EQN] >> strip_tac >>
  first_x_assum (qspec_then `i` mp_tac) >> fs[] >> strip_tac >> gvs[]
QED

Triviality fwd_restore:
  HD (MAP f blocks) = f (HD blocks) /\
  (!b. MEM b blocks ==> ^fwd_bb fn b (f b)) /\
  (!b c. MEM b blocks /\ MEM c blocks ==> (f b = f c <=> b = c)) /\
  extend_restore_ok blocks opening a mids closing r /\
  ^forward_safe_window fn opening a mids closing r ==>
  extend_restore_ok (MAP f blocks) (f opening) a (MAP f mids) (f closing) r
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `MEM opening blocks /\ MEM closing blocks /\ EVERY (\b. MEM b blocks) mids /\
   a < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions` by
    fs[extend_restore_ok_def] >>
  `LIST_REL (^fwd_inst fn) (inl_restore_interior opening a mids closing r)
    (inl_restore_interior (f opening) a (MAP f mids) (f closing) r)` by
    (match_mp_tac (Q.INST [`blocks` |-> `blocks`] fwd_geometry) >> simp_tac bool_ss [] >> asm_simp_tac bool_ss []) >>
  `MAP (\bb. bb.bb_label) (MAP f mids) = MAP (\bb. bb.bb_label) mids` by
    (simp[MAP_MAP_o,combinTheory.o_DEF,MAP_EQ_f] >> fs[EVERY_MEM] >> metis_tac[]) >>
  `!b. MEM b blocks ==> LENGTH (f b).bb_instructions = LENGTH b.bb_instructions` by
    metis_tac[LIST_REL_LENGTH] >>
  qpat_assum `!b. MEM b blocks ==> _ /\ _` (fn th => map_every
    (fn b => mp_tac (Q.SPEC b th) >> impl_tac >- simp[] >> strip_tac) [`opening`,`closing`]) >>
  fs[extend_restore_ok_def,LET_THM,GSYM inl_restore_interior_def] >>
  `EL a (f opening).bb_instructions = EL a opening.bb_instructions /\
   EL r (f closing).bb_instructions = EL r closing.bb_instructions` by
    (conj_tac >> match_mp_tac (Q.INST [`fn` |-> `fn:ir_function`] fwd_fixed) >> simp[]) >>
  `!b. MEM b blocks ==> (MEM (f b) (MAP f mids) <=> MEM b mids)` by
    (simp[MEM_MAP] >> fs[EVERY_MEM] >> metis_tac[]) >>
  simp_tac (srw_ss()) [EVERY_MAP,combinTheory.o_DEF] >>
  rpt conj_tac >> TRY (irule MEM_MAP_f >> simp[])
  >- (fs[EVERY_MEM] >> metis_tac[MEM_MAP_f])
  >- (qexists_tac `v` >> simp[] >> ho_match_mp_tac (Q.INST [`fn` |-> `fn:ir_function`,
        `xs` |-> `inl_restore_interior opening a mids closing r`] fwd_every) >> asm_simp_tac bool_ss [] >> simp[])
  >- (ho_match_mp_tac (Q.INST [`fn` |-> `fn:ir_function`,
        `xs` |-> `if opening = closing then inl_restore_interior opening a mids closing r
                 else TAKE r closing.bb_instructions`] fwd_every) >>
      asm_simp_tac bool_ss [MEM] >> conj_tac >- (Cases_on `opening = closing` >- (gvs[]) >> asm_rewrite_tac[] >> match_mp_tac rich_listTheory.EVERY2_TAKE >> asm_rewrite_tac[]) >> simp[]) >>
  Cases_on `opening = closing` >> fs[] >>
  `MEM (HD blocks) blocks` by (Cases_on `blocks` >> fs[]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- metis_tac[]
  >- metis_tac[]
  >- (ho_match_mp_tac (Q.INST [`fn` |-> `fn:ir_function`,`xs` |-> `DROP (SUC a) opening.bb_instructions`] fwd_targets) >>
      simp[] >> irule rich_listTheory.EVERY2_DROP >> simp[])
  >- (rewrite_tac[Once EVERY_MEM] >> qx_gen_tac `b` >> strip_tac >>
      `MEM b blocks` by fs[EVERY_MEM] >>
      BETA_TAC >> ho_match_mp_tac (Q.INST [`fn` |-> `fn:ir_function`,`xs` |-> `b.bb_instructions`] fwd_targets) >>
      simp[] >> fs[EVERY_MEM] >> metis_tac[])
  >- (ho_match_mp_tac (Q.INST [`fn` |-> `fn:ir_function`,`xs` |-> `TAKE a opening.bb_instructions`] fwd_targets) >>
      simp[] >> irule rich_listTheory.EVERY2_TAKE >> simp[]) >>
  gen_tac >> rewrite_tac[Once MEM_MAP] >> strip_tac >> gvs[] >>
  rename1 `MEM b blocks` >>
  ho_match_mp_tac (Q.INST [`fn` |-> `fn:ir_function`,`xs` |-> `b.bb_instructions`] fwd_targets) >>
  simp[] >> metis_tac[]
QED

Triviality fwd_decode:
  LIST_REL (^fwd_inst fn) (fn_insts fn) (fn_insts fn') /\
  (!b. MEM b fn.fn_blocks ==> ^fwd_bb fn b (f b)) /\
  (!b c. MEM b fn.fn_blocks /\ MEM c fn.fn_blocks ==> (f b = f c <=> b = c)) /\
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  ^forward_safe_window fn opening a mids closing r /\
  extend_decode_window_ok fn opening a mids closing r ==>
  extend_decode_window_ok fn' (f opening) a (MAP f mids) (f closing) r
Proof
  simp_tac bool_ss [functionInlinerRestoreContractTheory.extend_decode_window_ok_def] >> strip_tac >>
  `MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\ EVERY (\b. MEM b fn.fn_blocks) mids /\
   a < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions /\
   (EL a opening.bb_instructions).inst_opcode = DALLOCA` by fs[extend_restore_ok_def] >>
  `MEM (EL a opening.bb_instructions) (fn_insts fn)` by
    (simp[fn_insts_def,unitShapeDefsTheory.MEM_fn_insts_blocks_iff] >> metis_tac[EL_MEM]) >>
  `!b. MEM b fn.fn_blocks ==> LENGTH (f b).bb_instructions = LENGTH b.bb_instructions` by
    metis_tac[LIST_REL_LENGTH] >>
  qpat_assum `!b. MEM b fn.fn_blocks ==> _ /\ _` (qspec_then `opening` mp_tac) >> simp[] >> strip_tac >>
  `EL a (f opening).bb_instructions = EL a opening.bb_instructions` by
    (match_mp_tac (BETA_RULE (Q.INST [`fn` |-> `fn:ir_function`] fwd_fixed)) >> simp[]) >>
  simp_tac bool_ss [LET_THM] >> rpt strip_tac >> gvs[] >> rename1 `(EL a opening.bb_instructions).inst_outputs = [v]` >>
  `!b lo hi. MEM b fn.fn_blocks /\ hi <= LENGTH b.bb_instructions /\
      EVERY (^fwd_usable fn) (TAKE (hi-lo) (DROP lo b.bb_instructions)) /\
      ^safe_slice fn v (b,lo,hi) ==> ^safe_slice fn' v (f b,lo,hi)` by
    (BETA_TAC >> rpt gen_tac >> strip_tac >> match_mp_tac (Q.INST [`fn` |-> `fn:ir_function`,
       `alloc` |-> `EL a opening.bb_instructions`,`bb` |-> `b:basic_block`] (BETA_RULE fwd_slice)) >>
     simp[LET_THM]) >>
  `(f opening = f closing) = (opening = closing)` by simp[] >>
  Cases_on `opening = closing` >> fs[inl_restore_interior_def,EVERY_FLAT,EVERY_MAP,combinTheory.o_DEF]
  >- (qpat_x_assum `!b lo hi. _` (qspecl_then [`closing`,`SUC a`,`r`] mp_tac) >>
      simp[LET_THM] >> impl_tac >- first_assum ACCEPT_TAC >> simp[]) >>
  qpat_assum `!b lo hi. _` (fn th => map_every (fn xs => mp_tac (Q.SPECL xs th))
    [[`opening`,`SUC a`,`LENGTH opening.bb_instructions`],[`closing`,`0`,`r`]]) >>
  fs[LET_THM] >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  rewrite_tac[GSYM LENGTH_DROP,TAKE_LENGTH_ID] >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (fn th => PURE_REWRITE_TAC[th]) >> fs[] >>
  conj_tac
  >- (rewrite_tac[Once EVERY_MEM] >> BETA_TAC >> qx_gen_tac `b` >> strip_tac >>
      `MEM b fn.fn_blocks` by fs[EVERY_MEM] >>
      qpat_x_assum `!b lo hi. _` (qspecl_then [`b`,`0`,`LENGTH b.bb_instructions`] mp_tac) >>
      simp[LET_THM] >> fs[EVERY_MEM] >>
      rpt (qpat_x_assum `!x. MEM x mids ==> _` (strip_assume_tac o UNDISCH o Q.SPEC `b`)) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]) >>
  fs[]
QED

Theorem fwd_window_step_decode_safe:
  ^decode_safe_windows fn /\ fwd_window_step fn fn' /\ ALL_DISTINCT (fn_labels fn) ==>
  ^decode_safe_windows fn'
Proof
  BETA_TAC >> strip_tac >>
  drule_all (BETA_RULE fwd_layout) >> strip_tac >>
  drule (BETA_RULE fwd_align) >> strip_tac >>
  `LIST_REL (^fwd_inst fn) (fn_insts fn) (fn_insts fn')` by
    (BETA_TAC >> drule (BETA_RULE fwd_flat) >> rewrite_tac[fn_insts_def]) >>
  qx_genl_tac [`c`,`r`] >> strip_tac >>
  qpat_x_assum `MEM c _` mp_tac >> asm_rewrite_tac[MEM_MAP] >>
  disch_then (qx_choose_then `closing` (CONJUNCTS_THEN2 SUBST_ALL_TAC assume_tac)) >>
  qpat_assum `!b. MEM b fn.fn_blocks ==> _ /\ _` (qspec_then `closing` mp_tac) >>
  impl_tac >- simp[] >> disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  `EL r (f closing).bb_instructions = EL r closing.bb_instructions` by
    (fs[LIST_REL_EL_EQN] >> qpat_assum `!n. n < LENGTH closing.bb_instructions ==> _` (qspec_then `r` mp_tac) >> impl_tac >- simp[] >> strip_tac >> gvs[mk_nop_inst_def]) >>
  qpat_x_assum `!closing r. _` (qspecl_then [`closing`,`r`] mp_tac) >>
  impl_tac >- fs[LIST_REL_EL_EQN] >> strip_tac >>
  qexistsl_tac [`f opening`,`a`,`MAP f mids`] >>
  `MEM opening fn.fn_blocks /\ EVERY (\b. MEM b fn.fn_blocks) mids` by fs[extend_restore_ok_def] >>
  rpt conj_tac
  >- (match_mp_tac (Q.INST [`fn` |-> `fn:ir_function`] (BETA_RULE fwd_restore)) >> qpat_assum `fn'.fn_blocks = _` (fn eq => qpat_assum `HD _ = _` (assume_tac o REWRITE_RULE [eq])) >> rpt conj_tac >> first_assum (ACCEPT_TAC o BETA_RULE))
  >- (match_mp_tac (BETA_RULE fwd_decode) >> rpt conj_tac >> first_assum (ACCEPT_TAC o BETA_RULE)) >>
  match_mp_tac (BETA_RULE (Q.INST [`fn` |-> `fn:ir_function`,
    `xs` |-> `inl_restore_interior opening a mids closing r`] fwd_safe_interior)) >>
  conj_tac >- first_assum (ACCEPT_TAC o BETA_RULE) >> conj_tac >> TRY (first_assum (ACCEPT_TAC o BETA_RULE)) >>
  match_mp_tac (BETA_RULE (Q.INST [`blocks` |-> `fn.fn_blocks`] fwd_geometry)) >> asm_simp_tac bool_ss []
QED

Triviality restore_extend_forward_safe:
  (!inst v. MEM inst (fn_insts fn) /\ inst.inst_opcode <> ASSIGN /\ MEM v inst.inst_outputs ==>
     FILTER (\i. MEM v i.inst_outputs) (fn_insts fn) = [inst]) /\
  compile_state_ok st /\ acyclic_struct_metadata cenv.ce_struct_fields /\
  compile_extend_array cenv dst loc elem cap src_ty src_vv st = ((),st') /\
  (?prefix suffix. added_insts st st' =
    prefix ++ [EL a opening.bb_instructions] ++ inl_restore_interior opening a mids closing r ++
    [EL r closing.bb_instructions] ++ suffix) /\
  (!i. MEM i (added_insts st st') ==> MEM i (fn_insts fn)) ==>
  ^forward_safe_window fn opening a mids closing r
Proof
  strip_tac >> drule_all restore_extend_emitted_mcopy_writers >> PURE_REWRITE_TAC[EVERY_MEM] >> BETA_TAC >>
  strip_tac >> qx_gen_tac `i` >> strip_tac >>
  qpat_x_assum `!i. MEM i (added_insts _ _) ==> _ /\ _` (qspec_then `i` mp_tac) >>
  impl_tac >- simp[] >> strip_tac >> conj_tac >- simp[] >> strip_tac >> qx_genl_tac [`dest`,`src`,`sz`] >> strip_tac >>
  qpat_x_assum `_ = MCOPY ==> _` mp_tac >> impl_tac >- simp[] >> disch_then (qspecl_then [`dest`,`src`,`sz`] mp_tac) >> asm_rewrite_tac[] >> strip_tac >> qx_gen_tac `writer` >> strip_tac >>
  `MEM w (fn_insts fn)` by metis_tac[] >>
  qpat_x_assum `!i v. _ ==> FILTER _ _ = _` (qspecl_then [`w`,`dest`] mp_tac) >>
  (impl_tac >- simp[]) >>
  disch_then (mp_tac o Q.AP_TERM `MEM (writer:instruction)`) >> simp[MEM_FILTER] >> strip_tac >> gvs[]
QED
