(*
 * Scratch: the run stage of RemoveUnused's drop half, from the context
 * that keeps every ALLOCA to the pass output.  Admitted pieces and the
 * stage closed over them.
 *)
Theory o2RunRemoveUnusedDrop
Ancestors
  o2TransportDrop o2RemoveUnusedDropRelation o2RemoveUnusedDropAlloca
  o1LowerDloadJointRelation o1LowerDloadJointArithmetic o1LowerDloadJointCompare
  o1LowerDloadJointShift o1LowerDloadJointTernary o1LowerDloadJointResidualScalar
  o1LowerDloadJointScalar o1LowerDloadJointAssign o1LowerDloadShared
  o1LowerDloadJointExternal o1LowerDloadExceptional o1LowerDloadExternalEffects
  o1LowerDloadJointInternalEffects o1LowerDloadJointStorageWrite
  o1LowerDloadJointMemoryWrite o1LowerDloadJointRangeCopy o1LowerDloadJointCleanWrite o1LowerDloadEnvironment
  o1LowerDloadBranchExec o1LowerDloadJointReturn o1LowerDloadHaltResult o1LowerDloadAbortResult
  o1LowerDloadJointMemoryRead o1LowerDloadJointRangeRead o1LowerDloadJointStorageRead
  o1LowerDloadOpaque venomExecProofs
  deadStoreElimCopySteps deadStoreElimStoreSteps
  o1SafeUpto lowerDloadExternalEffects lowerDloadExternalMemory venomCallOracleDefs
  o2PtrProvenance o2UnitShapeDefs unitShapeDefs contextActiveInstProps taintAgreeReadWindow
  o2PtrRunDriver o2PtrRow o2PassContract o1PassContract
  o1LowerDloadOccurrence contextCodegenRel codegenRel ptrDiscipline decodeStopReach
  removeUnusedProofs gasEvents unitMemInv pointerConfinedDefs memLocDefs
  venomInstProofs venomExecSemantics venomWf venomInst venomState opcodeClass
  list pred_set finite_map o1ContractSimplifyCfgSrcFrame[qualified]
  o2RunRemoveUnusedKeep[qualified,ignore_grammar]
  venomFnInstsProofs[qualified,ignore_grammar]
  rich_list[qualified,ignore_grammar] lowerDloadPtrClosure[qualified,ignore_grammar]
  o1LowerDloadClosure[qualified,ignore_grammar] pointerConfinedProps[qualified,ignore_grammar]
  readonlyInvokeCopyFwdStepsControl readonlyInvokeCopyFwdStepsDirectErrors
  readonlyInvokeCopyFwdStepsExternalErrors
  fmpRestoreEraseProps o1LowerDloadOrdinaryDispatch
  o1LowerDloadJointRead0 o1LowerDloadJointRead1 o1LowerDloadJointRetpc o1LowerDloadJointParam
  o2FmpFrameInvariant o1LowerDloadJointIdentity
  o1LowerDloadReadiness o1LowerDloadMapEvolution o1LowerDloadOccurrenceHeadroom
  o1LowerDloadPairedAllocation o1LowerDloadRawBridge[qualified] lowerDloadDynHeadroom frameRelocationMemory contextRawReachable lowerDloadPtrRawReachable venomMemProps venomInstProps[qualified] irSupply
  lowerDloadPtrForward dftGasFromListLookup deadStoreElimReturnDataCopySteps passSharedProps
  concretizePtrCoverageStaticMem[qualified,ignore_grammar] ptrSafeRun instIdxIndep
  o2RunAssignElimCarry[qualified,ignore_grammar] o2RunAssignElim[qualified,ignore_grammar]
Libs
  stepInstBaseLib

(* A source state and a target state of one frame with the same retained
   instruction next: drop_pair before it asks the source to stand on that
   instruction. *)
Definition drop_aligned_def:
  drop_aligned vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target t <=>
    lookup_function func.fn_name C'.ctx_functions = SOME target /\
    ?n a U B HP H sites.
      drop_boundary vs C C' lo D stk PG G tn func inst s t
        n a U B HP H sites (MAP (\f. f.cf_state) stk') /\
      drop_ghosts lo (dyn_floor C vs) sites target HP H PG G tn PG' G' tn' /\
      drop_saved_frames C' lo (dyn_floor C vs) sites U stk stk'
End

(* The relation the drop half's induction carries: drop_rel's two arms and
   the target state reachable.  The pair arm holds away from the states
   after a revert forwarding's copy; the tail arm holds there, with the
   copied range, read through the copy's own operands, equal on both sides. *)
Definition ru_drop_inv_def:
  ru_drop_inv vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target j t <=>
    ((drop_pair vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target j t /\
      ~?bb b e. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
                revert_forward_pair bb b e /\ b < s.vs_inst_idx /\ s.vs_inst_idx <= e) \/
     (drop_revert_tail vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target j t /\
      ?bb b e p src rds x y len.
        lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
        revert_forward_pair bb b e /\ b < s.vs_inst_idx /\ s.vs_inst_idx <= e /\
        (EL b bb.bb_instructions).inst_operands = [p; src; rds] /\
        eval_operand p s = SOME x /\ eval_operand p t = SOME y /\
        eval_operand rds s = SOME len /\ eval_operand rds t = SOME len /\
        read_memory (w2n x) (w2n len) s = read_memory (w2n y) (w2n len) t)) /\
    frame_reachable F vs C' stk' PG' G' tn' target j t
End

Theorem ru_drop_inv_drop_rel:
  ru_drop_inv vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target j t ==>
  drop_rel vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target j t
Proof
  rewrite_tac[ru_drop_inv_def, drop_rel_def] >> strip_tac >> asm_rewrite_tac[]
QED

val not_stopped = ``\G tn fn (i:instruction) s. ~decode_stop G tn fn s``;

val drop_input = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  dead_wf D /\ o1_run_state_ok vs /\ src_inv_of F o2_ptr_ok D Ck vs``;

val drop_stop_clause = ``
  !lo stk PG G tn fn i s stk' PG' G' tn' fn' j t.
    fixed_region_reserved lo Ck /\
    ptr_discipline_of F o2_ptr_ok lo Ck vs /\
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs Ck
      stk PG G tn fn i s /\
    ru_drop_inv vs Ck C' lo D
      stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
    decode_stop G tn fn s ==>
    decode_stop G' tn' fn' t``;

val drop_revert_clause = ``
  !lo stk PG G tn fn i s stk' PG' G' tn' fn' j t u.
    fixed_region_reserved lo Ck /\
    ptr_discipline_of F o2_ptr_ok lo Ck vs /\
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs Ck
      stk PG G tn fn i s /\
    ru_drop_inv vs Ck C' lo D
      stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
    in_revert_forward fn s /\ i.inst_opcode = REVERT /\
    step_inst_base i s = Abort Revert_abort u ==>
    ?u'. step_inst_base j t = Abort Revert_abort u' /\
         u'.vs_returndata = u.vs_returndata``;

val lo_facts = ``
  fixed_region_reserved lo Ck /\ ptr_discipline_of F o2_ptr_ok lo Ck vs``;

val block_start = ``vs with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                               vs_inst_idx := 0 |>``;

(* The state s of f is after a revert forwarding's copy, up to its REVERT. *)
fun after_copy f s = ``?bb b e. lookup_block (^s).vs_current_bb (^f).fn_blocks = SOME bb /\
                                revert_forward_pair bb b e /\
                                b < (^s).vs_inst_idx /\ (^s).vs_inst_idx <= e``;
val source_after = after_copy ``fn:ir_function`` ``s:venom_state``;

val guarded_source = ``
  frame_reachable_while F ^not_stopped vs Ck stk PG G tn fn i s /\
  ~decode_stop G tn fn s``;

(* The five closure rules of target reachability, at the pull-back of the
   induction's relation. *)
val pulled = ``pullback_at F ^not_stopped vs Ck (ru_drop_inv vs Ck C' lo D)``;
val (entry_case, next_case, block_case, call_case, return_case) =
  case pullback_cases_def
       |> ISPECL [``F``, not_stopped, ``vs:venom_state``, ``C':venom_context``, pulled]
       |> BETA_RULE |> concl |> rhs |> strip_conj of
    [a, b, c, d, e] => (a, b, c, d, e)
  | _ => raise Fail "pullback_cases: five conjuncts expected";

(* 1a. The pointer row of a function that lost ALLOCAs nothing uses.  The
   landed ru_ptr_filter asks equal alloca_roots and ptr_roots, which fails
   here.  Owner: drop half, for ru_drop_statics, at fn and at reachable_fn.
   Exports owed by o2RunRemoveUnusedKeep, all [local] there: ru_fn_shape,
   ru_stage_functions, ru_pre_fmp_filter, ru_pointer_subset, ru_pointer_used,
   ru_obs_subset, ru_ptr_use_filter. *)
Theorem ru_ptr_filter_shrink:
  o2_ptr_ok P f /\ sublist (fn_insts g) (fn_insts f) /\
  alloca_roots g SUBSET alloca_roots f /\
  ptr_roots P g DIFF alloca_roots g = ptr_roots P f DIFF alloca_roots f /\
  (!v i. v IN alloca_roots f /\ v NOTIN alloca_roots g /\ MEM i (fn_insts f) ==>
         ~MEM (Var v) i.inst_operands) /\
  g.fn_forced_alloc_positions = f.fn_forced_alloc_positions /\
  (!i j v. MEM i (fn_insts g) /\ MEM (Var v) i.inst_operands /\
    MEM j (fn_insts f) /\ MEM v j.inst_outputs ==> MEM j (fn_insts g)) ==>
  o2_ptr_ok P g
Proof
  strip_tac >>
  `!i. MEM i (fn_insts g) ==> MEM i (fn_insts f)` by metis_tac[rich_listTheory.sublist_mem] >>
  `alloca_roots g SUBSET ptr_roots P g /\ alloca_roots f SUBSET ptr_roots P f` by
    simp[ptr_roots_def,SUBSET_DEF] >>
  `ptr_roots P g SUBSET ptr_roots P f /\
    ptr_roots P f DIFF ptr_roots P g SUBSET alloca_roots f DIFF alloca_roots g` by
    (fs[SUBSET_DEF,EXTENSION] >> metis_tac[]) >>
  `!roots. FINITE roots ==> pointer_derived_vars g roots SUBSET pointer_derived_vars f roots` by
    metis_tac[o2RunRemoveUnusedKeepTheory.ru_pointer_subset] >>
  `fn_pv P g SUBSET fn_pv P f` by
    (simp[fn_pv_def] >>
     irule SUBSET_TRANS >> qexists_tac `pointer_derived_vars f (ptr_roots P g)` >>
     metis_tac[o1LowerDloadClosureTheory.FINITE_ptr_roots,lowerDloadPtrClosureTheory.pointer_derived_vars_mono]) >>
  `!i v. MEM i (fn_insts g) /\ MEM (Var v) i.inst_operands /\ v IN fn_pv P f ==>
    v IN fn_pv P g` by (
    mp_tac (Q.INST [`fn` |-> `f`,`roots` |-> `ptr_roots P f`,`X` |->
      `\v. (?i. MEM i (fn_insts g) /\ MEM (Var v) i.inst_operands) ==> v IN fn_pv P g`]
      lowerDloadPtrClosureTheory.pointer_derived_vars_induction) >>
    BETA_TAC >> impl_tac
    >- (simp[o1LowerDloadClosureTheory.FINITE_ptr_roots] >> conj_tac
        >- (rpt strip_tac >>
            `v IN ptr_roots P g` by (CCONTR_TAC >> fs[SUBSET_DEF] >> metis_tac[]) >>
            simp[fn_pv_def,pointerConfinedPropsTheory.roots_in_pointer_derived_vars,o1LowerDloadClosureTheory.FINITE_ptr_roots]) >>
        rpt strip_tac >>
        `MEM i (fn_insts g)` by metis_tac[] >>
        simp[fn_pv_def] >>
        irule lowerDloadPtrClosureTheory.pointer_derived_vars_edge >> simp[o1LowerDloadClosureTheory.FINITE_ptr_roots] >>
        qexistsl_tac [`i`,`v`] >> fs[fn_pv_def] >> metis_tac[]) >>
    simp[fn_pv_def] >> metis_tac[]) >>
  `fn_obs g SUBSET fn_obs f` by metis_tac[o2RunRemoveUnusedKeepTheory.ru_obs_subset] >>
  `!bb i. MEM bb g.fn_blocks /\ MEM i bb.bb_instructions ==>
     MEM i (fn_insts g) /\ ?b. MEM b f.fn_blocks /\ MEM i b.bb_instructions` by
    metis_tac[venomFnInstsProofsTheory.MEM_fn_insts,fn_insts_def,MEM_fn_insts_blocks_iff] >>
  qpat_x_assum `o2_ptr_ok P f` (strip_assume_tac o REWRITE_RULE [o2_ptr_ok_def]) >>
  simp_tac bool_ss [o2_ptr_ok_def] >> rpt conj_tac
  >- metis_tac[]
  >- (gen_tac >> strip_tac >>
      qpat_assum `!inst. MEM inst (fn_insts f) ==> _` (qspec_then `inst` mp_tac) >>
      impl_tac >- metis_tac[] >>
      disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >> simp[]
      >- metis_tac[o2RunRemoveUnusedKeepTheory.ru_pre_fmp_filter] >>
      conj_tac >- (fs[SUBSET_DEF] >> metis_tac[]) >>
      irule o2RunRemoveUnusedKeepTheory.ru_ptr_use_filter >>
      qexists_tac `fn_pv P f` >> simp[] >> metis_tac[])
  >- (qpat_x_assum `affine_pointer_ops f _` mp_tac >>
      simp[affine_pointer_ops_def,GSYM fn_pv_def] >>
      fs[SUBSET_DEF] >> metis_tac[])
  >- (qpat_x_assum `phi_ptr_ok P f` mp_tac >>
      simp[phi_ptr_ok_def] >> fs[SUBSET_DEF] >> metis_tac[]) >>
  `pointer_derived_vars g (alloca_roots g) SUBSET pointer_derived_vars f (alloca_roots f)` by
    (irule SUBSET_TRANS >> qexists_tac `pointer_derived_vars f (alloca_roots g)` >>
     metis_tac[pointerConfinedPropsTheory.FINITE_alloca_roots,lowerDloadPtrClosureTheory.pointer_derived_vars_mono]) >>
  rpt strip_tac >>
  `FINITE (alloca_roots f) /\ FINITE (ptr_roots P f DIFF alloca_roots f)` by
    simp[pointerConfinedPropsTheory.FINITE_alloca_roots,o1LowerDloadClosureTheory.FINITE_ptr_roots] >>
  fs[SUBSET_DEF] >> metis_tac[]
QED

Triviality ru_drop_code_filter:
  unused_alloca_drop f g /\
  (!i j v. MEM i (fn_insts f) /\ MEM j (fn_insts f) /\
    i.inst_opcode = ALLOCA /\ j.inst_opcode <> ALLOCA /\
    MEM v i.inst_outputs /\ MEM v j.inst_outputs ==> F) ==>
  (o2_ptr_ok P f ==> o2_ptr_ok P g) /\
  (pre_fmp_syntax_ok f ==> pre_fmp_syntax_ok g) /\
  g.fn_eom = f.fn_eom /\ g.fn_fmp_signature = f.fn_fmp_signature /\
  (!i. MEM i (fn_insts g) ==> MEM i (fn_insts f)) /\
  (!i. MEM i (fn_insts f) /\ i.inst_opcode <> ALLOCA ==> MEM i (fn_insts g))
Proof
  simp_tac bool_ss [unused_alloca_drop_def] >> strip_tac >>
  `!i. MEM i (fn_insts g) <=> MEM i (fn_insts f) /\ ~Q i` by
    (simp[fn_insts_def,fn_insts_blocks_MEM,MEM_MAP,MEM_FILTER,PULL_EXISTS] >>
     metis_tac[]) >>
  `!i. MEM i (fn_insts f) /\ Q i ==> i.inst_opcode = ALLOCA /\
     !v j. MEM v i.inst_outputs /\ MEM j (fn_insts f) ==> ~MEM (Var v) j.inst_operands` by
    metis_tac[MEM_fn_insts_blocks_iff,fn_insts_def] >>
  `sublist (fn_insts g) (fn_insts f)` by
    (simp[fn_insts_def] >>
     qspec_tac (`f.fn_blocks`,`bbs`) >> Induct >>
     simp[rich_listTheory.sublist_refl,fn_insts_blocks_def] >>
     metis_tac[rich_listTheory.sublist_append_pair,rich_listTheory.FILTER_sublist]) >>
  `g.fn_name = f.fn_name /\ g.fn_forced_alloc_positions = f.fn_forced_alloc_positions /\
    g.fn_eom = f.fn_eom /\ g.fn_fmp_signature = f.fn_fmp_signature` by simp[] >>
  `!v i. inst_output i = SOME v ==> MEM v i.inst_outputs` by
    (rpt gen_tac >> simp[inst_output_def,AllCaseEqs()] >> metis_tac[MEM]) >>
  `alloca_roots g SUBSET alloca_roots f` by
    (simp[alloca_roots_def,SUBSET_DEF] >> metis_tac[]) >>
  `ptr_roots P g DIFF alloca_roots g = ptr_roots P f DIFF alloca_roots f` by
    (simp[ptr_roots_def,alloca_roots_def,EXTENSION] >> metis_tac[]) >>
  `!v i. v IN alloca_roots f /\ v NOTIN alloca_roots g /\ MEM i (fn_insts f) ==>
    ~MEM (Var v) i.inst_operands` by
    (simp[alloca_roots_def] >> metis_tac[]) >>
  `!i j v. MEM i (fn_insts g) /\ MEM (Var v) i.inst_operands /\
    MEM j (fn_insts f) /\ MEM v j.inst_outputs ==> MEM j (fn_insts g)` by metis_tac[] >>
  qpat_x_assum `g = f with fn_blocks := _` kall_tac >>
  rpt conj_tac
  >- (strip_tac >> irule ru_ptr_filter_shrink >> qexists_tac `f` >> simp[] >> metis_tac[])
  >- (strip_tac >> irule o2RunRemoveUnusedKeepTheory.ru_pre_fmp_filter >>
      qexists_tac `f` >> simp[] >> metis_tac[]) >>
  metis_tac[]
QED

Triviality ru_drop_reachable_filter:
  unused_alloca_drop f g /\
  fn_reachable g = fn_reachable f /\ fn_labels g = fn_labels f /\
  fn_cfg_edge g = fn_cfg_edge f ==>
  unused_alloca_drop (reachable_fn f) (reachable_fn g)
Proof
  strip_tac >>
  qpat_x_assum `unused_alloca_drop f g` (strip_assume_tac o REWRITE_RULE [unused_alloca_drop_def]) >>
  `!l. reachable_inst g l = reachable_inst f l` by
    simp[FUN_EQ_THM,reachable_inst_def,reachable_preds_def,GSYM fn_labels_def] >>
  `!bb i. MEM bb f.fn_blocks /\ MEM i bb.bb_instructions ==>
    (Q i <=> (reachable_inst f bb.bb_label i).inst_opcode = ALLOCA /\
      Q (reachable_inst f bb.bb_label i))` by
    (rpt strip_tac >> simp[reachable_inst_fields] >>
     Cases_on `i.inst_opcode = ALLOCA` >> simp[reachable_inst_def] >>
     metis_tac[]) >>
  simp_tac bool_ss [unused_alloca_drop_def] >>
  qexists_tac `\i. i.inst_opcode = ALLOCA /\ Q i` >> BETA_TAC >>
  conj_tac
  >- (simp_tac (srw_ss()) [reachable_fn_def] >>
      qpat_assum `fn_reachable g = fn_reachable f` (fn th => PURE_REWRITE_TAC [th]) >>
      qpat_assum `!l. reachable_inst g l = _` (fn th => PURE_REWRITE_TAC [th]) >>
      qpat_assum `g = _` (fn th => PURE_REWRITE_TAC [th]) >>
      simp_tac (srw_ss()) [rich_listTheory.FILTER_MAP,MAP_MAP_o,combinTheory.o_DEF,
                            ir_function_component_equality] >>
      irule MAP_CONG >> simp[MEM_FILTER,basic_block_component_equality] >>
      rpt strip_tac >> AP_TERM_TAC >>
      simp_tac bool_ss [rich_listTheory.FILTER_EQ,BETA_THM] >> metis_tac[]) >>
  rpt strip_tac >> asm_rewrite_tac[] >>
  qpat_x_assum `MEM bb (reachable_fn f).fn_blocks`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [reachable_fn_def,MEM_MAP,MEM_FILTER,PULL_EXISTS]) >>
  qpat_x_assum `MEM bb' (reachable_fn f).fn_blocks`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [reachable_fn_def,MEM_MAP,MEM_FILTER,PULL_EXISTS]) >>
  fs[MEM_MAP] >>
  metis_tac[reachable_inst_fields]
QED

Triviality ru_drop_pair_code:
  unused_alloca_drop f g /\ wf_ssa f /\
  fn_reachable g = fn_reachable f /\ fn_labels g = fn_labels f /\
  fn_cfg_edge g = fn_cfg_edge f /\
  o2_ptr_ok P f /\ o2_ptr_ok P (reachable_fn f) /\ pre_fmp_syntax_ok f ==>
  o2_ptr_ok P g /\ o2_ptr_ok P (reachable_fn g) /\ pre_fmp_syntax_ok g /\
  g.fn_eom = f.fn_eom /\ g.fn_fmp_signature = f.fn_fmp_signature /\
  (!i. MEM i (fn_insts g) ==> MEM i (fn_insts f))
Proof
  strip_tac >>
  `!i j v. MEM i (fn_insts f) /\ MEM j (fn_insts f) /\
    i.inst_opcode = ALLOCA /\ j.inst_opcode <> ALLOCA /\
    MEM v i.inst_outputs /\ MEM v j.inst_outputs ==> F` by
      metis_tac[wf_ssa_def,venomWfPropsTheory.ssa_outputs_same_inst,fn_insts_def] >>
  `!i j v. MEM i (fn_insts (reachable_fn f)) /\ MEM j (fn_insts (reachable_fn f)) /\
    i.inst_opcode = ALLOCA /\ j.inst_opcode <> ALLOCA /\
    MEM v i.inst_outputs /\ MEM v j.inst_outputs ==> F` by
    (rpt strip_tac >> fs[MEM_reachable_fn_insts] >>
     metis_tac[reachable_inst_fields,venomFnInstsProofsTheory.MEM_fn_insts]) >>
  `unused_alloca_drop (reachable_fn f) (reachable_fn g)` by metis_tac[ru_drop_reachable_filter] >>
  mp_tac ru_drop_code_filter >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  mp_tac (Q.INST [`f` |-> `reachable_fn f`,`g` |-> `reachable_fn g`] ru_drop_code_filter) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  metis_tac[]
QED

(* 1. The output context's static facts. *)
Theorem ru_drop_statics:
  ^drop_input /\ ^lo_facts ==>
  o1_ctx_shape_at ShapeO2 Ck /\ EVERY (\fn. wf_ssa fn) Ck.ctx_functions /\
  o1_ctx_shape_at ShapeO2 C' /\ EVERY (\fn. wf_ssa fn) C'.ctx_functions /\
  C'.ctx_entry = Ck.ctx_entry /\
  reserved_intervals_wf C'.ctx_global_reserved /\ fixed_region_reserved lo C' /\
  EVERY (\fn. fn.fn_eom = NONE) C'.ctx_functions /\ fmp_free_ctx C' /\
  (ctx_has_dalloca C' ==> ctx_has_dalloca Ck) /\
  (?P. EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn)) C'.ctx_functions) /\
  (!name fn. lookup_function name Ck.ctx_functions = SOME fn ==>
     ?fn'. lookup_function name C'.ctx_functions = SOME fn' /\
           unused_alloca_drop fn fn' /\ fn_entry_label fn' = fn_entry_label fn) /\
  (!name fn'. lookup_function name C'.ctx_functions = SOME fn' ==>
     ?fn. lookup_function name Ck.ctx_functions = SOME fn)
Proof
  strip_tac >>
  `C' = remove_unused_context_with remove_unused_must_preserve_op C` by
    (drule o2RunRemoveUnusedKeepTheory.ru_stage_functions >> strip_tac >>
     fs[ctx_pass_stage_def,remove_unused_context_with_def,remove_unused_function_instance,
        venom_context_component_equality]) >>
  `o1_ctx_shape_at ShapeO2 Ck /\ EVERY (\fn. wf_ssa fn) Ck.ctx_functions` by
    metis_tac[o2RunRemoveUnusedKeepTheory.ru_context_shape] >>
  `o1_ctx_shape_at ShapeO2 C' /\ EVERY (\fn. wf_ssa fn) C'.ctx_functions` by
    metis_tac[o2RunRemoveUnusedKeepTheory.ru_context_shape] >>
  `Ck.ctx_entry = C.ctx_entry /\ C'.ctx_entry = C.ctx_entry /\
    Ck.ctx_global_reserved = C.ctx_global_reserved /\
    C'.ctx_global_reserved = C.ctx_global_reserved` by fs[remove_unused_context_with_def] >>
  `ctx_wf C /\ !f. MEM f C.ctx_functions ==> wf_function f /\ wf_ssa f` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `!f. MEM f C.ctx_functions ==>
      lookup_function f.fn_name C.ctx_functions = SOME f` by
    (fs[ctx_wf_def,ctx_distinct_fn_names_def,ctx_fn_names_def] >>
     metis_tac[venomInstPropsTheory.lookup_function_self]) >>
  `!name. lookup_function name Ck.ctx_functions =
      OPTION_MAP (remove_unused_function_with remove_unused_keep_alloca_op)
        (lookup_function name C.ctx_functions) /\
    lookup_function name C'.ctx_functions =
      OPTION_MAP (remove_unused_function_with remove_unused_must_preserve_op)
        (lookup_function name C.ctx_functions)` by
      simp[remove_unused_context_with_def,lookup_function_map,
           removeUnusedCorrectnessProofsTheory.ru_function_fn_name] >>
  `!f. MEM f C.ctx_functions ==>
    unused_alloca_drop (remove_unused_function_with remove_unused_keep_alloca_op f)
                       (remove_unused_function_with remove_unused_must_preserve_op f)` by
    (rpt strip_tac >>
     irule o2RunRemoveUnusedKeepTheory.ru_keep_half_drops >>
     qexistsl_tac [`C`,`C'`,`rpolicy`,`view`] >> simp[] >>
     metis_tac[]) >>
  `?P. EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn)) Ck.ctx_functions` by
    (qpat_assum `ptr_discipline_of F _ _ _ _` (strip_assume_tac o REWRITE_RULE [ptr_discipline_of_def]) >>
     metis_tac[]) >>
  `reserved_intervals_wf Ck.ctx_global_reserved /\
    EVERY (\fn. fn.fn_eom = NONE) Ck.ctx_functions /\ fmp_free_ctx Ck` by
    fs[src_inv_of_def] >>
  `!f. MEM f C.ctx_functions ==>
    o2_ptr_ok P (remove_unused_function_with remove_unused_must_preserve_op f) /\
    o2_ptr_ok P (reachable_fn (remove_unused_function_with remove_unused_must_preserve_op f)) /\
    pre_fmp_syntax_ok (remove_unused_function_with remove_unused_must_preserve_op f) /\
    (remove_unused_function_with remove_unused_must_preserve_op f).fn_eom = NONE /\
    (remove_unused_function_with remove_unused_must_preserve_op f).fn_fmp_signature = NONE /\
    (!i. MEM i (fn_insts (remove_unused_function_with remove_unused_must_preserve_op f)) ==>
      MEM i (fn_insts (remove_unused_function_with remove_unused_keep_alloca_op f)))` by (
    gen_tac >> strip_tac >>
    qabbrev_tac `g = remove_unused_function_with remove_unused_keep_alloca_op f` >>
    qabbrev_tac `h = remove_unused_function_with remove_unused_must_preserve_op f` >>
    `MEM g Ck.ctx_functions` by
      (simp[Abbr`g`,remove_unused_context_with_def,MEM_MAP] >> qexists_tac `f` >> simp[]) >>
    `o2_ptr_ok P g /\ o2_ptr_ok P (reachable_fn g) /\ pre_fmp_syntax_ok g /\
      g.fn_eom = NONE /\ g.fn_fmp_signature = NONE /\ wf_ssa g` by
      (fs[fmp_free_ctx_def,EVERY_MEM] >> metis_tac[]) >>
    `fn_reachable h = fn_reachable g /\ fn_labels h = fn_labels g /\
      fn_cfg_edge h = fn_cfg_edge g` by
      simp[Abbr`g`,Abbr`h`,o2RemoveUnusedKeepOrderTheory.ru_function_reachable,
        o2RemoveUnusedKeepOrderTheory.ru_function_labels,o2RemoveUnusedKeepOrderTheory.ru_function_cfg] >>
    `unused_alloca_drop g h` by metis_tac[markerTheory.Abbrev_def] >>
    drule_all ru_drop_pair_code >> strip_tac >>
    fs[Abbr`g`,Abbr`h`]) >>
  qpat_assum `C' = _` (fn th => assume_tac (AP_TERM (Term `(\c. c.ctx_functions)`) th)) >>
  qpat_assum `Ck = _` (fn th => assume_tac (AP_TERM (Term `(\c. c.ctx_functions)`) th)) >>
  qpat_x_assum `C' = _` kall_tac >> qpat_x_assum `Ck = _` kall_tac >>
  fs[remove_unused_context_with_def] >>
  rpt conj_tac
  >- metis_tac[]
  >- (fs[fixed_region_reserved_def] >> metis_tac[])
  >- fs[EVERY_MAP,EVERY_MEM]
  >- (simp[fmp_free_ctx_def,EVERY_MAP,EVERY_MEM,MEM_MAP] >> metis_tac[])
  >- (simp[ctx_has_dalloca_def,EXISTS_MAP,EXISTS_MEM,MEM_MAP] >> metis_tac[])
  >- (qexists_tac `P` >> fs[EVERY_MAP,EVERY_MEM])
  >- (rpt gen_tac >> Cases_on `lookup_function name C.ctx_functions` >>
      fs[] >> rpt strip_tac >>
      `MEM x C.ctx_functions` by metis_tac[venomInstTheory.lookup_function_MEM] >>
      metis_tac[removeUnusedCorrectnessProofsTheory.ru_function_entry_label])
  >> rpt gen_tac >> Cases_on `lookup_function name C.ctx_functions` >> fs[]
QED

(* 2a. The ghosts through a block's PHIs.  Owner: drop half; model
   ru_phi_ghosts (o2RunRemoveUnusedKeepGas), stated for the keep ghosts. *)
Triviality ru_drop_lookup_filter:
  unused_alloca_drop fn fn' ==>
  lookup_block l fn'.fn_blocks =
    OPTION_MAP (\bb. bb with bb_instructions :=
      FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions)
      (lookup_block l fn.fn_blocks) /\
  (!bb i. MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\
          ~MEM i (fn_insts fn') ==> i.inst_opcode = ALLOCA)
Proof
  strip_tac >>
  qpat_x_assum `unused_alloca_drop _ _`
    (strip_assume_tac o REWRITE_RULE [unused_alloca_drop_def]) >>
  `!ins. MEM ins (fn_insts fn') <=> MEM ins (fn_insts fn) /\ ~Q ins` by
    (gvs[fn_insts_def,fn_insts_blocks_MEM,MEM_MAP,MEM_FILTER,PULL_EXISTS] >>
     metis_tac[]) >>
  conj_tac >- (
    `lookup_block l fn'.fn_blocks = OPTION_MAP
       (\bb. bb with bb_instructions := FILTER (\i. ~Q i) bb.bb_instructions)
       (lookup_block l fn.fn_blocks)` by
      (qpat_assum `fn' = _` (fn th => ONCE_REWRITE_TAC [th]) >>
       simp[passSimulationPropsTheory.lookup_block_map]) >>
    qpat_x_assum `fn' = _` kall_tac >>
    Cases_on `lookup_block l fn.fn_blocks` >- gvs[] >>
    gvs[] >>
    `MEM x fn.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
    simp[basic_block_component_equality,rich_listTheory.FILTER_EQ] >>
    metis_tac[MEM_fn_insts]) >>
  metis_tac[MEM_fn_insts]
QED

Triviality ru_drop_phi_operands:
  drop_ghosts lo fl sites target HP H PG G tn PG' G' tn' /\
  (!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars target)) ==>
  phi_prov prev G' i = drop_site_reloc sites (phi_prov prev H i) (phi_prov prev G i) /\
  phi_taint prev tn' i = phi_taint prev tn i
Proof
  strip_tac >> Cases_on `prev` >> simp[phi_prov_def,phi_taint_def,drop_site_reloc_def] >>
  Cases_on `resolve_phi x i.inst_operands` >> simp[drop_site_reloc_def] >>
  Cases_on `x'` >> simp[op_prov_def,op_taint_def,drop_site_reloc_def] >>
  fs[drop_ghosts_def,FLOOKUP_DRESTRICT] >>
  `MEM s (fn_ir_vars target)` by metis_tac[venomExecProofsTheory.resolve_phi_MEM_el] >>
  gvs[drop_site_reloc_def]
QED

Triviality ru_drop_phi_list:
  !xs. drop_ghosts lo fl sites target HP H PG G tn PG' G' tn' /\
  (!i j. i < j /\ j < LENGTH xs /\ (EL j xs).inst_opcode = PHI ==>
         (EL i xs).inst_opcode = PHI) /\
  (!i. MEM i xs /\ i.inst_opcode = PHI ==> MEM i (fn_insts target)) ==>
  drop_ghosts lo fl sites target HP (phis_prov prev H xs) PG (phis_prov prev G xs)
    (tn with t_var := phis_taint prev tn xs) PG'
    (phis_prov prev G' (FILTER (\i. MEM i (fn_insts target)) xs))
    (tn' with t_var := phis_taint prev tn' (FILTER (\i. MEM i (fn_insts target)) xs))
Proof
  Induct >- simp[phis_prov_def,phis_taint_def,taint_component_equality] >>
  rpt gen_tac >> strip_tac >> Cases_on `h.inst_opcode = PHI`
  >- (`MEM h (fn_insts target)` by metis_tac[MEM] >>
      `!v. MEM v h.inst_outputs \/ MEM (Var v) h.inst_operands ==>
           MEM v (fn_ir_vars target)` by
        (simp[irSupplyTheory.fn_ir_vars_member,inst_uses_def,MEM_operand_vars_eq_Var] >>
         metis_tac[fn_insts_mem_block]) >>
      `phi_prov prev G' h = drop_site_reloc sites (phi_prov prev H h) (phi_prov prev G h) /\
       phi_taint prev tn' h = phi_taint prev tn h` by
        (irule ru_drop_phi_operands >> metis_tac[]) >>
      `drop_ghosts lo fl sites target HP (phis_prov prev H xs) PG (phis_prov prev G xs)
        (tn with t_var := phis_taint prev tn xs) PG'
        (phis_prov prev G' (FILTER (\i. MEM i (fn_insts target)) xs))
        (tn' with t_var := phis_taint prev tn' (FILTER (\i. MEM i (fn_insts target)) xs))` by
        (first_x_assum irule >> rpt conj_tac >> simp[]
         >- (rpt strip_tac >> qpat_assum `!i j. _` (qspecl_then [`SUC i`,`SUC j`] mp_tac) >>
             simp[rich_listTheory.EL_CONS]) >> metis_tac[MEM]) >>
      pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [drop_ghosts_def]) >>
      simp[phis_prov_def,phis_taint_def,drop_ghosts_def] >>
      simp[o1FrameLockstepTheory.FLOOKUP_set_prov,o2Keep2StepTheory.FLOOKUP_set_var_taint] >>
      conj_tac >- (gen_tac >> Cases_on `MEM v h.inst_outputs` >>
                   Cases_on `h.inst_outputs = [v]` >> gvs[drop_site_reloc_def]) >>
      simp[FLOOKUP_EXT,FUN_EQ_THM,FLOOKUP_DRESTRICT,
           o2Keep2StepTheory.FLOOKUP_set_var_taint] >>
      conj_tac >- (gen_tac >> Cases_on `MEM x h.inst_outputs` >> gvs[FLOOKUP_DRESTRICT]) >>
      asm_rewrite_tac[]) >>
  `EVERY (\i. i.inst_opcode <> PHI) (FILTER (\i. MEM i (fn_insts target)) xs)` by
    (simp[EVERY_FILTER,EVERY_EL] >> rpt strip_tac >>
     qpat_assum `!i j. _` (qspecl_then [`0`,`SUC n`] mp_tac) >> simp[rich_listTheory.EL_CONS]) >>
  Cases_on `MEM h (fn_insts target)` >>
  simp[phis_prov_def,phis_taint_def,taint_component_equality,
       o1ContractSimplifyCfgSrcFrameTheory.scfg_phis_prov_no_phi,
       o1ContractSimplifyCfgSrcFrameTheory.scfg_phis_taint_no_phi]
QED

Theorem ru_drop_phi_ghosts:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ unused_alloca_drop fn fn' /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
  drop_ghosts lo fl sites fn' HP H PG G tn PG' G' tn' ==>
  drop_ghosts lo fl sites fn' HP (entry_prov fn s H)
    PG (entry_prov fn s G) (entry_taint_vars fn s tn)
    PG' (entry_prov fn' t G') (entry_taint_vars fn' t tn')
Proof
  strip_tac >> drule ru_drop_lookup_filter >>
  disch_then (qspec_then `s.vs_current_bb` strip_assume_tac) >>
  simp[entry_prov_def,entry_taint_vars_def] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> gvs[] >>
  irule ru_drop_phi_list >> simp[] >>
  `MEM x fn.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `bb_well_formed x` by fs[wf_function_def,EVERY_MEM] >>
  conj_tac >- (rpt strip_tac >> CCONTR_TAC >> res_tac >> gvs[]) >>
  fs[bb_well_formed_def]
QED

(* 2b. The states through a jump and the next block's PHIs.  Owner: drop
   half; models ld_env_eval_phis and ld_joint_branch_entry, the latter over
   ld_joint_boundary. *)
Triviality ru_drop_phi_prefix:
  !xs. (!i j. i < j /\ j < LENGTH xs /\ (EL j xs).inst_opcode = PHI ==>
             (EL i xs).inst_opcode = PHI) /\
       (!i. MEM i xs /\ i.inst_opcode = PHI ==> P i) ==>
    phi_prefix_length (FILTER P xs) = phi_prefix_length xs /\
    TAKE (phi_prefix_length xs) (FILTER P xs) = TAKE (phi_prefix_length xs) xs /\
    FILTER P (TAKE (phi_prefix_length xs) xs) = TAKE (phi_prefix_length xs) xs
Proof
  Induct >- simp[phi_prefix_length_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `h.inst_opcode = PHI`
  >- (`P h` by metis_tac[MEM] >>
      qpat_x_assum `(_ /\ _) ==> _` mp_tac >> impl_tac
      >- (conj_tac >- (rpt strip_tac >> qpat_assum `!i j. _`
           (qspecl_then [`SUC i`,`SUC j`] mp_tac) >> simp[rich_listTheory.EL_CONS]) >>
          metis_tac[MEM]) >> simp[phi_prefix_length_def]) >>
  `EVERY (\i. i.inst_opcode <> PHI) (FILTER P xs)` by
    (simp[EVERY_FILTER,EVERY_EL] >> rpt strip_tac >>
     qpat_assum `!i j. _` (qspecl_then [`0`,`SUC n`] mp_tac) >> simp[rich_listTheory.EL_CONS]) >>
  Cases_on `P h` >> simp[phi_prefix_length_def,venomExecProofsTheory.no_phis_phi_prefix_length_zero]
QED

Triviality ru_drop_enter_fields:
  enters_block fn s s1 ==>
  s1 = s with <|vs_vars := s1.vs_vars; vs_inst_idx := s1.vs_inst_idx|>
Proof
  simp[enters_block_def] >> strip_tac >> gvs[] >>
  drule venomExecProofsTheory.eval_phis_only_updates_vs_vars >>
  disch_then (fn th => once_rewrite_tac[th]) >> simp[]
QED

Triviality ru_drop_enter_block:
  wf_function fn /\ unused_alloca_drop fn fn' /\
  ld_env_agree sites fn' H tn s t /\ s.vs_labels = t.vs_labels /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
  enters_block fn s s1 /\ active_inst fn next s1 ==>
  ?t1. enters_block fn' t t1 /\ drop_control fn fn' s1 t1 /\
       ld_env_agree sites fn' (entry_prov fn s H) (entry_taint_vars fn s tn) s1 t1
Proof
  strip_tac >> drule ru_drop_lookup_filter >>
  disch_then (qspec_then `s.vs_current_bb` strip_assume_tac) >>
  qpat_x_assum `enters_block fn s s1` (strip_assume_tac o REWRITE_RULE [enters_block_def]) >>
  `MEM bb fn.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `bb_well_formed bb` by fs[wf_function_def,EVERY_MEM] >>
  `!i. MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==> MEM i (fn_insts fn')` by
    (rpt strip_tac >> CCONTR_TAC >> res_tac >> gvs[]) >>
  qabbrev_tac `ys = FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions` >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME (bb with bb_instructions := ys)` by
    (qpat_assum `s.vs_current_bb = t.vs_current_bb` (fn th => once_rewrite_tac[GSYM th]) >>
     simp[Abbr `ys`]) >>
  `phi_prefix_length ys = phi_prefix_length bb.bb_instructions /\
   TAKE (phi_prefix_length bb.bb_instructions) ys =
     TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions /\
   FILTER (\i. MEM i (fn_insts fn')) (TAKE (phi_prefix_length bb.bb_instructions)
         bb.bb_instructions) = TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions` by
    (simp[Abbr `ys`] >> irule ru_drop_phi_prefix >> fs[bb_well_formed_def] >>
     first_assum ACCEPT_TAC) >>
  `!k. k < phi_prefix_length bb.bb_instructions ==> EL k ys = EL k bb.bb_instructions` by
    (rpt strip_tac >> qpat_assum `TAKE _ ys = _` (mp_tac o Q.AP_TERM `EL k`) >>
     simp[rich_listTheory.EL_TAKE]) >>
  `eval_phis s ys = OK s_phi` by
    (`eval_phis s ys = eval_phis s bb.bb_instructions` by
       (irule venomExecProofsTheory.eval_phis_same_phi_prefix >> metis_tac[]) >> simp[]) >>
  `phis_prov s.vs_prev_bb H ys = phis_prov s.vs_prev_bb H bb.bb_instructions /\
   phis_taint s.vs_prev_bb tn ys = phis_taint s.vs_prev_bb tn bb.bb_instructions` by
    (once_rewrite_tac[ptrPhiUpdateTheory.phis_prov_prefix,ptrPhiUpdateTheory.phis_taint_prefix] >> simp[]) >>
  `EVERY (\i. MEM i (fn_insts fn')) ys` by simp[Abbr `ys`,EVERY_FILTER,EVERY_MEM] >>
  drule_all o1LowerDloadPhiTheory.ld_env_eval_phis >> strip_tac >>
  rename1 `eval_phis t ys = OK tp` >>
  qexists_tac `tp with vs_inst_idx := phi_prefix_length ys` >>
  `s_phi = s with vs_vars := s_phi.vs_vars /\ tp = t with vs_vars := tp.vs_vars` by
    metis_tac[venomExecProofsTheory.eval_phis_only_updates_vs_vars] >>
  conj_tac >- (simp[enters_block_def] >> qexistsl_tac [`bb with bb_instructions := ys`,`tp`] >>
               simp[Abbr `ys`]) >>
  conj_tac
  >- (simp[drop_control_def] >>
      qpat_assum `s_phi = _` (fn th => once_rewrite_tac[th]) >>
      qpat_assum `tp = _` (fn th => once_rewrite_tac[th]) >>
      simp[] >> qexists_tac `bb` >>
      simp[Abbr `ys`,venomExecProofsTheory.phi_prefix_length_le,listTheory.LENGTH_TAKE_EQ] >>
      metis_tac[venomExecProofsTheory.phi_prefix_length_lt_wf]) >>
  gvs[entry_prov_def,entry_taint_vars_def,ld_env_agree_def]
QED

Theorem ru_drop_branch_entry:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s fn' t n a U B HP H sites ts fuel s' t' s1 next.
    ^guarded_source /\ is_terminator i.inst_opcode /\
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\ active_inst fn' i t /\
    drop_boundary vs Ck C' lo D stk PG G tn fn i s t n a U B HP H sites ts /\
    step_inst fuel Ck i s = OK s' /\ step_inst fuel C' i t = OK t' /\
    s'.vs_current_bb = t'.vs_current_bb /\ s'.vs_prev_bb = t'.vs_prev_bb /\
    ~s'.vs_halted /\ enters_block fn s' s1 /\ active_inst fn next s1 ==>
    ?t1. enters_block fn' t' t1 /\
      drop_boundary vs Ck C' lo D stk PG (entry_prov fn s' G)
        (entry_taint_vars fn s' tn) fn next s1 t1
        n a U B HP (entry_prov fn s' H) sites ts
Proof
  strip_tac >>
  `o1_ctx_shape_at ShapeO2 Ck` by metis_tac[ru_drop_statics] >>
  rpt gen_tac >> strip_tac >>
  `MEM i.inst_opcode [JMP; JNZ; DJMP]` by
    metis_tac[o1LowerDloadRunnerBoundaryTheory.ld_terminator_ok_branch] >>
  qhdtm_assum `drop_boundary`
    (strip_assume_tac o REWRITE_RULE [drop_boundary_def]) >>
  `target = fn'` by metis_tac[optionTheory.SOME_11] >> pop_assum SUBST_ALL_TAC >>
  `frame_reachable F vs Ck stk PG G tn fn i s` by metis_tac[occ_frame_reachable_projection] >>
  `active_inst fn i s` by
    metis_tac[o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  `MEM fn Ck.ctx_functions` by metis_tac[frame_reachable_functions_member] >>
  `wf_function fn` by fs[o1_ctx_shape_at_def,EVERY_MEM,o1_fn_shape_at_def] >>
  `occ_frame_reachable vs Ck stk PG (entry_prov fn s' G)
     (entry_taint_vars fn s' tn) fn next s1 n a U B HP (entry_prov fn s' H)` by
    (irule occ_frame_reachable_block >> metis_tac[]) >>
  `occurrence_annotation_ok (dyn_floor Ck vs) n a U B HP (entry_prov fn s' H)
     stk PG (entry_prov fn s' G) s1` by
    (irule occurrence_annotation_block >> metis_tac[]) >>
  qhdtm_assum `ld_joint_core`
    (strip_assume_tac o REWRITE_RULE [ld_joint_core_def]) >>
  `ld_env_agree sites fn' H tn s' t'` by
    (irule o1LowerDloadPhiEntryTheory.ld_env_branch_transport >> metis_tac[]) >>
  `s' = s with <|vs_current_bb := s'.vs_current_bb; vs_prev_bb := s'.vs_prev_bb;
                vs_inst_idx := s'.vs_inst_idx|> /\
   t' = t with <|vs_current_bb := t'.vs_current_bb; vs_prev_bb := t'.vs_prev_bb;
                vs_inst_idx := t'.vs_inst_idx|>` by
    metis_tac[o1LowerDloadPhiEntryTheory.ld_branch_noncontrol] >>
  `s'.vs_labels = t'.vs_labels` by
    (qpat_assum `s' = _` (fn th => once_rewrite_tac[th]) >>
     qpat_assum `t' = _` (fn th => once_rewrite_tac[th]) >> fs[ld_joint_local_fields_def]) >>
  drule_all ru_drop_enter_block >> strip_tac >>
  qpat_x_assum `Ck = _` SUBST_ALL_TAC >>
  qexists_tac `t1` >> simp[] >>
  `s1 = s' with <|vs_vars := s1.vs_vars; vs_inst_idx := s1.vs_inst_idx|> /\
   t1 = t' with <|vs_vars := t1.vs_vars; vs_inst_idx := t1.vs_inst_idx|>` by
     metis_tac[ru_drop_enter_fields] >>
  `drop_frame sites lo a fn fn' HP s1 t1` by
     (simp[drop_frame_def] >>
          qpat_assum `s1 = _` (fn th => once_rewrite_tac[th]) >>
          qpat_assum `t1 = _` (fn th => once_rewrite_tac[th]) >>
          qpat_assum `s' = _` (fn th => once_rewrite_tac[th]) >>
          qpat_assum `t' = _` (fn th => once_rewrite_tac[th]) >>
          fs[drop_frame_def,ld_params_agree_def,ld_joint_allocas_def] >>
          rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `ld_joint_core (dyn_floor (remove_unused_context_with remove_unused_keep_alloca_op C) vs)
     lo D (a::MAP (\u. u.of_owner) U) B (entry_prov fn s' H) (entry_prov fn s' G)
     sites fn' (entry_taint_vars fn s' tn) s1 t1` by
     (simp[ld_joint_core_def] >>
      conj_tac >- fs[occurrence_annotation_ok_def] >>
      qpat_assum `s1 = _` (fn th => once_rewrite_tac[th]) >>
      qpat_assum `t1 = _` (fn th => once_rewrite_tac[th]) >>
      qpat_assum `s' = _` (fn th => once_rewrite_tac[th]) >>
      qpat_assum `t' = _` (fn th => once_rewrite_tac[th]) >>
      simp[ld_joint_local_fields_def,o1LowerDloadSharedTheory.ld_shared_agree_def,entry_taint_vars_def] >>
      Cases_on `lookup_block t'.vs_current_bb fn.fn_blocks` >>
      fs[ld_joint_local_fields_def,o1LowerDloadSharedTheory.ld_shared_agree_def] >>
      rpt conj_tac >>
      qpat_assum `s.vs_call_ctx = t.vs_call_ctx` (fn th => once_rewrite_tac[GSYM th]) >>
      first_assum ACCEPT_TAC) >>
  simp[drop_boundary_def] >>
  qpat_assum `t1 = _` (fn th => once_rewrite_tac[th]) >>
  qpat_assum `t' = _` (fn th => once_rewrite_tac[th]) >>
  Cases_on `ts` >> fs[sortingTheory.SORTED_DEF]
QED

(* 2c. One deleted ALLOCA.  Owner: drop half; cites drop_alloca_skip_next,
   and decode_stop_head_opcode for no decode stop at an ALLOCA. *)
Triviality ru_drop_saved_bound:
  !U stk ts. drop_saved C' sites lo U stk ts /\
    EVERY (\f. f.cf_state.vs_alloca_next <= limit) stk /\
    MEM owner (MAP (\u. u.of_owner) U) /\ FLOOKUP sites (owner,aid) = SOME (b,c,z) ==>
    b + z <= limit
Proof
  Induct >> simp[drop_saved_def] >> rpt strip_tac >> gvs[] >>
  fs[drop_frame_def] >> res_tac >> decide_tac
QED

Triviality ru_drop_alloca_ghosts:
  drop_ghosts lo fl sites target HP H PG G tn PG' G' tn' /\
  i.inst_opcode = ALLOCA /\ i.inst_outputs = [out] /\ i.inst_operands = [Lit amount] /\
  ~MEM out (fn_ir_vars target) /\
  (!k. k IN new_site_bytes s u ==> lo <= k /\ k < fl) /\
  (!id b c z k. FLOOKUP sites id = SOME (b,c,z) /\ k < z ==>
                 b+k NOTIN new_site_bytes s u) ==>
  drop_ghosts lo fl sites target HP (occurrence_step a HP H i u) PG
    (step_prov PG G i u) (step_taint i s u tn) PG' G' tn'
Proof
  strip_tac >> simp[drop_ghosts_def,occurrence_step_def,step_prov_def,step_taint_def,
                    o1FrameLockstepTheory.FLOOKUP_set_prov,
                    frameRelocationMemoryTheory.allocation_mem_taint,
                    out_taint_def,eval_operand_def,store_taint_def,adopt_reset_def,imm_taint_def] >>
  fs[drop_ghosts_def] >> rpt conj_tac
  >- (gen_tac >> Cases_on `MEM v (fn_ir_vars target)` >> Cases_on `v = out` >> gvs[])
  >- (simp[FLOOKUP_EXT,FUN_EQ_THM,FLOOKUP_DRESTRICT,o2Keep2StepTheory.FLOOKUP_set_var_taint] >>
      gen_tac >> Cases_on `x = out` >> gvs[]) >>
  rpt strip_tac
  >- (`i' NOTIN new_site_bytes s u` by (strip_tac >> res_tac >> decide_tac) >> fs[])
  >- (`i' NOTIN new_site_bytes s u` by (strip_tac >> res_tac >> decide_tac) >> fs[]) >>
  `b+k NOTIN new_site_bytes s u` by metis_tac[] >>
  qpat_x_assum `!id b c z k. _ ==> (c+k IN tn'.t_mem <=> _)`
    (qspecl_then [`id`,`b`,`c`,`z`,`k`] mp_tac) >> simp[]
QED

Theorem ru_drop_alloca_skip:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s stk' PG' G' tn' fn' t.
    frame_reachable_while F ^not_stopped vs Ck stk PG G tn fn i s /\ active_inst fn i s /\
    drop_aligned vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' t /\
    ~^source_after /\ ~MEM i (fn_insts fn') ==>
    ?G1 tn1 i1 s1.
      frame_reachable_while F ^not_stopped vs Ck stk PG G1 tn1 fn i1 s1 /\
      active_inst fn i1 s1 /\
      s1.vs_current_bb = s.vs_current_bb /\ s1.vs_inst_idx = SUC s.vs_inst_idx /\
      drop_aligned vs Ck C' lo D stk PG G1 tn1 fn i1 s1 stk' PG' G' tn' fn' t /\
      ~^(after_copy ``fn:ir_function`` ``s1:venom_state``)
Proof
  strip_tac >>
  `o1_ctx_shape_at ShapeO2 Ck /\ EVERY (\fn. wf_ssa fn) Ck.ctx_functions` by
    metis_tac[ru_drop_statics] >>
  qpat_x_assum `Ck = _` kall_tac >>
  rpt gen_tac >> strip_tac >>
  `frame_reachable F vs Ck stk PG G tn fn i s` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  `MEM fn Ck.ctx_functions` by metis_tac[frame_reachable_functions_member] >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn` by
    fs[o1_ctx_shape_at_def,EVERY_MEM,o1_fn_shape_at_def] >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  qhdtm_assum `drop_aligned` (strip_assume_tac o REWRITE_RULE [drop_aligned_def]) >>
  `unused_alloca_drop fn fn'` by (gvs[drop_boundary_def]) >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME i` by
    (irule lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> fs[wf_function_def]) >>
  `MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions` by
    (fs[get_instruction_def,AllCaseEqs()] >> metis_tac[venomExecProofsTheory.lookup_block_MEM,MEM_EL]) >>
  drule ru_drop_lookup_filter >> disch_then (qspec_then `s.vs_current_bb` strip_assume_tac) >>
  `i.inst_opcode = ALLOCA` by metis_tac[] >>
  `inst_wf i` by (fs[fn_inst_wf_def] >> metis_tac[]) >>
  `?amount out. i.inst_operands = [Lit amount] /\ i.inst_outputs = [out]` by
    (fs[inst_wf_def] >> Cases_on `i.inst_outputs` >> gvs[LENGTH_EQ_NUM_compute]) >>
  `~MEM out (fn_ir_vars fn')` by (irule drop_output_absent >> qexistsl_tac [`bb`,`fn`,`i`] >> simp[]) >>
  `~decode_stop G tn fn s` by
    (strip_tac >> drule_all decodeStopReachTheory.decode_stop_head_opcode >>
     simp[decodeAbortDefsTheory.pure_decode_opcode_def,decodeAbortDefsTheory.operand_only_opcode_def]) >>
  `?u. step_inst 0 Ck i s = OK u` by
    (simp[step_inst_non_invoke,step_inst_base_opcode_eqs,exec_alloca_def] >>
     Cases_on `FLOOKUP s.vs_allocas i.inst_id` >> simp[] >> PairCases_on `x` >> simp[]) >>
  `exec_alloca i s amount = OK u` by
    metis_tac[o1LowerDloadPairedAllocationTheory.lower_dload_step_alloca] >>
  `u.vs_current_bb = s.vs_current_bb /\ u.vs_initial_fmp = s.vs_initial_fmp` by
    gvs[exec_alloca_def,AllCaseEqs(),update_var_def] >>
  `?i1. active_inst fn i1 (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    metis_tac[o1LowerDloadReadinessTheory.ld_alloca_successor_active] >>
  qabbrev_tac `s1 = u with vs_inst_idx := SUC s.vs_inst_idx` >>
  `frame_reachable_while F ^not_stopped vs Ck stk PG (step_prov PG G i u)
      (step_taint i s u tn) fn i1 s1` by
    (simp[Abbr `s1`] >> irule (SIMP_RULE (srw_ss()) [] (Q.SPEC `F` frame_reachable_while_next)) >> simp[is_terminator_def] >>
     metis_tac[]) >>
  `EVERY wf_function Ck.ctx_functions` by fs[o1_ctx_shape_at_def,EVERY_MEM,o1_fn_shape_at_def] >>
  `raw_reachable vs Ck fn i1 s1` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted,frameRawProjectionTheory.frame_reachable_raw] >>
  `raw_mem_ok Ck fn i1 s1` by
    fs[src_inv_of_def,mem_inv_raw_reachable] >>
  `u.vs_alloca_next < dimword (:256)` by fs[raw_mem_ok_def,Abbr `s1`] >>
  `drop_boundary vs Ck C' lo D stk PG (step_prov PG G i u) (step_taint i s u tn)
     fn i1 s1 t n a U (occurrence_sites_step a B i u) HP (occurrence_step a HP H i u) sites
     (MAP (\f. f.cf_state) stk')` by
    (simp[Abbr `s1`] >> irule drop_alloca_skip_next >> metis_tac[]) >>
  qexistsl_tac [`step_prov PG G i u`,`step_taint i s u tn`,`i1`,`s1`] >> simp[Abbr `s1`] >>
  conj_tac
  >- (simp[drop_aligned_def] >> qexistsl_tac [`n`,`a`,`U`,`occurrence_sites_step a B i u`,
          `HP`,`occurrence_step a HP H i u`,`sites`] >> gvs[] >>
      irule ru_drop_alloca_ghosts >> simp[] >>
      conj_tac
      >- (gen_tac >> disch_tac >>
          Cases_on `FLOOKUP s.vs_allocas i.inst_id`
          >- (drule_all frameRelocationMemoryTheory.exec_alloca_fresh_fields >> strip_tac >>
              `i.inst_id NOTIN FDOM s.vs_allocas` by fs[FLOOKUP_DEF] >>
              drule_all frameRelocationMemoryTheory.new_site_bytes_fresh >> simp[] >> strip_tac >>
              `lo <= s.vs_alloca_next` by fs[drop_boundary_def,drop_frame_def] >>
              `FLOOKUP u.vs_allocas i.inst_id = SOME (s.vs_alloca_next,w2n amount)` by
                simp[FLOOKUP_UPDATE] >>
              Cases_on `ctx_has_dalloca Ck`
              >- (`allocas_below_fmp (u with vs_inst_idx := SUC s.vs_inst_idx)` by (fs[ptr_discipline_of_def] >> res_tac) >>
                  `(u with vs_inst_idx := SUC s.vs_inst_idx).vs_initial_fmp = vs.vs_initial_fmp` by metis_tac[ctxLookupAgreeTheory.raw_reachable_initial_fmp] >>
                  `s.vs_alloca_next + w2n amount <= w2n vs.vs_initial_fmp` by
                    (qpat_x_assum `allocas_below_fmp _` mp_tac >>
                     simp[allocas_below_fmp_def] >> strip_tac >>
                     first_x_assum (qspecl_then [`i.inst_id`,`s.vs_alloca_next`,`w2n amount`] mp_tac) >>
                     fs[FLOOKUP_UPDATE]) >>
                  gvs[dyn_floor_def] >> decide_tac) >>
              gvs[dyn_floor_def,exec_alloca_def,AllCaseEqs(),update_var_def] >> decide_tac) >>
          drule_all frameRelocationMemoryTheory.exec_alloca_cached_fields >> strip_tac >>
          fs[frameRelocationMemoryTheory.new_site_bytes_unchanged]) >>
      rpt strip_tac >>
      `b + z <= s.vs_alloca_next` by
        (fs[drop_boundary_def,ld_joint_core_def,ld_joint_geometry_def] >>
         `id IN FDOM sites` by fs[FLOOKUP_DEF] >>
         PairCases_on `id` >> gvs[] >>
         Cases_on `id0 = a`
         >- (gvs[drop_frame_def] >>
             qpat_x_assum `!aid b c z. FLOOKUP sites (_,aid) = SOME (b,c,z) ==> b+z <= s.vs_alloca_next /\ _`
               (qspecl_then [`id1`,`b`,`c`,`z`] mp_tac) >> simp[]) >>
         `MEM id0 (MAP (\ofr:occurrence_frame. ofr.of_owner) U)` by
           (qpat_assum `!id. id IN FDOM sites ==> _`
              (fn th => qpat_assum `(id0,id1) IN FDOM sites` (mp_tac o MATCH_MP th)) >>
            PURE_REWRITE_TAC [pairTheory.FST] >>
            disch_then DISJ_CASES_TAC >> gvs[]) >>
         irule ru_drop_saved_bound >>
         qexistsl_tac [`C'`,`U`,`id1`,`c`,`lo`,`id0`,`sites`,`stk`,`MAP (\f. f.cf_state) stk'`] >>
         gvs[] >>
         qpat_assum `occ_frame_reachable _ _ _ _ _ _ _ _ s _ _ _ _ _ _`
           (mp_tac o MATCH_MP o1LowerDloadStackFrontierTheory.ld_occ_saved_frontiers) >> fs[]) >>
      Cases_on `FLOOKUP s.vs_allocas i.inst_id`
      >- (drule_all frameRelocationMemoryTheory.exec_alloca_fresh_fields >> strip_tac >>
          `i.inst_id NOTIN FDOM s.vs_allocas` by fs[FLOOKUP_DEF] >>
          drule_all frameRelocationMemoryTheory.new_site_bytes_fresh >> strip_tac >> fs[] >> decide_tac) >>
      drule_all frameRelocationMemoryTheory.exec_alloca_cached_fields >> strip_tac >>
      `new_site_bytes s u = {}` by metis_tac[frameRelocationMemoryTheory.new_site_bytes_unchanged] >> fs[]) >>
  rpt gen_tac >> CCONTR_TAC >> gvs[] >>
  `b <= s.vs_inst_idx /\ s.vs_inst_idx <= e` by decide_tac >>
  drule_all revert_forward_pair_interval_opcode >> simp[]
QED

(* 2d. The walk over deleted ALLOCAs to the target's instruction, by
   induction on what is left of the block.  Owner: drop half. *)
Theorem ru_drop_alloca_walk:
  ^drop_input /\ ^lo_facts ==>
  !m stk PG G tn fn i s stk' PG' G' tn' fn' j t bb.
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    LENGTH bb.bb_instructions - s.vs_inst_idx = m /\
    frame_reachable_while F ^not_stopped vs Ck stk PG G tn fn i s /\ active_inst fn i s /\
    drop_aligned vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' t /\
    ~^source_after /\ active_inst fn' j t ==>
    ?G1 tn1 s1.
      frame_reachable_while F ^not_stopped vs Ck stk PG G1 tn1 fn j s1 /\
      active_inst fn j s1 /\
      drop_aligned vs Ck C' lo D stk PG G1 tn1 fn j s1 stk' PG' G' tn' fn' t /\
      ~^(after_copy ``fn:ir_function`` ``s1:venom_state``)
Proof
  strip_tac >> completeInduct_on `m` >> rpt gen_tac >> strip_tac >>
  Cases_on `MEM i (fn_insts fn')`
  >- (`o1_ctx_shape_at ShapeO2 Ck /\ o1_ctx_shape_at ShapeO2 C'` by
        metis_tac[ru_drop_statics] >>
      `frame_reachable F vs Ck stk PG G tn fn i s` by
        metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
      `MEM fn Ck.ctx_functions` by metis_tac[frame_reachable_functions_member] >>
      qpat_assum `drop_aligned _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [drop_aligned_def]) >>
      `MEM fn' C'.ctx_functions` by metis_tac[venomInstTheory.lookup_function_MEM] >>
      `wf_function fn /\ wf_function fn'` by fs[o1_ctx_shape_at_def,EVERY_MEM,o1_fn_shape_at_def] >>
      `?b. lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\ get_instruction b s.vs_inst_idx = SOME i` by
        (irule lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> fs[wf_function_def]) >>
      `?b. lookup_block t.vs_current_bb fn'.fn_blocks = SOME b /\ get_instruction b t.vs_inst_idx = SOME j` by
        (irule lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> fs[wf_function_def]) >>
      `drop_control fn fn' s t` by gvs[drop_boundary_def,drop_frame_def] >>
      `i = j` by
        (gvs[drop_control_def,get_instruction_def,AllCaseEqs()] >>
         mp_tac (Q.ISPECL [`b.bb_instructions`,`\k:instruction. MEM k (fn_insts fn')`,`s.vs_inst_idx`] filter_take_el) >> simp[]) >>
      qexistsl_tac [`G`,`tn`,`s`] >> gvs[]) >>
  mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
    `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_alloca_skip) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then
    [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,`stk'`,`PG'`,`G'`,`tn'`,`fn'`,`t`] mp_tac) >> simp[] >>
  impl_tac >- fs[] >> strip_tac >>
  rename1 `s_next.vs_inst_idx = SUC s.vs_inst_idx` >>
  rename1 `active_inst fn next s_next` >>
  rename1 `drop_aligned _ _ _ _ _ stk PG Gnext tnnext fn next s_next stk' PG' G' tn' fn' t` >>
  first_x_assum (qspec_then `LENGTH bb.bb_instructions - s_next.vs_inst_idx` mp_tac) >>
  impl_tac >- (gvs[drop_aligned_def,drop_boundary_def,drop_frame_def,drop_control_def] >> decide_tac) >>
  disch_then (qspecl_then [`stk`,`PG`,`Gnext`,`tnnext`,`fn`,`next`,`s_next`,`stk'`,`PG'`,`G'`,`tn'`,`fn'`,`j`,`t`,`bb`] mp_tac) >> fs[] >>
  impl_tac >- (rpt gen_tac >>
    qpat_x_assum `!bb b e. lookup_block s_next.vs_current_bb fn.fn_blocks = SOME bb ==> _`
      (qspecl_then [`bb`,`b`,`e`] mp_tac) >> fs[]) >> simp[]
QED

(* 3. One retained instruction outside every revert forwarding.  The step
   lemmas of LowerDload are over ld_joint_boundary, whose target keeps
   every instruction; these are over ld_joint_core, which drop_boundary
   carries. *)
val core_premises = ``
  ^guarded_source /\ ~^source_after /\ ~in_revert_forward fn s /\
  i.inst_opcode <> INVOKE /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\ active_inst fn' i t /\
  drop_boundary vs Ck C' lo D stk PG G tn fn i s t n a U B HP H sites ts``;

(* The step's results in pairs, with ok as the claim on two OK states. *)
fun paired_steps ok = ``
  case (step_inst fuel Ck i s, step_inst fuel C' i t) of
    (OK s', OK t') => ^ok s' t'
  | (Halt s', Halt t') => dead_result_rel D (Halt s') (Halt t')
  | (Abort ab s', Abort ab' t') =>
      ab' = ab /\ (ab = Revert_abort ==> t'.vs_returndata = s'.vs_returndata)
  | (IntRet r s', IntRet r' t') => T
  | (Error e, Error e') => T
  | _ => F``;

fun core_step guard ok = (rhs o concl o DEPTH_CONV BETA_CONV) ``
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s fn' t n a U B HP H sites ts fuel.
    ^core_premises /\ ^guard ==> ^(paired_steps ok)``;

val core_kept = ``\s' t'.
  ld_joint_core (dyn_floor Ck vs) lo D (a::MAP (\u. u.of_owner) U) B
    (occurrence_step a HP H i s') (step_prov PG G i s') sites fn'
    (step_taint i s s' tn) s' t'``;

val boundary_kept = ``\s' t'.
  ?next sites'.
    active_inst fn next (s' with vs_inst_idx := SUC s.vs_inst_idx) /\
    sites SUBMAP sites' /\ FDOM sites' SUBSET (a,i.inst_id) INSERT FDOM sites /\
    drop_boundary vs Ck C' lo D stk PG (step_prov PG G i s') (step_taint i s s' tn)
      fn next (s' with vs_inst_idx := SUC s.vs_inst_idx)
      (t' with vs_inst_idx := SUC t.vs_inst_idx) n a U
      (occurrence_sites_step a B i s') HP (occurrence_step a HP H i s') sites' ts``;

fun class_step ops = core_step ``MEM i.inst_opcode ^ops`` core_kept;

(* The Error arm of paired_steps, for every opcode but INVOKE.  Whether an
   instruction's own step is an Error, and which, depends on the state only
   through which operands have a value, the number of parameters and, for
   DJMP, the selector and the label addresses.  Models: the landed
   ricf_*_error lemmas, over the same operand hypothesis. *)
Theorem step_inst_error_transfer:
  inst_wf inst /\ inst.inst_opcode <> INVOKE /\
  (!op. MEM op inst.inst_operands ==>
     (IS_SOME (eval_operand op s) <=> IS_SOME (eval_operand op t))) /\
  LENGTH s.vs_params = LENGTH t.vs_params /\
  s.vs_call_ctx.cc_static = t.vs_call_ctx.cc_static /\
  (inst.inst_opcode = DJMP ==>
     s.vs_labels = t.vs_labels /\
     !op. MEM op inst.inst_operands ==> eval_operand op s = eval_operand op t) /\
  step_inst fuel ctx inst s = Error e ==>
  step_inst fuel ctx' inst t = Error e
Proof
  strip_tac >> drule step_inst_non_invoke >>
  disch_then (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> REWRITE_TAC [th]) >>
  fs[optionTheory.IS_SOME_EQ_NOT_NONE] >>
  Cases_on `inst.inst_opcode` >> fs[] >>
  FIRST
    [MAP_FIRST (fn th => drule_all th >> simp[])
       [ricf_assign_error, ricf_alloca_error, ricf_getfmp_error,
        ricf_initial_fmp_error, ricf_retpc_param_error, ricf_setfmp_error,
        ricf_dalloca_error, ricf_bump_error, ricf_param_error, ricf_fmp_param_error,
        ricf_mcopy_error, ricf_calldatacopy_error, ricf_returndatacopy_error,
        ricf_dloadbytes_error, ricf_codecopy_error, ricf_extcodecopy_error,
        ricf_istore_error, ricf_sha3_error, ricf_dret_error,
        ricf_sstore_error, ricf_tstore_error, ricf_selfdestruct_error,
        ricf_log_error, ricf_ret_error, ricf_retfmp_error, ricf_return_error,
        ricf_revert_error, ricf_gas_error, ricf_staticcall_error,
        ricf_create_error, ricf_create2_error, ricf_delegatecall_dispatch_error],
     stepInstBaseLib.with_opcode_clause fs] >>
  FIRST
    [MAP_FIRST (fn th => drule_all th >> simp[])
       [ricf_pure1_error, ricf_pure2_error, ricf_pure3_error, ricf_read0_error,
        ricf_read1_error, ricf_write2_error],
     ALL_TAC] >>
  FIRST
    [qpat_assum `inst.inst_opcode = CALL` (K ALL_TAC) >>
     fs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
     gvs[AllCaseEqs(), ricf_ext_call_error_iff, DISJ_IMP_THM, FORALL_AND_THM],
     gvs[AllCaseEqs(), DISJ_IMP_THM, FORALL_AND_THM]] >>
  metis_tac[optionTheory.NOT_SOME_NONE, optionTheory.option_nchotomy]
QED

(* 3a. Opcodes the O2 shape, the pointer row and the PHI prefix rule out. *)
Theorem ru_drop_core_excluded:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s.
    ^guarded_source /\ active_inst fn i s ==>
    ~MEM i.inst_opcode [PHI; BUMP; MEMTOP; GETFMP; FMP_PARAM; DRET; RETFMP]
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `EVERY wf_function Ck.ctx_functions` by
    (drule_all ru_drop_statics >> simp[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM]) >>
  `frame_reachable F vs Ck stk PG G tn fn i s` by
    metis_tac[frame_reachable_while_unrestricted] >>
  `i.inst_opcode <> PHI` by metis_tac[frame_reachable_no_phi] >>
  `MEM fn Ck.ctx_functions` by metis_tac[ptrSafeRunTheory.frame_reachable_functions_member] >>
  `MEM i (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `?P. o2_ptr_ok P fn` by (fs[ptr_discipline_of_def, EVERY_MEM] >> metis_tac[]) >>
  fs[o2_ptr_ok_def] >>
  qpat_x_assum `!inst. MEM inst (fn_insts fn) ==> _` (mp_tac o Q.SPEC `i`) >>
  simp[MEM] >> strip_tac >> fs[]
QED

(* 3b. Values of the operands.  Models: ld_joint_assign, arithmetic, binary,
   unary, ternary, shift, compare and residual_scalar _step. *)
Theorem ru_drop_core_inputs[local]:
  ^drop_input /\ ^lo_facts /\ ^core_premises ==>
  ld_joint_core (dyn_floor Ck vs) lo D (a::MAP (\u. u.of_owner) U) B
    H G sites fn' tn s t /\
  ptr_state_ok lo G tn fn i s /\ frame_reachable F vs Ck stk PG G tn fn i s /\
  active_inst fn i s /\ inst_wf i /\ opaque_use_ok fn' /\
  MEM i (fn_insts fn') /\ LENGTH s.vs_params = LENGTH t.vs_params /\
  (?P. EVERY (o2_ptr_ok P) Ck.ctx_functions /\
       MEM fn Ck.ctx_functions /\ FDOM G SUBSET fn_pv P fn)
Proof
  strip_tac >>
  `frame_reachable F vs Ck stk PG G tn fn i s` by
    metis_tac[frame_reachable_while_unrestricted] >>
  `active_inst fn i s` by metis_tac[o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  `ptr_state_ok lo G tn fn i s` by
    (fs[ptr_discipline_of_def] >> metis_tac[]) >>
  `EVERY (o1_fn_shape_at ShapeO2 C') C'.ctx_functions` by
    (drule_all ru_drop_statics >> simp[o1_ctx_shape_at_def]) >>
  `MEM i (fn_insts fn')` by metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  `fn_inst_wf fn' /\ opaque_use_ok fn'` by
    (fs[EVERY_MEM, o1_fn_shape_at_def, fn_shape_ok_at_def] >>
     metis_tac[venomInstTheory.lookup_function_MEM]) >>
  `inst_wf i` by
    (fs[fn_inst_wf_def, fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM] >> metis_tac[]) >>
  drule_all_then strip_assume_tac drop_boundary_core >> simp[] >>
  conj_tac
  >- fs[drop_boundary_def, drop_frame_def, o1LowerDloadEnvironmentTheory.ld_params_agree_def] >>
  `?P. EVERY (o2_ptr_ok P) Ck.ctx_functions` by
    (fs[ptr_discipline_of_def, EVERY_MEM] >> metis_tac[]) >>
  drule o2_frame_reachable_prov_support >> disch_then (qspec_then `P` mp_tac) >> simp[] >> metis_tac[]
QED

Theorem ru_drop_ptr_use[local]:
  o2_ptr_ok P fn /\ active_inst fn i s /\ i.inst_opcode <> SETFMP ==>
  ptr_use_o2_ok P (fn_pv P fn) i
Proof
  strip_tac >>
  `MEM i (fn_insts fn)` by metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  fs[o2_ptr_ok_def] >> metis_tac[]
QED

Theorem ru_drop_scalar_provenance[local]:
  ptr_use_o2_ok P pv i /\ FDOM G SUBSET pv /\ i.inst_opcode <> INVOKE /\
  ~is_pointer_preserving_op i.inst_opcode /\ ~MEM i.inst_opcode [LT;GT] /\
  mem_read_ops i = NONE /\ mem_write_ops i = NONE ==>
  !op. MEM op i.inst_operands ==> op_prov G op = NONE
Proof
  strip_tac >> Cases >> simp[op_prov_def] >> rename1 `FLOOKUP G v` >> strip_tac >>
  Cases_on `FLOOKUP G v` >> simp[] >>
  `v IN pv` by fs[FLOOKUP_DEF, SUBSET_DEF] >>
  gvs[ptr_use_o2_ok_def, ptr_addr_only_def, MEM] >> metis_tac[]
QED

Theorem ru_drop_compare_provenance[local]:
  ptr_use_o2_ok P pv i /\ FDOM G SUBSET pv /\ MEM i.inst_opcode [LT;GT;EQ] ==>
  !p q. i.inst_operands = [p;q] /\ (op_prov G p <> NONE \/ op_prov G q <> NONE) ==>
    ?u w. p = Var u /\ q = Var w
Proof
  strip_tac >> Cases >> Cases >> simp[op_prov_def] >> rpt strip_tac >>
  gvs[ptr_use_o2_ok_def, ptr_addr_only_def, is_pointer_preserving_op_def,
      mem_read_ops_def, mem_write_ops_def, FLOOKUP_DEF, SUBSET_DEF, MEM] >>
  metis_tac[]
QED

Theorem ru_drop_core_var_update[local]:
  ld_joint_core fl lo D owners B H G sites func tn s t /\
  occurrence_env_ok fl B owners H' G' /\
  ld_env_agree sites func H' tn' (update_var out x s) (update_var out y t) /\
  tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
  tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm ==>
  ld_joint_core fl lo D owners B H' G' sites func tn'
    (update_var out x s) (update_var out y t)
Proof
  simp[ld_joint_core_def, ld_joint_local_fields_def, ld_shared_agree_def,
       update_var_def] >> rpt strip_tac >> gvs[]
QED

Theorem ru_drop_core_values:
  ^(class_step ``[ASSIGN; ADD; SUB; MUL; Div; SDIV; Mod; SMOD; Exp; ADDMOD; MULMOD;
    EQ; LT; GT; SLT; SGT; ISZERO; AND; OR; XOR; NOT; SHL; SHR; SAR;
    SIGNEXTEND; BYTE; OFFSET]``)
Proof
  rpt strip_tac >> drule_all_then strip_assume_tac ru_drop_core_inputs >>
  `!op. MEM op i.inst_operands ==> (IS_SOME (eval_operand op s) <=> IS_SOME (eval_operand op t))` by
    (rpt strip_tac >> irule ld_core_operand_defined >>
     metis_tac[ld_active_operand_ir_var]) >>
  `s.vs_call_ctx.cc_static = t.vs_call_ctx.cc_static` by
    fs[ld_joint_core_def, ld_joint_local_fields_def] >>
  `i.inst_opcode = DJMP ==>
    s.vs_labels = t.vs_labels /\ !op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op t` by
    fs[MEM] >>
  Cases_on `step_inst fuel Ck i s`
  >~ [`step_inst fuel Ck i s = Error e`]
  >- (drule_all step_inst_error_transfer >> disch_then (qspec_then `C'` mp_tac) >> simp[])
  >~ [`step_inst fuel Ck i s = OK _`] >- (
    rename1 `step_inst fuel Ck i s = OK s1` >>
    `?out x y. s1 = update_var out x s /\ step_inst fuel C' i t = OK (update_var out y t) /\
      ld_env_agree sites fn' (occurrence_step a HP H i s1) (step_taint i s s1 tn) s1
        (update_var out y t)` by (
      Cases_on `i.inst_opcode = ASSIGN`
      >- (drule_all ld_joint_assign_step >>
          disch_then (qspecl_then [`a`,`HP`,`C'`] mp_tac) >> metis_tac[]) >>
      `!v. ~retpc_use_ok i v` by gvs[retpc_use_ok_def, MEM] >>
      `!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn') /\ ~retpc_var fn' v` by
        metis_tac[ld_active_operand_ir_var, ld_active_operand_non_retpc] >>
      Cases_on `MEM i.inst_opcode [ADD;SUB]`
      >- (`!p q. i.inst_operands = [p;q] ==>
             (op_prov G p = NONE \/ op_prov G q = NONE) /\
             (i.inst_opcode = SUB ==> op_prov G q = NONE)` by
            (rpt strip_tac >> metis_tac[o2_frame_affine_provenance_exclusions, MEM]) >>
          drule_all ld_joint_arithmetic_step >>
          disch_then (qspecl_then [`a`,`HP`,`C'`] mp_tac) >> metis_tac[]) >>
      `ptr_use_o2_ok P (fn_pv P fn) i` by
        (`o2_ptr_ok P fn /\ i.inst_opcode <> SETFMP` by
           (fs[EVERY_MEM] >> fs[MEM]) >> metis_tac[ru_drop_ptr_use]) >>
      Cases_on `MEM i.inst_opcode [LT;GT;EQ]`
      >- (`!p q. i.inst_operands = [p;q] /\ (op_prov G p <> NONE \/ op_prov G q <> NONE) ==>
             ?u w. p = Var u /\ q = Var w` by metis_tac[ru_drop_compare_provenance] >>
          drule_all ld_joint_compare_step >>
          disch_then (qspecl_then [`a`,`HP`,`C'`] mp_tac) >> metis_tac[]) >>
      `!op. MEM op i.inst_operands ==> op_prov G op = NONE` by
        (`~is_pointer_preserving_op i.inst_opcode /\ ~MEM i.inst_opcode [LT;GT] /\
          mem_read_ops i = NONE /\ mem_write_ops i = NONE` by
           gvs[MEM, mem_read_ops_def, mem_write_ops_def, is_pointer_preserving_op_def] >>
         rpt strip_tac >> drule_all ru_drop_scalar_provenance >> simp[]) >>
      Cases_on `MEM i.inst_opcode [ISZERO; NOT]`
      >- (drule_all ld_joint_unary_step >>
          disch_then (qspecl_then [`a`,`HP`,`C'`] mp_tac) >> metis_tac[]) >>
      Cases_on `MEM i.inst_opcode [MUL; Div; Mod; SDIV; SMOD; Exp; SLT; SGT; AND; OR; XOR]`
      >- (drule_all ld_joint_binary_step >>
          disch_then (qspecl_then [`a`,`HP`,`C'`] mp_tac) >> metis_tac[]) >>
      Cases_on `MEM i.inst_opcode [SHL; SHR; SAR]`
      >- (drule_all ld_joint_shift_step >>
          disch_then (qspecl_then [`a`,`HP`,`C'`] mp_tac) >> metis_tac[]) >>
      Cases_on `MEM i.inst_opcode [ADDMOD; MULMOD]`
      >- (drule_all ld_joint_ternary_step >>
          disch_then (qspecl_then [`a`,`HP`,`C'`] mp_tac) >> metis_tac[]) >>
      `MEM i.inst_opcode [SIGNEXTEND; BYTE; OFFSET; INITIAL_FMP]` by fs[MEM] >>
      drule_all ld_joint_residual_scalar_step >>
      disch_then (qspecl_then [`a`,`HP`,`C'`] mp_tac) >> metis_tac[]) >>
    simp[] >> irule ru_drop_core_var_update >> simp[] >>
    conj_tac
    >- (fs[drop_boundary_def] >> drule occurrence_annotation_next >>
        disch_then (qspecl_then [`s1`,`i`,`s.vs_inst_idx`,`fuel`,`Ck`] mp_tac) >>
        simp[occurrence_sites_step_def, occurrence_annotation_ok_def] >>
        `~MEM i.inst_opcode [ADD; SUB] \/
          (!p q. i.inst_operands = [p;q] ==> op_prov G p = NONE \/ op_prov G q = NONE)` by
          metis_tac[o2_frame_affine_provenance_exclusions, MEM] >>
        fs[MEM]) >>
    qpat_x_assum `s1 = _` SUBST_ALL_TAC >> simp[] >>
    qexistsl_tac [`G`,`H`,`tn`] >> qpat_x_assum `Ck = _` SUBST_ALL_TAC >> simp[] >>
    qpat_x_assum `MEM i.inst_opcode _` mp_tac >> rpt (pop_assum kall_tac) >>
    `new_site_bytes s (update_var out x s) = {}` by
      (simp[new_site_bytes_def, update_var_def, FLOOKUP_DEF, EXTENSION] >> metis_tac[]) >>
    simp[MEM] >> strip_tac >>
    simp[step_taint_def, store_taint_def, adopt_reset_def, imm_taint_def] >>
    simp[mem_taint_def, step_writes_def] >>
    simp[codegenRelTheory.source_memory_write_ranges_def, range_bytes_def, written_taint_def] >>
    namedCases_on `i.inst_operands` ["", "p tail"] >> simp[] >>
    namedCases_on `tail` ["", "q tail2"] >> simp[] >>
    namedCases_on `tail2` ["", "r tail3"] >> simp[] >>
    Cases_on `tail3` >> simp[]) >>
  qpat_x_assum `step_inst fuel Ck i s = _`
    (assume_tac o SRULE [ASSUME ``i.inst_opcode <> INVOKE``, step_inst_non_invoke]) >>
  FIRST [drule step_inst_base_halt_opcodes, drule step_inst_base_abort_opcodes,
         drule step_inst_base_intret_opcodes] >>
  fs[MEM]
QED

(* 3c. Reads of the environment and the parameters, GAS among them.  Models:
   ld_joint_gas_step, ld_joint_retpc_step, ld_joint_param_next,
   ld_joint_residual_scalar_step. *)
Theorem ru_drop_core_environment_data[local]:
  ^(class_step ``[CALLER; ADDRESS; CALLVALUE; ORIGIN; GASPRICE; GAS; GASLIMIT; COINBASE;
    TIMESTAMP; NUMBER; PREVRANDAO; CHAINID; SELFBALANCE; BALANCE; BLOCKHASH;
    BASEFEE; CALLDATALOAD; CALLDATASIZE; CODESIZE; EXTCODESIZE; EXTCODEHASH;
    RETURNDATASIZE; BLOBHASH; BLOBBASEFEE; PARAM; RETPC_PARAM; INITIAL_FMP; DLOAD]``)
Proof
  rpt strip_tac >> drule_all_then strip_assume_tac ru_drop_core_inputs >>
  `!op. MEM op i.inst_operands ==>
    (IS_SOME (eval_operand op s) <=> IS_SOME (eval_operand op t))` by
    (rpt strip_tac >> irule ld_core_operand_defined >>
     metis_tac[ld_active_operand_ir_var]) >>
  `s.vs_call_ctx.cc_static = t.vs_call_ctx.cc_static` by
    fs[ld_joint_core_def, ld_joint_local_fields_def] >>
  `i.inst_opcode = DJMP ==>
    s.vs_labels = t.vs_labels /\ !op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op t` by
    fs[MEM] >>
  Cases_on `step_inst fuel Ck i s`
  >~ [`step_inst fuel Ck i s = Error _`]
  >- (drule_all step_inst_error_transfer >> disch_then (qspec_then `C'` mp_tac) >> simp[])
  >~ [`step_inst fuel Ck i s = OK _`]
  >- (rename1 `step_inst fuel Ck i s = OK s1` >>
      `s.vs_gas_readings = t.vs_gas_readings` by
        (fs[ld_joint_core_def] >> metis_tac[ld_shared_gas_readings]) >>
      `?out x y rs. s1 = update_var out x (s with vs_gas_readings := rs) /\
        step_inst fuel C' i t = OK (update_var out y (t with vs_gas_readings := rs)) /\
        ld_env_agree sites fn' (occurrence_step a HP H i s1) (step_taint i s s1 tn) s1
          (update_var out y (t with vs_gas_readings := rs))` by
        (Cases_on `i.inst_opcode = GAS`
         >- (drule_all ld_joint_gas_step >>
             disch_then (qspecl_then [`a`,`HP`,`C'`] mp_tac) >> metis_tac[]) >>
         `s with vs_gas_readings := s.vs_gas_readings = s /\
          t with vs_gas_readings := s.vs_gas_readings = t` by
            simp[venom_state_component_equality] >>
         qsuff_tac `?out x y. s1 = update_var out x s /\
            step_inst fuel C' i t = OK (update_var out y t) /\
            ld_env_agree sites fn' (occurrence_step a HP H i s1)
              (step_taint i s s1 tn) s1 (update_var out y t)`
         >- (strip_tac >> qexistsl_tac [`out`,`x`,`y`,`s.vs_gas_readings`] >>
             qpat_x_assum `s1 = _` SUBST_ALL_TAC >> asm_rewrite_tac[]) >>
         Cases_on `i.inst_opcode = PARAM`
         >- (`ld_params_agree sites HP s t` by fs[drop_boundary_def, drop_frame_def] >>
             drule_all ld_joint_param_step >>
             disch_then (qspecl_then [`a`,`C'`] mp_tac) >> metis_tac[]) >>
         Cases_on `i.inst_opcode = RETPC_PARAM`
         >- (drule_all ld_joint_retpc_step >>
             disch_then (qspecl_then [`a`,`HP`,`C'`] mp_tac) >> metis_tac[]) >>
         Cases_on `MEM i.inst_opcode [BLOCKHASH; BLOBHASH; BALANCE; EXTCODESIZE;
                      EXTCODEHASH; CALLDATALOAD; INITIAL_FMP; DLOAD]`
         >- (`o2_ptr_ok P fn /\ i.inst_opcode <> SETFMP` by fs[EVERY_MEM, MEM] >>
             drule_all_then assume_tac ru_drop_ptr_use >>
             `!v. ~retpc_use_ok i v` by gvs[retpc_use_ok_def, MEM] >>
             `!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn') /\ ~retpc_var fn' v` by
               metis_tac[ld_active_operand_ir_var, ld_active_operand_non_retpc] >>
             `!op. MEM op i.inst_operands ==> op_prov G op = NONE` by
               (drule ru_drop_scalar_provenance >>
                gvs[MEM, is_pointer_preserving_op_def, mem_read_ops_def, mem_write_ops_def]) >>
             Cases_on `i.inst_opcode = INITIAL_FMP`
             >- (`MEM i.inst_opcode [SIGNEXTEND; BYTE; OFFSET; INITIAL_FMP]` by simp[] >>
                 drule_all ld_joint_residual_scalar_step >>
                 disch_then (qspecl_then [`a`,`HP`,`C'`] mp_tac) >> metis_tac[]) >>
             `MEM i.inst_opcode [BLOCKHASH; BLOBHASH; BALANCE; EXTCODESIZE; EXTCODEHASH; CALLDATALOAD; DLOAD]` by
               fs[MEM] >>
             drule_all ld_joint_read1_data_step >>
             disch_then (qspecl_then [`a`,`HP`,`C'`] mp_tac) >> metis_tac[]) >>
         `MEM i.inst_opcode [CALLER; ADDRESS; CALLVALUE; ORIGIN; GASPRICE; CHAINID;
             COINBASE; TIMESTAMP; NUMBER; PREVRANDAO; GASLIMIT; BASEFEE;
             BLOBBASEFEE; CALLDATASIZE; CODESIZE; RETURNDATASIZE; SELFBALANCE]` by fs[MEM] >>
         drule_all ld_joint_read0_step >>
         disch_then (qspecl_then [`a`,`HP`,`C'`] mp_tac) >> metis_tac[]) >>
      simp[] >>
      `occurrence_env_ok (dyn_floor Ck vs) B (a::MAP (\u. u.of_owner) U)
         (occurrence_step a HP H i s1) (step_prov PG G i s1)` by
        (fs[drop_boundary_def] >> drule occurrence_annotation_next >>
         disch_then (qspecl_then [`s1`,`i`,`s.vs_inst_idx`,`fuel`,`Ck`] mp_tac) >>
         simp[occurrence_sites_step_def, occurrence_annotation_ok_def] >> fs[MEM]) >>
      `(step_taint i s s1 tn).t_mem = tn.t_mem /\ (step_taint i s s1 tn).t_stor = tn.t_stor /\
        (step_taint i s s1 tn).t_trans = tn.t_trans /\ (step_taint i s s1 tn).t_imm = tn.t_imm` by
        (qpat_x_assum `s1 = _` SUBST_ALL_TAC >>
         qpat_x_assum `MEM i.inst_opcode _` mp_tac >> rpt (pop_assum kall_tac) >>
         `new_site_bytes s (update_var out x s with vs_gas_readings := rs) = {}` by
           (simp[new_site_bytes_def, update_var_def, FLOOKUP_DEF, EXTENSION] >> metis_tac[]) >>
         simp[MEM] >> strip_tac >>
         simp[step_taint_def, store_taint_def, adopt_reset_def, imm_taint_def,
              mem_taint_def, step_writes_def, codegenRelTheory.source_memory_write_ranges_def,
              range_bytes_def] >>
         namedCases_on `i.inst_operands` ["", "p rest"] >> simp[written_taint_def] >>
         namedCases_on `rest` ["", "q rest2"] >> simp[] >>
         namedCases_on `rest2` ["", "r rest3"] >> simp[] >>
         Cases_on `rest3` >> simp[]) >>
      qpat_x_assum `Ck = _` SUBST_ALL_TAC >>
      qpat_x_assum `s1 = _` SUBST_ALL_TAC >>
      gvs[ld_joint_core_def, ld_joint_local_fields_def, ld_shared_agree_def, update_var_def] >>
      qpat_x_assum `occurrence_env_ok _ _ _ (occurrence_step _ _ _ _ _) _` mp_tac >>
      simp[step_prov_def, out_prov_def, lookup_var_def]) >>
  qpat_x_assum `step_inst fuel Ck i s = _`
    (assume_tac o SRULE [ASSUME ``i.inst_opcode <> INVOKE``, step_inst_non_invoke]) >>
  FIRST [drule step_inst_base_halt_opcodes, drule step_inst_base_abort_opcodes,
         drule step_inst_base_intret_opcodes] >>
  fs[MEM]
QED

Theorem ru_drop_core_environment:
  ^(class_step ``[CALLER; ADDRESS; CALLVALUE; ORIGIN; GASPRICE; GAS; GASLIMIT; COINBASE;
    TIMESTAMP; NUMBER; PREVRANDAO; CHAINID; SELFBALANCE; BALANCE; BLOCKHASH;
    BASEFEE; CALLDATALOAD; CALLDATASIZE; CODESIZE; EXTCODESIZE; EXTCODEHASH;
    RETURNDATASIZE; BLOBHASH; BLOBBASEFEE; PARAM; RETPC_PARAM; INITIAL_FMP]``)
Proof
  rpt strip_tac >>
  `MEM i.inst_opcode [CALLER; ADDRESS; CALLVALUE; ORIGIN; GASPRICE; GAS; GASLIMIT; COINBASE;
    TIMESTAMP; NUMBER; PREVRANDAO; CHAINID; SELFBALANCE; BALANCE; BLOCKHASH;
    BASEFEE; CALLDATALOAD; CALLDATASIZE; CODESIZE; EXTCODESIZE; EXTCODEHASH;
    RETURNDATASIZE; BLOBHASH; BLOBBASEFEE; PARAM; RETPC_PARAM; INITIAL_FMP; DLOAD]` by fs[MEM] >>
  drule_all ru_drop_core_environment_data >> simp[]
QED

(* 3d. No effect on a normal exit.  Models: ld_joint_identity_step,
   ld_joint_assert_abort. *)
Theorem ru_drop_core_asserts:
  ^(class_step ``[NOP; ASSERT; ASSERT_UNREACHABLE]``)
Proof
  rpt strip_tac >> drule_all_then strip_assume_tac ru_drop_core_inputs >>
  `o2_ptr_ok P fn /\ i.inst_opcode <> SETFMP` by fs[EVERY_MEM, MEM] >>
  drule_all_then assume_tac ru_drop_ptr_use >>
  `!v. ~retpc_use_ok i v` by gvs[retpc_use_ok_def, MEM] >>
  `!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn') /\ ~retpc_var fn' v` by
    metis_tac[ld_active_operand_ir_var, ld_active_operand_non_retpc] >>
  `!op. MEM op i.inst_operands ==> op_prov G op = NONE` by
    (drule ru_drop_scalar_provenance >>
     gvs[MEM, is_pointer_preserving_op_def, mem_read_ops_def, mem_write_ops_def]) >>
  `!op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op t` by
    (drule ld_core_scalar_operands_clean >>
     disch_then (drule_at (Pat `ptr_state_ok _ _ _ _ _ _`)) >>
     gvs[MEM, taint_ok_def] >> metis_tac[]) >>
  Cases_on `step_inst fuel Ck i s`
  >~ [`step_inst fuel Ck i s = Error _`]
  >- (`s.vs_call_ctx.cc_static = t.vs_call_ctx.cc_static` by
        fs[ld_joint_core_def, ld_joint_local_fields_def] >>
      `i.inst_opcode = DJMP ==>
        s.vs_labels = t.vs_labels /\ !op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op t` by
        fs[MEM] >>
      `!op. MEM op i.inst_operands ==>
        (IS_SOME (eval_operand op s) <=> IS_SOME (eval_operand op t))` by simp[] >>
      drule_all step_inst_error_transfer >> disch_then (qspec_then `C'` mp_tac) >> simp[])
  >~ [`step_inst fuel Ck i s = OK _`]
  >- (drule_all ld_joint_identity_step >>
      disch_then (qspec_then `C'` strip_assume_tac) >>
      `step_prov PG G i s = G /\ occurrence_step a HP H i s = H /\
        step_taint i s s tn = tn` by (irule ld_joint_identity_annotations >> simp[]) >>
      gvs[]) >>
  qpat_x_assum `step_inst fuel Ck i s = _`
    (assume_tac o SRULE [ASSUME ``i.inst_opcode <> INVOKE``, step_inst_non_invoke]) >>
  FIRST [drule step_inst_base_halt_opcodes, drule step_inst_base_intret_opcodes,
         ALL_TAC] >> fs[MEM] >>
  rename1 `step_inst_base i s = Abort ab s1` >>
  `MEM i.inst_opcode [ASSERT;ASSERT_UNREACHABLE]` by
    (drule step_inst_base_abort_opcodes >> fs[MEM]) >>
  `step_inst fuel Ck i s = Abort ab s1` by fs[step_inst_non_invoke] >>
  drule_all ld_joint_assert_abort_step >>
  disch_then (qspec_then `C'` strip_assume_tac) >> gvs[]
QED

(* 3e. Reads of memory and storage.  Models: ld_joint_mload_step,
   ld_joint_iload_step, ld_joint_range_read_next, ld_joint_storage_load_step. *)
Theorem ru_drop_core_reads:
  ^(class_step ``[MLOAD; ILOAD; SHA3; SLOAD; TLOAD]``)
Proof
  rpt strip_tac >> drule_all_then strip_assume_tac ru_drop_core_inputs >>
  `!v. ~retpc_use_ok i v` by gvs[MEM, retpc_use_ok_def] >>
  `!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn') /\ ~retpc_var fn' v` by
    metis_tac[ld_active_operand_ir_var, ld_active_operand_non_retpc] >>
  `o2_ptr_ok P fn /\ i.inst_opcode <> SETFMP` by fs[EVERY_MEM, MEM] >>
  drule_all_then assume_tac ru_drop_ptr_use >>
  Cases_on `step_inst fuel Ck i s`
  >~ [`step_inst fuel Ck i s = Error _`]
  >- (`!op. MEM op i.inst_operands ==>
         (IS_SOME (eval_operand op s) <=> IS_SOME (eval_operand op t))` by
        (rpt strip_tac >> irule ld_core_operand_defined >> metis_tac[]) >>
      `s.vs_call_ctx.cc_static = t.vs_call_ctx.cc_static` by
        fs[ld_joint_core_def, ld_joint_local_fields_def] >>
      `i.inst_opcode = DJMP ==>
        s.vs_labels = t.vs_labels /\ !op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op t` by fs[MEM] >>
      drule_all step_inst_error_transfer >> disch_then (qspec_then `C'` mp_tac) >> simp[])
  >~ [`step_inst fuel Ck i s = OK _`]
  >- (rename1 `step_inst fuel Ck i s = OK s1` >>
      `?out x y. s1 = update_var out x s /\ step_inst fuel C' i t = OK (update_var out y t) /\
        ld_env_agree sites fn' (occurrence_step a HP H i s1) (step_taint i s s1 tn) s1
          (update_var out y t)` by (
        Cases_on `i.inst_opcode = MLOAD`
        >- (drule_all ld_joint_mload_step >>
            disch_then (qspecl_then [`a`,`HP`,`C'`] ACCEPT_TAC)) >>
        Cases_on `i.inst_opcode = ILOAD`
        >- (drule_all ld_joint_iload_step >>
            disch_then (qspecl_then [`a`,`HP`,`C'`] ACCEPT_TAC)) >>
        Cases_on `i.inst_opcode = SHA3`
        >- (`!v. MEM (Var v) i.inst_operands /\ v IN FDOM G ==> ptr_addr_only v i` by
              gvs[ptr_use_o2_ok_def, is_pointer_preserving_op_def, SUBSET_DEF, MEM] >>
            drule_all ld_joint_sha3_step >>
            disch_then (qspecl_then [`a`,`HP`,`C'`] ACCEPT_TAC)) >>
        `MEM i.inst_opcode [SLOAD;TLOAD]` by fs[MEM] >>
        `!op. MEM op i.inst_operands ==> op_prov G op = NONE` by
          (drule ru_drop_scalar_provenance >>
           gvs[MEM, is_pointer_preserving_op_def, mem_read_ops_def, mem_write_ops_def]) >>
        drule_all ld_joint_storage_load_step >>
        disch_then (qspecl_then [`a`,`HP`,`C'`] ACCEPT_TAC)) >>
      simp[] >> irule ru_drop_core_var_update >> simp[] >>
      conj_tac
      >- (fs[drop_boundary_def] >> drule occurrence_annotation_next >>
          disch_then (qspecl_then [`s1`,`i`,`s.vs_inst_idx`,`fuel`,`Ck`] mp_tac) >>
          simp[occurrence_sites_step_def, occurrence_annotation_ok_def] >> fs[MEM]) >>
      qpat_x_assum `s1 = _` SUBST_ALL_TAC >> simp[] >>
      qexistsl_tac [`G`,`H`,`tn`] >> qpat_x_assum `Ck = _` SUBST_ALL_TAC >> simp[] >>
      `new_site_bytes s (update_var out x s) = {}` by
        (simp[new_site_bytes_def, update_var_def, FLOOKUP_DEF, EXTENSION] >> metis_tac[]) >>
      gvs[MEM, step_taint_def, store_taint_def, adopt_reset_def, imm_taint_def,
          mem_taint_def, step_writes_def, codegenRelTheory.source_memory_write_ranges_def,
          range_bytes_def] >>
      namedCases_on `i.inst_operands` ["", "p rest"] >> simp[written_taint_def] >>
      namedCases_on `rest` ["", "q rest2"] >> simp[] >>
      namedCases_on `rest2` ["", "r rest3"] >> simp[] >>
      Cases_on `rest3` >> simp[]) >>
  qpat_x_assum `step_inst fuel Ck i s = _`
    (assume_tac o SRULE [ASSUME ``i.inst_opcode <> INVOKE``, step_inst_non_invoke]) >>
  FIRST [drule step_inst_base_halt_opcodes, drule step_inst_base_abort_opcodes,
         drule step_inst_base_intret_opcodes] >>
  fs[MEM]
QED

(* 3f. Writes of memory.  Models: ld_joint_mstore_step, ld_joint_mcopy_step,
   ld_joint_clean_write_step, ld_joint_copy_abort. *)
Theorem ru_drop_core_memory_writes_data[local]:
  ^(class_step ``[MSTORE; MSTORE8; MCOPY; CALLDATACOPY; CODECOPY; EXTCODECOPY; RETURNDATACOPY; DLOADBYTES]``)
Proof
  rpt strip_tac >> drule_all_then strip_assume_tac ru_drop_core_inputs >>
  `!op. MEM op i.inst_operands ==> (IS_SOME (eval_operand op s) <=> IS_SOME (eval_operand op t))` by
    (rpt strip_tac >> irule ld_core_operand_defined >> metis_tac[ld_active_operand_ir_var]) >>
  `s.vs_call_ctx.cc_static = t.vs_call_ctx.cc_static` by
    fs[ld_joint_core_def, ld_joint_local_fields_def] >>
  `i.inst_opcode = DJMP ==>
    s.vs_labels = t.vs_labels /\ !op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op t` by
    fs[MEM] >>
  `!v. ~retpc_use_ok i v` by gvs[MEM, retpc_use_ok_def] >>
  `!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn') /\ ~retpc_var fn' v` by
    metis_tac[ld_active_operand_ir_var, ld_active_operand_non_retpc] >>
  `!v. MEM (Var v) i.inst_operands /\ v IN FDOM G ==> ptr_addr_only v i` by
    (`o2_ptr_ok P fn /\ i.inst_opcode <> SETFMP` by fs[EVERY_MEM, MEM] >>
     drule_all_then assume_tac ru_drop_ptr_use >>
     gvs[MEM, ptr_use_o2_ok_def, is_pointer_preserving_op_def, SUBSET_DEF]) >>
  Cases_on `step_inst fuel Ck i s`
  >~ [`step_inst fuel Ck i s = Error e`]
  >- (drule_all step_inst_error_transfer >> disch_then (qspec_then `C'` mp_tac) >> simp[])
  >~ [`step_inst fuel Ck i s = Abort _ _`]
  >- (rename1 `step_inst fuel Ck i s = Abort reason s1` >>
      Cases_on `i.inst_opcode = RETURNDATACOPY`
      >- (drule_all ld_joint_copy_abort >> disch_then (qspec_then `C'` strip_assume_tac) >> simp[]) >>
      qpat_x_assum `step_inst fuel Ck i s = _` mp_tac >>
      gvs[MEM, step_inst_non_invoke] >>
      asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
      simp[exec_write2_def, AllCaseEqs()])
  >~ [`step_inst fuel Ck i s = OK _`]
  >- (rename1 `step_inst fuel Ck i s = OK s1` >>
      `?t1. step_inst fuel C' i t = OK t1 /\
        ld_memory_agree sites lo (mem_taint tn i s s1) s1.vs_memory t1.vs_memory /\
        ld_dyn_agree (dyn_floor Ck vs) (mem_taint tn i s s1) s1.vs_memory t1.vs_memory /\
        (?ms mt. s1 = s with vs_memory := ms /\ t1 = t with vs_memory := mt)` by (
        Cases_on `i.inst_opcode = MSTORE`
        >- (drule_all ld_joint_mstore_step >> disch_then (qspec_then `C'` strip_assume_tac) >>
            qexists_tac `t1` >> simp[] >> gvs[] >>
            `i.inst_opcode IN {MSTORE;MSTORE8}` by simp[] >>
            qpat_assum `i.inst_opcode IN {MSTORE;MSTORE8}` (fn opth =>
              map_every (fn q => qpat_assum q
                (strip_assume_tac o MATCH_MP dse_mstore_ok_shape o CONJ opth))
                [`step_inst fuel Ck i s = OK s1`,`step_inst fuel C' i t = OK t1`]) >>
            qexistsl_tac [`s1.vs_memory`,`t1.vs_memory`] >>
            map_every (fn q => qpat_assum q (fn th => once_rewrite_tac[th]))
              [`s1 = write_memory_with_expansion _ _ s`,`t1 = write_memory_with_expansion _ _ t`] >>
            simp[write_memory_with_expansion_def]) >>
        Cases_on `i.inst_opcode = MCOPY`
        >- (drule_all ld_joint_mcopy_step >> disch_then (qspec_then `C'` strip_assume_tac) >>
            qexists_tac `t1` >> simp[] >>
            qpat_assum `i.inst_opcode = MCOPY` (fn opth =>
              map_every (fn q => qpat_assum q
                (strip_assume_tac o MATCH_MP dse_mcopy_ok_shape o CONJ opth))
                [`step_inst fuel Ck i s = OK s1`,`step_inst fuel C' i t = OK t1`]) >>
            qexistsl_tac [`s1.vs_memory`,`t1.vs_memory`] >>
            map_every (fn q => qpat_assum q (fn th => once_rewrite_tac[th]))
              [`s1 = write_memory_with_expansion _ _ s`,`t1 = write_memory_with_expansion _ _ t`] >>
            simp[write_memory_with_expansion_def]) >>
        `MEM i.inst_opcode [MSTORE8;CALLDATACOPY;CODECOPY;RETURNDATACOPY;EXTCODECOPY;DLOADBYTES]` by fs[MEM] >>
        drule_all ld_joint_clean_write_data_step >> disch_then (qspec_then `C'` mp_tac) >> simp[]) >>
      qpat_x_assum `step_inst fuel C' i t = OK t1` (fn th => simp[th]) >>
      `i.inst_outputs = []` by gvs[MEM, inst_wf_def] >>
      gvs[MEM, ld_joint_core_def, step_prov_def, occurrence_step_def, set_prov_def, DRESTRICT_UNIV,
          ld_joint_local_fields_def, ld_env_agree_def, ld_shared_agree_def, step_taint_def,
          adopt_reset_def, store_taint_def, imm_taint_def, set_var_taint_def, op_taint_def]) >>
  qpat_x_assum `step_inst fuel Ck i s = _` mp_tac >>
  gvs[MEM, step_inst_non_invoke] >>
  asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
  simp[exec_write2_def, AllCaseEqs()]
QED

Theorem ru_drop_core_memory_writes:
  ^(class_step ``[MSTORE; MSTORE8; MCOPY; CALLDATACOPY; CODECOPY; EXTCODECOPY; RETURNDATACOPY]``)
Proof
  rpt strip_tac >>
  `MEM i.inst_opcode [MSTORE; MSTORE8; MCOPY; CALLDATACOPY; CODECOPY; EXTCODECOPY;
    RETURNDATACOPY; DLOADBYTES]` by fs[MEM] >>
  drule_all ru_drop_core_memory_writes_data >> simp[]
QED

(* 3g. Data section reads and copies. *)
Theorem ru_drop_core_data:
  ^(class_step ``[DLOAD; DLOADBYTES]``)
Proof
  rpt strip_tac >> Cases_on `i.inst_opcode = DLOAD`
  >- (`MEM i.inst_opcode [CALLER; ADDRESS; CALLVALUE; ORIGIN; GASPRICE; GAS; GASLIMIT; COINBASE;
        TIMESTAMP; NUMBER; PREVRANDAO; CHAINID; SELFBALANCE; BALANCE; BLOCKHASH;
        BASEFEE; CALLDATALOAD; CALLDATASIZE; CODESIZE; EXTCODESIZE; EXTCODEHASH;
        RETURNDATASIZE; BLOBHASH; BLOBBASEFEE; PARAM; RETPC_PARAM; INITIAL_FMP; DLOAD]` by simp[] >>
      drule_all ru_drop_core_environment_data >> simp[]) >>
  `MEM i.inst_opcode [MSTORE; MSTORE8; MCOPY; CALLDATACOPY; CODECOPY; EXTCODECOPY;
    RETURNDATACOPY; DLOADBYTES]` by fs[MEM] >>
  drule_all ru_drop_core_memory_writes_data >> simp[]
QED

(* 3h. Storage, immutables and logs.  Models: ld_joint_storage_store_step,
   ld_joint_istore_step, ld_joint_log_step, ld_joint_static_abort. *)
Theorem ru_drop_core_effects:
  ^(class_step ``[SSTORE; TSTORE; ISTORE; LOG]``)
Proof
  rpt strip_tac >> drule_all_then strip_assume_tac ru_drop_core_inputs >>
  qpat_x_assum `Ck = _` kall_tac >>
  `!op. MEM op i.inst_operands ==> (IS_SOME (eval_operand op s) <=> IS_SOME (eval_operand op t))` by
    (rpt strip_tac >> irule ld_core_operand_defined >> metis_tac[ld_active_operand_ir_var]) >>
  `s.vs_call_ctx.cc_static = t.vs_call_ctx.cc_static` by
    fs[ld_joint_core_def, ld_joint_local_fields_def] >>
  `i.inst_opcode = DJMP ==>
    s.vs_labels = t.vs_labels /\ !op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op t` by fs[MEM] >>
  `!v. ~retpc_use_ok i v` by gvs[MEM, retpc_use_ok_def] >>
  `!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn') /\ ~retpc_var fn' v` by
    metis_tac[ld_active_operand_ir_var, ld_active_operand_non_retpc] >>
  Cases_on `step_inst fuel Ck i s`
  >~ [`step_inst fuel Ck i s = Error e`]
  >- (drule_all step_inst_error_transfer >> disch_then (qspec_then `C'` mp_tac) >> simp[])
  >~ [`step_inst fuel Ck i s = Abort _ _`]
  >- (Cases_on `i.inst_opcode = ISTORE`
      >- (qpat_x_assum `step_inst fuel Ck i s = _` mp_tac >>
          simp[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_write2_def, AllCaseEqs()]) >>
      drule ld_core_static_abort >>
      disch_then (drule_at (Pat `step_inst fuel Ck i s = _`)) >>
      disch_then (qspecl_then [`fn`,`C'`] mp_tac) >>
      impl_tac >- (gvs[MEM] >> metis_tac[]) >> strip_tac >> simp[])
  >~ [`step_inst fuel Ck i s = OK _`]
  >- (rename1 `step_inst fuel Ck i s = OK s1` >>
      `i.inst_outputs = []` by gvs[MEM, inst_wf_def] >>
      `o2_ptr_ok P fn /\ i.inst_opcode <> SETFMP` by fs[EVERY_MEM, MEM] >>
      drule_all_then assume_tac ru_drop_ptr_use >>
      `?t1 ms mt as1 at1 trs trt ims imt ls lt.
        step_inst fuel C' i t = OK t1 /\
        ld_shared_agree D s.vs_call_ctx.cc_address (step_taint i s s1 tn) s1 t1 /\
        ld_memory_agree sites lo (mem_taint tn i s s1) s1.vs_memory t1.vs_memory /\
        ld_dyn_agree (dyn_floor Ck vs) (mem_taint tn i s s1) s1.vs_memory t1.vs_memory /\
        s1 = s with <|vs_memory := ms; vs_accounts := as1; vs_transient := trs;
                     vs_immutables := ims; vs_logs := ls|> /\
        t1 = t with <|vs_memory := mt; vs_accounts := at1; vs_transient := trt;
                     vs_immutables := imt; vs_logs := lt|>` by
        (Cases_on `i.inst_opcode = LOG`
         >- (`!v. MEM (Var v) i.inst_operands /\ v IN FDOM G ==> ptr_addr_only v i` by
               gvs[MEM, ptr_use_o2_ok_def, is_pointer_preserving_op_def, SUBSET_DEF] >>
             drule_all ld_joint_log_step >> disch_then (qspec_then `C'` strip_assume_tac) >>
             qexistsl_tac [`t1`,`s.vs_memory`,`t.vs_memory`,`s.vs_accounts`,`t.vs_accounts`,
                           `s.vs_transient`,`t.vs_transient`,`s.vs_immutables`,`t.vs_immutables`,
                           `s1.vs_logs`,`t1.vs_logs`] >>
             qpat_assum `step_inst fuel C' i t = OK t1` (fn th => simp[th]) >>
             conj_tac >- (qpat_assum `s1 = _` (fn th => CONV_TAC (LAND_CONV (REWR_CONV th))) >>
                          simp[venom_state_component_equality]) >>
             qpat_assum `t1 = _` (fn th => CONV_TAC (LAND_CONV (REWR_CONV th))) >>
             simp[venom_state_component_equality]) >>
         Cases_on `i.inst_opcode = ISTORE`
         >- (`MEM i (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
             `!v. MEM (Var v) i.inst_operands ==> v NOTIN fn_pv P fn` by
               (qpat_assum `o2_ptr_ok P fn` (mp_tac o SRULE[o2_ptr_ok_def]) >> metis_tac[]) >>
             `!op. MEM op i.inst_operands ==> op_prov G op = NONE` by
               (Cases >> simp[op_prov_def] >> fs[FLOOKUP_DEF, SUBSET_DEF] >> metis_tac[]) >>
             drule_all ld_joint_istore_step >> disch_then (qspec_then `C'` strip_assume_tac) >>
             qexistsl_tac [`t1`,`s1.vs_memory`,`t1.vs_memory`,`s.vs_accounts`,`t.vs_accounts`,
                           `s.vs_transient`,`t.vs_transient`,`s1.vs_immutables`,`t1.vs_immutables`,
                           `s.vs_logs`,`t.vs_logs`] >>
             qpat_assum `step_inst fuel C' i t = OK t1` (fn th => simp[th]) >>
             conj_tac >- (qpat_assum `s1 = _` (fn th => CONV_TAC (LAND_CONV (REWR_CONV th))) >>
                          simp[venom_state_component_equality]) >>
             qpat_assum `t1 = _` (fn th => CONV_TAC (LAND_CONV (REWR_CONV th))) >>
             simp[venom_state_component_equality]) >>
         `MEM i.inst_opcode [SSTORE;TSTORE]` by fs[MEM] >>
         `!op. MEM op i.inst_operands ==> op_prov G op = NONE` by
           (drule ru_drop_scalar_provenance >>
            gvs[MEM, is_pointer_preserving_op_def, mem_read_ops_def, mem_write_ops_def]) >>
         `!op. MEM op i.inst_operands ==> op_prov H op = NONE` by
           metis_tac[ld_core_scalar_no_provenance] >>
         drule_all ld_joint_storage_store_step >> disch_then (qspec_then `C'` strip_assume_tac) >>
         `s1.vs_memory = s.vs_memory /\ t1.vs_memory = t.vs_memory /\
          new_site_bytes s s1 = {}` by
           (map_every (fn q => qpat_assum q (fn th => once_rewrite_tac[th]))
              [`s1 = _`,`t1 = _`] >> simp[new_site_bytes_def, FLOOKUP_DEF, EXTENSION] >> metis_tac[]) >>
         `mem_taint tn i s s1 = tn.t_mem` by
           (gvs[MEM, mem_taint_def, step_writes_def, source_memory_write_ranges_def, range_bytes_def] >>
            namedCases_on `i.inst_operands` ["", "p rest"] >> simp[written_taint_def] >>
            namedCases_on `rest` ["", "q rest2"] >> simp[] >>
            namedCases_on `rest2` ["", "r rest3"] >> simp[] >>
            Cases_on `rest3` >> simp[]) >>
         qexistsl_tac [`t1`,`s.vs_memory`,`t.vs_memory`,`s1.vs_accounts`,`t1.vs_accounts`,
                       `s1.vs_transient`,`t1.vs_transient`,`s.vs_immutables`,`t.vs_immutables`,
                       `s.vs_logs`,`t.vs_logs`] >>
         qpat_assum `step_inst fuel C' i t = OK t1` (fn th => fs[th, ld_joint_core_def]) >>
         conj_tac >>
         FIRST [qpat_assum `s1 = _` (fn th => CONV_TAC (LAND_CONV (REWR_CONV th))),
                qpat_assum `t1 = _` (fn th => CONV_TAC (LAND_CONV (REWR_CONV th)))] >>
         simp[venom_state_component_equality]) >>
      qpat_x_assum `step_inst fuel C' i t = OK t1` (fn th => simp[th]) >>
      `step_prov PG G i s1 = G /\ occurrence_step a HP H i s1 = H` by
        gvs[MEM, step_prov_def, occurrence_step_def, set_prov_def, DRESTRICT_UNIV] >>
      `(step_taint i s s1 tn).t_var = tn.t_var /\
       (step_taint i s s1 tn).t_mem = mem_taint tn i s s1` by
        simp[step_taint_def, set_var_taint_def, DRESTRICT_UNIV] >>
      gvs[ld_joint_core_def, ld_joint_local_fields_def, ld_env_agree_def, op_taint_def]) >>
  qpat_x_assum `step_inst fuel Ck i s = _` mp_tac >>
  gvs[MEM, step_inst_non_invoke] >>
  asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
  simp[exec_write2_def, AllCaseEqs()]
QED

(* 3i. External calls and creations.  Models: ld_joint_call_next,
   ld_joint_delegatecall_next, ld_joint_create_next, ld_joint_create_abort,
   ld_joint_static_abort. *)
Theorem ru_drop_external_return_memory[local]:
  ld_joint_core fl lo D owners B H G sites func tn s t /\
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL] /\
  source_memory_write_ranges i s = [(ro,rs)] /\
  s1.vs_allocas = s.vs_allocas /\ s1.vs_fmp = s.vs_fmp /\
  s1.vs_memory = (write_memory_with_expansion ro (TAKE rs s1.vs_returndata) s).vs_memory /\
  t1.vs_memory = (write_memory_with_expansion ro' (TAKE rs s1.vs_returndata) t).vs_memory /\
  (rs = 0 \/ (ro = ro' /\ (ro+rs <= lo \/ fl <= ro)) \/
   (?id b c z j. FLOOKUP sites id = SOME (b,c,z) /\ j+rs <= z /\
                 ro = b+j /\ ro' = c+j)) ==>
  ld_memory_agree sites lo (step_taint i s s1 tn).t_mem s1.vs_memory t1.vs_memory /\
  ld_dyn_agree fl (step_taint i s s1 tn).t_mem s1.vs_memory t1.vs_memory
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `(step_taint i s s1 tn).t_mem =
     tn.t_mem DIFF {a | ro <= a /\ a < ro + LENGTH (TAKE rs s1.vs_returndata)}` by
    (irule ld_external_return_mem_taint >> simp[]) >>
  qpat_x_assum `ld_joint_core _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o SRULE[ld_joint_core_def]) >>
  `LENGTH (TAKE rs s1.vs_returndata) = MIN rs (LENGTH s1.vs_returndata)` by
    (Cases_on `rs <= LENGTH s1.vs_returndata` >> gvs[LENGTH_TAKE_EQ, arithmeticTheory.MIN_DEF]) >>
  simp[] >>
  conj_tac
  >- (drule_at (Pat `ld_joint_geometry _ _ _ _`) ld_memory_agree_return_buffer >>
      disch_then (qspecl_then [`t`,`s`,`rs`,`ro'`,`ro`,`tn.t_mem`,
                              `MIN rs (LENGTH s1.vs_returndata)`,`fl`,`s1.vs_returndata`] mp_tac) >>
      simp[] >> impl_tac
      >- (qpat_x_assum `rs = 0 \/ _` strip_assume_tac
          >- simp[]
          >- (disj2_tac >> disj1_tac >> simp[arithmeticTheory.MIN_DEF] >> rw[] >> decide_tac)
          >- gvs[] >>
          disj2_tac >> disj2_tac >> disj1_tac >>
          qexistsl_tac [`id`,`b`,`c`,`z`,`j`] >>
          simp[arithmeticTheory.MIN_DEF] >> rw[] >> decide_tac) >>
      simp[]) >>
  irule ld_dyn_agree_return_buffer >> simp[] >>
  rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >>
  gvs[] >> fs[ld_dyn_floor_ok_def] >>
  `b+z <= fl /\ c+z <= fl` by metis_tac[] >>
  rpt disj2_tac >> simp[arithmeticTheory.MIN_DEF] >> rw[] >> decide_tac
QED

Theorem ru_drop_external_update[local]:
  ld_joint_core (dyn_floor C vs) lo D (a::MAP (\u. u.of_owner) U) B H G sites func tn s t /\
  occurrence_annotation_ok (dyn_floor C vs) n a U B HP H stk PG G s /\
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  step_inst fuel C i s = OK s1 /\ i.inst_outputs = [out] /\
  s1.vs_vars = s.vs_vars |+ (out,w) /\ t1.vs_vars = t.vs_vars |+ (out,w) /\
  ld_joint_local_fields s1 t1 /\ s1.vs_returndata = t1.vs_returndata /\
  ld_shared_agree D s1.vs_call_ctx.cc_address (step_taint i s s1 tn) s1 t1 /\
  ld_memory_agree sites lo (step_taint i s s1 tn).t_mem s1.vs_memory t1.vs_memory /\
  ld_dyn_agree (dyn_floor C vs) (step_taint i s s1 tn).t_mem s1.vs_memory t1.vs_memory ==>
  ld_joint_core (dyn_floor C vs) lo D (a::MAP (\u. u.of_owner) U) B
    (occurrence_step a HP H i s1) (step_prov PG G i s1) sites func
    (step_taint i s s1 tn) s1 t1
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `ld_joint_core _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o SRULE[ld_joint_core_def]) >>
  simp[ld_joint_core_def] >>
  conj_tac
  >- (drule occurrence_annotation_next >>
      disch_then (qspecl_then [`s1`,`i`,`s.vs_inst_idx`,`fuel`,`C`] mp_tac) >>
      gvs[MEM, occurrence_sites_step_def, occurrence_annotation_ok_def]) >>
  `occurrence_out a HP H i s1 = NONE` by gvs[MEM, occurrence_out_def, out_prov_def] >>
  `out_taint tn i s = {}` by metis_tac[ld_external_clean_output, MEM] >>
  drule_all ld_env_external_clean_update >> simp[]
QED

Theorem ru_drop_core_external:
  ^(class_step ``[CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]``)
Proof
  rpt strip_tac >> drule_all_then strip_assume_tac ru_drop_core_inputs >>
  `s.vs_call_ctx = t.vs_call_ctx /\ ld_joint_local_fields s t` by
    fs[ld_joint_core_def, ld_joint_local_fields_def] >>
  `s.vs_call_ctx.cc_static = t.vs_call_ctx.cc_static` by simp[] >>
  `!v. ~retpc_use_ok i v` by gvs[MEM, retpc_use_ok_def] >>
  `!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn') /\ ~retpc_var fn' v` by
    metis_tac[ld_active_operand_ir_var, ld_active_operand_non_retpc] >>
  `!op. MEM op i.inst_operands ==> (IS_SOME (eval_operand op s) <=> IS_SOME (eval_operand op t))` by
    (rpt strip_tac >> irule ld_core_operand_defined >> metis_tac[]) >>
  `i.inst_opcode = DJMP ==>
    s.vs_labels = t.vs_labels /\ !op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op t` by
    fs[MEM] >>
  `taint_within_upto F D (SUC (LENGTH vs.vs_gas_readings)) Ck vs /\
    gas_cut (SUC (LENGTH vs.vs_gas_readings)) vs s` by
    fs[src_inv_of_def, taint_within_upto_whole, gas_cut_whole] >>
  `!v. MEM (Var v) i.inst_operands /\ v IN FDOM G ==> ptr_addr_only v i` by
    (`o2_ptr_ok P fn /\ i.inst_opcode <> SETFMP` by fs[EVERY_MEM, MEM] >>
     drule_all_then assume_tac ru_drop_ptr_use >>
     gvs[MEM, ptr_use_o2_ok_def, is_pointer_preserving_op_def, SUBSET_DEF]) >>
  qpat_x_assum `!v. _ ==> ptr_addr_only v i` (assume_tac o SRULE[ptr_addr_only_def]) >>
  Cases_on `step_inst fuel Ck i s`
  >~ [`step_inst fuel Ck i s = Error e`]
  >- (drule_all step_inst_error_transfer >> disch_then (qspec_then `C'` mp_tac) >> simp[ld_joint_local_fields_def])
  >~ [`step_inst fuel Ck i s = Abort _ _`]
  >- (rename1 `step_inst fuel Ck i s = Abort reason s1` >>
      Cases_on `MEM i.inst_opcode [CREATE;CREATE2]`
      >- (`!v. MEM (Var v) i.inst_operands /\ v IN FDOM G ==>
               FILTER ($= (Var v)) i.inst_operands = [Var v] /\
               ?ops. mem_read_ops i = SOME ops /\ ops.iao_ofst = Var v` by
            (gvs[Excl "FILTER", MEM, mem_write_ops_def] >> metis_tac[]) >>
          drule_all ld_joint_create_abort >> disch_then (qspec_then `C'` mp_tac) >> strip_tac >> simp[]) >>
      `MEM i.inst_opcode [SSTORE;TSTORE;LOG;SELFDESTRUCT;CALL;STATICCALL;DELEGATECALL]` by fs[MEM] >>
      drule ld_core_static_abort >>
      disch_then (qspecl_then [`s1`,`reason`,`i`,`fuel`,`fn`,`C'`,`Ck`] mp_tac) >>
      impl_tac >- metis_tac[] >> strip_tac >> simp[])
  >~ [`step_inst fuel Ck i s = OK _`]
  >- (rename1 `step_inst fuel Ck i s = OK s1` >>
      `occurrence_annotation_ok (dyn_floor Ck vs) n a U B HP H stk PG G s` by fs[drop_boundary_def] >>
      Cases_on `MEM i.inst_opcode [CREATE;CREATE2]`
      >- (drule_all ld_joint_create_execute >>
          disch_then (qspec_then `C'` mp_tac) >> strip_tac >>
          qpat_x_assum `step_inst fuel C' i t = OK target` (fn th => simp[th]) >>
          `s1.vs_vars = s.vs_vars |+ (out,w) /\ target.vs_vars = t.vs_vars |+ (out,w) /\
            s1.vs_memory = s.vs_memory /\ target.vs_memory = t.vs_memory /\
            s1.vs_returndata = target.vs_returndata /\ ld_joint_local_fields s1 target /\
            s1.vs_call_ctx = s.vs_call_ctx /\ s1.vs_allocas = s.vs_allocas /\ s1.vs_fmp = s.vs_fmp` by
            (simp[update_var_def, ld_joint_local_fields_def] >>
             qpat_x_assum `r = _` (fn th => once_rewrite_tac[th]) >>
             fs[ld_joint_local_fields_def]) >>
          `(step_taint i s s1 tn).t_mem = tn.t_mem` by
            (irule ld_create_mem_taint >> simp[]) >>
          `ld_memory_agree sites lo (step_taint i s s1 tn).t_mem s1.vs_memory target.vs_memory /\
            ld_dyn_agree (dyn_floor Ck vs) (step_taint i s s1 tn).t_mem s1.vs_memory target.vs_memory /\
            ld_shared_agree D s1.vs_call_ctx.cc_address (step_taint i s s1 tn) s1 target` by
            (qpat_assum `ld_joint_core _ _ _ _ _ _ _ _ _ _ s t`
               (map_every assume_tac o CONJUNCTS o SRULE[ld_joint_core_def]) >>
             map_every (fn q => qpat_assum q (fn th => rewrite_tac[th]))
               [`(step_taint i s s1 tn).t_mem = tn.t_mem`, `s1.vs_memory = s.vs_memory`,
                `target.vs_memory = t.vs_memory`, `s1.vs_call_ctx = s.vs_call_ctx`] >>
             rpt conj_tac >> first_assum ACCEPT_TAC) >>
          drule_all ru_drop_external_update >> simp[]) >>
      `MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL]` by fs[MEM] >>
      `?out w s' t' ro ro' rs.
          i.inst_outputs = [out] /\ s1 = update_var out w s' /\
          step_inst fuel C' i t = OK (update_var out w t') /\
          ld_shared_agree D s.vs_call_ctx.cc_address (step_taint i s s1 tn)
            s1 (update_var out w t') /\
          source_memory_write_ranges i s = [(ro,rs)] /\
          (rs = 0 \/ (ro = ro' /\ (ro+rs <= lo \/ dyn_floor Ck vs <= ro)) \/
            (?id b c z j. FLOOKUP sites id = SOME (b,c,z) /\ j+rs <= z /\
                          ro = b+j /\ ro' = c+j)) /\
          s'.vs_allocas = s.vs_allocas /\ s'.vs_fmp = s.vs_fmp /\
          ld_joint_local_fields s' t' /\
          s'.vs_vars = s.vs_vars /\ t'.vs_vars = t.vs_vars /\
          s'.vs_returndata = t'.vs_returndata /\
          s'.vs_call_ctx = s.vs_call_ctx /\
          s'.vs_memory = (write_memory_with_expansion ro (TAKE rs s'.vs_returndata) s).vs_memory /\
          t'.vs_memory = (write_memory_with_expansion ro' (TAKE rs s'.vs_returndata) t).vs_memory` by (
        Cases_on `i.inst_opcode = DELEGATECALL`
        >- (drule_all ld_joint_delegatecall_execute >>
            disch_then (qspec_then `C'` mp_tac) >> strip_tac >>
            qexistsl_tac [`out`,`w`,`r1`,`r2`,`ro`,`ro'`,`rs`] >> simp[] >>
            map_every (fn q => qpat_x_assum q (fn th => once_rewrite_tac[th]))
              [`r2 = _`,`r1 = _`] >>
            fs[ld_joint_local_fields_def] >>
            rpt disj2_tac >> qexistsl_tac [`id`,`b`,`c`,`z`,`j`] >> simp[]) >>
        `MEM i.inst_opcode [CALL;STATICCALL]` by fs[MEM] >>
        drule_all ld_joint_call_execute >>
        disch_then (qspec_then `C'` mp_tac) >> strip_tac >>
        qpat_assum `consume_call_outcome _ _ _ s = _` (strip_assume_tac o MATCH_MP ld_consume_call_shape) >>
        qpat_assum `consume_call_outcome _ _ _ t = _` (strip_assume_tac o MATCH_MP ld_consume_call_shape) >>
        qexistsl_tac [`out`,`w`,`r1`,`r2`,`w2n ro`,`w2n ro'`,`w2n rs`] >> simp[] >>
        map_every (fn q => qpat_x_assum q (fn th => once_rewrite_tac[th]))
          [`r2 = _`,`r1 = _`] >>
        fs[ld_joint_local_fields_def] >>
        rpt disj2_tac >> qexistsl_tac [`id`,`b`,`c`,`z`,`j`] >> simp[]) >>
      qpat_x_assum `step_inst fuel C' i t = OK _` (fn th => simp[th]) >>
      `ld_memory_agree sites lo (step_taint i s s1 tn).t_mem s1.vs_memory
          (update_var out w t').vs_memory /\
        ld_dyn_agree (dyn_floor Ck vs) (step_taint i s s1 tn).t_mem s1.vs_memory
          (update_var out w t').vs_memory` by
        (irule ru_drop_external_return_memory >> simp[update_var_def] >> metis_tac[update_var_def]) >>
      `s1.vs_vars = s.vs_vars |+ (out,w) /\
        (update_var out w t').vs_vars = t.vs_vars |+ (out,w) /\
        ld_joint_local_fields s1 (update_var out w t') /\
        s1.vs_returndata = (update_var out w t').vs_returndata /\
        s1.vs_call_ctx = s.vs_call_ctx /\ s1.vs_allocas = s.vs_allocas /\ s1.vs_fmp = s.vs_fmp` by
        fs[update_var_def, ld_joint_local_fields_def] >>
      `ld_shared_agree D s1.vs_call_ctx.cc_address (step_taint i s s1 tn) s1 (update_var out w t')` by
        metis_tac[] >>
      drule_all ru_drop_external_update >> simp[]) >>
  qpat_x_assum `step_inst fuel Ck i s = _` mp_tac >>
  gvs[MEM, step_inst_non_invoke, Excl "FILTER"] >>
  asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
  simp[exec_ext_call_def, exec_delegatecall_def, exec_create_def, AllCaseEqs()]
QED

Theorem ru_drop_restore_operand[local]:
  ^drop_input /\ ^lo_facts /\ ^core_premises /\ i.inst_opcode = SETFMP ==>
  ?v. i.inst_operands = [Var v] /\ i.inst_outputs = [] /\
      FLOOKUP H v = NONE /\ op_taint tn (Var v) = {} /\
      eval_operand (Var v) s = eval_operand (Var v) t
Proof
  strip_tac >> drule_all_then strip_assume_tac ru_drop_core_inputs >>
  `o2_ptr_ok P fn` by fs[EVERY_MEM] >>
  `MEM i (fn_insts fn)` by metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  `pre_fmp_syntax_ok fn` by (fs[o2_ptr_ok_def] >> metis_tac[]) >>
  drule_all pre_fmp_syntax_ok_restore >> strip_tac >>
  `occ_frame_reachable vs Ck stk PG G tn fn i s n a U B HP H` by
    fs[drop_boundary_def] >>
  `FLOOKUP H v = NONE` by
    (drule occ_frame_unique_dalloca_unselected >> strip_tac >> metis_tac[]) >>
  `op_taint tn (Var v) = {}` by gvs[ptr_state_ok_def, taint_ok_def] >>
  `!w. ~retpc_use_ok i w` by simp[retpc_use_ok_def] >>
  qexists_tac `v` >> simp[] >>
  irule ld_core_operand_clean >>
  simp[op_prov_def] >>
  metis_tac[ld_active_operand_ir_var, ld_active_operand_non_retpc, MEM]
QED

(* 3j. The frame pointer.  Models: ld_joint_dalloca_next_static,
   ld_joint_restore_next. *)
Theorem ru_drop_core_frame_pointer:
  ^(class_step ``[DALLOCA; SETFMP]``)
Proof
  rpt strip_tac >> drule_all_then strip_assume_tac ru_drop_core_inputs >>
  `!op. MEM op i.inst_operands ==>
    (IS_SOME (eval_operand op s) <=> IS_SOME (eval_operand op t))` by
    (rpt strip_tac >> irule ld_core_operand_defined >>
     metis_tac[ld_active_operand_ir_var]) >>
  `s.vs_call_ctx.cc_static = t.vs_call_ctx.cc_static` by
    fs[ld_joint_core_def, ld_joint_local_fields_def] >>
  `i.inst_opcode = DJMP ==>
    s.vs_labels = t.vs_labels /\ !op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op t` by
    fs[MEM] >>
  Cases_on `step_inst fuel Ck i s`
  >~ [`step_inst fuel Ck i s = Error _`]
  >- (drule_all step_inst_error_transfer >> disch_then (qspec_then `C'` mp_tac) >> simp[])
  >~ [`step_inst fuel Ck i s = OK _`]
  >- (rename1 `step_inst fuel Ck i s = OK s1` >>
      Cases_on `i.inst_opcode = SETFMP`
      >- (drule_all ru_drop_restore_operand >> strip_tac >>
          drule_all ld_joint_restore_step >>
          disch_then (qspecl_then [`a`,`PG`,`HP`,`C'`] strip_assume_tac) >> gvs[]) >>
      `i.inst_opcode = DALLOCA` by fs[MEM] >>
      `o2_ptr_ok P fn` by fs[EVERY_MEM] >>
      drule_all_then assume_tac ru_drop_ptr_use >>
      `!v. ~retpc_use_ok i v` by simp[retpc_use_ok_def] >>
      `!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn') /\ ~retpc_var fn' v` by
        metis_tac[ld_active_operand_ir_var, ld_active_operand_non_retpc] >>
      `!op. MEM op i.inst_operands ==> op_prov G op = NONE` by
        (drule ru_drop_scalar_provenance >>
         gvs[mem_read_ops_def, mem_write_ops_def, is_pointer_preserving_op_def, MEM]) >>
      `!op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op t` by
        (drule ld_core_scalar_operands_clean >>
         disch_then (drule_at (Pat `ptr_state_ok _ _ _ _ _ _`)) >>
         gvs[taint_ok_def] >> metis_tac[]) >>
      `dyn_floor Ck vs <= w2n s.vs_fmp` by
        (`ctx_has_dalloca Ck` by
          (simp[ctx_has_dalloca_def, EXISTS_MEM] >>
           metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts]) >>
         `allocas_below_fmp s` by
           (fs[ptr_discipline_of_run_ok, ptr_run_ok_def] >> metis_tac[]) >>
         `s.vs_initial_fmp = vs.vs_initial_fmp` by
           metis_tac[ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp] >>
         fs[dyn_floor_def, allocas_below_fmp_def]) >>
      `occurrence_env_ok (dyn_floor Ck vs) B (a::MAP (\u. u.of_owner) U)
         (occurrence_step a HP H i s1) (step_prov PG G i s1)` by
        (`occurrence_annotation_ok (dyn_floor Ck vs) n a U B HP H stk PG G s` by
          fs[drop_boundary_def] >>
         drule occurrence_annotation_next >>
         disch_then (qspecl_then [`s1`,`i`,`s.vs_inst_idx`,`fuel`,`Ck`] mp_tac) >>
         simp[occurrence_sites_step_def, occurrence_annotation_ok_def]) >>
      drule_all ld_joint_dalloca_step >>
      disch_then (qspec_then `C'` strip_assume_tac) >> gvs[]) >>
  gvs[MEM, step_inst_non_invoke] >>
  stepInstBaseLib.with_opcode_clause (fn ths => gvs(ths @ [AllCaseEqs()]))
QED

(* 3k. The general step over ld_joint_core: every instruction that neither
   ends a block, calls nor allocates.  From 3a to 3j by cases. *)
Theorem ru_drop_core_next:
  ^(core_step ``~is_terminator i.inst_opcode /\ i.inst_opcode <> ALLOCA`` core_kept)
Proof
  rpt strip_tac >>
  `active_inst fn i s` by
    metis_tac[frame_reachable_while_unrestricted,
              o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  drule_all_then assume_tac ru_drop_core_excluded >>
  `MEM i.inst_opcode [ASSIGN; ADD; SUB; MUL; Div; SDIV; Mod; SMOD; Exp; ADDMOD; MULMOD;
      EQ; LT; GT; SLT; SGT; ISZERO; AND; OR; XOR; NOT; SHL; SHR; SAR; SIGNEXTEND; BYTE; OFFSET] \/
    MEM i.inst_opcode [CALLER; ADDRESS; CALLVALUE; ORIGIN; GASPRICE; GAS; GASLIMIT; COINBASE;
      TIMESTAMP; NUMBER; PREVRANDAO; CHAINID; SELFBALANCE; BALANCE; BLOCKHASH;
      BASEFEE; CALLDATALOAD; CALLDATASIZE; CODESIZE; EXTCODESIZE; EXTCODEHASH;
      RETURNDATASIZE; BLOBHASH; BLOBBASEFEE; PARAM; RETPC_PARAM; INITIAL_FMP] \/
    MEM i.inst_opcode [NOP; ASSERT; ASSERT_UNREACHABLE] \/
    MEM i.inst_opcode [MLOAD; ILOAD; SHA3; SLOAD; TLOAD] \/
    MEM i.inst_opcode [MSTORE; MSTORE8; MCOPY; CALLDATACOPY; CODECOPY; EXTCODECOPY; RETURNDATACOPY] \/
    MEM i.inst_opcode [DLOAD; DLOADBYTES] \/
    MEM i.inst_opcode [SSTORE; TSTORE; ISTORE; LOG] \/
    MEM i.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] \/
    MEM i.inst_opcode [DALLOCA; SETFMP]` by
    (Cases_on `i.inst_opcode` >> fs[MEM, is_terminator_def]) >>
  pop_assum strip_assume_tac >>
  MAP_FIRST (fn th => drule_all th >> disch_then MATCH_ACCEPT_TAC)
    [ru_drop_core_values, ru_drop_core_environment, ru_drop_core_asserts,
     ru_drop_core_reads, ru_drop_core_memory_writes, ru_drop_core_data,
     ru_drop_core_effects, ru_drop_core_external, ru_drop_core_frame_pointer]
QED

Theorem ru_drop_advance_control[local]:
  wf_function fn /\ active_inst fn i s /\ MEM i (fn_insts fn') /\
  drop_control fn fn' s t /\ ~is_terminator i.inst_opcode /\
  step_inst fuel C i s = OK s1 /\ step_inst fuel C' i t = OK t1 ==>
  ?next. active_inst fn next (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
    drop_control fn fn' (s1 with vs_inst_idx := SUC s.vs_inst_idx)
      (t1 with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >>
  qpat_assum `~is_terminator i.inst_opcode` (fn nt =>
    map_every (fn q => qpat_assum q (fn st =>
      strip_assume_tac (MATCH_MP (SPEC_ALL step_preserves_control_flow) (CONJ st nt))))
      [`step_inst fuel C i s = OK s1`,`step_inst fuel C' i t = OK t1`]) >>
  drule_all ld_nonterminator_successor >> strip_tac >>
  qexists_tac `inst2` >> asm_rewrite_tac[] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  imp_res_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  gvs[get_instruction_def, AllCaseEqs()] >>
  mp_tac (Q.INST [`func` |-> `fn`, `target` |-> `fn'`, `inst` |-> `EL s.vs_inst_idx bb.bb_instructions`]
    (SPEC_ALL drop_control_next)) >>
  simp[drop_control_def] >> metis_tac[]
QED

Theorem ru_drop_core_advance[local]:
  occ_frame_reachable vs C stk PG G tn fn i s n a U B HP H /\
  occurrence_annotation_ok (dyn_floor C vs) n a U B HP H stk PG G s /\
  wf_function fn /\ active_inst fn i s /\ MEM i (fn_insts fn') /\
  drop_control fn fn' s t /\ ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  (i.inst_opcode = DALLOCA ==> dyn_floor C vs <= w2n s.vs_fmp) /\
  ((i.inst_opcode = ADD \/ i.inst_opcode = SUB) ==>
    !o1 o2. i.inst_operands = [o1;o2] ==> op_prov G o1 = NONE \/ op_prov G o2 = NONE) /\
  step_inst fuel C i s = OK s1 /\ step_inst fuel C' i t = OK t1 /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\ unused_alloca_drop fn fn' /\
  drop_saved C' sites' lo U stk ts /\
  SORTED (\x y. y.vs_alloca_next <= x.vs_alloca_next) (t1::ts) /\
  ld_params_agree sites' HP s1 t1 /\
  ld_joint_allocas sites' (FEMPTY : (num # num) |-> num # num) a fn' t1 /\
  (!aid b z. MEM aid (fn_ir_inst_ids fn') /\ FLOOKUP s1.vs_allocas aid = SOME (b,z) ==>
      ?c. FLOOKUP sites' (a,aid) = SOME (b,c,z)) /\
  (!aid b c z. FLOOKUP sites' (a,aid) = SOME (b,c,z) ==>
       b+z <= s1.vs_alloca_next /\ c+z <= t1.vs_alloca_next) /\
  lo <= t1.vs_alloca_next /\ t1.vs_alloca_next <= s1.vs_alloca_next /\
  s1.vs_alloca_next < dimword (:256) /\
  ld_joint_core (dyn_floor C vs) lo D (a::MAP (\u. u.of_owner) U)
      (occurrence_sites_step a B i s1) (occurrence_step a HP H i s1)
      (step_prov PG G i s1) sites' fn' (step_taint i s s1 tn) s1 t1 ==>
  ?next. active_inst fn next (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
    drop_boundary vs C C' lo D stk PG (step_prov PG G i s1) (step_taint i s s1 tn)
      fn next (s1 with vs_inst_idx := SUC s.vs_inst_idx)
      (t1 with vs_inst_idx := SUC t.vs_inst_idx)
      n a U (occurrence_sites_step a B i s1) HP (occurrence_step a HP H i s1) sites' ts
Proof
  strip_tac >> drule_all ru_drop_advance_control >> strip_tac >>
  drule_all occ_frame_reachable_next >> strip_tac >>
  drule_all occurrence_annotation_next >>
  disch_then (qspec_then `SUC s.vs_inst_idx` assume_tac) >>
  qexists_tac `next` >>
  simp[drop_boundary_def, drop_frame_def] >>
  map_every (fn q => qpat_assum q (mp_tac o REWRITE_RULE
    [ld_joint_core_def, ld_joint_allocas_def, ld_params_agree_def, sortingTheory.SORTED_DEF]))
    [`ld_joint_core _ _ _ _ _ _ _ _ _ _ s1 t1`,`ld_joint_allocas _ _ _ _ t1`,
     `ld_params_agree _ _ s1 t1`,`SORTED _ (t1::ts)`] >>
  simp[ld_joint_core_def, ld_joint_allocas_def, ld_params_agree_def, sortingTheory.SORTED_DEF,
       ld_env_agree_def, ld_joint_local_fields_def, ld_shared_agree_def] >> rpt strip_tac >> gvs[] >> res_tac >> gvs[] >>
  Cases_on `ts` >> fs[sortingTheory.SORTED_DEF]
QED

Theorem ru_drop_saved_extend[local]:
  !U stk ts. drop_saved C' sites lo U stk ts /\
    (a,aid) NOTIN FDOM sites /\ ~MEM a (MAP (\u. u.of_owner) U) ==>
    drop_saved C' (sites |+ ((a,aid),(b,c,z))) lo U stk ts
Proof
  Induct >> simp[drop_saved_def] >> rpt strip_tac >> gvs[] >>
  conj_tac
  >- (fs[drop_frame_def, ld_joint_allocas_def, ld_params_agree_def, FLOOKUP_UPDATE] >>
      rpt strip_tac >> res_tac >> metis_tac[ld_value_agree_extend]) >>
  fs[ld_env_agree_def] >> rpt strip_tac >>
  metis_tac[ld_value_agree_extend]
QED

Theorem ru_drop_alloca_fields[local]:
  i.inst_opcode = ALLOCA /\ i.inst_operands = [Lit amount] /\ i.inst_outputs = [out] /\
  step_inst fuel C i s = OK s1 ==>
  ld_joint_local_fields s s1 /\ s1.vs_memory = s.vs_memory /\
  s1.vs_params = s.vs_params /\ s1.vs_returndata = s.vs_returndata /\
  s1.vs_current_bb = s.vs_current_bb /\ s1.vs_prev_bb = s.vs_prev_bb /\
  s1.vs_inst_idx = s.vs_inst_idx /\
  s1.vs_accounts = s.vs_accounts /\ s1.vs_transient = s.vs_transient /\
  s1.vs_immutables = s.vs_immutables /\ s1.vs_logs = s.vs_logs /\
  s1.vs_pending_deletions = s.vs_pending_deletions /\ s1.vs_outcomes = s.vs_outcomes /\
  s1.vs_requests = s.vs_requests /\ s1.vs_gas_readings = s.vs_gas_readings /\
  (step_taint i s s1 tn).t_stor = tn.t_stor /\
  (step_taint i s s1 tn).t_trans = tn.t_trans /\
  (step_taint i s s1 tn).t_imm = tn.t_imm
Proof
  strip_tac >> drule_all lower_dload_step_alloca >> strip_tac >>
  gvs[exec_alloca_def, AllCaseEqs(), update_var_def, ld_joint_local_fields_def,
      step_taint_def, store_taint_def, adopt_reset_def, imm_taint_def]
QED

Theorem ru_drop_alloca_pair:
  ^drop_input /\ ^lo_facts /\ ^core_premises /\ i.inst_opcode = ALLOCA /\
  step_inst fuel Ck i s = OK s1 ==>
  ?t1 sites'. step_inst fuel C' i t = OK t1 /\
    sites SUBMAP sites' /\ FDOM sites' SUBSET (a,i.inst_id) INSERT FDOM sites /\
    ld_joint_core (dyn_floor Ck vs) lo D (a::MAP (\u. u.of_owner) U)
      (occurrence_sites_step a B i s1) (occurrence_step a HP H i s1)
      (step_prov PG G i s1) sites' fn' (step_taint i s s1 tn) s1 t1 /\
    drop_saved C' sites' lo U stk ts /\
    SORTED (\x y. y.vs_alloca_next <= x.vs_alloca_next) (t1::ts) /\
    drop_frame sites' lo a fn fn' HP s1 t1
Proof
  strip_tac >> drule_all_then strip_assume_tac ru_drop_core_inputs >>
  `wf_function fn /\ (!nm g. lookup_function nm Ck.ctx_functions = SOME g ==> wf_function g)` by
    (drule_all ru_drop_statics >>
     simp[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
     metis_tac[lookup_function_MEM]) >>
  `?amount out. i.inst_operands = [Lit amount] /\ i.inst_outputs = [out]` by
    (qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def, LENGTH_EQ_NUM_compute] >> metis_tac[]) >>
  `MEM i.inst_id (fn_ir_inst_ids fn')` by
    (qpat_assum `MEM i (fn_insts fn')` (strip_assume_tac o REWRITE_RULE [fn_insts_def,fn_insts_blocks_MEM]) >>
     simp[fn_ir_inst_ids_def,block_ir_inst_ids_def,MEM_FLAT,MEM_MAP] >>
     qexists_tac `MAP (\j. j.inst_id) bb.bb_instructions` >> simp[MEM_MAP] >> metis_tac[]) >>
  qhdtm_assum `drop_boundary` (strip_assume_tac o REWRITE_RULE [drop_boundary_def]) >>
  `target:ir_function = fn'` by fs[] >> pop_assum SUBST_ALL_TAC >>
  `mem_inv dload_headroom_ok Ck vs` by fs[src_inv_of_def] >>
  `s1.vs_alloca_next < dimword (:256)` by
    (drule_all ld_occurrence_alloca_headroom >> simp[] >> decide_tac) >>
  `occurrence_allocas_ok B a s /\ ~MEM a (MAP (\u. u.of_owner) U)` by
    fs[occurrence_annotation_ok_def] >>
  `!id b c z. FLOOKUP sites id = SOME (b,c,z) ==> FLOOKUP B id = SOME (b,z)` by
    fs[ld_joint_core_def] >>
  drule_all drop_retained_alloca_lookup >> strip_tac >>
  `ld_env_agree sites fn' H tn s t /\ ld_memory_agree sites lo tn.t_mem s.vs_memory t.vs_memory /\
    lo <= t.vs_alloca_next /\ t.vs_alloca_next <= s.vs_alloca_next` by
    fs[drop_frame_def, ld_joint_core_def] >>
  `~is_terminator i.inst_opcode` by simp[is_terminator_def] >>
  Cases_on `FLOOKUP s.vs_allocas i.inst_id`
  >- suspend "fresh" >>
  PairCases_on `x` >>
  `?c. FLOOKUP t.vs_allocas i.inst_id = SOME (c,x1) /\
       FLOOKUP sites (a,i.inst_id) = SOME (x0,c,x1)` by metis_tac[] >>
  mp_tac (Q.INST [`inst` |-> `i`, `target` |-> `fn'`, `b` |-> `x0`, `z` |-> `x1`,
    `C` |-> `Ck`] (SPEC_ALL drop_alloca_repeated_step)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `sp` (qx_choose_then `t1` strip_assume_tac)) >>
  `sp:venom_state = s1` by fs[] >> pop_assum SUBST_ALL_TAC >>
  suspend "repeated"
QED

Resume ru_drop_alloca_pair[fresh]:
  `FLOOKUP B (a,i.inst_id) = NONE` by fs[occurrence_allocas_ok_def] >>
  `(a,i.inst_id) NOTIN FDOM sites` by
    (strip_tac >>
     `?b c z. FLOOKUP sites (a,i.inst_id) = SOME (b,c,z)` by
       (simp[FLOOKUP_DEF] >> Cases_on `sites ' (a,i.inst_id)` >> simp[] >>
        Cases_on `r` >> simp[]) >>
     `FLOOKUP B (a,i.inst_id) = SOME (b,z)` by res_tac >> gvs[]) >>
  `FLOOKUP t.vs_allocas i.inst_id = NONE` by metis_tac[] >>
  qabbrev_tac `sites1 = sites |+ ((a,i.inst_id),(s.vs_alloca_next,t.vs_alloca_next,w2n amount))` >>
  mp_tac (Q.INST [`inst` |-> `i`, `target` |-> `fn'`, `C` |-> `Ck`,
    `sites'` |-> `sites1`] (SPEC_ALL drop_alloca_fresh_step)) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp_tac bool_ss [Abbr`sites1`]]) >>
  disch_then (qx_choose_then `sp` (qx_choose_then `t1` strip_assume_tac)) >>
  `sp:venom_state = s1` by fs[] >> pop_assum SUBST_ALL_TAC >>
  `s.vs_alloca_next + w2n amount <= dyn_floor Ck vs` by
    (drule_all ld_alloca_successor_active >> strip_tac >>
     drule_all o1LowerDloadRawBridgeTheory.ld_frame_raw_reachable >> strip_tac >>
     `raw_reachable vs Ck fn inst2 (s1 with vs_inst_idx := SUC s.vs_inst_idx)` by
       metis_tac[raw_reachable_next] >>
     drule_all ld_raw_dyn_headroom >> simp[] >> decide_tac) >>
  `s.vs_alloca_next + w2n amount < dimword (:256)` by fs[] >>
  `ld_joint_geometry sites1 (FEMPTY : (num # num) |-> num # num) lo (a::MAP (\u. u.of_owner) U) /\
    ld_dyn_floor_ok (dyn_floor Ck vs) lo sites1 (FEMPTY : (num # num) |-> num # num)` by
    (drule_all (Q.INST [`bytes_n` |-> `w2n amount`] (SPEC_ALL drop_extend_geometry)) >>
     simp[Abbr`sites1`]) >>
  `occurrence_sites_step a B i s1 = B |+ ((a,i.inst_id),(s.vs_alloca_next,w2n amount))` by
    simp[occurrence_sites_step_def,FLOOKUP_UPDATE] >>
  `occurrence_env_ok (dyn_floor Ck vs) (occurrence_sites_step a B i s1)
      (a::MAP (\u. u.of_owner) U) (occurrence_step a HP H i s1) (step_prov PG G i s1)` by
    (drule occurrence_annotation_next >>
     disch_then (qspecl_then [`s1`,`i`,`s.vs_inst_idx`,`fuel`,`Ck`] mp_tac) >>
     simp[occurrence_annotation_ok_def]) >>
  map_every (fn (ctx,pre,post) =>
    mp_tac (Q.INST [`C` |-> ctx, `s` |-> pre, `s1` |-> post]
      (SPEC_ALL ru_drop_alloca_fields)) >>
    impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
    strip_tac) [(`Ck`,`s`,`s1`),(`C'`,`t`,`t1`)] >>
  `tn.t_mem SUBSET (step_taint i s s1 tn).t_mem` by
    (`exec_alloca i s amount = OK s1` by metis_tac[lower_dload_step_alloca] >>
     drule_all exec_alloca_fresh_taint >> simp[step_taint_def,SUBSET_DEF]) >>
  qexistsl_tac [`t1`,`sites1`] >> asm_rewrite_tac[] >>
  rpt conj_tac
  >- simp[Abbr`sites1`,SUBMAP_DEF,FLOOKUP_UPDATE,FLOOKUP_DEF]
  >- simp[Abbr`sites1`]
  >- (fs[ld_joint_core_def,ld_joint_local_fields_def,ld_shared_agree_def] >>
      gvs[step_taint_def] >> rpt conj_tac
      >- (simp[Abbr`sites1`,FLOOKUP_UPDATE] >> rw[] >> metis_tac[])
      >> fs[ld_dyn_agree_def,SUBSET_DEF] >> metis_tac[])
  >- simp[Abbr`sites1`,ru_drop_saved_extend]
  >- (fs[sortingTheory.SORTED_DEF] >> Cases_on `ts` >> gvs[] >> decide_tac)
  >>
     fs[drop_frame_def,drop_control_def,ld_joint_allocas_def,ld_params_agree_def] >>
     simp[Abbr`sites1`,FLOOKUP_UPDATE] >> rw[] >>
     res_tac >> gvs[] >>
     irule (Q.INST [`id` |-> `(a,i.inst_id)`] (SPEC_ALL ld_value_agree_extend)) >> simp[] >>
     qpat_assum `!j. j < LENGTH t.vs_params ==>
       ld_value_agree sites (if j < LENGTH HP then EL j HP else NONE) {}
         (EL j s.vs_params) (EL j t.vs_params)` (qspec_then `k` (fn th =>
           qpat_assum `k < LENGTH t.vs_params` (mp_tac o MP th))) >>
     IF_CASES_TAC >> gvs[]
QED

Resume ru_drop_alloca_pair[repeated]:
  `occurrence_sites_step a B i s1 = B` by
    (`FLOOKUP B (a,i.inst_id) = SOME (x0,x1)` by metis_tac[] >>
     pop_assum (fn looked =>
       simp[occurrence_sites_step_def] >> irule FUPDATE_ELIM >> mp_tac looked) >>
     Cases_on `(a,i.inst_id) IN FDOM B` >> fs[FLOOKUP_DEF]) >>
  `occurrence_env_ok (dyn_floor Ck vs) B (a::MAP (\u. u.of_owner) U)
      (occurrence_step a HP H i s1) (step_prov PG G i s1)` by
    (drule occurrence_annotation_next >>
     disch_then (qspecl_then [`s1`,`i`,`s.vs_inst_idx`,`fuel`,`Ck`] mp_tac) >>
     simp[occurrence_annotation_ok_def]) >>
  map_every (fn (ctx,pre,post) =>
    mp_tac (Q.INST [`C` |-> ctx, `s` |-> pre, `s1` |-> post]
      (SPEC_ALL ru_drop_alloca_fields)) >>
    impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
    strip_tac) [(`Ck`,`s`,`s1`),(`C'`,`t`,`t1`)] >>
  qexistsl_tac [`t1`,`sites`] >> simp[SUBSET_DEF] >>
  gvs[ld_joint_core_def, ld_joint_local_fields_def, ld_shared_agree_def, drop_frame_def,
      ld_joint_allocas_def, ld_params_agree_def, drop_control_def, step_taint_def] >>
  Cases_on `ts` >> gvs[sortingTheory.SORTED_DEF] >>
  rpt strip_tac >> res_tac >> simp[]
QED

Finalise ru_drop_alloca_pair[local]

(* 3l. A retained ALLOCA, fresh or repeated.  Cites
   drop_retained_alloca_lookup, drop_alloca_repeated_step,
   drop_alloca_fresh_step and drop_extend_geometry. *)
Theorem ru_drop_core_alloca:
  ^(core_step ``i.inst_opcode = ALLOCA`` boundary_kept)
Proof
  rpt strip_tac >> drule_all_then strip_assume_tac ru_drop_core_inputs >>
  `?s1. step_inst fuel Ck i s = OK s1` by
    (qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def,LENGTH_EQ_NUM_compute] >>
     strip_tac >> Cases_on `FLOOKUP s.vs_allocas i.inst_id` >>
     simp[step_inst_non_invoke,step_inst_base_opcode_eqs,exec_alloca_def,AllCaseEqs()] >>
     PairCases_on `x` >> simp[]) >>
  drule_all ru_drop_alloca_pair >> strip_tac >> asm_rewrite_tac[] >> simp[] >>
  `wf_function fn` by
    (drule_all ru_drop_statics >> simp[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >> metis_tac[]) >>
  `~is_terminator i.inst_opcode` by simp[is_terminator_def] >>
  qhdtm_assum `drop_boundary` (strip_assume_tac o REWRITE_RULE [drop_boundary_def]) >>
  `target:ir_function = fn'` by fs[] >> pop_assum SUBST_ALL_TAC >>
  qhdtm_assum `drop_frame` (strip_assume_tac o REWRITE_RULE [drop_frame_def]) >>
  qpat_assum `drop_frame sites' lo a fn fn' HP s1 t1`
    (strip_assume_tac o REWRITE_RULE [drop_frame_def]) >>
  mp_tac (Q.INST [`C` |-> `Ck`] (SPEC_ALL ru_drop_core_advance)) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[]]) >>
  strip_tac >> qexistsl_tac [`next`,`sites'`] >> gvs[]
QED

(* 3m. Block ends.  Models: ld_joint_branch_step, ld_joint_ret_step,
   ld_joint_halt_result, ld_joint_static_abort. *)
Theorem ru_drop_core_terminator:
  ^(core_step ``is_terminator i.inst_opcode``
     ``\s':venom_state t':venom_state.
         s'.vs_current_bb = t'.vs_current_bb /\ s'.vs_prev_bb = t'.vs_prev_bb /\
         s'.vs_halted = t'.vs_halted``)
Proof
  rpt strip_tac >> drule_all_then strip_assume_tac ru_drop_core_inputs >>
  `o2_ptr_ok P fn /\ i.inst_opcode <> SETFMP` by
    (fs[EVERY_MEM] >> metis_tac[is_terminator_def]) >>
  drule_all_then assume_tac ru_drop_ptr_use >>
  `MEM i (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `i.inst_opcode <> DRET /\ i.inst_opcode <> RETFMP` by
    (qpat_assum `o2_ptr_ok P fn` (mp_tac o SRULE[o2_ptr_ok_def]) >> metis_tac[]) >>
  `ld_joint_local_fields s t /\ s.vs_current_bb = t.vs_current_bb` by
    fs[ld_joint_core_def, drop_boundary_def, drop_frame_def, drop_control_def] >>
  `!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn')` by
    metis_tac[ld_active_operand_ir_var] >>
  `i.inst_opcode <> ASSIGN /\ i.inst_opcode <> PHI` by metis_tac[is_terminator_def] >>
  `i.inst_opcode <> RET ==>
    !v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn') /\ ~retpc_var fn' v` by
    (`i.inst_opcode <> RET ==> !v. ~retpc_use_ok i v` by gvs[retpc_use_ok_def] >>
     metis_tac[ld_active_operand_non_retpc]) >>
  `MEM i.inst_opcode [JMP;JNZ;DJMP;RET;SELFDESTRUCT] ==>
    !op. MEM op i.inst_operands ==> op_prov G op = NONE` by
    (strip_tac >> drule ru_drop_scalar_provenance >>
     gvs[MEM, is_pointer_preserving_op_def, mem_read_ops_def, mem_write_ops_def] >>
     metis_tac[]) >>
  `MEM i.inst_opcode [JMP;JNZ;DJMP] ==>
    !op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op t` by
    (strip_tac >>
     `i.inst_opcode <> RET /\ MEM i.inst_opcode [JMP;JNZ;DJMP;RET;SELFDESTRUCT]` by
       (qpat_assum `MEM i.inst_opcode [JMP;JNZ;DJMP]`
          (strip_assume_tac o REWRITE_RULE [MEM]) >> simp[MEM]) >>
     `!op. MEM op i.inst_operands ==> op_prov G op = NONE` by metis_tac[] >>
     `!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn') /\ ~retpc_var fn' v` by
       metis_tac[] >>
     drule ld_joint_branch_operands_clean >>
     disch_then (drule_at (Pat `ptr_state_ok _ _ _ _ _ _`)) >>
     disch_then (drule_at (Pat `MEM i.inst_opcode [JMP;JNZ;DJMP]`)) >>
     simp[] >> metis_tac[]) >>
  `!op. MEM op i.inst_operands ==> (IS_SOME (eval_operand op s) <=> IS_SOME (eval_operand op t))` by
    (rpt strip_tac >> irule ld_core_operand_defined >> metis_tac[]) >>
  `i.inst_opcode = DJMP ==>
    s.vs_labels = t.vs_labels /\ !op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op t` by
    fs[ld_joint_local_fields_def, MEM] >>
  `taint_within_upto F D (SUC (LENGTH vs.vs_gas_readings)) Ck vs /\
    gas_cut (SUC (LENGTH vs.vs_gas_readings)) vs s` by
    fs[src_inv_of_def, taint_within_upto_whole, gas_cut_whole] >>
  `(i.inst_opcode = RETURN \/ i.inst_opcode = REVERT) ==>
    !v. MEM (Var v) i.inst_operands /\ v IN FDOM G ==> ptr_addr_only v i` by
    (strip_tac >>
     gvs[ptr_use_o2_ok_def, is_pointer_preserving_op_def, SUBSET_DEF, MEM]) >>
  Cases_on `step_inst fuel Ck i s`
  >~ [`step_inst fuel Ck i s = Error _`]
  >- (`s.vs_call_ctx.cc_static = t.vs_call_ctx.cc_static` by fs[ld_joint_local_fields_def] >>
      drule_all step_inst_error_transfer >>
      disch_then (qspec_then `C'` mp_tac) >> simp[])
  >~ [`step_inst fuel Ck i s = OK _`]
  >- (`MEM i.inst_opcode [JMP;JNZ;DJMP]` by
        metis_tac[step_inst_ok_terminator_jump, MEM] >>
      `!op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op t` by metis_tac[] >>
      drule_all ld_core_branch_step >>
      disch_then (qspecl_then [`fuel`,`C'`] strip_assume_tac) >>
      fs[ld_joint_local_fields_def])
  >~ [`step_inst fuel Ck i s = Halt _`]
  >- (rename1 `step_inst fuel Ck i s = Halt s1` >>
      `?t1. step_inst fuel C' i t = Halt t1 /\
            dead_result_rel D (Halt s1) (Halt t1)` by
        (drule step_inst_halt_opcodes >> strip_tac
         >- (irule ld_joint_stop_sink_result >> metis_tac[])
         >- (irule ld_joint_return_result >> gvs[] >> metis_tac[gas_cut_whole])
         >- (irule ld_joint_stop_sink_result >> metis_tac[])
         >- (irule ld_joint_selfdestruct_result >> gvs[MEM] >> metis_tac[gas_cut_whole])
         >> fs[]) >>
      simp[])
  >~ [`step_inst fuel Ck i s = Abort _ _`]
  >- (`i.inst_opcode = REVERT \/ i.inst_opcode = INVALID \/ i.inst_opcode = SELFDESTRUCT` by
        (drule step_inst_abort_opcodes >> strip_tac >> gvs[is_terminator_def])
      >- (drule ld_core_revert_payload >>
          disch_then (drule_at (Pat `ptr_state_ok _ _ _ _ _ _`)) >>
          disch_then (drule_at (Pat `step_inst fuel Ck i s = _`)) >>
          disch_then (qspec_then `C'` mp_tac) >>
          (impl_tac >- (simp[] >> metis_tac[])) >> strip_tac >> simp[])
      >- (qpat_x_assum `step_inst fuel Ck i s = Abort _ _` mp_tac >>
          simp[step_inst_non_invoke] >>
          asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs] >>
          simp[])
      >- (drule ld_core_static_abort >>
          disch_then (drule_at (Pat `step_inst fuel Ck i s = _`)) >>
          disch_then (qspecl_then [`fn`,`C'`] mp_tac) >>
          (impl_tac >- (simp[MEM] >> metis_tac[])) >> strip_tac >> simp[]))
  >~ [`step_inst fuel Ck i s = IntRet _ _`]
  >- (`i.inst_opcode = RET` by
        metis_tac[o1ContractSimplifyCfgSrcFrameTheory.step_inst_intret_opcodes, MEM] >>
      `!op. MEM op i.inst_operands ==> op_prov H op = NONE` by
        metis_tac[ld_core_scalar_no_provenance, MEM] >>
      `i.inst_operands <> []` by
        (strip_tac >> qpat_x_assum `step_inst fuel Ck i s = IntRet _ _` mp_tac >>
         simp[step_inst_non_invoke, step_inst_base_opcode_eqs, eval_operands_def]) >>
      drule ld_core_ret_step >>
      disch_then (drule_at (Pat `ptr_state_ok _ _ _ _ _ _`)) >>
      disch_then (drule_at (Pat `step_inst fuel Ck i s = _`)) >>
      disch_then (qspec_then `C'` mp_tac) >>
      (impl_tac >- (simp[] >> metis_tac[ret_front_non_retpc])) >> strip_tac >> simp[])
QED

Triviality ru_drop_entry_no_phi:
  wf_function fn /\ first_block_no_phi fn /\ fn_entry_label fn = SOME lbl ==>
  ?bb. lookup_block lbl fn.fn_blocks = SOME bb /\
       EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions
Proof
  Cases_on `fn.fn_blocks` >>
  simp[fn_entry_label_def,entry_block_def,first_block_no_phi_def,lookup_block_def,FIND_thm] >>
  metis_tac[]
QED

Triviality ru_drop_entry_same:
  wf_function fn /\ first_block_no_phi fn /\ fn_entry_label fn = SOME lbl ==>
  (enters_block fn (^block_start) s <=> s = ^block_start)
Proof
  strip_tac >> drule_all ru_drop_entry_no_phi >> strip_tac >>
  simp[enters_block_def] >>
  drule venomExecProofsTheory.eval_phis_no_phis >>
  drule venomExecProofsTheory.no_phis_phi_prefix_length_zero >> simp[]
QED

Triviality ru_drop_entry_init:
  ^drop_input /\ ^lo_facts ==>
  !name fn fn' lbl i s.
     Ck.ctx_entry = SOME name /\ lookup_function name Ck.ctx_functions = SOME fn /\
     lookup_function name C'.ctx_functions = SOME fn' /\ fn_entry_label fn = SOME lbl /\
     enters_block fn (^block_start) s /\ active_inst fn i s ==>
     ?t. enters_block fn' (^block_start) t /\
         drop_aligned vs Ck C' lo D [] [] FEMPTY entry_taint fn i s
           [] [] FEMPTY entry_taint fn' t
Proof
  strip_tac >>
  `o1_ctx_shape_at ShapeO2 Ck /\ o1_ctx_shape_at ShapeO2 C' /\
   (!name fn. lookup_function name Ck.ctx_functions = SOME fn ==>
     ?fn'. lookup_function name C'.ctx_functions = SOME fn' /\
           unused_alloca_drop fn fn' /\ fn_entry_label fn' = fn_entry_label fn)` by
    metis_tac[ru_drop_statics] >>
  rpt gen_tac >> strip_tac >>
  `fn.fn_name = name /\ MEM fn Ck.ctx_functions /\ MEM fn' C'.ctx_functions` by
    metis_tac[venomInstTheory.lookup_function_MEM,ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
  `wf_function fn /\ wf_function fn' /\ first_block_no_phi fn /\ first_block_no_phi fn'` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `unused_alloca_drop fn fn' /\ fn_entry_label fn' = SOME lbl` by metis_tac[optionTheory.SOME_11] >>
  `s = ^block_start` by metis_tac[ru_drop_entry_same] >>
  `enters_block fn' (^block_start) s` by metis_tac[ru_drop_entry_same] >>
  `occ_frame_reachable vs Ck [] [] FEMPTY entry_taint fn i s 1 0 [] FEMPTY [] FEMPTY` by
    (irule occ_frame_reachable_entry >> metis_tac[]) >>
  `raw_reachable vs Ck fn i s` by
    (irule contextRawReachableTheory.raw_reachable_entry >> metis_tac[]) >>
  `raw_mem_ok Ck fn i s /\ dload_headroom_ok Ck fn i s` by
    (fs[src_inv_of_def,mem_inv_raw_reachable] >> res_tac) >>
  `s.vs_alloca_next < dimword (:256)` by fs[raw_mem_ok_def] >>
  `s.vs_allocas = FEMPTY /\ s.vs_alloca_next = vs.vs_alloca_next /\ s.vs_initial_fmp = vs.vs_initial_fmp` by
    fs[o1_run_state_ok_def,unitTransformDefsTheory.o1_initial_state_ok_def] >>
  `lo <= s.vs_alloca_next` by fs[ptr_discipline_of_def] >>
  `lo <= dyn_floor Ck vs` by
    (Cases_on `ctx_has_dalloca Ck` >>
     fs[dyn_floor_def,GSYM ctx_has_dalloca_def,lowerDloadDefsTheory.dload_headroom_ok_def] >> decide_tac) >>
  drule ru_drop_lookup_filter >> disch_then (qspec_then `lbl` strip_assume_tac) >>
  `?bb. lookup_block lbl fn.fn_blocks = SOME bb /\ 0 < LENGTH bb.bb_instructions` by
    (`?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ get_instruction bb s.vs_inst_idx = SOME i` by
       (irule lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> fs[wf_function_def]) >>
     qexists_tac `bb` >> gvs[get_instruction_def,AllCaseEqs()]) >>
  qexists_tac `s` >> simp[drop_aligned_def] >>
  qexistsl_tac [`1`,`0`,`[]`,`FEMPTY`,`[]`,`FEMPTY`,`FEMPTY`] >>
  simp[drop_boundary_def,drop_frame_def,drop_control_def,drop_saved_def,drop_saved_frames_def,
       ld_joint_core_def,ld_joint_geometry_def,ld_dyn_floor_ok_def,ld_joint_allocas_def,
       ld_joint_local_fields_def,ld_dyn_agree_def,o1LowerDloadSharedTheory.ld_shared_agree_refl,
       o1LowerDloadRelocationKernelTheory.ld_memory_agree_empty,ld_env_initial,ld_params_initial,
       occurrence_annotation_ok_def,occurrence_allocas_ok_def,occurrence_env_ok_def,occurrence_saved_ok_def,
       drop_ghosts_def,drop_site_reloc_def,entry_taint_def] >>
  gvs[entry_taint_def]
QED

Triviality ru_drop_aligned_pull:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s stk' PG' G' tn' fn' j t.
    frame_reachable_while F ^not_stopped vs Ck stk PG G tn fn i s /\ active_inst fn i s /\
    drop_aligned vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' t /\
    ~^source_after /\ active_inst fn' j t /\ frame_reachable F vs C' stk' PG' G' tn' fn' j t ==>
    ^pulled stk' PG' G' tn' fn' j t
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    fs[drop_aligned_def,drop_boundary_def,drop_frame_def,drop_control_def] >>
  mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
    `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_alloca_walk) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`LENGTH bb.bb_instructions - s.vs_inst_idx`,
    `stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,`stk'`,`PG'`,`G'`,`tn'`,`fn'`,`j`,`t`,`bb`] mp_tac) >>
  impl_tac >- fs[] >> strip_tac >>
  simp[pullback_at_def] >>
  qexistsl_tac [`stk`,`PG`,`G1`,`tn1`,`fn`,`j`,`s1`] >>
  fs[ru_drop_inv_def,drop_pair_def,drop_aligned_def] >> metis_tac[]
QED

Triviality ru_drop_entry_pull:
  ^drop_input /\ ^lo_facts ==> ^entry_case
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `C'.ctx_entry = Ck.ctx_entry /\ o1_ctx_shape_at ShapeO2 Ck /\ o1_ctx_shape_at ShapeO2 C' /\
   (!name fn. lookup_function name Ck.ctx_functions = SOME fn ==>
       ?fn'. lookup_function name C'.ctx_functions = SOME fn' /\
             unused_alloca_drop fn fn' /\ fn_entry_label fn' = fn_entry_label fn) /\
   (!name fn'. lookup_function name C'.ctx_functions = SOME fn' ==>
       ?fn. lookup_function name Ck.ctx_functions = SOME fn)` by metis_tac[ru_drop_statics] >>
  `?f. lookup_function name Ck.ctx_functions = SOME f` by metis_tac[] >>
  `fn_entry_label f = SOME lbl /\ unused_alloca_drop f fn` by metis_tac[optionTheory.SOME_11] >>
  `MEM f Ck.ctx_functions /\ MEM fn C'.ctx_functions` by metis_tac[venomInstTheory.lookup_function_MEM] >>
  `wf_function f /\ wf_function fn /\ first_block_no_phi f /\ first_block_no_phi fn` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `s1 = ^block_start` by metis_tac[ru_drop_entry_same] >>
  `enters_block f (^block_start) (^block_start)` by metis_tac[ru_drop_entry_same] >>
  `?bb. lookup_block lbl f.fn_blocks = SOME bb /\ EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions` by
    metis_tac[ru_drop_entry_no_phi] >>
  `MEM bb f.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `bb_well_formed bb` by fs[wf_function_def,EVERY_MEM] >>
  `0 < LENGTH bb.bb_instructions` by (Cases_on `bb.bb_instructions` >> fs[bb_well_formed_def]) >>
  `active_inst f (HD bb.bb_instructions) (^block_start)` by
    (simp[active_inst_def,get_instruction_def] >> qexists_tac `bb` >> simp[] >>
     metis_tac[venomExecProofsTheory.lookup_block_label]) >>
  mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
    `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_entry_init) >>
  impl_tac >- simp[] >> disch_then (qspecl_then [`name`,`f`,`fn`,`lbl`,
    `HD bb.bb_instructions`,`^block_start`] mp_tac) >> impl_tac >- fs[] >> strip_tac >>
  `t = s1` by metis_tac[ru_drop_entry_same] >>
  `frame_reachable_while F ^not_stopped vs Ck [] [] FEMPTY entry_taint f
      (HD bb.bb_instructions) (^block_start)` by
    (irule frame_reachable_while_entry >> metis_tac[]) >>
  `frame_reachable F vs C' [] [] FEMPTY entry_taint fn inst s1` by
    (irule frame_reachable_entry >> metis_tac[]) >>
  mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
    `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_aligned_pull) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`[]`,`[]`,`FEMPTY`,`entry_taint`,`f`,`HD bb.bb_instructions`,
    `^block_start`,`[]`,`[]`,`FEMPTY`,`entry_taint`,`fn`,`inst`,`s1`] mp_tac) >>
  impl_tac >- (gvs[] >> simp[]) >> simp[]
QED

Triviality ru_drop_branch_outside:
  wf_function fn /\ active_inst fn i s /\ MEM i.inst_opcode [JMP; JNZ; DJMP] ==>
  ~decode_stop G tn fn s /\ ~^source_after /\ ~in_revert_forward fn s
Proof
  strip_tac >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME i` by
    (irule lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> fs[wf_function_def]) >>
  conj_tac >- (strip_tac >> drule_all decode_stop_head_opcode >>
    fs[decodeAbortDefsTheory.pure_decode_opcode_def,decodeAbortDefsTheory.operand_only_opcode_def]) >>
  conj_tac >- (CCONTR_TAC >> gvs[] >>
    `b <= s.vs_inst_idx` by decide_tac >> drule_all revert_forward_pair_interval_opcode >> fs[]) >>
  simp[in_revert_forward_def] >> strip_tac >>
  drule_all memSafeRunTheory.revert_forward_at_opcode >> fs[]
QED

Triviality ru_drop_branch_pair:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s stk' PG' G' tn' fn' j t.
    frame_reachable_while F ^not_stopped vs Ck stk PG G tn fn i s /\
    ru_drop_inv vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
    MEM j.inst_opcode [JMP; JNZ; DJMP] ==>
    i = j /\ active_inst fn i s /\ ~decode_stop G tn fn s /\
    ~^source_after /\ ~in_revert_forward fn s /\
    drop_pair vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' j t
Proof
  strip_tac >>
  `o1_ctx_shape_at ShapeO2 Ck` by metis_tac[ru_drop_statics] >>
  rpt gen_tac >> strip_tac >>
  `i = j` by fs[ru_drop_inv_def,drop_revert_tail_def,drop_pair_def] >>
  `frame_reachable F vs Ck stk PG G tn fn i s` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  `active_inst fn i s /\ MEM fn Ck.ctx_functions` by
    metis_tac[o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active,frame_reachable_functions_member] >>
  `wf_function fn` by fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `~decode_stop G tn fn s /\ ~^source_after /\ ~in_revert_forward fn s` by
    (irule ru_drop_branch_outside >> metis_tac[]) >>
  gvs[ru_drop_inv_def] >> metis_tac[]
QED

Triviality ru_drop_jump_steps:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s stk' PG' G' tn' fn' t fuel.
    frame_reachable_while F ^not_stopped vs Ck stk PG G tn fn i s /\
    ru_drop_inv vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' i t /\
    MEM i.inst_opcode [JMP; JNZ; DJMP] ==>
    ^(paired_steps ``\s':venom_state t':venom_state.
        s'.vs_current_bb = t'.vs_current_bb /\ s'.vs_prev_bb = t'.vs_prev_bb /\
        s'.vs_halted = t'.vs_halted``)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  drule_all ru_drop_branch_pair >> strip_tac >>
  qhdtm_assum `drop_pair` (strip_assume_tac o REWRITE_RULE [drop_pair_def]) >>
  mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
    `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_core_terminator) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,`fn'`,`t`,`n`,`a`,`U`,
    `B`,`HP`,`H`,`sites`,`MAP (\f. f.cf_state) stk'`,`fuel`] mp_tac) >>
  impl_tac >- fs[is_terminator_def] >> simp[]
QED

Triviality ru_drop_entry_jump:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s stk' PG' G' tn' fn' t s' s1 i1 fuel.
    ^guarded_source /\
    ru_drop_inv vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' i t /\
    is_terminator i.inst_opcode /\ step_inst fuel Ck i s = OK s' /\ ~s'.vs_halted /\
    enters_block fn s' s1 /\ active_inst fn i1 s1 ==>
    ?t' t1. step_inst fuel C' i t = OK t' /\ ~t'.vs_halted /\ enters_block fn' t' t1 /\
      drop_aligned vs Ck C' lo D
        stk PG (entry_prov fn s' G) (entry_taint_vars fn s' tn) fn i1 s1
        stk' PG' (entry_prov fn' t' G') (entry_taint_vars fn' t' tn') fn' t1
Proof
  strip_tac >>
  `o1_ctx_shape_at ShapeO2 Ck /\ EVERY (\f. wf_ssa f) Ck.ctx_functions` by
    metis_tac[ru_drop_statics] >>
  rpt gen_tac >> strip_tac >>
  `MEM i.inst_opcode [JMP; JNZ; DJMP]` by metis_tac[o1LowerDloadRunnerBoundaryTheory.ld_terminator_ok_branch] >>
  drule_all ru_drop_branch_pair >> strip_tac >>
  `?u. step_inst fuel C' i t = OK u /\ s'.vs_current_bb = u.vs_current_bb /\
       s'.vs_prev_bb = u.vs_prev_bb /\ ~u.vs_halted` by
    (mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
      `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_jump_steps) >>
     impl_tac >- simp[] >> disch_then (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,
       `stk'`,`PG'`,`G'`,`tn'`,`fn'`,`t`,`fuel`] mp_tac) >> impl_tac >- simp[] >>
     qpat_assum `step_inst fuel Ck i s = OK s'` (fn th => PURE_REWRITE_TAC [th]) >>
     Cases_on `step_inst fuel C' i t` >> simp[]) >>
  qexists_tac `u` >> simp[] >>
  qhdtm_assum `drop_pair` (strip_assume_tac o REWRITE_RULE [drop_pair_def]) >>
  `MEM fn Ck.ctx_functions` by metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted,frame_reachable_functions_member] >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn` by fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `unused_alloca_drop fn fn'` by (fs[drop_boundary_def] >> metis_tac[optionTheory.SOME_11]) >>
  mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
    `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_branch_entry) >>
  impl_tac >- simp[] >> disch_then (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,
    `fn'`,`t`,`n`,`a`,`U`,`B`,`HP`,`H`,`sites`,`MAP (\f. f.cf_state) stk'`,`fuel`,`s'`,`u`,`s1`,`i1`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_x_assum `Ck = _` SUBST_ALL_TAC >>
  qexists_tac `t1` >> simp[drop_aligned_def] >>
  qexistsl_tac [`n`,`a`,`U`,`B`,`HP`,`entry_prov fn s' H`,`sites`] >>
  conj_tac >- fs[] >> conj_tac >- (irule ru_drop_phi_ghosts >> fs[]) >> fs[]
QED

Triviality ru_drop_block_pull:
  ^drop_input /\ ^lo_facts ==>
  !stk' PG' G' tn' fn' j j1 t t0 t1 fuel.
    ^pulled stk' PG' G' tn' fn' j t /\ active_inst fn' j t /\ ~decode_stop G' tn' fn' t /\
    is_terminator j.inst_opcode /\ step_inst fuel C' j t = OK t0 /\
    ~t0.vs_halted /\ enters_block fn' t0 t1 /\ active_inst fn' j1 t1 ==>
    ^pulled stk' PG' (entry_prov fn' t0 G') (entry_taint_vars fn' t0 tn') fn' j1 t1
Proof
  strip_tac >>
  `o1_ctx_shape_at ShapeO2 Ck /\ EVERY (\f. wf_ssa f) Ck.ctx_functions` by metis_tac[ru_drop_statics] >>
  rpt gen_tac >> strip_tac >>
  qhdtm_assum `pullback_at` (strip_assume_tac o REWRITE_RULE [pullback_at_def]) >>
  rename1 `ru_drop_inv vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' j t` >>
  `MEM j.inst_opcode [JMP; JNZ; DJMP]` by metis_tac[o1LowerDloadRunnerBoundaryTheory.ld_terminator_ok_branch] >>
  drule_all ru_drop_branch_pair >> strip_tac >>
  `?u. step_inst fuel Ck i s = OK u /\ u.vs_current_bb = t0.vs_current_bb /\
       u.vs_prev_bb = t0.vs_prev_bb /\ ~u.vs_halted` by
    (mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
       `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_jump_steps) >>
     impl_tac >- simp[] >> disch_then (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`j`,`s`,
       `stk'`,`PG'`,`G'`,`tn'`,`fn'`,`t`,`fuel`] mp_tac) >> impl_tac >- metis_tac[] >>
     qpat_assum `step_inst fuel C' j t = OK t0` (fn th => PURE_REWRITE_TAC [th]) >>
     Cases_on `step_inst fuel Ck j s` >> gvs[]) >>
  `frame_reachable F vs Ck stk PG G tn fn i s` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  `MEM fn Ck.ctx_functions` by metis_tac[frame_reachable_functions_member] >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn` by fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `unused_alloca_drop fn fn'` by (fs[drop_pair_def,drop_boundary_def] >> metis_tac[optionTheory.SOME_11]) >>
  `?bb. lookup_block u.vs_current_bb fn.fn_blocks = SOME bb` by
    (drule ru_drop_lookup_filter >> disch_then (qspec_then `u.vs_current_bb` strip_assume_tac) >>
     fs[enters_block_def] >> Cases_on `lookup_block u.vs_current_bb fn.fn_blocks` >> gvs[]) >>
  `o1ContractSue$sue_frame_defined fn s` by metis_tac[o2RunRemoveUnusedKeepTheory.ru_frame_defined] >>
  `?sp. eval_phis u bb.bb_instructions = OK sp` by
    (irule o2RunRemoveUnusedKeepTheory.ru_phi_source_success >> metis_tac[]) >>
  qabbrev_tac `s1 = sp with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  `enters_block fn u s1` by (simp[enters_block_def,Abbr `s1`] >> metis_tac[]) >>
  `?i1. active_inst fn i1 s1` by
    (drule frameHistoryInstructionsTheory.enters_block_entry_index >> strip_tac >>
     `bb_well_formed bb'` by fs[wf_function_def,EVERY_MEM] >>
     simp[active_inst_def] >> qexists_tac `bb'` >> simp[venomExecProofsTheory.phi_prefix_length_lt_wf]) >>
  mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
    `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_entry_jump) >>
  impl_tac >- simp[] >> disch_then (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`j`,`s`,
    `stk'`,`PG'`,`G'`,`tn'`,`fn'`,`t`,`u`,`s1`,`i1`,`fuel`] mp_tac) >>
  impl_tac >- gvs[is_terminator_def] >> strip_tac >>
  `t' = t0` by fs[] >>
  pop_assum SUBST_ALL_TAC >>
  `t1' = t1` by gvs[enters_block_def] >> pop_assum SUBST_ALL_TAC >>
  `frame_reachable_while F ^not_stopped vs Ck stk PG (entry_prov fn u G)
    (entry_taint_vars fn u tn) fn i1 s1` by
    (irule frame_reachable_while_block >> metis_tac[]) >>
  `frame_reachable F vs C' stk' PG' (entry_prov fn' t0 G') (entry_taint_vars fn' t0 tn') fn' j1 t1` by
    (irule frame_reachable_block >> fs[ru_drop_inv_def] >> metis_tac[]) >>
  `~^(after_copy ``fn:ir_function`` ``s1:venom_state``)` by
    (CCONTR_TAC >> gvs[] >>
     `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
     drule_all concretizePtrCoverageStaticMemTheory.enters_block_before_revert_window >> decide_tac) >>
  mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
    `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_aligned_pull) >>
  impl_tac >- simp[] >> disch_then (qspecl_then [`stk`,`PG`,`entry_prov fn u G`,
    `entry_taint_vars fn u tn`,`fn`,`i1`,`s1`,`stk'`,`PG'`,`entry_prov fn' t0 G'`,
    `entry_taint_vars fn' t0 tn'`,`fn'`,`j1`,`t1`] mp_tac) >>
  impl_tac >- fs[] >> simp[]
QED

(* 2. The run's entry and block entry, both ways, and the walk over
   deleted ALLOCAs to the next retained instruction. *)
Theorem ru_drop_entry:
  ^drop_input /\ ^lo_facts ==>
  (!name fn fn' lbl i s.
     Ck.ctx_entry = SOME name /\ lookup_function name Ck.ctx_functions = SOME fn /\
     lookup_function name C'.ctx_functions = SOME fn' /\ fn_entry_label fn = SOME lbl /\
     enters_block fn (^block_start) s /\ active_inst fn i s ==>
     ?t. enters_block fn' (^block_start) t /\
         drop_aligned vs Ck C' lo D [] [] FEMPTY entry_taint fn i s
           [] [] FEMPTY entry_taint fn' t) /\
  ^entry_case /\
  (!stk PG G tn fn i s stk' PG' G' tn' fn' t s' s1 i1 fuel.
     ^guarded_source /\
     ru_drop_inv vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' i t /\
     is_terminator i.inst_opcode /\ step_inst fuel Ck i s = OK s' /\ ~s'.vs_halted /\
     enters_block fn s' s1 /\ active_inst fn i1 s1 ==>
     ?t' t1. step_inst fuel C' i t = OK t' /\ ~t'.vs_halted /\ enters_block fn' t' t1 /\
       drop_aligned vs Ck C' lo D
         stk PG (entry_prov fn s' G) (entry_taint_vars fn s' tn) fn i1 s1
         stk' PG' (entry_prov fn' t' G') (entry_taint_vars fn' t' tn') fn' t1) /\
  ^block_case /\
  (!stk PG G tn fn i s stk' PG' G' tn' fn' j t.
     frame_reachable_while F ^not_stopped vs Ck stk PG G tn fn i s /\ active_inst fn i s /\
     drop_aligned vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' t /\
     ~^source_after /\
     active_inst fn' j t /\ frame_reachable F vs C' stk' PG' G' tn' fn' j t ==>
     ^pulled stk' PG' G' tn' fn' j t)
Proof
  strip_tac >>
  conj_tac >- metis_tac[ru_drop_entry_init] >>
  conj_tac >- metis_tac[ru_drop_entry_pull] >>
  conj_tac >- metis_tac[ru_drop_entry_jump] >>
  conj_tac >- metis_tac[ru_drop_block_pull] >>
  metis_tac[ru_drop_aligned_pull]
QED

(* 3n. From the core back to the boundary: control, frame and saved frames
   of a step that allocates nothing. *)
Theorem ru_drop_boundary_next:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s fn' t n a U B HP H sites ts fuel s' t'.
    ^core_premises /\ ~is_terminator i.inst_opcode /\ i.inst_opcode <> ALLOCA /\
    step_inst fuel Ck i s = OK s' /\ step_inst fuel C' i t = OK t' /\
    ^(beta_conv (mk_comb (beta_conv (mk_comb (core_kept, ``s':venom_state``)),
                          ``t':venom_state``))) ==>
    ?next. active_inst fn next (s' with vs_inst_idx := SUC s.vs_inst_idx) /\
      drop_boundary vs Ck C' lo D stk PG (step_prov PG G i s') (step_taint i s s' tn)
        fn next (s' with vs_inst_idx := SUC s.vs_inst_idx)
        (t' with vs_inst_idx := SUC t.vs_inst_idx)
        n a U B HP (occurrence_step a HP H i s') sites ts
Proof
  rpt strip_tac >> drule_all_then strip_assume_tac ru_drop_core_inputs >>
  `wf_function fn` by
    (drule_all ru_drop_statics >> simp[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >> metis_tac[]) >>
  `i.inst_opcode = DALLOCA ==> dyn_floor Ck vs <= w2n s.vs_fmp` by
    (strip_tac >>
     `ctx_has_dalloca Ck` by
       (simp[ctx_has_dalloca_def, EXISTS_MEM] >>
        metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts]) >>
     `allocas_below_fmp s` by
       (fs[ptr_discipline_of_run_ok, ptr_run_ok_def] >> metis_tac[]) >>
     `s.vs_initial_fmp = vs.vs_initial_fmp` by
       metis_tac[ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp] >>
     fs[dyn_floor_def, allocas_below_fmp_def]) >>
  `((i.inst_opcode = ADD \/ i.inst_opcode = SUB) ==>
    !o1 o2. i.inst_operands = [o1;o2] ==> op_prov G o1 = NONE \/ op_prov G o2 = NONE)` by
    metis_tac[o2_frame_affine_provenance_exclusions,MEM] >>
  `occurrence_sites_step a B i s' = B` by simp[occurrence_sites_step_def] >>
  `~is_alloca_op i.inst_opcode` by (Cases_on `i.inst_opcode` >> fs[is_alloca_op_def]) >>
  `s'.vs_allocas = s.vs_allocas /\ s'.vs_alloca_next = s.vs_alloca_next /\
    t'.vs_allocas = t.vs_allocas /\ t'.vs_alloca_next = t.vs_alloca_next` by
    (rpt conj_tac >> metis_tac[step_inst_non_invoke,step_inst_base_preserves_alloca_state]) >>
  `s'.vs_params = s.vs_params /\ t'.vs_params = t.vs_params` by
    metis_tac[venomInstPropsTheory.step_preserves_params] >>
  qhdtm_assum `drop_boundary` (strip_assume_tac o REWRITE_RULE [drop_boundary_def]) >>
  `target:ir_function = fn'` by fs[] >> pop_assum SUBST_ALL_TAC >>
  qhdtm_assum `drop_frame` (strip_assume_tac o REWRITE_RULE [drop_frame_def]) >>
  `SORTED (\x y. y.vs_alloca_next <= x.vs_alloca_next) (t'::ts)` by
    (Cases_on `ts` >> gvs[sortingTheory.SORTED_DEF]) >>
  mp_tac (Q.INST [`C` |-> `Ck`, `sites'` |-> `sites`, `s1` |-> `s'`, `t1` |-> `t'`]
    (SPEC_ALL ru_drop_core_advance)) >>
  impl_tac >- (rpt conj_tac >> gvs[ld_params_agree_def,ld_joint_allocas_def] >>
               rpt strip_tac >> res_tac >> simp[]) >>
  gvs[]
QED

(* 3. Both sides end the same way, and a step that goes on keeps the
   boundary, with at most this instruction's site added.  From 3k to 3n. *)
Theorem ru_drop_core_step:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s fn' t n a U B HP H sites ts fuel.
    ^guarded_source /\ ~^source_after /\ ~in_revert_forward fn s /\
    i.inst_opcode <> INVOKE /\
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\ active_inst fn' i t /\
    drop_boundary vs Ck C' lo D stk PG G tn fn i s t n a U B HP H sites ts ==>
    case (step_inst fuel Ck i s, step_inst fuel C' i t) of
      (OK s', OK t') =>
        (~is_terminator i.inst_opcode ==>
         ?next sites'.
           active_inst fn next (s' with vs_inst_idx := SUC s.vs_inst_idx) /\
           sites SUBMAP sites' /\ FDOM sites' SUBSET (a,i.inst_id) INSERT FDOM sites /\
           drop_boundary vs Ck C' lo D stk PG (step_prov PG G i s') (step_taint i s s' tn)
             fn next (s' with vs_inst_idx := SUC s.vs_inst_idx)
             (t' with vs_inst_idx := SUC t.vs_inst_idx) n a U
             (occurrence_sites_step a B i s') HP (occurrence_step a HP H i s') sites' ts)
    | (Halt s', Halt t') => dead_result_rel D (Halt s') (Halt t')
    | (Abort ab s', Abort ab' t') =>
        ab' = ab /\ (ab = Revert_abort ==> t'.vs_returndata = s'.vs_returndata)
    | (IntRet r s', IntRet r' t') => T
    | (Error e, Error e') => T
    | _ => F
Proof
  rpt strip_tac >>
  Cases_on `i.inst_opcode = ALLOCA`
  >- (drule_all ru_drop_core_alloca >>
      disch_then (qspec_then `fuel` mp_tac) >>
      Cases_on `step_inst fuel Ck i s` >> Cases_on `step_inst fuel C' i t` >>
      simp[is_terminator_def]) >>
  Cases_on `is_terminator i.inst_opcode`
  >- (drule_all ru_drop_core_terminator >>
      disch_then (qspec_then `fuel` mp_tac) >>
      Cases_on `step_inst fuel Ck i s` >> Cases_on `step_inst fuel C' i t` >> simp[]) >>
  drule_all ru_drop_core_next >> disch_then (qspec_then `fuel` mp_tac) >>
  Cases_on `step_inst fuel Ck i s` >> Cases_on `step_inst fuel C' i t` >> simp[] >>
  strip_tac >>
  qpat_assum `Ck = _` (fn eq => qhdtm_x_assum `ld_joint_core`
    (assume_tac o ONCE_REWRITE_RULE [GSYM eq])) >>
  drule_all ru_drop_boundary_next >> strip_tac >>
  qexistsl_tac [`next`,`sites`] >> gvs[occurrence_sites_step_def,SUBSET_DEF]
QED

(* 4. The provenance, taint and saved frames of such a step. *)
Theorem ru_drop_ghost_step:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s stk' PG' G' tn' fn' t n a U B HP H sites fuel s' t' next sites'.
    ^guarded_source /\ ~^source_after /\ ~in_revert_forward fn s /\
    i.inst_opcode <> INVOKE /\
    ~is_terminator i.inst_opcode /\
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\ active_inst fn' i t /\
    drop_boundary vs Ck C' lo D stk PG G tn fn i s t n a U B HP H sites
      (MAP (\f. f.cf_state) stk') /\
    drop_ghosts lo (dyn_floor Ck vs) sites fn' HP H PG G tn PG' G' tn' /\
    drop_saved_frames C' lo (dyn_floor Ck vs) sites U stk stk' /\
    step_inst fuel Ck i s = OK s' /\ step_inst fuel C' i t = OK t' /\
    sites SUBMAP sites' /\ FDOM sites' SUBSET (a,i.inst_id) INSERT FDOM sites /\
    drop_boundary vs Ck C' lo D stk PG (step_prov PG G i s') (step_taint i s s' tn)
      fn next (s' with vs_inst_idx := SUC s.vs_inst_idx)
      (t' with vs_inst_idx := SUC t.vs_inst_idx) n a U
      (occurrence_sites_step a B i s') HP (occurrence_step a HP H i s') sites'
      (MAP (\f. f.cf_state) stk') ==>
    drop_ghosts lo (dyn_floor Ck vs) sites' fn' HP (occurrence_step a HP H i s')
      PG (step_prov PG G i s') (step_taint i s s' tn)
      PG' (step_prov PG' G' i t') (step_taint i t t' tn') /\
    drop_saved_frames C' lo (dyn_floor Ck vs) sites' U stk stk'
Proof
  cheat
QED

(* 5. Call and return, both ways. *)
Theorem ru_drop_call_return:
  ^drop_input /\ ^lo_facts ==>
  (!stk PG G tn fn i s stk' PG' G' tn' fn' t nm ops callee args cs s1 i1.
     ^guarded_source /\
     ru_drop_inv vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' i t /\
     i.inst_opcode = INVOKE /\ decode_invoke i = SOME (nm,ops) /\
     lookup_function nm Ck.ctx_functions = SOME callee /\
     eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
     enters_block callee cs s1 /\ active_inst callee i1 s1 ==>
     ?callee' args' ct t1.
       lookup_function nm C'.ctx_functions = SOME callee' /\
       eval_operands ops t = SOME args' /\ setup_callee callee' args' t = SOME ct /\
       enters_block callee' ct t1 /\
       drop_aligned vs Ck C' lo D
         (<| cf_fn := fn; cf_inst := i; cf_state := s;
             cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |> :: stk)
         (MAP (op_prov G) ops) FEMPTY (callee_entry_taint F G tn callee i) callee i1 s1
         (<| cf_fn := fn'; cf_inst := i; cf_state := t;
             cf_params := PG'; cf_prov := G'; cf_tvar := tn'.t_var |> :: stk')
         (MAP (op_prov G') ops) FEMPTY (callee_entry_taint F G' tn' callee' i) callee' t1) /\
  ^call_case /\
  (!f stk PG G tn fn i s f' stk' PG' G' tn' fn' t ret s_end s1 i1 fuel.
     frame_reachable_while F ^not_stopped vs Ck (f::stk) PG G tn fn i s /\
     ~decode_stop G tn fn s /\
     ru_drop_inv vs Ck C' lo D (f::stk) PG G tn fn i s (f'::stk') PG' G' tn' fn' i t /\
     step_inst fuel Ck i s = IntRet ret s_end /\
     bind_outputs f.cf_inst.inst_outputs ret.iret_values
       (adopt_return_fmp ret (merge_callee_state f.cf_state s_end)) = SOME s1 /\
     active_inst f.cf_fn i1 (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx) ==>
     ?ret' t_end t1.
       step_inst fuel C' i t = IntRet ret' t_end /\
       bind_outputs f'.cf_inst.inst_outputs ret'.iret_values
         (adopt_return_fmp ret' (merge_callee_state f'.cf_state t_end)) = SOME t1 /\
       drop_aligned vs Ck C' lo D
         stk f.cf_params (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
         (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
         f.cf_fn i1 (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx)
         stk' f'.cf_params (DRESTRICT f'.cf_prov (COMPL (set f'.cf_inst.inst_outputs)))
         (tn' with t_var := DRESTRICT f'.cf_tvar (COMPL (set f'.cf_inst.inst_outputs)))
         f'.cf_fn (t1 with vs_inst_idx := SUC f'.cf_state.vs_inst_idx)) /\
  ^return_case
Proof
  cheat
QED

(* 6. A window's position facts.  One step further is in a window only if
   this position is, or is a copy. *)
Theorem ru_drop_window_position:
  (?b e. revert_forward_pair bb b e /\ b < SUC k /\ SUC k <= e) ==>
  (?b e. revert_forward_pair bb b e /\ b < k /\ k <= e) \/
  ?e. revert_forward_pair bb k e
Proof
  cheat
QED

(* 7. No position after a copy holds an ALLOCA, so none is skipped there. *)
Theorem ru_drop_window_no_alloca:
  revert_forward_pair bb b e /\ b < k /\ k <= e ==>
  ?i. get_instruction bb k = SOME i /\ (i.inst_opcode = ASSIGN \/ i.inst_opcode = REVERT)
Proof
  cheat
QED

(* 8. Dropping unused ALLOCAs keeps every window, with the same copy. *)
Theorem ru_drop_window_filter:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ unused_alloca_drop fn fn' /\
  MEM bb fn.fn_blocks /\ revert_forward_pair bb b e ==>
  revert_forward_pair
    (bb with bb_instructions := FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions)
    (LENGTH (FILTER (\i. MEM i (fn_insts fn')) (TAKE b bb.bb_instructions)))
    (LENGTH (FILTER (\i. MEM i (fn_insts fn')) (TAKE e bb.bb_instructions))) /\
  EL (LENGTH (FILTER (\i. MEM i (fn_insts fn')) (TAKE b bb.bb_instructions)))
    (FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions) = EL b bb.bb_instructions
Proof
  cheat
QED

(* 8a. One window around a position.  ru_drop_window_filter and this give 8b.
   Export owed: inl_revert_forward_unique_start, [local] in
   functionInlinerSiteAccessWindow, is the case of equal ends. *)
Theorem ru_drop_window_unique:
  revert_forward_pair bb b e /\ b < k /\ k <= e /\
  revert_forward_pair bb b' e' /\ b' < k /\ k <= e' ==>
  b' = b /\ e' = e
Proof
  cheat
QED

Triviality ru_drop_keeps_nonalloca:
  unused_alloca_drop fn fn' /\ MEM bb fn.fn_blocks /\
  MEM i bb.bb_instructions /\ i.inst_opcode <> ALLOCA ==>
  MEM i (fn_insts fn')
Proof
  simp[unused_alloca_drop_def] >> strip_tac >>
  simp[fn_insts_def,fn_insts_blocks_MEM,MEM_MAP,MEM_FILTER,PULL_EXISTS] >>
  qexists_tac `bb` >> simp[] >> metis_tac[]
QED

Triviality ru_drop_filter_prefix_mono:
  !xs (keep:instruction -> bool) m n.
    m <= n ==> LENGTH (FILTER keep (TAKE m xs)) <= LENGTH (FILTER keep (TAKE n xs))
Proof
  Induct >> simp[] >> rpt gen_tac >>
  Cases_on `m` >> Cases_on `n` >> Cases_on `keep h` >> simp[]
QED

(* 8b. The source window of ru_drop_inv's second arm and the target window
   of drop_revert_tail open with the same copy. *)
Theorem ru_drop_window_tie:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ unused_alloca_drop fn fn' /\
  drop_control fn fn' s t /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb b e /\ b < s.vs_inst_idx /\ s.vs_inst_idx <= e /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  revert_forward_pair bb' b' e' /\ b' < t.vs_inst_idx /\ t.vs_inst_idx <= e' ==>
  b' = LENGTH (FILTER (\i. MEM i (fn_insts fn')) (TAKE b bb.bb_instructions)) /\
  e' = LENGTH (FILTER (\i. MEM i (fn_insts fn')) (TAKE e bb.bb_instructions)) /\
  EL b' bb'.bb_instructions = EL b bb.bb_instructions
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[venomExecPropsTheory.lookup_block_MEM] >>
  qpat_assum `drop_control fn fn' s t` (strip_assume_tac o PURE_REWRITE_RULE [drop_control_def]) >>
  rename1 `t.vs_inst_idx = LENGTH (FILTER _ (TAKE s.vs_inst_idx ctrl_bb.bb_instructions))` >>
  `ctrl_bb = bb` by metis_tac[optionTheory.SOME_11] >>
  pop_assum SUBST_ALL_TAC >>
  `bb' = bb with bb_instructions := FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions` by
    metis_tac[optionTheory.SOME_11] >>
  qabbrev_tac `keep = \i. MEM i (fn_insts fn')` >>
  qabbrev_tac `b1 = LENGTH (FILTER keep (TAKE b bb.bb_instructions))` >>
  qabbrev_tac `e1 = LENGTH (FILTER keep (TAKE e bb.bb_instructions))` >>
  `revert_forward_pair bb' b1 e1` by
    (mp_tac ru_drop_window_filter >> simp[Abbr `keep`,Abbr `b1`,Abbr `e1`]) >>
  `b < LENGTH bb.bb_instructions /\ (EL b bb.bb_instructions).inst_opcode = RETURNDATACOPY` by
    (qpat_assum `revert_forward_pair bb b e`
      (strip_assume_tac o PURE_REWRITE_RULE [revert_forward_pair_def]) >>
     fs[get_instruction_def,AllCaseEqs()]) >>
  `keep (EL b bb.bb_instructions)` by
    (simp[Abbr `keep`] >> irule ru_drop_keeps_nonalloca >>
     `(EL b bb.bb_instructions).inst_opcode <> ALLOCA` by simp[] >>
     metis_tac[EL_MEM]) >>
  `SUC b1 = LENGTH (FILTER keep (TAKE (SUC b) bb.bb_instructions))` by
    (mp_tac (Q.ISPECL [`bb.bb_instructions`,`keep:instruction -> bool`,`b:num`] filter_take_keep) >>
     simp[Abbr `b1`]) >>
  `b1 < t.vs_inst_idx /\ t.vs_inst_idx <= e1` by
    (`SUC b <= s.vs_inst_idx` by decide_tac >>
     `SUC b1 <= t.vs_inst_idx /\ t.vs_inst_idx <= e1` suffices_by decide_tac >>
     conj_tac
     >- (qpat_assum `SUC b1 = _` (fn th => PURE_REWRITE_TAC [th]) >>
         simp[Abbr `keep`,ru_drop_filter_prefix_mono])
     >> simp[Abbr `keep`,Abbr `e1`,ru_drop_filter_prefix_mono]) >>
  `b' = b1 /\ e' = e1` by
    metis_tac[Q.INST [`bb` |-> `bb'`,`k` |-> `t.vs_inst_idx`,
                      `b` |-> `b1`,`e` |-> `e1`] ru_drop_window_unique] >>
  mp_tac (Q.ISPECL [`bb.bb_instructions`,`keep:instruction -> bool`,`b:num`] filter_take_el) >>
  simp[Abbr `keep`,Abbr `b1`,Abbr `e1`]
QED

(* 9. No case but the copy's step enters a window: an ordinary step, a
   block entry, the caller's next instruction after a return. *)
Theorem ru_drop_pair_stays:
  (!fuel ctx fn i s s'.
     step_inst fuel ctx i s = OK s' /\ ~is_terminator i.inst_opcode /\
     ~^source_after /\ ~in_revert_forward fn s ==>
     ~^(after_copy ``fn:ir_function`` ``s' with vs_inst_idx := SUC s.vs_inst_idx``)) /\
  (!fn s s1. enters_block fn s s1 ==> ~^(after_copy ``fn:ir_function`` ``s1:venom_state``)) /\
  (!fn i s u.
     wf_function fn /\ active_inst fn i s /\ i.inst_opcode = INVOKE /\
     u.vs_current_bb = s.vs_current_bb ==>
     ~^(after_copy ``fn:ir_function`` ``u with vs_inst_idx := SUC s.vs_inst_idx``))
Proof
  rpt conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `s'.vs_current_bb = s.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
      CCONTR_TAC >> fs[] >>
      `(?b e. revert_forward_pair bb b e /\ b < s.vs_inst_idx /\ s.vs_inst_idx <= e) \/
       (?e. revert_forward_pair bb s.vs_inst_idx e)` by metis_tac[ru_drop_window_position] >>
      fs[in_revert_forward_def,revert_forward_at_def] >> metis_tac[])
  >- (rpt gen_tac >> strip_tac >>
      qpat_assum `enters_block fn s s1` (strip_assume_tac o PURE_REWRITE_RULE [enters_block_def]) >>
      `s_phi.vs_current_bb = s.vs_current_bb` by
        metis_tac[venomExecProofsTheory.eval_phis_preserves_current_bb] >>
      CCONTR_TAC >> gvs[] >>
      `(EL b bb.bb_instructions).inst_opcode = PHI` by simp[venomExecProofsTheory.phi_prefix_length_el_phi] >>
      fs[revert_forward_pair_def,get_instruction_def,AllCaseEqs()]) >>
  rpt gen_tac >> strip_tac >> CCONTR_TAC >> fs[] >>
  `get_instruction bb s.vs_inst_idx = SOME i` by metis_tac[wf_active_lookup,optionTheory.SOME_11] >>
  `b <= s.vs_inst_idx /\ s.vs_inst_idx <= e` by decide_tac >>
  mp_tac (Q.SPECL [`bb`,`b:num`,`e:num`,`s.vs_inst_idx`,`i:instruction`]
    revert_forward_pair_interval_opcode) >> simp[]
QED

Triviality ru_drop_copy_operand:
  i.inst_opcode = RETURNDATACOPY /\ i.inst_operands = [p; q; r] /\
  active_inst fn i s /\ opaque_use_ok fn' /\ active_inst fn' i t /\
  o2_ptr_ok P fn /\ FDOM G SUBSET fn_pv P fn /\ taint_ok fn tn i s /\
  occurrence_env_ok fl B owners H G /\ ld_env_agree sites fn' H tn s t /\
  s.vs_labels = t.vs_labels /\ (op = q \/ op = r) ==>
  eval_operand op s = eval_operand op t
Proof
  strip_tac >>
  `MEM i (fn_insts fn)` by metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  `op_prov G op = NONE` by
    (Cases_on `op` >> simp[op_prov_def] >> rename1 `FLOOKUP G v` >>
     Cases_on `FLOOKUP G v` >> simp[] >>
     `v IN fn_pv P fn` by fs[SUBSET_DEF,FLOOKUP_DEF] >>
     `ptr_use_o2_ok P (fn_pv P fn) i` by
       (qpat_assum `o2_ptr_ok P fn`
          (mp_tac o Q.SPEC `i` o cj 2 o PURE_REWRITE_RULE [o2_ptr_ok_def]) >> simp[]) >>
     pop_assum mp_tac >>
     simp[ptr_use_o2_ok_def,ptr_addr_only_def,is_pointer_preserving_op_def,
       mem_read_ops_def,mem_write_ops_def] >>
     qexists_tac `v` >> Cases_on `Var v = p` >> Cases_on `Var v = q` >>
     Cases_on `Var v = r` >> fs[] >> rw[]) >>
  `op_prov H op = NONE` by
    (drule occurrence_op_erasure >> disch_then (qspec_then `op` mp_tac) >>
     Cases_on `op_prov H op` >> simp[occurrence_param_ok_def]) >>
  irule ld_env_operand_clean >>
  `MEM op i.inst_operands /\ (!v. ~retpc_use_ok i v)` by fs[retpc_use_ok_def] >>
  `op_taint tn op = {}` by
    (CCONTR_TAC >> qpat_assum `taint_ok fn tn i s`
      (mp_tac o Q.SPEC `op` o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >> simp[]) >>
  simp[] >> qexistsl_tac [`H`,`fn'`,`sites`,`tn`] >> simp[] >>
  metis_tac[ld_active_operand_ir_var,ld_active_operand_non_retpc]
QED

(* 10. The step of a copy that opens a window: pair arm to tail arm. *)
Theorem ru_drop_copy_step:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s stk' PG' G' tn' fn' t fuel.
    ^guarded_source /\ in_revert_forward fn s /\ ~^source_after /\
    ru_drop_inv vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' i t ==>
    case (step_inst fuel Ck i s, step_inst fuel C' i t) of
      (OK s', OK t') =>
        (!next. active_inst fn' next (t' with vs_inst_idx := SUC t.vs_inst_idx) ==>
           active_inst fn next (s' with vs_inst_idx := SUC s.vs_inst_idx) /\
           ru_drop_inv vs Ck C' lo D
             stk PG (step_prov PG G i s') (step_taint i s s' tn) fn next
             (s' with vs_inst_idx := SUC s.vs_inst_idx)
             stk' PG' (step_prov PG' G' i t') (step_taint i t t' tn') fn' next
             (t' with vs_inst_idx := SUC t.vs_inst_idx))
    | (Abort ab s', Abort ab' t') => ab' = ab /\ ab <> Revert_abort
    | (Error e, Error e') => T
    | _ => F
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `drop_pair vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' i t /\
   frame_reachable F vs C' stk' PG' G' tn' fn' i t` by (fs[ru_drop_inv_def] >> metis_tac[]) >>
  `frame_reachable F vs Ck stk PG G tn fn i s /\ active_inst fn i s` by
    metis_tac[frame_reachable_while_unrestricted,o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  `MEM fn Ck.ctx_functions /\ MEM fn' C'.ctx_functions` by metis_tac[frame_reachable_functions_member] >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ opaque_use_ok fn' /\ wf_function fn'` by
    (drule_all ru_drop_statics >> strip_tac >>
     fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,o2UnitShapeDefsTheory.fn_shape_ok_at_def,EVERY_MEM]) >>
  qpat_assum `drop_pair vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' i t`
    (strip_assume_tac o REWRITE_RULE [drop_pair_def,drop_boundary_def]) >>
  `target = fn'` by metis_tac[optionTheory.SOME_11] >>
  pop_assum SUBST_ALL_TAC >> fs[drop_frame_def,drop_control_def] >>
  `?j. revert_forward_pair bb s.vs_inst_idx j` by
    (qpat_assum `in_revert_forward fn s`
      (strip_assume_tac o PURE_REWRITE_RULE [in_revert_forward_def,revert_forward_at_def]) >>
     metis_tac[revert_forward_pair_def,optionTheory.SOME_11,DECIDE ``a <= a``]) >>
  rename1 `revert_forward_pair bb s.vs_inst_idx j` >>
  `i = EL s.vs_inst_idx bb.bb_instructions` by
    (mp_tac (Q.INST [`inst` |-> `i`] wf_active_lookup) >>
     simp[] >> strip_tac >> fs[get_instruction_def] >> metis_tac[optionTheory.SOME_11]) >>
  `i.inst_opcode = RETURNDATACOPY /\ ?p q r. i.inst_operands = [p;q;r]` by
    (qpat_assum `revert_forward_pair bb s.vs_inst_idx j`
       (strip_assume_tac o PURE_REWRITE_RULE [revert_forward_pair_def]) >>
     fs[get_instruction_def,AllCaseEqs()] >> metis_tac[]) >>
  `MEM i (fn_insts fn') /\ MEM bb fn.fn_blocks` by
    metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts,venomExecPropsTheory.lookup_block_MEM] >>
  `i.inst_outputs = []` by
    (`inst_wf i` by metis_tac[fn_inst_wf_def,fn_insts_mem_block,contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
     qpat_assum `inst_wf i` (mp_tac o PURE_REWRITE_RULE [inst_wf_def]) >> simp[]) >>
  qabbrev_tac `keep = \x. MEM x (fn_insts fn')` >> qabbrev_tac `bt = bb with bb_instructions := FILTER keep bb.bb_instructions` >>
  `revert_forward_pair bt t.vs_inst_idx (LENGTH (FILTER keep (TAKE j bb.bb_instructions))) /\
   EL t.vs_inst_idx bt.bb_instructions = i` by
    (mp_tac (Q.INST [`b` |-> `s.vs_inst_idx`, `e` |-> `j`] ru_drop_window_filter) >>
     fs[Abbr `bt`,Abbr `keep`]) >>
  `SUC s.vs_inst_idx < LENGTH bb.bb_instructions /\ SUC s.vs_inst_idx <= j` by
    (qpat_assum `revert_forward_pair bb s.vs_inst_idx j`
       (strip_assume_tac o PURE_REWRITE_RULE [revert_forward_pair_def]) >>
     fs[get_instruction_def,AllCaseEqs()] >> decide_tac) >>
  `keep (EL (SUC s.vs_inst_idx) bb.bb_instructions)` by
    (mp_tac (Q.INST [`b` |-> `s.vs_inst_idx`, `e` |-> `j`,
       `k` |-> `SUC s.vs_inst_idx`] ru_drop_window_no_alloca) >>
     `s.vs_inst_idx < SUC s.vs_inst_idx` by decide_tac >>
     simp[get_instruction_def,AllCaseEqs(),Abbr `keep`] >> strip_tac >>
     qpat_assum `unused_alloca_drop fn fn'`
       (strip_assume_tac o PURE_REWRITE_RULE [unused_alloca_drop_def]) >>
     simp[fn_insts_def,fn_insts_blocks_MEM,MEM_MAP,MEM_FILTER,PULL_EXISTS] >>
     qexists_tac `bb` >> simp[EL_MEM] >>
     CCONTR_TAC >> qpat_assum `!b i. MEM b fn.fn_blocks /\ _ ==> _`
       (qspecl_then [`bb`,`EL (SUC s.vs_inst_idx) bb.bb_instructions`] mp_tac) >> fs[EL_MEM]) >>
  `SUC t.vs_inst_idx = LENGTH (FILTER keep (TAKE (SUC s.vs_inst_idx) bb.bb_instructions))` by
    (mp_tac (Q.ISPECL [`bb.bb_instructions`,`keep:instruction -> bool`,`s.vs_inst_idx`] filter_take_keep) >>
     qpat_assum `i = EL _ _` SUBST_ALL_TAC >> simp[Abbr `keep`]) >>
  `EL (SUC t.vs_inst_idx) bt.bb_instructions = EL (SUC s.vs_inst_idx) bb.bb_instructions` by
    (mp_tac (Q.ISPECL [`bb.bb_instructions`,`keep:instruction -> bool`,`SUC s.vs_inst_idx`] filter_take_el) >>
     simp[Abbr `bt`,Abbr `keep`]) >>
  qpat_assum `ptr_discipline_of F o2_ptr_ok lo Ck vs` (strip_assume_tac o REWRITE_RULE [ptr_discipline_of_def]) >>
  `EVERY (o2_ptr_ok pmap) Ck.ctx_functions /\ o2_ptr_ok pmap fn` by fs[EVERY_MEM] >>
  `taint_ok fn tn i s` by
    (qpat_assum `!stk PG G tn fn i s. frame_reachable_while _ _ _ _ _ _ _ _ _ _ _ ==> _`
       (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac) >> simp[ptr_state_ok_def]) >>
  `FDOM G SUBSET fn_pv pmap fn` by
    (drule o2_frame_reachable_prov_support >> disch_then (qspec_then `pmap` mp_tac) >> simp[]) >>
  qpat_assum `ld_joint_core _ _ _ _ _ _ _ _ _ _ s t`
    (strip_assume_tac o REWRITE_RULE [ld_joint_core_def,ld_joint_local_fields_def]) >>
  `eval_operand q s = eval_operand q t /\ eval_operand r s = eval_operand r t` by metis_tac[ru_drop_copy_operand] >>
  `IS_SOME (eval_operand p s) <=> IS_SOME (eval_operand p t)` by
    (irule ld_env_operand_defined >>
     `!v. p = Var v ==> MEM v (fn_ir_vars fn')` by metis_tac[ld_active_operand_ir_var,MEM] >>
     metis_tac[]) >>
  qpat_assum `i.inst_opcode = RETURNDATACOPY` (fn th => PURE_REWRITE_TAC [MATCH_MP dse_returndatacopy_step th]) >>
  Cases_on `eval_operand p s` >> Cases_on `eval_operand p t` >>
  Cases_on `eval_operand q t` >> Cases_on `eval_operand r t` >>
  qpat_x_assum `IS_SOME _ <=> IS_SOME _` (strip_assume_tac o SIMP_RULE (srw_ss()) [optionTheory.IS_SOME_DEF]) >> simp[] >>
  rename1 `eval_operand p s = SOME x` >> rename1 `eval_operand p t = SOME y` >>
  rename1 `eval_operand q t = SOME off` >> rename1 `eval_operand r t = SOME len` >>
  IF_CASES_TAC >> simp[] >>
  qabbrev_tac `bytes = TAKE (w2n len) (DROP (w2n off) t.vs_returndata)` >>
  qabbrev_tac `s1 = write_memory_with_expansion (w2n x) bytes s` >>
  qabbrev_tac `t1 = write_memory_with_expansion (w2n y) bytes t` >>
  `LENGTH bytes = w2n len` by (simp[Abbr `bytes`,LENGTH_TAKE_EQ] >> decide_tac) >>
  `read_memory (w2n x) (w2n len) s1 = read_memory (w2n y) (w2n len) t1` by
    (qpat_x_assum `LENGTH bytes = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     simp[Abbr `s1`,Abbr `t1`,read_memory_def,TAKE_APPEND1,LENGTH_DROP,
          LENGTH_write_memory_with_expansion,arithmeticTheory.MAX_DEF,write_memory_with_expansion_read_self]) >>
  gen_tac >> disch_tac >>
  `active_inst fn next (s1 with vs_inst_idx := SUC s.vs_inst_idx)` by
    (`t1.vs_current_bb = t.vs_current_bb /\ s1.vs_current_bb = s.vs_current_bb` by
       simp[Abbr `s1`,Abbr `t1`,write_memory_with_expansion_def,write_memory_def,expand_memory_def] >>
     `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt` by simp[Abbr `bt`,Abbr `keep`] >>
     qpat_x_assum `SUC t.vs_inst_idx = _` (K ALL_TAC) >>
     mp_tac (Q.INST [`fn` |-> `fn'`, `inst` |-> `next`,
       `s` |-> `t1 with vs_inst_idx := SUC t.vs_inst_idx`] wf_active_lookup) >>
     simp[] >> strip_tac >>
     irule contextCodegenRelPropsTheory.lookup_instruction_active >> qexists_tac `bb` >>
     simp[NoAsms] >> conj_tac
     >- (qpat_assum `s1.vs_current_bb = s.vs_current_bb` (fn th => PURE_REWRITE_TAC [th]) >>
         first_assum ACCEPT_TAC) >>
     qpat_assum `get_instruction bt _ = SOME next` mp_tac >>
     qpat_assum `t.vs_inst_idx = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     qpat_assum `EL (SUC t.vs_inst_idx) bt.bb_instructions = _` mp_tac >>
     qpat_assum `SUC s.vs_inst_idx < LENGTH bb.bb_instructions` mp_tac >>
     simp[NoAsms,get_instruction_def,AllCaseEqs()] >> metis_tac[]) >>
  `step_inst fuel Ck i s = OK s1 /\ step_inst fuel C' i t = OK t1` by
    (qpat_assum `i.inst_opcode = RETURNDATACOPY` (fn th => simp[MATCH_MP dse_returndatacopy_step th,Abbr `s1`,Abbr `t1`,Abbr `bytes`])) >>
  asm_rewrite_tac[ru_drop_inv_def] >> conj_tac
  >- (disj2_tac >> conj_tac >- metis_tac[drop_copy_tail] >>
      qexistsl_tac [`bb`,`s.vs_inst_idx`,`j`,`p`,`q`,`r`,`x`,`y`,`len`] >>
      qpat_assum `i = EL _ _` SUBST_ALL_TAC >>
      fs[Abbr `s1`,Abbr `t1`,eval_op_inst_idx,DECIDE ``n < SUC n``,read_memory_def,
         write_memory_with_expansion_def,write_memory_def,expand_memory_def] >>
      metis_tac[read_memory_def]) >>
  mp_tac (Q.SPECL [`F`,`vs`,`C'`,`stk'`,`PG'`,`G'`,`tn'`,`fn'`,`i`,`next`,`t`,`t1`,`fuel`]
    (cj 2 frame_reachable_rules)) >>
  qpat_x_assum `SUC t.vs_inst_idx = _` kall_tac >> simp[is_terminator_def]
QED

(* 11a. An ASSIGN inside a window keeps the pair; ru_drop_core_step excludes
   windows.  Item 11 takes it at the target with the copied range put back
   and returns by drop_assign_frame; drop_copy_input_not_written gives the
   copy's operands the same values after it.  Models: ld_joint_assign_step,
   ld_joint_assign_next. *)
Theorem ru_drop_window_assign:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s stk' PG' G' tn' fn' t fuel.
    ^guarded_source /\ ^source_after /\ i.inst_opcode = ASSIGN /\
    drop_pair vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' i t ==>
    case (step_inst fuel Ck i s, step_inst fuel C' i t) of
      (OK s', OK t') =>
        (!next. active_inst fn' next (t' with vs_inst_idx := SUC t.vs_inst_idx) ==>
           active_inst fn next (s' with vs_inst_idx := SUC s.vs_inst_idx) /\
           drop_pair vs Ck C' lo D
             stk PG (step_prov PG G i s') (step_taint i s s' tn) fn next
             (s' with vs_inst_idx := SUC s.vs_inst_idx)
             stk' PG' (step_prov PG' G' i t') (step_taint i t t' tn') fn' next
             (t' with vs_inst_idx := SUC t.vs_inst_idx))
    | (Error e, Error e') => T
    | _ => F
Proof
  cheat
QED

(* 11. The step of an ASSIGN inside a window: tail arm to tail arm. *)
Theorem ru_drop_assign_step:
  ^drop_input /\ ^lo_facts ==>
  !stk PG G tn fn i s stk' PG' G' tn' fn' t fuel.
    ^guarded_source /\ ^source_after /\ i.inst_opcode <> REVERT /\
    ru_drop_inv vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' i t ==>
    case (step_inst fuel Ck i s, step_inst fuel C' i t) of
      (OK s', OK t') =>
        (!next. active_inst fn' next (t' with vs_inst_idx := SUC t.vs_inst_idx) ==>
           active_inst fn next (s' with vs_inst_idx := SUC s.vs_inst_idx) /\
           ru_drop_inv vs Ck C' lo D
             stk PG (step_prov PG G i s') (step_taint i s s' tn) fn next
             (s' with vs_inst_idx := SUC s.vs_inst_idx)
             stk' PG' (step_prov PG' G' i t') (step_taint i t t' tn') fn' next
             (t' with vs_inst_idx := SUC t.vs_inst_idx))
    | (Error e, Error e') => T
    | _ => F
Proof
  cheat
QED

(* 12. The final use at the window's REVERT, from the tail arm's equal
   bytes. *)
Theorem o2_drop_revert_forward_returndata:
  ^drop_input ==> ^drop_revert_clause
Proof
  cheat
QED

(* Held, admitted. *)
Theorem o2_drop_stop_transfer:
  ^drop_input ==> ^drop_stop_clause
Proof
  cheat
QED

Triviality ru_drop_pair_alloc_bound:
  drop_pair vs C C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
  t.vs_initial_fmp = vs.vs_initial_fmp ==>
  t.vs_fmp = s.vs_fmp /\ t.vs_initial_fmp = s.vs_initial_fmp /\
  t.vs_alloca_next <= s.vs_alloca_next /\ allocas_from lo t /\
  (ctx_has_dalloca C /\ allocas_below_fmp s ==> allocas_below_fmp t)
Proof
  simp_tac bool_ss [drop_pair_def,drop_boundary_def,drop_frame_def,ld_joint_core_def] >>
  strip_tac >>
  fs[ld_joint_local_fields_def,ld_joint_allocas_def,allocas_from_def] >>
  conj_tac >- (fs[ld_joint_geometry_def] >> metis_tac[]) >>
  strip_tac >>
  fs[allocas_below_fmp_def,ld_dyn_floor_ok_def,dyn_floor_def] >>
  metis_tac[]
QED

(* 13a. The allocation half of 13, from the carried relation alone: the
   target's own sites start at lo or above, and end below the dynamic floor
   when the context allocates there. *)
Theorem ru_drop_alloc_bound:
  ru_drop_inv vs C C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' j t ==>
  t.vs_fmp = s.vs_fmp /\ t.vs_initial_fmp = s.vs_initial_fmp /\
  t.vs_alloca_next <= s.vs_alloca_next /\ allocas_from lo t /\
  (ctx_has_dalloca C /\ allocas_below_fmp s ==> allocas_below_fmp t)
Proof
  strip_tac >>
  `t.vs_initial_fmp = vs.vs_initial_fmp` by
    metis_tac[ru_drop_inv_def,ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp] >>
  drule ru_drop_inv_drop_rel >>
  PURE_REWRITE_TAC [drop_rel_def] >> strip_tac
  >- metis_tac[ru_drop_pair_alloc_bound] >>
  qpat_x_assum `drop_revert_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [drop_revert_tail_def]) >>
  `(t with vs_memory := m0).vs_initial_fmp = vs.vs_initial_fmp` by simp[] >>
  drule_all ru_drop_pair_alloc_bound >>
  simp[allocas_from_def,allocas_below_fmp_def] >> metis_tac[]
QED

Triviality ru_drop_driver_ptr_run:
  ^drop_input /\ ^lo_facts /\
  boundary_union_ok F lo vs Ck (ru_drop_inv vs Ck C' lo D) /\
  pulls_back_plain F vs vs Ck C' (ru_drop_inv vs Ck C' lo D) ==>
  ptr_run_ok F lo C' vs
Proof
  strip_tac >>
  drule_all ru_drop_statics >> strip_tac >>
  `ptr_run_ok F lo Ck vs` by fs[ptr_discipline_of_run_ok] >>
  mp_tac (Q.INST [`B` |-> `ru_drop_inv vs Ck C' lo D`,`C` |-> `Ck`,`vs` |-> `vs`,
                  `vs'` |-> `vs`,`C'` |-> `C'`,`lo` |-> `lo`,`retaint` |-> `F`]
             driver_ptr_run_carry_plain) >>
  impl_tac >- (rpt conj_tac >> metis_tac[ptr_run_ok_def]) >>
  disch_then ACCEPT_TAC
QED

Theorem ru_drop_operand_ghosts[local]:
  occurrence_env_ok fl B owners H G /\
  drop_ghosts lo fl sites fn HP H PG G tn PG' G' tn' /\
  (!v. op = Var v ==> MEM v (fn_ir_vars fn)) ==>
  op_taint tn' op = op_taint tn op /\
  (op_prov G' op = NONE <=> op_prov G op = NONE) /\
  (op_prov H op = NONE ==> op_prov G' op = op_prov G op) /\
  (!id b c z. op_prov H op = SOME id /\ FLOOKUP sites id = SOME (b,c,z) ==>
    op_prov G' op = SOME (c,z))
Proof
  Cases_on `op` >> simp[op_taint_def,op_prov_def] >> strip_tac >>
  rename1 `MEM v (fn_ir_vars fn)` >>
  fs[drop_ghosts_def, FLOOKUP_DRESTRICT] >>
  first_x_assum (qspec_then `v` assume_tac) >> gvs[] >>
  Cases_on `FLOOKUP H v` >> simp[drop_site_reloc_def] >>
  rename1 `FLOOKUP H v = SOME id` >>
  `FLOOKUP G v <> NONE` by (fs[occurrence_env_ok_def] >> metis_tac[optionTheory.NOT_SOME_NONE]) >>
  Cases_on `FLOOKUP sites id` >> gvs[] >> PairCases_on `x` >> simp[]
QED

Theorem ru_drop_operand_geometry[local]:
  occurrence_env_ok fl B owners H G /\
  (!id b c z. FLOOKUP sites id = SOME (b,c,z) ==> FLOOKUP B id = SOME (b,z)) /\
  ld_joint_geometry sites X lo owners /\
  ld_dyn_floor_ok fl lo sites X /\
  drop_ghosts lo fl sites fn HP H PG G tn PG' G' tn' /\
  (!v. op = Var v ==> MEM v (fn_ir_vars fn)) /\
  ld_value_agree sites (op_prov H op) {} x y ==>
  (op_prov H op = NONE /\ x = y /\ op_prov G' op = op_prov G op /\
   (!b z. op_prov G op = SOME (b,z) ==> fl <= b)) \/
  (?id b c z. op_prov H op = SOME id /\ FLOOKUP sites id = SOME (b,c,z) /\
     op_prov G op = SOME (b,z) /\ op_prov G' op = SOME (c,z) /\
     lo <= b /\ lo <= c /\ b+z <= fl /\ c+z <= fl /\
     (b <= w2n x /\ w2n x <= b+z ==> w2n y = c+(w2n x-b)))
Proof
  strip_tac >> drule_all ru_drop_operand_ghosts >> strip_tac >>
  drule occurrence_op_erasure >> disch_then (qspec_then `op` assume_tac) >>
  Cases_on `op_prov H op`
  >- (gvs[occurrence_param_ok_def] >>
      metis_tac[o1LowerDloadRelocationKernelTheory.ld_value_agree_clean]) >>
  gvs[occurrence_param_ok_def,o1LowerDloadRelocationKernelTheory.ld_value_agree_pointer] >>
  `op_prov G op = SOME (b,z) /\ op_prov G' op = SOME (c,z)` by metis_tac[] >>
  `lo <= b /\ lo <= c /\ b+z < dimword (:256) /\ c+z < dimword (:256)` by
    metis_tac[ld_joint_geometry_def] >>
  `b+z <= fl /\ c+z <= fl` by metis_tac[ld_dyn_floor_ok_def] >>
  gvs[] >> rpt strip_tac >>
  mp_tac (Q.SPECL [`x`,`b`,`c`,`z`]
    o1LowerDloadAddressArithmeticTheory.lower_dload_translate_endpoint) >> simp[]
QED

Theorem ru_drop_range_geometry[local]:
  occurrence_env_ok fl B owners H G /\
  (!id b c z. FLOOKUP sites id = SOME (b,c,z) ==> FLOOKUP B id = SOME (b,z)) /\
  ld_joint_geometry sites X lo owners /\ ld_dyn_floor_ok fl lo sites X /\
  drop_ghosts lo fl sites fn HP H PG G tn PG' G' tn' /\
  (!v. op = Var v ==> MEM v (fn_ir_vars fn)) /\
  ld_value_agree sites (op_prov H op) {} x y /\ 0 < len /\
  (lo < w2n x+len \/ op_prov G op <> NONE ==>
     ?b z. op_prov G op = SOME (b,z) /\ b <= w2n x /\ w2n x+len <= b+z) ==>
  ((lo < w2n y+len \/ op_prov G' op <> NONE) ==>
     ?b z. op_prov G' op = SOME (b,z) /\ b <= w2n y /\ w2n y+len <= b+z) /\
  (!k. k < len /\ w2n y+k IN tn'.t_mem ==> w2n x+k IN tn.t_mem)
Proof
  strip_tac >> drule_all ru_drop_operand_geometry >> strip_tac
  >- (gvs[] >> rpt strip_tac >>
      `w2n x+k < lo \/ fl <= w2n x+k` by
        (Cases_on `w2n x+len <= lo` >- decide_tac >>
         `lo < len+w2n x` by decide_tac >>
         `?b z. op_prov G op = SOME (b,z) /\ b <= w2n x /\ w2n x+len <= b+z`
           by metis_tac[arithmeticTheory.ADD_COMM] >> `fl <= b` by metis_tac[] >> decide_tac) >>
      fs[drop_ghosts_def] >> metis_tac[]) >>
  `b <= w2n x /\ w2n x+len <= b+z` by
    (qpat_x_assum `lo < w2n x+len \/ _ ==> _` mp_tac >> simp[]) >>
  `w2n y = c+(w2n x-b)` by (first_x_assum irule >> decide_tac) >>
  conj_tac
  >- (strip_tac >> qexistsl_tac [`c`,`z`] >> simp[] >> decide_tac) >>
  rpt strip_tac >>
  `w2n x-b+k < z /\ w2n x+k = b+(w2n x-b+k) /\
   w2n y+k = c+(w2n x-b+k)` by decide_tac >>
  qpat_assum `drop_ghosts _ _ _ _ _ _ _ _ _ _ _ _`
    (mp_tac o cj 5 o PURE_REWRITE_RULE [drop_ghosts_def]) >>
  disch_then (qspecl_then [`id`,`b`,`c`,`z`,`w2n x-b+k`] mp_tac) >>
  PURE_ASM_REWRITE_TAC [] >> metis_tac[]
QED

Theorem ru_drop_descriptor_size_scalar[local]:
  ptr_use_o2_ok P pv i /\
  (mem_read_ops i = SOME ops \/ mem_write_ops i = SOME ops) /\
  ops.iao_max_size = SOME (Var v) ==> v NOTIN pv
Proof
  strip_tac >> strip_tac >>
  `MEM (Var v) i.inst_operands` by
    metis_tac[lowerDloadDescriptorObservationTheory.ld_descriptor_size_operand,operand_distinct] >>
  `ptr_addr_only v i` by
    (qpat_assum `ptr_use_o2_ok _ _ _` (mp_tac o REWRITE_RULE [ptr_use_o2_ok_def]) >>
     disch_then (mp_tac o Q.SPEC `v` o cj 2) >> simp[] >>
     Cases_on `i.inst_opcode` >> fs[mem_read_ops_def,mem_write_ops_def,is_pointer_preserving_op_def]) >>
  Cases_on `i.inst_opcode` >>
  FIRST [gvs[mem_read_ops_def,mem_write_ops_def,AllCaseEqs()]] >>
  FIRST [gvs[ptr_addr_only_def,mem_read_ops_def,mem_write_ops_def,AllCaseEqs()]] >>
  rpt (qpat_x_assum `REVERSE _ = _` (mp_tac o AP_TERM ``REVERSE : operand list -> operand list``) >>
       simp[REVERSE_REVERSE]) >>
  FIRST [gvs[GSYM FILTER_REVERSE]] >> FIRST [rw[]] >> FIRST [gvs[]] >>
  FIRST [rpt (BasicProvers.FULL_CASE_TAC >> gvs[])] >>
  strip_tac >> qpat_x_assum `FILTER _ _ = _`
    (mp_tac o AP_TERM ``REVERSE : operand list -> operand list``) >>
  pure_rewrite_tac[GSYM FILTER_REVERSE] >> asm_rewrite_tac[FILTER,REVERSE_DEF,CONS_11] >> simp[]
QED

Theorem ru_drop_ordinary_ranges[local]:
  ld_joint_core fl lo D owners B H G sites fn' tn s t /\
  drop_ghosts lo fl sites fn' HP H PG G tn PG' G' tn' /\
  ptr_use_o2_ok P pv i /\ FDOM G SUBSET pv /\ i.inst_opcode <> DRET /\
  active_inst fn' i t /\ opaque_use_ok fn' /\
  access_ok lo G fn i s /\ taint_ok fn tn i s /\ ~in_revert_forward fn s /\
  ((desc = mem_read_ops i /\ ranges = source_memory_read_ranges i) \/
   (desc = mem_write_ops i /\ ranges = source_memory_write_ranges i)) /\
  MEM (off,len) (ranges t) /\ 0 < len ==>
  ?src. MEM (src,len) (ranges s) /\
    ((lo < off+len \/ ?ops. desc = SOME ops /\ op_prov G' ops.iao_ofst <> NONE) ==>
      ?ops v b z. desc = SOME ops /\ ops.iao_ofst = Var v /\
        FLOOKUP G' v = SOME (b,z) /\ b <= off /\ off+len <= b+z) /\
    (!k. k < len /\ off+k IN tn'.t_mem ==> src+k IN tn.t_mem)
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  qpat_assum `ld_joint_core _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ld_joint_core_def,ld_joint_local_fields_def]) >>
  `!op v. MEM op i.inst_operands /\ op = Var v ==> MEM v (fn_ir_vars fn')` by
    metis_tac[ld_active_operand_ir_var] >>
  `!op y. MEM op i.inst_operands /\ eval_operand op t = SOME y ==>
       ?x. eval_operand op s = SOME x` by
    (rpt strip_tac >> mp_tac (Q.INST [`fn` |-> `fn'`] ld_env_operand_defined) >>
     simp[] >> metis_tac[optionTheory.IS_SOME_EXISTS]) >>
  `!ops szop. (mem_read_ops i = SOME ops \/ mem_write_ops i = SOME ops) /\
      ops.iao_max_size = SOME szop ==> eval_operand szop s = eval_operand szop t` by (
    rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
    Cases_on `?w. szop = Lit w` >- fs[eval_operand_def] >>
    `MEM szop i.inst_operands` by
      metis_tac[lowerDloadDescriptorObservationTheory.ld_descriptor_size_operand] >>
    `~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET]` by
      metis_tac[lowerDloadDescriptorObservationTheory.ld_descriptor_offset_operand] >>
    `op_prov G szop = NONE` by
      (Cases_on `szop` >> simp[op_prov_def] >> rename1 `FLOOKUP G v` >>
       Cases_on `FLOOKUP G v` >> simp[] >>
       `v IN pv` by fs[SUBSET_DEF,FLOOKUP_DEF] >>
       metis_tac[ru_drop_descriptor_size_scalar]) >>
    `op_prov H szop = NONE` by
      (drule occurrence_op_erasure >> disch_then (qspec_then `szop` mp_tac) >>
       Cases_on `op_prov H szop` >> simp[occurrence_param_ok_def]) >>
    `op_taint tn szop = {}` by
      metis_tac[lowerDloadDescriptorObservationTheory.ld_descriptor_size_clean] >>
    `!v. szop = Var v ==> ~retpc_var fn' v` by
      (gen_tac >> disch_then SUBST_ALL_TAC >> irule ld_active_operand_non_retpc >> simp[] >>
       qexistsl_tac [`i`,`t`] >> fs[retpc_use_ok_def]) >>
    irule ld_env_operand_clean >> simp[] >> qexistsl_tac [`H`,`fn'`,`sites`,`tn`] >> simp[] >> metis_tac[]) >>
  `?ops x y. desc = SOME ops /\ MEM ops.iao_ofst i.inst_operands /\
    eval_operand ops.iao_ofst s = SOME x /\ eval_operand ops.iao_ofst t = SOME y /\
    off = w2n y /\ MEM (w2n x,len) (ranges s)` by
    (mp_tac (Q.SPECL [`i`,`s`,`t`] lowerDloadRangeTransportTheory.ld_single_access_range_transport) >>
     simp[] >> strip_tac >> gvs[] >> metis_tac[]) >>
  `~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET] /\ op_taint tn ops.iao_ofst = {}` by
    metis_tac[lowerDloadDescriptorObservationTheory.ld_descriptor_offset_operand,
              lowerDloadDescriptorObservationTheory.ld_descriptor_offset_clean] >>
  `!v. ops.iao_ofst = Var v ==> ~retpc_var fn' v` by
    (gen_tac >> strip_tac >> irule ld_active_operand_non_retpc >> simp[] >> qexistsl_tac [`i`,`t`] >>
     fs[retpc_use_ok_def]) >>
  `ld_value_agree sites (op_prov H ops.iao_ofst) {} x y` by
    (mp_tac (Q.INST [`fn` |-> `fn'`, `op` |-> `ops.iao_ofst`] ld_env_operand_value) >>
     impl_tac >- metis_tac[] >>
     simp[]) >>
  `lo < w2n x+len \/ op_prov G ops.iao_ofst <> NONE ==>
    ?b z. op_prov G ops.iao_ofst = SOME (b,z) /\ b <= w2n x /\ w2n x+len <= b+z` by
    (disch_tac >> `len <> 0` by decide_tac >>
     qpat_assum `access_ok lo G fn i s` (mp_tac o REWRITE_RULE [access_ok_def]) >>
     simp[] >> strip_tac >>
     `?v b z. ops.iao_ofst = Var v /\ FLOOKUP G v = SOME (b,z) /\
       b <= w2n x /\ w2n x+len <= b+z` by
       (qpat_assum `desc = _ /\ _ \/ _` strip_assume_tac >> gvs[] >>
        qpat_x_assum `!off len. MEM (off,len) (source_memory_read_ranges i s) /\ _ ==> _`
          (qspecl_then [`w2n x`,`len`] mp_tac) >>
        qpat_x_assum `!off len. MEM (off,len) (source_memory_write_ranges i s) /\ _ ==> _`
          (qspecl_then [`w2n x`,`len`] mp_tac) >> simp[]) >>
     fs[op_prov_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`op` |-> `(ops:inst_access_ops).iao_ofst`,
                  `fn` |-> `fn'`, `X` |-> `FEMPTY : (num#num) |-> (num#num)`]
                (Q.INST_TYPE [`:'a` |-> `:num`] ru_drop_range_geometry)) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  qexists_tac `w2n x` >> simp[] >> rpt strip_tac
  >- (`?b z. op_prov G' ops.iao_ofst = SOME (b,z) /\ b <= w2n y /\ w2n y+len <= b+z`
        by (qpat_x_assum `lo < w2n y+len \/ _ ==> _` mp_tac >> simp[]) >>
      Cases_on `ops.iao_ofst` >> fs[op_prov_def] >> metis_tac[]) >>
  metis_tac[arithmeticTheory.ADD_COMM]
QED

Theorem ru_drop_compare[local]:
  ld_joint_core fl lo D owners B H G sites fn' tn s t /\
  drop_ghosts lo fl sites fn' HP H PG G tn PG' G' tn' /\
  active_inst fn' i t /\ opaque_use_ok fn' /\
  access_ok lo G fn i s /\ taint_ok fn tn i s /\
  (i.inst_opcode = LT \/ i.inst_opcode = GT \/ i.inst_opcode = EQ) /\
  i.inst_operands = [Var u; Var w] /\ (u IN FDOM G' \/ w IN FDOM G') ==>
  ?b sz x y. FLOOKUP G' u = SOME (b,sz) /\ FLOOKUP G' w = SOME (b,sz) /\
    0 < sz /\ eval_operand (Var u) t = SOME x /\ eval_operand (Var w) t = SOME y /\
    b <= w2n x /\ w2n x <= b+sz /\ b <= w2n y /\ w2n y <= b+sz
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  qpat_assum `ld_joint_core _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ld_joint_core_def,ld_joint_local_fields_def]) >>
  `!v. v = u \/ v = w ==> MEM v (fn_ir_vars fn') /\ ~retpc_var fn' v` by
    (gen_tac >> disch_tac >> `MEM (Var v) i.inst_operands` by fs[] >>
     conj_tac
     >- (irule ld_active_operand_ir_var >> qexistsl_tac [`i`,`t`] >> simp[]) >>
     irule ld_active_operand_non_retpc >> simp[] >> qexistsl_tac [`i`,`t`] >> fs[retpc_use_ok_def]) >>
  `!v. v = u \/ v = w ==> (v IN FDOM G' <=> v IN FDOM G)` by
    (rpt gen_tac >> disch_tac >>
     mp_tac (Q.INST [`op` |-> `Var v`, `fn` |-> `fn'`] ru_drop_operand_ghosts) >>
     impl_tac >- (simp[] >> metis_tac[]) >> simp[op_prov_def,FLOOKUP_DEF]) >>
  `u IN FDOM G \/ w IN FDOM G` by metis_tac[] >>
  `?b sz x y. FLOOKUP G u = SOME (b,sz) /\ FLOOKUP G w = SOME (b,sz) /\
    0 < sz /\ eval_operand (Var u) s = SOME x /\ eval_operand (Var w) s = SOME y /\
    b <= w2n x /\ w2n x <= b+sz /\ b <= w2n y /\ w2n y <= b+sz` by
    (qpat_assum `access_ok lo G fn i s` (mp_tac o cj 2 o REWRITE_RULE [access_ok_def]) >>
     disch_then (qspecl_then [`u`,`w`] mp_tac) >> simp[]) >>
  `!v. v = u \/ v = w ==> op_taint tn (Var v) = {}` by
    (gen_tac >> disch_tac >> irule (Q.INST_TYPE [`:'a` |-> `:ir_function`] lowerDloadSafetyValuesTheory.ld_numeric_operand_untainted) >>
     qexistsl_tac [`fn`,`i`,`s`] >> fs[]) >>
  `!v z. (v = u \/ v = w) /\ eval_operand (Var v) s = SOME z ==>
    ?z'. eval_operand (Var v) t = SOME z' /\ ld_value_agree sites (op_prov H (Var v)) {} z z'` by
    (rpt gen_tac >> strip_tac >> mp_tac (Q.INST [`fn` |-> `fn'`, `op` |-> `Var v`, `x` |-> `z`] ld_env_operand_value) >>
     impl_tac >- (simp[] >> metis_tac[]) >> simp[]) >>
  `?x' y'. eval_operand (Var u) t = SOME x' /\ eval_operand (Var w) t = SOME y' /\
    ld_value_agree sites (op_prov H (Var u)) {} x x' /\ ld_value_agree sites (op_prov H (Var w)) {} y y'` by
    metis_tac[] >>
  `!v z z'. (v = u \/ v = w) /\ ld_value_agree sites (op_prov H (Var v)) {} z z' /\
    b <= w2n z /\ w2n z <= b+sz ==>
    (FLOOKUP G' v = SOME (b,sz) /\ z=z' /\ fl <= b) \/
    (?id c. FLOOKUP sites id = SOME (b,c,sz) /\ FLOOKUP G' v = SOME (c,sz) /\
      b+sz <= fl /\ w2n z' = c+(w2n z-b))` by (
    rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
    mp_tac (Q.INST [`op` |-> `Var v`, `fn` |-> `fn'`, `x` |-> `z`, `y` |-> `z'`,
      `X` |-> `FEMPTY : (num#num) |-> (num#num)`]
      (Q.INST_TYPE [`:'a` |-> `:num`] ru_drop_operand_geometry)) >>
    impl_tac >- (simp[] >> metis_tac[]) >>
    `FLOOKUP G v = SOME (b,sz)` by metis_tac[] >>
    simp[op_prov_def] >> rpt strip_tac >> gvs[] >> metis_tac[]) >>
  qpat_x_assum `!v z z'. _ ==> _` (fn th =>
    mp_tac (Q.SPECL [`u`,`x`,`x'`] th) >> mp_tac (Q.SPECL [`w`,`y`,`y'`] th)) >>
  simp[] >> rpt strip_tac >> gvs[] >>
  `c = c'` by
    (Cases_on `id = id'` >- gvs[] >>
     `b+sz <= b` by metis_tac[ld_joint_geometry_def] >> decide_tac) >>
  gvs[] >> decide_tac
QED

Theorem ru_drop_taint_operands[local]:
  ld_joint_core fl lo D owners B H G sites fn' tn s t /\
  drop_ghosts lo fl sites fn' HP H PG G tn PG' G' tn' /\
  (i.inst_opcode = MUL ==> ptr_use_o2_ok P pv i) /\ FDOM G SUBSET pv /\
  active_inst fn' i t /\ opaque_use_ok fn' /\ taint_ok fn tn i s ==>
  !op. MEM op i.inst_operands /\ op_taint tn' op <> {} ==>
    i.inst_opcode = ASSIGN \/
    (i.inst_opcode = MUL /\
      ?b. (i.inst_operands = [op;b] \/ i.inst_operands = [b;op]) /\
        op_taint tn' b = {} /\ (eval_operand b t = SOME 0w \/ eval_operand b t = SOME 1w)) \/
    ((i.inst_opcode = SHL \/ i.inst_opcode = SHR \/ i.inst_opcode = SAR) /\
      ?n. i.inst_operands = [n;op] /\ op_taint tn' n = {}) \/
    ((i.inst_opcode = MSTORE \/ i.inst_opcode = SSTORE \/
      i.inst_opcode = TSTORE \/ i.inst_opcode = ISTORE) /\
      ?a. i.inst_operands = [a;op] /\ op_taint tn' a = {})
Proof
  strip_tac >>
  `!op. MEM op i.inst_operands ==> op_taint tn' op = op_taint tn op` by
    (rpt strip_tac >> mp_tac (Q.INST [`fn` |-> `fn'`] ru_drop_operand_ghosts) >>
     impl_tac >- metis_tac[ld_joint_core_def,ld_active_operand_ir_var] >> simp[]) >>
  `i.inst_opcode = MUL ==> !b. MEM b i.inst_operands /\ op_taint tn b = {} ==>
     eval_operand b s = eval_operand b t` by (
    strip_tac >> rpt strip_tac >>
    qpat_assum `ld_joint_core _ _ _ _ _ _ _ _ _ _ _ _`
      (strip_assume_tac o REWRITE_RULE [ld_joint_core_def,ld_joint_local_fields_def]) >>
    `op_prov G b = NONE` by
      (Cases_on `b` >> simp[op_prov_def] >> rename1 `FLOOKUP G v` >>
       Cases_on `FLOOKUP G v` >> simp[] >> `v IN pv` by fs[SUBSET_DEF,FLOOKUP_DEF] >>
       fs[ptr_use_o2_ok_def,is_pointer_preserving_op_def,ptr_addr_only_def,mem_read_ops_def,mem_write_ops_def] >> metis_tac[]) >>
    `op_prov H b = NONE` by
      (drule occurrence_op_erasure >> disch_then (qspec_then `b` mp_tac) >>
       Cases_on `op_prov H b` >> simp[occurrence_param_ok_def]) >>
    `!v. b = Var v ==> MEM v (fn_ir_vars fn') /\ ~retpc_var fn' v` by
      (gen_tac >> disch_then SUBST_ALL_TAC >> conj_tac
       >- metis_tac[ld_active_operand_ir_var] >>
       irule ld_active_operand_non_retpc >> simp[] >> qexistsl_tac [`i`,`t`] >> fs[retpc_use_ok_def]) >>
    irule ld_env_operand_clean >> simp[] >> qexistsl_tac [`H`,`fn'`,`sites`,`tn`] >> simp[] >> metis_tac[]) >>
  rpt strip_tac >>
  qpat_assum `taint_ok fn tn i s` (mp_tac o cj 1 o REWRITE_RULE [taint_ok_def]) >>
  disch_then (qspec_then `op` mp_tac) >> simp[] >>
  impl_tac >- metis_tac[] >> strip_tac >> gvs[] >> metis_tac[MEM]
QED

Theorem ru_drop_pair_ptr_state[local]:
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\f. wf_ssa f) C.ctx_functions /\
  o1_ctx_shape_at ShapeO2 C' /\
  ptr_discipline_of F o2_ptr_ok lo C vs /\
  ptr_state_ok lo G tn fn i s /\
  ~(in_revert_forward fn s /\ i.inst_opcode = REVERT) /\
  drop_pair vs C C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' j t ==>
  ptr_state_ok lo G' tn' fn' j t
Proof
  strip_tac >> qhdtm_assum `drop_pair` (strip_assume_tac o REWRITE_RULE [drop_pair_def]) >> gvs[] >>
  `ld_joint_core (dyn_floor C vs) lo D (a::MAP (\u. u.of_owner) U) B H G sites fn' tn s t` by
    metis_tac[drop_boundary_core] >>
  `frame_reachable F vs C stk PG G tn fn i s /\ unused_alloca_drop fn fn' /\
    drop_frame sites lo a fn fn' HP s t` by
    (gvs[drop_boundary_def] >> metis_tac[occ_frame_reachable_projection]) >>
  `MEM fn C.ctx_functions /\ active_inst fn i s /\ MEM fn' C'.ctx_functions` by
    metis_tac[frame_reachable_functions_member,o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active,
              venomInstTheory.lookup_function_MEM] >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ opaque_use_ok fn'` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,o2UnitShapeDefsTheory.fn_shape_ok_at_def,EVERY_MEM] >>
  qpat_assum `ptr_discipline_of F o2_ptr_ok lo C vs`
    (strip_assume_tac o REWRITE_RULE [ptr_discipline_of_def]) >>
  `EVERY (o2_ptr_ok pmap) C.ctx_functions /\ o2_ptr_ok pmap fn` by fs[EVERY_MEM] >>
  `FDOM G SUBSET fn_pv pmap fn` by
    (drule o2_frame_reachable_prov_support >> disch_then (qspec_then `pmap` mp_tac) >> simp[]) >>
  `MEM i (fn_insts fn)` by metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  `i.inst_opcode <> DRET /\ (i.inst_opcode <> SETFMP ==> ptr_use_o2_ok pmap (fn_pv pmap fn) i)` by
    (qpat_assum `o2_ptr_ok pmap fn` (mp_tac o Q.SPEC `i` o cj 2 o PURE_REWRITE_RULE [o2_ptr_ok_def]) >> simp[] >> strip_tac >> fs[]) >>
  fs[ptr_state_ok_def] >>
  mp_tac (Q.INST [`fl` |-> `dyn_floor C vs`,`owners` |-> `a::MAP (\u. u.of_owner) U`,
                  `i` |-> `i`,`P` |-> `pmap`,`pv` |-> `fn_pv pmap fn`]
                 (Q.INST_TYPE [`:'a` |-> `:ir_function`] ru_drop_taint_operands)) >>
  impl_tac >- simp[] >> strip_tac >>
  `in_revert_forward fn s ==> in_revert_forward fn' t /\ i.inst_opcode = RETURNDATACOPY` by (
    strip_tac >> drule_all wf_active_lookup >> strip_tac >>
    `revert_forward_at bb s.vs_inst_idx` by fs[in_revert_forward_def] >>
    `i.inst_opcode = RETURNDATACOPY` by metis_tac[memSafeRunTheory.revert_forward_at_opcode] >>
    simp[] >>
    qpat_assum `drop_frame _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [drop_frame_def,drop_control_def]) >>
    `bb' = bb` by metis_tac[optionTheory.SOME_11] >> gvs[] >>
    `MEM bb fn.fn_blocks` by metis_tac[venomExecPropsTheory.lookup_block_MEM] >>
    fs[in_revert_forward_def,revert_forward_at_def] >>
    metis_tac[ru_drop_window_filter]) >>
  Cases_on `in_revert_forward fn s`
  >- fs[access_ok_def,taint_ok_def,source_memory_read_ranges_def] >>
  Cases_on `i.inst_opcode = SETFMP`
  >- fs[access_ok_def,taint_ok_def,source_memory_read_ranges_def,source_memory_write_ranges_def] >>
  mp_tac (Q.GENL [`desc`,`ranges`,`off`,`len`]
    (Q.INST [`fl` |-> `dyn_floor C vs`,`owners` |-> `a::MAP (\u. u.of_owner) U`,
        `P` |-> `pmap`,`pv` |-> `fn_pv pmap fn`] ru_drop_ordinary_ranges)) >>
  simp[] >> strip_tac >>
  simp[access_ok_def,taint_ok_def] >> rpt conj_tac
  >- (strip_tac >> conj_tac >> rpt gen_tac >>
      disch_then (map_every ASSUME_TAC o CONJUNCTS) >> `0 < len` by decide_tac
      >- (qpat_assum `!desc ranges off len. _ ==> _`
        (qspecl_then [`mem_write_ops i`,`source_memory_write_ranges i`,`off`,`len`] mp_tac) >>
        simp[] >> strip_tac >> fs[] >> metis_tac[]) >>
      qpat_assum `!desc ranges off len. _ ==> _`
        (qspecl_then [`mem_read_ops i`,`source_memory_read_ranges i`,`off`,`len`] mp_tac) >>
      simp[] >> strip_tac >> fs[] >> metis_tac[])
  >- (rpt gen_tac >> disch_tac >>
      mp_tac (Q.INST [`fl` |-> `dyn_floor C vs`,`owners` |-> `a::MAP (\u. u.of_owner) U`] ru_drop_compare) >>
      simp[]) >>
  rpt gen_tac >> strip_tac >>
  `0 < len` by decide_tac >>
  qpat_assum `!desc ranges off len. _ ==> _`
    (qspecl_then [`mem_read_ops i`,`source_memory_read_ranges i`,`off`,`len`] mp_tac) >>
  simp[] >> strip_tac >>
  rename1 `off <= k` >>
  `k - off < len /\ off+(k-off) = k` by decide_tac >>
  `src+(k-off) IN tn.t_mem` by metis_tac[arithmeticTheory.ADD_COMM] >>
  qpat_assum `taint_ok fn tn i s` (mp_tac o cj 2 o REWRITE_RULE [taint_ok_def]) >>
  disch_then (qspecl_then [`src`,`len`,`src+(k-off)`] mp_tac) >> simp[] >> decide_tac
QED

Theorem ru_drop_tail_ptr_state[local]:
  o1_ctx_shape_at ShapeO2 C' /\ EVERY (\f. wf_ssa f) C'.ctx_functions /\
  ptr_state_ok lo G tn fn i s /\
  drop_revert_tail vs C C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
  frame_reachable F vs C' stk' PG' G' tn' fn' j t ==>
  ptr_state_ok lo G' tn' fn' j t
Proof
  strip_tac >>
  `MEM fn' C'.ctx_functions /\ active_inst fn' j t` by
    metis_tac[frame_reachable_functions_member,o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  `wf_function fn' /\ fn_inst_wf fn' /\ wf_ssa fn' /\ venom_wf C'` by
    (fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM,venom_wf_def,wf_invoke_targets_def,fn_invoke_ok_def] >> metis_tac[]) >>
  qhdtm_assum `drop_revert_tail` (strip_assume_tac o REWRITE_RULE [drop_revert_tail_def]) >>
  drule_all wf_active_lookup >> strip_tac >> gvs[] >>
  qhdtm_assum `drop_pair` (strip_assume_tac o REWRITE_RULE [drop_pair_def]) >> gvs[] >>
  `!op. MEM op i.inst_operands ==> op_taint tn' op = op_taint tn op` by
    (rpt strip_tac >> Cases_on `op` >> simp[op_taint_def] >>
     rename1 `MEM (Var v) i.inst_operands` >>
     `MEM v (fn_ir_vars fn')` by metis_tac[ld_active_operand_ir_var] >>
     fs[drop_ghosts_def,FLOOKUP_DRESTRICT]) >>
  `i.inst_opcode = ASSIGN \/ i.inst_opcode = REVERT` by
    metis_tac[ru_drop_window_no_alloca,optionTheory.SOME_11] >>
  Cases_on `i.inst_opcode = ASSIGN`
  >- fs[ptr_state_ok_def,access_ok_def,taint_ok_def,source_memory_write_ranges_def,source_memory_read_ranges_def] >>
  gvs[] >>
  `i.inst_opcode = REVERT` by fs[] >>
  `t.vs_inst_idx = e` by
    (mp_tac (Q.SPECL [`bb`,`b`,`e`,`t.vs_inst_idx`,`i`] revert_forward_pair_interval_opcode) >>
     fs[]) >>
  `in_revert_forward fn' t` by (simp[in_revert_forward_def,revert_forward_at_def] >> metis_tac[]) >>
  `!op. MEM op i.inst_operands ==> op_taint tn' op = {}` by
    (fs[ptr_state_ok_def,taint_ok_def] >> metis_tac[]) >>
  simp[ptr_state_ok_def,access_ok_def,taint_ok_def] >> conj_tac
  >- metis_tac[] >>
  rpt gen_tac >> CCONTR_TAC >> fs[] >>
  `MEM i (fn_insts fn')` by metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  `inst_wf i` by metis_tac[mem2varProofsTheory.fn_inst_wf_MEM] >>
  `?q szop. i.inst_operands = [q;szop]` by
    (qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def,LENGTH_EQ_NUM_compute] >> strip_tac >> gvs[]) >>
  `memory_range_of_operands p rds t = memory_range_of_operands q szop t` by
    metis_tac[drop_revert_operands] >>
  `source_memory_read_ranges i t = memory_range_of_operands p rds t` by
    (simp[source_memory_read_ranges_def]) >>
  `i' IN range_bytes (memory_range_of_operands p rds t)` by
    (simp[range_bytes_def] >> qexistsl_tac [`off`,`len`] >> simp[] >> metis_tac[]) >>
  metis_tac[DISJOINT_DEF,IN_INTER,NOT_IN_EMPTY]
QED

(* 13. Pointer safety of the pair, and the driver's pointer run. *)
Theorem ru_drop_ptr_run:
  ^drop_input /\ ^lo_facts /\ ^drop_stop_clause ==>
  boundary_union_ok F lo vs Ck (ru_drop_inv vs Ck C' lo D) /\
  (pulls_back_plain F vs vs Ck C' (ru_drop_inv vs Ck C' lo D) ==> ptr_run_ok F lo C' vs)
Proof
  strip_tac >>
  drule_all ru_drop_statics >> strip_tac >>
  `boundary_union_ok F lo vs Ck (ru_drop_inv vs Ck C' lo D)` by (
    simp_tac bool_ss [boundary_union_ok_def] >>
    qx_genl_tac [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,`stk'`,`PG'`,`G'`,`tn'`,`fn'`,`j`,`t`] >>
    disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
    drule ru_drop_alloc_bound >> strip_tac >> asm_rewrite_tac[] >>
    Cases_on `decode_stop G tn fn s`
    >- (qpat_assum `^drop_stop_clause` (qspecl_then
          [`lo`,`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,`stk'`,`PG'`,`G'`,`tn'`,`fn'`,`j`,`t`] mp_tac) >>
        simp[]) >>
    `ptr_state_ok lo G tn fn i s` by metis_tac[] >>
    `frame_reachable F vs Ck stk PG G tn fn i s` by metis_tac[frame_reachable_while_unrestricted] >>
    `active_inst fn i s /\ MEM fn Ck.ctx_functions` by
      metis_tac[o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active,frame_reachable_functions_member] >>
    qpat_x_assum `ru_drop_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
      (strip_assume_tac o REWRITE_RULE [ru_drop_inv_def])
    >- (`wf_function fn` by fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
        `~(in_revert_forward fn s /\ i.inst_opcode = REVERT)` by (
          strip_tac >>
          drule_all wf_active_lookup >> strip_tac >>
          qpat_x_assum `in_revert_forward fn s`
            (qx_choose_then `win` (CONJUNCTS_THEN2 ASSUME_TAC (qx_choose_then `k` assume_tac)) o
             REWRITE_RULE [in_revert_forward_def,revert_forward_at_def]) >>
          `get_instruction win s.vs_inst_idx = SOME i` by gvs[] >>
          qpat_x_assum `revert_forward_pair win s.vs_inst_idx k \/ _` strip_assume_tac
          >- (qpat_assum `revert_forward_pair win s.vs_inst_idx k`
                (assume_tac o CONJUNCT1 o REWRITE_RULE [revert_forward_pair_def]) >>
              mp_tac (Q.SPECL [`win`,`s.vs_inst_idx`,`k`,`s.vs_inst_idx`,`i`]
                revert_forward_pair_interval_opcode) >> simp[]) >>
          qpat_assum `revert_forward_pair win k s.vs_inst_idx`
            (assume_tac o CONJUNCT1 o REWRITE_RULE [revert_forward_pair_def]) >>
          qpat_x_assum `~(?bb b e. _ /\ revert_forward_pair bb b e /\ _)`
            mp_tac >> simp_tac bool_ss [] >>
          qexistsl_tac [`win`,`k`,`s.vs_inst_idx`] >> simp[]) >>
        disj1_tac >>
        metis_tac[ru_drop_pair_ptr_state]) >>
    disj1_tac >> metis_tac[ru_drop_tail_ptr_state]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  strip_tac >> metis_tac[ru_drop_driver_ptr_run]
QED

Triviality ru_drop_taint_partner:
  ^drop_input /\ ^lo_facts /\
  pulls_back_plain F vs vs Ck C' (ru_drop_inv vs Ck C' lo D) ==>
  !stk' PG' G' tn' fn' j t.
    frame_reachable F vs C' stk' PG' G' tn' fn' j t /\
    ~MEM j.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP; RETURNDATACOPY; ASSIGN; REVERT] /\
    ~decodeAbortDefs$pure_decode_opcode j.inst_opcode ==>
    ?stk PG G tn fn i s.
      ^guarded_source /\ active_inst fn i s /\ i = j /\
      ~^source_after /\ ~in_revert_forward fn s /\
      drop_pair vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' j t
Proof
  strip_tac >> `o1_ctx_shape_at ShapeO2 Ck` by metis_tac[ru_drop_statics] >>
  rpt gen_tac >> strip_tac >>
  `frame_reachable_while F ^not_stopped vs C' stk' PG' G' tn' fn' j t` by
    (drule decodeStopReachTheory.frame_reachable_outside_decode_window >> fs[]) >>
  qhdtm_assum `pulls_back_plain` (strip_assume_tac o REWRITE_RULE [pulls_back_plain_def]) >>
  first_x_assum drule >> rewrite_tac[pullback_at_def] >> strip_tac >>
  rename1 `ru_drop_inv vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' j t` >>
  `i = j` by fs[ru_drop_inv_def,drop_revert_tail_def,drop_pair_def] >>
  `frame_reachable F vs Ck stk PG G tn fn i s` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  `active_inst fn i s /\ MEM fn Ck.ctx_functions` by
    metis_tac[o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active,frame_reachable_functions_member] >>
  `wf_function fn` by fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME i` by
     (irule lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> fs[wf_function_def]) >>
  `~decode_stop G tn fn s` by (strip_tac >> drule_all decode_stop_head_opcode >> fs[]) >>
  `~^source_after` by (CCONTR_TAC >> gvs[] >>
     `b <= s.vs_inst_idx` by decide_tac >> drule_all revert_forward_pair_interval_opcode >> fs[]) >>
  `~in_revert_forward fn s` by
    (simp[in_revert_forward_def] >> strip_tac >> drule_all memSafeRunTheory.revert_forward_at_opcode >> fs[]) >>
  qexistsl_tac [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] >> gvs[ru_drop_inv_def] >> metis_tac[]
QED

Triviality ru_drop_request_taint:
  ^drop_input /\ ^lo_facts /\
  pulls_back_plain F vs vs Ck C' (ru_drop_inv vs Ck C' lo D) ==>
  !stk' PG' G' tn' fn' j t fuel t'.
    frame_reachable F vs C' stk' PG' G' tn' fn' j t /\ active_inst fn' j t /\
    j.inst_opcode <> INVOKE /\ step_inst fuel C' j t = OK t' /\
    LENGTH t.vs_requests < LENGTH t'.vs_requests ==>
    ?stk PG G tn fn i s s' fuel0.
      frame_reachable F vs Ck stk PG G tn fn i s /\ active_inst fn i s /\
      i.inst_opcode <> INVOKE /\ step_inst fuel0 Ck i s = OK s' /\
      LENGTH s.vs_requests < LENGTH s'.vs_requests /\
      t.vs_call_ctx.cc_address = s.vs_call_ctx.cc_address /\
      storage_agree_except
        (D.d_stor s.vs_call_ctx.cc_address (s.vs_accounts s.vs_call_ctx.cc_address).storage)
        (s.vs_accounts s.vs_call_ctx.cc_address).storage
        (t.vs_accounts t.vs_call_ctx.cc_address).storage /\
      storage_agree_except (D.d_trans s.vs_call_ctx.cc_address (s.vs_transient s.vs_call_ctx.cc_address))
        (s.vs_transient s.vs_call_ctx.cc_address) (t.vs_transient t.vs_call_ctx.cc_address) /\
      tn'.t_stor SUBSET tn.t_stor /\ tn'.t_trans SUBSET tn.t_trans
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `MEM j.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]` by
    (CCONTR_TAC >> fs[MEM] >> drule_all oracleExecPropsTheory.step_inst_noninvoke_oracle >> strip_tac >> fs[]) >>
  mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
    `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_taint_partner) >>
  impl_tac >- simp[] >> disch_then (qspecl_then [`stk'`,`PG'`,`G'`,`tn'`,`fn'`,`j`,`t`] mp_tac) >>
  impl_tac >- fs[decodeAbortDefsTheory.pure_decode_opcode_def,decodeAbortDefsTheory.operand_only_opcode_def] >>
  strip_tac >>
  qhdtm_assum `drop_pair` (strip_assume_tac o REWRITE_RULE [drop_pair_def]) >>
  `~is_terminator i.inst_opcode` by fs[is_terminator_def] >>
  `frame_reachable F vs Ck stk PG G tn fn i s` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  `?u. step_inst fuel Ck i s = OK u /\ LENGTH u.vs_requests = LENGTH t'.vs_requests` by
    (mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
      `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_core_step) >>
     impl_tac >- simp[] >> disch_then (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`j`,`s`,`fn'`,`t`,
       `n`,`a`,`U`,`B`,`HP`,`H`,`sites`,`MAP (\f. f.cf_state) stk'`,`fuel`] mp_tac) >>
     impl_tac >- gvs[] >>
     qpat_assum `step_inst fuel C' j t = OK t'` (fn th => PURE_REWRITE_TAC[th]) >>
     Cases_on `step_inst fuel Ck j s` >> gvs[] >> strip_tac >>
     fs[drop_boundary_def,ld_joint_core_def] >>
     qpat_assum `ld_shared_agree _ _ (step_taint _ _ _ _) _ _`
       (mp_tac o MATCH_MP o1LowerDloadSharedTheory.ld_shared_requests) >>
     simp[] >> metis_tac[LIST_REL_LENGTH]) >>
  `ld_joint_core (dyn_floor Ck vs) lo D (a::MAP (\f. f.of_owner) U) B H G sites fn' tn s t` by
    metis_tac[drop_boundary_core] >>
  `s.vs_call_ctx = t.vs_call_ctx /\ ld_shared_agree D s.vs_call_ctx.cc_address tn s t` by
    fs[ld_joint_core_def,ld_joint_local_fields_def] >>
  `LENGTH s.vs_requests = LENGTH t.vs_requests` by
    metis_tac[o1LowerDloadSharedTheory.ld_shared_requests,LIST_REL_LENGTH] >>
  `taint_within F D Ck vs` by fs[src_inv_of_def] >>
  `tn.t_stor SUBSET D.d_stor s.vs_call_ctx.cc_address (s.vs_accounts s.vs_call_ctx.cc_address).storage /\
   tn.t_trans SUBSET D.d_trans s.vs_call_ctx.cc_address (s.vs_transient s.vs_call_ctx.cc_address)` by
    (fs[taint_within_def] >> metis_tac[arithmeticTheory.LESS_TRANS]) >>
  qexistsl_tac [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,`u`,`fuel`] >>
  fs[drop_ghosts_def] >>
  metis_tac[o1LowerDloadSharedTheory.ld_shared_accounts_observe,
            o1LowerDloadSharedTheory.ld_shared_transient_observe,accounts_agree_except_def,transient_agree_except_def]
QED

Triviality ru_drop_return_mask:
  ld_joint_core fl lo D owners B H G sites fn' tn s t /\
  drop_ghosts lo fl sites fn' HP H PG G tn PG' G' tn' /\
  active_inst fn' i t /\ opaque_use_ok fn' /\
  i.inst_opcode = RETURN /\ i.inst_operands = [off;sz] /\
  op_taint tn off = {} /\ op_taint tn sz = {} /\ op_prov G sz = NONE /\
  access_ok lo G fn i s /\ ~in_revert_forward fn s ==>
  ret_taint tn' i t SUBSET ret_taint tn i s
Proof
  strip_tac >>
  `!op v. MEM op i.inst_operands /\ op = Var v ==>
     MEM v (fn_ir_vars fn') /\ ~retpc_var fn' v` by
    (rpt gen_tac >> strip_tac >>
     conj_tac
     >- (irule ld_active_operand_ir_var >> metis_tac[]) >>
     irule ld_active_operand_non_retpc >> simp[] >> qexistsl_tac [`i`,`t`] >>
     fs[retpc_use_ok_def]) >>
  qpat_assum `ld_joint_core _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ld_joint_core_def,ld_joint_local_fields_def]) >>
  `op_prov H sz = NONE` by
    (drule occurrence_op_erasure >> disch_then (qspec_then `sz` mp_tac) >>
     Cases_on `op_prov H sz` >> simp[occurrence_param_ok_def]) >>
  `eval_operand sz s = eval_operand sz t` by
    (irule ld_env_operand_clean >> metis_tac[MEM]) >>
  `IS_SOME (eval_operand off s) <=> IS_SOME (eval_operand off t)` by
    (irule ld_env_operand_defined >> metis_tac[MEM]) >>
  Cases_on `eval_operand sz t` >> Cases_on `eval_operand off t` >>
  Cases_on `eval_operand off s` >> gvs[ret_taint_def,SUBSET_DEF] >>
  rename1 `eval_operand sz t = SOME len` >>
  rename1 `eval_operand off t = SOME y` >>
  rename1 `eval_operand off s = SOME x` >>
  `ld_value_agree sites (op_prov H off) {} x y` by
    (drule ld_env_operand_value >> metis_tac[MEM,optionTheory.SOME_11]) >>
  qx_gen_tac `k:num` >> strip_tac >>
  `MEM (w2n (x:bytes32),w2n (len:bytes32)) (source_memory_read_ranges i s)` by
    simp[source_memory_read_ranges_def,memory_range_of_operands_def] >>
  `len <> (0w:bytes32)` by (strip_tac >> gvs[]) >>
  drule occurrence_op_erasure >> disch_then (qspec_then `off` assume_tac) >>
  Cases_on `op_prov H off`
  >- (gvs[occurrence_param_ok_def] >>
      `x = y` by metis_tac[o1LowerDloadRelocationKernelTheory.ld_value_agree_clean] >> gvs[] >>
      `w2n (x:bytes32) + k < lo \/ fl <= w2n (x:bytes32) + k` by
        (Cases_on `w2n (x:bytes32) + w2n (len:bytes32) <= lo` >- decide_tac >>
         qpat_assum `access_ok lo G fn i s`
          (mp_tac o REWRITE_RULE [access_ok_def]) >>
         simp[mem_read_ops_def] >>
         disch_then (mp_tac o Q.SPECL [`w2n (x:bytes32)`,`w2n (len:bytes32)`] o CONJUNCT2) >>
         simp[] >> rpt strip_tac >> gvs[op_prov_def] >>
         rename1 `FLOOKUP G v = SOME (base,size)` >>
         `fl <= base` by metis_tac[] >> decide_tac) >>
      fs[drop_ghosts_def] >> metis_tac[]) >>
  gvs[occurrence_param_ok_def,o1LowerDloadRelocationKernelTheory.ld_value_agree_pointer] >>
  `op_prov G off = SOME (b,z)` by metis_tac[] >>
  `b <= w2n (x:bytes32) /\ w2n (x:bytes32) + w2n (len:bytes32) <= b+z` by
    (qpat_assum `access_ok lo G fn i s` (mp_tac o REWRITE_RULE [access_ok_def]) >>
     simp[mem_read_ops_def] >> rpt strip_tac >>
     first_x_assum (qspecl_then [`w2n (x:bytes32)`,`w2n (len:bytes32)`] mp_tac) >>
     simp[] >> rpt strip_tac >> gvs[op_prov_def]) >>
  `b+z < dimword (:256) /\ c+z < dimword (:256)` by
    metis_tac[ld_joint_geometry_def] >>
  `w2n ((x:bytes32)+n2w c-n2w b) = c+(w2n x-b)` by
    (irule o1LowerDloadAddressArithmeticTheory.lower_dload_translate_endpoint >> simp[] >>
     qexists_tac `z` >> simp[]) >>
  `w2n (x:bytes32)-b+k < z /\ w2n x+k = b+(w2n x-b+k) /\
   w2n (x+n2w c-n2w b)+k = c+(w2n x-b+k)` by decide_tac >>
  qpat_assum `drop_ghosts _ _ _ _ _ _ _ _ _ _ _ _`
    (mp_tac o cj 5 o REWRITE_RULE [drop_ghosts_def]) >>
  disch_then (qspecl_then [`x':num#num`,`b`,`c`,`z`,`w2n (x:bytes32)-b+k`] mp_tac) >>
  simp[] >>
  `c+(k+w2n (x:bytes32))-b = k+w2n (x+n2w c-n2w b)` by decide_tac >>
  metis_tac[]
QED

Triviality ru_drop_halt_fields:
  i.inst_opcode <> INVOKE /\ step_inst fuel C i s = Halt h ==>
  h.vs_call_ctx = s.vs_call_ctx /\
  (step_taint i s h tn).t_stor = tn.t_stor /\
  (step_taint i s h tn).t_trans = tn.t_trans /\
  (step_taint i s h tn).t_imm = tn.t_imm
Proof
  strip_tac >>
  `i.inst_opcode = STOP \/ i.inst_opcode = RETURN \/
   i.inst_opcode = SINK \/ i.inst_opcode = SELFDESTRUCT` by
    metis_tac[opcodeClassTheory.step_inst_halt_opcodes] >>
  qpat_x_assum `step_inst _ _ _ _ = Halt _` mp_tac >>
  simp[step_inst_non_invoke] >>
  fs[step_inst_base_opcode_eqs,AllCaseEqs(),halt_state_def,set_returndata_def,
     step_taint_def,store_taint_def,imm_taint_def,adopt_reset_def] >> strip_tac >> gvs[]
QED

Triviality ru_drop_final_taint:
  ^drop_input /\ ^lo_facts /\
  pulls_back_plain F vs vs Ck C' (ru_drop_inv vs Ck C' lo D) ==>
  !th tt Rt. final_taint F vs C' th tt Rt ==>
    ?sh sn Rs. final_taint F vs Ck sh sn Rs /\
      th.vs_call_ctx.cc_address = sh.vs_call_ctx.cc_address /\
      storage_agree_except
        (D.d_stor sh.vs_call_ctx.cc_address (sh.vs_accounts sh.vs_call_ctx.cc_address).storage)
        (sh.vs_accounts sh.vs_call_ctx.cc_address).storage
        (th.vs_accounts th.vs_call_ctx.cc_address).storage /\
      storage_agree_except (D.d_trans sh.vs_call_ctx.cc_address (sh.vs_transient sh.vs_call_ctx.cc_address))
        (sh.vs_transient sh.vs_call_ctx.cc_address) (th.vs_transient th.vs_call_ctx.cc_address) /\
      imms_agree_except D sh.vs_immutables th.vs_immutables /\
      LENGTH sh.vs_returndata = LENGTH th.vs_returndata /\
      (!k. k < LENGTH sh.vs_returndata /\ k NOTIN D.d_ret sh.vs_returndata ==>
        EL k sh.vs_returndata = EL k th.vs_returndata) /\
      tt.t_stor SUBSET sn.t_stor /\ tt.t_trans SUBSET sn.t_trans /\
      tt.t_imm SUBSET sn.t_imm /\ Rt SUBSET Rs
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  qhdtm_assum `final_taint` (strip_assume_tac o REWRITE_RULE [final_taint_def]) >>
  rename1 `frame_reachable F vs C' stk' PG' G' tn' fn' j t` >>
  `MEM j.inst_opcode [STOP;RETURN;SINK;SELFDESTRUCT]` by
    (simp[MEM] >> metis_tac[opcodeClassTheory.step_inst_halt_opcodes]) >>
  mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
    `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_taint_partner) >>
  impl_tac >- simp[] >> disch_then (qspecl_then [`stk'`,`PG'`,`G'`,`tn'`,`fn'`,`j`,`t`] mp_tac) >>
  impl_tac >- (fs[MEM] >> fs[decodeAbortDefsTheory.pure_decode_opcode_def,decodeAbortDefsTheory.operand_only_opcode_def]) >>
  strip_tac >>
  qhdtm_assum `drop_pair` (strip_assume_tac o REWRITE_RULE [drop_pair_def]) >>
  `?sh. step_inst fuel Ck i s = Halt sh /\ dead_result_rel D (Halt sh) (Halt th)` by
    (mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
      `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_core_step) >>
     impl_tac >- simp[] >> disch_then (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`j`,`s`,`fn'`,`t`,
       `n`,`a`,`U`,`B`,`HP`,`H`,`sites`,`MAP (\f. f.cf_state) stk'`,`fuel`] mp_tac) >>
     impl_tac >- gvs[] >>
     qpat_assum `step_inst fuel C' j t = Halt th` (fn th => PURE_REWRITE_TAC[th]) >>
     Cases_on `step_inst fuel Ck j s` >> gvs[]) >>
  `ld_joint_core (dyn_floor Ck vs) lo D (a::MAP (\f. f.of_owner) U) B H G sites fn' tn s t` by
    metis_tac[drop_boundary_core] >>
  `s.vs_call_ctx = t.vs_call_ctx` by fs[ld_joint_core_def,ld_joint_local_fields_def] >>
  `sh.vs_call_ctx = th.vs_call_ctx /\
   (step_taint i s sh tn).t_stor = tn.t_stor /\
   (step_taint i s sh tn).t_trans = tn.t_trans /\
   (step_taint i s sh tn).t_imm = tn.t_imm /\
   tt.t_stor = tn'.t_stor /\ tt.t_trans = tn'.t_trans /\ tt.t_imm = tn'.t_imm` by
    metis_tac[ru_drop_halt_fields] >>
  qpat_x_assum `i = j` (SUBST_ALL_TAC o GSYM) >>
  `Rt SUBSET ret_taint tn i s` by
    (Cases_on `i.inst_opcode = RETURN` >- (
     `frame_reachable F vs Ck stk PG G tn fn i s /\
      MEM fn Ck.ctx_functions /\ MEM fn' C'.ctx_functions` by
       metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted,frame_reachable_functions_member] >>
     `opaque_use_ok fn'` by
       (drule_all ru_drop_statics >> fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,o2UnitShapeDefsTheory.fn_shape_ok_at_def,EVERY_MEM]) >>
     `?off sz. i.inst_operands = [off;sz]` by
       (qpat_x_assum `step_inst fuel C' i t = Halt th` mp_tac >>
        simp[step_inst_non_invoke,step_inst_base_opcode_eqs,AllCaseEqs()] >> rpt strip_tac >> metis_tac[]) >>
     qpat_assum `ptr_discipline_of F o2_ptr_ok lo Ck vs`
       (strip_assume_tac o REWRITE_RULE [ptr_discipline_of_def]) >>
     `EVERY (o2_ptr_ok pmap) Ck.ctx_functions /\ o2_ptr_ok pmap fn` by fs[EVERY_MEM] >>
     `FDOM G SUBSET fn_pv pmap fn` by
       (drule o2_frame_reachable_prov_support >> disch_then (qspec_then `pmap` mp_tac) >> simp[]) >>
     `access_ok lo G fn i s /\ taint_ok fn tn i s` by
       (qpat_assum `!stk PG G tn fn i s. frame_reachable_while _ _ _ _ _ _ _ _ _ _ _ ==> _`
         (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac) >> simp[ptr_state_ok_def]) >>
     `op_taint tn off = {} /\ op_taint tn sz = {}` by
       (qpat_assum `taint_ok fn tn i s` (mp_tac o cj 1 o REWRITE_RULE [taint_ok_def]) >> simp[] >> metis_tac[]) >>
     `op_prov G sz = NONE` by
       (Cases_on `sz` >> simp[op_prov_def] >> rename1 `FLOOKUP G v` >>
        Cases_on `FLOOKUP G v` >> simp[] >>
        `v IN fn_pv pmap fn` by fs[SUBSET_DEF,FLOOKUP_DEF] >>
        `MEM i (fn_insts fn)` by metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
        `ptr_use_o2_ok pmap (fn_pv pmap fn) i` by
          (qpat_assum `o2_ptr_ok pmap fn`
            (mp_tac o Q.SPEC `i` o cj 2 o PURE_REWRITE_RULE [o2_ptr_ok_def]) >> simp[]) >>
        pop_assum mp_tac >>
        simp[ptr_use_o2_ok_def,ptr_addr_only_def,is_pointer_preserving_op_def,mem_read_ops_def,mem_write_ops_def] >>
        qexists_tac `v` >> Cases_on `Var v = off` >> fs[]) >>
     metis_tac[ru_drop_return_mask]) >>
     fs[ret_taint_def]) >>
  qexistsl_tac [`sh`,`step_taint i s sh tn`,`ret_taint tn i s`] >>
  conj_tac >- (simp[final_taint_def] >> qexistsl_tac [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,`fuel`] >>
    simp[] >> metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted]) >>
  fs[dead_result_rel_def,accounts_agree_except_def,transient_agree_except_def,drop_ghosts_def] >>
  metis_tac[]
QED

Triviality ru_drop_dload_filter:
  unused_alloca_drop fn fn' ==>
  FILTER (\i. i.inst_opcode = DLOAD) (fn_insts fn') =
  FILTER (\i. i.inst_opcode = DLOAD) (fn_insts fn)
Proof
  rw[unused_alloca_drop_def] >>
  simp[fn_insts_def,fn_insts_blocks_flat,rich_listTheory.FILTER_FLAT,MAP_MAP_o,combinTheory.o_DEF,rich_listTheory.FILTER_FILTER] >>
  AP_TERM_TAC >> irule MAP_CONG >> simp[rich_listTheory.FILTER_EQ] >> rpt strip_tac >> eq_tac >> simp[] >> strip_tac >> CCONTR_TAC >> fs[] >> res_tac >> fs[]
QED

Triviality ru_drop_dload_count:
  ^drop_input /\ ^lo_facts ==> ctx_dload_count C' = ctx_dload_count Ck
Proof
  strip_tac >> drule_all ru_drop_statics >> strip_tac >>
  `LIST_REL (\f g. f.fn_name = g.fn_name) C.ctx_functions C'.ctx_functions` by
    (qpat_assum `ctx_pass_stage _ _ _ _ _` (mp_tac o REWRITE_RULE [ctx_pass_stage_def]) >>
     simp[LIST_REL_EL_EQN,fn_pass_step_def] >> metis_tac[]) >>
  `MAP (\fn. fn.fn_name) Ck.ctx_functions = MAP (\fn. fn.fn_name) C.ctx_functions` by
    simp[remove_unused_context_with_def,MAP_MAP_o,combinTheory.o_DEF,removeUnusedCorrectnessProofsTheory.ru_function_fn_name] >>
  qpat_x_assum `Ck = remove_unused_context_with _ C` kall_tac >>
  `LENGTH Ck.ctx_functions = LENGTH C.ctx_functions` by
    metis_tac[LENGTH_MAP] >>
  fs[LIST_REL_EL_EQN] >>
  simp[lowerDloadDefsTheory.ctx_dload_count_def] >> AP_TERM_TAC >>
  irule LIST_EQ >> simp[EL_MAP,LENGTH_MAP] >>
  rpt strip_tac >> rename1 `n < LENGTH C'.ctx_functions` >>
  `n < LENGTH Ck.ctx_functions /\ n < LENGTH C.ctx_functions` by decide_tac >>
  `(EL n Ck.ctx_functions).fn_name = (EL n C'.ctx_functions).fn_name` by
    (qpat_x_assum `MAP _ Ck.ctx_functions = MAP _ C.ctx_functions`
      (mp_tac o Q.AP_TERM `EL n`) >> simp[EL_MAP] >> qpat_assum `!n. n < LENGTH C.ctx_functions ==> _` (mp_tac o Q.SPEC `n`) >> simp[]) >>
  `ctx_wf Ck /\ ctx_wf C'` by fs[o1_ctx_shape_at_def] >>
  `lookup_function (EL n Ck.ctx_functions).fn_name Ck.ctx_functions = SOME (EL n Ck.ctx_functions) /\
   lookup_function (EL n C'.ctx_functions).fn_name C'.ctx_functions = SOME (EL n C'.ctx_functions)` by
    (conj_tac >> irule venomInstPropsTheory.lookup_function_self >> fs[ctx_wf_def,ctx_distinct_fn_names_def,ctx_fn_names_def,EL_MEM]) >>
  metis_tac[ru_drop_dload_filter,optionTheory.SOME_11]
QED

Triviality ru_drop_mem_scalars:
  ^drop_input /\ ^lo_facts /\
  pulls_back_plain F vs vs Ck C' (ru_drop_inv vs Ck C' lo D) ==>
  !stk' PG' G' tn' fn' j t.
    frame_reachable F vs C' stk' PG' G' tn' fn' j t ==>
    dalloca_no_wrap j t /\ dload_offset_ok C' fn' j t
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `MEM j.inst_opcode [DALLOCA;DLOAD;DLOADBYTES]` >>
  simp[unitTransformDefsTheory.dalloca_no_wrap_def,lowerDloadDefsTheory.dload_offset_ok_def]
  >- (
    mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
      `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_taint_partner) >>
    impl_tac >- simp[] >>
    disch_then (qspecl_then [`stk'`,`PG'`,`G'`,`tn'`,`fn'`,`j`,`t`] mp_tac) >>
    impl_tac >- fs[MEM,decodeAbortDefsTheory.pure_decode_opcode_def,decodeAbortDefsTheory.operand_only_opcode_def] >>
    strip_tac >>
    qhdtm_assum `drop_pair` (strip_assume_tac o REWRITE_RULE [drop_pair_def]) >>
    qpat_x_assum `i = j` SUBST_ALL_TAC >>
    `frame_reachable F vs Ck stk PG G tn fn j s` by
      metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
    `MEM fn Ck.ctx_functions /\ MEM fn' C'.ctx_functions` by metis_tac[frame_reachable_functions_member] >>
    `EVERY wf_function Ck.ctx_functions /\ opaque_use_ok fn'` by
      (drule_all ru_drop_statics >> fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,o2UnitShapeDefsTheory.fn_shape_ok_at_def,EVERY_MEM]) >>
    `raw_mem_ok Ck fn j s /\ dload_offset_ok Ck fn j s` by
      (fs[src_inv_of_def] >> metis_tac[frameRawEndpointsTheory.frame_reachable_mem_inv]) >>
    `ld_joint_core (dyn_floor Ck vs) lo D (a::MAP (\u. u.of_owner) U) B H G sites fn' tn s t` by
      metis_tac[drop_boundary_core] >>
    qpat_assum `ptr_discipline_of F o2_ptr_ok lo Ck vs`
      (strip_assume_tac o REWRITE_RULE [ptr_discipline_of_def]) >>
    `EVERY (o2_ptr_ok pmap) Ck.ctx_functions /\ o2_ptr_ok pmap fn` by fs[EVERY_MEM] >>
    `FDOM G SUBSET fn_pv pmap fn` by
      (drule o2_frame_reachable_prov_support >> disch_then (qspec_then `pmap` mp_tac) >> simp[]) >>
    `taint_ok fn tn j s` by
      (qpat_assum `!stk PG G tn fn i s. frame_reachable_while _ _ _ _ _ _ _ _ _ _ _ ==> _`
        (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`j`,`s`] mp_tac) >> simp[ptr_state_ok_def]) >>
    `MEM j (fn_insts fn)` by metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
    `ptr_use_o2_ok pmap (fn_pv pmap fn) j` by
      (qpat_assum `o2_ptr_ok pmap fn`
        (mp_tac o Q.SPEC `j` o cj 2 o PURE_REWRITE_RULE [o2_ptr_ok_def]) >> fs[MEM]) >>
    qpat_assum `ld_joint_core _ _ _ _ _ _ _ _ _ _ _ _`
      (strip_assume_tac o REWRITE_RULE [ld_joint_core_def,ld_joint_local_fields_def]) >>
    `!op. ((j.inst_opcode = DALLOCA \/ j.inst_opcode = DLOAD) /\ j.inst_operands = [op] \/
          (j.inst_opcode = DLOADBYTES /\ ?dst n. j.inst_operands = [dst;op;n])) ==>
      eval_operand op s = eval_operand op t` by (
      rpt gen_tac >> strip_tac >>
      `op_prov G op = NONE` by
        (Cases_on `op` >> simp[op_prov_def] >> rename1 `FLOOKUP G v` >>
         Cases_on `FLOOKUP G v` >> simp[] >>
         `v IN fn_pv pmap fn` by fs[SUBSET_DEF,FLOOKUP_DEF] >>
         qpat_assum `ptr_use_o2_ok _ _ _`
           (mp_tac o Q.SPEC `v` o cj 2 o REWRITE_RULE [ptr_use_o2_ok_def]) >>
         simp[ptr_addr_only_def,is_pointer_preserving_op_def,mem_read_ops_def,mem_write_ops_def] >>
         rpt strip_tac >> gvs[]) >>
      `op_prov H op = NONE` by
        (drule occurrence_op_erasure >> disch_then (qspec_then `op` mp_tac) >>
         Cases_on `op_prov H op` >> simp[occurrence_param_ok_def]) >>
      `MEM op j.inst_operands /\ !v. ~retpc_use_ok j v` by fs[retpc_use_ok_def] >>
      `op_taint tn op = {}` by
        (qpat_assum `taint_ok fn tn j s` (mp_tac o Q.SPEC `op` o cj 1 o REWRITE_RULE [taint_ok_def]) >>
         fs[]) >>
      irule ld_env_operand_clean >> simp[] >>
      qexistsl_tac [`H`,`fn'`,`sites`,`tn`] >> simp[] >>
      metis_tac[ld_active_operand_ir_var,ld_active_operand_non_retpc]) >>
    fs[raw_mem_ok_def,unitTransformDefsTheory.dalloca_no_wrap_def,lowerDloadDefsTheory.dload_offset_ok_def] >> metis_tac[]) >>
  fs[MEM]
QED

Triviality ru_drop_target_ranges:
  frame_reachable_while F ^not_stopped vs C' stk' PG' G' tn' fn' j t /\
  ptr_discipline_of F o2_ptr_ok lo C' vs /\
  vs.vs_allocas = FEMPTY /\ ~decode_stop G' tn' fn' t ==>
  inst_mem_ok_in_fn fn' j t
Proof
  strip_tac >>
  Cases_on `in_revert_forward fn' t` >- simp[unitTransformDefsTheory.inst_mem_ok_in_fn_def,GSYM in_revert_forward_def] >>
  `frame_reachable F vs C' stk' PG' G' tn' fn' j t` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  `lo <= vs.vs_alloca_next /\ access_ok lo G' fn' j t` by
    (fs[ptr_discipline_of_def,ptr_state_ok_def] >> metis_tac[]) >>
  `vs.vs_alloca_next <= t.vs_alloca_next` by
    metis_tac[o1LowerDloadStackFrontierTheory.ld_frame_reachable_current_initial_frontier] >>
  `t.vs_initial_fmp = vs.vs_initial_fmp` by
    metis_tac[ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp] >>
  `frame_sites (dyn_site C' vs) stk' PG' G' t` by
    (drule (Q.INST_TYPE [`:'a` |-> `:string -> num -> bool`] ld_guarded_frame_sites) >> simp[] >> strip_tac >>
     qpat_assum `!lo' P. ptr_discipline_of _ _ _ _ _ ==> _`
       (qspecl_then [`lo:num`,`o2PtrRow$o2_ptr_ok`] mp_tac) >> simp[]) >>
  `!v b z. FLOOKUP G' v = SOME (b,z) ==>
     b+z <= t.vs_alloca_next \/ w2n t.vs_initial_fmp <= b` by
    (rpt strip_tac >> Cases_on `dyn_site C' vs (b,z)` >- fs[frameAllocationOwnershipTheory.dyn_site_def] >>
     disj1_tac >> irule ld_cache_or_saved_site_bound >>
     goal_assum (drule_at Any) >> simp[] >>
     fs[frameAllocationOwnershipTheory.frame_sites_def,frameAllocationOwnershipTheory.prov_sites_def] >> metis_tac[]) >>
  `!off len. MEM (off,len) (source_memory_read_ranges j t ++ source_memory_write_ranges j t) ==>
     len = 0 \/ off+len <= t.vs_alloca_next \/ w2n t.vs_initial_fmp <= off` by (
    rpt gen_tac >> strip_tac >>
    Cases_on `len = 0` >> simp[] >>
    Cases_on `off + len <= lo` >- decide_tac >>
    `lo < off + len` by decide_tac >>
    `?v b z. FLOOKUP G' v = SOME (b,z) /\ b <= off /\ off+len <= b+z` by
      (qpat_assum `access_ok lo G' fn' j t` (mp_tac o REWRITE_RULE [access_ok_def]) >>
       simp[] >> strip_tac >> fs[MEM_APPEND] >> metis_tac[]) >>
    qpat_assum `!v b z. FLOOKUP _ _ = SOME _ ==> _` drule >> strip_tac
    >- (disj1_tac >> decide_tac) >>
    disj2_tac >> qpat_assum `t.vs_initial_fmp = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
    decide_tac) >>
  simp[unitTransformDefsTheory.inst_mem_ok_in_fn_def,
       unitTransformDefsTheory.inst_mem_below_frontiers_def,EVERY_MEM,pairTheory.FORALL_PROD] >>
  fs[MEM_APPEND] >> metis_tac[]
QED

Triviality ru_drop_ordinary_mem_carry:
  ^drop_input /\ ^lo_facts /\
  pulls_back_plain F vs vs Ck C' (ru_drop_inv vs Ck C' lo D) /\
  ptr_discipline_of F o2_ptr_ok lo C' vs /\ vs.vs_allocas = FEMPTY /\
  ctx_dload_count C' <= ctx_dload_count Ck /\ (ctx_has_dalloca C' ==> ctx_has_dalloca Ck) /\
  raw_mem_ok Ck src i s /\ dload_headroom_ok Ck src i s /\
  frame_reachable_while F ^not_stopped vs C' tstk tPG tG ttn tgt j t /\
  ~decode_stop tG ttn tgt t /\
  t.vs_fmp = s.vs_fmp /\ t.vs_initial_fmp = s.vs_initial_fmp /\
  t.vs_alloca_next <= s.vs_alloca_next ==>
  raw_mem_ok C' tgt j t /\ dload_offset_ok C' tgt j t /\ dload_headroom_ok C' tgt j t
Proof
  strip_tac >>
  `inst_mem_ok_in_fn tgt j t` by
    (mp_tac (Q.INST [`F` |-> `F`,`vs` |-> `vs`,`C'` |-> `C'`,`lo` |-> `lo`,
                     `stk'` |-> `tstk`,`PG'` |-> `tPG`,`G'` |-> `tG`,`tn'` |-> `ttn`,`fn'` |-> `tgt`,`j` |-> `j`,`t` |-> `t`] ru_drop_target_ranges) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  `frame_reachable F vs C' tstk tPG tG ttn tgt j t` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  `dalloca_no_wrap j t /\ dload_offset_ok C' tgt j t` by
    (mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
                     `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_mem_scalars) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [`tstk`,`tPG`,`tG`,`ttn`,`tgt`,`j`,`t`] mp_tac) >>
     simp[]) >>
  conj_tac
  >- (qpat_x_assum `Ck = remove_unused_context_with _ C` kall_tac >>
      fs[raw_mem_ok_def] >> decide_tac) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  mp_tac (Q.INST [`C` |-> `Ck`,`C'` |-> `C'`,`fn` |-> `src`,`fn'` |-> `tgt`,
                  `i` |-> `i`,`j` |-> `j`,`s` |-> `s`,`t` |-> `t`]
                  o2RunAssignElimCarryTheory.dload_headroom_transport) >>
  impl_tac >- fs[] >> disch_then ACCEPT_TAC
QED

Triviality ru_drop_reachable_mem:
  ^drop_input /\ ^lo_facts /\ ^drop_stop_clause /\
  boundary_union_ok F lo vs Ck (ru_drop_inv vs Ck C' lo D) /\
  pulls_back_plain F vs vs Ck C' (ru_drop_inv vs Ck C' lo D) ==>
  !tgt j t. raw_reachable vs C' tgt j t ==>
    raw_mem_ok C' tgt j t /\ dload_offset_ok C' tgt j t /\ dload_headroom_ok C' tgt j t
Proof
  strip_tac >>
  drule_all ru_drop_statics >> strip_tac >>
  `mem_inv raw_mem_ok Ck vs /\ mem_inv dload_headroom_ok Ck vs` by fs[src_inv_of_def] >>
  `EVERY wf_function Ck.ctx_functions` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `ptr_run_ok F lo Ck vs` by fs[ptr_discipline_of_run_ok] >>
  `ptr_run_ok F lo C' vs` by metis_tac[ru_drop_driver_ptr_run] >>
  `ptr_discipline_of F o2_ptr_ok lo C' vs` by metis_tac[ptr_discipline_of_run_ok] >>
  `vs.vs_allocas = FEMPTY` by fs[o1_run_state_ok_def,unitTransformDefsTheory.o1_initial_state_ok_def] >>
  `ctx_dload_count C' <= ctx_dload_count Ck` by
    metis_tac[ru_drop_dload_count,arithmeticTheory.LESS_EQ_REFL] >>
  qx_genl_tac [`tgt`,`j`,`t`] >> strip_tac >>
  mp_tac (Q.INST [`B` |-> `ru_drop_inv vs Ck C' lo D`,`vs'` |-> `vs`,`C` |-> `Ck`,
                   `fn'` |-> `tgt`] o2RunAssignElimCarryTheory.pullback_plain_coverage) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`sstk`,`sPG`,`sG`,`stn`,`src`,`i`,`s`,
                               `tstk`,`tPG`,`tG`,`ttn`,`j0`,`t0`] (REPEAT_TCL CONJUNCTS_THEN assume_tac)) >>
  `raw_reachable vs Ck src i s` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted,frameRawProjectionTheory.frame_reachable_raw] >>
  `raw_mem_ok Ck src i s /\ dload_headroom_ok Ck src i s` by
    metis_tac[mem_inv_raw_reachable] >>
  `t0.vs_fmp = s.vs_fmp /\ t0.vs_initial_fmp = s.vs_initial_fmp /\
    t0.vs_alloca_next <= s.vs_alloca_next` by
    (`ptr_state_ok lo sG stn src i s \/ decode_stop sG stn src s` by
    (fs[ptr_run_ok_def] >> metis_tac[]) >>
     qpat_assum `boundary_union_ok _ _ _ _ _` (mp_tac o REWRITE_RULE [boundary_union_ok_def]) >>
     disch_then (qspecl_then [`sstk`,`sPG`,`sG`,`stn`,`src`,`i`,`s`,`tstk`,`tPG`,`tG`,`ttn`,`tgt`,`j0`,`t0`] mp_tac) >>
     simp[]) >>
  `t.vs_fmp = s.vs_fmp /\ t.vs_initial_fmp = s.vs_initial_fmp /\
    t.vs_alloca_next <= s.vs_alloca_next` by metis_tac[] >>
  qpat_x_assum `j0 = j /\ t0 = t /\ _ \/ _` strip_assume_tac
  >- (mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
                     `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`,
                     `src` |-> `src`,`i` |-> `i`,`s` |-> `s`,`tgt` |-> `tgt`,`j` |-> `j`,`t` |-> `t`,
                     `tstk` |-> `tstk`,`tPG` |-> `tPG`,`tG` |-> `tG`,`ttn` |-> `ttn`]
                     ru_drop_ordinary_mem_carry) >>
      impl_tac >- (rpt conj_tac >> metis_tac[]) >> disch_then ACCEPT_TAC) >>
  mp_tac (Q.INST [`C` |-> `Ck`,`C'` |-> `C'`,`fn` |-> `src`,`fn'` |-> `tgt`,
                   `i` |-> `i`,`j` |-> `j`,`s` |-> `s`,`t` |-> `t`]
                   o2RunAssignElimCarryTheory.decode_prefix_mem_frontier) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[]
QED

(* 14. The output's taint bound and memory rows. *)
Theorem ru_drop_taint_mem:
  ^drop_input /\ ^lo_facts /\ ^drop_stop_clause /\
  boundary_union_ok F lo vs Ck (ru_drop_inv vs Ck C' lo D) /\
  pulls_back_plain F vs vs Ck C' (ru_drop_inv vs Ck C' lo D) ==>
  taint_within F D C' vs /\ mem_inv raw_mem_ok C' vs /\
  mem_inv dload_offset_ok C' vs /\ mem_inv dload_headroom_ok C' vs
Proof
  strip_tac >>
  drule_all ru_drop_statics >> strip_tac >>
  `taint_within F D Ck vs /\ mem_inv raw_mem_ok Ck vs /\
   mem_inv dload_offset_ok Ck vs /\ mem_inv dload_headroom_ok Ck vs` by
    fs[src_inv_of_def] >>
  conj_tac >- (
    mp_tac (Q.INST [`C` |-> `Ck`,`C'` |-> `C'`,`vs` |-> `vs`,`D` |-> `D`]
              o1ContractLowerDloadTaintTheory.taint_within_observation_transport) >>
    impl_tac >- (simp[] >> conj_tac
    >- (mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
                         `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_request_taint) >> simp[]) >>
    mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
                     `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_final_taint) >> simp[]) >> simp[]) >>
  `?name fn lbl. C'.ctx_entry = SOME name /\
    lookup_function name C'.ctx_functions = SOME fn /\ fn_entry_label fn = SOME lbl` by
    (qpat_assum `mem_inv raw_mem_ok Ck vs` (strip_assume_tac o REWRITE_RULE [mem_inv_raw_reachable]) >>
     metis_tac[]) >>
  mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`Ck` |-> `Ck`,`vs` |-> `vs`,
                   `lo` |-> `lo`,`D` |-> `D`,`rpolicy` |-> `rpolicy`,`view` |-> `view`] ru_drop_reachable_mem) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[mem_inv_raw_reachable] >> metis_tac[]
QED

val run_conclusion = ``
  ctx_sim_fuel I D Ck C' vs vs /\
  (!fuel u. run_context fuel Ck vs = Abort Revert_abort u ==>
     ?u'. run_context fuel C' vs = Abort Revert_abort u' /\
          u'.vs_returndata = u.vs_returndata) /\
  (!name fn fn' lbl lbl' fuel.
     Ck.ctx_entry = SOME name /\ lookup_function name Ck.ctx_functions = SOME fn /\
     fn_entry_label fn = SOME lbl /\
     lookup_function name C'.ctx_functions = SOME fn' /\ fn_entry_label fn' = SOME lbl' ==>
     ?fuel' extra.
       gas_events_blocks fuel' C' fn'
         (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl'; vs_inst_idx := 0 |>) =
       gas_events_blocks fuel Ck fn
         (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>) ++
       extra)``;

(* 15a. The induction for the runner's gas events alone, at equal fuel: one
   block, then a run of blocks.  A normal exit hands back its last pair, so
   the caller continues by ru_drop_entry or ru_drop_call_return.  Halts and
   reverts are not in it: the simulation and the revert payload have no
   induction statement yet.  Models: ru_keep_sim_mutual, the LowerDload
   runner. *)
fun last_pair fuel source target = ``
  frame_reachable_while F ^not_stopped vs Ck stk PG G1 tn1 fn i1 s1 /\
  ~decode_stop G1 tn1 fn s1 /\
  ru_drop_inv vs Ck C' lo D stk PG G1 tn1 fn i1 s1 stk' PG' G1' tn1' fn' i1 t1 /\
  step_inst ^fuel Ck i1 s1 = ^source /\ step_inst ^fuel C' i1 t1 = ^target``;

val aligned_start = ``
  active_inst fn i s /\ ~^source_after /\
  drop_aligned vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' t /\
  active_inst fn' j t /\ frame_reachable F vs C' stk' PG' G' tn' fn' j t``;

Theorem ru_drop_events_mutual:
  ^drop_input /\ ^lo_facts /\ ^drop_stop_clause ==>
  (!fuel stk PG G tn fn i s stk' PG' G' tn' fn' j t bb bb'.
     frame_reachable_while F ^not_stopped vs Ck stk PG G tn fn i s /\
     (ru_drop_inv vs Ck C' lo D stk PG G tn fn i s stk' PG' G' tn' fn' j t \/
      ^aligned_start) /\
     lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
     lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' ==>
     isPREFIX (gas_events_block fuel Ck fn.fn_name bb s)
       (gas_events_block fuel C' fn'.fn_name bb' t) /\
     (!s'. exec_block fuel Ck bb s = OK s' ==>
        ?t' G1 tn1 i1 s1 G1' tn1' t1.
          exec_block fuel C' bb' t = OK t' /\
          gas_events_block fuel C' fn'.fn_name bb' t =
            gas_events_block fuel Ck fn.fn_name bb s /\
          is_terminator i1.inst_opcode /\
          ^(last_pair ``fuel:num`` ``OK s' : exec_result`` ``OK t' : exec_result``)) /\
     (!ret s_end. exec_block fuel Ck bb s = IntRet ret s_end ==>
        ?ret' t_end G1 tn1 i1 s1 G1' tn1' t1.
          exec_block fuel C' bb' t = IntRet ret' t_end /\
          gas_events_block fuel C' fn'.fn_name bb' t =
            gas_events_block fuel Ck fn.fn_name bb s /\
          ^(last_pair ``fuel:num`` ``IntRet ret s_end : exec_result``
              ``IntRet ret' t_end : exec_result``))) /\
  (!fuel stk PG G tn fn i s stk' PG' G' tn' fn' j t s0 t0.
     frame_reachable_while F ^not_stopped vs Ck stk PG G tn fn i s /\
     ^aligned_start /\ enters_block fn s0 s /\ enters_block fn' t0 t ==>
     isPREFIX (gas_events_blocks fuel Ck fn s0) (gas_events_blocks fuel C' fn' t0) /\
     (!ret s_end. run_blocks fuel Ck fn s0 = IntRet ret s_end ==>
        ?ret' t_end fuel1 G1 tn1 i1 s1 G1' tn1' t1.
          run_blocks fuel C' fn' t0 = IntRet ret' t_end /\
          gas_events_blocks fuel C' fn' t0 = gas_events_blocks fuel Ck fn s0 /\
          ^(last_pair ``fuel1:num`` ``IntRet ret s_end : exec_result``
              ``IntRet ret' t_end : exec_result``)))
Proof
  cheat
QED

(* 15. The big-step run: simulation, revert payload and gas events. *)
Theorem ru_drop_runner:
  ^drop_input /\ ^lo_facts /\ ^drop_stop_clause /\ ^drop_revert_clause ==>
  ^run_conclusion
Proof
  cheat
QED

(* The stage.  It cites the two admitted held statements,
   o2_drop_stop_transfer and o2_drop_revert_forward_returndata; both count
   among its admissions. *)
val source_next = SRULE [mode_step_taint_false] (Q.SPEC `F` frame_reachable_while_next);
val target_next = SRULE [mode_step_taint_false] (Q.SPEC `F` frame_reachable_next);

val func_after = after_copy ``func:ir_function`` ``s:venom_state``;
val step_cases_tac =
  Cases_on `step_inst fuel Ck j s` >>
  qpat_assum `step_inst fuel C' j t = _` (fn th => simp_tac (srw_ss()) [th]);
val window_next_tac =
  step_cases_tac >>
  disch_then drule >> strip_tac >>
  rewrite_tac[pullback_at_def] >> goal_assum (first_assum o mp_then Any mp_tac) >>
  irule source_next >> BETA_TAC >> metis_tac[];

Theorem ru_drop_next[local]:
  ^drop_input /\ ^lo_facts /\ ^drop_stop_clause ==> ^next_case
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `step_inst fuel C' j t = OK t'` >>
  rename1 `active_inst target next (t' with vs_inst_idx := _)` >>
  rewrite_tac[mode_step_taint_false] >>
  qpat_x_assum `pullback_at _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  rewrite_tac[Once pullback_at_def] >>
  disch_then (qx_choosel_then [`stk0`,`PG0`,`G0`,`tn0`,`func`,`i`,`s`] strip_assume_tac) >>
  imp_res_tac ru_drop_inv_drop_rel >>
  `~decode_stop G0 tn0 func s` by metis_tac[] >>
  `i = j` by fs[drop_rel_def, drop_pair_def, drop_revert_tail_def] >>
  pop_assum SUBST_ALL_TAC >>
  `active_inst func j s` by
    metis_tac[frame_reachable_while_unrestricted,
              o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  Cases_on `^func_after`
  >- (
    mp_tac ru_drop_assign_step >> impl_tac >- asm_rewrite_tac[] >>
    disch_then (qspecl_then [`stk0`,`PG0`,`G0`,`tn0`,`func`,`j`,`s`,
      `stk`,`PG`,`G`,`tn`,`target`,`t`,`fuel`] mp_tac) >>
    impl_tac >- (asm_rewrite_tac[] >> strip_tac >> fs[is_terminator_def]) >>
    window_next_tac) >>
  Cases_on `in_revert_forward func s`
  >- (
    mp_tac ru_drop_copy_step >> impl_tac >- asm_rewrite_tac[] >>
    disch_then (qspecl_then [`stk0`,`PG0`,`G0`,`tn0`,`func`,`j`,`s`,
      `stk`,`PG`,`G`,`tn`,`target`,`t`,`fuel`] mp_tac) >>
    impl_tac >- asm_rewrite_tac[] >>
    window_next_tac) >>
  `drop_pair vs Ck C' lo D stk0 PG0 G0 tn0 func j s stk PG G tn target j t /\
   frame_reachable F vs C' stk PG G tn target j t` by
    (qpat_x_assum `ru_drop_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     rewrite_tac[ru_drop_inv_def] >> metis_tac[]) >>
  qpat_x_assum `drop_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  rewrite_tac[drop_pair_def] >> strip_tac >>
  mp_tac ru_drop_core_step >> impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspecl_then [`stk0`,`PG0`,`G0`,`tn0`,`func`,`j`,`s`,`target`,`t`,
    `n`,`a`,`U`,`B`,`HP`,`H`,`sites`,`MAP (\f. f.cf_state) stk`,`fuel`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  step_cases_tac >>
  rename1 `step_inst fuel Ck j s = OK s'` >>
  disch_then (fn th => first_assum (strip_assume_tac o MATCH_MP th)) >>
  rename1 `active_inst func after (s' with vs_inst_idx := _)` >>
  mp_tac ru_drop_ghost_step >> impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspecl_then [`stk0`,`PG0`,`G0`,`tn0`,`func`,`j`,`s`,`stk`,`PG`,`G`,`tn`,
    `target`,`t`,`n`,`a`,`U`,`B`,`HP`,`H`,`sites`,`fuel`,`s'`,`t'`,`after`,`sites'`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac ru_drop_entry >> impl_tac >- asm_rewrite_tac[] >>
  disch_then (match_mp_tac o last o CONJUNCTS) >>
  qexistsl_tac [`stk0`,`PG0`,`step_prov PG0 G0 j s'`,`step_taint j s s' tn0`,`func`,
    `after`,`s' with vs_inst_idx := SUC s.vs_inst_idx`] >>
  asm_rewrite_tac[] >> rpt conj_tac
  >- (irule source_next >> BETA_TAC >> metis_tac[])
  >- (rewrite_tac[drop_aligned_def] >> asm_rewrite_tac[] >> metis_tac[])
  >- (irule (cj 1 ru_drop_pair_stays) >> metis_tac[]) >>
  irule target_next >> metis_tac[]
QED

Theorem ru_drop_stage:
  ^drop_input ==>
  src_inv_of F o2_ptr_ok D C' vs /\ ^run_conclusion
Proof
  strip_tac >>
  mp_tac o2_drop_stop_transfer >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `?lo. ^lo_facts` by
    (qpat_assum `src_inv_of _ _ _ _ _` mp_tac >> rewrite_tac[src_inv_of_def] >> metis_tac[]) >>
  mp_tac ru_drop_statics >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac ru_drop_ptr_run >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `pulls_back_plain F vs vs Ck C' (ru_drop_inv vs Ck C' lo D)` by (
    rewrite_tac[pulls_back_plain_def] >>
    match_mp_tac frame_pullback_from_cases >>
    rewrite_tac[pullback_cases_def] >> BETA_TAC >>
    mp_tac ru_drop_entry >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
    mp_tac ru_drop_next >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
    mp_tac ru_drop_call_return >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
    rpt conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac ru_drop_taint_mem >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac o2_drop_revert_forward_returndata >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac ru_drop_runner >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  rewrite_tac[src_inv_of_def, ptr_discipline_of_run_ok] >>
  metis_tac[]
QED
