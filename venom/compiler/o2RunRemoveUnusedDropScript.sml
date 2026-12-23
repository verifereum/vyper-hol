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
Theorem ru_drop_phi_ghosts:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ unused_alloca_drop fn fn' /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
  drop_ghosts lo fl sites fn' HP H PG G tn PG' G' tn' ==>
  drop_ghosts lo fl sites fn' HP (entry_prov fn s H)
    PG (entry_prov fn s G) (entry_taint_vars fn s tn)
    PG' (entry_prov fn' t G') (entry_taint_vars fn' t tn')
Proof
  cheat
QED

(* 2b. The states through a jump and the next block's PHIs.  Owner: drop
   half; models ld_env_eval_phis and ld_joint_branch_entry, the latter over
   ld_joint_boundary. *)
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
  cheat
QED

(* 2c. One deleted ALLOCA.  Owner: drop half; cites drop_alloca_skip_next,
   and decode_stop_head_opcode for no decode stop at an ALLOCA. *)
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
  cheat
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
  cheat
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
  cheat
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
  cheat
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
  cheat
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
  cheat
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

(* 13. Pointer safety of the pair, and the driver's pointer run. *)
Theorem ru_drop_ptr_run:
  ^drop_input /\ ^lo_facts /\ ^drop_stop_clause ==>
  boundary_union_ok F lo vs Ck (ru_drop_inv vs Ck C' lo D) /\
  (pulls_back_plain F vs vs Ck C' (ru_drop_inv vs Ck C' lo D) ==> ptr_run_ok F lo C' vs)
Proof
  cheat
QED

(* 14. The output's taint bound and memory rows. *)
Theorem ru_drop_taint_mem:
  ^drop_input /\ ^lo_facts /\ ^drop_stop_clause /\
  boundary_union_ok F lo vs Ck (ru_drop_inv vs Ck C' lo D) /\
  pulls_back_plain F vs vs Ck C' (ru_drop_inv vs Ck C' lo D) ==>
  taint_within F D C' vs /\ mem_inv raw_mem_ok C' vs /\
  mem_inv dload_offset_ok C' vs /\ mem_inv dload_headroom_ok C' vs
Proof
  cheat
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
