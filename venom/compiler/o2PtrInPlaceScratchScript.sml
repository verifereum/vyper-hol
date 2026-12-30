(*
 * Scratch only (O2 pointer-discipline carry, run-half statements; not for
 * landing).
 *
 * The in-place boundary, for the passes that rewrite instructions where
 * they stand: AffineFolding (O2 positions 4 and 15) and SCCP (6, 12, 20).
 * Both preserve labels, block lengths and positions. PHIs
 * are untouched, and a terminator stays a terminator (SCCP's JNZ -> JMP).
 * SCCP blanks a folded ASSERT to a NOP in place (mk_nop_inst) and does not
 * clear NOPs, so a reached decode read window can hold an empty NOP, which
 * pure_decode_run and read_window_anchored reject.  The SCCP run row
 * therefore depends on the read window's empty-NOP arm and is stated for a
 * base that has it.
 *
 * The vehicle is the landed pull-back (frame_pullback_from_cases) with one more
 * boundary, ip_pair: same position, equal state, equal ghosts, frames equal
 * but for their function and call instruction.  The per-pass obligation is
 * ip_steps_ok: at reached source states, the target guard gives the source
 * guard, and under the guard both runs take the same step with the same
 * provenance and taint.  ip_pullback is generic: no premise on vs.
 *
 * Each pass's statements take the premise set of
 * o1_stage_contract_at_shape at ShapeO2: the stage, the pass's pre, dead_wf,
 * the O2 shape, the run state, and the row src_inv_of o2_ptr_ok with lo
 * unpacked.  The pre of both passes is wf_ssa on every function, which
 * af_stage_sim_fuel and sccp_pass_correct_fn already take; it is supplied
 * by MakeSSA at 2 and 10, kept by the passes between, and restored from
 * weak SSA by SimplifyCFG at 13.
 *)
Theory o2PtrInPlaceScratch
Ancestors
  list pred_set finite_map venomInst venomState venomWf venomExecSemantics
  ptrDiscipline decodeAbortDefs o1PassContract o2PassContract
  venomPassSchedule dfAnalyzeDefs sccpDefs
  taintAgreeReadWindow o2PtrRunDriver o2PtrRow o2RunKeepBoundary ptrSafeRun contextCodegenRel
  o2ContractAffineFolding o2WalkAffine affineFoldingDefs affineFoldingProofs
  unitMemInv lowerDloadDefs contextCodegenRel affineFoldingBoundary ssaBoundaryState
  indexedLists passTransform venomPassDispatcher sccpWeakSsa
  o2ConcretizeCutScratch o1SafeUpto frameRawProjection contextRawReachable decodeStopReach dftGasToListReachBoundary
  o1ContractSimplifyCfgSrcFrame o2RunAssignElimCarry contextActiveInstProps
  unitTransformDefs codegenRel dretDesugarDefs
  passSharedDefs venomFnInstsProofs sccpCorrectnessProofs
  affineFoldingCorrectness venomInstProps o1LowerDloadGhost frameCfgBoundary
  o2FmpFrameInvariant instIdxIndep o1PassLift venomExecProps passSimulationProps
  ssaAvailablePred tailMergeStep frameHistoryCfg o1FrameLockstep venomExecProofs

Theorem af_o2_positions:
  EL 3 o2_fn_passes = CFP_Simple VP_AffineFolding /\
  EL 14 o2_fn_passes = CFP_Simple VP_AffineFolding
Proof
  EVAL_TAC
QED

Theorem sccp_o2_positions:
  EL 5 o2_fn_passes = CFP_Simple VP_SCCP /\
  EL 11 o2_fn_passes = CFP_Simple VP_SCCP /\
  EL 19 o2_fn_passes = CFP_Simple VP_SCCP
Proof
  EVAL_TAC
QED

(* ===== The layout the rewrite keeps ===== *)

(* Same outputs; a PHI on either side is the other side's instruction
   unchanged; the terminator, INVOKE and PARAM classes agree, so a callee
   keeps its parameter count. *)
Definition inst_same_class_def:
  inst_same_class i i' <=>
    i'.inst_outputs = i.inst_outputs /\
    (i.inst_opcode = PHI \/ i'.inst_opcode = PHI ==> i' = i) /\
    (is_terminator i'.inst_opcode <=> is_terminator i.inst_opcode) /\
    (i'.inst_opcode = INVOKE <=> i.inst_opcode = INVOKE) /\
    (i'.inst_opcode = PARAM <=> i.inst_opcode = PARAM)
End

Definition same_layout_def:
  same_layout fn fn' <=>
    fn' = fn with fn_blocks := fn'.fn_blocks /\
    LIST_REL
      (\bb bb'. bb'.bb_label = bb.bb_label /\
                LIST_REL inst_same_class bb.bb_instructions bb'.bb_instructions)
      fn.fn_blocks fn'.fn_blocks
End

Definition ctx_same_layout_def:
  ctx_same_layout C C' <=>
    C'.ctx_entry = C.ctx_entry /\
    LIST_REL same_layout C.ctx_functions C'.ctx_functions
End

(* ===== The boundary ===== *)

Definition ip_frame_pair_def:
  ip_frame_pair C' f f' <=>
    lookup_function f.cf_fn.fn_name C'.ctx_functions = SOME f'.cf_fn /\
    same_layout f.cf_fn f'.cf_fn /\
    f'.cf_inst.inst_outputs = f.cf_inst.inst_outputs /\
    f' with <| cf_fn := f.cf_fn; cf_inst := f.cf_inst |> = f
End

(* The whole witness, in the driver's boundary argument order. *)
Definition ip_pair_def:
  ip_pair C' stk PG G tn fn (inst:instruction) s stk' PG' G' tn' fn'
          (inst':instruction) t <=>
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    same_layout fn fn' /\ active_inst fn' inst' t /\
    t = s /\ PG' = PG /\ G' = G /\ tn' = tn /\
    LIST_REL (ip_frame_pair C') stk stk'
End

(* ===== The stage inputs that no in-place pass opens ===== *)

(* sccp_stage_context_result, af_stage_context_result,
   sccp_stage_memory and af_stage_memory (o2RunStagesScratch) are their
   instances.  R is the pass on one function: sccp_function f = SOME g, or
   af_transform_function f = g. *)

(* The run of the whole context, from the run of one function.  The landed
   fn_bisim_fuel_run_context_frame at I, with o1_ctx_shape_no_intret_at. *)
Theorem in_place_context_result:
  o1_ctx_shape_at shape C /\ C'.ctx_entry = C.ctx_entry /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  LIST_REL (\f g. wf_function f /\ wf_ssa f /\ fn_inst_wf f /\
    g.fn_name = f.fn_name /\ fn_entry_label g = fn_entry_label f /\ R f g)
    C.ctx_functions C'.ctx_functions /\
  (!n ctx f g s.
     wf_function f /\ wf_ssa f /\ fn_inst_wf f /\ R f g /\
     fn_entry_state f s /\ terminates (run_blocks n ctx f s) ==>
     frame_result_rel (run_blocks n ctx f s) (run_blocks n ctx g s)) /\
  terminates (run_context fuel C vs) ==>
  frame_result_rel (run_context fuel C vs) (run_context fuel C' vs)
Proof
  strip_tac >>
  `LIST_REL (fn_bisim_fuel I) C.ctx_functions C'.ctx_functions` by
    (irule LIST_REL_mono >> goal_assum (drule_at Any) >>
     simp[fn_bisim_fuel_def] >> metis_tac[]) >>
  `!n v t. run_context n C vs <> IntRet v t` by
    metis_tac[o1CtxShapePropsTheory.o1_ctx_shape_no_intret_at] >>
  mp_tac (Q.INST [`fm` |-> `I`] fn_bisim_fuel_run_context_frame) >>
  simp[lift_fuel_I]
QED

(* The three memory rows at the output, from the pull-back and the carry at
   one pair. *)
Theorem pulls_back_memory:
  C'.ctx_entry = C.ctx_entry /\
  LIST_REL (\f g. wf_function f /\ g.fn_name = f.fn_name /\
    fn_entry_label g = fn_entry_label f) C.ctx_functions C'.ctx_functions /\
  pulls_back F vs vs C C' B /\
  (!stk PG G tn fn i s stk' PG' G' tn' fn' j t.
     B stk PG G tn fn i s stk' PG' G' tn' fn' j t ==> alloc_bound_ok s t) /\
  (ctx_has_dalloca C' ==> ctx_has_dalloca C) /\
  ctx_dload_count C' <= ctx_dload_count C /\
  (!stk PG G tn fn i s stk' PG' G' tn' fn' i' t.
     frame_reachable F vs C stk PG G tn fn i s /\
     B stk PG G tn fn i s stk' PG' G' tn' fn' i' t ==>
     (raw_mem_ok C fn i s ==> raw_mem_ok C' fn' i' t) /\
     (dload_offset_ok C fn i s ==> dload_offset_ok C' fn' i' t) /\
     (dload_headroom_ok C fn i s ==> dload_headroom_ok C' fn' i' t)) /\
  mem_inv raw_mem_ok C vs /\ mem_inv dload_offset_ok C vs /\
  mem_inv dload_headroom_ok C vs ==>
  mem_inv raw_mem_ok C' vs /\ mem_inv dload_offset_ok C' vs /\
  mem_inv dload_headroom_ok C' vs
Proof
  strip_tac >>
  `EVERY wf_function C.ctx_functions` by
    (simp[EVERY_MEM] >> rpt strip_tac >> drule_all LIST_REL_MEM_IMP >> metis_tac[]) >>
  `?name f lbl. C'.ctx_entry = SOME name /\
    lookup_function name C'.ctx_functions = SOME f /\ fn_entry_label f = SOME lbl` by
    (qpat_assum `mem_inv raw_mem_ok C vs`
       (strip_assume_tac o REWRITE_RULE [mem_inv_raw_reachable]) >>
     drule list_rel_lookup_function >> simp[] >> strip_tac >>
     first_x_assum (qspec_then `name` mp_tac) >>
     Cases_on `lookup_function name C'.ctx_functions` >> simp[optionTheory.OPTREL_def] >>
     metis_tac[]) >>
  `!fn' i' t. raw_reachable vs C' fn' i' t ==>
    ?fn i s. raw_reachable vs C fn i s /\
      pullback_mem_pair vs C B fn i s fn' i' t` by
    (rpt strip_tac >> irule pullback_mem_coverage >>
     simp[] >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`C'`, `vs`] >> simp[]) >>
  `!fn i s fn' i' t. pullback_mem_pair vs C B fn i s fn' i' t ==>
    (raw_mem_ok C fn i s ==> raw_mem_ok C' fn' i' t) /\
    (dload_offset_ok C fn i s ==> dload_offset_ok C' fn' i' t) /\
    (dload_headroom_ok C fn i s ==> dload_headroom_ok C' fn' i' t)` by
    (simp[o2RunAssignElimTheory.pullback_mem_pair_def] >> rpt gen_tac >> strip_tac
     >- metis_tac[] >>
     metis_tac[decode_prefix_mem_carry]) >>
  rpt conj_tac
  >- (irule (Q.INST [`M` |-> `raw_mem_ok`] mem_inv_transport) >>
      conj_tac >- metis_tac[] >>
      qexistsl_tac [`pullback_mem_pair vs C B`, `C`] >> metis_tac[])
  >- (irule (Q.INST [`M` |-> `dload_offset_ok`] mem_inv_transport) >>
      conj_tac >- metis_tac[] >>
      qexistsl_tac [`pullback_mem_pair vs C B`, `C`] >> metis_tac[]) >>
  irule (Q.INST [`M` |-> `dload_headroom_ok`] mem_inv_transport) >>
  conj_tac >- metis_tac[] >>
  qexistsl_tac [`pullback_mem_pair vs C B`, `C`] >> metis_tac[]
QED

Theorem in_place_memory:
  C'.ctx_entry = C.ctx_entry /\
  LIST_REL (\f g. wf_function f /\ g.fn_name = f.fn_name /\
    fn_entry_label g = fn_entry_label f) C.ctx_functions C'.ctx_functions /\
  pulls_back F vs vs C C' (ip_pair C') /\
  (ctx_has_dalloca C' ==> ctx_has_dalloca C) /\
  ctx_dload_count C' <= ctx_dload_count C /\
  (!stk PG G tn fn i s stk' PG' G' tn' fn' i' t.
     frame_reachable F vs C stk PG G tn fn i s /\
     ip_pair C' stk PG G tn fn i s stk' PG' G' tn' fn' i' t ==>
     (raw_mem_ok C fn i s ==> raw_mem_ok C' fn' i' t) /\
     (dload_offset_ok C fn i s ==> dload_offset_ok C' fn' i' t) /\
     (dload_headroom_ok C fn i s ==> dload_headroom_ok C' fn' i' t)) /\
  mem_inv raw_mem_ok C vs /\ mem_inv dload_offset_ok C vs /\
  mem_inv dload_headroom_ok C vs ==>
  mem_inv raw_mem_ok C' vs /\ mem_inv dload_offset_ok C' vs /\
  mem_inv dload_headroom_ok C' vs
Proof
  strip_tac >>
  irule (Q.INST [`B` |-> `ip_pair C'`] pulls_back_memory) >>
  conj_tac >- simp[ip_pair_def, alloc_bound_ok_def] >>
  qexists_tac `C` >> simp[] >> first_assum ACCEPT_TAC
QED

(* The per-pass obligation, at reached source states and the target
   instruction at the same position.  The guard clause runs from target to
   source: the pull-back steps the source only where the target stepped.
   At a halting step only what final_taint shows is asked: the storage,
   transient and immutable taints and the return data's. *)
Definition ip_steps_ok_def:
  ip_steps_ok retaint Q vs C C' <=>
    !stk PG G tn fn inst s fn' inst'.
      frame_reachable_while retaint Q vs C stk PG G tn fn inst s /\
      lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
      active_inst fn' inst' s ==>
      (Q G tn fn' inst' s ==> Q G tn fn inst s) /\
      (Q G tn fn inst s ==>
       (inst.inst_opcode <> INVOKE ==>
          (!fuel. step_inst fuel C' inst' s = step_inst fuel C inst s) /\
          (!fuel s'. step_inst fuel C inst s = OK s' ==>
                     step_prov PG G inst' s' = step_prov PG G inst s' /\
                     mode_step_taint retaint inst' s s' tn =
                       mode_step_taint retaint inst s s' tn) /\
          !fuel h. step_inst fuel C inst s = Halt h ==>
                   (step_taint inst' s h tn).t_stor SUBSET
                     (step_taint inst s h tn).t_stor /\
                   (step_taint inst' s h tn).t_trans SUBSET
                     (step_taint inst s h tn).t_trans /\
                   (step_taint inst' s h tn).t_imm SUBSET
                     (step_taint inst s h tn).t_imm /\
                   ret_taint tn inst' s SUBSET ret_taint tn inst s) /\
       (inst.inst_opcode = INVOKE ==>
          !nm ops'. decode_invoke inst' = SOME (nm, ops') ==>
            ?ops. decode_invoke inst = SOME (nm, ops) /\
                  eval_operands ops' s = eval_operands ops s /\
                  MAP (op_prov G) ops' = MAP (op_prov G) ops /\
                  !callee callee'.
                    lookup_function nm C.ctx_functions = SOME callee /\
                    lookup_function nm C'.ctx_functions = SOME callee' ==>
                    callee_entry_taint retaint G tn callee' inst' =
                      callee_entry_taint retaint G tn callee inst))
End

Theorem ip_find_related[local]:
  !xs ys (key:'a -> string) k R. LIST_REL R xs ys /\
    (!x y. R x y ==> key x = key y) ==>
    case FIND (\y. key y = k) ys of
      NONE => FIND (\x. key x = k) xs = NONE
    | SOME y => ?x. FIND (\x. key x = k) xs = SOME x /\ R x y
Proof
  Induct >> Cases_on `ys` >> simp[FIND_thm] >>
  rpt strip_tac >> rename1 `R h1 h2` >>
  `key h1 = key h2` by metis_tac[] >>
  pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
  Cases_on `key h2 = k` >> fs[] >>
  Cases_on `FIND (\y. key y = k) t` >> gvs[] >>
  qpat_x_assum `!ys key k R. _` (qspecl_then [`t`, `key`, `k`, `R`] mp_tac) >> simp[]
QED

Theorem ip_lookup_function[local]:
  ctx_same_layout C C' /\ lookup_function nm C'.ctx_functions = SOME fn' ==>
  ?fn. lookup_function nm C.ctx_functions = SOME fn /\ same_layout fn fn' /\
       lookup_function fn.fn_name C'.ctx_functions = SOME fn'
Proof
  rw[ctx_same_layout_def] >>
  mp_tac (Q.ISPECL [`C.ctx_functions`, `C'.ctx_functions`,
    `\(f:ir_function). f.fn_name`, `nm:string`, `same_layout`] ip_find_related) >>
  simp[GSYM lookup_function_def] >>
  impl_tac >-
    (rw[same_layout_def] >>
     qpat_x_assum `_ = _ with fn_blocks := _`
       (mp_tac o AP_TERM ``\(f:ir_function). f.fn_name``) >> simp[]) >>
  strip_tac >> rename1 `same_layout origin fn'` >>
  qexists_tac `origin` >> simp[] >>
  fs[lookup_function_def] >>
  qpat_x_assum `FIND _ C.ctx_functions = SOME origin`
    (mp_tac o MATCH_MP (Q.ISPEC `\(f:ir_function). f.fn_name = nm` FIND_P)) >>
  simp[]
QED

Theorem ip_active:
  same_layout fn fn' /\ active_inst fn' j s ==>
  ?i. active_inst fn i s /\ inst_same_class i j
Proof
  rw[same_layout_def, active_inst_def] >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >>
  fs[LIST_REL_EL_EQN] >> metis_tac[]
QED

Theorem ip_saved_stack[local]:
  !stk. ctx_same_layout C C' /\
    EVERY (\f. lookup_function f.cf_fn.fn_name C.ctx_functions = SOME f.cf_fn) stk ==>
    ?stk'. LIST_REL (ip_frame_pair C') stk stk'
Proof
  Induct >> simp[] >> rpt strip_tac >>
  `?g. lookup_function h.cf_fn.fn_name C'.ctx_functions = SOME g /\ same_layout h.cf_fn g` by
    (fs[ctx_same_layout_def] >>
     mp_tac (Q.ISPECL [`C'.ctx_functions`, `C.ctx_functions`,
       `\(f:ir_function). f.fn_name`, `h.cf_fn.fn_name`,
       `\dst src. same_layout src dst`] ip_find_related) >>
     simp[GSYM lookup_function_def] >> impl_tac
     >- (fs[LIST_REL_EL_EQN] >> rw[] >> fs[same_layout_def] >>
         qpat_x_assum `_ = _ with fn_blocks := _`
           (mp_tac o AP_TERM ``\(f:ir_function). f.fn_name``) >> simp[]) >> metis_tac[]) >>
  qexists_tac `h with cf_fn := g` >> simp[ip_frame_pair_def] >> metis_tac[]
QED

Theorem ip_pair_at_source:
  ctx_same_layout C C' /\ EVERY wf_function C.ctx_functions /\
  frame_reachable F vs C stk PG G tn fn i s /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  active_inst fn' i' s ==>
  ?stk'. ip_pair C' stk PG G tn fn i s stk' PG G tn fn' i' s
Proof
  strip_tac >>
  `EVERY (\f. lookup_function f.cf_fn.fn_name C.ctx_functions = SOME f.cf_fn) stk` by
    (drule_all frame_reachable_saved_raw >> simp[EVERY_MEM] >>
     metis_tac[contextRawReachableTheory.raw_reachable_lookup]) >>
  drule_all_then strip_assume_tac ip_saved_stack >>
  drule_all (GEN_ALL frameRawProjectionTheory.frame_reachable_raw) >>
  strip_tac >> drule_then assume_tac raw_reachable_lookup >>
  `same_layout fn fn'` by (drule_all ip_lookup_function >> strip_tac >> gvs[]) >>
  qexists_tac `stk'` >> simp[ip_pair_def]
QED

Theorem stop_transfer_prefix_no_deleted:
  stop_transfer_prefix Q vs C paired deleted B ==>
  stop_transfer_prefix Q vs C paired (\fn i. F) B
Proof
  rw[stop_transfer_prefix_def] >> metis_tac[]
QED

(* stop_transfer_prefix read at one pair of points, for any relation of
   instructions and any pair, with nothing deleted: the position k is the
   source's own, so a target that is not at a stop gives a source that is not.
   At rta_guard_pulls_back's conclusion keep2_pair gives paired i j. *)
Theorem guard_of_stop_transfer:
  stop_transfer_prefix (\G tn fn i s. ~decode_stop G tn fn s)
    vs C paired (\fn i. F) B /\
  EVERY wf_function C.ctx_functions /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn i s /\
  active_inst fn' j t /\ paired i j /\
  B stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
  ~decode_stop G' tn' fn' t ==>
  ~decode_stop G tn fn s
Proof
  strip_tac >> CCONTR_TAC >> fs[] >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  `ALL_DISTINCT (fn_labels fn)` by
    metis_tac[frame_reachable_functions_member, EVERY_MEM, wf_function_def] >>
  `active_inst fn i s` by metis_tac[o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME i` by
    metis_tac[active_inst_lookup_distinct, optionTheory.SOME_11] >>
  fs[get_instruction_def, AllCaseEqs()] >>
  fs[stop_transfer_prefix_def] >>
  qpat_x_assum `~decode_stop G' tn' fn' t` mp_tac >> simp[] >>
  first_x_assum irule >> simp[] >>
  qexistsl_tac [`G`,`PG`,`PG'`,`bb`,`fn`,`i`,`j`,`s.vs_inst_idx`,`s`,`stk`,`stk'`,`tn`] >>
  simp[]
QED

(* Owed.  The guard clause of ip_steps_ok, by contraposition from
   stop_transfer_prefix at the in-place pair.  With nothing deleted the
   position k is the source's own; ip_pair asks a paired stack, which each
   saved frame's function of the same name in C' gives. *)
Theorem ip_guard_of_stop_transfer:
  stop_transfer_prefix (\G tn fn i s. ~decode_stop G tn fn s)
    vs C inst_same_class (\fn i. F) (ip_pair C') /\
  ctx_same_layout C C' /\ EVERY wf_function C.ctx_functions /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  active_inst fn' inst' s /\ ~decode_stop G tn fn' s ==>
  ~decode_stop G tn fn s
Proof
  strip_tac >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  drule_all ip_pair_at_source >> disch_then strip_assume_tac >>
  fs[ip_pair_def] >>
  drule_all ip_active >> strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by
    metis_tac[frame_reachable_functions_member, EVERY_MEM, wf_function_def] >>
  `active_inst fn inst s` by metis_tac[o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME inst /\
        get_instruction bb s.vs_inst_idx = SOME i` by
    metis_tac[active_inst_lookup_distinct, optionTheory.SOME_11] >>
  fs[get_instruction_def, AllCaseEqs()] >>
  metis_tac[guard_of_stop_transfer,ip_pair_def]
QED

Theorem ip_phi_agreement[local]:
  !xs ys. LIST_REL inst_same_class xs ys ==>
    eval_phis s xs = eval_phis s ys /\
    phi_prefix_length xs = phi_prefix_length ys /\
    phis_prov p G xs = phis_prov p G ys /\
    phis_taint p tn xs = phis_taint p tn ys
Proof
  Induct >> Cases_on `ys` >> simp[] >>
  rpt strip_tac >> rename1 `inst_same_class i j` >>
  qpat_x_assum `!ys. _` drule >> strip_tac >>
  Cases_on `i.inst_opcode = PHI` >>
  Cases_on `j.inst_opcode = PHI` >> fs[inst_same_class_def] >>
  gvs[eval_phis_def, phi_prefix_length_def, phis_prov_def, phis_taint_def]
QED

Theorem ip_block_entry[local]:
  same_layout fn fn' ==> !s t G tn.
    (enters_block fn' s t ==> enters_block fn s t) /\
    entry_prov fn' s G = entry_prov fn s G /\
    entry_taint_vars fn' s tn = entry_taint_vars fn s tn
Proof
  strip_tac >> rpt gen_tac >>
  mp_tac (Q.ISPECL [`fn.fn_blocks`, `fn'.fn_blocks`, `\bb. bb.bb_label`,
    `s.vs_current_bb`,
    `\(bb:basic_block) bb'. bb'.bb_label = bb.bb_label /\
      LIST_REL inst_same_class bb.bb_instructions bb'.bb_instructions`]
    ip_find_related) >>
  simp[GSYM lookup_block_def] >>
  impl_tac >- fs[same_layout_def] >>
  Cases_on `lookup_block s.vs_current_bb fn'.fn_blocks` >>
  simp[enters_block_def, entry_prov_def, entry_taint_vars_def] >>
  strip_tac >> drule ip_phi_agreement >> simp[]
QED

Theorem ip_entry_layout:
  same_layout fn fn' ==>
    fn_entry_label fn = fn_entry_label fn' /\
    setup_callee fn args s = setup_callee fn' args s
Proof
  Cases_on `fn.fn_blocks` >> Cases_on `fn'.fn_blocks` >>
  simp[same_layout_def, fn_entry_label_def, entry_block_def, setup_callee_def]
QED

(* The generic pull-back, by frame_pullback_from_cases: entry by equal entry
   labels and PHIs; a non-INVOKE step and a return by equal steps; block
   entry by identical PHIs; a call by the INVOKE clause, with the callee
   paired by name and the frame differing only in function and call
   instruction. *)
Theorem ip_pullback_same_class[local]:
  ctx_same_layout C C' /\ ip_steps_ok retaint Q vs C C' /\
  frame_reachable_while retaint Q vs C' stk' PG' G' tn' fn' inst' t ==>
  pullback_at retaint Q vs C
    (\stk PG G tn fn i s stk' PG' G' tn' fn' j t.
       ip_pair C' stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
       active_inst fn i s /\ inst_same_class i j)
    stk' PG' G' tn' fn' inst' t
Proof
  strip_tac >>
  qabbrev_tac `B = \stk (PG:(num # num) option list)
    (G:string |-> (num # num)) (tn:taint) fn i s stk' PG' G' tn' fn' j t.
    ip_pair C' stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
    active_inst fn i s /\ inst_same_class i j` >>
  `pullback_cases retaint Q vs C' (pullback_at retaint Q vs C B)` suffices_by
    (strip_tac >> drule_all frame_pullback_from_cases >>
     simp[Abbr `B`]) >>
  rw[pullback_cases_def, pullback_return_case_def, pullback_at_def, Abbr `B`, ip_pair_def]
  >- (drule_all ip_lookup_function >> strip_tac >>
      drule_all ip_active >> strip_tac >>
      rename1 `inst_same_class i _` >> rename1 `active_inst origin i _` >>
      qexistsl_tac [`origin`, `i`] >>
      simp[] >> irule frame_reachable_while_entry >>
      fs[ctx_same_layout_def] >> metis_tac[ip_entry_layout, ip_block_entry]) >>
  gvs[] >>
  qpat_x_assum `ip_steps_ok _ _ _ _ _` (mp_tac o REWRITE_RULE [ip_steps_ok_def]) >>
  disch_then drule >> simp[] >> strip_tac >>
  rename1 `inst_same_class i j` >>
  qpat_x_assum `!j. active_inst _ j _ ==> _` (qspec_then `j` mp_tac) >>
  simp[] >> strip_tac >>
  qpat_x_assum `inst_same_class i j` (strip_assume_tac o REWRITE_RULE [inst_same_class_def])
  >- (rename1 `frame_reachable_while _ _ _ C source_stack PG G tn origin i s` >>
      rename1 `step_inst fuel C' j s = OK mid` >>
      rename1 `active_inst _ k (mid with vs_inst_idx := SUC s.vs_inst_idx)` >>
      `?next. active_inst origin next (mid with vs_inst_idx := SUC s.vs_inst_idx) /\
         inst_same_class next k` by (irule ip_active >> metis_tac[]) >>
      rename1 `inst_same_class next k` >>
      qexistsl_tac [`source_stack`, `origin`, `next`] >> simp[] >>
      `step_inst fuel C i s = OK mid` by metis_tac[] >>
      `step_prov PG G j mid = step_prov PG G i mid /\
        mode_step_taint retaint j s mid tn = mode_step_taint retaint i s mid tn`
        by metis_tac[] >>
      simp[] >> irule frame_reachable_while_next >> metis_tac[])
  >- (rename1 `frame_reachable_while _ _ _ C source_stack PG G tn origin i s` >>
      rename1 `step_inst fuel C' j s = OK mid` >>
      rename1 `active_inst _ k last` >>
      `?next. active_inst origin next last /\ inst_same_class next k`
        by (irule ip_active >> metis_tac[]) >>
      rename1 `inst_same_class next k` >>
      qexistsl_tac [`source_stack`, `origin`, `next`] >> simp[] >>
      drule_then (qspecl_then [`mid`, `last`, `G`, `tn`] strip_assume_tac)
        ip_block_entry >>
      simp[] >> irule frame_reachable_while_block >>
      `i.inst_opcode <> INVOKE` by (CCONTR_TAC >> fs[is_terminator_def]) >>
      metis_tac[])
  >- (rename1 `frame_reachable_while _ _ _ C source_stack PG G tn origin i s` >>
      rename1 `decode_invoke j = SOME (nm,ops')` >>
      rename1 `lookup_function nm C'.ctx_functions = SOME callee'` >>
      `?callee. lookup_function nm C.ctx_functions = SOME callee /\
        same_layout callee callee' /\ lookup_function callee.fn_name C'.ctx_functions = SOME callee'`
        by (irule ip_lookup_function >> simp[]) >>
      rename1 `same_layout callee callee'` >>
      rename1 `eval_operands ops' s = SOME args` >>
      rename1 `setup_callee callee' args s = SOME cs` >>
      rename1 `enters_block callee' cs last` >>
      rename1 `active_inst callee' k last` >>
      `?next. active_inst callee next last /\ inst_same_class next k`
        by (irule ip_active >> metis_tac[]) >>
      rename1 `inst_same_class next k` >>
      qpat_x_assum `Q _ _ _ _ _ ==> _` mp_tac >> fs[] >> strip_tac >>
      rename1 `decode_invoke i = SOME (nm,ops)` >>
      qexistsl_tac [
        `<| cf_fn := origin; cf_inst := i; cf_state := s;
           cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |> :: source_stack`,
        `callee`, `next`] >>
      simp[ip_frame_pair_def] >>
      `callee_entry_taint retaint G tn callee' j =
       callee_entry_taint retaint G tn callee i` by metis_tac[] >>
      simp[] >> irule frame_reachable_while_call >> simp[] >>
      metis_tac[ip_entry_layout, ip_block_entry]) >>
  gvs[ip_frame_pair_def, call_frame_component_equality] >>
  rename1 `step_inst fuel C' j s = IntRet ret s_end` >>
  rename1 `same_layout saved.cf_fn f.cf_fn` >>
  rename1 `active_inst f.cf_fn k (mid with vs_inst_idx := SUC saved.cf_state.vs_inst_idx)` >>
  rename1 `frame_reachable_while _ _ _ C (saved::rest) _ _ _ _ _ _` >>
  `?next. active_inst saved.cf_fn next
            (mid with vs_inst_idx := SUC saved.cf_state.vs_inst_idx) /\
          inst_same_class next k` by (irule ip_active >> metis_tac[]) >>
  rename1 `inst_same_class next k` >>
  qexistsl_tac [`rest`, `saved.cf_fn`, `next`] >> simp[] >>
  `j.inst_opcode <> INVOKE` by metis_tac[step_inst_intret_not_invoke] >>
  irule frame_reachable_while_ret >> metis_tac[]
QED

Theorem ip_pullback:
  ctx_same_layout C C' /\ ip_steps_ok retaint Q vs C C' /\
  frame_reachable_while retaint Q vs C' stk' PG' G' tn' fn' inst' t ==>
  pullback_at retaint Q vs C (ip_pair C') stk' PG' G' tn' fn' inst' t
Proof
  strip_tac >> drule_all ip_pullback_same_class >>
  simp[pullback_at_def] >> metis_tac[]
QED

(* The two observation antecedents of taint_within_observation_transport at
   vs' := vs: a target step that lengthens the requests has a source step
   that does, and a halted target run has a halted source run. *)
val observations =
  o1ContractLowerDloadTaintTheory.taint_within_observation_transport
  |> Q.INST [`vs'` |-> `vs`] |> concl |> dest_imp |> fst |> strip_conj
  |> filter is_forall;
val request_observations = el 1 observations;
val final_observations = el 2 observations;

Theorem ip_request_observations:
  ctx_same_layout C C' /\
  ip_steps_ok F (\G tn fn i s. ~decode_stop G tn fn s) vs C C' ==>
  ^request_observations
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `~MEM j.inst_opcode [MLOAD; ILOAD; SHA3] /\
   ~pure_decode_opcode j.inst_opcode /\ j.inst_opcode <> ASSERT /\
   j.inst_opcode <> NOP` by
    (spose_not_then assume_tac >>
     mp_tac (Q.INST [`inst` |-> `j`, `ctx` |-> `C'`, `s` |-> `t`]
       decode_window_no_taint_observations) >>
     impl_tac >- metis_tac[] >> metis_tac[prim_recTheory.LESS_REFL]) >>
  drule_all_then strip_assume_tac frame_reachable_while_not_decode_stop >>
  drule_all ip_pullback_same_class >>
  simp[pullback_at_def, ip_pair_def] >> strip_tac >> gvs[] >>
  rename1 `frame_reachable_while _ _ _ C stk0 PG G tt fn0 i t` >>
  `i.inst_opcode <> INVOKE` by fs[inst_same_class_def] >>
  `step_inst fuel C i t = OK t'` by (fs[ip_steps_ok_def] >> metis_tac[]) >>
  qexistsl_tac [`stk0`, `PG`, `G`, `tt`, `fn0`, `i`, `t`, `t'`, `fuel`] >>
  simp[storage_agree_except_def, word_agree_except_def, SUBSET_REFL] >>
  metis_tac[frame_reachable_while_unrestricted]
QED

(* The halting-step clause gives the taints; the states are equal. *)
Theorem ip_final_observations:
  ctx_same_layout C C' /\
  ip_steps_ok F (\G tn fn i s. ~decode_stop G tn fn s) vs C C' ==>
  ^final_observations
Proof
  strip_tac >> map_every qx_gen_tac [`h`, `tt`, `Rt`] >> strip_tac >>
  qpat_x_assum `final_taint _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [final_taint_def]) >>
  `~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
   ~pure_decode_opcode inst.inst_opcode /\ inst.inst_opcode <> ASSERT /\
   inst.inst_opcode <> NOP` by
    (spose_not_then assume_tac >>
     mp_tac (Q.INST [`ctx` |-> `C'`] decode_window_no_taint_observations) >>
     impl_tac >- metis_tac[] >> metis_tac[]) >>
  drule_all_then strip_assume_tac frame_reachable_while_not_decode_stop >>
  drule_all ip_pullback_same_class >> simp[pullback_at_def, ip_pair_def] >>
  strip_tac >> gvs[] >>
  rename1 `frame_reachable_while _ _ _ C stk0 PG G tn fn0 i s` >>
  `i.inst_opcode <> INVOKE` by fs[inst_same_class_def] >>
  `step_inst fuel C i s = Halt h` by (fs[ip_steps_ok_def] >> metis_tac[]) >>
  `(step_taint inst s h tn).t_stor SUBSET (step_taint i s h tn).t_stor /\
   (step_taint inst s h tn).t_trans SUBSET (step_taint i s h tn).t_trans /\
   (step_taint inst s h tn).t_imm SUBSET (step_taint i s h tn).t_imm /\
   ret_taint tn inst s SUBSET ret_taint tn i s` by
    (fs[ip_steps_ok_def] >> metis_tac[]) >>
  qexistsl_tac [`h`, `step_taint i s h tn`, `ret_taint tn i s`] >>
  conj_tac >-
    (simp[final_taint_def] >>
     qexistsl_tac [`stk0`, `PG`, `G`, `tn`, `fn0`, `i`, `s`, `fuel`] >>
     simp[] >> metis_tac[frame_reachable_while_unrestricted]) >>
  simp[storage_agree_except_def, word_agree_except_def, imms_agree_except_def]
QED

(* The per-pass memory certificate: at every reached source state, decode
   stops included, the target instruction at the same position accesses no
   memory, or it is the source's opcode with the operands at their
   positions, equal in value, and a literal still that literal (LOG reads
   its topic count off a literal). *)
Definition ip_mem_kept_def:
  ip_mem_kept vs C C' <=>
    !stk PG G tn fn inst s fn' inst'.
      frame_reachable F vs C stk PG G tn fn inst s /\
      lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
      active_inst fn' inst' s ==>
      MEM inst'.inst_opcode [NOP; JMP; ASSIGN; ADD] \/
      inst'.inst_opcode = inst.inst_opcode /\
      LIST_REL (\op op'. eval_operand op' s = eval_operand op s /\
                         (!w. op = Lit w ==> op' = op))
        inst.inst_operands inst'.inst_operands
End

(* Owed.  The memory carry of an in-place pass, in the form of
   ae_keep2_mem_carry: raw_mem_ok and dload_offset_ok by the certificate
   and the exemption hypothesis, dload_headroom_ok by the two counts.  The
   O2 shape gives fn_inst_wf and no DRET.  Serves AffineFolding (4, 15)
   and SCCP (6, 12, 20). *)
Theorem ip_mem_carry:
  ip_mem_kept vs C C' /\ o1_ctx_shape_at ShapeO2 C /\
  ctx_dload_count C' <= ctx_dload_count C /\
  (ctx_has_dalloca C' ==> ctx_has_dalloca C) /\
  frame_reachable F vs C stk PG G tn fn inst s /\
  ip_pair C' stk PG G tn fn inst s stk' PG' G' tn' fn' inst' t /\
  (mem_check_exempt fn inst s ==> mem_check_exempt fn' inst' t) ==>
  (raw_mem_ok C fn inst s ==> raw_mem_ok C' fn' inst' t) /\
  (dload_offset_ok C fn inst s ==> dload_offset_ok C' fn' inst' t) /\
  (dload_headroom_ok C fn inst s ==> dload_headroom_ok C' fn' inst' t)
Proof
  strip_tac >> gvs[ip_pair_def] >>
  `dload_headroom_ok C fn inst s ==> dload_headroom_ok C' fn' inst' s` by
    metis_tac[dload_headroom_transport, arithmeticTheory.LESS_EQ_REFL] >>
  ASM_REWRITE_TAC [] >>
  qpat_x_assum `ip_mem_kept _ _ _` (mp_tac o REWRITE_RULE [ip_mem_kept_def]) >>
  disch_then (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`inst`,`s`,`fn'`,`inst'`] mp_tac) >>
  ASM_REWRITE_TAC [] >> disch_then (DISJ_CASES_THEN2 ASSUME_TAC strip_assume_tac)
  >- (qpat_x_assum `MEM _ _` (strip_assume_tac o SIMP_RULE bool_ss [MEM]) >>
      simp[raw_mem_ok_def, dload_offset_ok_def, inst_mem_ok_in_fn_def,
           dalloca_no_wrap_def, inst_mem_below_frontiers_def,
           source_memory_read_ranges_def, source_memory_write_ranges_def]) >>
  `MEM fn C.ctx_functions /\ MEM inst (fn_insts fn)` by
    metis_tac[frame_reachable_functions_member, scfg_frame_reachable_active,
              active_inst_mem_fn_insts] >>
  `inst_wf inst /\ inst.inst_opcode <> DRET` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM, fn_inst_wf_def, no_dret_def] >>
     metis_tac[fn_insts_mem_block]) >>
  mp_tac (Q.INST [`t` |-> `s`, `fn` |-> `fn`, `fn'` |-> `fn'`,
                  `i` |-> `inst`, `j` |-> `inst'`] keep2_mem_list_rel) >>
  simp[]
QED

(* The run carry of an in-place pass through the 28-36 driver's form: the
   boundary is ip_pair, whose target instruction is active, so the guard
   clause of ip_steps_ok sends a stopped source to a stopped target and the
   per-pass state transfer gives boundary_run_ok. *)
Theorem ip_ptr_run_carry:
  ptr_run_ok retaint lo C vs /\ (ctx_has_dalloca C' ==> ctx_has_dalloca C) /\
  ip_steps_ok retaint (\G tn fn i s. ~decode_stop G tn fn s) vs C C' /\
  (!stk' PG' G' tn' fn' inst' t.
     frame_reachable_while retaint (\G tn fn i s. ~decode_stop G tn fn s)
       vs C' stk' PG' G' tn' fn' inst' t ==>
     pullback_at retaint (\G tn fn i s. ~decode_stop G tn fn s) vs C (ip_pair C')
       stk' PG' G' tn' fn' inst' t) /\
  (!stk PG G tn fn inst s fn' inst'.
     frame_reachable_while retaint (\G tn fn i s. ~decode_stop G tn fn s)
       vs C stk PG G tn fn inst s /\
     lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
     active_inst fn' inst' s /\ ptr_state_ok lo G tn fn inst s ==>
     ptr_state_ok lo G tn fn' inst' s) ==>
  ptr_run_ok retaint lo C' vs
Proof
  strip_tac >>
  `boundary_run_ok retaint lo vs C (ip_pair C')` by
    (simp[boundary_run_ok_def, ip_pair_def, alloc_bound_ok_def] >>
     rpt strip_tac >> gvs[] >> disj1_tac >>
     qpat_x_assum `!stk PG G tn fn inst s fn' inst'. _ ==> ptr_state_ok _ _ _ _ _ _`
       irule >> metis_tac[]) >>
  `pulls_back retaint vs vs C C' (ip_pair C')` by
    (simp[pulls_back_def, pullback_or_stopped_def] >> rpt strip_tac >>
     first_x_assum drule >> simp[pullback_at_def] >> strip_tac >>
     rename1 `ip_pair C' stk0 PG0 G0 tn0 fn0 i0 s0 stk PG G tn fn i s` >>
     Cases_on `decode_stop G0 tn0 fn0 s0`
     >- (disj2_tac >> fs[ip_pair_def] >> gvs[] >>
         conj_tac >- (fs[ip_steps_ok_def] >> metis_tac[]) >>
         simp[alloc_bound_ok_def] >>
         qexistsl_tac [`stk0`, `PG`, `G`, `tn`, `fn0`, `i0`, `s`] >> simp[]) >>
     disj1_tac >> metis_tac[]) >>
  metis_tac[driver_ptr_run_carry, ptr_run_ok_def]
QED

(* ===== AffineFolding (4, 15) ===== *)

Theorem af_context_functions:
  ctx_pass_stage rpolicy (CFP_Simple VP_AffineFolding) view C C' ==>
  C'.ctx_entry = C.ctx_entry /\ C'.ctx_functions = MAP af_transform_function C.ctx_functions
Proof
  simp[ctx_pass_stage_def, LIST_REL_EL_EQN, LIST_EQ_REWRITE, EL_MAP] >>
  metis_tac[af_pass_step_function]
QED

Theorem af_inst_class[local]:
  inst_same_class i (af_transform_inst dfg info i) /\
  ((af_transform_inst dfg info i).inst_opcode = DALLOCA ==> i.inst_opcode = DALLOCA)
Proof
  Cases_on `af_rewrite_inst dfg info i` >>
  simp[af_transform_inst_def, inst_same_class_def] >>
  drule af_rewrite_inst_cases >> strip_tac >> gvs[is_terminator_def]
QED

(* Each affine visit keeps outputs, leaves PHI, ASSIGN and PARAM alone
   and turns ADD or SUB into ASSIGN or ADD. *)
Theorem af_stage_same_layout:
  ctx_pass_stage rpolicy (CFP_Simple VP_AffineFolding) view C C' ==>
  ctx_same_layout C C'
Proof
  strip_tac >> drule_then strip_assume_tac af_context_functions >>
  simp[ctx_same_layout_def, LIST_REL_EL_EQN, EL_MAP, same_layout_def] >>
  gen_tac >> strip_tac >>
  qspec_then `EL n C.ctx_functions` strip_assume_tac af_transform_position >>
  qspec_then `EL n C.ctx_functions` mp_tac af_transform_blocks >>
  simp[LIST_REL_EL_EQN] >> strip_tac >>
  conj_tac >-
    (qpat_assum `_ with fn_blocks := _ = _` (SUBST1_TAC o SYM) >> simp[]) >>
  rpt strip_tac >> metis_tac[af_inst_class]
QED

Theorem af_active[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_AffineFolding) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\
  frame_reachable_while F Q vs C stk PG G tn fn inst s /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  active_inst fn' inst' s ==>
  fn' = af_transform_function fn /\
  af_inst_image fn inst inst' /\
  (wf_ssa fn /\ inst.inst_opcode <> PHI ==>
   !bb v. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ MEM (Var v) inst'.inst_operands ==>
          def_available_at fn bb (SOME inst) v)
Proof
  strip_tac >>
  `frame_reachable F vs C stk PG G tn fn inst s` by
    metis_tac[frame_reachable_while_unrestricted] >>
  `MEM fn C.ctx_functions /\ active_inst fn inst s` by
    metis_tac[frame_reachable_functions_member, frame_reachable_active_inst] >>
  drule_then strip_assume_tac af_context_functions >>
  `wf_function fn /\ lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    fs[o1_ctx_shape_at_def, ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def,
       EVERY_MEM, o1_fn_shape_at_def, lookup_function_self] >>
  `!g. (af_transform_function g).fn_name = g.fn_name` by
    (gen_tac >> qspec_then `g` strip_assume_tac af_transform_position >>
     qpat_assum `_ with fn_blocks := _ = g` (mp_tac o Q.AP_TERM `\f. f.fn_name`) >> simp[]) >>
  `fn' = af_transform_function fn` by gvs[lookup_function_map] >>
  qpat_x_assum `fn' = af_transform_function fn` SUBST_ALL_TAC >>
  `wf_function (af_transform_function fn)` by metis_tac[af_preserves_wf_function] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME inst` by
    metis_tac[active_inst_lookup_distinct, wf_function_def] >>
  `?bb'. lookup_block s.vs_current_bb (af_transform_function fn).fn_blocks = SOME bb' /\
         get_instruction bb' s.vs_inst_idx = SOME inst'` by
    metis_tac[active_inst_lookup_distinct, wf_function_def] >>
  `?k. k < LENGTH fn.fn_blocks /\ EL k fn.fn_blocks = bb` by
    metis_tac[lookup_block_MEM, MEM_EL] >>
  qspec_then `fn` (strip_assume_tac o REWRITE_RULE [LIST_REL_EL_EQN]) af_transform_blocks >>
  fs[] >>
  `k < LENGTH (af_transform_function fn).fn_blocks` by simp[] >>
  qpat_assum `!n. n < LENGTH fn.fn_blocks ==> _` (qspec_then `k` mp_tac) >>
  simp[LIST_REL_EL_EQN] >> strip_tac >>
  `(EL k (af_transform_function fn).fn_blocks) = bb'` by
    (match_mp_tac (Q.SPECL [`af_transform_function fn`,
       `EL k (af_transform_function fn).fn_blocks`, `bb'`] same_label_same_block) >>
     simp[EL_MEM] >> metis_tac[lookup_block_MEM, lookup_block_label]) >>
  fs[get_instruction_def, AllCaseEqs()] >> rpt strip_tac
  >- metis_tac[] >>
  mp_tac (Q.SPECL [`fn`, `k`, `s.vs_inst_idx`, `v`]
           affineFoldingWfSsaTheory.af_transform_operands_available) >>
  simp[]
QED

Theorem af_boundary_enter[local]:
  wf_function fn /\ wf_ssa fn /\ fn_local_fact fn R /\
  boundary_state fn R s /\ enters_block fn s t ==>
  boundary_state fn R t
Proof
  rw[enters_block_def] >> metis_tac[boundary_state_phis]
QED

Theorem af_boundary_on_run[local]:
  !vs C fn inst s.
    raw_reachable vs C fn inst s ==>
    o1_run_state_ok vs /\
    EVERY (\g. wf_function g /\ wf_ssa g /\ fn_inst_wf g /\ fn_local_fact g (R g))
      C.ctx_functions ==>
    boundary_state fn (R fn) s
Proof
  ho_match_mp_tac raw_reachable_strongind >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (strip_tac >> imp_res_tac lookup_function_MEM >> fs[EVERY_MEM, o1_run_state_ok_def,
       o1_initial_state_ok_def] >>
      irule af_boundary_enter >> simp[] >>
      first_assum (irule_at Any) >>
      metis_tac[boundary_state_entry, context_fn_entry_state])
  >- (strip_tac >> drule raw_reachable_members >> strip_tac >>
      `wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ fn_local_fact fn (R fn)`
        by fs[EVERY_MEM] >>
      `EVERY wf_function C.ctx_functions` by fs[EVERY_MEM] >>
      `inst.inst_opcode <> PHI` by metis_tac[raw_reachable_no_phi] >>
      `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME inst` by
        metis_tac[active_inst_lookup_distinct, wf_function_def] >>
      irule boundary_state_step >> simp[] >>
      qexistsl_tac [`C`, `fuel`] >>
      gvs[get_instruction_def, AllCaseEqs()])
  >- (strip_tac >> drule raw_reachable_members >> strip_tac >>
      `wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ fn_local_fact fn (R fn)`
        by fs[EVERY_MEM] >>
      drule_all active_terminator_cfg_transition >> strip_tac >>
      drule enters_block_control_labels >> strip_tac >>
      `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME inst` by
        metis_tac[active_inst_lookup_distinct, wf_function_def] >>
      irule af_boundary_enter >> simp[] >>
      first_assum (irule_at Any) >>
      `inst.inst_opcode <> INVOKE` by (strip_tac >> fs[is_terminator_def]) >>
      `s'.vs_inst_idx = 0` by
        metis_tac[step_inst_non_invoke, terminator_OK_inst_idx_0] >>
      irule boundary_state_jump >> simp[] >>
      qexistsl_tac [`bb`, `s`] >> fs[get_instruction_def, AllCaseEqs()] >>
      metis_tac[terminator_OK_inst_idx_0, step_terminator_preserves_vars,
                step_inst_preserves_labels_always])
  >> strip_tac >> imp_res_tac lookup_function_MEM >> fs[EVERY_MEM] >>
  irule af_boundary_enter >> simp[] >> first_assum (irule_at Any) >>
  metis_tac[boundary_state_entry, setup_callee_fn_entry_state]
QED

Theorem af_step_at_reached[local]:
  EVERY wf_ssa C.ctx_functions /\
  o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  frame_reachable_while F Q vs C stk PG G tn fn inst s /\
  af_rewrite_inst dfg (af_compute_fn_var_info fn) inst = SOME x /\
  (!bb v. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ MEM (Var v) x.inst_operands ==>
          def_available_at fn bb (SOME inst) v) ==>
  step_inst fuel ctx x s = step_inst fuel ctx inst s
Proof
  strip_tac >>
  `EVERY (\g. wf_function g /\ wf_ssa g /\ fn_inst_wf g) C.ctx_functions` by
    fs[EVERY_MEM, o1_ctx_shape_at_def, o1_fn_shape_at_def] >>
  `EVERY wf_function C.ctx_functions` by fs[EVERY_MEM] >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  `raw_reachable vs C fn inst s` by
    (drule_all frame_reachable_raw >> simp[]) >>
  drule raw_reachable_members >> strip_tac >>
  `wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn` by fs[EVERY_MEM] >>
  `active_inst fn inst s` by metis_tac[raw_reachable_active] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME inst` by
      metis_tac[active_inst_lookup_distinct, wf_function_def] >>
  irule af_rewrite_step_at_boundary >> qexistsl_tac [`bb`, `dfg`, `fn`] >> simp[] >>
  drule af_boundary_on_run >> simp[EVERY_MEM] >>
  disch_then (qspec_then `\g v t. !vi. ALOOKUP (af_compute_fn_var_info g) v = SOME vi ==> vi_sound vi v t` mp_tac) >>
  simp[] >> impl_tac >> simp[] >> rpt strip_tac >> fs[EVERY_MEM] >>
  irule af_local_fact >> fs[EVERY_MEM]
QED

(* Owed.  The landed stop_transfer_prefix at the in-place pair with nothing
   deleted.  ip_guard_of_stop_transfer reads the guard clause of af_steps_ok
   off it. *)
Theorem af_guard_pulls_back_cut:
  ctx_pass_stage rpolicy (CFP_Simple VP_AffineFolding) view C C' /\
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  dead_wf D /\ o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  o2_safe_cut D lo n C vs ==>
  stop_transfer_prefix (\G tn fn i s. ~decode_stop G tn fn s)
    vs C inst_same_class (\fn i. F)
    (\stk PG G tn fn i s stk' PG' G' tn' fn' j t.
       ip_pair C' stk PG G tn fn i s stk' PG' G' tn' fn' j t /\ gas_cut n vs s)
Proof
  cheat
QED

Theorem af_guard_pulls_back:
  ctx_pass_stage rpolicy (CFP_Simple VP_AffineFolding) view C C' /\
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  dead_wf D /\ o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  src_inv_of F o2_ptr_ok D C vs /\
  fixed_region_reserved lo C /\ ptr_discipline_of F o2_ptr_ok lo C vs ==>
  stop_transfer_prefix (\G tn fn i s. ~decode_stop G tn fn s)
    vs C inst_same_class (\fn i. F) (ip_pair C')
Proof
  strip_tac >>
  qpat_x_assum `src_inv_of _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [o2_safe_cut_whole]) >>
  drule_all af_guard_pulls_back_cut >>
  simp[stop_transfer_prefix_def, gas_cut_def]
QED

Theorem af_other_output_record[local]:
  wf_ssa fn /\ MEM inst (fn_insts fn) /\ MEM v inst.inst_outputs /\
  ~MEM inst.inst_opcode [ADD; SUB; ASSIGN] /\
  ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==>
  vi = VarInfo (SOME (Var v)) 0w
Proof
  strip_tac >>
  `?pre tail. fn_insts fn = pre ++ inst::tail` by metis_tac[MEM_SPLIT] >>
  `~MEM v (FLAT (MAP (\i. i.inst_outputs) pre))` by
    (fs[wf_ssa_def, ssa_form_def, MAP_APPEND, FLAT_APPEND, ALL_DISTINCT_APPEND] >>
     metis_tac[]) >>
  `ALOOKUP (FOLDL af_compute_info_step [] pre) v = NONE` by
    (drule af_info_fold_other >> disch_then (qspec_then `[]` mp_tac) >> simp[]) >>
  drule_all af_info_at_definition >> strip_tac >>
  Cases_on `inst.inst_outputs` >> gvs[af_compute_info_step_def] >>
  Cases_on `t` >> gvs[af_compute_info_step_def]
QED

Theorem af_resume_boundary_value[local]:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ active_inst fn callinst s /\
  callinst.inst_opcode = INVOKE /\
  boundary_state fn
    (\v s. !vi. ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==>
                vi_sound vi v s) s /\
  bind_outputs callinst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state s last)) = SOME t ==>
  boundary_state fn
    (\v s. !vi. ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==>
                vi_sound vi v s) (t with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >>
  `t.vs_current_bb = s.vs_current_bb` by metis_tac[return_binding_current_bb] >>
  `t.vs_labels = s.vs_labels` by metis_tac[bind_outputs_labels,return_state_labels] >>
  `!v. ~MEM v callinst.inst_outputs ==> lookup_var v t = lookup_var v s` by
    (rpt strip_tac >> drule_all bind_outputs_lookup_outside >>
     Cases_on `ret.iret_adopt_fmp` >>
     simp[merge_callee_state_def,adopt_return_fmp_def,lookup_var_def]) >>
  `!v. MEM v callinst.inst_outputs ==> IS_SOME (lookup_var v t)` by
    (drule bind_outputs_fdom >> simp[lookup_var_def,FLOOKUP_DEF] >> metis_tac[]) >>
  `MEM callinst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `fn_local_fact fn (\v s. !vi. ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==>
                             vi_sound vi v s)` by metis_tac[af_local_fact] >>
  fs[active_inst_def] >>
  rename1 `MEM bb fn.fn_blocks` >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    metis_tac[MEM_lookup_block,wf_function_def,fn_labels_def] >>
  `!vi v n. vi_sound vi v (t with vs_inst_idx := n) = vi_sound vi v t` by
    (Cases >> Cases >> simp[vi_sound_def] >> Cases_on `x` >> simp[eval_operand_def,lookup_var_def]) >>
  `!v n. lookup_var v (t with vs_inst_idx := n) = lookup_var v t` by simp[lookup_var_def] >>
  gvs[boundary_state_def,fn_boundary_def,boundary_pred_def] >>
  conj_tac
  >- (mp_tac (BETA_RULE (Q.INST [`Q` |->
        `\v s. !vi. ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==> vi_sound vi v s`,
        `bb` |-> `bb`, `s` |-> `s`, `s'` |-> `t`] dom_facts_frame)) >>
      fs[wf_ssa_def] >> metis_tac[EL_MEM]) >>
  irule prefix_pred_suc >> simp[] >> conj_tac
  >- (rpt strip_tac >>
      `vi = VarInfo (SOME (Var v)) 0w` by
        (irule af_other_output_record >>
         qexistsl_tac [`fn`,`EL s.vs_inst_idx bb.bb_instructions`] >> simp[]) >>
      simp[vi_sound_value,af_vi_value_def,eval_operand_def,GSYM lookup_var_def,
           wordsTheory.WORD_ADD_0]) >>
  mp_tac (BETA_RULE (Q.INST [`Q` |->
    `\v s. !vi. ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==> vi_sound vi v s`,
    `bb` |-> `bb`, `s` |-> `s`, `s'` |-> `t`,
    `n` |-> `s.vs_inst_idx`] prefix_facts_step)) >>
  fs[wf_ssa_def]
QED

Theorem af_boundary_value_entry[local]:
  wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn /\
  fn_entry_label fn = SOME s.vs_current_bb /\ s.vs_inst_idx = 0 /\
  enters_block fn s u ==>
  boundary_state fn
    (\v s. !vi. ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==> vi_sound vi v s) u
Proof
  strip_tac >>
  `boundary_state fn
    (\v s. !vi. ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==> vi_sound vi v s) s`
    by (simp[boundary_state_def,fn_boundary_def,fn_reachable_def,boundary_pred_def] >>
        metis_tac[lookup_block_label,dom_pred_entry]) >>
  fs[enters_block_def] >>
  irule boundary_state_phis >> simp[] >> metis_tac[af_local_fact]
QED

Theorem af_boundary_value_stack[local]:
  !guard vs C stk PG G tn fn inst s.
    frame_reachable_while F guard vs C stk PG G tn fn inst s ==>
    EVERY (\fn. wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn) C.ctx_functions ==>
    MEM fn C.ctx_functions /\
    boundary_state fn
      (\v s. !vi. ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==> vi_sound vi v s) s /\
    EVERY (\f. MEM f.cf_fn C.ctx_functions /\
      active_inst f.cf_fn f.cf_inst f.cf_state /\ f.cf_inst.inst_opcode = INVOKE /\
      boundary_state f.cf_fn
        (\v s. !vi. ALOOKUP (af_compute_fn_var_info f.cf_fn) v = SOME vi ==> vi_sound vi v s)
        f.cf_state) stk
Proof
  ho_match_mp_tac (Q.SPEC `F` frame_reachable_while_ind) >> rpt conj_tac >> rpt gen_tac >>
  strip_tac >> simp[EVERY_MEM] >> strip_tac >> fs[EVERY_MEM]
  >- (drule lookup_function_MEM >> strip_tac >> simp[] >>
      irule af_boundary_value_entry >> simp[] >>
      qexists_tac `vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
      simp[])
  >- (res_tac >> simp[] >>
      `inst.inst_opcode <> PHI` by metis_tac[venomExecProofsTheory.step_inst_ok_imp_not_phi] >>
      fs[active_inst_def] >>
      `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
        metis_tac[MEM_lookup_block,wf_function_def,fn_labels_def] >>
      irule boundary_state_step >> simp[] >> metis_tac[af_local_fact])
  >- (res_tac >> simp[] >>
      drule_all active_terminator_cfg_transition >> strip_tac >>
      drule enters_block_control_labels >> strip_tac >>
      fs[active_inst_def] >>
      `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
        metis_tac[MEM_lookup_block,wf_function_def,fn_labels_def] >>
      irule af_boundary_enter >> simp[af_local_fact] >>
      first_assum (irule_at Any) >>
      `inst.inst_opcode <> INVOKE` by (strip_tac >> fs[is_terminator_def]) >>
      `s'.vs_inst_idx = 0` by
        metis_tac[step_inst_non_invoke, terminator_OK_inst_idx_0] >>
      irule boundary_state_jump >> simp[af_local_fact] >>
      qexistsl_tac [`bb`,`s`] >> simp[] >>
      metis_tac[step_terminator_preserves_vars,step_inst_preserves_labels_always])
  >- (res_tac >> simp[] >>
      drule lookup_function_MEM >> strip_tac >> simp[] >>
      irule af_boundary_value_entry >> simp[] >>
      drule setup_callee_fn_entry_state >> fs[fn_entry_state_def] >> metis_tac[]) >>
  res_tac >> simp[] >> metis_tac[af_resume_boundary_value]
QED

Overload af_ghost_fact[local] =
  ``\fn G tn v. !vi. ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==>
     op_prov G (Var v) =
       (case vi_base vi of NONE => NONE | SOME b => op_prov G b) /\
     op_taint tn (Var v) =
       (case vi_base vi of NONE => {} | SOME b => op_taint tn b)``

Theorem af_operand_ghost[local]:
  wf_ssa fn /\ fn_insts fn = pre ++ inst::tail /\
  (!v. MEM (Var v) inst.inst_operands ==> af_ghost_fact fn G tn v) /\
  MEM op inst.inst_operands ==>
  op_prov G op =
    (case vi_base (vi_lookup (FOLDL af_compute_info_step [] pre) op) of
       NONE => NONE | SOME b => op_prov G b) /\
  op_taint tn op =
    (case vi_base (vi_lookup (FOLDL af_compute_info_step [] pre) op) of
       NONE => {} | SOME b => op_taint tn b)
Proof
  Cases_on `op` >> simp[vi_lookup_def, vi_base_def, op_prov_def, op_taint_def] >>
  strip_tac >>
  Cases_on `ALOOKUP (FOLDL af_compute_info_step [] pre) s` >>
  simp[vi_base_def, op_prov_def, op_taint_def] >>
  `ALOOKUP (af_compute_fn_var_info fn) s = SOME x` by
    (simp[af_compute_fn_var_info_def, af_compute_var_info_def] >>
     mp_tac (Q.SPECL [`pre`, `x`]
       (Q.INST [`v` |-> `s`, `tail` |-> `inst::tail`] af_info_prefix_agrees)) >>
     fs[wf_ssa_def, ssa_form_def] >> metis_tac[APPEND, APPEND_ASSOC]) >>
  metis_tac[op_prov_def, op_taint_def]
QED

Theorem af_step_ghost_lookup[local]:
  (!v. ~MEM v i.inst_outputs ==>
      op_prov (step_prov PG G i t) (Var v) = op_prov G (Var v) /\
      op_taint (step_taint i s t tn) (Var v) = op_taint tn (Var v)) /\
  (!v. i.inst_outputs = [v] ==>
      op_prov (step_prov PG G i t) (Var v) = out_prov PG G i t /\
      op_taint (step_taint i s t tn) (Var v) = out_taint tn i s)
Proof
  Cases_on `i.inst_outputs`
  >- simp[step_prov_def, set_prov_def, step_taint_def, set_var_taint_def,
          op_prov_def, op_taint_def, FLOOKUP_DRESTRICT] >>
  rename1 `i.inst_outputs = out::rest` >> Cases_on `rest` >>
  Cases_on `out_prov PG G i t` >>
  simp[step_prov_def, set_prov_def, step_taint_def, set_var_taint_def,
       op_prov_def, op_taint_def, FLOOKUP_DRESTRICT, FLOOKUP_UPDATE]
QED

Theorem af_output_ghost[local]:
  wf_ssa fn /\ MEM i (fn_insts fn) /\ MEM v i.inst_outputs /\
  (!u. MEM (Var u) i.inst_operands ==> af_ghost_fact fn G tn u) /\
  taint_ok fn tn i s /\ step_inst fuel C i s = OK t ==>
  af_ghost_fact fn (step_prov PG G i t) (step_taint i s t tn) v
Proof
  strip_tac >> rpt gen_tac >> disch_tac >>
  Cases_on `~MEM i.inst_opcode [ADD;SUB;ASSIGN]`
  >- metis_tac[af_other_output_record, vi_base_def, optionTheory.option_case_def] >>
  `?pre tail. fn_insts fn = pre ++ i::tail` by metis_tac[MEM_SPLIT] >>
  drule_all af_info_at_definition >> strip_tac >>
  `~MEM v (FLAT (MAP (\i. i.inst_outputs) pre))` by
    (fs[wf_ssa_def, ssa_form_def, MAP_APPEND, FLAT_APPEND, ALL_DISTINCT_APPEND] >>
     metis_tac[]) >>
  `ALOOKUP (FOLDL af_compute_info_step [] pre) v = NONE` by
    (drule af_info_fold_other >> disch_then (qspec_then `[]` mp_tac) >> simp[]) >>
  `i.inst_outputs = [v]` by
    (Cases_on `i.inst_outputs` >> gvs[af_compute_info_step_def] >>
     Cases_on `t'` >> gvs[af_compute_info_step_def]) >>
  `op_prov (step_prov PG G i t) (Var v) = out_prov PG G i t /\
   op_taint (step_taint i s t tn) (Var v) = out_taint tn i s` by
    metis_tac[af_step_ghost_lookup] >>
  `!b. b <> Var v ==>
       op_prov (step_prov PG G i t) b = op_prov G b /\
       op_taint (step_taint i s t tn) b = op_taint tn b` by
    (Cases >> simp[op_prov_def, op_taint_def] >> strip_tac >>
     mp_tac (Q.SPEC `s'` (CONJUNCT1 af_step_ghost_lookup)) >>
     simp[op_prov_def, op_taint_def]) >>
  `!op. MEM op i.inst_operands ==>
       op_prov G op =
         (case vi_base (vi_lookup (FOLDL af_compute_info_step [] pre) op) of
            NONE => NONE | SOME b => op_prov G b) /\
       op_taint tn op =
         (case vi_base (vi_lookup (FOLDL af_compute_info_step [] pre) op) of
            NONE => {} | SOME b => op_taint tn b)` by
    (rpt strip_tac >> drule_all af_operand_ghost >> simp[]) >>
  qabbrev_tac `info = FOLDL af_compute_info_step [] pre` >>
  Cases_on `i.inst_opcode = ASSIGN`
  >- (fs[step_inst_non_invoke, step_inst_base_ASSIGN, AllCaseEqs()] >>
      rename1 `i.inst_operands = [a]` >>
      first_x_assum (qspec_then `a` mp_tac) >> simp[] >>
      Cases_on `vi_lookup info a` >>
      gvs[af_compute_info_step_def, transfer_assign_def, vi_base_def] >>
      Cases_on `o'` >> gvs[out_prov_def, out_taint_def, first_prov_def] >>
      Cases_on `x = Var v` >> Cases_on `op_prov G a` >> fs[]) >>
  `i.inst_opcode = ADD \/ i.inst_opcode = SUB` by fs[] >>
  `!a. MEM a i.inst_operands ==> op_taint tn a = {}` by
    (fs[taint_ok_def] >> metis_tac[]) >>
  `?a b. i.inst_operands = [a;b]` by
    (qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
     strip_tac >>
     gvs[step_inst_non_invoke, step_inst_base_ADD, step_inst_base_SUB,
         exec_pure2_def, AllCaseEqs()]) >>
  qpat_assum `!op. MEM op _ ==> _ = _ /\ _ = _`
    (fn th => mp_tac (Q.SPEC `a` th) >> mp_tac (Q.SPEC `b` th)) >> simp[] >>
  Cases_on `vi_lookup info a` >> Cases_on `vi_lookup info b` >>
  rename1 `vi_lookup info a = VarInfo va ka` >>
  rename1 `vi_lookup info b = VarInfo vb kb` >>
  Cases_on `eval_operand a s` >> Cases_on `va` >> Cases_on `vb` >>
  fs[af_compute_info_step_def, transfer_add_def, transfer_sub_def, vi_base_def,
     out_prov_def, out_taint_def, first_prov_def] >>
  rpt strip_tac >> gvs[vi_base_def] >>
  Cases_on `op_prov G a` >> fs[] >>
  FIRST [qmatch_goalsub_rename_tac `op_prov (step_prov PG G i t) base_op`,
         qmatch_goalsub_rename_tac `op_taint (step_taint i s t tn) base_op`] >>
  Cases_on `base_op = Var v` >> fs[] >>
  Cases_on `op_prov G base_op` >> fs[]
QED

Theorem af_ghost_frame[local]:
  wf_ssa fn /\ wf_function fn /\
  MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\ MEM v i.inst_outputs /\
  (!u. u = v \/ def_available_at fn bb (SOME i) u ==>
      op_prov H (Var u) = op_prov G (Var u) /\
      op_taint tt (Var u) = op_taint tn (Var u)) /\
  af_ghost_fact fn G tn v ==> af_ghost_fact fn H tt v
Proof
  strip_tac >> rpt gen_tac >> disch_tac >>
  qpat_x_assum `af_ghost_fact fn G tn v` drule >> strip_tac >>
  Cases_on `vi_base vi` >> gvs[] >>
  Cases_on `x` >> gvs[] >> simp[op_prov_def, op_taint_def] >>
  fs[op_prov_def, op_taint_def] >>
  metis_tac[af_var_info_base_available]
QED

Theorem af_dominator_ghost_frame[local]:
  wf_ssa fn /\ wf_function fn /\ MEM bb fn.fn_blocks /\
  (!u. (!i. MEM i bb.bb_instructions ==> ~MEM u i.inst_outputs) ==>
       op_prov H (Var u) = op_prov G (Var u) /\
       op_taint tt (Var u) = op_taint tn (Var u)) /\
  dom_pred fn bb.bb_label (af_ghost_fact fn G tn) ==>
  dom_pred fn bb.bb_label (af_ghost_fact fn H tt)
Proof
  simp[dom_pred_def] >> strip_tac >> rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`bb` |-> `db`, `i` |-> `di`] af_ghost_frame) >>
  impl_tac >- (fs[wf_ssa_def] >> metis_tac[strict_dominator_reads_exclude_output]) >>
  simp[]
QED

Theorem af_boundary_ghost_next[local]:
  wf_ssa fn /\ wf_function fn /\ MEM bb fn.fn_blocks /\
  n < LENGTH bb.bb_instructions /\
  (!v. ~MEM v (EL n bb.bb_instructions).inst_outputs ==>
      op_prov H (Var v) = op_prov G (Var v) /\
      op_taint tt (Var v) = op_taint tn (Var v)) /\
  (!v. MEM v (EL n bb.bb_instructions).inst_outputs ==> af_ghost_fact fn H tt v) /\
  boundary_pred fn bb n (af_ghost_fact fn G tn) ==>
  boundary_pred fn bb (SUC n) (af_ghost_fact fn H tt)
Proof
  strip_tac >> fs[boundary_pred_def] >> conj_tac
  >- (irule af_dominator_ghost_frame >> simp[] >>
      qexistsl_tac [`G`, `tn`] >> metis_tac[EL_MEM]) >>
  irule prefix_pred_suc >> simp[] >>
  fs[prefix_pred_def] >> rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`i` |-> `EL j bb.bb_instructions`] af_ghost_frame) >>
  impl_tac >- (fs[EL_MEM,wf_ssa_def] >> metis_tac[earlier_reads_exclude_output]) >>
  simp[]
QED

Theorem af_phi_ghost_frame[local]:
  !is. (!i. MEM i is ==> ~MEM v i.inst_outputs) ==>
  op_prov (phis_prov prev G is) (Var v) = op_prov G (Var v) /\
  op_taint (tn with t_var := phis_taint prev tn is) (Var v) = op_taint tn (Var v)
Proof
  Induct >> simp[phis_prov_def, phis_taint_def, op_taint_var] >>
  gen_tac >> strip_tac >>
  `~MEM v h.inst_outputs` by (first_x_assum (qspec_then `h` mp_tac) >> simp[]) >>
  `h.inst_outputs <> [v]` by (strip_tac >> fs[]) >>
  Cases_on `h.inst_opcode = PHI` >>
  fs[phis_prov_def, phis_taint_def, op_prov_def, op_taint_var,
     FLOOKUP_set_prov, var_taint_set]
QED

Theorem af_boundary_ghost_phis[local]:
  wf_ssa fn /\ wf_function fn /\
  lookup_block post.vs_current_bb fn.fn_blocks = SOME bb /\
  enters_block fn post s /\
  dom_pred fn bb.bb_label (af_ghost_fact fn G tn) ==>
  fn_boundary fn (af_ghost_fact fn (entry_prov fn post G) (entry_taint_vars fn post tn)) s
Proof
  strip_tac >> fs[enters_block_def, fn_boundary_def, boundary_pred_def,
                  entry_prov_def, entry_taint_vars_def] >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `s_phi.vs_current_bb = post.vs_current_bb` by
    metis_tac[eval_phis_preserves_current_bb] >>
  gvs[] >> conj_tac
  >- (irule af_dominator_ghost_frame >> simp[] >>
      qexistsl_tac [`G`, `tn`] >> simp[af_phi_ghost_frame]) >>
  simp[prefix_pred_def] >> rpt strip_tac >>
  `(EL j bb.bb_instructions).inst_opcode = PHI` by
    metis_tac[phi_prefix_length_el_phi] >>
  `MEM (EL j bb.bb_instructions) (fn_insts fn)` by
    metis_tac[EL_MEM,MEM_fn_insts] >>
  `~MEM (EL j bb.bb_instructions).inst_opcode [ADD;SUB;ASSIGN]` by simp[] >>
  rpt strip_tac >>
  drule_all af_other_output_record >> simp[vi_base_def]
QED

Theorem af_boundary_ghost_jump[local]:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\
  active_inst fn inst s /\ fn_reachable fn s.vs_current_bb /\
  fn_boundary fn (af_ghost_fact fn G tn) s /\
  is_terminator inst.inst_opcode /\ step_inst fuel C inst s = OK post /\
  ~post.vs_halted /\ enters_block fn post t ==>
  fn_boundary fn (af_ghost_fact fn (entry_prov fn post G) (entry_taint_vars fn post tn)) t
Proof
  strip_tac >> drule_all active_terminator_cfg_transition >> strip_tac >>
  `t.vs_current_bb = post.vs_current_bb` by metis_tac[enters_block_control_labels] >>
  `?bb'. lookup_block post.vs_current_bb fn.fn_blocks = SOME bb'` by
    fs[enters_block_def] >>
  irule (Q.INST [`bb` |-> `bb'`, `post` |-> `post`] af_boundary_ghost_phis) >>
  simp[] >>
  fs[fn_boundary_def,active_inst_def] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
     metis_tac[wf_lookup_block] >>
  `bb'.bb_label = post.vs_current_bb` by metis_tac[lookup_block_label] >>
  `bb_well_formed bb` by fs[wf_function_def,EVERY_MEM] >>
  mp_tac (BETA_RULE (Q.INST [`bb` |-> `bb`, `n` |-> `s.vs_inst_idx`,
    `lbl` |-> `bb'.bb_label`, `P` |-> `af_ghost_fact fn G tn`]
    boundary_pred_exit)) >> fs[]
QED

Theorem af_ghost_fact_tvar[local]:
  tn.t_var = tt.t_var ==> af_ghost_fact fn G tn = af_ghost_fact fn G tt
Proof
  `!a. tn.t_var = tt.t_var ==> op_taint tn a = op_taint tt a` by
    (Cases >> simp[op_taint_def]) >>
  simp[FUN_EQ_THM] >> metis_tac[]
QED

Theorem af_ghost_fact_empty[local]:
  tn.t_var = FEMPTY ==> af_ghost_fact fn FEMPTY tn v
Proof
  `!a. op_prov FEMPTY a = NONE /\ (tn.t_var = FEMPTY ==> op_taint tn a = {})` by
    (Cases >> simp[op_prov_def, op_taint_def]) >>
  rpt strip_tac >> Cases_on `vi_base vi` >> simp[]
QED

Theorem af_fn_boundary_ghost_next[local]:
  wf_ssa fn /\ wf_function fn /\ active_inst fn i s /\
  t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = SUC s.vs_inst_idx /\
  (!v. ~MEM v i.inst_outputs ==>
      op_prov H (Var v) = op_prov G (Var v) /\
      op_taint tt (Var v) = op_taint tn (Var v)) /\
  (!v. MEM v i.inst_outputs ==> af_ghost_fact fn H tt v) /\
  fn_boundary fn (af_ghost_fact fn G tn) s ==>
  fn_boundary fn (af_ghost_fact fn H tt) t
Proof
  rw[fn_boundary_def, active_inst_def] >>
  `bb = bb'` by metis_tac[lookup_block_label,lookup_block_MEM,same_label_same_block] >>
  irule af_boundary_ghost_next >> fs[] >>
  qexistsl_tac [`G`, `tn`] >> simp[]
QED

(* af_ghost_stack with the pointer discipline asked before the n-th reading
   only, at a state before it.  The original is this one past the last
   reading. *)
Theorem af_ghost_stack_upto[local]:
  !guard vs C stk PG G tn fn inst s.
    frame_reachable_while F guard vs C stk PG G tn fn inst s ==>
    guard = (\G tn fn i s. ~decode_stop G tn fn s) /\
    ptr_run_where (gas_cut n vs) F lo C vs /\ gas_cut n vs s /\
    EVERY (\fn. wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn) C.ctx_functions ==>
    MEM fn C.ctx_functions /\ fn_boundary fn (af_ghost_fact fn G tn) s /\
    EVERY (\f. MEM f.cf_fn C.ctx_functions /\
      active_inst f.cf_fn f.cf_inst f.cf_state /\ f.cf_inst.inst_opcode = INVOKE /\
      fn_boundary f.cf_fn
        (af_ghost_fact f.cf_fn f.cf_prov (entry_taint with t_var := f.cf_tvar)) f.cf_state) stk
Proof
  `!guard vs C stk PG G tn fn inst s.
      frame_reachable_while F guard vs C stk PG G tn fn inst s ==>
      guard = (\G tn fn i s. ~decode_stop G tn fn s /\ gas_cut n vs s) ==>
      frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
        vs C stk PG G tn fn inst s` by
    (ho_match_mp_tac frame_reachable_while_ind >>
     rpt conj_tac >> rpt gen_tac >> strip_tac >> strip_tac >> fs[]
     >- (irule frame_reachable_while_entry >> simp[] >> metis_tac[])
     >- (irule (SRULE [mode_step_taint_false] (Q.SPEC `F` frame_reachable_while_next)) >>
         simp[] >> metis_tac[])
     >- (irule frame_reachable_while_block >> simp[] >> metis_tac[])
     >- (irule (SRULE [callee_entry_taint_false] (Q.SPEC `F` frame_reachable_while_call)) >>
         simp[] >> metis_tac[]) >>
     irule frame_reachable_while_ret >> simp[] >> metis_tac[]) >>
  `!guard vs C stk PG G tn fn inst s.
      frame_reachable_while F guard vs C stk PG G tn fn inst s ==>
      guard = (\G tn fn i s. ~decode_stop G tn fn s /\ gas_cut n vs s) /\
      ptr_run_where (gas_cut n vs) F lo C vs /\
      EVERY (\fn. wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn) C.ctx_functions ==>
      MEM fn C.ctx_functions /\ fn_boundary fn (af_ghost_fact fn G tn) s /\
      EVERY (\f. MEM f.cf_fn C.ctx_functions /\
        active_inst f.cf_fn f.cf_inst f.cf_state /\ f.cf_inst.inst_opcode = INVOKE /\
        fn_boundary f.cf_fn
          (af_ghost_fact f.cf_fn f.cf_prov (entry_taint with t_var := f.cf_tvar)) f.cf_state) stk`
  suffices_by
    (rpt strip_tac >>
     `frame_reachable_while F
       (\G tn fn i s. ~decode_stop G tn fn s /\ gas_cut n vs s)
       vs C stk PG G tn fn inst s` by
       (mp_tac (Q.INST [`retaint` |-> `F`, `Q` |-> `\G tn fn i s. ~decode_stop G tn fn s`,
                        `i` |-> `inst`] frame_reachable_while_cut) >> fs[]) >>
     res_tac >> fs[]) >>
  ho_match_mp_tac frame_reachable_while_strongind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> simp[EVERY_MEM] >> strip_tac >> fs[EVERY_MEM]
  >- (`!v. af_ghost_fact fn FEMPTY entry_taint v` by
        (gen_tac >> mp_tac (Q.INST [`tn` |-> `entry_taint`] af_ghost_fact_empty) >>
         simp[entry_taint_def]) >>
      drule lookup_function_MEM >> simp[fn_boundary_def,boundary_pred_def,
        dom_pred_def,prefix_pred_def])
  >- (res_tac >> simp[] >>
      `s'.vs_current_bb = s.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
      irule af_fn_boundary_ghost_next >> simp[] >>
      qexistsl_tac [`G`, `inst`, `s`, `tn`] >>
      simp[af_step_ghost_lookup] >> gen_tac >> disch_tac >>
      `taint_ok fn tn inst s` by
        (fs[ptr_run_where_def,ptr_state_ok_def] >> metis_tac[]) >>
      mp_tac (Q.INST [`i` |-> `inst`, `t` |-> `s'`] af_output_ghost) >>
      impl_tac >-
        (`MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
         simp[] >> gen_tac >> disch_tac >>
         `inst.inst_opcode <> PHI` by metis_tac[step_inst_ok_imp_not_phi] >>
         fs[active_inst_def,fn_boundary_def] >>
         `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
           metis_tac[wf_lookup_block] >>
         qpat_x_assum `!bb. _ = SOME bb ==> _` drule >> strip_tac >>
         mp_tac (BETA_RULE (Q.INST [`P` |-> `af_ghost_fact fn G tn`,
             `n` |-> `s.vs_inst_idx`, `v` |-> `u`] boundary_pred_operand)) >> simp[]) >>
      simp[])
  >- (res_tac >> simp[] >>
      `boundary_state fn
         (\v s. !vi. ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==> vi_sound vi v s) s` by
        (drule af_boundary_value_stack >> simp[EVERY_MEM]) >>
      fs[boundary_state_def] >> irule af_boundary_ghost_jump >> simp[] >>
      qexistsl_tac [`C`, `fuel`, `inst`, `s`] >> simp[])
  >- (res_tac >> simp[] >>
      `!v. af_ghost_fact fn' FEMPTY (tn with t_var := FEMPTY) v` by
        (gen_tac >> mp_tac (Q.INST [`fn` |-> `fn'`,
           `tn` |-> `tn with t_var := FEMPTY`] af_ghost_fact_empty) >> simp[]) >>
      `af_ghost_fact fn G (entry_taint with t_var := tn.t_var) = af_ghost_fact fn G tn` by
        (mp_tac (Q.INST [`tn` |-> `entry_taint with t_var := tn.t_var`,
                       `tt` |-> `tn`] af_ghost_fact_tvar) >> simp[]) >>
      pop_assum (fn th => REWRITE_TAC [th]) >>
      drule lookup_function_MEM >> simp[fn_boundary_def, boundary_pred_def,
        dom_pred_def, prefix_pred_def])
  >> res_tac >> simp[] >>
  `s'.vs_current_bb = f.cf_state.vs_current_bb` by metis_tac[return_binding_current_bb] >>
  irule af_fn_boundary_ghost_next >> simp[] >>
  qexistsl_tac [`f.cf_prov`, `f.cf_inst`, `f.cf_state`,
                `entry_taint with t_var := f.cf_tvar`] >>
  simp[op_prov_def,op_taint_def,FLOOKUP_DRESTRICT] >>
  rpt strip_tac >>
  `MEM f.cf_inst (fn_insts f.cf_fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `~MEM f.cf_inst.inst_opcode [ADD;SUB;ASSIGN]` by simp[] >>
  drule_all af_other_output_record >>
  simp[vi_base_def,op_prov_def,op_taint_def]
QED

Theorem af_ghost_stack[local]:
  !guard vs C stk PG G tn fn inst s.
    frame_reachable_while F guard vs C stk PG G tn fn inst s ==>
    guard = (\G tn fn i s. ~decode_stop G tn fn s) /\ ptr_run_ok F lo C vs /\
    EVERY (\fn. wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn) C.ctx_functions ==>
    MEM fn C.ctx_functions /\ fn_boundary fn (af_ghost_fact fn G tn) s /\
    EVERY (\f. MEM f.cf_fn C.ctx_functions /\
      active_inst f.cf_fn f.cf_inst f.cf_state /\ f.cf_inst.inst_opcode = INVOKE /\
      fn_boundary f.cf_fn
        (af_ghost_fact f.cf_fn f.cf_prov (entry_taint with t_var := f.cf_tvar)) f.cf_state) stk
Proof
  rpt strip_tac >>
  `ptr_run_where (gas_cut (SUC (LENGTH vs.vs_gas_readings)) vs) F lo C vs` by
    (fs[ptr_run_where_def,ptr_run_ok_def] >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`n` |-> `SUC (LENGTH vs.vs_gas_readings)`]
    (Q.SPECL [`guard`,`vs`,`C`,`stk`,`PG`,`G`,`tn`,`fn`,`inst`,`s`] af_ghost_stack_upto)) >>
  fs[]
QED

Theorem af_run_fact_upto:
  EVERY (\fn. wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn) C.ctx_functions /\
  ptr_run_where (gas_cut n vs) F lo C vs /\ gas_cut n vs s /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s ==>
  boundary_state fn
    (\v s. !vi. ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==>
       vi_sound vi v s /\
       op_prov G (Var v) =
         (case vi_base vi of NONE => NONE | SOME b => op_prov G b) /\
       op_taint tn (Var v) =
         (case vi_base vi of NONE => {} | SOME b => op_taint tn b)) s
Proof
  strip_tac >>
  drule af_boundary_value_stack >> simp[] >> strip_tac >>
  qpat_x_assum `frame_reachable_while _ _ _ _ _ _ _ _ _ _ _` (mp_tac o MATCH_MP af_ghost_stack_upto) >>
  simp[] >> strip_tac >>
  fs[boundary_state_def,fn_boundary_avail] >> metis_tac[]
QED

(* The value and ghost invariants meet at the SSA boundary. The ghost step
   for ADD and SUB uses taint_ok at the step's source. *)
Theorem af_run_fact:
  EVERY (\fn. wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn) C.ctx_functions /\
  ptr_run_ok F lo C vs /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s ==>
  boundary_state fn
    (\v s. !vi. ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==>
       vi_sound vi v s /\
       op_prov G (Var v) =
         (case vi_base vi of NONE => NONE | SOME b => op_prov G b) /\
       op_taint tn (Var v) =
         (case vi_base vi of NONE => {} | SOME b => op_taint tn b)) s
Proof
  mp_tac (Q.INST [`n` |-> `SUC (LENGTH vs.vs_gas_readings)`] af_run_fact_upto) >>
  simp[ptr_run_where_def,ptr_run_ok_def]
QED

Theorem af_rewrite_base[local]:
  af_rewrite_inst dfg info i = SOME x ==>
  ?out offset a b root_op l.
    i.inst_outputs = [out] /\ x.inst_outputs = [out] /\
    ALOOKUP info out = SOME (VarInfo (SOME root_op) offset) /\ a <> root_op /\
    (i.inst_opcode = ADD /\ (i.inst_operands = [a; Lit l] \/ i.inst_operands = [Lit l; a]) \/
     i.inst_opcode = SUB /\ i.inst_operands = [a; Lit l]) /\
    (x.inst_opcode = ASSIGN /\ x.inst_operands = [b] \/
     x.inst_opcode = ADD /\ ?k. x.inst_operands = [Lit k; b]) /\
    (b = root_op \/ ?u vi. b = Var u /\ ALOOKUP info u = SOME vi /\ vi_base vi = SOME root_op)
Proof
  `!op. is_lit_op op ==> ?l. op = Lit l` by (Cases >> simp[is_lit_op_def]) >>
  rw[af_rewrite_inst_def, AllCaseEqs(), LET_THM] >>
  gvs[af_extract_val_lit_def, af_extract_sub_val_lit_def, AllCaseEqs()] >>
  Cases_on `vi` >> gvs[vi_base_def, vi_offset_def] >> metis_tac[]
QED

Theorem af_input_recorded_base[local]:
  wf_ssa fn /\ MEM i (fn_insts fn) /\ i.inst_outputs = [out] /\
  ALOOKUP (af_compute_fn_var_info fn) out = SOME (VarInfo (SOME root_op) offset) /\
  a <> root_op /\
  (i.inst_opcode = ADD /\ (i.inst_operands = [a; Lit l] \/ i.inst_operands = [Lit l; a]) \/
   i.inst_opcode = SUB /\ i.inst_operands = [a; Lit l]) ==>
  ?v vi. a = Var v /\ ALOOKUP (af_compute_fn_var_info fn) v = SOME vi /\
         vi_base vi = SOME root_op
Proof
  strip_tac >>
  `?pre tail. fn_insts fn = pre ++ i::tail` by metis_tac[MEM_SPLIT] >>
  `MEM out i.inst_outputs` by simp[] >>
  drule_all af_info_at_definition >> strip_tac >>
  qabbrev_tac `info = FOLDL af_compute_info_step [] pre` >>
  `vi_base (vi_lookup info a) = SOME root_op` by
    (Cases_on `vi_lookup info a` >>
     gvs[af_compute_info_step_def, vi_lookup_def, transfer_add_def, transfer_sub_def,
         vi_base_def, AllCaseEqs()]) >>
  `?v vi. a = Var v /\ ALOOKUP info v = SOME vi /\ vi_base vi = SOME root_op` by
    (Cases_on `a` >> gvs[vi_lookup_def, vi_base_def] >>
     rename1 `Var u <> root_op` >> Cases_on `ALOOKUP info u` >> gvs[vi_base_def]) >>
  qexistsl_tac [`v`, `vi`] >> simp[af_compute_fn_var_info_def, af_compute_var_info_def] >>
  irule af_info_prefix_agrees >>
  (conj_tac
   >- (qpat_x_assum `wf_ssa fn` (mp_tac o CONJUNCT1 o REWRITE_RULE [wf_ssa_def, ssa_form_def]) >>
       qpat_assum `fn_insts fn = _` (fn th => REWRITE_TAC[th])) >>
   qpat_x_assum `ALOOKUP info v = SOME vi` mp_tac >>
   simp[Abbr `info`])
QED

Theorem af_rewrite_available_fact[local]:
  wf_ssa fn /\ wf_function fn /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  boundary_state fn Q s /\ i.inst_opcode <> PHI /\
  af_rewrite_inst dfg (af_compute_fn_var_info fn) i = SOME x /\
  (!v. MEM (Var v) x.inst_operands ==> def_available_at fn bb (SOME i) v) ==>
  !v. MEM (Var v) i.inst_operands \/ MEM (Var v) x.inst_operands ==> Q v s
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  fs[get_instruction_def, AllCaseEqs(), boundary_state_def, fn_boundary_def] >>
  `!v. MEM (Var v) (EL s.vs_inst_idx bb.bb_instructions).inst_operands \/
       MEM (Var v) x.inst_operands ==>
       def_available_at fn bb (SOME (EL s.vs_inst_idx bb.bb_instructions)) v` by
    (rpt strip_tac >> imp_res_tac EL_MEM >>
     metis_tac[wf_ssa_def, def_dominates_uses_def]) >>
  rpt strip_tac >>
  `def_available_at fn bb (SOME (EL s.vs_inst_idx bb.bb_instructions)) v` by
    metis_tac[] >>
  qpat_x_assum `!b. lookup_block _ _ = SOME b ==> boundary_pred _ b _ _` drule >> strip_tac >>
  drule_all af_available_fact >> simp[]
QED

Theorem af_rewrite_ghosts_upto[local]:
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  ptr_run_where (gas_cut n vs) F lo C vs /\ gas_cut n vs s /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn i s /\ taint_ok fn tn i s /\
  af_rewrite_inst dfg (af_compute_fn_var_info fn) i = SOME x /\
  (!bb v. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ MEM (Var v) x.inst_operands ==>
          def_available_at fn bb (SOME i) v) ==>
  ?a b l out.
    i.inst_outputs = [out] /\ x.inst_outputs = [out] /\
    (i.inst_opcode = ADD /\ (i.inst_operands = [a; Lit l] \/ i.inst_operands = [Lit l; a]) \/
     i.inst_opcode = SUB /\ i.inst_operands = [a; Lit l]) /\
    (x.inst_opcode = ASSIGN /\ x.inst_operands = [b] \/
     x.inst_opcode = ADD /\ ?k. x.inst_operands = [Lit k; b]) /\
    op_prov G a = op_prov G b /\ op_taint tn b = {}
Proof
  strip_tac >>
  `EVERY (\fn. wf_ssa fn /\ wf_function fn /\ fn_inst_wf fn) C.ctx_functions` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  drule_all af_run_fact_upto >> strip_tac >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  `MEM fn C.ctx_functions /\ active_inst fn i s` by
    metis_tac[frame_reachable_functions_member, frame_reachable_active_inst] >>
  `wf_function fn /\ wf_ssa fn` by fs[EVERY_MEM] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME i` by
    metis_tac[active_inst_lookup_distinct, wf_function_def] >>
  `!v. MEM (Var v) x.inst_operands ==> def_available_at fn bb (SOME i) v` by
    metis_tac[] >>
  `MEM i (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  drule af_rewrite_base >> strip_tac >>
  mp_tac (Q.INST [`fn` |-> `fn`, `i` |-> `i`, `out` |-> `out`, `offset` |-> `offset`,
                  `root_op` |-> `root_op`, `a` |-> `a`, `l` |-> `l`] af_input_recorded_base) >>
  (impl_tac >- simp[] >> strip_tac) >>
  `i.inst_opcode <> PHI` by fs[] >>
  qpat_assum `boundary_state fn _ s` (fn th =>
    mp_tac (BETA_RULE (INST [``Q:string -> venom_state -> bool`` |-> rand (rator (concl th))]
      (Q.INST [`fn` |-> `fn`, `bb` |-> `bb`, `s` |-> `s`,
               `i` |-> `i`, `x` |-> `x`] af_rewrite_available_fact)))) >>
  (impl_tac >- ASM_REWRITE_TAC[] >> strip_tac) >>
  `op_taint tn a = {}` by
    (qpat_assum `taint_ok fn tn i s`
      (mp_tac o Q.SPEC `a` o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >> simp[]) >>
  rename1 `a = Var v` >>
  rename1 `ALOOKUP (af_compute_fn_var_info fn) v = SOME ainfo` >>
  qpat_assum `!v. MEM (Var v) _ \/ _ ==> _` (qspec_then `v` mp_tac) >>
  (impl_tac >- simp[] >> disch_then (qspec_then `ainfo` mp_tac) >>
   impl_tac >- simp[] >>
   qpat_assum `vi_base ainfo = SOME root_op` (fn th =>
     disch_then (strip_assume_tac o REWRITE_RULE [th, optionTheory.option_case_def]))) >>
  `op_taint tn root_op = {}` by metis_tac[] >>
  `op_prov G a = op_prov G root_op` by metis_tac[] >>
  qexistsl_tac [`a`, `b`, `l`, `out`] >> fs[] >>
  rename1 `b = Var u` >>
  rename1 `ALOOKUP (af_compute_fn_var_info fn) u = SOME binfo` >>
  qpat_assum `!v. _ ==> !vi. ALOOKUP (af_compute_fn_var_info fn) v = SOME vi ==> _`
    (qspec_then `u` mp_tac) >>
  (impl_tac >- simp[] >> disch_then (qspec_then `binfo` mp_tac) >>
   impl_tac >- simp[] >>
   qpat_assum `vi_base binfo = SOME root_op` (fn th => REWRITE_TAC [th, optionTheory.option_case_def]) >>
   metis_tac[])
QED

Theorem af_rewrite_ghosts[local]:
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  ptr_run_ok F lo C vs /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn i s /\ taint_ok fn tn i s /\
  af_rewrite_inst dfg (af_compute_fn_var_info fn) i = SOME x /\
  (!bb v. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ MEM (Var v) x.inst_operands ==>
          def_available_at fn bb (SOME i) v) ==>
  ?a b l out.
    i.inst_outputs = [out] /\ x.inst_outputs = [out] /\
    (i.inst_opcode = ADD /\ (i.inst_operands = [a; Lit l] \/ i.inst_operands = [Lit l; a]) \/
     i.inst_opcode = SUB /\ i.inst_operands = [a; Lit l]) /\
    (x.inst_opcode = ASSIGN /\ x.inst_operands = [b] \/
     x.inst_opcode = ADD /\ ?k. x.inst_operands = [Lit k; b]) /\
    op_prov G a = op_prov G b /\ op_taint tn b = {}
Proof
  mp_tac (Q.INST [`n` |-> `SUC (LENGTH vs.vs_gas_readings)`] af_rewrite_ghosts_upto) >>
  simp[ptr_run_where_def,ptr_run_ok_def]
QED

(* Owed.  A fold of ADD/SUB [x; c] to ASSIGN [b] or ADD [Lit d; b] keeps
   the value, the provenance and the taint: af_run_fact at the operand and
   at the effective base, which have the same recorded base, and taint_ok,
   which keeps the operand untainted.  The guard transfer needs opaque_use_ok (in
   fn_shape_ok_at ShapeO2): without it a fold through a return-PC variable
   stops the source and not the target. *)
Theorem af_steps_ok:
  ctx_pass_stage rpolicy (CFP_Simple VP_AffineFolding) view C C' /\
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  dead_wf D /\ o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  src_inv_of F o2_ptr_ok D C vs /\
  fixed_region_reserved lo C /\ ptr_discipline_of F o2_ptr_ok lo C vs ==>
  ip_steps_ok F (\G tn fn i s. ~decode_stop G tn fn s) vs C C'
Proof
  strip_tac >> simp[ip_steps_ok_def] >> rpt gen_tac >> strip_tac >>
  conj_tac >-
    (drule_all (GEN_ALL af_guard_pulls_back) >> strip_tac >>
     drule_all af_stage_same_layout >> strip_tac >>
     `EVERY wf_function C.ctx_functions` by
       (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
     metis_tac[ip_guard_of_stop_transfer]) >>
  strip_tac >> drule_all af_active >> strip_tac >>
  `wf_ssa fn` by
    (fs[EVERY_MEM] >> metis_tac[frame_reachable_while_unrestricted,
                              frame_reachable_functions_member]) >>
  Cases_on `i' = i`
  >- (qpat_x_assum `i' = af_transform_inst _ _ i` (K ALL_TAC) >>
      Cases_on `i.inst_opcode = INVOKE` >> gvs[step_inst_non_invoke, SUBSET_REFL]) >>
  `af_rewrite_inst (dfg_build_function cur) (af_compute_fn_var_info fn) i = SOME i'` by
    (qpat_x_assum `i' = af_transform_inst _ _ i` mp_tac >>
     simp[af_transform_inst_def] >> rpt IF_CASES_TAC >> fs[] >>
     Cases_on `af_rewrite_inst (dfg_build_function cur) (af_compute_fn_var_info fn) i` >> fs[]) >>
  qpat_x_assum `i' = af_transform_inst _ _ i` (K ALL_TAC) >>
  `i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE` by
    (drule_then strip_assume_tac af_rewrite_inst_cases >> fs[]) >>
  `!fuel ctx. step_inst fuel ctx i' s = step_inst fuel ctx i s` by
    (rpt gen_tac >> match_mp_tac (Q.INST [`C` |-> `C`, `G` |-> `G`,
      `PG` |-> `PG`, `Q` |-> `\G tn fn i s. ~decode_stop G tn fn s`,
      `dfg` |-> `dfg_build_function cur`, `fn` |-> `fn`, `stk` |-> `stk`,
      `tn` |-> `tn`, `vs` |-> `vs`] af_step_at_reached) >>
     fs[ETA_THM]) >>
  `ptr_run_ok F lo C vs` by metis_tac[ptr_discipline_of_run_ok] >>
  `taint_ok fn tn i s` by metis_tac[ptr_run_ok_def, ptr_state_ok_def] >>
  `!bb v. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
          MEM (Var v) i'.inst_operands ==> def_available_at fn bb (SOME i) v` by fs[] >>
  drule_all af_rewrite_ghosts >> strip_tac >>
  `!fuel h. step_inst fuel C i s <> Halt h` by
    (rpt strip_tac >> drule opcodeClassTheory.step_inst_halt_opcodes >>
     strip_tac >> gvs[]) >>
  gvs[step_inst_non_invoke, step_prov_def, out_prov_def, first_prov_def, op_prov_def,
      step_taint_def, out_taint_def, mem_taint_def, store_taint_def, imm_taint_def,
      step_writes_def, written_taint_def, source_memory_write_ranges_def, range_bytes_def,
      adopt_reset_def, eval_operand_def] >>
  Cases_on `eval_operand a s` >> Cases_on `eval_operand b s` >> simp[]
QED

Theorem af_steps_ok_cut:
  ctx_pass_stage rpolicy (CFP_Simple VP_AffineFolding) view C C' /\
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  dead_wf D /\ o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  o2_safe_cut D lo n C vs ==>
  ip_steps_ok F (\G tn fn i s. ~decode_stop G tn fn s /\ gas_cut n vs s) vs C C'
Proof
  cheat
QED

Theorem af_pullback:
  ctx_pass_stage rpolicy (CFP_Simple VP_AffineFolding) view C C' /\
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  dead_wf D /\ o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  src_inv_of F o2_ptr_ok D C vs /\
  fixed_region_reserved lo C /\ ptr_discipline_of F o2_ptr_ok lo C vs /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    vs C' stk' PG' G' tn' fn' inst' t ==>
  pullback_at F (\G tn fn i s. ~decode_stop G tn fn s) vs C (ip_pair C')
    stk' PG' G' tn' fn' inst' t
Proof
  strip_tac >> irule ip_pullback >>
  `ctx_same_layout C C'` by (irule af_stage_same_layout >> metis_tac[]) >>
  `ip_steps_ok F (\G tn fn i s. ~decode_stop G tn fn s) vs C C'`
    by (irule af_steps_ok >> metis_tac[]) >>
  simp[]
QED

Theorem af_non_affine_inst[local]:
  i.inst_opcode <> ADD /\ i.inst_opcode <> SUB ==>
  af_transform_inst dfg info i = i
Proof
  simp[af_transform_inst_def, Once af_rewrite_inst_def]
QED

Theorem af_step_back_assign[local]:
  step_back_assign i op = SOME p ==>
  step_back_assign (af_transform_inst dfg info i) op = SOME p
Proof
  Cases_on `op` >> simp[step_back_assign_def, af_transform_inst_outputs] >>
  rw[] >> gvs[AllCaseEqs(), af_non_affine_inst]
QED

Theorem af_same_after_assigns_slots[local]:
  !xs ys op1 op2. LIST_REL (\i i1. ?dfg info. i1 = af_transform_inst dfg info i) xs ys /\
    same_after_assigns xs op1 op2 ==> same_after_assigns ys op1 op2
Proof
  `!xs ys. LIST_REL (\i i1. ?dfg info. i1 = af_transform_inst dfg info i) xs ys ==>
    !op1 op2. same_after_assigns xs op1 op2 ==> same_after_assigns ys op1 op2`
    suffices_by metis_tac[] >>
  ho_match_mp_tac LIST_REL_ind >> simp[same_after_assigns_def] >>
  rpt strip_tac >> gvs[] >>
  Cases_on `op1 = op2` >> fs[] >>
  Cases_on `step_back_assign i op1` >> Cases_on `step_back_assign i op2` >>
  gvs[] >> imp_res_tac af_step_back_assign >> fs[]
QED

Theorem af_revert_forward_pair[local]:
  LIST_REL (\i i1. ?dfg info. i1 = af_transform_inst dfg info i)
    bb.bb_instructions bb1.bb_instructions /\
  revert_forward_pair bb i j ==>
  revert_forward_pair bb1 i j
Proof
  strip_tac >>
  drule_then strip_assume_tac lowerDloadConfiguredOriginsTheory.revert_forward_pair_split >>
  qpat_x_assum `LIST_REL _ bb.bb_instructions _` mp_tac >>
  asm_rewrite_tac[] >> simp[LIST_REL_SPLIT1, LIST_REL_CONS1] >> strip_tac >>
  rename1 `LIST_REL _ pre pre'` >>
  rename1 `LIST_REL _ mid mid'` >>
  rename1 `LIST_REL _ post post'` >>
  `mid' = mid` by
    (fs[LIST_REL_EL_EQN, EVERY_EL] >> simp[LIST_EQ_REWRITE] >>
     rpt strip_tac >>
     qpat_assum `!n. n < LENGTH mid ==> ?dfg info. _` (qspec_then `x` mp_tac) >>
     impl_tac >- decide_tac >> strip_tac >>
     `(EL x mid).inst_opcode = ASSIGN` by metis_tac[] >>
     simp[af_non_affine_inst]) >>
  `af_transform_inst dfg info a = a /\ af_transform_inst dfg' info' b = b` by
    (conj_tac >> irule af_non_affine_inst >> simp[]) >>
  `LENGTH pre' = LENGTH pre /\ LIST_REL
    (\i i1. ?dfg info. i1 = af_transform_inst dfg info i) (REVERSE pre) (REVERSE pre')` by
    (simp[LIST_REL_REVERSE] >> metis_tac[LIST_REL_EL_EQN]) >>
  mp_tac (Q.INST [`pre` |-> `pre'`, `post` |-> `post'`, `bb` |-> `bb1`]
    lowerDloadConfiguredOriginsTheory.revert_forward_pair_segment) >>
  simp[] >> metis_tac[af_same_after_assigns_slots]
QED

Theorem af_in_revert_forward[local]:
  in_revert_forward fn s ==> in_revert_forward (af_transform_function fn) s
Proof
  simp[in_revert_forward_def] >> rpt strip_tac >>
  mp_tac (Q.SPECL [`fn.fn_blocks`, `(af_transform_function fn).fn_blocks`,
    `\bb bb'. bb'.bb_label = bb.bb_label /\
       LIST_REL (af_inst_image fn) bb.bb_instructions bb'.bb_instructions`,
    `s.vs_current_bb`] branchOptCheckProofsTheory.lookup_block_LIST_REL) >>
  simp[af_transform_blocks] >> strip_tac >>
  rename1 `lookup_block _ (af_transform_function fn).fn_blocks = SOME bb'` >>
  `LIST_REL (\i i1. ?dfg info. i1 = af_transform_inst dfg info i)
    bb.bb_instructions bb'.bb_instructions` by (fs[LIST_REL_EL_EQN] >> metis_tac[]) >>
  qexists_tac `bb'` >> simp[] >>
  fs[revert_forward_at_def] >> metis_tac[af_revert_forward_pair]
QED

(* The pointer clause of af_cut_pair's first conjunct, at one source state
   before the cut. *)
Theorem af_ptr_state_ok_pair_upto:
  ctx_pass_stage rpolicy (CFP_Simple VP_AffineFolding) view C C' /\
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  dead_wf D /\ o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  o2_safe_cut D lo n C vs /\ gas_cut n vs s /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  active_inst fn' inst' s /\
  ptr_state_ok lo G tn fn inst s ==>
  ptr_state_ok lo G tn fn' inst' s
Proof
  strip_tac >> drule_all af_active >> strip_tac >>
  `wf_ssa fn` by
    (fs[EVERY_MEM] >> metis_tac[frame_reachable_while_unrestricted,
                              frame_reachable_functions_member]) >>
  Cases_on `inst' = inst`
  >- (qpat_x_assum `inst' = af_transform_inst _ _ inst` (K ALL_TAC) >>
      gvs[ptr_state_ok_def, taint_ok_def, access_ok_def] >>
      metis_tac[af_in_revert_forward]) >>
  `af_rewrite_inst (dfg_build_function cur) (af_compute_fn_var_info fn) inst = SOME inst'` by
    (qpat_x_assum `inst' = af_transform_inst _ _ inst` mp_tac >>
     simp[af_transform_inst_def] >> rpt IF_CASES_TAC >> fs[] >>
     Cases_on `af_rewrite_inst (dfg_build_function cur) (af_compute_fn_var_info fn) inst` >> fs[]) >>
  qpat_x_assum `inst' = af_transform_inst _ _ inst` (K ALL_TAC) >>
  `inst.inst_opcode <> PHI` by (drule_then strip_assume_tac af_rewrite_inst_cases >> fs[]) >>
  `ptr_run_where (gas_cut n vs) F lo C vs` by fs[o2_safe_cut_def] >>
  `taint_ok fn tn inst s` by fs[ptr_state_ok_def] >>
  `!bb v. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
          MEM (Var v) inst'.inst_operands ==> def_available_at fn bb (SOME inst) v` by fs[] >>
  drule_all af_rewrite_ghosts_upto >> strip_tac >>
  gvs[ptr_state_ok_def, taint_ok_def, access_ok_def, source_memory_read_ranges_def,
      source_memory_write_ranges_def, op_taint_def] >>
  gen_tac >> Cases_on `op = Lit k` >> Cases_on `op = b` >> gvs[]
QED

(* Owed.  The rewritten instruction is an ASSIGN, whose access and taint
   clauses always hold, or an ADD of a literal and the chain's base, which
   is untainted by af_run_fact, as in af_steps_ok; every other instruction is unchanged. *)
Theorem af_ptr_state_ok_pair:
  ctx_pass_stage rpolicy (CFP_Simple VP_AffineFolding) view C C' /\
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  dead_wf D /\ o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  src_inv_of F o2_ptr_ok D C vs /\
  fixed_region_reserved lo C /\ ptr_discipline_of F o2_ptr_ok lo C vs /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  active_inst fn' inst' s /\
  ptr_state_ok lo G tn fn inst s ==>
  ptr_state_ok lo G tn fn' inst' s
Proof
  strip_tac >>
  `o2_safe_cut D lo (SUC (LENGTH vs.vs_gas_readings)) C vs` by
    (fs[o2_safe_cut_def,src_inv_of_def,ptr_run_where_def,
        taintAgreeReadWindowTheory.ptr_discipline_of_def,mem_inv_raw_reachable] >>
     metis_tac[taint_within_upto_whole]) >>
  metis_tac[af_ptr_state_ok_pair_upto,gas_cut_whole]
QED

(* The run carry at 4 and 15, from af_pullback, the guard clause of
   af_steps_ok (a stopped source stops the target) and
   af_ptr_state_ok_pair; the allocation clauses hold of the same state. *)
(* The rewrite emits only ASSIGN or ADD. *)
Theorem af_no_new_dalloca:
  ctx_pass_stage rpolicy (CFP_Simple VP_AffineFolding) view C C' ==>
  (ctx_has_dalloca C' ==> ctx_has_dalloca C)
Proof
  strip_tac >> drule_then strip_assume_tac af_context_functions >>
  simp[ctx_has_dalloca_def, EXISTS_MEM, MEM_MAP] >>
  rpt strip_tac >> gvs[] >>
  qspec_then `y` assume_tac af_transform_fn_insts >>
  drule_all_then (strip_assume_tac o BETA_RULE) LIST_REL_MEM_IMP_R >>
  metis_tac[af_inst_class]
QED

Theorem af_ptr_run_carry:
  ctx_pass_stage rpolicy (CFP_Simple VP_AffineFolding) view C C' /\
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  dead_wf D /\ o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  src_inv_of F o2_ptr_ok D C vs /\
  fixed_region_reserved lo C /\ ptr_discipline_of F o2_ptr_ok lo C vs ==>
  ptr_run_ok F lo C' vs
Proof
  strip_tac >> irule ip_ptr_run_carry >> qexists_tac `C` >>
  `ptr_run_ok F lo C vs` by metis_tac[ptr_discipline_of_run_ok] >>
  drule af_no_new_dalloca >> drule_all af_steps_ok >>
  rpt strip_tac >> simp[] >> rpt conj_tac >> rpt strip_tac
  >~ [`ptr_state_ok _ _ _ fn' _ _`]
  >- (irule af_ptr_state_ok_pair >> metis_tac[])
  >~ [`pullback_at`]
  >- (irule af_pullback >> metis_tac[])
QED

(* ADMITTED BY NAME.  The exemption hypothesis of ip_mem_carry at AffineFolding,
   as ae_mem_exempt_kept at AssignElimination,
   each visit kind on its own. *)
Theorem af_mem_exempt_kept:
  ctx_pass_stage rpolicy (CFP_Simple VP_AffineFolding) view C C' /\
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  dead_wf D /\ o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  src_inv_of F o2_ptr_ok D C vs /\
  fixed_region_reserved lo C /\ ptr_discipline_of F o2_ptr_ok lo C vs /\
  frame_reachable F vs C stk PG G tn fn inst s /\
  ip_pair C' stk PG G tn fn inst s stk' PG' G' tn' fn' inst' t ==>
  (in_revert_forward fn s ==> in_revert_forward fn' t) /\
  (decode_read_at fn inst s ==> decode_read_at fn' inst' t)
Proof
  cheat
QED

(* ===== SCCP (6, 12, 20) ===== *)

Overload sccp_rewrite[local] = ``\fn bb idx inst.
  if (df_at sccp_bottom (sccp_df_analyze fn) bb.bb_label idx).sl_executable
  then sccp_inst (df_at sccp_bottom (sccp_df_analyze fn) bb.bb_label idx).sl_vals inst
  else inst``

Theorem sccp_stage_functions[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_SCCP) view C C' ==>
  C'.ctx_entry = C.ctx_entry /\
  LIST_REL (\fn fn'. sccp_function fn = SOME fn') C.ctx_functions C'.ctx_functions
Proof
  simp[ctx_pass_stage_def, LIST_REL_EL_EQN] >> rpt strip_tac >>
  qpat_x_assum `!n. _` (qspec_then `n` mp_tac) >>
  simp[fn_pass_step_def, execute_configured_fn_pass_def] >>
  Cases_on `sccp_function (EL n C.ctx_functions)` >> simp[fn_pass_output_def] >>
  metis_tac[]
QED

Theorem sccp_function_same_layout[local]:
  fn_inst_wf fn /\ sccp_function fn = SOME fn' ==> same_layout fn fn'
Proof
  strip_tac >>
  `fn' = fn with fn_blocks := fn'.fn_blocks` by
    (gvs[sccp_function_def, AllCaseEqs(), analysis_function_transform_def,
         function_map_transform_def]) >>
  drule sccp_block_image >>
  simp[Once same_layout_def, LIST_REL_EL_EQN, EL_MAP, EL_MAPi] >>
  rpt strip_tac >>
  `MEM (EL n' (EL n fn.fn_blocks).bb_instructions) (fn_insts fn)` by
    metis_tac[MEM_fn_insts, EL_MEM] >>
  drule_all sccp_rewrite_form >>
  disch_then (qspecl_then [`n'`, `EL n fn.fn_blocks`] strip_assume_tac) >>
  gvs[inst_same_class_def, mk_nop_inst_def, is_terminator_def]
QED

(* Owed, syntax only: sccp_function keeps PHIs, outputs and the
   terminator class, and puts the NOP where the ASSERT was; the NOP has
   no outputs, as the well-formed ASSERT had none.  Used at 6, 12 and 20
   only, before FmpLowering (38); this run half does not reach 41. *)
Theorem sccp_stage_same_layout:
  ctx_pass_stage rpolicy (CFP_Simple VP_SCCP) view C C' /\
  o1_ctx_shape_at ShapeO2 C ==>
  ctx_same_layout C C'
Proof
  strip_tac >> drule_then strip_assume_tac sccp_stage_functions >>
  fs[ctx_same_layout_def, LIST_REL_EL_EQN, o1_ctx_shape_at_def, EVERY_MEM,
     o1_fn_shape_at_def] >>
  metis_tac[sccp_function_same_layout, EL_MEM]
QED

Theorem sccp_active_inst_rewrite:
  ctx_pass_stage rpolicy (CFP_Simple VP_SCCP) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  active_inst fn i s /\ active_inst fn' i' s ==>
  i' = (if (df_at sccp_bottom (sccp_df_analyze fn)
                s.vs_current_bb s.vs_inst_idx).sl_executable then
          sccp_inst (df_at sccp_bottom (sccp_df_analyze fn)
                      s.vs_current_bb s.vs_inst_idx).sl_vals i
        else i) /\
  ?bb. MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
       s.vs_inst_idx < LENGTH bb.bb_instructions /\
       EL s.vs_inst_idx bb.bb_instructions = i

Proof
  strip_tac >>
  drule_then strip_assume_tac sccp_stage_functions >>
  `sccp_function fn = SOME fn'` by
    (drule o1PassLiftTheory.list_rel_lookup_function >>
     impl_tac >- metis_tac[sccp_function_fn_name] >>
     disch_then (qspec_then `fn.fn_name` mp_tac) >> simp[]) >>
  `MEM fn C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `fn_inst_wf fn /\ ALL_DISTINCT (fn_labels fn)` by
    (fs[o1_ctx_shape_at_def, EVERY_MEM] >>
     first_x_assum drule >> simp[o1_fn_shape_at_def, wf_function_def]) >>
  `?bb. MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
        s.vs_inst_idx < LENGTH bb.bb_instructions /\
        i' = sccp_rewrite fn bb s.vs_inst_idx (EL s.vs_inst_idx bb.bb_instructions)` by
    (drule_then assume_tac sccp_block_image >>
     qpat_x_assum `active_inst fn' i' s` mp_tac >>
     simp[active_inst_def, MEM_MAP, PULL_EXISTS] >>
     rpt strip_tac >> gvs[EL_MAPi] >> metis_tac[]) >>
  `active_inst fn (EL s.vs_inst_idx bb.bb_instructions) s` by
    (simp[active_inst_def] >> metis_tac[]) >>
  `EL s.vs_inst_idx bb.bb_instructions = i` by
    metis_tac[active_inst_lookup_distinct, optionTheory.SOME_11] >>
  fs[LET_THM] >> metis_tac[]
QED

Theorem sccp_active_inst_operands:
  ctx_pass_stage rpolicy (CFP_Simple VP_SCCP) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  active_inst fn i s /\ active_inst fn' i' s ==>
  i' = i \/
  ((i'.inst_opcode = JMP /\ ?l. i'.inst_operands = [Label l]) \/
   (i'.inst_opcode = NOP /\ i'.inst_operands = [])) \/
  (i.inst_opcode <> PHI /\
   i' = i with inst_operands := MAP (const_subst_op
      (df_at sccp_bottom (sccp_df_analyze fn) s.vs_current_bb s.vs_inst_idx).sl_vals)
      i.inst_operands)
Proof
  strip_tac >> drule_all sccp_active_inst_rewrite >> strip_tac >>
  `fn_inst_wf fn` by
    (fs[o1_ctx_shape_at_def, EVERY_MEM] >>
     metis_tac[o1_fn_shape_at_def, lookup_function_MEM]) >>
  `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts, EL_MEM] >>
  drule_all sccp_rewrite_form >>
  disch_then (qspecl_then [`s.vs_inst_idx`, `bb`] strip_assume_tac) >>
  Cases_on `i.inst_opcode = PHI` >> gvs[LET_THM, mk_nop_inst_def]
QED

Theorem sccp_active_inst_origin:
  ctx_pass_stage rpolicy (CFP_Simple VP_SCCP) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\
  lookup_function fn.fn_name C.ctx_functions = SOME fn /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  active_inst fn i s /\ active_inst fn' i' s ==>
  i' = i \/ MEM i'.inst_opcode [JMP; NOP] \/
  (i.inst_opcode <> PHI /\
   i' = i with inst_operands := MAP (const_subst_op
      (df_at sccp_bottom (sccp_df_analyze fn) s.vs_current_bb s.vs_inst_idx).sl_vals)
      i.inst_operands)
Proof
  strip_tac >> drule_all sccp_active_inst_operands >> simp[] >> metis_tac[]
QED

(* Owed.  As af_guard_pulls_back. *)
Theorem sccp_guard_pulls_back:
  ctx_pass_stage rpolicy (CFP_Simple VP_SCCP) view C C' /\
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  dead_wf D /\ o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  src_inv_of F o2_ptr_ok D C vs /\
  fixed_region_reserved lo C /\ ptr_discipline_of F o2_ptr_ok lo C vs ==>
  stop_transfer_prefix (\G tn fn i s. ~decode_stop G tn fn s)
    vs C inst_same_class (\fn i. F) (ip_pair C')
Proof
  cheat
QED

Theorem sccp_rewrite_dalloca[local]:
  (sccp_rewrite fn bb idx inst).inst_opcode = DALLOCA ==>
  inst.inst_opcode = DALLOCA
Proof
  IF_CASES_TAC >> simp[sccp_inst_def] >>
  rpt IF_CASES_TAC >> simp[] >>
  rpt CASE_TAC >> simp[mk_nop_inst_def]
QED

(* Owed, syntax only: sccp_inst substitutes literal operands, turns a
   JNZ with a literal condition into JMP and a nonzero-literal ASSERT or
   ASSERT_UNREACHABLE into NOP; it never makes a DALLOCA. *)
Theorem sccp_no_new_dalloca:
  ctx_pass_stage rpolicy (CFP_Simple VP_SCCP) view C C' ==>
  (ctx_has_dalloca C' ==> ctx_has_dalloca C)
Proof
  strip_tac >> drule_then strip_assume_tac sccp_stage_functions >>
  simp[ctx_has_dalloca_def, EXISTS_MEM] >> CCONTR_TAC >> gvs[] >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >> fs[] >>
  drule sccp_block_image >> strip_tac >>
  gvs[fn_insts_def, fn_insts_blocks_flat, MEM_FLAT, MEM_MAP, MEM_MAPi] >>
  metis_tac[sccp_rewrite_dalloca, EL_MEM]
QED

(* ADMITTED BY NAME.  The exemption hypothesis of ip_mem_carry at SCCP,
   as ae_mem_exempt_kept at AssignElimination,
   each visit kind on its own. *)
Theorem sccp_mem_exempt_kept:
  ctx_pass_stage rpolicy (CFP_Simple VP_SCCP) view C C' /\
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  dead_wf D /\ o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  src_inv_of F o2_ptr_ok D C vs /\
  fixed_region_reserved lo C /\ ptr_discipline_of F o2_ptr_ok lo C vs /\
  frame_reachable F vs C stk PG G tn fn inst s /\
  ip_pair C' stk PG G tn fn inst s stk' PG' G' tn' fn' inst' t ==>
  (in_revert_forward fn s ==> in_revert_forward fn' t) /\
  (decode_read_at fn inst s ==> decode_read_at fn' inst' t)
Proof
  cheat
QED
