(*
 * Scratch only (O2 pointer-discipline carry, run-half statements; not for
 * landing).
 *
 * The in-place boundary, for the passes that rewrite instructions where
 * they stand: AffineFolding (O2 positions 4 and 15) and SCCP (6, 12, 20).
 * Both are a MAP over blocks and instructions (af_transform_function;
 * sccp_function through analysis_function_transform with one instruction
 * per instruction), so labels, block lengths and positions are kept, PHIs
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
  unitMemInv lowerDloadDefs contextCodegenRel
  indexedLists passTransform venomPassDispatcher sccpWeakSsa
  frameRawProjection contextRawReachable decodeStopReach dftGasToListReachBoundary
  o1ContractSimplifyCfgSrcFrame o2RunAssignElimCarry contextActiveInstProps
  unitTransformDefs codegenRel dretDesugarDefs
  passSharedDefs venomFnInstsProofs o1PassLift[qualified] sccpCorrectnessProofs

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

(* The per-pass obligation, at reached source states and the target
   instruction at the same position.  The guard clause runs from target to
   source: the pull-back steps the source only where the target stepped. *)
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
          !fuel s'. step_inst fuel C inst s = OK s' ==>
                    step_prov PG G inst' s' = step_prov PG G inst s' /\
                    mode_step_taint retaint inst' s s' tn =
                      mode_step_taint retaint inst s s' tn) /\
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

Theorem ip_active[local]:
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
  strip_tac >> CCONTR_TAC >> fs[] >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  `EVERY (\f. lookup_function f.cf_fn.fn_name C.ctx_functions = SOME f.cf_fn) stk` by
    (drule_all frame_reachable_saved_raw >> simp[EVERY_MEM] >>
     metis_tac[contextRawReachableTheory.raw_reachable_lookup]) >>
  drule_all_then strip_assume_tac ip_saved_stack >>
  drule_all (GEN_ALL frameRawProjectionTheory.frame_reachable_raw) >>
  strip_tac >> drule_then assume_tac raw_reachable_lookup >>
  `same_layout fn fn'` by (drule_all ip_lookup_function >> strip_tac >> gvs[]) >>
  drule_all ip_active >> strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by
    metis_tac[frame_reachable_functions_member, EVERY_MEM, wf_function_def] >>
  `active_inst fn inst s` by metis_tac[o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME inst /\
        get_instruction bb s.vs_inst_idx = SOME i` by
    metis_tac[active_inst_lookup_distinct, optionTheory.SOME_11] >>
  fs[get_instruction_def, AllCaseEqs()] >>
  fs[stop_transfer_prefix_def] >>
  qpat_x_assum `~decode_stop G tn fn' s` mp_tac >> simp[] >>
  first_x_assum irule >> simp[ip_pair_def] >>
  qexistsl_tac [`PG`,`bb`,`fn`,`inst`,`inst'`,`s.vs_inst_idx`,`stk`,`stk'`] >>
  simp[]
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

Theorem ip_entry_layout[local]:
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
Theorem ip_pullback:
  ctx_same_layout C C' /\ ip_steps_ok retaint Q vs C C' /\
  frame_reachable_while retaint Q vs C' stk' PG' G' tn' fn' inst' t ==>
  pullback_at retaint Q vs C (ip_pair C') stk' PG' G' tn' fn' inst' t
Proof
  strip_tac >>
  qabbrev_tac `B = \stk (PG:(num # num) option list)
    (G:string |-> (num # num)) (tn:taint) fn i s stk' PG' G' tn' fn' j t.
    ip_pair C' stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
    active_inst fn i s /\ inst_same_class i j` >>
  `pullback_cases retaint Q vs C' (pullback_at retaint Q vs C B)` suffices_by
    (strip_tac >> drule_all frame_pullback_from_cases >>
     simp[pullback_at_def, Abbr `B`] >> metis_tac[]) >>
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

Theorem af_context_functions[local]:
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

(* af_transform_function is a MAP of
   af_transform_inst, which keeps outputs, leaves PHI, ASSIGN and PARAM
   alone and turns ADD or SUB into ASSIGN or ADD. *)
Theorem af_stage_same_layout:
  ctx_pass_stage rpolicy (CFP_Simple VP_AffineFolding) view C C' ==>
  ctx_same_layout C C'
Proof
  strip_tac >> drule_then strip_assume_tac af_context_functions >>
  simp[ctx_same_layout_def, LIST_REL_EL_EQN, EL_MAP, same_layout_def,
       af_transform_function_def, af_transform_block_def, af_inst_class]
QED

(* Owed.  The landed stop_transfer_prefix at the in-place pair with nothing
   deleted.  ip_guard_of_stop_transfer reads the guard clause of af_steps_ok
   off it. *)
Theorem af_guard_pulls_back:
  ctx_pass_stage rpolicy (CFP_Simple VP_AffineFolding) view C C' /\
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  dead_wf D /\ o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  src_inv_of F o2_ptr_ok D C vs /\
  fixed_region_reserved lo C /\ ptr_discipline_of F o2_ptr_ok lo C vs ==>
  stop_transfer_prefix (\G tn fn i s. ~decode_stop G tn fn s)
    vs C inst_same_class (\fn i. F) (ip_pair C')
Proof
  cheat
QED

(* Owed.  A fold of ADD/SUB [x; c] to ASSIGN [b] or ADD [Lit d; b] keeps
   the value (wf_ssa, wf_function, fn_inst_wf) and the provenance
   (first_prov through the chain).  The taint is equal because taint_ok,
   which the row's run half gives at every guarded source state, keeps the
   chain's base untainted.  The guard transfer needs opaque_use_ok (in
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

(* Owed.  The rewritten instruction is an ASSIGN, whose access and taint
   clauses always hold, or an ADD of a literal and the chain's base, which
   is untainted as in af_steps_ok; every other instruction is unchanged. *)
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
  cheat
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
  rpt strip_tac >> gvs[affine_fn_insts, MEM_MAP] >> metis_tac[af_inst_class]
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
   as ae_mem_exempt_kept at AssignElimination. *)
Theorem af_mem_exempt_kept:
  ctx_pass_stage rpolicy (CFP_Simple VP_AffineFolding) view C C' /\
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  dead_wf D /\ o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  src_inv_of F o2_ptr_ok D C vs /\
  fixed_region_reserved lo C /\ ptr_discipline_of F o2_ptr_ok lo C vs /\
  frame_reachable F vs C stk PG G tn fn inst s /\
  ip_pair C' stk PG G tn fn inst s stk' PG' G' tn' fn' inst' t ==>
  (mem_check_exempt fn inst s ==> mem_check_exempt fn' inst' t)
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
  `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts, EL_MEM] >>
  drule_all sccp_rewrite_form >>
  disch_then (qspecl_then [`s.vs_inst_idx`, `bb`] strip_assume_tac) >>
  Cases_on `i.inst_opcode = PHI` >> gvs[mk_nop_inst_def]
QED

(* Owed (design item 6).  A tainted operand of a reached instruction is
   not an SCCP constant there.  By induction over the run: SCCP folds only
   when every operand is a constant, loads and other unfoldable outputs
   are not constants, and out_taint is empty on every foldable opcode
   except MUL and the shifts, whose operands are then constants and so
   untainted.  A PHI's constant is the meet over executable edges, and the
   edge the run took is executable. *)
Theorem sccp_tainted_not_constant:
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  MEM (Var v) inst.inst_operands /\ op_taint tn (Var v) <> {} ==>
  !c. const_lookup
        (df_at sccp_bottom (sccp_df_analyze fn)
           s.vs_current_bb s.vs_inst_idx).sl_vals v <> CL_Const c
Proof
  cheat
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

(* Owed.  Equal steps by const_sound; equal provenance by F (no observed
   pointer becomes a constant; proved on the T-B trial branch); equal
   taint by sccp_tainted_not_constant (an ASSIGN or a store's value that
   becomes a literal was untainted).  JNZ -> JMP takes the edge the
   constant picks; a NOP steps as the ASSERT it replaced, which passes.
   OPEN: the guard clause, sccp_guard_pulls_back through
   ip_guard_of_stop_transfer.  A NOP is not a
   decode-window opcode, so a source decode window holding an ASSERT whose
   condition SCCP folds to a nonzero constant is no window in the target. *)
Theorem sccp_steps_ok:
  ctx_pass_stage rpolicy (CFP_Simple VP_SCCP) view C C' /\
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  dead_wf D /\ o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  src_inv_of F o2_ptr_ok D C vs /\
  fixed_region_reserved lo C /\ ptr_discipline_of F o2_ptr_ok lo C vs ==>
  ip_steps_ok F (\G tn fn i s. ~decode_stop G tn fn s) vs C C'
Proof
  cheat
QED

Theorem sccp_pullback:
  ctx_pass_stage rpolicy (CFP_Simple VP_SCCP) view C C' /\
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
  `ctx_same_layout C C'` by (irule sccp_stage_same_layout >> metis_tac[]) >>
  `ip_steps_ok F (\G tn fn i s. ~decode_stop G tn fn s) vs C C'`
    by (irule sccp_steps_ok >> metis_tac[]) >>
  simp[]
QED

(* Owed.  A literal operand has no provenance and no taint; by F no
   pointer operand of a memory access or of a pointer LT/GT becomes one,
   so access_ok reads the same sites; taint_ok only loses tainted
   operands. *)
Theorem sccp_ptr_state_ok_pair:
  ctx_pass_stage rpolicy (CFP_Simple VP_SCCP) view C C' /\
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

(* The run carry at 6, 12 and 20, as at 4 and 15. *)
Theorem sccp_ptr_run_carry:
  ctx_pass_stage rpolicy (CFP_Simple VP_SCCP) view C C' /\
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  dead_wf D /\ o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  src_inv_of F o2_ptr_ok D C vs /\
  fixed_region_reserved lo C /\ ptr_discipline_of F o2_ptr_ok lo C vs ==>
  ptr_run_ok F lo C' vs
Proof
  strip_tac >> irule ip_ptr_run_carry >> qexists_tac `C` >>
  `ptr_run_ok F lo C vs` by metis_tac[ptr_discipline_of_run_ok] >>
  drule sccp_no_new_dalloca >> drule_all sccp_steps_ok >>
  rpt strip_tac >> simp[] >> rpt conj_tac >> rpt strip_tac
  >~ [`ptr_state_ok _ _ _ fn' _ _`]
  >- (irule sccp_ptr_state_ok_pair >> metis_tac[])
  >~ [`pullback_at`]
  >- (irule sccp_pullback >> metis_tac[])
QED

(* ADMITTED BY NAME.  The exemption hypothesis of ip_mem_carry at SCCP,
   as ae_mem_exempt_kept at AssignElimination. *)
Theorem sccp_mem_exempt_kept:
  ctx_pass_stage rpolicy (CFP_Simple VP_SCCP) view C C' /\
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  dead_wf D /\ o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  src_inv_of F o2_ptr_ok D C vs /\
  fixed_region_reserved lo C /\ ptr_discipline_of F o2_ptr_ok lo C vs /\
  frame_reachable F vs C stk PG G tn fn inst s /\
  ip_pair C' stk PG G tn fn inst s stk' PG' G' tn' fn' inst' t ==>
  (mem_check_exempt fn inst s ==> mem_check_exempt fn' inst' t)
Proof
  cheat
QED
