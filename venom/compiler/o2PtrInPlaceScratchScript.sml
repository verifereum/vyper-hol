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
  taintAgreeReadWindow o2PtrRunDriver o2PtrRow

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
  cheat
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

(* Owed, syntax only: af_transform_function is a MAP of
   af_transform_inst, which keeps outputs, leaves PHI, ASSIGN and PARAM
   alone and turns ADD or SUB into ASSIGN or ADD. *)
Theorem af_stage_same_layout:
  ctx_pass_stage rpolicy (CFP_Simple VP_AffineFolding) view C C' ==>
  ctx_same_layout C C'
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
(* Owed, syntax only: af_transform_inst yields ASSIGN or ADD. *)
Theorem af_no_new_dalloca:
  ctx_pass_stage rpolicy (CFP_Simple VP_AffineFolding) view C C' ==>
  (ctx_has_dalloca C' ==> ctx_has_dalloca C)
Proof
  cheat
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

(* ===== SCCP (6, 12, 20) ===== *)

(* Owed, syntax only: sccp_function keeps PHIs, outputs and the
   terminator class, and puts the NOP where the ASSERT was; the NOP has
   no outputs, as the well-formed ASSERT had none.  Used at 6, 12 and 20
   only, before FmpLowering (38); this run half does not reach 41. *)
Theorem sccp_stage_same_layout:
  ctx_pass_stage rpolicy (CFP_Simple VP_SCCP) view C C' /\
  o1_ctx_shape_at ShapeO2 C ==>
  ctx_same_layout C C'
Proof
  cheat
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

(* Owed.  Equal steps by const_sound; equal provenance by F (no observed
   pointer becomes a constant; proved on the T-B trial branch); equal
   taint by sccp_tainted_not_constant (an ASSIGN or a store's value that
   becomes a literal was untainted).  JNZ -> JMP takes the edge the
   constant picks; a NOP steps as the ASSERT it replaced, which passes.
   OPEN: the guard clause.  A NOP is not a decode-window opcode, so a
   source decode window holding an ASSERT whose condition SCCP folds to a
   nonzero constant is no window in the target. *)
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

(* Owed, syntax only: sccp_inst substitutes literal operands, turns a
   JNZ with a literal condition into JMP and a nonzero-literal ASSERT or
   ASSERT_UNREACHABLE into NOP; it never makes a DALLOCA. *)
Theorem sccp_no_new_dalloca:
  ctx_pass_stage rpolicy (CFP_Simple VP_SCCP) view C C' ==>
  (ctx_has_dalloca C' ==> ctx_has_dalloca C)
Proof
  cheat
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
