(*
 * Base Pointer Analysis — Properties
 *
 * Public API for base pointer analysis consumers.
 * Re-exports some results from basePtrProofs via ACCEPT_TAC; the rest
 * (bp_process_block_sound, bp_eval_phis_sound, bp_handle_inst_phi_stable,
 * bp_derives_complete, bp_one_pass_unchanged_stable) live only there.
 * Soundness definitions (ptr_matches_var, bp_ptr_sound, bp_ptrs_bounded)
 * are in basePtrDefs.
 *
 * Frame/lookup:
 *   bp_get_ptrs_update_same, bp_get_ptrs_update_diff, bp_get_ptrs_fempty,
 *   bp_handle_inst_other_var, bp_handle_inst_no_output_unchanged
 *
 * Soundness:
 *   bp_ptr_sound_init         — FEMPTY is trivially sound
 *   bp_handle_inst_sound      — transfer function preserves bp_ptr_sound
 *   bp_ptr_from_op_sound      — singleton pointer ⇒ exact runtime address
 *   bp_segment_from_ops_sound — alloca-backed mem_loc ⇒ runtime address
 *   bp_segment_from_ops_lit_offset — literal offset mem_loc (trivial)
 *   bp_phis_closed_eval_phis  — eval_phis preserves soundness under
 *                               bp_phis_closed when tracked PHIs are stable
 *
 * Completeness:
 *   bp_converged_complete     — completeness of a converged analysis
 *)

Theory basePtrProps
Ancestors
  basePtrDefs basePtrProofs venomExecSemantics venomWf passSharedDefs
  memLocDefs finite_map
Libs
  pred_setLib

(* ===== bp_get_ptrs lookup lemmas ===== *)

Theorem bp_get_ptrs_update_same:
  ∀result k v. bp_get_ptrs (result |+ (k, v)) k = v
Proof
  rw[bp_get_ptrs_def, FLOOKUP_UPDATE]
QED

Theorem bp_get_ptrs_update_diff:
  ∀result k1 k2 v. k1 ≠ k2 ⇒
    bp_get_ptrs (result |+ (k1, v)) k2 = bp_get_ptrs result k2
Proof
  rw[bp_get_ptrs_def, FLOOKUP_UPDATE]
QED

Theorem bp_get_ptrs_fempty:
  ∀v. bp_get_ptrs FEMPTY v = []
Proof
  rw[bp_get_ptrs_def, FLOOKUP_DEF]
QED

(* ===== bp_handle_inst frame ===== *)

Theorem bp_handle_inst_other_var:
  ∀result inst c r v.
    bp_handle_inst result inst = (c, r) ∧
    inst_output inst ≠ SOME v ⇒
    bp_get_ptrs r v = bp_get_ptrs result v
Proof
  ACCEPT_TAC basePtrProofsTheory.bp_handle_inst_other_var_proof
QED

Theorem bp_handle_inst_no_output_unchanged:
  ∀result inst c r.
    bp_handle_inst result inst = (c, r) ∧
    inst_output inst = NONE ⇒
    r = result
Proof
  ACCEPT_TAC basePtrProofsTheory.bp_handle_inst_no_output_unchanged_proof
QED

(* ===== Soundness Theorems ===== *)

Theorem bp_ptr_sound_init:
  ∀s. bp_ptr_sound FEMPTY s
Proof ACCEPT_TAC basePtrProofsTheory.bp_ptr_sound_init_proof
QED

Theorem bp_handle_inst_sound:
  ∀bp inst c bp' fuel ctx s s'.
    bp_ptr_sound bp s ∧
    bp_handle_inst bp inst = (c, bp') ∧
    step_inst fuel ctx inst s = OK s' ∧
    inst_wf inst ∧
    (∀out. inst_output inst = SOME out ⇒ bp_get_ptrs bp out = []) ∧
    (inst_output inst = NONE ⇒ inst.inst_outputs = []) ∧
    (∀v aid off. MEM (Ptr (Allocation aid) off) (bp_get_ptrs bp v) ⇒
       FLOOKUP s'.vs_allocas aid = FLOOKUP s.vs_allocas aid) ∧
    (∀v. inst.inst_opcode = PHI ∧
         MEM v (MAP SND (phi_pairs inst.inst_operands)) ∧
         IS_SOME (lookup_var v s) ⇒
         bp_get_ptrs bp v ≠ []) ⇒
    bp_ptr_sound bp' s'
Proof ACCEPT_TAC basePtrProofsTheory.bp_handle_inst_sound_proof
QED

Theorem bp_ptr_from_op_sound:
  ∀bp v aid off s.
    bp_ptr_sound bp s ∧
    bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) (SOME off)) ∧
    IS_SOME (eval_operand (Var v) s) ⇒
    ∃base sz.
      FLOOKUP s.vs_allocas aid = SOME (base, sz) ∧
      eval_operand (Var v) s = SOME (n2w (base + off))
Proof ACCEPT_TAC basePtrProofsTheory.bp_ptr_from_op_sound_proof
QED

Theorem bp_segment_from_ops_sound:
  ∀dfg bp ops ml aid off s.
    bp_ptr_sound bp s ∧
    bp_segment_from_ops dfg bp ops = ml ∧
    ml_is_fixed ml ∧
    ml.ml_alloca = SOME (Allocation aid) ∧
    ml.ml_offset = SOME off ∧
    IS_SOME (eval_operand ops.iao_ofst s) ⇒
    ∃base sz.
      FLOOKUP s.vs_allocas aid = SOME (base, sz) ∧
      eval_operand ops.iao_ofst s = SOME (n2w (base + off))
Proof ACCEPT_TAC basePtrProofsTheory.bp_segment_from_ops_sound_proof
QED

Theorem bp_segment_from_ops_lit_offset:
  ∀dfg bp (n : bytes32) sz_op.
    (bp_segment_from_ops dfg bp
      <| iao_ofst := Lit n; iao_size := sz_op;
         iao_max_size := sz_op |>).ml_offset = SOME (w2n n) ∧
    (bp_segment_from_ops dfg bp
      <| iao_ofst := Lit n; iao_size := sz_op;
         iao_max_size := sz_op |>).ml_alloca = NONE
Proof
  simp[bp_segment_from_ops_def, LET_THM]
QED

Theorem bp_phis_closed_eval_phis:
  ∀bp fn insts s s'.
    bp_phis_closed bp fn ∧
    (∀inst. MEM inst insts ∧ inst.inst_opcode = PHI ⇒
       inst_wf inst ∧
       (∃bb. MEM bb fn.fn_blocks ∧ MEM inst bb.bb_instructions) ∧
       ∀out. MEM out inst.inst_outputs ∧ bp_get_ptrs bp out ≠ [] ⇒
         FST (bp_handle_inst bp inst) = F) ∧
    bp_ptr_sound bp s ∧
    eval_phis s insts = OK s' ⇒
    bp_ptr_sound bp s'
Proof ACCEPT_TAC basePtrProofsTheory.bp_phis_closed_eval_phis_proof
QED

(* Completeness of a converged analysis: when one more pass over the blocks
   of order changes nothing (e.g. bp_analyze_fuel stopped before running out
   of fuel), every variable derived from an allocation in those blocks
   lists that allocation. *)
Theorem bp_converged_complete:
  ∀fn order bp v a.
    FST (bp_one_pass fn order bp) = F ∧
    bp_derives bp
      (λinst. ∃lbl bb.
         MEM lbl order ∧
         FIND (λbb. bb.bb_label = lbl) fn.fn_blocks = SOME bb ∧
         MEM inst bb.bb_instructions) v a ⇒
    ∃off. MEM (Ptr a off) (bp_get_ptrs bp v)
Proof
  rpt strip_tac >>
  drule bp_derives_complete >> disch_then irule >>
  rw[] >> metis_tac[bp_one_pass_unchanged_stable]
QED
