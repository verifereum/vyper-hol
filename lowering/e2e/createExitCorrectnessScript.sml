Theory createExitCorrectness
Ancestors
  asmSem asmIR frameOutcome callTrace vfmExecution words list rich_list

Theorem call_correct_excuse_close:
  ∀rq SZ RD RQ b q final r0 es0.
  (frame_resource_starved es0 r0 final ∨
   (∃n out.
      (asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b =
       AsmRevert out ∧
       (∃lgs.
          frame_outcome es0 r0 final (SOME Reverted) out.as_returndata lgs) ∧
       frame_inst_raises es0 Reverted Revert ∨
       asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b =
       AsmFault out ∧
       ∃exc lgs.
         exc ≠ Reverted ∧ frame_outcome es0 r0 final (SOME exc) [] lgs) ∧
      call_requests es0 ≼ out.as_requests ∧ out.as_requests ≼ RQ) ∨
   ∃n c c'.
     asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b =
     AsmOK c ∧
     asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q
       (n + 1) b = AsmOK c' ∧ LENGTH c.as_requests = LENGTH RQ ∧
     c.as_gas_readings = RD ∧ (∃v off stk. c.as_stack = v::off::SZ::stk) ∧
     w2n SZ ≤ 2 * max_code_size ∧ c'.as_requests = RQ ⧺ [rq] ∧
     c'.as_requests ≼ call_requests es0) ∧
  ¬frame_resource_starved es0 r0 final ∧
  (2 * max_code_size < w2n SZ ∨ LENGTH RQ = LENGTH (call_requests es0)) ⇒
  ∃exc out lgs. frame_outcome es0 r0 final (SOME exc) out lgs
Proof
  rpt gen_tac >> strip_tac >> gvs[] >>
  imp_res_tac IS_PREFIX_LENGTH >> fs[] >> metis_tac[]
QED
