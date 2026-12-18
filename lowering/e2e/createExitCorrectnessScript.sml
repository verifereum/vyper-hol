Theory createExitCorrectness
Ancestors
  asmSem asmIR frameOutcome callTrace vfmExecution words list rich_list
  deployFrameReplay e2eDefs vfmContext vfmState vyperInterpreter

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

Theorem deploy_correct_excuse_close:
  ∀m a rest rb entry rq SZ RD RQ b q final r0 es.
  (frame_resource_starved (shadow_head es) r0 final ∨
   (∃n out.
      (asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b =
       AsmRevert out ∧
       (∃lgs.
          frame_outcome (shadow_head es) r0 final (SOME Reverted) out.as_returndata lgs) ∧
       frame_inst_raises (shadow_head es) Reverted Revert ∨
       asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b =
       AsmFault out ∧
       ∃exc lgs.
         exc ≠ Reverted ∧ frame_outcome (shadow_head es) r0 final (SOME exc) [] lgs) ∧
      call_requests (shadow_head es) ≼ out.as_requests ∧ out.as_requests ≼ RQ) ∨
   ∃n c c'.
     asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b =
     AsmOK c ∧
     asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q
       (n + 1) b = AsmOK c' ∧ LENGTH c.as_requests = LENGTH RQ ∧
     c.as_gas_readings = RD ∧ (∃v off stk. c.as_stack = v::off::SZ::stk) ∧
     w2n SZ ≤ 2 * max_code_size ∧ c'.as_requests = RQ ⧺ [rq] ∧
     c'.as_requests ≼ call_requests (shadow_head es)) ∧
  (2 * max_code_size < w2n SZ ∨
   LENGTH RQ = LENGTH (call_requests (shadow_head es))) ∧
  wf_state es ∧ es.contexts = (entry,rb)::rest ∧
  entry.msgParams.outputTo = Code a ∧ run_call (shadow_head es) = SOME (r0,final) ⇒
  ∃r es'. run_call es = SOME (r,es') ∧
    exception_outcome_rel (Error (RuntimeError m)) es r es'
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `∃exc out lgs. frame_outcome (shadow_head es) r0 final (SOME exc) out lgs` by
    (Cases_on `frame_resource_starved (shadow_head es) r0 final`
     >- (fs[frame_resource_starved_def] >> metis_tac[]) >>
     qspecl_then [`rq`, `SZ`, `RD`, `RQ`, `b`, `q`, `final`, `r0`, `shadow_head es`]
       mp_tac call_correct_excuse_close >>
     asm_rewrite_tac[]) >>
  drule_all deploy_shadow_exception >> strip_tac >>
  qexistsl_tac [`r0`, `es'`] >> simp[exception_outcome_rel_def] >>
  metis_tac[]
QED
