Theory extendRestoreWindowFrame
Ancestors
  extendRestoreDecodeCopy extendRestoreCopyStore extendRestoreEmitOutputs compilerInstructionSuffix
  loweringShapeDefs loweringShapeRules loweringStateRelDefs pointerConfinedDefs
  functionInlinerRestoreContract loweringCallBudgetHistory
  compileEnv exprLoweringProps venomInst venomWf venomWfProps list rich_list

Definition extend_copy_window_slices_def:
  extend_copy_window_slices opening a mids closing r =
    if opening = closing then
      [TAKE (r - SUC a) (DROP (SUC a) opening.bb_instructions)]
    else DROP (SUC a) opening.bb_instructions ::
         MAP (\bb. bb.bb_instructions) mids ++ [TAKE r closing.bb_instructions]
End

(* Every non-ASSIGN output in the copy belongs to the protected allocation
   interval, and no other preserving instruction in the emitted fragment
   can derive a pointer into that output. *)
Definition extend_copy_window_frame_def:
  extend_copy_window_frame a b root slices <=>
    (!P. extend_copy_reads P (FLAT slices) ==>
       EVERY (extend_copy_asserts P) slices /\ extend_copy_store_values P (FLAT slices)) /\
    (!i v. MEM i (FLAT slices) /\ i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs ==>
       v <> root /\ ~not_fresh_at a v /\ not_fresh_at b v /\
       !j. MEM j (added_insts a b) /\ is_pointer_preserving_op j.inst_opcode /\
           MEM v j.inst_outputs ==> j = i)
End

Theorem extend_copy_slices_flat[local]:
  cs_extends a b ==> FLAT (extend_copy_slices a b) = added_insts a b
Proof
  disch_then (strip_assume_tac o MATCH_MP cs_extends_block_stream) >>
  drule extend_copy_slices_prefix >> simp[]
QED

Theorem extend_copy_window_frame_from_emit:
  extend_copy_emits m /\ (!P. extend_copy_stores P (K T) m) /\ m a = (x,b) /\
  extend_copy_output_frame [] a b /\ not_fresh_at a root ==>
  extend_copy_window_frame a b root (extend_copy_slices a b)
Proof
  simp[extend_copy_window_frame_def, extend_copy_emits_def, extend_copy_output_frame_def] >>
  strip_tac >> `cs_extends a b` by fs[ci_mono_def] >>
  drule extend_copy_slices_flat >> simp[] >>
  fs[extend_copy_stores_def] >> metis_tac[pairTheory.SND]
QED

Theorem extend_copy_window_frame_prepend:
  extend_pointer_output_frame reserved a b /\ EVERY (not_fresh_at a) reserved /\
  cs_extends b c /\ extend_copy_window_frame b c root slices ==>
  extend_copy_window_frame a c root slices
Proof
  simp[extend_copy_window_frame_def, extend_pointer_output_frame_def] >> strip_tac >>
  `cs_extends a b /\ a.cs_next_var <= b.cs_next_var` by fs[ci_mono_def] >>
  drule_all added_insts_append >> disch_then SUBST1_TAC >>
  simp[] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!i v. MEM i (FLAT slices) /\ _ ==> _` drule_all >> strip_tac >>
  `~not_fresh_at a v` by metis_tac[not_fresh_at_mono] >>
  simp[MEM_APPEND] >> gen_tac >> strip_tac >> fs[EVERY_MEM] >> metis_tac[not_fresh_at_mono]
QED

Theorem extend_copy_window_frame_append:
  extend_copy_window_frame a b root slices /\ cs_extends a b /\
  extend_pointer_output_frame reserved b c /\ EVERY (not_fresh_at a) reserved ==>
  extend_copy_window_frame a c root slices
Proof
  simp[extend_copy_window_frame_def, extend_pointer_output_frame_def] >> strip_tac >>
  `cs_extends b c /\ b.cs_next_var <= c.cs_next_var` by fs[ci_mono_def] >>
  drule_all added_insts_append >> disch_then SUBST1_TAC >>
  simp[] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!i v. MEM i (FLAT slices) /\ _ ==> _` drule_all >> strip_tac >>
  `not_fresh_at c v` by metis_tac[not_fresh_at_mono] >>
  simp[MEM_APPEND] >> gen_tac >> strip_tac >> fs[EVERY_MEM] >> metis_tac[]
QED

Theorem extend_copy_window_frame_checks:
  extend_copy_window_frame a b root slices /\
  (!i. MEM i (FLAT slices) ==> MEM i (fn_insts func)) /\
  (!i v. MEM i (fn_insts func) /\ is_pointer_preserving_op i.inst_opcode /\
     MEM v i.inst_outputs /\ ~not_fresh_at a v /\ not_fresh_at b v ==>
     MEM i (added_insts a b)) ==>
  EVERY (extend_copy_asserts (pointer_derived_vars func {root})) slices /\
  extend_copy_store_values (pointer_derived_vars func {root}) (FLAT slices)
Proof
  simp[extend_copy_window_frame_def] >> strip_tac >>
  qsuff_tac `extend_copy_reads (pointer_derived_vars func {root}) (FLAT slices)`
  >- metis_tac[] >>
  irule extend_copy_reads_from_unique_outputs >>
  metis_tac[]
QED

Theorem extend_copy_window_frame_asserts:
  extend_copy_window_frame a b root slices /\
  (!i. MEM i (FLAT slices) ==> MEM i (fn_insts func)) /\
  (!i v. MEM i (fn_insts func) /\ is_pointer_preserving_op i.inst_opcode /\
     MEM v i.inst_outputs /\ ~not_fresh_at a v /\ not_fresh_at b v ==>
     MEM i (added_insts a b)) ==>
  EVERY (extend_copy_asserts (pointer_derived_vars func {root})) slices
Proof
  metis_tac[extend_copy_window_frame_checks]
QED

Theorem extend_copy_window_slices_append:
  (opening = closing <=> opening' = closing') /\
  (opening <> closing ==> p = []) /\
  opening'.bb_instructions = opening.bb_instructions ++ p /\
  closing'.bb_instructions = closing.bb_instructions ++ q /\
  r <= LENGTH closing.bb_instructions ==>
  extend_copy_window_slices opening' a mids closing' r =
  extend_copy_window_slices opening a mids closing r
Proof
  strip_tac >> Cases_on `opening = closing` >>
  fs[extend_copy_window_slices_def, DROP_APPEND, TAKE_APPEND1] >>
  `r - SUC a <= LENGTH opening.bb_instructions - SUC a` by decide_tac >>
  simp[TAKE_APPEND1]
QED

Theorem extend_copy_window_slices_mem:
  extend_restore_ok func.fn_blocks opening a mids closing r /\
  MEM i (FLAT (extend_copy_window_slices opening a mids closing r)) ==>
  MEM i (fn_insts func)
Proof
  strip_tac >>
  `MEM opening func.fn_blocks /\ MEM closing func.fn_blocks /\
   EVERY (\bb. MEM bb func.fn_blocks) mids` by fs[extend_restore_ok_def] >>
  Cases_on `opening = closing` >>
  fs[extend_copy_window_slices_def, fn_insts_def, fn_insts_blocks_flat,
     MEM_FLAT, MEM_MAP, EVERY_MEM] >>
  metis_tac[MEM_TAKE, MEM_DROP_IMP]
QED
