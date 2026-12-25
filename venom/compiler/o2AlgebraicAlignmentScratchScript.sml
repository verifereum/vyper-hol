(*
 * Scratch: AlgebraicOptimization under the position alignment.  STATED, NOT
 * PROVED.
 *)
Theory o2AlgebraicAlignmentScratch
Ancestors
  o2PositionAlignmentScratch o2PtrRow algebraicOptDefs passSharedDefs rangeAnalysisDefs
  dfgDefs venomFnScheduleRunner irSupply pointerConfinedDefs venomWf venomInst
  venomState indexedLists list pred_set

(* The function the main rewrite reads, after the offset conversion. *)
val offsets = ``(fn:ir_function) with fn_blocks :=
  MAP (\bb. bb with bb_instructions :=
    MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks``;
(* The names a rewrite may take are not the function's. *)
val fresh_names = ``!tag:string.
  FST (fr tag) NOTIN set (fn_ir_inst_ids fn) /\
  SND (fr tag) NOTIN set (fn_ir_vars fn)``;

(* What the pass makes of one instruction: offset conversion and iszero
   chains (x), then a producer or a peephole rule between the two flips (y),
   then the comparator flip or its effect on the reader (z), then the last
   comparator flip.  A rule lists the paired instruction last.  The comparator
   rule's image is its folded name only. *)
Definition ao_image_def:
  ao_image fn (D:string set) i j <=>
    j.inst_id = i.inst_id /\ j.inst_outputs = i.inst_outputs /\
    ?x y z.
      x = ao_resolve_iszero_inst (ao_compute_fn_iszero_targets ^offsets)
            (ao_handle_offset_inst i) /\
      (y = x \/
       ?r. y = ao_post_flip_inst r /\
           (ao_opt_producer (dfg_build_function ^offsets) x = SOME [r] \/
            ?lbl idx fr ins.
              ^fresh_names /\
              (if is_comparator x.inst_opcode then
                 ao_opt_comparator (dfg_build_function ^offsets)
                   (range_analyze ^offsets) lbl idx fr (ao_pre_flip_inst x)
               else
                 ao_peephole_inst (dfg_build_function ^offsets)
                   (range_analyze ^offsets) lbl idx fr (ao_pre_flip_inst x)) =
              ins ++ [r])) /\
      (z = y \/
       (?a w. is_comparator y.inst_opcode /\ y.inst_operands = [a; Lit w] /\
              z = y with <|
                inst_opcode := flip_comparison_opcode y.inst_opcode;
                inst_operands :=
                  [a; Lit (if y.inst_opcode = GT \/ y.inst_opcode = SGT
                           then w + 1w else w - 1w)] |>) \/
       (y.inst_opcode = ISZERO /\ z = y with inst_opcode := ASSIGN) \/
       (?u. y.inst_opcode = ASSERT /\ u NOTIN set (fn_ir_vars fn) /\
            z = y with inst_operands := [Var u])) /\
      j = ao_post_flip_cmp_inst z
End

(* A NOT or XOR put before an EQ's image, or an ISZERO put before an ASSERT.
   It may read a name of D; it defines one variable new to the function. *)
Definition ao_inserted_def:
  ao_inserted fn (D:string set) j <=>
    MEM j.inst_opcode [NOT; XOR; ISZERO] /\
    j.inst_id NOTIN set (fn_ir_inst_ids fn) /\
    ?u. j.inst_outputs = [u] /\ u NOTIN set (fn_ir_vars fn)
End

(* The result position of the source position i in the block l: i plus the
   insertions up to its image, read off as the place of i's id, which the pass
   keeps. *)
Definition ao_pairing_def:
  ao_pairing fn g l i =
    findi (EL i (THE (lookup_block l fn.fn_blocks)).bb_instructions).inst_id
      (MAP (\j. j.inst_id)
         (THE (lookup_block l g.fn_blocks)).bb_instructions)
End

(* What the supplier asks of the comparator rule, not read and not judged: at a
   comparator of the function it lists last an instruction with the
   comparator's id and outputs, and what it lists before that one is, in the
   pass's result, of the inserted kind.  If the image of a comparator reads a
   name of D, so does the comparator, and the image is not pointer-preserving:
   the two conditions of ao_image_readers at a comparator, whose own opcode is
   not pointer-preserving. *)
Overload "ao_comparator_arm_aligned"[local] = ``
  \D s fn. (!b idx fr.
    MEM b fn.fn_blocks /\ idx < LENGTH b.bb_instructions /\
    is_comparator (EL idx b.bb_instructions).inst_opcode /\
    (EL idx b.bb_instructions).inst_outputs <> [] /\ ^fresh_names ==>
    ?ins r.
      ao_opt_comparator (dfg_build_function ^offsets) (range_analyze ^offsets)
        b.bb_label idx fr
        (ao_pre_flip_inst
           (ao_resolve_iszero_inst (ao_compute_fn_iszero_targets ^offsets)
              (EL idx b.bb_instructions))) = ins ++ [r] /\
      r.inst_id = (EL idx b.bb_instructions).inst_id /\
      r.inst_outputs = (EL idx b.bb_instructions).inst_outputs /\
      !j t. MEM j ins /\
            MEM t (fn_insts (FST (ao_transform_function_supply s fn))) /\
            t.inst_id = j.inst_id ==> ao_inserted fn D t) /\
    !i j w.
      MEM i (fn_insts fn) /\ is_comparator i.inst_opcode /\ ao_image fn D i j /\
      w IN D /\ MEM (Var w) j.inst_operands ==>
      (?u. u IN D /\ MEM (Var u) i.inst_operands) /\
      ~is_pointer_preserving_op j.inst_opcode``

(* The window's DALLOCA of v, and the names derived from it. *)
val window_names = ``
  MEM b0 fn.fn_blocks /\ a < LENGTH b0.bb_instructions /\
  (EL a b0.bb_instructions).inst_opcode = DALLOCA /\
  (EL a b0.bb_instructions).inst_outputs = [v] /\
  D = pointer_derived_vars fn {v}``;

(* The first conditions of position_alignment_readers and
   position_alignment_pointer_subset at ao_image fn.  Under the pointer row no
   ISZERO, and no instruction whose rule keeps an operand by an ASSIGN, reads a
   name of D. *)
Theorem ao_image_readers:
  (?P. o2_ptr_ok P fn) /\ ^window_names /\ ao_comparator_arm_aligned D s fn ==>
  (!i j w. MEM i (fn_insts fn) /\ ao_image fn D i j /\
           w IN D /\ MEM (Var w) j.inst_operands ==>
           ?u. u IN D /\ MEM (Var u) i.inst_operands) /\
  (!i j w.
     MEM i (fn_insts fn) /\ ao_image fn D i j /\
     is_pointer_preserving_op j.inst_opcode /\
     w IN D /\ MEM (Var w) j.inst_operands ==>
     is_pointer_preserving_op i.inst_opcode /\
     MEM (Var w) i.inst_operands /\
     set j.inst_outputs SUBSET set i.inst_outputs)
Proof
  cheat
QED

(* The supply's two facts and the DALLOCA of v are given where
   ao_transform_function_o2_restore_discipline uses this: its hypotheses, and
   its input window at the restore. *)
Theorem ao_position_alignment:
  wf_function fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  ^window_names /\ ao_comparator_arm_aligned D s fn ==>
  position_alignment (ao_image fn) (ao_inserted fn)
    (ao_pairing fn (FST (ao_transform_function_supply s fn)))
    D fn (FST (ao_transform_function_supply s fn))
Proof
  cheat
QED
