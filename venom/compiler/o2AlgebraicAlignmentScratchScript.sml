(*
 * Scratch: AlgebraicOptimization under the position alignment.  STATED, NOT
 * PROVED.
 *)
Theory o2AlgebraicAlignmentScratch
Ancestors
  o2PositionAlignmentScratch o2PtrRow algebraicOptDefs passSharedDefs rangeAnalysisDefs
  dfgDefs venomFnScheduleRunner irSupply pointerConfinedDefs venomWf venomInst
  venomState indexedLists list pred_set algebraicOptShapeProofs

(* The function the fold starts from, after the offset conversion. *)
val offsets = ``(fn:ir_function) with fn_blocks :=
  MAP (\bb. bb with bb_instructions :=
    MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks``;

(* The names a visit may take: ao_alloc_fresh gives one name for "not" and
   "xor", and none is the function's. *)
val fresh_names = ``fr "xor" = fr "not" /\ !tag:string.
  FST (fr tag) NOTIN set (fn_ir_inst_ids fn) /\
  SND (fr tag) NOTIN set (fn_ir_vars fn)``;

(* What ao_visit puts for the instruction w while the fold carries h.  The
   ranges and the chains are those of the function received; which chains are
   live, and the uses and producers, are read from h. *)
Overload "ao_visit_out"[local] = ``
  \(fn:ir_function) h lbl idx fr w.
    ao_transform_inst
      (dfg_build_function
        (ao_put w.inst_id
          [ao_resolve_iszero_inst
             (ao_live_targets (dfg_build_function h)
                (ao_compute_fn_iszero_targets ^offsets)) w] h))
      (range_analyze fn) lbl idx
      (ao_live_targets (dfg_build_function h)
         (ao_compute_fn_iszero_targets ^offsets)) fr w``;

(* What the flip at a comparator's visit makes of the reader x: the ISZERO
   becomes a copy, and the comparator's output it reads is not of D; the ASSERT
   reads the output of the ISZERO put before it. *)
Overload "ao_flipped_reader"[local] = ``
  \(fn:ir_function) (D:string set) x y.
    y = x \/
    (x.inst_opcode = ISZERO /\ (y = x with inst_opcode := ASSIGN) /\
     !u. u IN D ==> ~MEM (Var u) x.inst_operands) \/
    ?u. x.inst_opcode = ASSERT /\ u NOTIN set (fn_ir_vars fn) /\
        y = x with inst_operands := [Var u]``;

(* What the pass makes of one instruction: the offset conversion; a flip at a
   comparator visited earlier (w); its own visit, which lists the paired
   instruction last (y); the comparator's own flip, or a flip at a comparator
   visited later (z); then the last comparator flip.  h is not tied to a step of
   the fold.  The comparator rule's image is its folded name only. *)
Definition ao_image_def:
  ao_image fn (D:string set) i j <=>
    j.inst_id = i.inst_id /\ j.inst_outputs = i.inst_outputs /\
    ?h lbl idx fr w y z.
      ^fresh_names /\
      ao_flipped_reader fn D (ao_handle_offset_inst i) w /\
      y = LAST (ao_visit_out fn h lbl idx fr w) /\
      (ao_flipped_reader fn D y z \/
       ?a c. is_comparator y.inst_opcode /\ y.inst_operands = [a; Lit c] /\
             z = y with <|
               inst_opcode := flip_comparison_opcode y.inst_opcode;
               inst_operands :=
                 [a; Lit (if y.inst_opcode = GT \/ y.inst_opcode = SGT
                          then c + 1w else c - 1w)] |>) /\
      j = ao_post_flip_cmp_inst z
End

(* What a visit puts before the image, and the ISZERO a flip puts before an
   ASSERT.  It defines one variable new to the function, and may read a name of
   D unless its opcode is pointer-preserving: a later flip can turn an inserted
   ISZERO into a copy.  The opcodes excluded are the ones
   restore_window_geometry_insert lists. *)
Definition ao_inserted_def:
  ao_inserted fn (D:string set) j <=>
    j.inst_id NOTIN set (fn_ir_inst_ids fn) /\
    (?u. j.inst_outputs = [u] /\ u NOTIN set (fn_ir_vars fn)) /\
    ~MEM j.inst_opcode
      [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
       INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; MEMTOP; JMP; JNZ; DJMP] /\
    (is_pointer_preserving_op j.inst_opcode ==>
     !w. w IN D ==> ~MEM (Var w) j.inst_operands)
End

(* The result position of the source position i in the block l: i plus the
   insertions up to its image, read off as the place of i's id, which the pass
   keeps.  The end of the block goes to the end of the block. *)
Definition ao_pairing_def:
  ao_pairing fn g l i =
    if i < LENGTH (THE (lookup_block l fn.fn_blocks)).bb_instructions then
      findi (EL i (THE (lookup_block l fn.fn_blocks)).bb_instructions).inst_id
        (MAP (\j. j.inst_id)
           (THE (lookup_block l g.fn_blocks)).bb_instructions)
    else LENGTH (THE (lookup_block l g.fn_blocks)).bb_instructions
End

(* What the supplier asks of the comparator rule, not read and not judged: at a
   comparator of the function, neither its image nor what its visit puts before
   the image is a pointer-preserving instruction that reads a name of D.  Ids,
   outputs and operands need no clause: ao_transform_inst_layout and
   ao_transform_inst_support cover comparators. *)
Overload "ao_comparator_arm_aligned"[local] = ``
  \D fn.
    (!i h lbl idx fr x w.
       MEM i (fn_insts fn) /\ is_comparator i.inst_opcode /\ ^fresh_names /\
       MEM x (FRONT (ao_visit_out fn h lbl idx fr (ao_handle_offset_inst i))) /\
       is_pointer_preserving_op x.inst_opcode /\ w IN D ==>
       ~MEM (Var w) x.inst_operands) /\
    !i j w.
      MEM i (fn_insts fn) /\ is_comparator i.inst_opcode /\ ao_image fn D i j /\
      is_pointer_preserving_op j.inst_opcode /\ w IN D ==>
      ~MEM (Var w) j.inst_operands``

(* The window's DALLOCA of v, and the names derived from it. *)
val window_names = ``
  MEM b0 fn.fn_blocks /\ a < LENGTH b0.bb_instructions /\
  (EL a b0.bb_instructions).inst_opcode = DALLOCA /\
  (EL a b0.bb_instructions).inst_outputs = [v] /\
  D = pointer_derived_vars fn {v}``;

(* The first conditions of position_alignment_readers and
   position_alignment_pointer_subset at ao_image fn, the first with the name
   kept, which is what restore_confined_insert and restore_redefined_insert ask.
   Under the pointer row no ISZERO, and no instruction whose rule keeps an
   operand by an ASSIGN, reads a name of D; ssa_form keeps the outputs of the
   ISZEROs out of D. *)
Theorem ao_image_readers:
  ssa_form fn /\ (?P. o2_ptr_ok P fn) /\ ^window_names /\
  ao_comparator_arm_aligned D fn ==>
  (!i j w. MEM i (fn_insts fn) /\ ao_image fn D i j /\
           w IN D /\ MEM (Var w) j.inst_operands ==>
           MEM (Var w) i.inst_operands) /\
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

(* The opcodes restore_window_geometry_insert lists, but for JMP, JNZ and DJMP,
   which have their own branch there: an image that has one took it from its
   source.  At the visit the giver is ao_transform_inst_protected_origin with
   these opcodes in its list, for every h; no other step makes one. *)
Theorem ao_image_window_opcode:
  inst_wf i /\ ao_image fn D i j /\
  MEM j.inst_opcode
    [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
     INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; MEMTOP] ==>
  i.inst_opcode = j.inst_opcode
Proof
  cheat
QED

Triviality comparator_not_pointer_preserving:
  is_comparator op ==> ~is_pointer_preserving_op op
Proof
  Cases_on `op` >> simp[is_comparator_def, is_pointer_preserving_op_def]
QED

Triviality comparator_peephole_pointer_reads:
  is_comparator i.inst_opcode /\ MEM j (ao_opt_comparator dfg ra lbl idx fr i) /\
  is_pointer_preserving_op j.inst_opcode ==> inst_uses j = []
Proof
  strip_tac >> qpat_x_assum `MEM j _` mp_tac >>
  Cases_on `i.inst_operands`
  >- (simp[ao_opt_comparator_def] >> strip_tac >> gvs[comparator_not_pointer_preserving]) >>
  Cases_on `t`
  >- (simp[ao_opt_comparator_def] >> strip_tac >> gvs[comparator_not_pointer_preserving]) >>
  Cases_on `t'` >> simp[ao_opt_comparator_def]
  >~ [`j = i ==> _`]
  >- (strip_tac >> gvs[comparator_not_pointer_preserving]) >>
  IF_CASES_TAC
  >- (simp[] >> strip_tac >> gvs[inst_uses_def, operand_vars_def, operand_var_def]) >>
  Cases_on `ao_opt_cmp_range ra lbl idx i (i.inst_opcode = GT \/ i.inst_opcode = SGT)
    (i.inst_opcode = SGT \/ i.inst_opcode = SLT)`
  >- (simp[] >> pairarg_tac >> simp[] >>
      Cases_on `fr "not"` >> Cases_on `fr "xor"` >> Cases_on `fr "iz"` >>
      simp[ao_cmp_prefer_iz_zero_def, ao_cmp_prefer_iz_max_def, ao_cmp_prefer_iz_general_def] >>
      rpt (IF_CASES_TAC >> simp[]) >> strip_tac >>
      gvs[is_pointer_preserving_op_def, comparator_not_pointer_preserving,
          inst_uses_def, operand_vars_def, operand_var_def]) >>
  drule_then assume_tac ao_opt_cmp_range_support >>
  simp[] >> strip_tac >> gvs[inst_uses_def]
QED

Triviality comparator_transform_pointer_reads:
  is_comparator i.inst_opcode /\ MEM j (ao_transform_inst dfg ra lbl idx targets fr i) /\
  is_pointer_preserving_op j.inst_opcode ==> inst_uses j = []
Proof
  strip_tac >> qabbrev_tac `r = ao_resolve_iszero_inst targets i` >>
  qabbrev_tac `p = ao_pre_flip_inst r` >>
  `is_comparator r.inst_opcode /\ is_comparator p.inst_opcode` by
    simp[Abbr `p`, Abbr `r`, ao_resolve_iszero_inst_fields, ao_pre_flip_inst_shape] >>
  qpat_x_assum `MEM j _` mp_tac >> simp_tac bool_ss [ao_transform_inst_def, LET_THM] >>
  qpat_assum `Abbrev (r = _)` (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  Cases_on `r.inst_outputs = []`
  >- (simp[] >> strip_tac >> gvs[comparator_not_pointer_preserving]) >>
  `r.inst_opcode <> ASSIGN /\ r.inst_opcode <> PHI /\ r.inst_opcode <> PARAM /\
    ao_opt_producer dfg r = NONE` by fs[is_comparator_def, ao_opt_producer_def] >>
  `ao_peephole_inst dfg ra lbl idx fr p = ao_opt_comparator dfg ra lbl idx fr p` by
    (`p.inst_outputs <> []` by simp[Abbr `p`, ao_pre_flip_inst_shape] >>
     fs[is_comparator_def, ao_peephole_inst_def]) >>
  simp[] >>
  qpat_assum `Abbrev (p = _)` (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  simp[] >> strip_tac >> drule_then strip_assume_tac ao_post_flip_result_mem >>
  gvs[ao_post_flip_inst_shape]
  >~ [`inst_uses (ao_post_flip_inst _) = []`]
  >- (drule_all comparator_peephole_pointer_reads >>
      simp_tac bool_ss [GSYM LIST_TO_SET_EQ_EMPTY, ao_post_flip_inst_shape]) >>
  drule_all comparator_peephole_pointer_reads >> simp[]
QED

Triviality pointer_preserving_post_cmp:
  is_pointer_preserving_op (ao_post_flip_cmp_inst i).inst_opcode ==>
  ao_post_flip_cmp_inst i = i
Proof
  simp[ao_post_flip_cmp_inst_def] >> rpt CASE_TAC >> gvs[] >>
  fs[is_comparator_def] >> rpt (first_x_assum DISJ_CASES_TAC) >>
  gvs[flip_comparison_opcode_def, is_pointer_preserving_op_def]
QED

Triviality comparator_offset_identity:
  is_comparator i.inst_opcode ==> ao_handle_offset_inst i = i
Proof
  rw[is_comparator_def] >> simp[ao_handle_offset_inst_def]
QED

(* The comparator rule's two clauses from the hypotheses of
   ao_transform_function_o2_restore_discipline: o1_fn_shape_at ShapeO2 gives
   wf_function and fn_inst_wf, its row at the position gives ssa_form, and its
   input window gives the DALLOCA of v.  The rule itself stays folded. *)
Theorem ao_comparator_arm_aligned_window:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ (?P. o2_ptr_ok P fn) /\
  ^window_names ==>
  ao_comparator_arm_aligned D fn
Proof
  strip_tac >> conj_tac
  >- (rpt strip_tac >> drule_then SUBST_ALL_TAC comparator_offset_identity >>
      `MEM x (ao_visit_out fn h lbl idx fr i)` by
        (irule rich_listTheory.MEM_FRONT_NOT_NIL >> simp[ao_transform_inst_nonempty]) >>
      gvs[] >>
      drule_all_then assume_tac comparator_transform_pointer_reads >>
      fs[inst_uses_def, GSYM MEM_operand_vars_eq_Var]) >>
  simp[ao_image_def, PULL_EXISTS] >>
  rpt strip_tac >> gvs[comparator_offset_identity] >>
  imp_res_tac pointer_preserving_post_cmp >>
  gvs[is_comparator_def, flip_comparison_opcode_def, is_pointer_preserving_op_def] >>
  `is_comparator i.inst_opcode` by simp[is_comparator_def] >>
  `MEM (LAST (ao_visit_out fn h lbl idx fr i)) (ao_visit_out fn h lbl idx fr i)` by
    simp[rich_listTheory.MEM_LAST_NOT_NIL, ao_transform_inst_nonempty] >>
  drule_all_then assume_tac comparator_transform_pointer_reads >>
  fs[inst_uses_def, GSYM MEM_operand_vars_eq_Var]
QED

(* The pass as the fold of ao_visit.  The part on positions says of ao_pairing
   what the alignment of a pass that only inserts says of its pairing
   (rta_transform_function_partition_alignment): the two ends, and that an
   inserted reader of a name of D stands before the image of a reader of that
   name with only insertions between.  Suppliers:
   ao_transform_function_o2_restore_discipline's hypotheses, its row at the
   position for ssa_form, and its input window for the DALLOCA of v. *)
Theorem ao_position_alignment:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ (?P. o2_ptr_ok P fn) /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  ^window_names /\ ao_comparator_arm_aligned D fn /\
  g = FST (ao_transform_function_supply s fn) ==>
  position_alignment (ao_image fn) (ao_inserted fn) (ao_pairing fn g) D fn g /\
  !l b t.
    lookup_block l fn.fn_blocks = SOME b /\
    lookup_block l g.fn_blocks = SOME t ==>
    ao_pairing fn g l (LENGTH b.bb_instructions) = LENGTH t.bb_instructions /\
    ao_pairing fn g l (LENGTH b.bb_instructions - 1) =
      LENGTH t.bb_instructions - 1 /\
    !k w.
      k < LENGTH t.bb_instructions /\
      (!i. i < LENGTH b.bb_instructions ==> ao_pairing fn g l i <> k) /\
      w IN D /\ MEM (Var w) (EL k t.bb_instructions).inst_operands ==>
      ?i. i < LENGTH b.bb_instructions /\ k < ao_pairing fn g l i /\
          (!m n. k <= m /\ m < ao_pairing fn g l i /\
                 n < LENGTH b.bb_instructions ==> ao_pairing fn g l n <> m) /\
          MEM (Var w) (EL i b.bb_instructions).inst_operands
Proof
  cheat
QED
