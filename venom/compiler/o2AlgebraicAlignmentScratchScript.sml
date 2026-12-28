(*
 * Scratch: AlgebraicOptimization under the position alignment.  STATED, NOT
 * PROVED.
 *)
Theory o2AlgebraicAlignmentScratch
Ancestors
  o2PositionAlignmentScratch o2PtrRow algebraicOptDefs passSharedDefs rangeAnalysisDefs
  dfgDefs venomFnScheduleRunner irSupply pointerConfinedDefs venomWf venomInst
  venomState indexedLists list pred_set algebraicOptShapeProofs o2UnitShapeDefs[qualified]
  lowerDloadPtrClosure lowerDloadPtrStatic lowerDloadSafetyUpdates basePtrConvergenceOrbit
  o1ContractMakeSsaPtrOk unitLabelMapIdentity venomWfProps o2PtrAddr ptrStaticDiscipline ptrDiscipline
  algebraicOptMainShapeProofs algebraicOptChainProofs
  o2WalkAlgebraic o2ScfgOpcodeAbsenceAlgebraic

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
     (!u. u IN D ==> ~MEM (Var u) x.inst_operands) /\
     (?c v. MEM c (fn_insts fn) /\ is_comparator c.inst_opcode /\
            MEM v c.inst_outputs /\ x.inst_operands = [Var v])) \/
    ?u. x.inst_opcode = ASSERT /\ u NOTIN set (fn_ir_vars fn) /\
        y = x with inst_operands := [Var u]``;

(* What the pass makes of one instruction: the offset conversion; a flip at a
   comparator visited earlier (w); its own visit, which lists the paired
   instruction last (y); the comparator's own flip, or a flip at a comparator
   visited later (z); then last, which is the last comparator flip, or nothing
   while the fold runs.  h is not tied to a step of the fold.  The comparator
   rule's image is its folded name only. *)
Overload "ao_image_by"[local] = ``
  \last (fn:ir_function) (D:string set) i j.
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
      j = last z``;

Definition ao_image_def:
  ao_image fn (D:string set) i j <=>
    ao_image_by ao_post_flip_cmp_inst fn D i j
End

(* What a visit puts before the image, and the ISZERO a flip puts before an
   ASSERT.  It defines one variable new to the function, and may read a name of
   D unless its opcode is pointer-preserving: a later flip can turn an inserted
   ISZERO into a copy.  The opcodes excluded are the ones
   restore_window_geometry_insert lists, and PHI. *)
Definition ao_inserted_def:
  ao_inserted fn (D:string set) j <=>
    j.inst_id NOTIN set (fn_ir_inst_ids fn) /\
    (?u. j.inst_outputs = [u] /\ u NOTIN set (fn_ir_vars fn)) /\
    ~MEM j.inst_opcode
      [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
       INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; MEMTOP; JMP; JNZ; DJMP;
       PHI] /\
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

Theorem ao_post_flip_cmp_inst_operands:
  set (ao_post_flip_cmp_inst i).inst_operands = set i.inst_operands /\
  (~is_comparator i.inst_opcode ==> ao_post_flip_cmp_inst i = i) /\
  (is_comparator i.inst_opcode ==> is_comparator (ao_post_flip_cmp_inst i).inst_opcode)
Proof
  simp[ao_post_flip_cmp_inst_def] >> rpt CASE_TAC >>
  gvs[INSERT_COMM, is_comparator_def] >>
  rpt (first_x_assum DISJ_CASES_TAC) >> gvs[flip_comparison_opcode_def]
QED

Theorem ao_post_flip_cmp_inst_inserted:
  ao_inserted fn D i ==> ao_inserted fn D (ao_post_flip_cmp_inst i)
Proof
  Cases_on `is_comparator i.inst_opcode`
  >- (`is_comparator (ao_post_flip_cmp_inst i).inst_opcode` by
        simp[ao_post_flip_cmp_inst_operands] >>
      fs[ao_inserted_def, ao_post_flip_cmp_inst_shape, is_comparator_def] >>
      rpt (first_x_assum DISJ_CASES_TAC) >> gvs[is_pointer_preserving_op_def]) >>
  simp[ao_post_flip_cmp_inst_operands]
QED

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

(* The names derived from roots of the pointer row at the position. *)
val pointer_names = ``
  o2_ptr_ok P fn /\ FINITE roots /\ roots SUBSET ptr_roots P fn /\
  D = pointer_derived_vars fn roots``;

(* The first conditions of position_alignment_readers and
   position_alignment_pointer_subset at ao_image fn, the first with the name
   kept, which is what restore_confined_insert and restore_redefined_insert ask.
   Under the pointer row no ISZERO, and no instruction whose rule keeps an
   operand by an ASSIGN, reads a name of D; ssa_form keeps the outputs of the
   ISZEROs out of D. *)
Triviality ao_derived_ir_vars:
  FINITE roots /\ roots SUBSET ptr_roots P fn ==>
  pointer_derived_vars fn roots SUBSET set (fn_ir_vars fn)
Proof
  strip_tac >> simp[SUBSET_DEF] >>
  match_mp_tac (BETA_RULE (Q.INST [`X` |-> `\v. MEM v (fn_ir_vars fn)`]
    pointer_derived_vars_induction)) >> simp[] >> conj_tac
  >- (qpat_x_assum `roots SUBSET _` mp_tac >>
      simp[SUBSET_DEF, ptr_roots_def, alloca_roots_def] >>
      metis_tac[inst_output_member, ld_inst_output_ir]) >>
  metis_tac[ld_inst_output_ir]
QED

Triviality ao_iszero_output_outside:
  ssa_form fn /\ FINITE roots /\ roots SUBSET ptr_roots P fn /\
  MEM i (fn_insts fn) /\ i.inst_opcode = ISZERO /\ MEM x i.inst_outputs ==>
  x NOTIN pointer_derived_vars fn roots
Proof
  strip_tac >> strip_tac >>
  `x IN roots` by
    (drule_all mssa_derived_definition >> simp[is_pointer_preserving_op_def]) >>
  `x IN ptr_roots P fn` by metis_tac[SUBSET_DEF] >>
  fs[ptr_roots_def, alloca_roots_def] >>
  rename1 `inst_output root_inst = SOME x` >>
  `root_inst = i` by metis_tac[inst_output_member, fn_insts_MEM,
                               ssa_form_output_unique] >> fs[]
QED

Triviality ao_scalar_read_outside:
  o2_ptr_ok P fn /\ FINITE roots /\ roots SUBSET ptr_roots P fn /\
  MEM i (fn_insts fn) /\
  MEM i.inst_opcode [ISZERO; SHL; SHR; SAR; SIGNEXTEND; Exp; XOR; AND; MUL; Div; SDIV; OR] /\
  MEM (Var x) i.inst_operands ==>
  x NOTIN pointer_derived_vars fn roots
Proof
  strip_tac >> strip_tac >>
  `pointer_derived_vars fn roots SUBSET fn_pv P fn` by
    (simp[fn_pv_def] >> irule pointer_derived_vars_mono >> simp[FINITE_ptr_roots]) >>
  `x IN fn_pv P fn` by metis_tac[SUBSET_DEF] >>
  `ptr_addr_only x i` by
    (mp_tac (Q.INST [`P` |-> `P`, `fn` |-> `fn`, `inst` |-> `i`, `v` |-> `x`]
      o2_ptr_ok_addr_only_at_entry) >> fs[is_pointer_preserving_op_def]) >>
  fs[MEM] >> qpat_x_assum `ptr_addr_only x i` mp_tac >>
  qpat_x_assum `i.inst_opcode = _` (fn th =>
    simp[ptr_addr_only_def, memLocDefsTheory.mem_write_ops_def,
         memLocDefsTheory.mem_read_ops_def, th])
QED

Triviality ao_early_reader_visit_identity:
  ssa_form fn /\ x.inst_opcode = ISZERO /\ w = x with inst_opcode := ASSIGN /\
  ao_flipped_reader fn D x w ==>
  LAST (ao_visit_out fn h lbl idx fr w) = w
Proof
  rpt strip_tac >> gvs[instruction_component_equality] >>
  qabbrev_tac `targets = ao_compute_iszero_targets (fn_insts ^offsets)` >>
  `!iso_ops. ALOOKUP (ao_compute_iszero_targets (fn_insts ^offsets)) v = SOME iso_ops ==> F` by
    (qx_gen_tac `iso_ops` >> strip_tac >>
     `iso_ops <> [] /\ LAST iso_ops = Var v` by
       metis_tac[ao_compute_iszero_targets_endpoint] >>
     `1 < LENGTH iso_ops` by
       metis_tac[ao_compute_iszero_targets_min_length] >>
     `?k. LENGTH iso_ops = SUC (SUC k)` by
       (qexists_tac `LENGTH iso_ops - 2` >> decide_tac) >>
     `EL (SUC k) iso_ops = Var v` by
       (drule LAST_EL >> simp[]) >>
     `SUC k < LENGTH iso_ops` by simp[] >>
     drule_all ao_compute_iszero_targets_adjacent >> strip_tac >>
     `fn_insts ^offsets = MAP ao_handle_offset_inst (fn_insts fn)` by
       simp[ao_offset_function_insts] >>
     fs[MEM_MAP] >> gvs[ao_handle_offset_inst_shape] >>
     rename1 `(ao_handle_offset_inst writer).inst_opcode = ISZERO` >>
     `writer = c` by metis_tac[fn_insts_MEM, ssa_form_output_unique, MEM] >>
     `c.inst_opcode <> ADD /\ c.inst_opcode <> ISZERO` by fs[is_comparator_def] >>
     gvs[ao_handle_offset_inst_def]) >>
  `ALOOKUP targets v = NONE` by
    (fs[Abbr `targets`] >> metis_tac[optionTheory.option_CASES]) >>
  `ALOOKUP (ao_live_targets (dfg_build_function h) targets) v = NONE` by
    fs[alistTheory.ALOOKUP_FAILS, ao_live_targets_def, MEM_FILTER] >>
  simp[ao_compute_fn_iszero_targets_def, GSYM (Abbr `targets`),
       ao_resolve_iszero_inst_def, ao_resolve_iszero_op_def,
       ao_transform_inst_def, LET_THM]
QED

Theorem ao_image_iszero_assign_operands:
  ssa_form fn /\ ao_image fn D i j /\
  i.inst_opcode = ISZERO /\ j.inst_opcode = ASSIGN ==>
  j.inst_operands = i.inst_operands
Proof
  simp_tac bool_ss [ao_image_def] >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qpat_x_assum `?h lbl idx fr _. _`
    (REPEAT_TCL CHOOSE_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  `ao_handle_offset_inst i = i` by simp[ao_handle_offset_inst_def] >>
  qpat_x_assum `ao_handle_offset_inst i = i` SUBST_ALL_TAC >>
  `LAST (ao_visit_out fn h lbl idx fr w) = w` by
    (Cases_on `w = i`
     >- (`!ts xs. MAP (ao_resolve_iszero_op ts ISZERO) xs = xs` by
           (gen_tac >> Induct >> simp[algebraicOptIszeroPreservationProofsTheory.ao_resolve_iszero_self]) >>
         `!ts. ao_resolve_iszero_inst ts i = i` by
           simp[ao_resolve_iszero_inst_def, instruction_component_equality] >>
         `ao_pre_flip_inst i = i /\ ao_post_flip_inst i = i` by
           (simp[ao_pre_flip_inst_def, ao_post_flip_inst_def, is_comparator_def] >>
            rpt (BasicProvers.TOP_CASE_TAC >> simp[])) >>
         simp[ao_transform_inst_def, ao_opt_producer_def, ao_peephole_inst_def,
              ao_post_flip_result_def, LET_THM] >> Cases_on `i.inst_outputs` >> simp[]) >>
     `w = i with inst_opcode := ASSIGN` by gvs[] >>
     mp_tac (Q.INST [`x` |-> `i`] ao_early_reader_visit_identity) >> asm_rewrite_tac[]) >>
  `z.inst_operands = i.inst_operands /\ ~is_comparator z.inst_opcode` by
    (qpat_x_assum `ao_flipped_reader fn D (LAST _) z \/ _` mp_tac >>
     qpat_assum `ao_flipped_reader fn D i w` mp_tac >>
     rpt strip_tac >> gvs[is_comparator_def]) >>
  drule (cj 2 ao_post_flip_cmp_inst_operands) >> simp[]
QED

Theorem ao_image_readers:
  ssa_form fn /\ ^pointer_names /\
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
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) ASSUME_TAC)) >>
  `D SUBSET set (fn_ir_vars fn)` by metis_tac[ao_derived_ir_vars] >>
  `!v ch. MEM (v,ch) (ao_compute_iszero_targets (fn_insts fn)) ==>
     EVERY (\op. !x. x IN D ==> op <> Var x) ch` by
    (match_mp_tac (BETA_RULE (Q.INST
       [`P` |-> `\op. !x. x IN D ==> op <> Var x`]
       ao_compute_iszero_targets_member_property)) >>
     simp[EVERY_MEM] >> rpt strip_tac >>
     metis_tac[ao_iszero_output_outside, ao_scalar_read_outside, MEM]) >>
  `!bs. fn_insts_blocks (MAP (\bb. bb with bb_instructions :=
       MAP ao_handle_offset_inst bb.bb_instructions) bs) =
       MAP ao_handle_offset_inst (fn_insts_blocks bs)` by
    (Induct >> simp[fn_insts_blocks_def]) >>
  `ao_compute_fn_iszero_targets ^offsets =
    ao_compute_iszero_targets (fn_insts fn)` by
    simp[ao_compute_fn_iszero_targets_def, fn_insts_def,
         ao_compute_iszero_targets_offset] >>
  `!h v ch x. ALOOKUP (ao_live_targets (dfg_build_function h)
      (ao_compute_fn_iszero_targets ^offsets)) v = SOME ch /\ x IN D ==>
      ~MEM (Var x) ch` by
    (rpt strip_tac >>
     drule alistTheory.ALOOKUP_MEM >> strip_tac >>
     `MEM (v,ch) (ao_compute_iszero_targets (fn_insts fn))` by
       metis_tac[SIMP_RULE (srw_ss()) [SUBSET_DEF] ao_live_targets_subset] >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  `!i j x. MEM i (fn_insts fn) /\ ao_image fn D i j /\
           x IN D /\ MEM (Var x) j.inst_operands ==>
           MEM (Var x) i.inst_operands` by
    (qpat_x_assum `ao_comparator_arm_aligned D fn` kall_tac >>
     rpt strip_tac >>
     qpat_x_assum `ao_image fn D i j` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (REPEAT_TCL CHOOSE_THEN
        (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) o REWRITE_RULE [ao_image_def]) >>
     rename1 `y = LAST (ao_visit_out fn h lbl idx fr w)` >>
     `MEM (Var x) z.inst_operands` by
       metis_tac[SIMP_RULE (srw_ss()) [EXTENSION]
         (CONJUNCT1 ao_post_flip_cmp_inst_operands)] >>
     `MEM (Var x) y.inst_operands` by
       (qpat_x_assum `ao_flipped_reader fn D y z \/ _` mp_tac >>
        rpt strip_tac >> fs[] >> metis_tac[SUBSET_DEF]) >>
     qabbrev_tac `live = ao_live_targets (dfg_build_function h)
       (ao_compute_fn_iszero_targets ^offsets)` >>
     qabbrev_tac `dfg = dfg_build_function
       (ao_put w.inst_id [ao_resolve_iszero_inst live w] h)` >>
     `MEM y (ao_transform_inst dfg (range_analyze fn) lbl idx live fr w)` by
       metis_tac[ao_transform_inst_nonempty,rich_listTheory.LAST_MEM] >>
     qpat_x_assum `D = pointer_derived_vars fn roots` kall_tac >>
     `MEM (Var x) w.inst_operands` by
       (mp_tac (Q.INST [`V` |-> `set (inst_uses w) UNION (UNIV DIFF D)`,
          `inst` |-> `w`, `targets` |-> `live`, `dfg` |-> `dfg`,
          `ra` |-> `range_analyze fn`, `fr` |-> `fr`,
          `lbl` |-> `lbl`, `idx` |-> `idx`] ao_transform_inst_support) >>
        simp[SUBSET_DEF,inst_uses_def,MEM_operand_vars_eq_Var] >>
        impl_tac >- (simp[Abbr`live`] >> metis_tac[]) >>
        disch_then (qspec_then `y` mp_tac) >> simp[] >>
        disch_then (qspec_then `x` mp_tac) >> simp[] >>
        metis_tac[SUBSET_DEF]) >>
     `MEM (Var x) (ao_handle_offset_inst i).inst_operands` by
       (qpat_x_assum `ao_flipped_reader fn D (ao_handle_offset_inst i) w` mp_tac >>
        rpt strip_tac >> fs[] >> metis_tac[SUBSET_DEF]) >>
     metis_tac[ao_handle_offset_inst_shape,inst_uses_def,MEM_operand_vars_eq_Var]) >>
  conj_tac >- metis_tac[] >>
  rpt gen_tac >> strip_tac >>
  `MEM (Var w) i.inst_operands` by metis_tac[] >>
  `set j.inst_outputs SUBSET set i.inst_outputs` by
    (qpat_x_assum `ao_image fn D i j` (assume_tac o CONJUNCT1 o
       CONJUNCT2 o REWRITE_RULE [ao_image_def]) >> simp[]) >>
  simp[] >> Cases_on `is_pointer_preserving_op i.inst_opcode` >> simp[] >>
  Cases_on `is_comparator i.inst_opcode`
  >- (qpat_x_assum `ao_comparator_arm_aligned D fn`
        (mp_tac o Q.SPECL [`i`,`j`,`w`] o CONJUNCT2) >> simp[]) >>
  qpat_x_assum `ao_comparator_arm_aligned D fn` kall_tac >>
  `w IN fn_pv P fn` by
    (`D SUBSET fn_pv P fn` by
       (simp[fn_pv_def] >> irule pointer_derived_vars_mono >> simp[FINITE_ptr_roots]) >>
     metis_tac[SUBSET_DEF]) >>
  `i.inst_opcode = INVOKE \/ i.inst_opcode = SETFMP \/ ptr_addr_only w i` by
    (Cases_on `i.inst_opcode = INVOKE` >> simp[] >>
     Cases_on `i.inst_opcode = SETFMP` >> simp[] >>
     mp_tac (Q.INST [`P` |-> `P`, `fn` |-> `fn`, `inst` |-> `i`, `v` |-> `w`]
       o2_ptr_ok_addr_only_at_entry) >> fs[is_comparator_def]) >>
  `~MEM i.inst_opcode [ASSERT; SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB;
      XOR; AND; MUL; Div; SDIV; Mod; SMOD; OR; EQ; GT; LT; SGT; SLT;
      ISZERO; BALANCE; EXTCODESIZE]` by
    (simp[] >> rpt strip_tac >>
     qpat_x_assum `ptr_addr_only w i` mp_tac >>
     qpat_x_assum `i.inst_opcode = _` (fn th =>
       simp[th, ptr_addr_only_def, memLocDefsTheory.mem_read_ops_def,
            memLocDefsTheory.mem_write_ops_def])) >>
  qpat_x_assum `ao_image fn D i j` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (REPEAT_TCL CHOOSE_THEN
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) o REWRITE_RULE [ao_image_def]) >>
  rename1 `y = LAST (ao_visit_out fn h lbl idx fr v)` >>
  `v = i` by
    (qpat_x_assum `ao_flipped_reader fn D (ao_handle_offset_inst i) v` mp_tac >>
     fs[MEM,ao_handle_offset_inst_def]) >>
  `y.inst_opcode = i.inst_opcode` by
    (qpat_x_assum `y = LAST (ao_visit_out fn h lbl idx fr v)` SUBST1_TAC >>
     fs[ao_transform_inst_residual_singleton, ao_resolve_iszero_inst_fields, MEM]) >>
  `z = y` by
    (qpat_x_assum `ao_flipped_reader fn D y z \/ _` mp_tac >> fs[MEM]) >>
  metis_tac[ao_post_flip_cmp_inst_operands]
QED

(* Backward, the opcodes restore_window_geometry_insert lists, but for JMP, JNZ
   and DJMP, which ao_image_terminator covers, and PHI: an image that has one
   took it from its source.  At the visit the giver is
   ao_transform_inst_protected_origin with these opcodes in its list, for every
   h; no other step makes one.  Forward, the two ends of a window: a DALLOCA
   stays one, and a SETFMP of a name of D keeps its operand, since no output of
   an ISZERO is in D. *)
Theorem ao_image_window_opcode:
  inst_wf i /\ ao_image fn D i j ==>
  (MEM j.inst_opcode
     [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2;
      INVOKE; RET; DRET; RETFMP; SETFMP; GETFMP; MEMTOP; PHI] ==>
   i.inst_opcode = j.inst_opcode) /\
  (i.inst_opcode = DALLOCA ==> j.inst_opcode = DALLOCA) /\
  !w. ssa_form fn /\ ^pointer_names /\ w IN D /\
      i.inst_opcode = SETFMP /\ i.inst_operands = [Var w] ==>
      j.inst_opcode = SETFMP /\ j.inst_operands = [Var w]
Proof
  simp_tac bool_ss [ao_image_def] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
      (qx_choosel_then [`h`,`lbl`,`idx`,`fr`,`pre`,`post`]
        (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))) >>
  qabbrev_tac `ts = ao_live_targets (dfg_build_function h)
    (ao_compute_fn_iszero_targets ^offsets)` >>
  qabbrev_tac `d = dfg_build_function
    (ao_put pre.inst_id [ao_resolve_iszero_inst ts pre] h)` >>
  qabbrev_tac `mid = LAST (ao_transform_inst d (range_analyze fn) lbl idx ts fr pre)` >>
  qabbrev_tac `off = ao_handle_offset_inst i` >>
  `inst_wf off` by simp[Abbr `off`,algebraicOptMainShapeProofsTheory.ao_handle_offset_inst_wf] >>
  conj_tac
  >- (strip_tac >>
      `~is_comparator j.inst_opcode` by fs[MEM,is_comparator_def] >>
      `j = post` by metis_tac[ao_post_flip_cmp_inst_operands] >>
      `post = mid` by
        (qpat_x_assum `ao_flipped_reader fn D mid post \/ _` mp_tac >>
         rw[MEM,is_comparator_def] >> fs[MEM,flip_comparison_opcode_def]) >>
      `inst_wf pre` by
        (qpat_x_assum `ao_flipped_reader fn D off pre` mp_tac >> strip_tac >> fs[inst_wf_def]) >>
      `mid.inst_opcode = pre.inst_opcode` by
        (`MEM mid (ao_transform_inst d (range_analyze fn) lbl idx ts fr pre)` by
           simp[Abbr `mid`,ao_transform_inst_nonempty,rich_listTheory.MEM_LAST_NOT_NIL] >>
         `mid = ao_resolve_iszero_inst ts pre` by
           (irule ao_transform_inst_protected_origin >> fs[MEM] >> metis_tac[]) >>
         simp[ao_resolve_iszero_inst_fields]) >>
      `pre = off` by
        (qpat_x_assum `ao_flipped_reader fn D off pre` mp_tac >>
         strip_tac >> fs[MEM]) >>
      fs[MEM,Abbr `off`] >> metis_tac[offset_inst_opcode_absence]) >>
  `MEM i.inst_opcode [DALLOCA;SETFMP] ==> j = ao_resolve_iszero_inst ts i` by
    (strip_tac >>
     `off = i` by fs[Abbr `off`,MEM,ao_handle_offset_inst_def] >>
     `pre = i` by
       (qpat_x_assum `ao_flipped_reader fn D off pre` mp_tac >>
        strip_tac >> gvs[MEM]) >>
     `mid = ao_resolve_iszero_inst ts i` by
       fs[Abbr `mid`,MEM,ao_transform_inst_residual_singleton] >>
     `post = mid /\ ~is_comparator mid.inst_opcode` by
       (qpat_x_assum `ao_flipped_reader fn D mid post \/ _` mp_tac >>
        gvs[MEM,is_comparator_def,ao_resolve_iszero_inst_fields]) >>
     metis_tac[ao_post_flip_cmp_inst_operands]) >>
  conj_tac >- metis_tac[MEM,ao_resolve_iszero_inst_fields] >>
  rpt strip_tac >>
  `EVERY (\x. x.inst_opcode = ISZERO ==> EVERY ($<> (Var w)) x.inst_operands /\
         EVERY (($<> (Var w)) o Var) x.inst_outputs) (fn_insts fn)` by
    (simp[EVERY_MEM,combinTheory.o_DEF] >>
     metis_tac[ao_iszero_output_outside,SIMP_RULE bool_ss [MEM] ao_scalar_read_outside]) >>
  `ALOOKUP ts w = NONE` by
    (Cases_on `ALOOKUP ts w` >> simp[] >>
     `set ts SUBSET set (ao_compute_iszero_targets (fn_insts fn))` by
       simp[Abbr `ts`,ao_compute_fn_iszero_targets_def,fn_insts_def,
            ao_offset_blocks_insts,ao_compute_iszero_targets_offset,ao_live_targets_subset] >>
     `MEM (w,x) (ao_compute_iszero_targets (fn_insts fn))` by metis_tac[alistTheory.ALOOKUP_MEM,SUBSET_DEF] >>
     `EVERY ($<> (Var w)) x` by metis_tac[ao_compute_iszero_targets_member_property] >>
     fs[EVERY_MEM] >> metis_tac[ao_compute_iszero_targets_member_chain,
                              rich_listTheory.MEM_LAST_NOT_NIL]) >>
  `j = ao_resolve_iszero_inst ts i` by fs[MEM] >>
  simp[ao_resolve_iszero_inst_fields,ao_resolve_iszero_inst_def,ao_resolve_iszero_op_def]
QED

(* A terminator's image keeps the opcode and the successors.  The label
   condition is the one ao_compute_iszero_targets_no_labels asks, so that no
   chain puts a label among the operands; o1_fn_shape_at ShapeO2 gives it. *)
Theorem ao_image_terminator:
  EVERY o2UnitShapeDefs$o2_label_positions_ok (fn_insts fn) /\
  ao_image fn D i j /\ is_terminator i.inst_opcode ==>
  j.inst_opcode = i.inst_opcode /\ get_successors j = get_successors i
Proof
  simp_tac bool_ss [ao_image_def] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (qx_choosel_then [`h`,`lbl`,`idx`,`fr`,`pre`,`post`]
        (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) ASSUME_TAC)) >>
  qabbrev_tac `ts = ao_live_targets (dfg_build_function h)
    (ao_compute_fn_iszero_targets ^offsets)` >>
  qabbrev_tac `d = dfg_build_function
    (ao_put pre.inst_id [ao_resolve_iszero_inst ts pre] h)` >>
  qabbrev_tac `mid = LAST (ao_transform_inst d (range_analyze fn) lbl idx ts fr pre)` >>
  `i.inst_opcode <> ADD /\ i.inst_opcode <> ISZERO /\ i.inst_opcode <> ASSERT /\
   ~is_comparator i.inst_opcode` by
    (qpat_assum `is_terminator i.inst_opcode` mp_tac >>
     Cases_on `i.inst_opcode` >> fs[is_terminator_def,is_comparator_def]) >>
  `pre = i` by
    (qpat_x_assum `ao_flipped_reader fn D (ao_handle_offset_inst i) pre` mp_tac >>
     simp[ao_handle_offset_inst_def]) >>
  `mid = ao_resolve_iszero_inst ts i` by fs[Abbr `mid`,ao_transform_inst_control_owner] >>
  `mid.inst_opcode = i.inst_opcode` by simp[ao_resolve_iszero_inst_fields] >>
  `post = mid` by
    (qpat_x_assum `ao_flipped_reader fn D mid post \/ _` mp_tac >> gvs[]) >>
  `j = mid` by metis_tac[ao_post_flip_cmp_inst_operands] >>
  `set ts SUBSET set (ao_compute_iszero_targets (fn_insts fn))` by
    simp[Abbr `ts`,ao_compute_fn_iszero_targets_def,fn_insts_def,
         algebraicOptMainShapeProofsTheory.ao_offset_blocks_insts,
         algebraicOptChainProofsTheory.ao_compute_iszero_targets_offset,
         algebraicOptChainProofsTheory.ao_live_targets_subset] >>
  `!v chain op. ALOOKUP ts v = SOME chain /\ MEM op chain ==> ~is_label_operand op` by
    metis_tac[algebraicOptMainShapeProofsTheory.ao_compute_iszero_targets_no_labels] >>
  metis_tac[ao_resolve_iszero_inst_successors]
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
   roots are roots of the pointer row.  The rule itself stays folded. *)
Theorem ao_comparator_arm_aligned_window:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ ^pointer_names ==>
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

(* The fold of ao_visit between two visits, with the places in rest to come.
   Each block of g is one chunk for each instruction of fn's block, in order:
   insertions, then one instruction with the source's id.  At a place to come
   that is the offset-converted instruction, or what an earlier flip made of
   it; at a visited place it is the image but for the last comparator flip.  An
   insertion reads a name of D only if the source of its chunk does.  The
   supply covers fn and g, so the names of the next visit are new to both. *)
Definition ao_fold_aligned_def:
  ao_fold_aligned fn (D:string set) (rest:(string # num # num) list) g supply <=>
    fn_inst_ids_distinct g /\ ir_supply_inst_ok supply /\
    ir_supply_covers_fn supply fn /\ ir_supply_covers_fn supply g /\
    LIST_REL (\b0 b.
      b.bb_label = b0.bb_label /\
      ?chunks.
        b.bb_instructions = FLAT chunks /\
        LIST_REL (\i chunk.
          ?front j.
            chunk = front ++ [j] /\ EVERY (ao_inserted fn D) front /\
            EVERY (\x. x.inst_opcode = ISZERO ==> LENGTH x.inst_operands = 1) front /\
            (!x w. MEM x front /\ w IN D /\ MEM (Var w) x.inst_operands ==>
                   MEM (Var w) i.inst_operands) /\
            (if MEM i.inst_id (MAP (SND o SND) rest) then
               ao_flipped_reader fn D (ao_handle_offset_inst i) j
             else ao_image_by I fn D i j))
          b0.bb_instructions chunks)
      fn.fn_blocks g.fn_blocks
End

(* Before the first visit: every chunk is the offset-converted instruction. *)
Theorem ao_fold_aligned_start:
  wf_function fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s ==>
  ao_fold_aligned fn D (ao_places ^offsets) ^offsets s
Proof
  strip_tac >>
  simp[ao_fold_aligned_def, LIST_REL_MAP2] >> rpt conj_tac
  >- (`wf_function ^offsets` by
        (irule algebraicOptOffsetProofsTheory.ao_offset_function_well_formed >>
         qexists_tac `fn` >> simp[]) >> fs[wf_function_def])
  >- (irule algebraicOptOffsetProofsTheory.ao_offset_function_coverage >>
      qexists_tac `fn` >> simp[]) >>
  irule LIST_REL_refl >> simp[] >> rpt strip_tac >>
  qexists_tac `MAP (\i. [ao_handle_offset_inst i]) x.bb_instructions` >>
  simp[LIST_REL_MAP2, ao_places_ids,
       algebraicOptMainShapeProofsTheory.ao_offset_blocks_insts, fn_insts_def,
       MAP_MAP_o, combinTheory.o_DEF, ao_handle_offset_inst_shape] >>
  `!xs. FLAT (MAP (\i. [ao_handle_offset_inst i]) xs) = MAP ao_handle_offset_inst xs` by
    (Induct >> simp[]) >>
  simp[] >> irule LIST_REL_refl >> simp[] >> rpt strip_tac >>
  rename1 `MEM i x.bb_instructions` >> `MEM i (fn_insts_blocks fn.fn_blocks)` by
    (simp[unitShapeDefsTheory.MEM_fn_insts_blocks_iff] >> qexists_tac `x` >> simp[]) >>
  disj1_tac >> simp[MEM_MAP] >> qexists_tac `i` >> simp[]
QED

(* One visit, at the instruction inst of g. *)
val visit_step = ``
  ao_fold_aligned fn D ((lbl,idx,id)::rest) g supply /\
  ao_places ^offsets = visited ++ (lbl,idx,id)::rest /\
  FIND (\i. i.inst_id = id) (fn_insts g) = SOME inst /\
  ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets ^offsets)
    (g,supply) (lbl,idx,id) = (g',supply')``;

Triviality ao_visit_cover_alloc:
  ao_alloc_fresh s = (fr,t) /\ ir_supply_covers_fn s f ==>
  ir_supply_covers_fn t f /\ ^(subst [``fn:ir_function`` |-> ``f:ir_function``] fresh_names)
Proof
  strip_tac >> drule_then strip_assume_tac
    algebraicOptSupplyProofsTheory.ao_alloc_fresh_props >>
  conj_tac
  >- (fs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM] >>
      rpt strip_tac >> res_tac >> decide_tac) >>
  asm_simp_tac bool_ss [] >> gen_tac >>
  drule_then (qspec_then `tag` SUBST1_TAC) algebraicOptSupplyProofsTheory.ao_alloc_fresh_tags >>
  Cases_on `tag = "iz"` >> fs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM] >>
  rpt strip_tac >> res_tac >> decide_tac
QED

Triviality ao_visit_layout_front:
  ao_rewrite_layout inst fr out ==>
  ?front last.
    out = front ++ [last] /\ last.inst_id = inst.inst_id /\
    last.inst_outputs = inst.inst_outputs /\
    EVERY (\j. (?tag. j.inst_id = FST (fr tag) /\
                       j.inst_outputs = [SND (fr tag)])) front
Proof
  simp[ao_rewrite_layout_def, MAP_EQ_CONS] >> rpt strip_tac >> gvs[] >>
  simp[] >> metis_tac[]
QED

Triviality ao_visit_resolved_operands:
  MEM op (ao_resolve_iszero_inst targets inst).inst_operands ==>
  MEM op inst.inst_operands \/
  ?k ch. ALOOKUP targets k = SOME ch /\ MEM op ch
Proof
  simp[ao_resolve_iszero_inst_def, MEM_MAP] >> strip_tac >>
  Cases_on `y` >> gvs[ao_resolve_iszero_op_def] >>
  rpt CASE_TAC >> gvs[] >> disj2_tac >> goal_assum (drule_at Any) >>
  irule EL_MEM >> decide_tac
QED

Triviality ao_visit_transform_labels:
  set (inst_ir_labels inst) SUBSET labels /\
  (!k ch l. ALOOKUP targets k = SOME ch /\ MEM (Label l) ch ==> l IN labels) /\
  MEM j (ao_transform_inst dfg ra lbl idx targets fr inst) ==>
  set (inst_ir_labels j) SUBSET labels
Proof
  strip_tac >> qabbrev_tac `r = ao_resolve_iszero_inst targets inst` >>
  `set (inst_ir_labels r) SUBSET labels` by
    (simp[inst_ir_labels_def, MEM_operand_ir_labels, SUBSET_DEF] >>
     metis_tac[ao_visit_resolved_operands, inst_ir_labels_def,
               MEM_operand_ir_labels, SUBSET_DEF]) >>
  `ao_resolve_iszero_inst [] r = r` by
    (`ao_resolve_iszero_op [] r.inst_opcode = I` by
       (simp[FUN_EQ_THM] >> Cases >> simp[ao_resolve_iszero_op_def]) >> simp[ao_resolve_iszero_inst_def, MAP_ID_I]) >>
  `MEM j (ao_transform_inst dfg ra lbl idx [] fr r)` by
    fs[ao_transform_inst_def, Abbr `r`] >>
  drule_then assume_tac (SIMP_RULE (srw_ss()) []
    (Q.INST [`targets` |-> `[]`] ao_transform_inst_labels)) >>
  metis_tac[SUBSET_TRANS]
QED

Triviality ao_visit_front_unchanged:
  EVERY (ao_inserted fn D) front /\ MEM id (fn_ir_inst_ids fn) ==>
  FLAT (MAP (\j. if j.inst_id = id then out else [j]) front) = front
Proof
  Induct_on `front` >> simp[ao_inserted_def] >> metis_tac[]
QED

Triviality ao_visit_inst_labels_subset:
  MEM inst (fn_insts f) ==>
  set (inst_ir_labels inst) SUBSET set (fn_ir_labels f)
Proof
  simp[SUBSET_DEF, fn_ir_labels_def, block_ir_labels_def, MEM_FLAT, MEM_MAP,
       PULL_EXISTS] >> metis_tac[venomFnInstsProofsTheory.fn_insts_mem_block]
QED

Triviality ao_visit_live_property:
  EVERY (\i. i.inst_opcode = ISZERO ==>
    EVERY P i.inst_operands /\ EVERY (P o Var) i.inst_outputs) (fn_insts f) ==>
  !v ch. ALOOKUP (ao_live_targets dfg (ao_compute_fn_iszero_targets f)) v = SOME ch ==>
    EVERY P ch
Proof
  disch_then (mp_tac o MATCH_MP
    algebraicOptMainShapeProofsTheory.ao_compute_iszero_targets_member_property) >>
  simp[ao_live_targets_def, ao_compute_fn_iszero_targets_def] >>
  metis_tac[alistTheory.ALOOKUP_MEM, MEM_FILTER]
QED

Triviality ao_visit_supply:
  ir_supply_inst_ok supply /\ ir_supply_covers_fn supply fn /\
  ir_supply_covers_fn supply g /\ ir_supply_covers_fn t fn /\
  ir_supply_covers_fn t g /\ ao_alloc_fresh supply = (fr,t) /\
  MEM inst (fn_insts g) /\ out = ao_visit_out fn g lbl idx fr inst ==>
  EVERY (\j. set (inst_ir_vars j) SUBSET set t.irs_used_vars) out /\
  EVERY (\j. set (inst_ir_labels j) SUBSET set t.irs_used_labels) out
Proof
  strip_tac >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function g) (ao_compute_fn_iszero_targets ^offsets)` >>
  `set (inst_ir_vars inst) SUBSET set supply.irs_used_vars` by
    metis_tac[algebraicOptCmpCoherenceProofsTheory.ao_cmp_covered_inst_vars] >>
  `!v ch op. ALOOKUP live v = SOME ch /\ MEM op ch ==>
      set (operand_vars [op]) SUBSET set supply.irs_used_vars` by
    (mp_tac (BETA_RULE (Q.INST [`P` |-> `\op. set (operand_vars [op]) SUBSET set supply.irs_used_vars`,
          `f` |-> `^offsets`, `dfg` |-> `dfg_build_function g`] ao_visit_live_property)) >>
     impl_tac
     >- (mp_tac (Q.SPECL [`fn`,`^offsets`,`supply`]
           algebraicOptMainShapeProofsTheory.ao_offset_function_vars) >>
         simp[EVERY_MEM, inst_ir_vars_def, UNION_SUBSET, combinTheory.o_DEF] >>
         rewrite_tac[inst_uses_def] >>
         pure_once_rewrite_tac[ao_operand_support] >>
         simp[EVERY_MEM, operand_vars_def, operand_var_def, SUBSET_DEF] >> metis_tac[]) >>
     qpat_assum `Abbrev (live = _)` (PURE_REWRITE_TAC o single o GSYM o
       REWRITE_RULE [markerTheory.Abbrev_def]) >>
     simp[EVERY_MEM] >> metis_tac[]) >>
  conj_tac
  >- (qpat_x_assum `out = _` SUBST1_TAC >>
      qpat_assum `Abbrev (live = _)` (PURE_REWRITE_TAC o single o GSYM o
        REWRITE_RULE [markerTheory.Abbrev_def]) >>
      irule algebraicOptMainShapeProofsTheory.ao_transform_inst_supply_vars >>
      metis_tac[]) >>
  `set (inst_ir_labels inst) SUBSET set t.irs_used_labels` by
    (drule ao_visit_inst_labels_subset >> fs[ir_supply_covers_fn_def, list_subset_def,
       EVERY_MEM, SUBSET_DEF] >> metis_tac[]) >>
  `fn_ir_labels ^offsets = fn_ir_labels fn` by
    simp[algebraicOptMainShapeProofsTheory.ao_offset_function_label_list] >>
  `!v ch l. ALOOKUP live v = SOME ch /\ MEM (Label l) ch ==> MEM l t.irs_used_labels` by
    (mp_tac (BETA_RULE (Q.INST [`P` |-> `\op. !l. op = Label l ==> MEM l t.irs_used_labels`,
          `f` |-> `^offsets`, `dfg` |-> `dfg_build_function g`] ao_visit_live_property)) >>
     impl_tac >- (simp[EVERY_MEM] >> rpt strip_tac >>
       drule ao_visit_inst_labels_subset >>
       fs[inst_ir_labels_def, MEM_operand_ir_labels, SUBSET_DEF, ir_supply_covers_fn_def,
          list_subset_def, EVERY_MEM] >> metis_tac[]) >>
     simp[GSYM (REWRITE_RULE [markerTheory.Abbrev_def]
       (ASSUME ``Abbrev (live = ao_live_targets (dfg_build_function g)
                       (ao_compute_fn_iszero_targets ^offsets))``)), EVERY_MEM] >>
     metis_tac[]) >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  qpat_x_assum `out = _` (SUBST_ALL_TAC) >>
  qpat_assum `Abbrev (live = _)` (RULE_ASSUM_TAC o PURE_REWRITE_RULE o single o GSYM o
    REWRITE_RULE [markerTheory.Abbrev_def]) >>
  drule ao_visit_transform_labels >> metis_tac[]
QED

Triviality ao_visit_numeric_front:
  ~is_comparator inst.inst_opcode ==>
  EVERY (\u. MEM u.inst_opcode [NOT; XOR])
    (FRONT (ao_transform_inst dfg ra lbl idx targets fr inst))
Proof
  `!xs. FRONT (ao_post_flip_result xs) = FRONT xs` by
    (ho_match_mp_tac ao_post_flip_result_ind >> simp[ao_post_flip_result_def, FRONT_DEF] >>
     rpt strip_tac >> Cases_on `rest` >> fs[ao_post_flip_result_def, FRONT_DEF]) >>
  strip_tac >> simp_tac bool_ss [ao_transform_inst_def, LET_THM] >>
  qabbrev_tac `r = ao_resolve_iszero_inst targets inst` >>
  `~is_comparator r.inst_opcode` by simp[Abbr `r`, ao_resolve_iszero_inst_fields] >>
  rpt (IF_CASES_TAC >> simp[FRONT_DEF]) >> Cases_on `ao_opt_producer dfg r` >> simp[]
  >- (qabbrev_tac `i = ao_pre_flip_inst r` >>
      `~is_comparator i.inst_opcode` by simp[Abbr `i`, ao_pre_flip_inst_shape] >>
      Cases_on `i.inst_opcode` >> fs[is_comparator_def, ao_peephole_inst_def] >>
      simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def, ao_opt_addsub_def,
           ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def, ao_opt_eq_def, FRONT_DEF] >>
      rpt ((IF_CASES_TAC ORELSE BasicProvers.TOP_CASE_TAC ORELSE pairarg_tac) >>
           simp[FRONT_DEF])) >>
  drule_then strip_assume_tac ao_opt_producer_shape >> simp[FRONT_DEF]
QED

Triviality ao_visit_read_origin:
  ssa_form fn /\ ^pointer_names /\ ^fresh_names /\
  ao_flipped_reader fn D (ao_handle_offset_inst i) inst /\
  MEM x (ao_visit_out fn g lbl idx fr inst) /\ w IN D /\
  MEM (Var w) x.inst_operands ==> MEM (Var w) i.inst_operands
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `D SUBSET set (fn_ir_vars fn)` by metis_tac[ao_derived_ir_vars] >>
  `ao_compute_fn_iszero_targets ^offsets = ao_compute_fn_iszero_targets fn` by
    simp[ao_compute_fn_iszero_targets_def, ao_compute_iszero_targets_offset,
         MATCH_MP ao_offset_function_insts (REFL ``^offsets``)] >>
  qpat_x_assum `ao_compute_fn_iszero_targets _ = _` SUBST_ALL_TAC >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function g) (ao_compute_fn_iszero_targets fn)` >>
  `!k ch. ALOOKUP live k = SOME ch ==> ~MEM (Var w) ch` by
    (mp_tac (BETA_RULE (Q.INST [`P` |-> `\op. op <> Var w`, `f` |-> `fn`,
       `dfg` |-> `dfg_build_function g`] ao_visit_live_property)) >>
     impl_tac >- (simp[EVERY_MEM] >> rpt strip_tac >>
        metis_tac[ao_scalar_read_outside, ao_iszero_output_outside, MEM]) >>
     fs[Abbr `live`, EVERY_MEM] >> metis_tac[]) >>
  qabbrev_tac `dfg = dfg_build_function (ao_put inst.inst_id [ao_resolve_iszero_inst live inst] g)` >>
  `MEM x (ao_transform_inst dfg (range_analyze fn) lbl idx live fr inst)` by
    simp[Abbr `dfg`, Abbr `live`] >>
  `MEM (Var w) inst.inst_operands` by
    (mp_tac (Q.INST [`V` |-> `set (inst_uses inst) UNION (UNIV DELETE w)`,
       `ra` |-> `range_analyze fn`, `targets` |-> `live`, `dfg` |-> `dfg`] ao_transform_inst_support) >>
     simp[SUBSET_DEF, inst_uses_def, MEM_operand_vars_eq_Var] >>
     impl_tac >- metis_tac[] >>
     disch_then (qspec_then `x` mp_tac) >> simp[] >> metis_tac[SUBSET_DEF]) >>
  `MEM (Var w) (ao_handle_offset_inst i).inst_operands` by
    (qpat_x_assum `inst = _ \/ _` mp_tac >> rpt strip_tac >> fs[] >> metis_tac[SUBSET_DEF]) >>
  metis_tac[ao_handle_offset_inst_shape, inst_uses_def, MEM_operand_vars_eq_Var]
QED

(* A visit at another instruction than a comparator changes its own chunk only:
   ao_visit_one_put, ao_transform_inst_layout, ao_put_chunk, ao_put_layout. *)
Triviality ao_fold_aligned_put:
  wf_function fn /\ ssa_form fn /\ ^pointer_names /\
  ao_fold_aligned fn D ((lbl,idx,id)::rest) g supply /\
  ao_places ^offsets = visited ++ (lbl,idx,id)::rest /\
  FIND (\i. i.inst_id = id) (fn_insts g) = SOME inst /\
  ao_alloc_fresh supply = (fr,t) /\ Abbrev (out = ao_visit_out fn g lbl idx fr inst) /\
  EVERY (ao_inserted fn D) (FRONT out) /\
  EVERY (\x. x.inst_opcode = ISZERO ==> LENGTH x.inst_operands = 1) (FRONT out) ==>
  ao_fold_aligned fn D rest (ao_put id out g) t
Proof
  strip_tac >> `inst.inst_id = id` by (drule FIND_P >> simp[]) >>
  fs[ao_fold_aligned_def] >>
  `ir_supply_covers_fn t fn /\ ir_supply_covers_fn t g /\ ^fresh_names` by
    metis_tac[ao_visit_cover_alloc] >>
  drule_all_then strip_assume_tac algebraicOptSupplyProofsTheory.ao_alloc_fresh_contract >>
  drule_then assume_tac venomInstTheory.FIND_MEM >>
  drule_then assume_tac (CONV_RULE (DEPTH_CONV BETA_CONV) venomInstTheory.FIND_P) >>
  `ao_rewrite_layout inst fr out` by simp[Abbr `out`, ao_transform_inst_layout] >>
  `fn_inst_ids_distinct (ao_put id out g)` by
    metis_tac[ao_put_ids_distinct, algebraicOptSupplyProofsTheory.ao_initial_inst_id_bound] >>
  `MEM inst.inst_id t.irs_used_inst_ids` by
    (qpat_assum `ir_supply_covers_fn t g` (mp_tac o CONJUNCT1 o REWRITE_RULE
       [ir_supply_covers_fn_def, list_subset_def, EVERY_MEM, fn_ir_inst_ids_def,
        lambdify block_ir_inst_ids_def, GSYM venomFnInstsProofsTheory.fn_insts_blocks_map_id,
        GSYM fn_insts_def]) >>
     disch_then (qspec_then `inst.inst_id` mp_tac) >>
     `MEM inst.inst_id (MAP (\i. i.inst_id) (fn_insts g))` by simp[MEM_MAP_f] >>
     asm_simp_tac bool_ss []) >>
  `EVERY (\j. MEM j.inst_id t.irs_used_inst_ids /\ j.inst_id < t.irs_next_inst) out` by
    (drule_then strip_assume_tac algebraicOptSupplyProofsTheory.ao_alloc_fresh_props >>
     drule ao_rewrite_layout_ids >> simp[SUBSET_DEF, MEM_MAP, PULL_EXISTS, EVERY_MEM] >>
     fs[ir_supply_inst_ok_def, EVERY_MEM] >> metis_tac[]) >>
  simp[] >>
  conj_tac
  >- (irule algebraicOptFoldStepScratchTheory.ao_put_covers >> simp[] >>
      `EVERY (\j. set (inst_ir_vars j) SUBSET set t.irs_used_vars) out /\
       EVERY (\j. set (inst_ir_labels j) SUBSET set t.irs_used_labels) out` by
        (irule ao_visit_supply >> qexistsl_tac [`fn`,`fr`,`g`,`idx`,`inst`,`lbl`,`supply`] >>
         simp[Abbr `out`]) >>
      fs[EVERY_MEM] >> rpt strip_tac >> res_tac >> gvs[]) >>
  (`MEM id (fn_ir_inst_ids fn) /\ ~MEM id (MAP (SND o SND) rest)` by
        (`MAP (SND o SND) (ao_places ^offsets) = fn_ir_inst_ids fn` by
           (PURE_REWRITE_TAC [ao_places_ids,
               MATCH_MP algebraicOptMainShapeProofsTheory.ao_offset_function_ids_outputs
                        (REFL ``^offsets``)] >>
            simp[fn_ir_inst_ids_def, lambdify block_ir_inst_ids_def, fn_insts_def,
                 venomFnInstsProofsTheory.fn_insts_blocks_map_id]) >>
         `ALL_DISTINCT (fn_ir_inst_ids fn)` by
           fs[wf_function_def, fn_inst_ids_distinct_def, fn_ir_inst_ids_def, lambdify block_ir_inst_ids_def] >>
         qpat_x_assum `MAP _ (ao_places _) = _` mp_tac >>
         simp[] >> disch_then (SUBST_ALL_TAC o SYM) >>
         fs[ALL_DISTINCT_APPEND]) >>
  simp[ao_put_def, LIST_REL_MAP2] >>
  irule LIST_REL_MEM_MONO >> goal_assum (drule_at Any) >>
  Cases >> simp[] >> rpt strip_tac >>
  rename1 `dst.bb_instructions = FLAT pieces` >>
  qabbrev_tac `put = \u:instruction. if u.inst_id = id then out else [u]` >>
  qexists_tac `MAP (\c. FLAT (MAP put c)) pieces` >>
  simp[Abbr `put`, MAP_FLAT, rich_listTheory.FLAT_FLAT, MAP_MAP_o,
       combinTheory.o_DEF, LIST_REL_MAP2] >>
  irule LIST_REL_MEM_MONO >> goal_assum (drule_at Any) >>
  Cases >> simp[] >> rpt strip_tac >>
  rename1 `chunk = front ++ [j]` >>
  rename1 `MEM (src_inst,chunk) (ZIP (_,pieces))` >>
  `j.inst_id = src_inst.inst_id /\ j.inst_outputs = src_inst.inst_outputs` by
    (qpat_assum `if _ then _ else _` mp_tac >>
     IF_CASES_TAC >> simp[] >> rpt strip_tac >>
     simp[ao_handle_offset_inst_shape]) >>
  `FLAT (MAP (\u. if u.inst_id = id then out else [u]) front) = front` by
    (irule ao_visit_front_unchanged >> qexistsl_tac [`D`,`fn`] >> gvs[]) >>
  Cases_on `src_inst.inst_id <> id` >> simp[FLAT_APPEND]
  >- (qpat_x_assum `if _ then _ else _` mp_tac >>
      gvs[combinTheory.o_DEF, ao_put_def] >> strip_tac >> first_assum ACCEPT_TAC) >>
  (`src_inst.inst_id = id` by fs[] >>
      `MEM dst g.fn_blocks /\ MEM chunk pieces` by
        (imp_res_tac LIST_REL_LENGTH >>
         qpat_x_assum `MEM (_,dst) (ZIP _)` mp_tac >>
         qpat_x_assum `MEM (src_inst,chunk) (ZIP _)` mp_tac >>
         simp[MEM_ZIP] >> rpt strip_tac >> simp[EL_MEM]) >>
      `j = inst` by
        (`MEM j (fn_insts g)` by
           metis_tac[MEM_FLAT, MEM_APPEND, MEM, venomFnInstsProofsTheory.MEM_fn_insts] >>
         metis_tac[venomFnInstsProofsTheory.fn_insts_id_unique]) >>
      drule_then strip_assume_tac ao_visit_layout_front >>
      rename1 `out = extra ++ [last]` >>
      `LAST (ao_visit_out fn g lbl idx fr inst) = last` by
        (qpat_assum `out = extra ++ [last]` mp_tac >> simp[Abbr `out`]) >>
      qexistsl_tac [`front ++ extra`,`last`] >>
      simp_tac bool_ss [APPEND_ASSOC, EVERY_APPEND, MEM_APPEND] >>
      `~MEM id (MAP (\x. SND (SND x)) rest)` by fs[combinTheory.o_DEF] >>
      asm_simp_tac bool_ss [APPEND_ASSOC] >>
      reverse (rpt conj_tac)
      >- (qexistsl_tac [`g`,`lbl`,`idx`,`fr`,`inst`] >>
          qpat_x_assum `if _ then _ else _` mp_tac >>
          fs[ao_put_def, combinTheory.o_DEF])
      >~ [`inst.inst_outputs = src_inst.inst_outputs`]
      >- gvs[]
      >~ [`!x w. (MEM x front \/ MEM x extra) /\ w IN _ /\ MEM (Var w) x.inst_operands ==>
            MEM (Var w) src_inst.inst_operands`]
      >- (rpt strip_tac
          >- (qpat_assum `!x w. MEM x front /\ w IN _ /\ MEM (Var w) x.inst_operands ==> _`
                 irule >> asm_rewrite_tac[] >> qexists_tac `x` >> asm_rewrite_tac[]) >>
          SUBGOAL_THEN ``ao_flipped_reader fn D (ao_handle_offset_inst src_inst) inst`` ASSUME_TAC
          >- (qpat_assum `if _ then _ else _` mp_tac >> fs[combinTheory.o_DEF]) >>
          `MEM x out` by (qpat_assum `out = extra ++ [last]` SUBST1_TAC >> simp[]) >>
          irule ao_visit_read_origin >>
          qexistsl_tac [`D`,`P`,`fn`,`fr`,`g`,`idx`,`inst`,`lbl`,`roots`,`x`] >>
          qpat_assum `Abbrev (out = _)` (PURE_REWRITE_TAC o single o GSYM o
            REWRITE_RULE [markerTheory.Abbrev_def]) >>
          asm_simp_tac bool_ss [MEM_APPEND]) >>
      qpat_assum `out = extra ++ [last]` (RULE_ASSUM_TAC o ONCE_REWRITE_RULE o single) >>
      fs[rich_listTheory.FRONT_APPEND, FRONT_DEF] >>
      qpat_assum `D = _` (PURE_REWRITE_TAC o single o GSYM) >>
      asm_simp_tac bool_ss []))
QED

Triviality ao_visit_boolean_front:
  ao_rewrite_layout inst fr out /\ ^fresh_names /\
  EVERY (\u. MEM u.inst_opcode [NOT; XOR; ISZERO]) (FRONT out) ==>
  EVERY (ao_inserted fn D) (FRONT out)
Proof
  strip_tac >> drule_then strip_assume_tac ao_visit_layout_front >>
  gvs[rich_listTheory.FRONT_APPEND, FRONT_DEF] >>
  simp_tac bool_ss [EVERY_MEM] >> rpt strip_tac >>
  rename1 `MEM e front` >>
  qpat_assum `EVERY (\u. ?tag. _) _`
    (mp_tac o Q.SPEC `e` o SIMP_RULE bool_ss [EVERY_MEM]) >>
  qpat_assum `EVERY (\u. u.inst_opcode = NOT \/ _) _`
    (mp_tac o Q.SPEC `e` o SIMP_RULE bool_ss [EVERY_MEM]) >>
  simp[] >> rpt strip_tac >> rename1 `e.inst_id = FST (fr tag)` >>
  qpat_assum `!tag. ~MEM (FST (fr tag)) _ /\ _` (mp_tac o Q.SPEC `tag`) >>
  simp[ao_inserted_def, is_pointer_preserving_op_def]
QED

Theorem ao_fold_aligned_visit:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ ^pointer_names /\
  ^visit_step /\ ~is_comparator inst.inst_opcode ==>
  ao_fold_aligned fn D rest g' supply'
Proof
  strip_tac >> Cases_on `ao_alloc_fresh supply` >>
  rename1 `ao_alloc_fresh supply = (fr,t)` >>
  `inst.inst_id = id` by (drule FIND_P >> simp[]) >>
  qabbrev_tac `out = ao_visit_out fn g lbl idx fr inst` >>
  `g' = ao_put id out g /\ supply' = t` by
    (qpat_x_assum `ao_visit _ _ _ _ = _` mp_tac >>
     SUBGOAL_THEN
       ``ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets ^offsets)
          (g,supply) (lbl,idx,id) = (ao_put id out g,t)`` (fn th => simp[th]) >>
     qunabbrev_tac `out` >> BETA_TAC >>
     qpat_assum `inst.inst_id = id` (PURE_ONCE_REWRITE_TAC o single) >>
     irule ao_visit_one_put >> asm_simp_tac bool_ss []) >>
  qpat_x_assum `g' = _` SUBST_ALL_TAC >>
  qpat_x_assum `supply' = _` SUBST_ALL_TAC >>
  `^fresh_names` by metis_tac[ao_fold_aligned_def, ao_visit_cover_alloc] >>
  `EVERY (\u. MEM u.inst_opcode [NOT; XOR]) (FRONT out)` by
    simp[Abbr `out`, ao_visit_numeric_front] >>
  match_mp_tac (Q.INST [`P` |-> `P`, `roots` |-> `roots`, `fr` |-> `fr`,
    `idx` |-> `idx`, `inst` |-> `inst`, `lbl` |-> `lbl`,
    `supply` |-> `supply`, `visited` |-> `visited`] ao_fold_aligned_put) >>
  asm_simp_tac bool_ss [] >> simp_tac bool_ss [markerTheory.Abbrev_def] >> conj_tac
  >- (match_mp_tac (Q.INST [`fr` |-> `fr`, `inst` |-> `inst`] ao_visit_boolean_front) >>
      `ao_rewrite_layout inst fr out` by simp[Abbr `out`, ao_transform_inst_layout] >>
      asm_simp_tac bool_ss [] >> fs[EVERY_MEM] >> rpt strip_tac >> res_tac >> gvs[]) >>
  fs[EVERY_MEM] >> rpt strip_tac >> res_tac >> gvs[]
QED

Triviality ao_visit_comparator_front:
  is_comparator inst.inst_opcode ==>
  EVERY (\u. MEM u.inst_opcode [NOT; XOR; ISZERO] /\
             (u.inst_opcode = ISZERO ==> LENGTH u.inst_operands = 1))
    (FRONT (ao_transform_inst dfg ra lbl idx targets fr inst))
Proof
  strip_tac >> qabbrev_tac `r = ao_resolve_iszero_inst targets inst` >>
  qabbrev_tac `p = ao_pre_flip_inst r` >>
  `is_comparator r.inst_opcode /\ is_comparator p.inst_opcode` by
    simp[Abbr `p`, Abbr `r`, ao_resolve_iszero_inst_fields, ao_pre_flip_inst_shape] >>
  simp_tac bool_ss [ao_transform_inst_def, LET_THM] >>
  qpat_assum `Abbrev (r = _)` (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  Cases_on `r.inst_outputs = []` >- simp[FRONT_DEF] >>
  `r.inst_opcode <> ASSIGN /\ r.inst_opcode <> PHI /\ r.inst_opcode <> PARAM /\
    ao_opt_producer dfg r = NONE` by fs[is_comparator_def, ao_opt_producer_def] >>
  `ao_peephole_inst dfg ra lbl idx fr p = ao_opt_comparator dfg ra lbl idx fr p` by
    (`p.inst_outputs <> []` by simp[Abbr `p`, ao_pre_flip_inst_shape] >>
     fs[is_comparator_def, ao_peephole_inst_def]) >>
  qpat_assum `Abbrev (p = _)` (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  asm_simp_tac bool_ss [] >>
  Cases_on `p.inst_operands` >> simp[ao_opt_comparator_def, ao_post_flip_result_def, FRONT_DEF] >>
  Cases_on `t` >> simp[ao_opt_comparator_def, ao_post_flip_result_def, FRONT_DEF] >>
  Cases_on `t'` >> simp[ao_opt_comparator_def, ao_post_flip_result_def, FRONT_DEF] >>
  Cases_on `h = h'` >> simp[ao_post_flip_result_def, FRONT_DEF] >>
  Cases_on `ao_opt_cmp_range ra lbl idx p (p.inst_opcode = GT \/ p.inst_opcode = SGT)
    (p.inst_opcode = SGT \/ p.inst_opcode = SLT)` >> simp[ao_post_flip_result_def, FRONT_DEF] >>
  Cases_on `fr "not"` >> Cases_on `fr "xor"` >> Cases_on `fr "iz"` >>
  pairarg_tac >> simp[] >>
  rpt (IF_CASES_TAC >> simp[ao_cmp_prefer_iz_zero_def, ao_cmp_prefer_iz_max_def,
     ao_cmp_prefer_iz_general_def, ao_post_flip_result_def, FRONT_DEF])
QED

Triviality ao_aligned_waiting_member:
  ao_fold_aligned fn D rest g supply /\ MEM id (MAP (SND o SND) rest) /\
  MEM i (fn_insts fn) /\ i.inst_id = id ==>
  ?j. MEM j (fn_insts g) /\ j.inst_id = id /\
      ao_flipped_reader fn D (ao_handle_offset_inst i) j
Proof
  simp_tac bool_ss [ao_fold_aligned_def] >> strip_tac >>
  qpat_assum `MEM i (fn_insts fn)`
    (qx_choose_then `src` strip_assume_tac o REWRITE_RULE [fn_insts_MEM]) >>
  drule_all LIST_REL_MEM_IMP >> simp_tac bool_ss [] >> strip_tac >>
  drule_all LIST_REL_MEM_IMP >> asm_simp_tac bool_ss [] >>
  disch_then (qx_choose_then `chunk` (CONJUNCTS_THEN2 ASSUME_TAC
    (qx_choosel_then [`front`,`j`] (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) >>
  rename1 `MEM b g.fn_blocks` >>
  `j.inst_id = id` by fs[ao_handle_offset_inst_shape] >>
  qexists_tac `j` >> asm_rewrite_tac[] >>
  simp[fn_insts_MEM] >> qexists_tac `b` >>
  simp[MEM_FLAT] >> qexists_tac `chunk` >> simp[]
QED

Triviality ao_comparator_source_output:
  ssa_form fn /\ FINITE roots /\ roots SUBSET ptr_roots P fn /\
  MEM i (fn_insts fn) /\ is_comparator i.inst_opcode /\ MEM v i.inst_outputs ==>
  v NOTIN pointer_derived_vars fn roots
Proof
  strip_tac >> strip_tac >>
  `v IN roots` by
    (drule_all mssa_derived_definition >> fs[comparator_not_pointer_preserving]) >>
  `v IN ptr_roots P fn` by metis_tac[SUBSET_DEF] >>
  fs[ptr_roots_def, alloca_roots_def] >>
  rename1 `inst_output root_inst = SOME v` >>
  `root_inst = i` by metis_tac[inst_output_member, fn_insts_MEM, ssa_form_output_unique] >>
  fs[is_comparator_def]
QED

Triviality ao_flipped_reader_wf:
  inst_wf i /\ ao_flipped_reader fn D i j ==> inst_wf j
Proof
  strip_tac >> fs[inst_wf_def]
QED

Triviality ao_aligned_last_iszero:
  inst_wf i /\ j.inst_opcode = ISZERO /\
  (ao_flipped_reader fn D (ao_handle_offset_inst i) j \/ ao_image_by I fn D i j) ==>
  LENGTH j.inst_operands = 1
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `inst_wf (ao_handle_offset_inst i)` by
    simp[algebraicOptMainShapeProofsTheory.ao_handle_offset_inst_wf] >>
  qpat_x_assum `ao_flipped_reader _ _ _ _ \/ _` DISJ_CASES_TAC
  >- (drule_all ao_flipped_reader_wf >> simp[inst_wf_def]) >>
  pop_assum (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (REPEAT_TCL CHOOSE_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) o
    SIMP_RULE bool_ss [combinTheory.I_THM]) >>
  rename1 `ao_flipped_reader fn D (ao_handle_offset_inst i) w` >>
  `inst_wf w` by metis_tac[ao_flipped_reader_wf] >>
  `EVERY inst_wf (ao_visit_out fn h lbl idx fr w)` by
    (irule o2WalkAlgebraicTheory.ao_transform_inst_wf >> simp[] >> qexists_tac `fn_insts ^offsets` >>
     simp[ao_compute_fn_iszero_targets_def, ao_live_targets_subset]) >>
  `inst_wf (LAST (ao_visit_out fn h lbl idx fr w))` by
    metis_tac[EVERY_MEM, rich_listTheory.MEM_LAST_NOT_NIL, ao_transform_inst_nonempty] >>
  qpat_x_assum `ao_flipped_reader fn D (LAST _) j \/ _` STRIP_ASSUME_TAC >>
  gvs[is_comparator_def, flip_comparison_opcode_def] >>
  rpt (first_x_assum DISJ_CASES_TAC) >> gvs[inst_wf_def, flip_comparison_opcode_def]
QED

Triviality ao_fold_comparator_put:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ ^pointer_names /\
  ao_comparator_arm_aligned D fn /\
  ^visit_step /\ is_comparator inst.inst_opcode ==>
  MEM inst (fn_insts fn) /\ inst.inst_id = id /\ fn_inst_ids_distinct g' /\
  ir_supply_inst_ok supply' /\ ir_supply_covers_fn supply' fn /\ ir_supply_covers_fn supply' g' /\
  (!v. MEM v inst.inst_outputs ==> v NOTIN D /\ MEM v (fn_ir_vars fn)) /\
  ?fr t out mid.
    ao_alloc_fresh supply = (fr,t) /\ ^fresh_names /\
    out = ao_visit_out fn g lbl idx fr inst /\ mid = ao_put id out g /\
    ao_fold_aligned fn D rest mid t /\ set out SUBSET set (fn_insts mid) /\
    (!c. MEM c out /\ is_comparator c.inst_opcode ==>
       out = [c] /\ c.inst_id = id /\ c.inst_outputs = inst.inst_outputs) /\
    ao_cmp_flip_function_supply (dfg_build_function mid) t out mid = (g',supply')
Proof
  strip_tac >> Cases_on `ao_alloc_fresh supply` >>
  rename1 `ao_alloc_fresh supply = (fr,t)` >>
  `inst.inst_id = id` by (drule FIND_P >> simp[]) >>
  `fn_inst_ids_distinct g /\ ir_supply_inst_ok supply /\ ir_supply_covers_fn supply g /\
    ir_supply_covers_fn supply fn` by fs[ao_fold_aligned_def] >>
  `?src. MEM src (fn_insts fn) /\ src.inst_id = id` by
    (qpat_assum `ao_places _ = _` (mp_tac o AP_TERM ``MAP (SND o SND) : (string # num # num) list -> num list``) >>
     simp[ao_places_ids, MATCH_MP algebraicOptMainShapeProofsTheory.ao_offset_function_ids_outputs
             (REFL ``^offsets``)] >>
     disch_then (mp_tac o AP_TERM ``MEM id : num list -> bool``) >>
     simp[MEM_MAP] >> metis_tac[]) >>
  `inst = src` by
    (`MEM id (MAP (SND o SND) ((lbl,idx,id)::rest))` by simp[] >>
     drule_all ao_aligned_waiting_member >> strip_tac >>
     `j = inst` by metis_tac[venomFnInstsProofsTheory.fn_insts_id_unique,
                           venomInstTheory.FIND_MEM] >>
     `inst = ao_handle_offset_inst src` by fs[is_comparator_def] >>
     qpat_x_assum `is_comparator inst.inst_opcode` mp_tac >>
     simp[ao_handle_offset_inst_def, is_comparator_def] >>
     rpt (BasicProvers.TOP_CASE_TAC >> simp[])) >>
  qabbrev_tac `out = ao_visit_out fn g lbl idx fr inst` >>
  qabbrev_tac `mid = ao_put id out g` >>
  `ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets ^offsets)
     (g,supply) (lbl,idx,id) = ao_cmp_flip_function_supply (dfg_build_function mid) t out mid` by
    (simp_tac bool_ss [Abbr `mid`] >>
     irule algebraicOptFoldStepScratchTheory.ao_visit_comparator_put >>
     asm_simp_tac bool_ss [] >>
     qexistsl_tac [`fr`,`inst`] >>
     asm_simp_tac bool_ss [Abbr `out`]) >>
  `ao_cmp_flip_function_supply (dfg_build_function mid) t out mid = (g',supply')` by
    metis_tac[] >>
  `^fresh_names` by metis_tac[ao_visit_cover_alloc] >>
  `EVERY (\u. MEM u.inst_opcode [NOT; XOR; ISZERO]) (FRONT out) /\
   EVERY (\u. u.inst_opcode = ISZERO ==> LENGTH u.inst_operands = 1) (FRONT out)` by
    (simp_tac bool_ss [GSYM EVERY_CONJ, Abbr `out`] >> simp[ao_visit_comparator_front]) >>
  `ao_fold_aligned fn D rest mid t` by
    (simp_tac bool_ss [Abbr `mid`] >>
     match_mp_tac (Q.INST [`P` |-> `P`, `roots` |-> `roots`, `fr` |-> `fr`,
       `idx` |-> `idx`, `inst` |-> `inst`, `lbl` |-> `lbl`,
       `supply` |-> `supply`, `visited` |-> `visited`] ao_fold_aligned_put) >>
     asm_simp_tac bool_ss [] >> simp_tac bool_ss [markerTheory.Abbrev_def] >>
     match_mp_tac (Q.INST [`fr` |-> `fr`, `inst` |-> `inst`] ao_visit_boolean_front) >>
     asm_simp_tac bool_ss [] >> simp[Abbr `out`, ao_transform_inst_layout]) >>
  `set out SUBSET set (fn_insts mid)` by
    (simp[Abbr `mid`, SUBSET_DEF] >> metis_tac[algebraicOptFoldStepScratchTheory.ao_put_member]) >>
  `fn_inst_ids_distinct g'` by
    (simp[algebraicOptSupplyProofsTheory.ao_fn_inst_ids_distinct_alt] >>
     match_mp_tac (Q.INST [`fn` |-> `g`, `s` |-> `supply`, `s'` |-> `supply'`,
       `ra` |-> `range_analyze fn`, `targets` |-> `ao_compute_fn_iszero_targets ^offsets`,
       `p` |-> `(lbl,idx,id)`] ao_transform_insts_supply_distinct_ids) >>
     fs[algebraicOptSupplyProofsTheory.ao_fn_inst_ids_distinct_alt,
        algebraicOptSupplyProofsTheory.ao_initial_inst_id_bound]) >>
  `ir_supply_inst_ok t /\ ir_supply_covers_fn t fn /\ ir_supply_covers_fn t mid` by
    fs[ao_fold_aligned_def] >>
  drule_all_then strip_assume_tac algebraicOptFoldStepScratchTheory.ao_cmp_flip_function_supply_covers >>
  `ir_supply_covers_fn supply' fn` by
    (fs[ir_supply_extends_def, ir_supply_covers_fn_def, list_subset_def, EVERY_MEM] >>
     metis_tac[arithmeticTheory.LESS_LESS_EQ_TRANS]) >>
  `!c. MEM c out /\ is_comparator c.inst_opcode ==>
     out = [c] /\ c.inst_id = id /\ c.inst_outputs = inst.inst_outputs` by
    (rpt strip_tac >>
     `out = [c]` by
       (qpat_x_assum `Abbrev (out = _)` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
        metis_tac[ao_transform_inst_comparator_singleton]) >>
     `ao_rewrite_layout inst fr out` by simp[Abbr `out`, ao_transform_inst_layout] >>
     drule_then strip_assume_tac ao_visit_layout_front >>
     Cases_on `front` >> gvs[]) >>
  `!v. MEM v inst.inst_outputs ==> v NOTIN D /\ MEM v (fn_ir_vars fn)` by
    (qpat_x_assum `inst = src` SUBST_ALL_TAC >>
     rpt strip_tac
     >- metis_tac[ao_comparator_source_output]
     >- metis_tac[ld_inst_output_ir]) >>
  `MEM inst (fn_insts fn)` by metis_tac[] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexistsl_tac [`fr`,`t`,`out`,`mid`] >>
  asm_simp_tac bool_ss [] >> simp_tac bool_ss [Abbr `out`, Abbr `mid`]
QED

Triviality ao_aligned_flip_scan:
  fn_inst_ids_distinct mid /\ set out SUBSET set (fn_insts mid) /\
  ir_supply_inst_ok t /\ ir_supply_covers_fn t fn /\
  ao_cmp_flip_scan (dfg_build_function mid) out = (flips,removes,inserts) /\
  ao_name_inserts_supply t inserts = (named,supply') /\
  (!c. MEM c out /\ is_comparator c.inst_opcode ==>
     out = [c] /\ c.inst_id = id /\ c.inst_outputs = inst.inst_outputs) /\
  (!v. MEM v inst.inst_outputs ==> v NOTIN D /\ MEM v (fn_ir_vars fn)) ==>
  (!u. MEM u (fn_insts mid) /\ MEM u.inst_id removes ==>
       u.inst_opcode = ISZERO /\
       ?v. v NOTIN D /\ MEM v inst.inst_outputs /\ MEM (Var v) u.inst_operands) /\
  (!u v n z. MEM u (fn_insts mid) /\ ALOOKUP named u.inst_id = SOME (v,n,z) ==>
    u.inst_opcode = ASSERT /\ v NOTIN D /\ MEM v (fn_ir_vars fn) /\
    n NOTIN set (fn_ir_inst_ids fn) /\ z NOTIN set (fn_ir_vars fn)) /\
  (!u. MEM u (fn_insts mid) /\ u.inst_id <> id ==> ALOOKUP flips u.inst_id = NONE)
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts mid))` by
    fs[algebraicOptSupplyProofsTheory.ao_fn_inst_ids_distinct_alt] >>
  `!u. MEM u (fn_insts mid) /\ MEM u.inst_id removes ==>
       u.inst_opcode = ISZERO /\
       ?v. v NOTIN D /\ MEM v inst.inst_outputs /\ MEM (Var v) u.inst_operands` by
    (rpt strip_tac >> drule_all algebraicOptCmpScanProofsTheory.ao_cmp_flip_scan_remove_origin >>
     strip_tac >>
     `MEM after (fn_insts mid) /\ MEM (Var v) after.inst_operands` by
       (mp_tac (Q.SPECL [`mid`,`v`,`after`] dfgAnalysisPropsTheory.dfg_build_function_uses_sound) >>
        simp[MEM_operand_vars_eq_Var]) >>
     `after = u` by metis_tac[venomFnInstsProofsTheory.fn_insts_id_unique] >>
     metis_tac[MEM]) >>
  `!u v n z. MEM u (fn_insts mid) /\ ALOOKUP named u.inst_id = SOME (v,n,z) ==>
    u.inst_opcode = ASSERT /\ v NOTIN D /\ MEM v (fn_ir_vars fn) /\
    n NOTIN set (fn_ir_inst_ids fn) /\ z NOTIN set (fn_ir_vars fn)` by
    (rpt strip_tac >>
     drule_all algebraicOptCmpCoherenceProofsTheory.ao_cmp_named_lookup >> strip_tac >>
     drule_all algebraicOptCmpScanProofsTheory.ao_cmp_flip_scan_insert_origin >> strip_tac >>
     rpt conj_tac
     >- (`MEM after (fn_insts mid)` by
           (mp_tac (Q.SPECL [`mid`,`v`,`after`] dfgAnalysisPropsTheory.dfg_build_function_uses_sound) >>
            simp[]) >>
         metis_tac[venomFnInstsProofsTheory.fn_insts_id_unique]) >>
     fs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM]
     >- metis_tac[MEM]
     >- metis_tac[MEM]
     >- (drule_all algebraicOptSupplyProofsTheory.ao_name_inserts_supply_lookup_bound >>
         fs[ir_supply_inst_ok_def, EVERY_MEM] >> metis_tac[arithmeticTheory.LESS_LESS_EQ_TRANS, prim_recTheory.LESS_REFL]) >>
     metis_tac[]) >>
  `!u. MEM u (fn_insts mid) /\ u.inst_id <> id ==> ALOOKUP flips u.inst_id = NONE` by
    (rpt strip_tac >> Cases_on `ALOOKUP flips u.inst_id` >> simp[] >>
     PairCases_on `x` >> drule alistTheory.ALOOKUP_MEM >> strip_tac >>
     drule_all algebraicOptCmpScanProofsTheory.ao_cmp_flip_scan_flip_origin >>
     metis_tac[]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality ao_aligned_flip_front_member:
  D = pointer_derived_vars fn roots /\ D SUBSET set (fn_ir_vars fn) /\
  EVERY (ao_inserted fn D) front /\
  EVERY (\u. u.inst_opcode = ISZERO ==> LENGTH u.inst_operands = 1) front /\
  (!u. MEM u front ==> MEM u (fn_insts mid)) /\
  (!u w. MEM u front /\ w IN D /\ MEM (Var w) u.inst_operands ==>
     MEM (Var w) src_inst.inst_operands) /\
  MEM id (fn_ir_inst_ids fn) /\
  (!u. MEM u (fn_insts mid) /\ u.inst_id <> id ==> ALOOKUP flips u.inst_id = NONE) /\
  (!u. MEM u (fn_insts mid) /\ MEM u.inst_id removes ==>
       u.inst_opcode = ISZERO /\ ?v. v NOTIN D /\ MEM (Var v) u.inst_operands) /\
  (!u v n z. MEM u (fn_insts mid) /\ ALOOKUP named u.inst_id = SOME (v,n,z) ==>
    u.inst_opcode = ASSERT /\ v NOTIN D /\ MEM v (fn_ir_vars fn) /\
    n NOTIN set (fn_ir_inst_ids fn) /\ z NOTIN set (fn_ir_vars fn)) ==>
  !x u. MEM u front /\ MEM x (ao_cmp_flip_apply_inst flips removes named u) ==>
      ao_inserted fn D x /\ (x.inst_opcode = ISZERO ==> LENGTH x.inst_operands = 1) /\
      (!w. w IN D /\ MEM (Var w) x.inst_operands ==> MEM (Var w) src_inst.inst_operands)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  rpt gen_tac >> strip_tac >>
  `MEM u (fn_insts mid) /\ ao_inserted fn D u /\
    (u.inst_opcode = ISZERO ==> LENGTH u.inst_operands = 1)` by
    (fs[EVERY_MEM]) >>
  `ALOOKUP flips u.inst_id = NONE` by metis_tac[ao_inserted_def] >>
  qpat_x_assum `MEM x (ao_cmp_flip_apply_inst _ _ _ _)` mp_tac >>
  asm_simp_tac bool_ss [ao_cmp_flip_apply_inst_def, optionTheory.option_case_def] >>
  Cases_on `MEM u.inst_id removes`
  >- (qpat_assum `!u. MEM u (fn_insts mid) /\ MEM u.inst_id removes ==> _` drule_all >>
      strip_tac >>
      `u.inst_operands = [Var v]` by metis_tac[LENGTH_EQ_1, MEM] >>
      fs[ao_inserted_def, is_pointer_preserving_op_def, SUBSET_DEF] >>
      qpat_assum `D = _` (PURE_REWRITE_TAC o single o GSYM) >> simp[]) >>
  Cases_on `ALOOKUP named u.inst_id`
  >- (simp[] >> metis_tac[]) >>
  rename1 `ALOOKUP named u.inst_id = SOME data` >> PairCases_on `data` >>
  qpat_assum `!u v n z. MEM u (fn_insts mid) /\ ALOOKUP named u.inst_id = _ ==> _` drule_all >>
  simp_tac (srw_ss()) [] >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `data2 NOTIN D` by metis_tac[SUBSET_DEF] >>
  asm_simp_tac bool_ss [MEM] >> strip_tac >> qpat_x_assum `x = _` SUBST_ALL_TAC >>
  qpat_assum `ao_inserted fn D u` (mp_tac o PURE_REWRITE_RULE [ao_inserted_def]) >>
  asm_simp_tac (srw_ss()) [ao_inserted_def, is_pointer_preserving_op_def] >>
  qpat_assum `D = _` (PURE_REWRITE_TAC o single o GSYM) >> asm_rewrite_tac[]
QED


Triviality ao_aligned_last_selected:
  fn_inst_ids_distinct fn /\ fn_inst_ids_distinct mid /\
  MEM i (fn_insts fn) /\ MEM inst (fn_insts fn) /\ inst.inst_id = id /\
  is_comparator inst.inst_opcode /\
  MEM j (fn_insts mid) /\ j.inst_id = i.inst_id /\
  ^fresh_names /\ out = ao_visit_out fn g lbl idx fr inst /\
  set out SUBSET set (fn_insts mid) /\
  (!c. MEM c out /\ is_comparator c.inst_opcode ==>
       out = [c] /\ c.inst_id = id /\ c.inst_outputs = inst.inst_outputs) /\
  ao_cmp_flip_scan (dfg_build_function mid) out = (flips,removes,inserts) /\
  ALOOKUP flips j.inst_id = SOME action ==>
  ?k. ao_cmp_flip_apply_inst flips removes named j = [k] /\
      ao_image_by I fn D i k
Proof
  strip_tac >> PairCases_on `action` >>
  drule_then assume_tac alistTheory.ALOOKUP_MEM >>
  drule_all_then strip_assume_tac algebraicOptCmpScanProofsTheory.ao_cmp_flip_scan_flip_origin >>
  rename1 `MEM c out` >>
  `out = [c] /\ c.inst_id = id /\ c.inst_outputs = inst.inst_outputs` by metis_tac[] >>
  `MEM c (fn_insts mid)` by metis_tac[SUBSET_DEF, MEM] >>
  `j = c /\ i = inst` by metis_tac[venomFnInstsProofsTheory.fn_insts_id_unique] >>
  asm_simp_tac (srw_ss()) [ao_cmp_flip_apply_inst_def] >>
  qexistsl_tac [`g`,`lbl`,`idx`,`fr`,`inst`] >>
  `LAST (ao_visit_out fn g lbl idx fr inst) = c` by metis_tac[LAST_DEF] >>
  asm_simp_tac (srw_ss()) [comparator_offset_identity] >>
  disj2_tac >> qexistsl_tac [`action2`,`w`] >> simp[]
QED

Triviality ao_aligned_last_assert:
  fn_inst_ids_distinct mid /\ MEM j (fn_insts mid) /\
  set out SUBSET set (fn_insts mid) /\ ir_supply_inst_ok t /\
  ao_cmp_flip_scan (dfg_build_function mid) out = (flips,removes,inserts) /\
  ao_name_inserts_supply t inserts = (named,supply') /\
  ALOOKUP named j.inst_id = SOME (v,n,z) /\ v NOTIN D /\
  MEM v (fn_ir_vars fn) /\ n NOTIN set (fn_ir_inst_ids fn) /\
  z NOTIN set (fn_ir_vars fn) /\
  (if waiting then ao_flipped_reader fn D (ao_handle_offset_inst i) j
   else ao_image_by I fn D i j) ==>
  ?u k. ao_cmp_flip_apply_inst flips removes named j = [u;k] /\
    ao_inserted fn D u /\ (u.inst_opcode = ISZERO ==> LENGTH u.inst_operands = 1) /\
    (!w. w IN D ==> ~MEM (Var w) u.inst_operands) /\
    (if waiting then ao_flipped_reader fn D (ao_handle_offset_inst i) k
     else ao_image_by I fn D i k)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts mid))` by
    fs[algebraicOptSupplyProofsTheory.ao_fn_inst_ids_distinct_alt] >>
  drule_all_then strip_assume_tac algebraicOptCmpCoherenceProofsTheory.ao_cmp_insert_apply >>
  drule_all_then strip_assume_tac algebraicOptCmpCoherenceProofsTheory.ao_cmp_named_lookup >>
  drule_all_then strip_assume_tac algebraicOptCmpCoherenceProofsTheory.ao_cmp_insert_lookup_cert >>
  `MEM (Var v) j.inst_operands` by
    (mp_tac (Q.SPECL [`mid`,`v`,`j`] dfgAnalysisPropsTheory.dfg_build_function_uses_sound) >>
     fs[algebraicOptCmpScanProofsTheory.ao_cmp_source_def, MEM_operand_vars_eq_Var]) >>
  `!x. ao_flipped_reader fn D x j ==> j = x` by
    (rpt strip_tac >> gvs[]) >>
  asm_simp_tac (srw_ss()) [ao_inserted_def, is_pointer_preserving_op_def] >>
  qpat_x_assum `if waiting then _ else _` mp_tac >> Cases_on `waiting` >>
  simp_tac (srw_ss()) [] >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
  >- (`j = ao_handle_offset_inst i` by
        (qpat_assum `!x. ao_flipped_reader fn D x j ==> _` match_mp_tac >>
         first_assum ACCEPT_TAC) >>
      disj2_tac >> disj2_tac >> qexists_tac `z` >> gvs[]) >>
  qpat_x_assum `?h lbl idx fr _. _`
    (REPEAT_TCL CHOOSE_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  rename1 `ao_flipped_reader fn D (ao_handle_offset_inst i) prior` >>
  qexistsl_tac [`h`,`lbl`,`idx`,`fr`,`prior`] >> asm_simp_tac (srw_ss()) [] >>
  qpat_x_assum `ao_flipped_reader fn D (LAST _) j \/ _` DISJ_CASES_TAC
  >- (`j = LAST (ao_visit_out fn h lbl idx fr prior)` by
        (qpat_assum `!x. ao_flipped_reader fn D x j ==> _` match_mp_tac >>
         first_assum ACCEPT_TAC) >>
      disj1_tac >> disj2_tac >> disj2_tac >> qexists_tac `z` >> gvs[]) >>
  pop_assum strip_assume_tac >>
  qpat_assum `j = _` (mp_tac o AP_TERM ``\u:instruction. u.inst_opcode``) >>
  simp_tac (srw_ss()) [] >>
  disch_then (assume_tac o SYM) >>
  drule algebraicOptWfProofsTheory.ao_flip_comparison_comparator >>
  asm_simp_tac (srw_ss()) [is_comparator_def]
QED

Triviality ao_aligned_last_unselected:
  ALOOKUP flips j.inst_id = NONE /\ ALOOKUP named j.inst_id = NONE /\
  (MEM j.inst_id removes ==>
    j.inst_opcode = ISZERO /\
    ?c v. MEM c (fn_insts fn) /\ is_comparator c.inst_opcode /\
          MEM v c.inst_outputs /\ v NOTIN D /\ j.inst_operands = [Var v]) /\
  (if waiting then ao_flipped_reader fn D (ao_handle_offset_inst i) j
   else ao_image_by I fn D i j) ==>
  ?k. ao_cmp_flip_apply_inst flips removes named j = [k] /\
    (if waiting then ao_flipped_reader fn D (ao_handle_offset_inst i) k
     else ao_image_by I fn D i k)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  reverse (Cases_on `MEM j.inst_id removes`) >>
  asm_simp_tac (srw_ss()) [ao_cmp_flip_apply_inst_def]
  >- (qpat_assum `if waiting then _ else _` mp_tac >> simp_tac (srw_ss()) []) >>
  qpat_x_assum `MEM j.inst_id removes ==> _` (drule_then strip_assume_tac) >>
  `!x. ao_flipped_reader fn D x j ==> j = x` by (rpt strip_tac >> gvs[]) >>
  qpat_x_assum `if waiting then _ else _` mp_tac >> Cases_on `waiting` >>
  simp_tac (srw_ss()) [] >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
  >- (`j = ao_handle_offset_inst i` by
        (qpat_assum `!x. ao_flipped_reader fn D x j ==> _` match_mp_tac >> first_assum ACCEPT_TAC) >>
      disj2_tac >> gvs[] >> qexists_tac `c` >> asm_rewrite_tac[]) >>
  qpat_x_assum `?h lbl idx fr _. _`
    (REPEAT_TCL CHOOSE_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  rename1 `ao_flipped_reader fn D (ao_handle_offset_inst i) prior` >>
  qexistsl_tac [`h`,`lbl`,`idx`,`fr`,`prior`] >> asm_simp_tac (srw_ss()) [] >>
  qpat_x_assum `ao_flipped_reader fn D (LAST _) j \/ _` DISJ_CASES_TAC
  >- (`j = LAST (ao_visit_out fn h lbl idx fr prior)` by
        (qpat_assum `!x. ao_flipped_reader fn D x j ==> _` match_mp_tac >> first_assum ACCEPT_TAC) >>
      disj1_tac >> disj2_tac >> gvs[] >> qexists_tac `c` >> asm_rewrite_tac[]) >>
  pop_assum strip_assume_tac >>
  qpat_assum `j = _` (mp_tac o AP_TERM ``\u:instruction. u.inst_opcode``) >>
  simp_tac (srw_ss()) [] >> disch_then (assume_tac o SYM) >>
  drule algebraicOptWfProofsTheory.ao_flip_comparison_comparator >>
  asm_simp_tac (srw_ss()) [is_comparator_def]
QED

Triviality flat_map_chunk:
  (!u x. MEM u front /\ MEM x (expand u) ==> P x) /\
  (?extra k. expand j = extra ++ [k] /\ EVERY P extra /\ R k) ==>
  ?front' k. FLAT (MAP expand (front ++ [j])) = front' ++ [k] /\
    EVERY P front' /\ R k
Proof
  strip_tac >>
  qexistsl_tac [`FLAT (MAP expand front) ++ extra`,`k`] >>
  asm_rewrite_tac [MAP_APPEND, FLAT_APPEND, MAP, FLAT, APPEND_NIL, APPEND_ASSOC] >>
  simp_tac (srw_ss()) [EVERY_APPEND, EVERY_FLAT, EVERY_MAP, EVERY_MEM] >>
  metis_tac[EVERY_MEM]
QED

Triviality ao_visited_id_not_pending:
  wf_function fn /\ ao_places ^offsets = visited ++ (lbl,idx,id)::rest ==>
  ~MEM id (MAP (SND o SND) rest)
Proof
  strip_tac >>
  `wf_function ^offsets` by
    (irule algebraicOptOffsetProofsTheory.ao_offset_function_well_formed >>
     qexists_tac `fn` >> simp[]) >>
  `fn_inst_ids_distinct ^offsets` by fs[wf_function_def] >>
  drule_all (SIMP_RULE bool_ss [pairTheory.SND] (Q.INST [`p` |-> `(lbl,idx,id)`]
    algebraicOptFoldStepScratchTheory.ao_place_id_not_ahead)) >> simp[]
QED

Triviality ao_aligned_last_unary_operand:
  inst_wf i /\ j.inst_opcode = ISZERO /\ MEM (Var v) j.inst_operands /\
  (if waiting then ao_flipped_reader fn D (ao_handle_offset_inst i) j
   else ao_image_by I fn D i j) ==>
  j.inst_operands = [Var v]
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `LENGTH j.inst_operands = 1` by
    (match_mp_tac (Q.INST [`i` |-> `i`, `fn` |-> `fn`, `D` |-> `D`] ao_aligned_last_iszero) >>
     asm_rewrite_tac[] >> qpat_x_assum `if waiting then _ else _` mp_tac >> Cases_on `waiting` >> simp[]) >>
  qpat_x_assum `LENGTH j.inst_operands = 1` (strip_assume_tac o REWRITE_RULE [LENGTH_EQ_1]) >> gvs[]
QED

Triviality ao_aligned_flip_last:
  fn_inst_ids_distinct fn /\ fn_inst_ids_distinct mid /\
  MEM i (fn_insts fn) /\ MEM inst (fn_insts fn) /\ inst.inst_id = id /\
  is_comparator inst.inst_opcode /\ MEM j (fn_insts mid) /\
  ^fresh_names /\ out = ao_visit_out fn g lbl idx fr inst /\
  set out SUBSET set (fn_insts mid) /\
  (!c. MEM c out /\ is_comparator c.inst_opcode ==>
       out = [c] /\ c.inst_id = id /\ c.inst_outputs = inst.inst_outputs) /\
  ir_supply_inst_ok t /\
  ao_cmp_flip_scan (dfg_build_function mid) out = (flips,removes,inserts) /\
  ao_name_inserts_supply t inserts = (named,supply') /\
  (!u. MEM u (fn_insts mid) /\ u.inst_id <> id ==> ALOOKUP flips u.inst_id = NONE) /\
  (!u. MEM u (fn_insts mid) /\ MEM u.inst_id removes ==>
       u.inst_opcode = ISZERO /\
       ?v. v NOTIN D /\ MEM v inst.inst_outputs /\ MEM (Var v) u.inst_operands) /\
  (!u v n z. MEM u (fn_insts mid) /\ ALOOKUP named u.inst_id = SOME (v,n,z) ==>
    u.inst_opcode = ASSERT /\ v NOTIN D /\ MEM v (fn_ir_vars fn) /\
    n NOTIN set (fn_ir_inst_ids fn) /\ z NOTIN set (fn_ir_vars fn)) /\
  inst_wf i /\ ~MEM id (MAP (SND o SND) (rest:(string # num # num) list)) /\
  (if MEM i.inst_id (MAP (SND o SND) rest)
   then ao_flipped_reader fn D (ao_handle_offset_inst i) j
   else ao_image_by I fn D i j) ==>
  ?extra k. ao_cmp_flip_apply_inst flips removes named j = extra ++ [k] /\
    EVERY (\x. ao_inserted fn D x /\ (x.inst_opcode = ISZERO ==> LENGTH x.inst_operands = 1) /\
      (!w. w IN D /\ MEM (Var w) x.inst_operands ==> MEM (Var w) i.inst_operands)) extra /\
    (if MEM i.inst_id (MAP (SND o SND) rest)
     then ao_flipped_reader fn D (ao_handle_offset_inst i) k
     else ao_image_by I fn D i k)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  reverse (Cases_on `ALOOKUP flips j.inst_id`)
  >- (`j.inst_id = id` by metis_tac[optionTheory.NOT_NONE_SOME] >>
      `j.inst_id = i.inst_id` by
        (qpat_assum `if _ then _ else _` mp_tac >> IF_CASES_TAC >>
         simp_tac (srw_ss()) [] >> strip_tac >> fs[ao_handle_offset_inst_shape]) >>
      `~MEM i.inst_id (MAP (SND o SND) rest)` by metis_tac[] >>
      drule_all_then (qspecl_then [`named`,`D`] (CHOOSE_THEN (CONJUNCTS_THEN ASSUME_TAC)))
        ao_aligned_last_selected >>
      qexistsl_tac [`[]`,`k`] >> asm_simp_tac bool_ss [APPEND, EVERY_DEF]) >>
  Cases_on `ALOOKUP named j.inst_id`
  >- (`MEM j.inst_id removes ==> j.inst_opcode = ISZERO /\
         ?c v. MEM c (fn_insts fn) /\ is_comparator c.inst_opcode /\
               MEM v c.inst_outputs /\ v NOTIN D /\ j.inst_operands = [Var v]` by
        (strip_tac >> qpat_assum `!u. MEM u (fn_insts mid) /\ MEM u.inst_id removes ==> _`
           (drule_all_then strip_assume_tac) >>
         drule_all_then assume_tac ao_aligned_last_unary_operand >>
         asm_rewrite_tac[] >> qexistsl_tac [`inst`,`v`] >> asm_rewrite_tac[]) >>
      drule_all_then strip_assume_tac ao_aligned_last_unselected >>
      qexistsl_tac [`[]`,`k`] >> asm_simp_tac (srw_ss()) []) >>
  rename1 `ALOOKUP named j.inst_id = SOME data` >> PairCases_on `data` >>
  qpat_assum `!u v n z. MEM u (fn_insts mid) /\ ALOOKUP named u.inst_id = _ ==> _`
    (drule_all_then strip_assume_tac) >>
  drule_all_then strip_assume_tac ao_aligned_last_assert >>
  qexistsl_tac [`[u]`,`k`] >> asm_simp_tac (srw_ss()) [] >>
  rpt strip_tac >> res_tac
QED

(* A visit at a comparator may also flip the one reader of its output, in its
   own chunk's block or another. *)
Theorem ao_fold_aligned_comparator_visit:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ ^pointer_names /\
  ao_comparator_arm_aligned D fn /\
  ^visit_step /\ is_comparator inst.inst_opcode ==>
  ao_fold_aligned fn D rest g' supply'
Proof
  strip_tac >> drule_all_then strip_assume_tac ao_fold_comparator_put >>
  drule algebraicOptSsaCmpProofsTheory.ao_cmp_flip_function_supply_cases >> strip_tac >- gvs[] >>
  qpat_assum `ao_fold_aligned fn D rest mid t` (strip_assume_tac o REWRITE_RULE [ao_fold_aligned_def]) >>
  drule_all_then assume_tac ao_visited_id_not_pending >> drule_all_then strip_assume_tac ao_aligned_flip_scan >>
  `MEM id (fn_ir_inst_ids fn)` by
    (simp[fn_ir_inst_ids_def, GSYM rtaSupplyProofsTheory.fn_insts_blocks_inst_ids, GSYM fn_insts_def, MEM_MAP] >> metis_tac[]) >>
  `D SUBSET set (fn_ir_vars fn) /\ fn_inst_ids_distinct fn` by metis_tac[ao_derived_ir_vars, wf_function_def] >>
  simp_tac bool_ss [ao_fold_aligned_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qpat_assum `g'.fn_blocks = _` (fn th => PURE_REWRITE_TAC [th, LIST_REL_MAP2]) >>
  irule LIST_REL_MEM_MONO >> goal_assum (drule_at Any) >> Cases >> simp_tac (srw_ss()) [] >> rpt strip_tac >> rename1 `dst.bb_instructions = FLAT pieces` >>
  qexists_tac `MAP (\c. FLAT (MAP (ao_cmp_flip_apply_inst flips removes named) c)) pieces` >>
  simp[MAP_FLAT, rich_listTheory.FLAT_FLAT, MAP_MAP_o, combinTheory.o_DEF, LIST_REL_MAP2] >>
  irule LIST_REL_MEM_MONO >> goal_assum (drule_at Any) >> Cases >> simp_tac (srw_ss()) [] >> rpt strip_tac >> rename1 `MEM (src_inst,chunk) (ZIP (_,pieces))` >>
  `MEM src_inst (fn_insts fn) /\ !u. MEM u chunk ==> MEM u (fn_insts mid)` by
    (imp_res_tac LIST_REL_LENGTH >> imp_res_tac MEM_ZIP_MEM_MAP >>
     RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) []) >> res_tac >>
     rpt strip_tac >> irule venomFnInstsProofsTheory.MEM_fn_insts
     >- (qexists_tac `q` >> asm_rewrite_tac[]) >>
     qexists_tac `dst` >> asm_rewrite_tac[MEM_FLAT] >> qexists_tac `chunk` >> asm_rewrite_tac[]) >>
  `inst_wf src_inst /\ MEM j (fn_insts mid) /\ (!u. MEM u front ==> MEM u (fn_insts mid))` by
    (qpat_assum `!u. MEM u chunk ==> _` mp_tac >> simp[MEM_APPEND] >> metis_tac[mem2varProofsTheory.fn_inst_wf_MEM]) >>
  mp_tac ao_aligned_flip_front_member >> impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      rpt strip_tac >> res_tac >> qexists_tac `v` >> asm_rewrite_tac[]) >>
  strip_tac >>
  mp_tac (Q.INST [`i` |-> `src_inst`] ao_aligned_flip_last) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp_tac (srw_ss()) [] >> first_assum ACCEPT_TAC) >>
  disch_then (fn last => let val (_, inner) = dest_exists (concl last)
    val (k, body) = dest_exists inner
    val (eq, tail) = dest_conj body val (every, rel) = dest_conj tail
    in assume_tac last >> mp_tac (BETA_RULE (ISPECL
      [rand (rator every),mk_abs (k,rel),rator (lhand eq),rand (lhand eq),``front:instruction list``]
      (Q.GENL [`P`,`R`,`expand`,`j`,`front`] (SPEC_ALL flat_map_chunk)))) end) >>
  impl_tac >- (conj_tac >- (rpt gen_tac >> disch_then (fn h => qpat_assum `!x u. MEM u front /\ _ ==> _` (fn rule => ACCEPT_TAC (MATCH_MP rule h)))) >> first_assum ACCEPT_TAC) >> asm_simp_tac bool_ss [EVERY_CONJ, EVERY_MEM, GSYM CONJ_ASSOC, cj 1 PULL_FORALL, AND_IMP_INTRO, combinTheory.o_DEF, MAP_APPEND, MAP, FLAT_APPEND, FLAT, APPEND_NIL] >> simp_tac (srw_ss()) []
QED

Theorem ao_fold_inserted_opcodes:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ o2_ptr_ok P fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets ^offsets))
    (^offsets,s) (ao_places ^offsets) = (g,t) /\
  MEM u (fn_insts g) /\ ~MEM u.inst_id (MAP (\i. i.inst_id) (fn_insts fn)) ==>
  MEM u.inst_opcode [NOT; XOR; ISZERO] \/
  u.inst_opcode = ASSIGN /\
  ?x d. u.inst_operands = [Var x] /\ MEM d (fn_insts fn) /\
        is_comparator d.inst_opcode /\ MEM x d.inst_outputs
Proof
  strip_tac >>
  qabbrev_tac `roots = {}:string set` >>
  qabbrev_tac `D = pointer_derived_vars fn roots` >>
  `^pointer_names` by simp[Abbr `roots`, Abbr `D`] >>
  qabbrev_tac `f0 = ^offsets` >>
  qabbrev_tac `visit = ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets f0)` >>
  qabbrev_tac `ids = MAP (\i. i.inst_id) (fn_insts fn)` >>
  qabbrev_tac `ok = \i. ~MEM i.inst_id ids ==>
    (i.inst_opcode = ISZERO ==> LENGTH i.inst_operands = 1) /\
    (MEM i.inst_opcode [NOT; XOR; ISZERO] \/
     i.inst_opcode = ASSIGN /\ ?x d. i.inst_operands = [Var x] /\
       MEM d (fn_insts fn) /\ is_comparator d.inst_opcode /\ MEM x d.inst_outputs)` >>
  `MAP (SND o SND) (ao_places f0) = ids` by
    simp[ao_places_ids, Abbr `ids`, Abbr `f0`, fn_insts_def,
         ao_offset_blocks_insts, MAP_MAP_o, combinTheory.o_DEF, ao_handle_offset_inst_shape] >>
  `!rest visited h supply.
      ao_places f0 = visited ++ rest /\ ao_fold_aligned fn D rest h supply /\
      EVERY ok (fn_insts h) ==> EVERY ok (fn_insts (FST (FOLDL visit (h,supply) rest)))`
  suffices_by
    (disch_then (qspecl_then [`ao_places f0`, `[]`, `f0`, `s`] mp_tac) >>
     impl_tac
     >- (simp[Abbr `f0`, ao_fold_aligned_start, Abbr `ok`, Abbr `ids`,
              MATCH_MP ao_offset_function_insts (REFL ``^offsets``), EVERY_MAP,
              EVERY_MEM, MEM_MAP] >>
         rpt strip_tac >> gvs[ao_handle_offset_inst_shape] >> res_tac) >>
     fs[Abbr `visit`, Abbr `f0`, EVERY_MEM] >>
     disch_then (drule_then mp_tac) >> simp[Abbr `ok`, Abbr `ids`]) >>
  `ao_comparator_arm_aligned D fn` by metis_tac[ao_comparator_arm_aligned_window] >>
  Induct >- simp_tac bool_ss [FOLDL, pairTheory.FST] >>
  simp_tac bool_ss [FOLDL] >> gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  rename1 `ao_places f0 = visited ++ (lbl,idx,id)::rest` >>
  rename1 `ao_fold_aligned fn D ((lbl,idx,id)::rest) curr supply` >> strip_tac >>
  `MEM id ids` by
    (qpat_assum `MAP _ (ao_places _) = _` (SUBST1_TAC o SYM) >>
     qpat_assum `ao_places _ = _ ++ _` (ONCE_REWRITE_TAC o single) >> simp[MAP_APPEND]) >>
  `?src. MEM src (fn_insts fn) /\ src.inst_id = id` by
    (fs[Abbr `ids`, MEM_MAP] >> rename1 `id = source_inst.inst_id` >>
     qexists_tac `source_inst` >> simp[]) >>
  `?inst. FIND (\i. i.inst_id = id) (fn_insts curr) = SOME inst` by
    (drule_all_then strip_assume_tac (SIMP_RULE (srw_ss()) [] (Q.INST
       [`rest` |-> `(lbl,idx,id)::rest`, `g` |-> `curr`, `i` |-> `src`] ao_aligned_waiting_member)) >>
     Cases_on `FIND (\i. i.inst_id = id) (fn_insts curr)` >> fs[] >>
     qpat_x_assum `FIND _ _ = NONE` mp_tac >>
     simp[mem2varBlockSimHelpersTheory.FIND_NONE_EVERY, EVERY_MEM] >>
     qexists_tac `j` >> simp[]) >>
  `inst.inst_id = id` by (drule FIND_P >> simp[]) >>
  Cases_on `visit (curr,supply) (lbl,idx,id)` >>
  rename1 `visit (curr,supply) (lbl,idx,id) = (next,supply')` >>
  `ao_places f0 = (visited ++ [(lbl,idx,id)]) ++ rest` by asm_simp_tac bool_ss [GSYM APPEND_ASSOC, APPEND] >>
  `ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets ^offsets)
       (curr,supply) (lbl,idx,id) = (next,supply')` by simp[Abbr `visit`, Abbr `f0`] >>
  `ao_places ^offsets = visited ++ (lbl,idx,id)::rest` by fs[Abbr `f0`] >>
  first_x_assum (qspecl_then [`visited ++ [(lbl,idx,id)]`, `next`, `supply'`] match_mp_tac) >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac
  >- (let
        val at_visit = Q.INST [`g` |-> `curr`, `g'` |-> `next`,
          `supply` |-> `supply`, `supply'` |-> `supply'`]
      in
        Cases_on `is_comparator inst.inst_opcode` >|
          [match_mp_tac (at_visit ao_fold_aligned_comparator_visit),
           match_mp_tac (at_visit ao_fold_aligned_visit)] >>
        rpt conj_tac >> first_assum ACCEPT_TAC
      end) >>
  Cases_on `ao_alloc_fresh supply` >> rename1 `ao_alloc_fresh supply = (fr,mid_supply)` >>
  qabbrev_tac `out = ao_visit_out fn curr lbl idx fr inst` >>
  qabbrev_tac `mid = ao_put id out curr` >>
  `EVERY ok (fn_insts mid)` by
    (`EVERY ok out` by
       (`fr "xor" = fr "not"` by
          (drule_then (fn th => mp_tac (Q.SPEC `"xor"` th) >> mp_tac (Q.SPEC `"not"` th))
             algebraicOptSupplyProofsTheory.ao_alloc_fresh_tags >> simp[]) >>
        `ao_rewrite_layout inst fr out` by simp[Abbr `out`, ao_transform_inst_layout] >>
        drule_then strip_assume_tac ao_visit_layout_front >>
        `EVERY (\v. MEM v.inst_opcode [NOT; XOR; ISZERO] /\
                    (v.inst_opcode = ISZERO ==> LENGTH v.inst_operands = 1)) front` by
          (sg `FRONT out = front` >- simp[rich_listTheory.FRONT_APPEND, FRONT_DEF] >> pop_assum (SUBST1_TAC o SYM) >>
           Cases_on `is_comparator inst.inst_opcode`
           >- simp[Abbr `out`, ao_visit_comparator_front] >>
           `EVERY (\v. MEM v.inst_opcode [NOT; XOR]) (FRONT out)` by
             simp[Abbr `out`, ao_visit_numeric_front] >>
           REWRITE_TAC [EVERY_MEM] >> gen_tac >> disch_tac >>
           qpat_x_assum `EVERY _ (FRONT out)` (drule_then mp_tac o REWRITE_RULE [EVERY_MEM]) >>
           simp_tac (srw_ss()) [MEM] >> strip_tac >> simp[]) >>
        simp[EVERY_APPEND, Abbr `ok`] >>
        REWRITE_TAC [EVERY_MEM] >> gen_tac >> disch_tac >>
        qpat_x_assum `EVERY (\v. MEM v.inst_opcode _ /\ _) front`
          (drule_then mp_tac o REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
     simp[Abbr `mid`, ao_put_fn_insts, EVERY_FLAT, EVERY_MAP] >>
     ONCE_REWRITE_TAC[EVERY_MEM] >> rpt strip_tac >> BETA_TAC >>
     IF_CASES_TAC >> fs[EVERY_MEM]) >>
  Cases_on `is_comparator inst.inst_opcode`
  >- (`MEM inst (fn_insts fn) /\ ao_fold_aligned fn D rest mid mid_supply /\
        set out SUBSET set (fn_insts mid) /\
        (!c. MEM c out /\ is_comparator c.inst_opcode ==>
          out = [c] /\ c.inst_id = id /\ c.inst_outputs = inst.inst_outputs) /\
        ao_cmp_flip_function_supply (dfg_build_function mid) mid_supply out mid = (next,supply')` by
        (mp_tac (Q.INST [`g` |-> `curr`, `g'` |-> `next`,
           `supply` |-> `supply`, `supply'` |-> `supply'`] ao_fold_comparator_put) >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         strip_tac >> gvs[Abbr `out`, Abbr `mid`]) >>
      drule algebraicOptSsaCmpProofsTheory.ao_cmp_flip_function_supply_cases >>
      disch_then (DISJ_CASES_THEN STRIP_ASSUME_TAC) >- fs[] >>
      simp[algebraicOptSsaCmpProofsTheory.ao_cmp_flip_apply_fn_insts, EVERY_FLAT,
           EVERY_MAP] >>
      REWRITE_TAC [EVERY_MEM] >> qx_genl_tac [`old`] >> disch_tac >>
      BETA_TAC >> qx_genl_tac [`fresh`] >> disch_tac >>
      `fn_inst_ids_distinct mid /\ ir_supply_inst_ok mid_supply` by fs[ao_fold_aligned_def] >>
      `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts mid))` by
        fs[algebraicOptSupplyProofsTheory.ao_fn_inst_ids_distinct_alt] >>
      `ok old` by fs[EVERY_MEM] >>
      reverse (Cases_on `ALOOKUP flips old.inst_id`)
      >- (rename1 `ALOOKUP flips old.inst_id = SOME data` >> PairCases_on `data` >>
          drule alistTheory.ALOOKUP_MEM >> strip_tac >>
          drule_all_then strip_assume_tac algebraicOptCmpScanProofsTheory.ao_cmp_flip_scan_flip_origin >>
          `old.inst_id = id` by metis_tac[] >>
          gvs[algebraicOptDefsTheory.ao_cmp_flip_apply_inst_def, Abbr `ok`]) >>
      Cases_on `MEM old.inst_id removes`
      >- (drule_all_then strip_assume_tac algebraicOptCmpCoherenceProofsTheory.ao_cmp_remove_apply >>
          drule_all_then strip_assume_tac algebraicOptCmpScanProofsTheory.ao_cmp_flip_scan_remove_origin >>
          `MEM after (fn_insts mid) /\ MEM v (operand_vars after.inst_operands)` by
            (irule dfgAnalysisPropsTheory.dfg_build_function_uses_sound >> simp[]) >>
          `after = old` by metis_tac[venomFnInstsProofsTheory.fn_insts_id_unique] >>
          qpat_assum `!named. _ /\ ao_cmp_flip_apply_inst _ _ _ _ = _`
            (strip_assume_tac o Q.SPEC `named`) >>
          qpat_x_assum `MEM fresh _` mp_tac >> simp[] >>
          disch_then SUBST1_TAC >> simp[Abbr `ok`] >> strip_tac >>
          `LENGTH old.inst_operands = 1` by fs[] >>
          `old.inst_operands = [Var v]` by
            (fs[MEM_operand_vars_eq_Var, LENGTH_EQ_NUM_compute] >> metis_tac[MEM]) >>
          `MEM v inst.inst_outputs` by
            (qpat_x_assum `!c. MEM c out /\ _ ==> _` drule_all >>
             strip_tac >> qpat_assum `_ = inst.inst_outputs` (SUBST1_TAC o SYM) >>
             qpat_assum `inst'.inst_outputs = [v]` SUBST1_TAC >> simp[]) >>
          qexistsl_tac [`v`,`inst`] >> fs[]) >>
      Cases_on `ALOOKUP named old.inst_id`
      >- (drule_all_then (SUBST_ALL_TAC) algebraicOptCmpCoherenceProofsTheory.ao_cmp_untouched_apply >> fs[]) >>
      rename1 `ALOOKUP named old.inst_id = SOME data` >> PairCases_on `data` >>
      drule_all_then strip_assume_tac algebraicOptCmpCoherenceProofsTheory.ao_cmp_insert_apply >>
      fs[Abbr `ok`]) >>
  `next = mid` by
    (qpat_x_assum `ao_visit _ _ _ _ = _` mp_tac >>
     SUBGOAL_THEN
       ``ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets ^offsets)
           (curr,supply) (lbl,idx,id) = (mid,mid_supply)`` (fn th => simp[th]) >>
     qunabbrev_tac `mid` >> qunabbrev_tac `out` >> BETA_TAC >>
     qpat_assum `inst.inst_id = id` (PURE_ONCE_REWRITE_TAC o single) >>
     irule ao_visit_one_put >> asm_simp_tac bool_ss []) >>
  fs[]
QED

(* The alignment of fn and g.  The part on positions says of ao_pairing what
   the alignment of a pass that only inserts says of its pairing
   (rta_transform_function_partition_alignment): the two ends, and that an
   inserted reader of a name of D stands before the image of a reader of that
   name with only insertions between. *)
val aligned = ``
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
          MEM (Var w) (EL i b.bb_instructions).inst_operands``;

Triviality ao_chunk_geometry:
  !xs cs pos.
    LIST_REL (\x c. ?front y. c = front ++ [y] /\
                             R x y /\ EVERY (P x) front) xs cs /\
    (!i. i < LENGTH xs ==>
      pos i = LENGTH (FLAT (TAKE i cs)) + (LENGTH (EL i cs) - 1)) ==>
    (!i j. i < j /\ j < LENGTH xs ==> pos i < pos j) /\
    (!i. i < LENGTH xs ==> pos i < LENGTH (FLAT cs) /\
                           R (EL i xs) (EL (pos i) (FLAT cs))) /\
    (xs <> [] ==> pos (LENGTH xs - 1) = LENGTH (FLAT cs) - 1) /\
    !k. k < LENGTH (FLAT cs) /\ (!i. i < LENGTH xs ==> pos i <> k) ==>
        ?i. i < LENGTH xs /\ k < pos i /\
            (!m n. k <= m /\ m < pos i /\ n < LENGTH xs ==> pos n <> m) /\
            P (EL i xs) (EL k (FLAT cs))
Proof
  Induct_on `xs` >> Cases_on `cs`
  >- simp[] >- simp[] >- simp[] >>
  qx_genl_tac [`source`, `cursor`] >> disch_then (CONJUNCTS_THEN2
    (strip_assume_tac o SIMP_RULE (srw_ss ()) []) assume_tac) >>
  rename1 `R x y` >> rename1 `EVERY (P x) front` >>
  rename1 `LIST_REL _ xs cs` >>
  qpat_x_assum `_ = front ++ [y]` SUBST_ALL_TAC >>
  qabbrev_tac `q = \i. LENGTH (FLAT (TAKE i cs)) + (LENGTH (EL i cs) - 1)` >>
  `cursor 0 = LENGTH front` by
    (qpat_assum `!i. i < _ ==> cursor i = _` (qspec_then `0` mp_tac) >> simp[]) >>
  `!i. i < LENGTH xs ==> cursor (SUC i) = SUC (LENGTH front) + q i` by
    (rpt strip_tac >>
     qpat_assum `!i. i < _ ==> cursor i = _` (qspec_then `SUC i` mp_tac) >>
     simp[Abbr `q`] >> decide_tac) >>
  first_x_assum (qspecl_then [`cs`, `q`] mp_tac) >>
  impl_tac >- simp[Abbr `q`] >> strip_tac >>
  rpt conj_tac
  >- (rpt gen_tac >> Cases_on `j` >> Cases_on `i` >> simp[])
  >- (Cases
      >- simp[EL_APPEND_EQN] >>
      simp[] >> strip_tac >>
      qpat_assum `!i. i < LENGTH xs ==> q i < _ /\ _` (qspec_then `n` mp_tac) >>
      simp[EL_APPEND_EQN, DECIDE ``a + SUC b - (b + 1) = a``,
           DECIDE ``a + SUC b < b + (c + 1) <=> a < c``])
  >- (Cases_on `xs`
      >- (`cs = []` by fs[] >> simp[]) >>
      PURE_REWRITE_TAC[LENGTH, arithmeticTheory.SUC_SUB1, FLAT, LENGTH_APPEND] >>
      qpat_assum `!i. i < LENGTH (_::_) ==> cursor (SUC i) = _`
        (qspec_then `LENGTH t` mp_tac) >>
      `q (LENGTH t) = LENGTH (FLAT cs) - 1` by
        (qpat_assum `_ <> [] ==> q (LENGTH _ - 1) = _` mp_tac >>
         PURE_REWRITE_TAC[LENGTH, arithmeticTheory.SUC_SUB1] >> simp[]) >>
      `0 < LENGTH (FLAT cs)` by
        (Cases_on `cs` >> fs[] >> simp[]) >>
      simp[DECIDE ``0 < c ==> (c - 1) + SUC a = a + c``])
  >- (qx_gen_tac `k` >> strip_tac >>
      `LENGTH front <> k` by
        (qpat_assum `!i. i < LENGTH (_::_) ==> cursor i <> k` (qspec_then `0` mp_tac) >>
         PURE_REWRITE_TAC[LENGTH, DECIDE ``0 < SUC n``] >> ASM_REWRITE_TAC[]) >>
      Cases_on `k < LENGTH front`
      >- (qexists_tac `0` >> simp[EL_APPEND_EQN] >> conj_tac
          >- (gen_tac >> Cases_on `n` >- simp[] >> rename1 `cursor (SUC j)` >>
              Cases_on `j < LENGTH xs` >> simp[]) >>
          fs[EVERY_EL]) >>
      qabbrev_tac `u = k - SUC (LENGTH front)` >>
      `k = SUC (LENGTH front) + u` by
        (simp[Abbr `u`] >> qpat_assum `~(k < _)` mp_tac >>
         qpat_assum `k <> _` mp_tac >> decide_tac) >>
      qpat_assum `!k. k < LENGTH (FLAT cs) /\ _ ==> _` (qspec_then `u` mp_tac) >>
      impl_tac >-
        (conj_tac
         >- (qpat_assum `k < LENGTH _` mp_tac >>
             PURE_REWRITE_TAC[ASSUME ``k = SUC (LENGTH (front:'b list)) + u``, FLAT, LENGTH_APPEND, LENGTH] >>
             decide_tac) >>
         rpt strip_tac >>
         qpat_assum `!i. i < LENGTH (_::_) ==> cursor i <> k` (qspec_then `SUC i` mp_tac) >>
         PURE_REWRITE_TAC[LENGTH, DECIDE ``SUC a < SUC b <=> a < b``] >>
         ASM_REWRITE_TAC[] >> simp[arithmeticTheory.ADD_COMM]) >>
      strip_tac >> qexists_tac `SUC i` >>
      simp[EL_APPEND_EQN, DECIDE ``a + SUC b - (b + 1) = a``] >>
      Cases >- simp[] >> rename1 `cursor (SUC j)` >>
      Cases_on `j < LENGTH xs` >> simp[] >>
      qpat_x_assum `!m n. u <= m /\ _ ==> _` (qspecl_then [`q j`, `j`] mp_tac) >>
      simp[])
QED

Triviality ao_aligned_lookup:
  !bs ts. LIST_REL R bs ts ==>
  (!b t. R b t ==> t.bb_label = b.bb_label) ==>
  !l b t. lookup_block l bs = SOME b /\ lookup_block l ts = SOME t ==> R b t
Proof
  Induct >> Cases_on `ts` >> simp[lookup_block_def, FIND_thm] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >> fs[lookup_block_def] >> res_tac
QED

Triviality ao_end_flip_fields:
  (ao_post_flip_cmp_inst x).inst_id = x.inst_id /\
  (ao_post_flip_cmp_inst x).inst_outputs = x.inst_outputs /\
  (ao_inserted fn D x ==>
    ao_inserted fn D (ao_post_flip_cmp_inst x) /\
    !w. w IN D /\ MEM (Var w) (ao_post_flip_cmp_inst x).inst_operands ==>
        MEM (Var w) x.inst_operands)
Proof
  simp[cj 1 ao_post_flip_cmp_inst_shape, cj 2 ao_post_flip_cmp_inst_shape] >>
  rpt strip_tac
  >- simp[ao_post_flip_cmp_inst_inserted] >>
  mp_tac (Q.INST [`i` |-> `x`] (cj 1 ao_post_flip_cmp_inst_operands)) >>
  simp[pred_setTheory.EXTENSION] >> disch_then (qspec_then `Var w` mp_tac) >> simp[]
QED

(* After the last visit, the last comparator flip makes each place its image. *)
Theorem ao_fold_aligned_end:
  wf_function fn /\ ao_fold_aligned fn D [] h supply /\
  g = ao_post_flip_cmp_function h ==>
  ^aligned
Proof
  strip_tac >>
  simp[position_alignment_def, GSYM FORALL_AND_THM, GSYM IMP_CONJ_THM] >>
  rpt gen_tac >> strip_tac >>
  `?v. lookup_block l h.fn_blocks = SOME v /\
       t.bb_instructions = MAP ao_post_flip_cmp_inst v.bb_instructions` by
    (qpat_assum `lookup_block l (ao_post_flip_cmp_function h).fn_blocks = SOME t` mp_tac >>
     simp[NoAsms, ao_post_flip_cmp_function_def, passSimulationProofsTheory.lookup_block_map_proof,
          AllCaseEqs()] >> strip_tac >> qexists_tac `bb` >> simp[]) >>
  fs[ao_fold_aligned_def] >>
  drule ao_aligned_lookup >>
  disch_then (qspecl_then [`l`, `b`, `v`] mp_tac) >> simp[] >> strip_tac >>
  rename1 `v.bb_instructions = FLAT cs` >>
  qabbrev_tac `xs = b.bb_instructions` >>
  qpat_x_assum `t.bb_instructions = MAP _ _`
    (assume_tac o REWRITE_RULE[ASSUME ``v.bb_instructions = FLAT cs``, MAP_FLAT]) >>
  qabbrev_tac `ds = MAP (MAP ao_post_flip_cmp_inst) cs` >>
  `ALL_DISTINCT (MAP (\y. y.inst_id) (FLAT ds))` by
    (simp[Abbr `ds`, GSYM MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF, ao_end_flip_fields] >>
     metis_tac[venomFnInstsProofsTheory.fn_inst_ids_block_distinct, venomExecProofsTheory.lookup_block_MEM]) >>
  `LIST_REL (\i c. ?front y. c = front ++ [y] /\
      ao_image fn D i y /\
      EVERY (\x. ao_inserted fn D x /\
        !w. w IN D /\ MEM (Var w) x.inst_operands ==> MEM (Var w) i.inst_operands) front)
    xs ds` by
    (qpat_x_assum `LIST_REL _ xs cs` mp_tac >> simp[Abbr `ds`, LIST_REL_EL_EQN] >>
     strip_tac >> qx_gen_tac `n` >> strip_tac >>
     qpat_assum `!n. n < LENGTH xs ==> ?front j. _` (qspec_then `n` mp_tac) >>
     impl_tac >- fs[] >>
     disch_then (Q.X_CHOOSE_THEN `front` (Q.X_CHOOSE_THEN `image`
       (map_every assume_tac o CONJUNCTS))) >>
     qexistsl_tac [`MAP ao_post_flip_cmp_inst front`, `ao_post_flip_cmp_inst image`] >>
     `n < LENGTH cs` by fs[] >>
     qpat_assum `n < LENGTH cs`
       (assume_tac o Q.ISPEC `MAP ao_post_flip_cmp_inst` o MATCH_MP listTheory.EL_MAP) >>
     simp[ao_image_def, ao_end_flip_fields] >> conj_tac
     >- (qpat_x_assum `?hh lbl idx fr w. _`
           (qx_choosel_then [`hh`,`lbl`,`idx`,`fr`,`w`] assume_tac) >>
         qexistsl_tac [`hh`,`lbl`,`idx`,`fr`,`w`,`image`] >> simp[]) >>
     qpat_x_assum `EVERY (ao_inserted fn D) front` mp_tac >>
     simp[EVERY_MAP, EVERY_MEM, combinTheory.o_DEF] >> rpt strip_tac >>
     qpat_assum `!x. MEM x front ==> ao_inserted fn D x` drule >>
     disch_then (strip_assume_tac o MATCH_MP (cj 3 ao_end_flip_fields)) >> simp[] >>
     qpat_assum `!x w. MEM x front /\ _ ==> _` (qspecl_then [`x`, `w`] mp_tac) >> simp[]) >>
  qabbrev_tac `q = \i. LENGTH (FLAT (TAKE i ds)) + (LENGTH (EL i ds) - 1)` >>
  mp_tac (Q.SPECL [`xs`, `ds`, `q`]
    (Q.INST [`R` |-> `ao_image fn D`, `P` |->
      `\i x. ao_inserted fn D x /\
         !w. w IN D /\ MEM (Var w) x.inst_operands ==> MEM (Var w) i.inst_operands`]
        (INST_TYPE [alpha |-> ``:instruction``, beta |-> ``:instruction``] ao_chunk_geometry))) >>
  impl_tac >- simp[Abbr `q`] >> strip_tac >>
  `!i. ao_pairing fn (ao_post_flip_cmp_function h) l i =
    if i < LENGTH xs then q i else LENGTH (FLAT ds)` by
    (gen_tac >> simp[ao_pairing_def, Abbr `xs`] >> CASE_TAC >> simp[] >>
     qpat_assum `!i. i < _ ==> q i < _ /\ _`
       (strip_assume_tac o UNDISCH o Q.SPEC `i`) >>
     qpat_assum `ao_image _ _ _ _` (assume_tac o cj 1 o REWRITE_RULE[ao_image_def]) >>
     qpat_assum `q i < LENGTH (FLAT ds)`
       (assume_tac o BETA_RULE o Q.ISPEC `\y:instruction. y.inst_id` o MATCH_MP listTheory.EL_MAP) >>
     `indexedLists$findi (EL (q i) (MAP (\y. y.inst_id) (FLAT ds)))
        (MAP (\y. y.inst_id) (FLAT ds)) = q i` by
       (irule indexedListsTheory.findi_EL >> simp[]) >>
     qpat_x_assum `indexedLists$findi _ _ = q i` mp_tac >> ASM_REWRITE_TAC[]) >>
  `xs <> []` by
    (fs[Abbr `xs`, wf_function_def, bb_well_formed_def] >>
     metis_tac[venomExecProofsTheory.lookup_block_MEM]) >>
  fs[Abbr `ds`, GSYM MAP_FLAT, LENGTH_NIL, DECIDE ``0 < n <=> n <> 0``] >>
  rpt strip_tac >>
  qpat_assum `!k. k < LENGTH (FLAT cs) /\ _ ==> ?i. _` (qspec_then `k` mp_tac) >>
  (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac) >>
  qexists_tac `i` >> simp[] >> qx_gen_tac `n` >>
  Cases_on `n < LENGTH xs` >> simp[] >>
  qpat_assum `!n. ~(k <= q n) \/ _` (qspec_then `n`
    (ACCEPT_TAC o SIMP_RULE bool_ss [ASSUME ``n < LENGTH (xs:instruction list)``]))
QED

Triviality ao_aligned_waiting_find:
  ao_fold_aligned fn D rest g supply /\ MEM id (MAP (SND o SND) rest) /\
  MEM i (fn_insts fn) /\ i.inst_id = id ==>
  ?inst. FIND (\j. j.inst_id = id) (fn_insts g) = SOME inst
Proof
  strip_tac >> drule_all_then strip_assume_tac ao_aligned_waiting_member >>
  Cases_on `FIND (\u. u.inst_id = id) (fn_insts g)` >> simp[] >>
  qpat_x_assum `FIND _ _ = NONE` mp_tac >>
  simp[mem2varBlockSimHelpersTheory.FIND_NONE_EVERY, EVERY_MEM] >>
  qexists_tac `j` >> simp[]
QED

(* The pass, by the four texts above along ao_places.  Suppliers:
   ao_transform_function_o2_restore_discipline's hypotheses, and its row at the
   position for ssa_form. *)
Theorem ao_position_alignment:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ ^pointer_names /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  ao_comparator_arm_aligned D fn /\
  g = FST (ao_transform_function_supply s fn) ==>
  ^aligned
Proof
  strip_tac >> fs[ao_transform_function_supply_def] >> qabbrev_tac `f0 = ^offsets` >>
  qabbrev_tac `visit_fn = ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets f0)` >>
  `MAP (SND o SND) (ao_places f0) = MAP (\i. i.inst_id) (fn_insts fn)` by
    simp[ao_places_ids, Abbr `f0`, fn_insts_def,
         algebraicOptMainShapeProofsTheory.ao_offset_blocks_insts,
         MAP_MAP_o, combinTheory.o_DEF, ao_handle_offset_inst_shape] >>
  `!rest visited h t. ao_places f0 = visited ++ rest /\ ao_fold_aligned fn D rest h t ==>
        ao_fold_aligned fn D []
          (FST (FOLDL visit_fn (h,t) rest)) (SND (FOLDL visit_fn (h,t) rest))` by
    (Induct >> simp[] >> gen_tac >> PairCases_on `h` >> rpt gen_tac >> strip_tac >>
     `MEM h2 (MAP (\i. i.inst_id) (fn_insts fn))` by
       (qpat_assum `MAP _ (ao_places _) = _` (ONCE_REWRITE_TAC o single o SYM) >>
        qpat_assum `ao_places _ = _ ++ _` (ONCE_REWRITE_TAC o single) >> simp[MAP_APPEND]) >>
     `?i. MEM i (fn_insts fn) /\ i.inst_id = h2` by (fs[MEM_MAP] >> qexists_tac `i` >> simp[]) >>
     mp_tac (Q.INST [`rest` |-> `(h0,h1,h2)::rest`, `g` |-> `h'`,
                   `supply` |-> `t`, `id` |-> `h2`] ao_aligned_waiting_find) >>
     simp[] >> strip_tac >>
     Cases_on `visit_fn (h',t) (h0,h1,h2)` >> simp[] >>
     first_x_assum (qspecl_then [`visited ++ [(h0,h1,h2)]`, `q`, `r`] mp_tac) >>
     impl_tac >-
       (conj_tac
        >- (PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >>
            qpat_assum `ao_places _ = _` (ACCEPT_TAC o PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND])) >>
        let
          val at_place = Q.INST [`g` |-> `h'`, `supply` |-> `t`,
            `lbl` |-> `h0`, `idx` |-> `h1`, `id` |-> `h2`,
            `g'` |-> `q`, `supply'` |-> `r`]
        in
          Cases_on `is_comparator inst.inst_opcode` THENL
          [mp_tac (at_place ao_fold_aligned_comparator_visit),
           mp_tac (at_place ao_fold_aligned_visit)]
        end >> simp[Abbr `visit_fn`, Abbr `f0`] >>
        disch_then irule >> CONJ_TAC >>
        qpat_assum `D = _` (fn d => first_assum (ACCEPT_TAC o PURE_REWRITE_RULE [d]))) >>
     simp[]) >>
  `ao_fold_aligned fn D (ao_places f0) f0 s` by simp[Abbr `f0`, ao_fold_aligned_start] >>
  first_x_assum (qspecl_then [`ao_places f0`, `[]`, `f0`, `s`] mp_tac) >>
  simp[] >> strip_tac >>
  Cases_on `FOLDL visit_fn (f0,s) (ao_places f0)` >> gvs[] >>
  mp_tac (Q.INST [`h` |-> `q`, `supply` |-> `r`, `D` |-> `pointer_derived_vars fn roots`,
                  `g` |-> `ao_post_flip_cmp_function q`] ao_fold_aligned_end) >> simp[]
QED
