Theory extendRestoreWindowFrame
Ancestors
  extendRestoreDecodeCopy extendRestoreEmitOutputs compilerInstructionSuffix
  loweringShapeDefs loweringShapeRules loweringStateRelDefs pointerConfinedDefs pointerClosure
  functionInlinerRestoreContract extendRestoreGeometry loweringCallBudgetHistory
  compileEnv exprLoweringProps venomInst venomWf venomWfProps list rich_list pred_set relation

Definition extend_copy_window_slices_def:
  extend_copy_window_slices opening a mids closing r =
    if opening = closing then
      [TAKE (r - SUC a) (DROP (SUC a) opening.bb_instructions)]
    else DROP (SUC a) opening.bb_instructions ::
         MAP (\bb. bb.bb_instructions) mids ++ [TAKE r closing.bb_instructions]
End

Theorem extend_copy_window_slices_flat:
  FLAT (extend_copy_window_slices opening a mids closing r) =
  inl_restore_interior opening a mids closing r
Proof
  Cases_on `opening = closing` >>
  simp[extend_copy_window_slices_def, inl_restore_interior_def, FLAT_APPEND]
QED

(* Every non-ASSIGN output in the copy belongs to the protected allocation
   interval, and no other preserving instruction in the emitted fragment
   can derive a pointer into that output. *)
Definition extend_copy_window_frame_def:
  extend_copy_window_frame a b root slices <=>
    (!P. extend_copy_reads P (FLAT slices) ==> EVERY (extend_copy_asserts P) slices) /\
    (!i v. MEM i (FLAT slices) /\ i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs ==>
       v <> root /\ ~not_fresh_at a v /\ not_fresh_at b v /\
       !j. MEM j (added_insts a b) /\ is_pointer_preserving_op j.inst_opcode /\
           MEM v j.inst_outputs ==> j = i)
End

Theorem extend_copy_slices_flat:
  cs_extends a b ==> FLAT (extend_copy_slices a b) = added_insts a b
Proof
  disch_then (strip_assume_tac o MATCH_MP cs_extends_block_stream) >>
  drule extend_copy_slices_prefix >> simp[]
QED

Theorem extend_copy_window_frame_from_emit:
  extend_copy_emits m /\ m a = (x,b) /\
  extend_copy_output_frame [] a b /\ not_fresh_at a root ==>
  extend_copy_window_frame a b root (extend_copy_slices a b)
Proof
  simp[extend_copy_window_frame_def, extend_copy_emits_def, extend_copy_output_frame_def] >>
  strip_tac >> `cs_extends a b` by fs[ci_mono_def] >>
  drule extend_copy_slices_flat >> simp[] >> metis_tac[pairTheory.SND]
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

Theorem extend_copy_window_frame_asserts:
  extend_copy_window_frame a b root slices /\
  (!i. MEM i (FLAT slices) ==> MEM i (fn_insts func)) /\
  (!i v. MEM i (fn_insts func) /\ is_pointer_preserving_op i.inst_opcode /\
     MEM v i.inst_outputs /\ ~not_fresh_at a v /\ not_fresh_at b v ==>
     MEM i (added_insts a b)) ==>
  EVERY (extend_copy_asserts (pointer_derived_vars func {root})) slices
Proof
  simp[extend_copy_window_frame_def] >> strip_tac >>
  first_x_assum irule >> irule extend_copy_reads_from_unique_outputs >>
  metis_tac[]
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

(* Once the emitted local names are scoped to the copy, following pointer
   uses cannot reach a name owned by the surrounding function. *)
Theorem extend_copy_confined:
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [root] /\
  root IN owned /\
  (!i w. MEM i (fn_insts fn) /\ w IN owned /\ MEM (Var w) i.inst_operands ==>
     i = EL r closing.bb_instructions \/
     MEM i (inl_restore_interior opening a mids closing r)) /\
  (!i w. MEM i (inl_restore_interior opening a mids closing r) /\
     is_pointer_preserving_op i.inst_opcode /\ MEM w i.inst_outputs ==> w IN owned) ==>
  inl_restore_confined fn opening a mids closing r /\
  pointer_derived_vars fn {root} SUBSET owned
Proof
  strip_tac >>
  `~is_pointer_preserving_op (EL r closing.bb_instructions).inst_opcode` by
    fs[extend_restore_ok_def, is_pointer_preserving_op_def] >>
  `pointer_derived_vars fn {root} SUBSET owned` by
    (irule ptr_derived_least >> simp[] >> metis_tac[]) >>
  simp[inl_restore_confined_def] >>
  metis_tac[SUBSET_DEF]
QED

Theorem extend_window_confined_from_emitted_slice:
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [root] /\
  (!inst. MEM inst (fn_insts fn) ==> MEM inst (state_insts final)) /\
  shape_base_state ready /\ cs_extends restored final /\
  extend_copy_output_frame [] ready restored /\
  added_insts ready restored =
    [EL a opening.bb_instructions] ++ inl_restore_interior opening a mids closing r ++
    [EL r closing.bb_instructions] /\
  (!w. MEM (Var w) (EL a opening.bb_instructions).inst_operands ==>
       not_fresh_at ready w) /\
  (!w. ~not_fresh_at ready w /\ not_fresh_at restored w ==>
       EVERY (\i. ~MEM (Var w) i.inst_operands) (added_insts restored final)) ==>
  inl_restore_confined fn opening a mids closing r /\
  pointer_derived_vars fn {root} SUBSET
    {w | ~not_fresh_at ready w /\ not_fresh_at restored w}
Proof
  strip_tac >>
  `cs_extends ready restored /\
   (!i w. MEM i (added_insts ready restored) /\ MEM w i.inst_outputs ==>
          ~not_fresh_at ready w /\ not_fresh_at restored w)` by
    (qpat_assum `extend_copy_output_frame [] ready restored` mp_tac >>
     simp_tac std_ss [extend_copy_output_frame_def, ci_mono_def, MEM] >>
     rpt strip_tac >> res_tac) >>
  `MEM (EL a opening.bb_instructions) (added_insts ready restored)` by simp[] >>
  `~not_fresh_at ready root /\ not_fresh_at restored root` by metis_tac[MEM] >>
  irule extend_copy_confined >> simp[] >>
  conj_tac
  >- (rpt strip_tac >>
      `MEM i (state_insts final)` by res_tac >>
      `MEM i (state_insts ready) \/ MEM i (added_insts ready restored) \/
       MEM i (added_insts restored final)` by metis_tac[state_insts_cs_extends, MEM_APPEND]
      >- (qpat_x_assum `shape_base_state ready` mp_tac >>
          simp_tac std_ss [shape_base_state_def] >> metis_tac[])
      >- (qpat_x_assum `MEM i (added_insts ready restored)` mp_tac >>
          asm_simp_tac std_ss [MEM_APPEND, MEM] >> metis_tac[])
      >- (qpat_x_assum `!w. _ ==> EVERY _ (added_insts restored final)`
            (qspec_then `w` mp_tac) >>
          simp_tac std_ss [EVERY_MEM] >> metis_tac[])) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!i w. MEM i (added_insts ready restored) /\ _ ==> _`
    (qspecl_then [`i`,`w`] mp_tac) >> simp[]
QED

Theorem extend_window_confined_from_emission:
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [root] /\
  fn.fn_blocks = all_blocks final /\
  shape_base_state ready /\ cs_extends restored final /\
  extend_copy_output_frame [] ready restored /\
  added_insts ready restored =
    [EL a opening.bb_instructions] ++ inl_restore_interior opening a mids closing r ++
    [EL r closing.bb_instructions] /\
  (!w. MEM (Var w) (EL a opening.bb_instructions).inst_operands ==>
       not_fresh_at ready w) /\
  (!w. ~not_fresh_at ready w /\ not_fresh_at restored w ==>
       EVERY (\i. ~MEM (Var w) i.inst_operands) (added_insts restored final)) ==>
  inl_restore_confined fn opening a mids closing r /\
  pointer_derived_vars fn {root} SUBSET
    {w | ~not_fresh_at ready w /\ not_fresh_at restored w}
Proof
  strip_tac >> irule extend_window_confined_from_emitted_slice >>
  goal_assum (drule_at Any) >>
  simp[fn_insts_def, fn_insts_blocks_flat, state_insts_def] >>
  metis_tac[]
QED

Theorem extend_window_decode_from_emitted_slice:
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [root] /\
  inl_restore_confined fn opening a mids closing r /\
  extend_copy_output_frame [] ready restored /\
  added_insts ready restored =
    [EL a opening.bb_instructions] ++ inl_restore_interior opening a mids closing r ++
    [EL r closing.bb_instructions] /\
  (!P. extend_copy_reads P (inl_restore_interior opening a mids closing r) ==>
       EVERY (extend_copy_asserts P) (extend_copy_window_slices opening a mids closing r)) ==>
  extend_decode_window_ok fn opening a mids closing r
Proof
  strip_tac >> irule extend_decode_window_from_slices >>
  simp[GSYM extend_copy_window_slices_def] >>
  first_x_assum irule >>
  simp[extend_copy_reads_def] >> rpt strip_tac >>
  `v <> root` by (fs[extend_restore_ok_def, LET_THM, inl_restore_interior_def, EVERY_MEM] >>
    Cases_on `opening = closing` >> fs[] >> metis_tac[]) >>
  drule_all pointer_derived_output_source >> strip_tac >>
  rename1 `MEM producer (fn_insts fn)` >>
  `MEM producer (inl_restore_interior opening a mids closing r)` by
    (gvs[inl_restore_confined_def] >>
     `(EL r closing.bb_instructions).inst_opcode = SETFMP` by fs[extend_restore_ok_def] >>
     `~is_pointer_preserving_op (EL r closing.bb_instructions).inst_opcode` by
       simp[is_pointer_preserving_op_def] >>
     metis_tac[]) >>
  `producer = i` by
    (qpat_x_assum `extend_copy_output_frame _ _ _` mp_tac >>
     simp_tac std_ss [extend_copy_output_frame_def, MEM_APPEND, MEM] >>
     strip_tac >>
     qpat_x_assum `!i j v. _ ==> i = j`
       (qspecl_then [`i`,`producer`,`v`] mp_tac) >> simp[] >> metis_tac[]) >>
  gvs[] >> metis_tac[]
QED

(* An unwritten path from the restore successor can reach a private use
   only by entering the window again. The local definite-assignment fact
   then applies at that entry, even in a dead part of the function. *)
Theorem extend_copy_redefined_from_entry:
  ~inside (closing.bb_label,SUC r) /\
  (!v p q. v IN owned /\ ~inside p /\ inside q /\
     inl_restore_unwritten_edge fn v p q ==> q = entry) /\
  (!v lbl k bb i. v IN owned /\
     lookup_block lbl fn.fn_blocks = SOME bb /\ get_instruction bb k = SOME i /\
     MEM (Var v) i.inst_operands ==>
     inside (lbl,k) /\ ~RTC (inl_restore_unwritten_edge fn v) entry (lbl,k)) ==>
  inl_restore_redefined_before_use fn closing r owned
Proof
  simp[inl_restore_redefined_before_use_def] >> strip_tac >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  `!p. RTC (inl_restore_unwritten_edge fn v) (closing.bb_label,SUC r) p ==>
       inside p ==> RTC (inl_restore_unwritten_edge fn v) entry p` by
    (ho_match_mp_tac RTC_ALT_RIGHT_INDUCT >> simp[] >>
     metis_tac[RTC_RULES_RIGHT1]) >>
  metis_tac[]
QED
