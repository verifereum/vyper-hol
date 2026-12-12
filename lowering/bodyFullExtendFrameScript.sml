Theory bodyFullExtendFrame
Ancestors
  typedMemoryCopy bodyPtrDefs exprLoweringProps freshWrites
  compileEnv venomState valueEncodingDefs words arithmetic

(* Scratch bytes may remain in memory after SETFMP. They start at the
   restored FMP, above the static allocations and constructor data. *)
Theorem extend_restored_frame:
  typed_copy_state_frame sa (w2n s.vs_fmp) scratch_len
    (s with vs_fmp := u.vs_fmp) u /\
  typed_copy_state_frame sm dest len u (t with vs_fmp := u.vs_fmp) /\
  t.vs_fmp = s.vs_fmp /\ ci_mono sa sm /\
  (!x. not_fresh_at sa x ==> FLOOKUP Gu x = FLOOKUP G x /\
    op_taint tu (Var x) = op_taint tn (Var x)) /\
  (!x. not_fresh_at sm x ==> FLOOKUP Gf x = FLOOKUP Gu x /\
    op_taint tf (Var x) = op_taint tu (Var x)) /\
  tu.t_stor = tn.t_stor /\ tu.t_trans = tn.t_trans /\ tu.t_imm = tn.t_imm /\
  tf.t_stor = tu.t_stor /\ tf.t_trans = tu.t_trans /\ tf.t_imm = tu.t_imm /\
  (!i. i < w2n s.vs_fmp ==> (i IN tu.t_mem <=> i IN tn.t_mem)) /\
  (!i. ~(dest <= i /\ i < dest+len) ==> (i IN tf.t_mem <=> i IN tu.t_mem)) ==>
  (t with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory;
            vs_prev_bb := s.vs_prev_bb; vs_current_bb := s.vs_current_bb;
            vs_inst_idx := s.vs_inst_idx|>) = s /\
  LENGTH s.vs_memory <= LENGTH t.vs_memory /\
  (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
    FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
  (!a n. a+n <= w2n s.vs_fmp /\ (a+n <= dest \/ dest+len <= a) ==>
    mem_bytes_at a n t.vs_memory = mem_bytes_at a n s.vs_memory) /\
  (!i. i < w2n s.vs_fmp /\ ~(dest <= i /\ i < dest+len) ==>
    (i IN tf.t_mem <=> i IN tn.t_mem)) /\
  tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!x. not_fresh_at sa x ==> not_fresh_at sm x` by metis_tac[ci_mono_def, not_fresh_at_mono] >>
  fs[typed_copy_state_frame_def, typed_copy_frame_def,
     venom_state_component_equality, lookup_var_def] >>
  rpt conj_tac >> rpt strip_tac >> metis_tac[LESS_EQ_TRANS]
QED
