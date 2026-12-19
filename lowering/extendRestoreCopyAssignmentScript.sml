Theory extendRestoreCopyAssignment
Ancestors
  loweringCallBudgetHistory venomInst list arithmetic

Theorem restore_window_endpoints_outside_mids:
  extend_restore_ok bbs opening a mids closing r ==>
  ~MEM opening mids /\ ~MEM closing mids
Proof
  rw[extend_restore_ok_def, LET_THM] >>
  fs[EVERY_MEM, MEM_MAP, MEM_FLAT] >>
  metis_tac[EL_MEM]
QED

Definition extend_copy_assigned_at_def:
  extend_copy_assigned_at input lo insts k v <=>
    input v \/ ?j. lo <= j /\ j < k /\ MEM v (EL j insts).inst_outputs
End

Definition extend_copy_block_assignment_def:
  extend_copy_block_assignment labels input lo hi bb <=>
    !k. lo <= k /\ k < hi ==>
      (!v. MEM (Var v) (EL k bb.bb_instructions).inst_operands ==>
           extend_copy_assigned_at input lo bb.bb_instructions k v) /\
      (!dst v. MEM dst (extend_window_targets (EL k bb.bb_instructions)) /\
               labels dst v ==>
           extend_copy_assigned_at input lo bb.bb_instructions (SUC k) v)
End

Theorem extend_copy_assigned_at_start[simp]:
  extend_copy_assigned_at input lo insts lo v <=> input v
Proof
  simp[extend_copy_assigned_at_def] >>
  metis_tac[DECIDE ``!x y. y <= x /\ x < y ==> F``]
QED

Theorem extend_copy_assigned_at_suc:
  extend_copy_assigned_at input lo insts (SUC k) v <=>
  extend_copy_assigned_at input lo insts k v \/
  lo <= k /\ MEM v (EL k insts).inst_outputs
Proof
  simp[extend_copy_assigned_at_def] >>
  metis_tac[DECIDE ``j < SUC k <=> j < k \/ j = k``]
QED

Theorem extend_copy_assigned_at_next:
  ~MEM v (EL k insts).inst_outputs ==>
  (extend_copy_assigned_at input lo insts (SUC k) v <=>
   extend_copy_assigned_at input lo insts k v)
Proof
  simp[extend_copy_assigned_at_suc]
QED

Theorem extend_copy_assigned_at_split:
  lo <= cut /\ cut <= k ==>
  (extend_copy_assigned_at input lo insts k v <=>
   extend_copy_assigned_at (extend_copy_assigned_at input lo insts cut) cut insts k v)
Proof
  strip_tac >> simp[extend_copy_assigned_at_def] >>
  metis_tac[DECIDE ``lo <= j /\ j < k ==>
                     (lo <= j /\ j < cut) \/ (cut <= j /\ j < k)``,
            LESS_EQ_TRANS, LESS_LESS_EQ_TRANS]
QED

Theorem extend_copy_assigned_at_append:
  k <= LENGTH xs ==>
  (extend_copy_assigned_at input lo (xs ++ ys) k v <=>
   extend_copy_assigned_at input lo xs k v)
Proof
  strip_tac >>
  `!j. j < k ==> EL j (xs ++ ys) = EL j xs` by
    (rpt strip_tac >> `j < LENGTH xs` by decide_tac >> simp[EL_APPEND_EQN]) >>
  simp[extend_copy_assigned_at_def] >> metis_tac[]
QED

Theorem extend_copy_assigned_at_input_mono:
  (!v. input v ==> larger v) /\ extend_copy_assigned_at input lo xs k w ==>
  extend_copy_assigned_at larger lo xs k w
Proof
  simp[extend_copy_assigned_at_def] >> metis_tac[]
QED

Theorem extend_copy_assigned_at_compose:
  lo <= cut /\ cut <= k /\
  (!w. middle w ==> extend_copy_assigned_at input lo xs cut w) /\
  extend_copy_assigned_at middle cut xs k v ==>
  extend_copy_assigned_at input lo xs k v
Proof
  simp[extend_copy_assigned_at_def] >>
  metis_tac[LESS_EQ_TRANS, LESS_LESS_EQ_TRANS]
QED

Theorem extend_copy_block_assignment_split:
  lo <= cut /\ cut <= hi /\
  extend_copy_block_assignment labels input lo cut bb /\
  extend_copy_block_assignment labels
    (extend_copy_assigned_at input lo bb.bb_instructions cut) cut hi bb ==>
  extend_copy_block_assignment labels input lo hi bb
Proof
  simp[extend_copy_block_assignment_def] >> strip_tac >>
  rpt gen_tac >> strip_tac >> Cases_on `k < cut`
  >- metis_tac[] >>
  `cut <= k /\ cut <= SUC k` by decide_tac >>
  metis_tac[extend_copy_assigned_at_split]
QED
