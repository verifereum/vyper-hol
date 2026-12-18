Theory asmWindowCexitGasReadingsAppend
Ancestors
  asmStepsGasReadingsAppend asmFrameLocalStep asmSem asmIR rich_list list

Theorem window_cexit_gas_readings_append:
  (!m b. m < n /\
         asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q m a = AsmOK b /\
         b.as_pc < LENGTH q /\ EL b.as_pc q = AsmOp "GAS" ==>
         b.as_gas_readings <> []) /\
  (\r.
    (?out. r = AsmRevert out /\ isPREFIX out.as_requests RQ) \/
    (?out. r = AsmFault out /\ isPREFIX out.as_requests RQ) \/
    (?c c' v off stk. r = AsmOK c /\ c.as_pc < LENGTH q /\
       MEM (EL c.as_pc q) [AsmOp "CREATE"; AsmOp "CREATE2"] /\
       c.as_stack = v :: off :: SZ :: stk /\
       LENGTH c.as_requests = LENGTH RQ /\
       asm_step (SND (compute_label_offsets q)) (build_offset_to_pc q) (EL c.as_pc q) c = AsmOK c' /\
       LENGTH RQ < LENGTH c'.as_requests))
    (asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n
      (a with as_gas_readings := a.as_gas_readings ++ tail)) ==>
  (\r.
    (?out. r = AsmRevert out /\ isPREFIX out.as_requests RQ) \/
    (?out. r = AsmFault out /\ isPREFIX out.as_requests RQ) \/
    (?c c' v off stk. r = AsmOK c /\ c.as_pc < LENGTH q /\
       MEM (EL c.as_pc q) [AsmOp "CREATE"; AsmOp "CREATE2"] /\
       c.as_stack = v :: off :: SZ :: stk /\
       LENGTH c.as_requests = LENGTH RQ /\
       asm_step (SND (compute_label_offsets q)) (build_offset_to_pc q) (EL c.as_pc q) c = AsmOK c' /\
       LENGTH RQ < LENGTH c'.as_requests))
    (asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n a)
Proof
  BETA_TAC >> disch_then (CONJUNCTS_THEN2 assume_tac mp_tac) >>
  mp_tac (Q.SPECL [`n`, `a`] (Q.INST [
    `labels` |-> `SND (compute_label_offsets q)`, `pcs` |-> `build_offset_to_pc q`,
    `prog` |-> `q`] asm_steps_gas_readings_append)) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (PURE_ONCE_REWRITE_TAC o single) >>
  Cases_on `asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n a` >>
  simp[] >> strip_tac >>
  rename1 `asm_steps _ _ q n a = AsmOK b` >>
  mp_tac (Q.INST [`labels` |-> `SND (compute_label_offsets q)`,
                 `pc` |-> `build_offset_to_pc q`, `inst` |-> `EL b.as_pc q`,
                 `a` |-> `b`] asm_step_gas_readings_append) >>
  (impl_tac >- fs[]) >>
  disch_then (fn th => fs[th]) >>
  Cases_on `asm_step (SND (compute_label_offsets q)) (build_offset_to_pc q)
    (EL b.as_pc q) b` >> gvs[] >>
  metis_tac[]
QED
