Theory asmStepsGasReadingsAppend
Ancestors
  asmFrameLocalStep stackOpSim asmSem asmIR arithmetic list

Theorem asm_steps_gas_readings_append:
  !n a.
    (!m b. m < n /\ asm_steps labels pcs prog m a = AsmOK b /\
           b.as_pc < LENGTH prog /\ EL b.as_pc prog = AsmOp "GAS" ==>
           b.as_gas_readings <> []) ==>
    asm_steps labels pcs prog n (a with as_gas_readings := a.as_gas_readings ++ tail) =
    case asm_steps labels pcs prog n a of
      AsmOK b => AsmOK (b with as_gas_readings := b.as_gas_readings ++ tail)
    | AsmHalt b => AsmHalt (b with as_gas_readings := b.as_gas_readings ++ tail)
    | AsmRevert b => AsmRevert (b with as_gas_readings := b.as_gas_readings ++ tail)
    | AsmFault b => AsmFault (b with as_gas_readings := b.as_gas_readings ++ tail)
    | AsmError err => AsmError err
Proof
  Induct >- simp[asm_steps_def] >>
  gen_tac >> strip_tac >>
  qpat_x_assum `!a. _` (qspec_then `a` mp_tac) >>
  (impl_tac >- (rpt strip_tac >>
    qpat_assum `!m b. _` (qspecl_then [`m`, `b`] mp_tac) >> simp[])) >>
  strip_tac >>
  REWRITE_TAC[ADD1, asm_steps_add] >>
  Cases_on `asm_steps labels pcs prog n a` >> fs[] >>
  rename1 `asm_steps labels pcs prog n a = AsmOK b` >>
  PURE_REWRITE_TAC[ONE, asm_steps_def] >>
  Cases_on `b.as_pc < LENGTH prog` >> simp[GREATER_EQ, GSYM NOT_LESS] >>
  mp_tac (Q.INST [`a` |-> `b`, `inst` |-> `EL b.as_pc prog`,
                 `pc` |-> `pcs`] asm_step_gas_readings_append) >>
  (impl_tac >- (Cases_on `EL b.as_pc prog = AsmOp "GAS"` >> simp[] >>
    qpat_assum `!m b. _` (qspecl_then [`n`, `b`] mp_tac) >> simp[])) >>
  disch_then (PURE_ONCE_REWRITE_TAC o single) >>
  Cases_on `asm_step labels pcs (EL b.as_pc prog) b` >> simp[]
QED
