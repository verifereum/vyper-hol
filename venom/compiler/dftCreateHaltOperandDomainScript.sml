Theory dftCreateHaltOperandDomain
Ancestors
  dftCreateHaltSchedule dftStructural venomInst list pred_set

Theorem create_halt_flip_prefix_outputs[local]:
  !xs ys v.
    LIST_REL (\i a. a = i \/ (a = flip_operands i /\ is_flippable i.inst_opcode)) xs ys ==>
    (EXISTS (\i. MEM v i.inst_outputs) xs <=> EXISTS (\i. MEM v i.inst_outputs) ys)
Proof
  Induct >> simp[LIST_REL_CONS1] >> rpt strip_tac >> gvs[] >>
  first_x_assum drule >> simp[]
QED

Theorem create_halt_flip_operand_domain:
  LIST_REL (\i a. a = i \/ (a = flip_operands i /\ is_flippable i.inst_opcode)) xs ys /\
  (!a i b v. xs = a ++ i::b /\ MEM v (inst_uses i) ==>
    v IN D \/ EXISTS (\x. MEM v x.inst_outputs) a) ==>
  !a i b v. ys = a ++ i::b /\ MEM v (inst_uses i) ==>
    v IN D \/ EXISTS (\x. MEM v x.inst_outputs) a
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> gvs[] >>
  qpat_x_assum `LIST_REL _ _ (a ++ i::b)` mp_tac >>
  PURE_ONCE_REWRITE_TAC[LIST_REL_SPLIT2] >>
  disch_then (qx_choose_then `pre` (qx_choose_then `suf` strip_assume_tac)) >>
  qpat_x_assum `LIST_REL _ suf (i::b)` mp_tac >>
  simp[LIST_REL_CONS2] >>
  disch_then (qx_choose_then `h` (qx_choose_then `post`
    (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac assume_tac)))) >>
  `MEM v (inst_uses h)` by
    (qpat_x_assum `i = h \/ _` strip_assume_tac >> gvs[] >>
     drule_then (mp_tac o CONJUNCT1) create_halt_flip_fields >>
     simp[EXTENSION] >> disch_then (qspec_then `v` mp_tac) >> simp[]) >>
  `EXISTS (\x. MEM v x.inst_outputs) pre <=> EXISTS (\x. MEM v x.inst_outputs) a` by
    metis_tac[create_halt_flip_prefix_outputs] >>
  qpat_x_assum `!p j q u. _ ==> _` (qspecl_then [`pre`, `h`, `post`, `v`] mp_tac) >>
  simp[]
QED
