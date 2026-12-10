Theory o1FmpOpcodePreservation
Ancestors
  fmpLowerDefs fmpStepPredicateTransport
  fmpStepRewrite fmpStepRewriteSupply fmpStepRewriteOrigin
  fmpStepRestrictionClosure callLayoutDefs venomInst list

Theorem fmp_lower_inst_opcode_absence[local]:
  (op = RETURNDATACOPY \/ op = CREATE \/ op = CREATE2) /\ inst.inst_opcode <> op /\
  fmp_lower_inst infos ctx runner s inst = SOME (out,s') ==>
  EVERY (\j. j.inst_opcode <> op) out
Proof
  rpt strip_tac >>
  gvs[fmp_lower_inst_def, AllCaseEqs(), mk_inst_def]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  drule fmp_lower_function_every >>
  disch_then (qspec_then `\j. j.inst_opcode <> op` mp_tac) >>
  (impl_tac >- (qpat_x_assum `op = _ \/ _` strip_assume_tac >> (rpt conj_tac
    >- fs[]
    >- (rpt strip_tac >> irule fmp_lower_inst_opcode_absence >>
        gvs[EVERY_MEM] >> metis_tac[])
    >- (rpt strip_tac >>
        drule_at (Pat `fmp_emit_restores _ _ _ = _`) fmp_emit_restores_every >>
        disch_then irule >> gvs[mk_inst_def]) >>
    rpt strip_tac >>
    gvs[fmp_make_root_layout_def, AllCaseEqs(), mk_inst_def,
        set_param_index_def, OPTION_TO_LIST_def] >>
    drule split_fmp_entry_retpc_restrictions >>
    rw[EVERY_MEM] >> gvs[OPTION_TO_LIST_def]))) >> simp[]
QED
*)
Theorem fmp_lower_function_opcode_absence:
  (op = RETURNDATACOPY \/ op = CREATE \/ op = CREATE2) /\
  fmp_lower_function ctx s fn = SOME (fn',s') /\
  EVERY (\j. j.inst_opcode <> op) (fn_insts fn) ==>
  EVERY (\j. j.inst_opcode <> op) (fn_insts fn')
Proof
  `!labels cfg ends runner t roots t' lbl r.
     fmp_make_entry_roots cfg ends runner t labels = SOME (roots,t') /\
     FLOOKUP roots lbl = SOME r ==> r.inst_opcode = INITIAL_FMP` by
    (Induct >- simp[fmp_make_entry_roots_def, finite_mapTheory.FLOOKUP_EMPTY] >>
     rpt gen_tac >>
     rename1 `fmp_make_entry_roots _ _ _ _ (head::tail) = _` >>
     simp[fmp_make_entry_roots_def, AllCaseEqs()] >>
     rpt strip_tac >> gvs[finite_mapTheory.FLOOKUP_UPDATE] >>
     Cases_on `head = lbl`
     >- gvs[mk_inst_def] >>
     gvs[] >> metis_tac[]) >>
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  drule fmp_lower_function_every >>
  disch_then (qspec_then `\j. j.inst_opcode <> op` mp_tac) >>
  (impl_tac >- (qpat_x_assum `op = _ \/ _` strip_assume_tac >> (rpt conj_tac
    >- fs[]
    >- (rpt strip_tac >> irule fmp_lower_inst_opcode_absence >>
        gvs[EVERY_MEM] >> metis_tac[])
    >- (rpt strip_tac >>
        drule_at (Pat `fmp_emit_restores _ _ _ = _`) fmp_emit_restores_every >>
        disch_then irule >> gvs[mk_inst_def])
    >- (rpt strip_tac >>
        gvs[fmp_make_root_layout_def, AllCaseEqs(), mk_inst_def,
            set_param_index_def, OPTION_TO_LIST_def] >>
        drule split_fmp_entry_retpc_restrictions >>
        rw[EVERY_MEM] >> gvs[OPTION_TO_LIST_def]) >>
    rpt strip_tac >>
    `j.inst_opcode = INITIAL_FMP` by
      (first_x_assum irule >> metis_tac[]) >>
    simp[]))) >> simp[]
QED
