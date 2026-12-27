Theory invokeCopyFwdOperandEdits
Ancestors
  internalReturnCopyFwdDefs readonlyInvokeCopyFwdPlan invokeCopyFwdCommonDefs
  indexedLists list passSharedDefs venomWf readonlyInvokeCopyFwdDefs

Triviality copy_forward_phi_before_mcopy:
  bb_well_formed bb /\ k < LENGTH bb.bb_instructions /\
  (EL k bb.bb_instructions).inst_opcode = MCOPY /\
  i < LENGTH bb.bb_instructions /\ (EL i bb.bb_instructions).inst_opcode = PHI ==>
  i < k
Proof
  simp[bb_well_formed_def] >> strip_tac >>
  Cases_on `i = k` >- gvs[] >>
  first_x_assum (qspecl_then [`k`, `i`] mp_tac) >> simp[] >> decide_tac
QED

Theorem ircf_forwarded_operands:
  ircf_try_forward ctx bb k = SOME xs /\ bb_well_formed bb ==>
  ?src root.
    LENGTH xs = LENGTH bb.bb_instructions /\
    k < LENGTH bb.bb_instructions /\
    (EL k bb.bb_instructions).inst_opcode = MCOPY /\
    MEM (Var src) (EL k bb.bb_instructions).inst_operands /\
    icf_assign_root ctx.icf_multi_defined ctx.icf_dfg {} src = SOME root /\
    (!i. i < LENGTH xs /\ (EL i xs).inst_opcode = PHI ==>
        EL i xs = EL i bb.bb_instructions) /\
    (!i v. i < LENGTH xs /\ MEM (Var v) (EL i xs).inst_operands ==>
        MEM (Var v) (EL i bb.bb_instructions).inst_operands \/ k < i /\ v = root)
Proof
  strip_tac >>
  drule_then strip_assume_tac ircf_try_forward_prefix_and_copy >>
  drule_then strip_assume_tac ircf_try_forward_inst_fields >>
  drule_then strip_assume_tac ircf_try_forward_update >>
  qexistsl [`src`, `src_root`] >> simp[] >>
  conj_tac
  >- (rpt strip_tac >>
      Cases_on `i = k` >- gvs[mk_nop_inst_def] >>
      `(EL i bb.bb_instructions).inst_opcode = PHI` by (gvs[EL_MAPi] >> IF_CASES_TAC >> gvs[]) >>
      drule_all_then assume_tac copy_forward_phi_before_mcopy >>
      qpat_x_assum `!i. i < k ==> _` (qspec_then `i` mp_tac) >>
      simp[EL_MAPi]) >>
  rpt strip_tac >>
  Cases_on `i < k` >- gvs[] >>
  Cases_on `i = k` >- gvs[mk_nop_inst_def] >>
  `k < i` by decide_tac >>
  qpat_x_assum `MEM (Var v) _` mp_tac >> simp[EL_MAPi] >>
  IF_CASES_TAC >> simp[MEM_MAP] >> strip_tac >>
  Cases_on `op` >> gvs[AllCaseEqs()]
QED

Theorem ricf_forwarded_operands:
  ricf_event_ok e bb /\ bb_well_formed bb ==>
  LENGTH (ricf_event_apply e bb).bb_instructions = LENGTH bb.bb_instructions /\
  e.rfe_index < LENGTH bb.bb_instructions /\
  (EL e.rfe_index bb.bb_instructions).inst_opcode = MCOPY /\
  (!v. ricf_event_source e bb = Var v ==>
    MEM (Var v) (EL e.rfe_index bb.bb_instructions).inst_operands \/
    ?src. MEM (Var src) (EL e.rfe_index bb.bb_instructions).inst_operands /\
      icf_assign_root e.rfe_ctx.icf_multi_defined e.rfe_ctx.icf_dfg {} src = SOME v) /\
  (!i. i < LENGTH (ricf_event_apply e bb).bb_instructions /\
       (EL i (ricf_event_apply e bb).bb_instructions).inst_opcode = PHI ==>
       EL i (ricf_event_apply e bb).bb_instructions = EL i bb.bb_instructions) /\
  (!i v. i < LENGTH (ricf_event_apply e bb).bb_instructions /\
       MEM (Var v) (EL i (ricf_event_apply e bb).bb_instructions).inst_operands ==>
       MEM (Var v) (EL i bb.bb_instructions).inst_operands \/
       e.rfe_index < i /\ ricf_event_source e bb = Var v)
Proof
  strip_tac >>
  drule_then strip_assume_tac ricf_event_prefix_and_copy >>
  drule_then strip_assume_tac ricf_event_copy_shape >>
  fs[ricf_event_copy_def] >>
  rpt conj_tac
  >- (gen_tac >> Cases_on `e.rfe_source` >> simp[ricf_event_source_def] >>
      strip_tac >> gvs[] >>
      qpat_x_assum `ricf_event_ok _ _`
        (mp_tac o REWRITE_RULE [ricf_event_ok_def, ricf_try_forward_def]) >>
      simp[] >> strip_tac >> gvs[AllCaseEqs()] >>
      Cases_on `src` >> gvs[icf_assign_root_op_def, AllCaseEqs()] >>
      disj2_tac >> metis_tac[])
  >- (rpt strip_tac >>
      `(EL i bb.bb_instructions).inst_opcode = PHI` by
        (qpat_x_assum `(EL i (ricf_event_apply e bb).bb_instructions).inst_opcode = PHI` mp_tac >>
         simp[ricf_event_apply_def, ricf_apply_forward_def, EL_MAPi] >>
         rpt (IF_CASES_TAC >> gvs[mk_nop_inst_def])) >>
      drule_all_then assume_tac copy_forward_phi_before_mcopy >> simp[]) >>
  rpt strip_tac >>
  Cases_on `i < e.rfe_index` >- gvs[] >>
  Cases_on `i = e.rfe_index` >- gvs[mk_nop_inst_def] >>
  `e.rfe_index < i` by decide_tac >>
  qpat_x_assum `MEM (Var v) _` mp_tac >>
  simp[ricf_event_apply_def, ricf_apply_forward_def, EL_MAPi] >>
  IF_CASES_TAC >> simp[MEM_EL, EL_MAPi, PULL_EXISTS] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >> metis_tac[]
QED
