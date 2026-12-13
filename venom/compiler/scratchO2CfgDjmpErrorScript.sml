Theory scratchO2CfgDjmpError
Ancestors
  o2DataLayout venomExecProofs venomExecSemantics list

Triviality scratch_extract_mapped_labels:
  !ls. extract_labels (MAP Label ls) = SOME ls
Proof
  Induct >> simp[extract_labels_def]
QED

Theorem scratch_cfg_djmp_error_back:
  inst8.inst_opcode = DJMP /\ inst9.inst_opcode = DJMP /\
  inst8.inst_operands = sel :: MAP Label targets /\
  inst9.inst_operands = sel :: MAP Label (MAP (relabel_label rels) targets) /\
  eval_operand sel s8 = eval_operand sel s9 /\
  (!l. MEM l targets ==>
       FLOOKUP s9.vs_labels (relabel_label rels l) = FLOOKUP s8.vs_labels l) /\
  djmp_targets_resolve s9.vs_labels C9 /\
  MEM fn9 C9.ctx_functions /\ MEM inst9 (fn_insts fn9) /\
  step_inst 0 C9 inst9 s9 = Error err ==>
  ?err8. step_inst 0 C8 inst8 s8 = Error err8
Proof
  strip_tac >>
  `!l a. MEM l targets /\ resolve_label_addr s8.vs_labels a = SOME l ==>
      resolve_label_addr s9.vs_labels a = SOME (relabel_label rels l)` by
    (rpt strip_tac >>
     `ctx_djmp_listed C9 (relabel_label rels l)` by
       (simp[ctx_djmp_listed_def] >>
        qexistsl_tac [`fn9`, `inst9`, `sel`, `MAP Label (MAP (relabel_label rels) targets)`] >>
        simp[MEM_MAP] >> metis_tac[]) >>
     qpat_assum `djmp_targets_resolve _ _`
       (drule_then strip_assume_tac o REWRITE_RULE [djmp_targets_resolve_def]) >>
     `FLOOKUP s8.vs_labels l = SOME a` by
       (qpat_assum `resolve_label_addr s8.vs_labels a = SOME l`
          (qspec_then `l` mp_tac o MATCH_MP resolve_label_addr_some_unique) >>
        simp[]) >>
     `FLOOKUP s9.vs_labels (relabel_label rels l) = SOME a` by
       (qpat_assum `!l. MEM l targets ==> _` (qspec_then `l` mp_tac) >> simp[]) >>
     gvs[]) >>
  qpat_x_assum `step_inst 0 C9 inst9 s9 = Error err` mp_tac >>
  simp[step_inst_non_invoke, step_inst_base_def, scratch_extract_mapped_labels] >>
  Cases_on `eval_operand sel s9` >> simp[] >>
  rename1 `eval_operand sel s9 = SOME a` >>
  Cases_on `resolve_label_addr s8.vs_labels a` >> simp[] >>
  strip_tac >>
  rename1 `resolve_label_addr s8.vs_labels a = SOME l` >>
  Cases_on `MEM l targets` >> simp[] >>
  `resolve_label_addr s9.vs_labels a = SOME (relabel_label rels l)` by metis_tac[] >>
  `MEM (relabel_label rels l) (MAP (relabel_label rels) targets)` by
    (simp[MEM_MAP] >> qexists_tac `l` >> simp[]) >>
  gvs[]
QED

Theorem scratch_dft_djmp_error_back:
  inst.inst_opcode = DJMP /\ inst.inst_operands = sel :: ops /\
  eval_operand sel s7 = eval_operand sel s8 /\
  s7.vs_labels = s8.vs_labels /\
  step_inst 0 C8 inst s8 = Error err ==>
  step_inst 0 C7 inst s7 = Error err
Proof
  strip_tac >>
  qpat_x_assum `step_inst 0 C8 inst s8 = Error err` mp_tac >>
  simp[step_inst_non_invoke, step_inst_base_def] >>
  rpt CASE_TAC >> gvs[]
QED
