Theory functionInlinerRestoreLiveness
Ancestors
  functionInlinerRestoreContract functionInlinerRestoreDiscipline
  frameOriginHistoryPreservation frameOriginHistoryCompletedWrites
  lowerDloadPtrClosure pointerConfinedDefs loweringCallBudgetHistory
  unitShapeDefs venomExecProofs venomExecSemantics venomWf venomInst venomState
  finite_map pred_set relation list arithmetic

(* Discarded names must be written again before any later operand can read
   them. PHIs and return-PC variables cannot read these names. *)
Overload inl_boundary_unwritten =
  ``\fn lbl k discarded.
    !v. v IN discarded ==> ?closing r roots.
      v IN roots /\ inl_restore_redefined_before_use fn closing r roots /\
      RTC (inl_restore_unwritten_edge fn v) (closing.bb_label,SUC r) (lbl,k)``

Triviality inl_first_cut_unwritten_next:
  inl_boundary_unwritten fn lbl k discarded /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ get_instruction bb k = SOME i /\
  ~is_terminator i.inst_opcode ==>
  (!v. v IN discarded ==> ~MEM (Var v) i.inst_operands) /\
  inl_boundary_unwritten fn lbl (SUC k) (discarded DIFF set i.inst_outputs)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  conj_tac
  >- (gen_tac >> disch_tac >>
      qpat_x_assum `!v. v IN discarded ==> _` (qspec_then `v` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
      qpat_x_assum `inl_restore_redefined_before_use _ _ _ _`
        (mp_tac o REWRITE_RULE [inl_restore_redefined_before_use_def]) >>
      disch_then (qspecl_then [`v`,`lbl`,`k`,`bb`,`i`] mp_tac) >> simp[]) >>
  simp[] >> rpt strip_tac >>
  qpat_x_assum `!v. v IN discarded ==> _` (qspec_then `v` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `inl_restore_unwritten_edge fn v (lbl,k) (lbl,SUC k)` by
    (simp[inl_restore_unwritten_edge_def] >> qexistsl_tac [`bb`,`i`] >> simp[]) >>
  qexistsl_tac [`closing`,`r`,`roots`] >> simp[] >>
  metis_tac[RTC_RULES_RIGHT1]
QED

Overload inl_boundary_discarded =
  ``\fn lbl k discarded.
    inl_boundary_unwritten fn lbl k discarded /\
    (!v. v IN discarded ==> ~retpc_var fn v) /\
    (!v i. v IN discarded /\ MEM i (fn_insts fn) /\ i.inst_opcode = PHI ==>
      ~MEM (Var v) i.inst_operands)``

Theorem inl_boundary_discarded_reads:
  inl_boundary_discarded fn lbl k discarded /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ get_instruction bb k = SOME i ==>
  !v. v IN discarded ==> ~MEM (Var v) i.inst_operands
Proof
  strip_tac >> gen_tac >> disch_tac >>
  qpat_x_assum `!v. v IN discarded ==> ?closing r roots. _` (drule_then strip_assume_tac) >>
  qpat_x_assum `inl_restore_redefined_before_use _ _ _ _`
    (mp_tac o PURE_REWRITE_RULE [inl_restore_redefined_before_use_def]) >>
  disch_then (qspecl_then [`v`,`lbl`,`k`,`bb`,`i`] mp_tac) >> simp[]
QED

Theorem inl_first_cut_discarded_next:
  inl_boundary_discarded fn lbl k discarded /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ get_instruction bb k = SOME i /\
  ~is_terminator i.inst_opcode ==>
  (!v. v IN discarded ==> ~MEM (Var v) i.inst_operands) /\
  inl_boundary_discarded fn lbl (SUC k) (discarded DIFF set i.inst_outputs)
Proof
  strip_tac >> drule_all inl_first_cut_unwritten_next >> simp[] >>
  metis_tac[]
QED

Theorem inl_boundary_dalloca_not_retpc:
  retpc_shape_ok fn /\ MEM i (fn_insts fn) /\ i.inst_opcode = DALLOCA /\
  MEM v i.inst_outputs ==>
  !w. w IN pointer_derived_vars fn {v} ==> ~retpc_var fn w
Proof
  strip_tac >>
  ho_match_mp_tac lowerDloadPtrClosureTheory.pointer_derived_vars_induction >>
  simp[] >>
  qpat_x_assum `retpc_shape_ok fn`
    (assume_tac o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE [retpc_shape_ok_def]) >>
  conj_tac
  >- (strip_tac >> qpat_assum `!inst x. _` (qspecl_then [`i`,`v`] mp_tac) >> simp[]) >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  rename1 `is_pointer_preserving_op j.inst_opcode` >>
  rename1 `MEM out j.inst_outputs` >>
  qpat_x_assum `!inst x. _` (qspecl_then [`j`,`out`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (DISJ_CASES_THEN2 assume_tac (DISJ_CASES_THEN strip_assume_tac))
  >- fs[is_pointer_preserving_op_def]
  >- gvs[] >>
  qpat_assum `!y. MEM (Var y) j.inst_operands ==> _` (qspec_then `w` mp_tac) >> simp[]
QED

Theorem inl_first_cut_discarded_restore:
  inl_boundary_discarded fn lbl r discarded /\
  lookup_block lbl fn.fn_blocks = SOME closing /\
  get_instruction closing r = SOME i /\ i.inst_opcode = SETFMP /\ i.inst_outputs = [] /\
  retpc_shape_ok fn /\ extend_restore_ok fn.fn_blocks opening k mids closing r /\
  inl_restore_confined fn opening k mids closing r /\
  (EL k opening.bb_instructions).inst_outputs = [v] /\
  inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {v}) ==>
  (!w. w IN discarded ==> ~MEM (Var w) i.inst_operands) /\
  inl_boundary_discarded fn lbl (SUC r) (discarded UNION pointer_derived_vars fn {v})
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `!w. w IN discarded ==> ~MEM (Var w) i.inst_operands` by
    (mp_tac (Q.INST [`bb` |-> `closing`,`k` |-> `r`] (SPEC_ALL inl_boundary_discarded_reads)) >>
     simp[]) >>
  asm_rewrite_tac[] >>
  `inl_boundary_discarded fn lbl (SUC r) discarded` by
    (mp_tac (Q.INST [`bb` |-> `closing`,`k` |-> `r`] (SPEC_ALL inl_first_cut_discarded_next)) >>
     simp[is_terminator_def]) >>
  `lbl = closing.bb_label` by metis_tac[lookup_block_label] >>
  `MEM (EL k opening.bb_instructions) (fn_insts fn) /\
    (EL k opening.bb_instructions).inst_opcode = DALLOCA` by
    (fs[extend_restore_ok_def, LET_THM, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[EL_MEM]) >>
  `!w. w IN pointer_derived_vars fn {v} ==> ~retpc_var fn w` by
    (mp_tac (Q.INST [`i` |-> `EL k opening.bb_instructions`]
      (SPEC_ALL inl_boundary_dalloca_not_retpc)) >> simp[]) >>
  rpt conj_tac
  >- (gen_tac >> simp[] >> strip_tac
      >- metis_tac[] >>
      qexistsl_tac [`closing`,`r`,`pointer_derived_vars fn {v}`] >> simp[]) >>
  rpt strip_tac >> fs[] >>
  metis_tac[inl_restore_window_phi_no_read]
QED

Triviality inl_boundary_unwritten_phi_prefix:
  lookup_block lbl fn.fn_blocks = SOME bb /\ bb_well_formed bb /\
  phi_prefix_length bb.bb_instructions < LENGTH bb.bb_instructions /\
  v NOTIN origin_phi_writes bb.bb_instructions ==>
  RTC (inl_restore_unwritten_edge fn v) (lbl,0) (lbl,phi_prefix_length bb.bb_instructions)
Proof
  strip_tac >> irule inl_restore_unwritten_interval_path >> simp[] >>
  simp[inl_restore_unwritten_interval_def] >>
  rpt strip_tac >>
  rename1 `k < phi_prefix_length bb.bb_instructions` >>
  `k < LENGTH bb.bb_instructions` by decide_tac >>
  metis_tac[frameOriginHistoryCompletedWritesTheory.origin_phi_writes_index]
QED

Theorem inl_first_cut_discarded_block:
  inl_boundary_discarded fn lbl k discarded /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ get_instruction bb k = SOME i /\
  is_terminator i.inst_opcode /\ i.inst_outputs = [] /\
  MEM sp.vs_current_bb (extend_window_targets i) /\
  lookup_block sp.vs_current_bb fn.fn_blocks = SOME dest /\ bb_well_formed dest /\
  phi_prefix_length dest.bb_instructions < LENGTH dest.bb_instructions ==>
  (!v. v IN discarded ==> ~MEM (Var v) i.inst_operands) /\
  inl_boundary_discarded fn sp.vs_current_bb (phi_prefix_length dest.bb_instructions)
    (discarded DIFF origin_entry_writes fn sp)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `!v. v IN discarded ==> ~MEM (Var v) i.inst_operands` by
    (mp_tac (SPEC_ALL inl_boundary_discarded_reads) >> simp[]) >>
  simp[origin_entry_writes_def] >> rpt strip_tac >>
  qpat_x_assum `!v. v IN discarded ==> ?closing r roots. _`
    (drule_then strip_assume_tac) >>
  `inl_restore_unwritten_edge fn v (lbl,k) (sp.vs_current_bb,0)` by
    (simp[inl_restore_unwritten_edge_def] >> qexistsl_tac [`bb`,`i`] >> simp[]) >>
  drule_all inl_boundary_unwritten_phi_prefix >> strip_tac >>
  qexistsl_tac [`closing`,`r`,`roots`] >> simp[] >>
  metis_tac[RTC_RULES_RIGHT1, RTC_TRANSITIVE, transitive_def]
QED
