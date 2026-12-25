Theory functionInlinerRestoreLiveness
Ancestors
  functionInlinerRestoreContract functionInlinerRestoreDiscipline loweringBudgetDallocaWindows
  frameOriginHistoryPreservation frameOriginHistoryCompletedWrites
  lowerDloadPtrClosure pointerConfinedDefs loweringCallBudgetHistory venomFnInstsProofs
  o1LowerDloadOccurrence ptrDiscipline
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

Triviality inl_boundary_first_prov:
  !ops G H. (!op. MEM op ops ==> op_prov G op = op_prov H op) ==>
    first_prov G ops = first_prov H ops
Proof
  Induct >> simp[first_prov_def] >> rpt gen_tac >> strip_tac >>
  simp[] >> Cases_on `op_prov H h` >> simp[]
QED

Triviality inl_restore_set_prov_project:
  set_prov (DRESTRICT G (COMPL discarded)) outs p =
  DRESTRICT (set_prov G outs p) (COMPL (discarded DIFF set outs))
Proof
  Cases_on `outs` >> simp[set_prov_def] >>
  Cases_on `t` >> Cases_on `p` >>
  rw[set_prov_def, FLOOKUP_EXT, FUN_EQ_THM, FLOOKUP_DRESTRICT, FLOOKUP_UPDATE] >>
  rpt (COND_CASES_TAC >> fs[])
QED

Triviality inl_restore_prov_reads:
  (!v. v IN discarded ==> ~MEM (Var v) i.inst_operands) ==>
  first_prov (DRESTRICT G (COMPL discarded)) i.inst_operands = first_prov G i.inst_operands
Proof
  strip_tac >> irule inl_boundary_first_prov >> Cases >>
  simp[op_prov_def, FLOOKUP_DRESTRICT] >> metis_tac[]
QED

Theorem inl_boundary_output_prov:
  (!v. v IN discarded ==> ~MEM (Var v) i.inst_operands) ==>
  out_prov PG (DRESTRICT G (COMPL discarded)) i post = out_prov PG G i post /\
  occurrence_out owner HP (DRESTRICT H (COMPL discarded)) i post =
    occurrence_out owner HP H i post
Proof
  simp[out_prov_def, occurrence_out_def, inl_restore_prov_reads]
QED

Theorem inl_boundary_prov_step:
  (!v. v IN discarded ==> ~MEM (Var v) i.inst_operands) ==>
  step_prov PG (DRESTRICT G (COMPL discarded)) i post =
    DRESTRICT (step_prov PG G i post) (COMPL (discarded DIFF set i.inst_outputs)) /\
  occurrence_step owner HP (DRESTRICT H (COMPL discarded)) i post =
    DRESTRICT (occurrence_step owner HP H i post)
      (COMPL (discarded DIFF set i.inst_outputs))
Proof
  strip_tac >>
  simp[step_prov_def, occurrence_step_def, inl_boundary_output_prov,
    inl_restore_set_prov_project]
QED

Theorem inl_restore_prov_restrict_outputs:
  set outs SUBSET hidden ==>
  DRESTRICT (set_prov G outs p) (COMPL hidden) = DRESTRICT G (COMPL hidden)
Proof
  simp[SUBSET_DEF] >> strip_tac >>
  Cases_on `outs` >> simp[set_prov_def, DRESTRICT_UNIV] >>
  Cases_on `t` >> Cases_on `p` >>
  rw[set_prov_def, FLOOKUP_EXT, FUN_EQ_THM, FLOOKUP_DRESTRICT, FLOOKUP_UPDATE] >>
  rpt (COND_CASES_TAC >> fs[]) >> metis_tac[]
QED

(* The pre-opening provenance inside a window can omit its derived roots.
   An instruction reading one of those roots can only propagate provenance
   to another omitted variable. *)
Theorem inl_restore_window_prov_step:
  MEM i (fn_insts fn) /\
  (!v. v IN discarded ==> ~MEM (Var v) i.inst_operands) ==>
  DRESTRICT
    (step_prov PG (DRESTRICT G (COMPL (discarded UNION pointer_derived_vars fn {root}))) i post)
    (COMPL (pointer_derived_vars fn {root})) =
  DRESTRICT (step_prov PG G i post)
    (COMPL ((discarded DIFF set i.inst_outputs) UNION pointer_derived_vars fn {root}))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qabbrev_tac `roots = pointer_derived_vars fn {root}` >>
  Cases_on `is_pointer_preserving_op i.inst_opcode /\
            ?v. v IN roots /\ MEM (Var v) i.inst_operands`
  >- (`set i.inst_outputs SUBSET roots` by
        (pop_assum strip_assume_tac >> simp[SUBSET_DEF, Abbr `roots`] >>
         rpt strip_tac >> irule pointer_derived_vars_edge >> simp[] >> metis_tac[]) >>
      PURE_REWRITE_TAC [step_prov_def] >>
      asm_simp_tac bool_ss [inl_restore_prov_restrict_outputs] >>
      `set i.inst_outputs SUBSET (discarded DIFF set i.inst_outputs) UNION roots` by
        (fs[SUBSET_DEF] >> metis_tac[]) >>
      asm_simp_tac bool_ss [inl_restore_prov_restrict_outputs] >>
      simp[DRESTRICT_DRESTRICT] >> AP_TERM_TAC >> fs[EXTENSION, SUBSET_DEF] >> metis_tac[]) >>
  `out_prov PG (DRESTRICT G (COMPL (discarded UNION roots))) i post =
     out_prov PG G i post` by
    (Cases_on `is_pointer_preserving_op i.inst_opcode`
     >- (`!v. v IN discarded UNION roots ==> ~MEM (Var v) i.inst_operands` by
           (simp[] >> metis_tac[]) >>
         simp[out_prov_def, inl_restore_prov_reads]) >>
     `i.inst_opcode <> ADD /\ i.inst_opcode <> SUB /\ i.inst_opcode <> ASSIGN` by
       metis_tac[is_pointer_preserving_op_def] >>
     simp[out_prov_def]) >>
  PURE_REWRITE_TAC [step_prov_def] >> asm_rewrite_tac[inl_restore_set_prov_project] >>
  simp[DRESTRICT_DRESTRICT] >> AP_TERM_TAC >> simp[EXTENSION] >> metis_tac[]
QED

Triviality inl_restore_phis_prov_project:
  !is G discarded prev.
    (!i v. MEM i is /\ i.inst_opcode = PHI /\ v IN discarded ==>
      ~MEM (Var v) i.inst_operands) ==>
    phis_prov prev (DRESTRICT G (COMPL discarded)) is =
    DRESTRICT (phis_prov prev G is) (COMPL (discarded DIFF origin_phi_writes is))
Proof
  Induct >> simp[phis_prov_def, origin_phi_writes_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `h.inst_opcode = PHI` >> simp[phis_prov_def, origin_phi_writes_def] >>
  `phi_prov prev (DRESTRICT G (COMPL discarded)) h = phi_prov prev G h` by
    (Cases_on `prev` >> simp[phi_prov_def] >>
     Cases_on `resolve_phi x h.inst_operands` >> simp[] >>
     rename1 `resolve_phi _ h.inst_operands = SOME op` >>
     Cases_on `op` >> simp[op_prov_def, FLOOKUP_DRESTRICT] >>
     metis_tac[resolve_phi_MEM_el, IN_COMPL]) >>
  qpat_x_assum `!G discarded prev. _`
    (qspecl_then [`G`, `discarded`, `prev`] mp_tac) >>
  impl_tac >- metis_tac[] >>
  disch_then SUBST1_TAC >>
  simp[inl_restore_set_prov_project] >>
  AP_TERM_TAC >> simp[EXTENSION] >> metis_tac[]
QED

Theorem inl_entry_prov_project:
  (!i v. MEM i (fn_insts fn) /\ i.inst_opcode = PHI /\ v IN discarded ==>
    ~MEM (Var v) i.inst_operands) ==>
  entry_prov fn s (DRESTRICT G (COMPL discarded)) =
  DRESTRICT (entry_prov fn s G) (COMPL (discarded DIFF origin_entry_writes fn s))
Proof
  strip_tac >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >>
  simp[entry_prov_def, origin_entry_writes_def] >>
  irule inl_restore_phis_prov_project >>
  imp_res_tac lookup_block_MEM >>
  metis_tac[MEM_fn_insts]
QED

Overload inl_boundary_window_cursor =
  ``\fn ob k mids cb r s.
    ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      if ob = cb then bb = ob /\ k < s.vs_inst_idx /\ s.vs_inst_idx <= r
      else (bb = ob /\ k < s.vs_inst_idx) \/ MEM bb mids \/
           (bb = cb /\ s.vs_inst_idx <= r)``

Theorem inl_boundary_closing_outside:
  extend_restore_ok fn.fn_blocks ob k mids cb r /\
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s /\
  ~is_terminator i.inst_opcode /\
  i.inst_opcode = SETFMP /\ step_inst fuel C i s = OK sp ==>
  ~inl_boundary_window_cursor fn ob k mids cb r
     (sp with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all (BETA_RULE lower_budget_extend_cursor_opcodes) >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`b0` |-> `ob`, `a` |-> `k`, `bk` |-> `cb`,
    `ctx` |-> `C`, `u` |-> `sp`, `t` |-> `sp with vs_inst_idx := SUC s.vs_inst_idx`]
    (SPEC_ALL lower_budget_extend_next_control))) >>
  impl_tac >- simp[] >>
  disch_then (PURE_ONCE_REWRITE_TAC o single o CONJUNCT1) >>
  qpat_x_assum `_ ==> ~MEM v i.inst_outputs /\ _` mp_tac >>
  qpat_x_assum `_ ==> i.inst_opcode = DALLOCA /\ _` mp_tac >>
  simp[]
QED
