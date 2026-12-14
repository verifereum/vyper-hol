Theory affineFoldingProvenance
Ancestors
  affineFoldingBaseWalk affineFoldingDefs ptrDiscipline venomInst
  venomState list finite_map option pair pred_set dfgDefs
  ssaReachedProvenance contextCodegenRel ssaBoundaryState ssaAvailablePred
  venomWf venomExecProofs venomFnInstsProofs affineFoldingProofs
  ssaAvailabilityOrder

Theorem af_rewrite_first_prov_guarded:
  af_rewrite_inst dfg info inst = SOME result /\
  (!op. MEM op inst.inst_operands ==> guard op) /\
  (!v prod src. dfg_get_def dfg v = SOME prod /\ guard (Var v) /\
     prod.inst_opcode = ASSIGN /\ prod.inst_operands = [src] ==>
     guard src /\ op_prov G (Var v) = op_prov G src) /\
  (!v prod src lit. dfg_get_def dfg v = SOME prod /\ guard (Var v) /\
     prod.inst_opcode = ADD /\ af_extract_val_lit prod = SOME (src,lit) ==>
     guard src /\ op_prov G (Var v) = op_prov G src) ==>
  first_prov G result.inst_operands = first_prov G inst.inst_operands
Proof
  strip_tac >> drule_then strip_assume_tac af_rewrite_inst_base_walk >>
  rename1 `eff = af_effective_base dfg {} src lattice` >>
  qabbrev_tac `value = op_prov G` >>
  mp_tac (af_effective_base_cong |> INST_TYPE [alpha |-> ``:(num # num) option``] |>
    Q.INST [`guard` |-> `guard`, `value` |-> `value`] |>
    Q.SPECL [`dfg`,`{}`,`src`,`lattice`]) >>
  gvs[first_prov_lit, Abbr `value`] >> metis_tac[]
QED

Theorem af_rewrite_first_prov_reached:
  frame_reachable vs0 ctx stk PG G tn fn inst s /\ active_inst fn inst s /\
  EVERY (\f. wf_function f /\ wf_ssa f /\ fn_inst_wf f) ctx.ctx_functions /\
  af_rewrite_inst (dfg_build_function fn) info inst = SOME result ==>
  first_prov G result.inst_operands = first_prov G inst.inst_operands
Proof
  strip_tac >> drule frame_reachable_ssa_provenance >>
  impl_tac >- simp[] >> strip_tac >>
  `wf_function fn /\ wf_ssa fn` by (fs[EVERY_MEM] >> metis_tac[]) >>
  `inst.inst_opcode <> PHI` by
    (drule af_rewrite_inst_cases >> strip_tac >> simp[]) >>
  fs[active_inst_def, fn_boundary_def] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    metis_tac[MEM_lookup_block, wf_function_def, fn_labels_def] >>
  qabbrev_tac `guard = \op. !v. op = Var v ==> def_available_at fn bb (SOME inst) v` >>
  mp_tac (Q.INST [`dfg` |-> `dfg_build_function fn`, `guard` |-> `guard`]
    af_rewrite_first_prov_guarded) >>
  impl_tac >| [ALL_TAC, simp[]] >> simp[] >>
  conj_tac
  >- (simp[Abbr `guard`] >> rpt strip_tac >>
      metis_tac[ssa_non_phi_operand_available, EL_MEM]) >>
  `!v prod src. dfg_get_def (dfg_build_function fn) v = SOME prod /\
    guard (Var v) /\ (prod.inst_opcode = ASSIGN \/ prod.inst_opcode = ADD) /\
    MEM src prod.inst_operands ==>
    guard src /\ op_prov G (Var v) = first_prov G prod.inst_operands` by
    (simp[Abbr `guard`] >>
     rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
     `op_prov G (Var v) = first_prov G prod.inst_operands /\
       (!u. MEM (Var u) prod.inst_operands ==> def_available_at fn bb (SOME inst) u)` by
       (qpat_assum `EL s.vs_inst_idx bb.bb_instructions = inst` (ONCE_REWRITE_TAC o single o SYM) >>
        match_mp_tac available_producer_provenance >> simp[] >> metis_tac[]) >>
     simp[] >> metis_tac[]) >>
  conj_tac >> rpt gen_tac >> strip_tac
  >- (first_x_assum (drule_at (Pat `dfg_get_def _ _ = _`)) >>
      simp[first_prov_lit]) >>
  drule af_extract_val_lit_cases >> strip_tac >>
  first_x_assum (drule_at (Pat `dfg_get_def _ _ = _`)) >>
  simp[first_prov_lit]
QED
