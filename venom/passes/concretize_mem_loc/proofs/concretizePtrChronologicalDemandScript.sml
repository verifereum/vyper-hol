Theory concretizePtrChronologicalDemand
Ancestors
  concretizePtrCallAncestry concretizePtrSelectedOrigin concretizePtrWriteByteOrigin
  concretizePtrChronologicalHistory concretizePtrProductionCoverage
  concretizePtrRuntimeGeneration concretizePtrActivationSupport
  concretizeAnalysisScanCoverage concretizeMemLocDefs
  ptrDiscipline pointerConfinedDefs basePtrDefs venomWf venomInst
  list rich_list pred_set finite_map words

Definition ptr_activation_seed_def:
  ptr_activation_seed mems site f <=>
    ?aid. FLOOKUP f.cf_state.vs_allocas aid = SOME site /\
      ml_used_gen (Allocation aid)
        (bp_analyze_fuel (concretize_memloc_fuel f.cf_fn)
          (cfg_analyze f.cf_fn) f.cf_fn) mems f.cf_inst
End

Definition ptr_activation_ready_def:
  ptr_activation_ready dyn P site f <=>
    fn_ptr_ok P f.cf_fn /\ ssa_form f.cf_fn /\ wf_function f.cf_fn /\
    all_reachable f.cf_fn /\ EVERY inst_wf (fn_insts f.cf_fn) /\
    MEM f.cf_inst (fn_insts f.cf_fn) /\
    ptr_site_supported
      (pointer_derived_vars f.cf_fn
        (ptr_frame_site_roots dyn f.cf_fn f.cf_state.vs_allocas f.cf_params site))
      f.cf_prov site
End

Theorem ptr_activation_operand_seed:
  pre_fmp_syntax_ok f.cf_fn /\ ptr_activation_ready dyn P site f /\
  MEM (Var v) f.cf_inst.inst_operands /\ FLOOKUP f.cf_prov v = SOME site ==>
  ptr_activation_seed mems site f \/ MEM (SOME site) f.cf_params \/
  dyn <= FST site
Proof
  simp[ptr_activation_ready_def] >> strip_tac >>
  drule_all ptr_selected_origin >> strip_tac
  >- (disj1_tac >> simp[ptr_activation_seed_def] >> qexists `aid` >> simp[] >>
      irule ptr_production_operand_used_seed >> simp[] >>
      metis_tac[bp_scan_production_complete])
  >- (disj2_tac >> disj1_tac >> metis_tac[MEM_EL]) >>
  simp[]
QED

Theorem ptr_ancestry_operand_seed:
  !stk f v.
  ptr_call_ancestry f.cf_params stk /\ ptr_activation_ready dyn P site f /\
  pre_fmp_syntax_ok f.cf_fn /\ EVERY (\f. pre_fmp_syntax_ok f.cf_fn) stk /\
  EVERY (ptr_activation_ready dyn P site) stk /\
  MEM (Var v) f.cf_inst.inst_operands /\ FLOOKUP f.cf_prov v = SOME site ==>
  ptr_activation_seed mems site f \/
  (?n w. n < LENGTH stk /\
    MEM (Var w) (EL n stk).cf_inst.inst_operands /\
    FLOOKUP (EL n stk).cf_prov w = SOME site /\
    ptr_activation_seed mems site (EL n stk)) \/
  dyn <= FST site
Proof
  Induct >> rpt gen_tac >> strip_tac >>
  (Cases_on `dyn <= FST site` >- simp[]) >>
  (`ptr_activation_seed mems site f \/ MEM (SOME site) f.cf_params` by
     (drule_all ptr_activation_operand_seed >>
      disch_then (qspec_then `mems` mp_tac) >> gvs[])) >>
  pop_assum strip_assume_tac >> TRY (gvs[] >> NO_TAC)
  >- gvs[ptr_call_ancestry_def] >>
  `?w. MEM (Var w) h.cf_inst.inst_operands /\ FLOOKUP h.cf_prov w = SOME site` by
    metis_tac[ptr_call_ancestry_import] >>
  `ptr_call_ancestry h.cf_params stk` by metis_tac[ptr_call_ancestry_tail] >>
  gvs[listTheory.EVERY_DEF] >>
  first_x_assum (qspecl_then [`h`,`w`] mp_tac) >> simp[] >> strip_tac
  >- (TRY disj2_tac >> TRY disj1_tac >> qexistsl [`0`,`w`] >> simp[])
  >- (TRY disj2_tac >> TRY disj1_tac >> qexistsl [`SUC n`,`w'`] >> simp[]) >>
  gvs[]
QED

Theorem ptr_frame_operand_instructions:
  !vs0 ctx stk PG G tn fn inst s.
  frame_reachable F vs0 ctx stk PG G tn fn inst s ==>
  MEM inst (fn_insts fn) /\
  EVERY (\f. MEM f.cf_inst (fn_insts f.cf_fn)) stk
Proof
  ho_match_mp_tac frame_reachable_ind >> rpt strip_tac >> gvs[] >>
  gvs[contextCodegenRelTheory.active_inst_def, fn_insts_def,
    venomWfPropsTheory.fn_insts_blocks_flat, MEM_FLAT, MEM_MAP] >>
  metis_tac[MEM_EL]
QED

Theorem ptr_frame_operand_seed:
  frame_reachable F vs0 ctx stk PG G tn fn inst s /\
  ptr_discipline F lo ctx vs0 /\
  EVERY pre_fmp_syntax_ok ctx.ctx_functions /\ EVERY wf_function ctx.ctx_functions /\
  EVERY all_reachable ctx.ctx_functions /\
  EVERY ssa_form ctx.ctx_functions /\
  EVERY (fn_ptr_ok P) ctx.ctx_functions /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) ctx.ctx_functions /\
  MEM (Var v) inst.inst_operands /\ FLOOKUP G v = SOME site ==>
  (?aid. FLOOKUP s.vs_allocas aid = SOME site /\
    ml_used_gen (Allocation aid)
      (bp_analyze_fuel (concretize_memloc_fuel fn) (cfg_analyze fn) fn) mems inst) \/
  (?n aid w. n < LENGTH stk /\
    FLOOKUP (EL n stk).cf_state.vs_allocas aid = SOME site /\
    MEM (Var w) (EL n stk).cf_inst.inst_operands /\
    FLOOKUP (EL n stk).cf_prov w = SOME site /\
    ml_used_gen (Allocation aid)
      (bp_analyze_fuel (concretize_memloc_fuel (EL n stk).cf_fn)
        (cfg_analyze (EL n stk).cf_fn) (EL n stk).cf_fn) mems (EL n stk).cf_inst) \/
  dyn_floor ctx vs0 <= FST site
Proof
  strip_tac >>
  drule_all ptr_frame_table_support_invariant >> strip_tac >>
  drule ptr_frame_operand_instructions >> strip_tac >>
  drule ptr_frame_call_ancestry >> strip_tac >>
  qspecl_then [`stk`, `<| cf_fn := fn; cf_inst := inst; cf_state := s;
    cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |>`, `v`]
    mp_tac (Q.INST [`dyn` |-> `dyn_floor ctx vs0`] ptr_ancestry_operand_seed) >>
  simp[ptr_activation_ready_def, ptr_activation_seed_def] >>
  impl_tac >- (gvs[EVERY_MEM, ptr_activation_ready_def] >> metis_tac[]) >>
  metis_tac[]
QED
