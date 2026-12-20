Theory intCallPrologueShape
Ancestors
  moduleLowering compileEnv emitHelper venomInst finite_map list localPtrsProps

Theorem materialize_internal_params_shape:
  !caps cenv st cenv' st'.
    materialize_internal_params cenv caps st = (cenv', st') ==>
    st'.cs_blocks = st.cs_blocks /\ st'.cs_current_bb = st.cs_current_bb /\
    st.cs_next_var <= st'.cs_next_var /\ st.cs_next_id <= st'.cs_next_id /\
    (?new. st'.cs_current_insts = st.cs_current_insts ++ new /\
           EVERY (\i. i.inst_opcode = ALLOCA \/ i.inst_opcode = MSTORE) new) /\
    (?vars. cenv' = cenv with ce_vars := vars) /\
    !n. ~MEM n (MAP FST caps) ==>
        FLOOKUP cenv'.ce_vars n = FLOOKUP cenv.ce_vars n
Proof
  Induct
  >- (simp[materialize_internal_params_def, comp_return_def] >>
      rpt strip_tac >> gvs[] >> qexists_tac `cenv.ce_vars` >>
      simp[compileEnvTheory.compile_env_component_equality]) >>
  PairCases >> rpt gen_tac >> simp[materialize_internal_params_def] >>
  IF_CASES_TAC
  >- (Cases_on `FLOOKUP cenv.ce_vars h0` >> simp[]
      >- (strip_tac >> first_x_assum drule >> strip_tac >> gvs[] >>
          metis_tac[]) >>
      rename1 `FLOOKUP cenv.ce_vars h0 = SOME loc` >>
      Cases_on `loc` >> simp[] >~ [`emit_op _ _`]
      >- (simp[emit_op_def, emit_void_def, comp_bind_def,
               comp_ignore_bind_def, comp_return_def, fresh_id_def,
               fresh_var_def, emit_def] >>
          strip_tac >> first_x_assum drule >> strip_tac >> gvs[] >>
          simp[mk_inst_def] >>
          conj_tac >- (qexists_tac `vars` >> simp[]) >>
          rpt strip_tac >> gvs[FLOOKUP_UPDATE]) >>
      strip_tac >> first_x_assum drule >> strip_tac >> gvs[] >>
      metis_tac[]) >>
  simp[] >> strip_tac >> first_x_assum drule >> strip_tac >> gvs[] >>
  conj_tac >- (qexists_tac `vars` >> simp[]) >>
  rpt strip_tac >> gvs[FLOOKUP_UPDATE]
QED

Theorem compile_internal_prologue_args_shape:
  !params cenv idx st pr st'.
    compile_internal_prologue_args cenv params idx st = (pr,st') ==>
    st'.cs_blocks = st.cs_blocks /\ st'.cs_current_bb = st.cs_current_bb /\
    st.cs_next_var <= st'.cs_next_var /\ st.cs_next_id <= st'.cs_next_id /\
    SND pr = idx + LENGTH params /\
    (?vars. FST pr = cenv with ce_vars := vars) /\
    ?new. st'.cs_current_insts = st.cs_current_insts ++ new /\
          EVERY (\i. i.inst_opcode = PARAM \/ i.inst_opcode = ALLOCA \/
                     i.inst_opcode = MSTORE) new
Proof
  Induct
  >- (simp[compile_internal_prologue_args_def, comp_return_def] >>
      rpt strip_tac >> gvs[] >> qexists_tac `cenv.ce_vars` >> simp[]) >>
  Cases >> rpt gen_tac >>
  simp[compile_internal_prologue_args_def, emit_op_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def, fresh_id_def, fresh_var_def,
       emit_def] >>
  pairarg_tac >> gvs[] >> strip_tac >>
  drule materialize_internal_params_shape >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  gvs[APPEND_ASSOC, EVERY_APPEND, mk_inst_def] >>
  conj_tac
  >- (rename1 `FST pr = cenv with ce_vars := final_vars` >>
      qexists_tac `final_vars` >> simp[]) >>
  fs[EVERY_MEM] >> rpt strip_tac >>
  qpat_x_assum `!i. _ ==> i.inst_opcode = ALLOCA \/ _` drule >> simp[]
QED

Theorem materialize_nonptr_binding[local]:
  !caps cenv st cenv' st'.
    materialize_internal_params cenv caps st = (cenv', st') ==>
    !name loc. FLOOKUP cenv'.ce_vars name = SOME loc /\
               (!p sz. loc <> PtrVar p sz) ==>
               FLOOKUP cenv.ce_vars name = SOME loc
Proof
  Induct
  >- simp[materialize_internal_params_def, comp_return_def] >>
  PairCases >> rpt gen_tac >> simp[materialize_internal_params_def] >>
  Cases_on `h1`
  >- (Cases_on `FLOOKUP cenv.ce_vars h0` >> simp[]
      >- metis_tac[] >>
      rename1 `FLOOKUP cenv.ce_vars h0 = SOME loc` >>
      Cases_on `loc` >> simp[] >>
      simp[emit_op_def, emit_void_def, comp_bind_def, comp_return_def,
           comp_ignore_bind_def, fresh_id_def, fresh_var_def, emit_def] >>
      rpt strip_tac >> first_x_assum drule >>
      disch_then drule_all >> simp[FLOOKUP_UPDATE] >>
      Cases_on `name = h0` >> gvs[] >> metis_tac[]) >>
  simp[] >> rpt strip_tac >> first_x_assum drule >> disch_then drule_all >>
  simp[FLOOKUP_UPDATE] >> Cases_on `name = h0` >> gvs[] >> metis_tac[]
QED

Theorem internal_prologue_args_bindings:
  !params cenv idx st pr st'.
    compile_internal_prologue_args cenv params idx st = (pr,st') ==>
    (!name. ~MEM name (MAP FST params) ==>
       FLOOKUP (FST pr).ce_vars name = FLOOKUP cenv.ce_vars name) /\
    (!name loc. FLOOKUP (FST pr).ce_vars name = SOME loc /\
       (!p sz. loc <> PtrVar p sz) ==>
       FLOOKUP cenv.ce_vars name = SOME loc)
Proof
  Induct >- simp[compile_internal_prologue_args_def, comp_return_def] >>
  Cases >> rpt gen_tac >> simp[compile_internal_prologue_args_def, comp_bind_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  conj_tac
  >- (drule materialize_internal_params_shape >> strip_tac >> gvs[] >>
      rpt strip_tac >> res_tac >> simp[]) >>
  drule materialize_nonptr_binding >> metis_tac[]
QED

Triviality materialize_internal_param_entry_fields:
  materialize_internal_params ce [(name,stack,arg)] st = (ce',st') ==>
  materialize_internal_params
    (ce with <|ce_return_buf := rb; ce_return_pc := pc; ce_imm_alloca := imm|>)
    [(name,stack,arg)] st =
  (ce' with <|ce_return_buf := rb; ce_return_pc := pc; ce_imm_alloca := imm|>,st')
Proof
  Cases_on `stack` >> Cases_on `FLOOKUP ce.ce_vars name` >>
  simp[materialize_internal_params_def, comp_return_def] >>
  rpt strip_tac >> gvs[comp_return_def] >>
  Cases_on `x` >>
  gvs[materialize_internal_params_def, comp_return_def, comp_bind_def,
      comp_ignore_bind_def, compileEnvTheory.compile_env_component_equality] >>
  rpt (pairarg_tac >> gvs[comp_return_def, compileEnvTheory.compile_env_component_equality])
QED

Theorem internal_prologue_args_entry_fields:
  !params ce idx st ce' idx' st'.
    compile_internal_prologue_args ce params idx st = ((ce',idx'),st') ==>
    compile_internal_prologue_args
      (ce with <|ce_return_buf := rb; ce_return_pc := pc; ce_imm_alloca := imm|>)
      params idx st =
    ((ce' with <|ce_return_buf := rb; ce_return_pc := pc; ce_imm_alloca := imm|>,idx'),st')
Proof
  Induct >- simp[compile_internal_prologue_args_def, comp_return_def] >>
  Cases >> rpt gen_tac >>
  simp[compile_internal_prologue_args_def, comp_bind_def] >>
  pairarg_tac >> simp[] >> pairarg_tac >> simp[] >> strip_tac >>
  qpat_assum `materialize_internal_params ce _ _ = _`
    (assume_tac o MATCH_MP (SPEC_ALL materialize_internal_param_entry_fields)) >>
  asm_rewrite_tac[pairTheory.UNCURRY] >>
  first_x_assum drule >> simp[]
QED
