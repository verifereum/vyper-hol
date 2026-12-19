Theory invokeCopyFwdDefiniteAssignment
Ancestors
  invokeCopyFwdTransport invokeCopyFwdCommonDefs readonlyMemoryArgsOrigin
  dfgAnalysisProps venomWfProps venomWf venomExecProofs venomFnInstsProofs venomInst
  unitShapeDefs finite_map list rich_list arithmetic

Triviality unique_writer_input_on_all_paths:
  fn_inst_ids_distinct fn /\ fn_defs_reach_uses fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i (fn_insts fn) /\ MEM v i.inst_outputs ==> i = writer) /\
  writer.inst_opcode <> PHI /\ MEM (Var source) writer.inst_operands /\
  def_on_all_paths fn bb point v ==>
  def_on_all_paths fn bb point source
Proof
  strip_tac >> simp[def_on_all_paths_def] >> rpt strip_tac >>
  qpat_x_assum `def_on_all_paths fn bb point v`
    (mp_tac o Q.SPEC `path` o REWRITE_RULE [def_on_all_paths_def]) >>
  impl_tac >- metis_tac[] >>
  strip_tac
  >- (`def_inst = writer` by metis_tac[MEM_fn_insts] >>
      `def_on_all_paths fn def_bb (SOME writer) source` by
        (fs[fn_defs_reach_uses_def] >> metis_tac[]) >>
      `k < LENGTH path` by decide_tac >>
      drule_all is_fn_path_prefix_at >> strip_tac >>
      qpat_x_assum `def_on_all_paths fn def_bb _ source`
        (mp_tac o Q.SPEC `TAKE (SUC k) path` o REWRITE_RULE [def_on_all_paths_def]) >>
      impl_tac >- metis_tac[] >>
      strip_tac
      >- (rename1 `MEM source earlier_def.inst_outputs` >>
          rename1 `MEM earlier_def earlier_bb.bb_instructions` >>
          rename1 `earlier_bb.bb_label = EL earlier (TAKE _ _)` >>
          disj1_tac >> qexistsl_tac [`earlier`, `earlier_bb`, `earlier_def`] >>
          fs[EL_TAKE]) >>
      disj1_tac >>
      qexistsl_tac [`k`, `def_bb`, `EL i def_bb.bb_instructions`] >> simp[EL_MEM]) >>
  `EL i bb.bb_instructions = writer` by metis_tac[MEM_fn_insts, EL_MEM] >>
  `def_on_all_paths fn bb (SOME writer) source` by
    (fs[fn_defs_reach_uses_def] >> metis_tac[EL_MEM]) >>
  qpat_x_assum `def_on_all_paths fn bb _ source`
    (mp_tac o Q.SPEC `path` o REWRITE_RULE [def_on_all_paths_def]) >>
  impl_tac >- metis_tac[] >>
  simp[] >> strip_tac
  >- (disj1_tac >> metis_tac[]) >>
  rename1 `EL j bb.bb_instructions = writer` >>
  `j = i` by metis_tac[inst_ids_el_eq] >>
  disj2_tac >> Cases_on `point` >> fs[] >> metis_tac[LESS_TRANS]
QED

Triviality icf_non_multi_defined_writer:
  v NOTIN icf_multi_defined_vars fn /\
  dfg_get_def (dfg_build_function fn) v = SOME writer /\
  MEM i (fn_insts fn) /\ MEM v i.inst_outputs ==>
  i = writer
Proof
  strip_tac >> drule dfg_build_function_correct >> strip_tac >>
  `?defs. FLOOKUP (fn_var_defs fn) v = SOME defs /\
          MEM i defs /\ MEM writer defs` by metis_tac[fn_var_defs_mem, optionTheory.SOME_11] >>
  pop_assum strip_assume_tac >>
  fs[icf_multi_defined_vars_def] >>
  Cases_on `defs` >> gvs[] >> Cases_on `t` >> gvs[]
QED

Triviality icf_assign_root_property:
  !md dfg visited v root.
    (!x y. x NOTIN md /\ icf_assign_predecessor dfg x = SOME y /\ P x ==> P y) /\
    icf_assign_root md dfg visited v = SOME root /\ P v ==> P root
Proof
  recInduct icf_assign_root_ind >> rpt strip_tac >>
  qpat_x_assum `icf_assign_root _ _ _ _ = SOME _` mp_tac >>
  once_rewrite_tac[icf_assign_root_observation] >>
  Cases_on `v IN md` >> asm_simp_tac bool_ss [optionTheory.NOT_NONE_SOME] >>
  Cases_on `v IN visited` >> asm_simp_tac bool_ss [optionTheory.SOME_11]
  >- metis_tac[] >>
  Cases_on `icf_assign_predecessor dfg v` >>
  asm_simp_tac bool_ss [optionTheory.option_case_def, optionTheory.SOME_11]
  >- metis_tac[] >>
  strip_tac >> rename1 `icf_assign_predecessor dfg v = SOME source` >>
  `P source` by metis_tac[] >>
  qpat_x_assum `!inst op ops src. _ ==> !end. _` irule >>
  gvs[icf_assign_predecessor_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem icf_assign_root_def_on_all_paths:
  fn_inst_ids_distinct fn /\ fn_defs_reach_uses fn /\ MEM bb fn.fn_blocks /\
  icf_assign_root (icf_multi_defined_vars fn) (dfg_build_function fn) visited v =
    SOME root /\ def_on_all_paths fn bb point v ==>
  def_on_all_paths fn bb point root
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`icf_multi_defined_vars fn`, `dfg_build_function fn`,
    `visited`, `v`, `root`] (Q.INST [`P` |-> `def_on_all_paths fn bb point`]
      icf_assign_root_property)) >>
  simp[icf_assign_predecessor_def, AllCaseEqs()] >> impl_tac
  >- (rpt strip_tac >>
      rename1 `dfg_get_def (dfg_build_function fn) src = SOME writer` >>
      irule unique_writer_input_on_all_paths >> simp[] >>
      qexistsl_tac [`src`, `writer`] >> simp[] >>
      metis_tac[icf_non_multi_defined_writer]) >>
  simp[]
QED

Theorem icf_assign_root_copy_phi_var:
  icf_assign_root md (dfg_build_function fn) visited v = SOME root /\
  copy_phi_var origin fn root ==>
  copy_phi_var origin fn v
Proof
  strip_tac >> CCONTR_TAC >>
  mp_tac (BETA_RULE (Q.SPECL [`md`, `dfg_build_function fn`, `visited`, `v`, `root`]
    (Q.INST [`P` |-> `\x. ~copy_phi_var origin fn x`] icf_assign_root_property))) >>
  simp[icf_assign_predecessor_def, AllCaseEqs()] >>
  rpt strip_tac >>
  drule dfg_build_function_correct >> strip_tac >>
  metis_tac[cj 2 copy_phi_var_rules]
QED

Theorem icf_assign_root_available_at_later_inst:
  fn_inst_ids_distinct fn /\ fn_defs_reach_uses fn /\ MEM bb fn.fn_blocks /\
  i <= j /\ j < LENGTH bb.bb_instructions /\
  (EL i bb.bb_instructions).inst_opcode <> PHI /\
  MEM (Var v) (EL i bb.bb_instructions).inst_operands /\
  icf_assign_root (icf_multi_defined_vars fn) (dfg_build_function fn) visited v =
    SOME root ==>
  def_on_all_paths fn bb (SOME (EL j bb.bb_instructions)) root
Proof
  strip_tac >>
  `i < LENGTH bb.bb_instructions` by decide_tac >>
  `def_on_all_paths fn bb (SOME (EL i bb.bb_instructions)) v` by
    (fs[fn_defs_reach_uses_def] >> metis_tac[EL_MEM]) >>
  drule_all icf_assign_root_def_on_all_paths >>
  simp[def_on_all_paths_def] >> disch_tac >> rpt strip_tac >>
  first_x_assum (qspec_then `path` mp_tac) >> simp[] >> strip_tac
  >- (disj1_tac >> metis_tac[]) >>
  rename1 `EL use bb.bb_instructions = EL i bb.bb_instructions` >>
  `use = i` by metis_tac[inst_ids_el_eq] >>
  rename1 `MEM root (EL root_def bb.bb_instructions).inst_outputs` >>
  disj2_tac >> qexists_tac `root_def` >> simp[] >>
  qexists_tac `j` >> simp[] >> decide_tac
QED
