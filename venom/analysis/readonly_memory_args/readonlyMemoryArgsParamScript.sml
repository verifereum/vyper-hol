Theory readonlyMemoryArgsParam
Ancestors readonlyMemoryArgsSound readonlyMemoryArgsDefs finite_map list rich_list
  venomWf venomInst invokeCopyFwdCommonDefs allocaRemapSSA
  readonlyMemoryArgsOrigin dfgAnalysisProps pointerConfinedDefs callLayoutDefs

Theorem param_index_fold_absent:
  !params fm (i:num) v.
    ~MEM v params ==>
    FLOOKUP (FST (FOLDL (\(fm,i) x. (fm |+ (x,i), i+1))
      (fm,i) params)) v = FLOOKUP fm v
Proof
  Induct >> simp[] >> rpt strip_tac >>
  first_x_assum drule >> simp[FLOOKUP_UPDATE]
QED

Theorem param_index_fold_lookup:
  !params fm i k.
    ALL_DISTINCT params /\ k < LENGTH params ==>
    FLOOKUP (FST (FOLDL (\(fm,i) x. (fm |+ (x,i), i+1))
      (fm,i) params)) (EL k params) = SOME (i+k)
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  Cases_on `k` >> simp[]
  >- (drule param_index_fold_absent >>
      disch_then (qspecl_then [`fm |+ (h,i)`, `i+1`] mp_tac) >>
      simp[FLOOKUP_UPDATE]) >>
  first_x_assum irule >> simp[]
QED

Theorem build_param_index_lookup:
  !params k. ALL_DISTINCT params /\ k < LENGTH params ==>
    FLOOKUP (build_param_index params) (EL k params) = SOME k
Proof
  simp[build_param_index_def, param_index_fold_lookup]
QED

Theorem collect_param_info_index:
  !fn_meta fn params k.
    params = FLAT (MAP (\p. p.inst_outputs) (fn_user_param_insts fn)) /\
    ALL_DISTINCT params /\
    k < LENGTH (collect_param_info fn_meta fn).fpi_invoke_params ==>
    FLOOKUP (collect_param_info fn_meta fn).fpi_invoke_param_index
      (EL k params) = SOME k
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `params = _` (fn th => fs[GSYM th, collect_param_info_def]) >>
  Cases_on `NULL params` >> gvs[] >>
  qmatch_goalsub_abbrev_tac `build_param_index (TAKE cnt params)` >>
  `k < LENGTH (TAKE cnt params)` by gvs[Abbr `cnt`] >>
  `EL k params = EL k (TAKE cnt params)` by (gvs[LENGTH_TAKE_EQ] >> simp[EL_TAKE]) >>
  pop_assum SUBST1_TAC >> irule build_param_index_lookup >>
  simp[ALL_DISTINCT_TAKE]
QED

Triviality all_distinct_filtered_outputs:
  !insts P.
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) insts)) ==>
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (FILTER P insts)))
Proof
  Induct >> simp[] >> rpt gen_tac >> IF_CASES_TAC >>
  simp[ALL_DISTINCT_APPEND, MEM_FLAT, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
  metis_tac[]
QED

Triviality wf_ssa_user_param_outputs_distinct:
  wf_ssa fn ==>
  ALL_DISTINCT (FLAT (MAP (\p. p.inst_outputs) (fn_user_param_insts fn)))
Proof
  Cases_on `fn.fn_blocks` >>
  simp[wf_ssa_def, ssa_form_def, fn_user_param_insts_def, fn_entry_insts_def,
       entry_block_def, fn_insts_def, fn_insts_blocks_def, ALL_DISTINCT_APPEND,
       all_distinct_filtered_outputs]
QED

Theorem ricf_param_index_lookup:
  !fn_meta fn inst idx v.
    wf_ssa fn /\ ricf_param_order_ok fn /\
    MEM inst (fn_insts fn) /\ inst.inst_opcode = PARAM /\
    inst.inst_operands = [Lit idx] /\ inst.inst_outputs = [v] /\
    w2n idx < LENGTH (collect_param_info fn_meta fn).fpi_invoke_params ==>
    FLOOKUP (collect_param_info fn_meta fn).fpi_invoke_param_index v =
      SOME (w2n idx)
Proof
  rpt gen_tac >> strip_tac >>
  drule wf_ssa_user_param_outputs_distinct >> strip_tac >>
  fs[ricf_param_order_ok_def] >>
  first_x_assum drule_all >> strip_tac >> gvs[] >>
  irule collect_param_info_index >> simp[]
QED

Theorem rma_origin_pointer_preserving:
  !fn_meta fn inst u v k.
    ssa_form fn /\ MEM inst (fn_insts fn) /\ inst_wf inst /\
    is_pointer_preserving_op inst.inst_opcode /\
    MEM (Var u) inst.inst_operands /\ MEM v inst.inst_outputs /\
    rma_origin (fn_var_defs fn)
      (collect_param_info fn_meta fn).fpi_invoke_param_index u k ==>
    rma_origin (fn_var_defs fn)
      (collect_param_info fn_meta fn).fpi_invoke_param_index v k
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fn_var_defs_mem >> strip_tac >>
  irule (cj 2 rma_origin_rules) >>
  qexistsl_tac [`inst`, `insts`, `u`] >> simp[] >>
  metis_tac[root_from_inst_ops_pointer_preserving]
QED
