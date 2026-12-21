Theory o2WalkSsaOutputs
Ancestors
  icfOutputsSingle readonlyMemoryArgsOrigin invokeCopyFwdCommonDefs
  makeSsaCurrentCfg venomWf venomInst list rich_list finite_map pred_set

Theorem writer_count_eq_output_occurrences[local]:
  !code.
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) code)) ==>
    LENGTH (FILTER (\i. MEM v i.inst_outputs) code) =
    LENGTH (FLAT (MAP (\i. MAP (K i) (FILTER ($= v) i.inst_outputs)) code))
Proof
  Induct >> simp[ALL_DISTINCT_APPEND, LENGTH_APPEND] >> rpt strip_tac >>
  Cases_on `MEM v h.inst_outputs`
  >- (`FILTER ($= v) h.inst_outputs = [v]` by metis_tac[ALL_DISTINCT_FILTER] >>
      simp[]) >>
  `FILTER ($= v) h.inst_outputs = []` by
    fs[FILTER_EQ_NIL, EVERY_MEM] >>
  simp[]
QED

Theorem ssa_form_icf_outputs_single_def:
  ssa_form fn ==> icf_outputs_single_def ops fn
Proof
  simp[ssa_form_def, icf_outputs_single_def_def, icf_multi_defined_vars_def] >>
  rpt strip_tac >>
  `LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)) <= 1` by
    (irule ssa_outputs_single_def >> simp[]) >>
  `LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)) =
   LENGTH insts` by
    (mp_tac (Q.SPEC `fn_insts fn` writer_count_eq_output_occurrences) >>
     simp[GSYM fn_var_defs_producers]) >>
  decide_tac
QED
