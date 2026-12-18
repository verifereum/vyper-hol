(* ASSIGN observations suffice to transport copy-forwarding traversals.
   Non-ASSIGN instructions and their use lists may change freely. *)
Theory invokeCopyFwdTransport
Ancestors
  invokeCopyFwdCommonDefs readonlyMemoryArgsDefs readonlyMemoryArgsOrigin
  venomWf finite_map
  list pair option pred_set

Theorem icf_invoke_has_ret_buf_arity[local]:
  !fn_meta functions inst.
    icf_invoke_has_ret_buf fn_meta functions inst =
    case icf_get_callee_name inst of
      NONE => F
    | SOME name =>
        case FIND (\fn. fn.fn_name = name) functions of
          NONE => F
        | SOME callee =>
            case FLOOKUP fn_meta name of
              NONE => F
            | SOME meta =>
                LENGTH inst.inst_operands -
                  (if IS_SOME (fn_hidden_fmp_param callee) then 2 else 1) =
                meta.ifm_invoke_param_count /\
                meta.ifm_has_memory_return_buffer
Proof
  rpt gen_tac >>
  simp[icf_invoke_has_ret_buf_def, icf_invoke_layout_def] >>
  Cases_on `icf_get_callee_name inst` >> simp[] >>
  rename1 `icf_get_callee_name inst = SOME name` >>
  Cases_on `FIND (\fn. fn.fn_name = name) functions` >> simp[] >>
  rename1 `FIND _ _ = SOME callee` >>
  Cases_on `FLOOKUP fn_meta name` >> simp[] >>
  Cases_on `IS_SOME (fn_hidden_fmp_param callee)` >> simp[] >>
  Cases_on `1 < LENGTH inst.inst_operands` >> gvs[] >>
  `LENGTH inst.inst_operands - 1 = LENGTH inst.inst_operands - 2` by
    decide_tac >>
  simp[]
QED

Theorem icf_is_readonly_user_op_index:
  icf_is_readonly_user_op functions rma inst pos ==>
  pos <> 0 /\
  ?name. icf_get_callee_name inst = SOME name /\
         rma_is_readonly rma name (pos - 1)
Proof
  simp[icf_is_readonly_user_op_def, icf_invoke_layout_def] >>
  Cases_on `icf_get_callee_name inst` >> simp[] >>
  rename1 `icf_get_callee_name inst = SOME name` >>
  Cases_on `FIND (\fn. fn.fn_name = name) functions` >> simp[] >>
  IF_CASES_TAC >> simp[]
QED

Theorem icf_is_readonly_user_op_cong:
  icf_get_callee_name a = icf_get_callee_name b /\
  LENGTH a.inst_operands = LENGTH b.inst_operands ==>
  icf_is_readonly_user_op functions rma a pos =
  icf_is_readonly_user_op functions rma b pos
Proof
  simp[icf_is_readonly_user_op_def, icf_invoke_layout_def]
QED

Definition icf_assign_predecessor_def:
  icf_assign_predecessor dfg v =
    case dfg_get_def dfg v of
      NONE => NONE
    | SOME inst =>
        if inst.inst_opcode = ASSIGN then
          case inst.inst_operands of [Var src] => SOME src | _ => NONE
        else NONE
End

Theorem icf_assign_root_observation:
  icf_assign_root md dfg visited v =
    if v IN md then NONE
    else if v IN visited then SOME v
    else case icf_assign_predecessor dfg v of
      NONE => SOME v
    | SOME src => icf_assign_root md dfg (v INSERT visited) src
Proof
  CONV_TAC (LHS_CONV (REWR_CONV icf_assign_root_def)) >>
  simp[icf_assign_predecessor_def] >>
  Cases_on `v IN md` >> simp[] >>
  Cases_on `v IN visited` >> simp[] >>
  Cases_on `dfg_get_def dfg v` >> simp[] >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `x.inst_operands` >> simp[] >>
  Cases_on `h` >> simp[] >> Cases_on `t` >> simp[]
QED

Theorem icf_assign_root_cong:
  !md dfg visited v.
    !other. (!x. icf_assign_predecessor dfg x =
                 icf_assign_predecessor other x) ==>
      icf_assign_root md dfg visited v = icf_assign_root md other visited v
Proof
  recInduct icf_assign_root_ind >> rpt strip_tac >>
  once_rewrite_tac[icf_assign_root_observation] >>
  Cases_on `v IN md` >> simp[] >>
  Cases_on `v IN visited` >> simp[] >>
  Cases_on `icf_assign_predecessor dfg v` >> gvs[] >>
  qpat_x_assum `!inst src. _` irule >>
  simp[] >>
  `icf_assign_predecessor dfg v = SOME x` by metis_tac[] >>
  gvs[icf_assign_predecessor_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem icf_aliases_step_cong:
  (!v out.
    (?inst. MEM inst (dfg_get_uses dfg v) /\
            inst.inst_opcode = ASSIGN /\ inst.inst_outputs = [out]) <=>
    (?inst. MEM inst (dfg_get_uses other v) /\
            inst.inst_opcode = ASSIGN /\ inst.inst_outputs = [out])) ==>
  !als. icf_aliases_step dfg als = icf_aliases_step other als
Proof
  strip_tac >> gen_tac >>
  `!als. SND (icf_aliases_step dfg als) =
          SND (icf_aliases_step other als)` by
    (simp[EXTENSION, icf_aliases_step_mem] >> metis_tac[]) >>
  `FST (icf_aliases_step dfg als) = FST (icf_aliases_step other als)` by
    simp[icf_aliases_step_changed] >>
  simp[PAIR_FST_SND_EQ]
QED

Theorem icf_collect_aliases_cong:
  (!v out.
    (?inst. MEM inst (dfg_get_uses dfg v) /\
            inst.inst_opcode = ASSIGN /\ inst.inst_outputs = [out]) <=>
    (?inst. MEM inst (dfg_get_uses other v) /\
            inst.inst_opcode = ASSIGN /\ inst.inst_outputs = [out])) ==>
  !md root. icf_collect_aliases md dfg root = icf_collect_aliases md other root
Proof
  strip_tac >>
  `icf_aliases_step dfg = icf_aliases_step other` by
    (simp[FUN_EQ_THM] >> irule icf_aliases_step_cong >> metis_tac[]) >>
  simp[icf_collect_aliases_def]
QED

Theorem icf_assign_root_op_cong:
  (!x. icf_assign_predecessor dfg x = icf_assign_predecessor other x) ==>
  !md op. icf_assign_root_op md dfg op = icf_assign_root_op md other op
Proof
  strip_tac >> gen_tac >> Cases >> simp[icf_assign_root_op_def] >>
  drule icf_assign_root_cong >> simp[]
QED

Theorem icf_assign_root_some_subset:
  !md dfg visited v smaller r.
    smaller SUBSET md /\ icf_assign_root md dfg visited v = SOME r ==>
    icf_assign_root smaller dfg visited v = SOME r
Proof
  recInduct icf_assign_root_ind >> rpt strip_tac >>
  qpat_x_assum `icf_assign_root _ _ _ _ = SOME _` mp_tac >>
  once_rewrite_tac[icf_assign_root_observation] >>
  Cases_on `v IN md` >> simp[] >>
  `v NOTIN smaller` by metis_tac[SUBSET_DEF] >> simp[] >>
  Cases_on `v IN visited` >> simp[] >>
  Cases_on `icf_assign_predecessor dfg v` >> simp[] >>
  rename1 `icf_assign_predecessor dfg v = SOME src` >>
  gvs[icf_assign_predecessor_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem icf_assign_root_some_empty:
  icf_assign_root md dfg visited v = SOME r ==>
  icf_assign_root {} dfg visited v = SOME r
Proof
  metis_tac[icf_assign_root_some_subset, EMPTY_SUBSET]
QED

Theorem icf_assign_root_op_some_subset:
  smaller SUBSET md /\ icf_assign_root_op md dfg op = SOME root ==>
  icf_assign_root_op smaller dfg op = SOME root
Proof
  Cases_on `op` >> simp[icf_assign_root_op_def, AllCaseEqs()] >>
  metis_tac[icf_assign_root_some_subset]
QED

Theorem icf_assign_root_op_some_empty:
  icf_assign_root_op md dfg op = SOME root ==>
  icf_assign_root_op {} dfg op = SOME root
Proof
  metis_tac[icf_assign_root_op_some_subset, EMPTY_SUBSET]
QED

Triviality icf_assign_root_empty_exists:
  !md dfg visited v. md = {} ==> IS_SOME (icf_assign_root md dfg visited v)
Proof
  recInduct icf_assign_root_ind >> rpt strip_tac >> gvs[] >>
  once_rewrite_tac[icf_assign_root_observation] >>
  Cases_on `v IN visited` >> simp[] >>
  Cases_on `icf_assign_predecessor dfg v` >> simp[] >>
  rename1 `icf_assign_predecessor dfg v = SOME src` >>
  gvs[icf_assign_predecessor_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem icf_assign_root_op_empty_exists:
  IS_SOME (icf_assign_root_op {} dfg op)
Proof
  Cases_on `op` >> simp[icf_assign_root_op_def] >>
  mp_tac icf_assign_root_empty_exists >> simp[IS_SOME_EXISTS] >>
  metis_tac[]
QED

Triviality producer_count:
  !insts.
    LENGTH (FLAT (MAP (\inst. MAP (K inst) (FILTER ($= v) inst.inst_outputs))
                      insts)) =
    LENGTH (FILTER ($= v) (FLAT (MAP (\inst. inst.inst_outputs) insts)))
Proof
  Induct >> simp[FILTER_APPEND_DISTRIB, LENGTH_APPEND]
QED

Theorem icf_multi_defined_vars_ssa:
  ssa_form fn ==> icf_multi_defined_vars fn = {}
Proof
  simp[ssa_form_def, icf_multi_defined_vars_def, EXTENSION] >>
  strip_tac >> gen_tac >> CCONTR_TAC >> gvs[] >>
  rename1 `FLOOKUP (fn_var_defs fn) v = SOME insts` >>
  `1 < LENGTH (FILTER ($= v)
       (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))))` by
    (mp_tac (Q.INST [`v` |-> `v`, `fn` |-> `fn`]
       fn_var_defs_producers) >>
     simp[] >> disch_then (mp_tac o AP_TERM ``LENGTH : instruction list -> num``) >>
     simp[producer_count]) >>
  qmatch_asmsub_abbrev_tac `FILTER ($= v) outs` >>
  Cases_on `MEM v outs`
  >- (fs[ALL_DISTINCT_FILTER] >> res_tac >> gvs[]) >>
  `FILTER ($= v) outs = []` by simp[FILTER_EQ_NIL, EVERY_MEM] >>
  gvs[]
QED
