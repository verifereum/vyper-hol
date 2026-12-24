Theory readonlyMemoryArgsEmit
Ancestors
  readonlyMemoryArgsDefs venomInst venomFnInstsProofs memLocDefs
  finite_map list indexedLists pred_set
(* These definitions repeat rma_handle_invoke and rma_analyze_fn for emission only. *)

Definition rma_writable_invoke_ops_def:
  rma_writable_invoke_ops functions readonly_by_fn inst =
    case inst.inst_operands of
      [] => []
    | _ :: args =>
        case icf_invoke_layout functions inst of
          NONE => args
        | SOME (name, hidden_pos) =>
            FLAT (MAPi (\i op.
              if hidden_pos = SOME (SUC i) \/
                 callee_arg_readonly readonly_by_fn name i
              then [] else [op]) args)
End

Definition rma_analyze_fn_list_def:
  rma_analyze_fn_list functions readonly_by_fn defs info fn =
    let n = LENGTH info.fpi_invoke_params in
    if n = 0 then [] else
    let root_fn = root_param_indices_op defs info.fpi_invoke_param_index n {} in
    let write_ops = FLAT (MAP (\inst.
      if inst.inst_opcode = INVOKE then
        rma_writable_invoke_ops functions readonly_by_fn inst
      else
        case mem_write_ops inst of
          NONE => []
        | SOME ops => [ops.iao_ofst]) (fn_insts fn)) in
    let roots = MAP root_fn write_ops in
    GENLIST (\i. ~EXISTS (\r. i IN r) roots) n
End

Theorem rma_handle_invoke_list_equation:
  !functions readonly_by_fn root_fn inst.
    rma_handle_invoke functions readonly_by_fn root_fn inst =
    (\i. EXISTS (\op. i IN root_fn op)
                  (rma_writable_invoke_ops functions readonly_by_fn inst))
Proof
  rpt gen_tac >>
  simp[EXTENSION, rma_handle_invoke_def, rma_writable_invoke_ops_def] >>
  Cases_on `inst.inst_operands` >> simp[] >>
  Cases_on `icf_invoke_layout functions inst` >>
  simp[LIST_TO_SET_MAP, IN_BIGUNION_IMAGE, EXISTS_MEM] >>
  rename1 `icf_invoke_layout functions inst = SOME layout` >>
  PairCases_on `layout` >>
  simp[MEM_MAPi, MEM_FLAT, PULL_EXISTS, COND_RAND, COND_RATOR,
       COND_EXPAND_OR, EXISTS_OR_THM] >>
  metis_tac[NOT_IN_EMPTY, MEM]
QED

Theorem rma_analyze_fn_list_equation:
  !functions readonly_by_fn defs info fn.
    rma_analyze_fn functions readonly_by_fn defs info fn =
    rma_analyze_fn_list functions readonly_by_fn defs info fn
Proof
  rpt gen_tac >>
  PURE_REWRITE_TAC[rma_analyze_fn_def, rma_analyze_fn_list_def, LET_THM] >>
  BETA_TAC >>
  IF_CASES_TAC >> ASM_REWRITE_TAC[] >>
  irule GENLIST_CONG >> REWRITE_TAC[] >>
  rpt strip_tac >>
  rename1 `i < LENGTH info.fpi_invoke_params` >>
  qabbrev_tac `root_fn =
    root_param_indices_op defs info.fpi_invoke_param_index
      (LENGTH info.fpi_invoke_params) {}` >>
  `!inst.
     i IN (if inst.inst_opcode = INVOKE then
              rma_handle_invoke functions readonly_by_fn root_fn inst
            else case mem_write_ops inst of
              NONE => {} | SOME ops => root_fn ops.iao_ofst) <=>
     ?op. MEM op (if inst.inst_opcode = INVOKE then
                    rma_writable_invoke_ops functions readonly_by_fn inst
                  else case mem_write_ops inst of
                    NONE => [] | SOME ops => [ops.iao_ofst]) /\
          i IN root_fn op`
    by (gen_tac >> Cases_on `inst.inst_opcode = INVOKE` >>
        simp[rma_handle_invoke_list_equation, SPECIFICATION, EXISTS_MEM] >>
        Cases_on `mem_write_ops inst` >> simp[]) >>
  PURE_REWRITE_TAC[LIST_TO_SET_MAP, IN_BIGUNION_IMAGE, EXISTS_MAP, EXISTS_MEM,
                   fn_insts_def, fn_insts_blocks_flat, MEM_FLAT, MEM_MAP] >>
  simp[PULL_EXISTS] >>
  metis_tac[]
QED
