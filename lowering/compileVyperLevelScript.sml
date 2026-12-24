Theory compileVyperLevel
Ancestors
  compileVyper o2PipelineSpec staticLayoutDefs lowerDloadDefs
  functionInlinerContract venomPipelineRunner venomPipelineDriver irSupply
  vyperCompiler venomInst list arithmetic

Datatype:
  vyper_opt_level = OptO1 | OptO2
End

Definition o2_dynamic_fmp_reserve_def:
  o2_dynamic_fmp_reserve = (2 ** 64 * 2 ** 64 + 2 ** 128 : num)
End

(* Room for the inliner's output: the reserved regions (deploy immutables),
   the static frontier of the reachable part, 32 bytes per DLOAD of the whole
   context, and the dynamic reserve, under 2^254. *)
Definition o2_inliner_fmp_room_check_def:
  o2_inliner_fmp_room_check C <=>
    case global_reserved_end C.ctx_global_reserved 0 of
      NONE => F
    | SOME reserved =>
        reserved + unit_alloca_budget (reachable_ctx C) +
        32 * ctx_dload_count C + o2_dynamic_fmp_reserve < 2 ** 254
End

(* The O2 pipeline, refusing when the inliner's output lacks room. *)
Definition o2_unit_pipeline_def:
  o2_unit_pipeline rpolicy unit =
    case run_pipeline_stages rpolicy o2_pipeline_spec.ps_pre_walk_stages unit
           (init_ir_supply unit) of
      NONE => NONE
    | SOME (pre,pre_supply) =>
        if o2_inliner_fmp_room_check pre.cu_context
        then run_venom_pipeline (K T) (K T) (K T) rpolicy o2_pipeline_spec unit
        else NONE
End

Definition compile_vyper_at_def:
  compile_vyper_at OptO1 finalizer policy tops =
    compile_vyper finalizer policy tops /\
  compile_vyper_at OptO2 finalizer policy tops =
    compile_vyper_with o2_unit_pipeline finalizer policy tops
End

Theorem o2_unit_pipeline_room:
  o2_unit_pipeline rpolicy unit = SOME out ==>
  ?pre pre_supply.
    run_pipeline_stages rpolicy o2_pipeline_spec.ps_pre_walk_stages unit
      (init_ir_supply unit) = SOME (pre,pre_supply) /\
    o2_inliner_fmp_room_check pre.cu_context /\
    run_venom_pipeline (K T) (K T) (K T) rpolicy o2_pipeline_spec unit = SOME out
Proof
  simp[o2_unit_pipeline_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem inl_static_alloca_sum_bound[local]:
  !insts.
    EVERY (\i. alloca_size i < 2 ** 64) insts ==>
    SUM (MAP alloca_size insts) <= LENGTH insts * 2 ** 64
Proof
  Induct >> simp[MULT_CLAUSES] >> rpt strip_tac >>
  res_tac >> fs[] >> decide_tac
QED

Theorem o2_inliner_fmp_room_check_exclusion:
  global_reserved_end C.ctx_global_reserved 0 = SOME reserved /\
  reserved < 2 ** 65 /\
  (!i. MEM i (FLAT (MAP fn_insts (reachable_ctx C).ctx_functions)) /\
       i.inst_opcode = ALLOCA ==> alloca_size i < 2 ** 64) /\
  LENGTH (FILTER (\i. i.inst_opcode = ALLOCA)
                (FLAT (MAP fn_insts (reachable_ctx C).ctx_functions))) < 2 ** 90 /\
  LENGTH (FILTER (\i. i.inst_opcode = INVOKE)
                (FLAT (MAP fn_insts (reachable_ctx C).ctx_functions))) < 2 ** 90 /\
  ctx_dload_count C < 2 ** 90 ==>
  o2_inliner_fmp_room_check C
Proof
  strip_tac >>
  qabbrev_tac `insts = FLAT (MAP fn_insts (reachable_ctx C).ctx_functions)` >>
  qabbrev_tac `allocs = FILTER (\i. i.inst_opcode = ALLOCA) insts` >>
  qabbrev_tac `calls = FILTER (\i. i.inst_opcode = INVOKE) insts` >>
  `SUM (MAP alloca_size allocs) <= LENGTH allocs * 2 ** 64` by
    (irule inl_static_alloca_sum_bound >>
     simp[EVERY_MEM, Abbr `allocs`, MEM_FILTER]) >>
  `SUM (MAP alloca_size allocs) <= 2 ** 90 * 2 ** 64` by
    (irule LESS_EQ_TRANS >> qexists_tac `LENGTH allocs * 2 ** 64` >>
     fs[] >> decide_tac) >>
  `(1 + LENGTH calls) * SUM (MAP alloca_size allocs) <=
     2 ** 90 * (2 ** 90 * 2 ** 64)` by
    (irule LESS_MONO_MULT2 >> fs[] >> decide_tac) >>
  `unit_alloca_budget (reachable_ctx C) =
    (1 + LENGTH calls) * SUM (MAP alloca_size allocs)` by
    simp[unit_alloca_budget_def, LET_THM, Abbr `calls`, Abbr `allocs`, Abbr `insts`] >>
  fs[o2_inliner_fmp_room_check_def, o2_dynamic_fmp_reserve_def] >> decide_tac
QED
