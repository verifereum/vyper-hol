(* The O2 compile entry: the unit pipeline refuses unless every function of
   the lowered unit is under 2^256 instructions and the free-pointer room
   check holds on the lowered unit and on the inliner's output, then runs the
   landed runner on the O2 spec. *)
Theory o2CompileEntry
Ancestors
  o2PolicySpec compileUnit venomPipelineDriver venomPipelineRunner venomPassSchedule
  functionInlinerContract staticLayoutDefs lowerDloadDefs vyperCompiler irSupply

(* The room above the initial free pointer that the inliner's dynamic
   allocations may use, 2^64 * 2^64, plus a margin of 2^128. *)
Definition o2_dynamic_fmp_reserve_def:
  o2_dynamic_fmp_reserve = (2 ** 64 * 2 ** 64 + 2 ** 128 : num)
End

(* The reserved regions, a static allocation charge, 32 bytes per DLOAD of
   the whole context, and a margin, under 2^254. *)
Definition o2_fmp_room_check_def:
  o2_fmp_room_check margin charge C <=>
    case global_reserved_end C.ctx_global_reserved 0 of
      NONE => F
    | SOME reserved =>
        reserved + charge + 32 * ctx_dload_count C + margin < 2 ** 254
End

(* Every function of the lowered unit has fewer than 2^256 instructions. *)
Definition o2_unit_inst_count_check_def:
  o2_unit_inst_count_check unit <=>
    EVERY (\fn. LENGTH (fn_insts fn) < dimword (:256))
      unit.cu_context.ctx_functions
End

Definition o2_unit_pipeline_def:
  o2_unit_pipeline rpolicy unit =
    if ~o2_unit_inst_count_check unit then NONE
    else if ~o2_fmp_room_check (2 ** 128) (unit_alloca_budget unit.cu_context)
          unit.cu_context
    then NONE
    else
      case run_pipeline_stages rpolicy o2_pipeline_spec.ps_pre_walk_stages unit
             (init_ir_supply unit) of
        NONE => NONE
      | SOME (pre,pre_supply) =>
          if o2_fmp_room_check o2_dynamic_fmp_reserve
               (unit_alloca_budget (reachable_ctx pre.cu_context))
               pre.cu_context
          then run_venom_pipeline (K T) (K T) (K T) rpolicy o2_pipeline_spec unit
          else NONE
End

Definition compile_vyper_o2_mods_def:
  compile_vyper_o2_mods (finalizer : assembly_finalizer)
                        (policy : compiler_policy) mods exps =
    compile_vyper_with_mods o2_unit_pipeline finalizer policy mods exps
End
