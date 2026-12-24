(* What success of the O2 unit pipeline gives, in the form in which the
   statements of o2PipelineStatements take it.  Scratch: the proof is owed. *)
Theory o2EntryProjectionScratch
Ancestors
  o2CompileEntry o2PolicySpec compileUnit venomPipelineDriver
  venomPipelineRunner functionInlinerContract vyperCompiler irSupply

Theorem o2_unit_pipeline_success:
  !rpolicy unit out.
    o2_unit_pipeline rpolicy unit = SOME out ==>
    run_venom_pipeline (K T) (K T) (K T) rpolicy o2_pipeline_spec unit = SOME out /\
    (!fn. MEM fn unit.cu_context.ctx_functions ==>
          LENGTH (fn_insts fn) < dimword (:256)) /\
    o2_fmp_room_check (2 ** 128) (unit_alloca_budget unit.cu_context)
      unit.cu_context /\
    ?walk_pre walk_supply.
      run_pipeline_stages rpolicy o2_pipeline_spec.ps_pre_walk_stages unit
        (init_ir_supply unit) = SOME (walk_pre,walk_supply) /\
      o2_fmp_room_check o2_dynamic_fmp_reserve
        (unit_alloca_budget (reachable_ctx walk_pre.cu_context))
        walk_pre.cu_context
Proof
  simp[o2_unit_pipeline_def, AllCaseEqs(), o2_unit_inst_count_check_def,
       listTheory.EVERY_MEM] >> metis_tac[]
QED
