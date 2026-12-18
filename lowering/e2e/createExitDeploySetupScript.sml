Theory createExitDeploySetup
Ancestors
  linkedDeployEntry vyperTypeContract immSectionDead
  ctorDeployShapeMods linkedRawUnitShape linkedOutputLayout
  linkedDeployLabelReadiness sourceLabelFlow e2eCorrectness[qualified]
  o1PipelineCorrect[qualified] o1PassContract runtimeLabelInvariant
  compileUnit e2eDeployModsDefs e2eEntry loweringStateRelDefs deployFrameReplay
  codegenSymOwnRel unitShapeDefs venomInst venomState
  asmOptimizer asmIR asmFrameRel codegenEntryRel codegenRel codegenLabelDisciplined
  stackPlanGen list

Theorem request_cut_codegen_setup_deploy:
  !fin rpolicy mods exps runtime_bc deploy_unit deploy_out prog cplan prog'
     am tx art es vs0.
    fin IN accepted_finalizers /\
    check_contract T am.layouts tx.target mods = SOME art /\
    lower_vyper_deploy_unit_mods mods exps rpolicy runtime_bc = SOME deploy_unit /\
    o1PipelineCorrect$o1_pipeline rpolicy deploy_unit = SOME deploy_out /\
    codegen_assembly rpolicy deploy_out.po_unit = SOME prog /\
    generate_context_plan deploy_out.po_unit.cu_context = SOME cplan /\
    fin rpolicy prog = SOME prog' /\
    deploy_state_rel_mods mods exps (assemble prog') am tx es /\
    vs0 = (opt_entry_state_own prog prog' cplan es with
             vs_alloca_next := imm_len_mods mods) ==>
    o1PipelineCorrect$o1_pipeline rpolicy deploy_unit = SOME deploy_out /\
    o1_source_unit_ok deploy_unit /\ unit_entry_no_params deploy_unit /\
    unit_defs_reach_uses deploy_unit /\ unit_fmp_unsealed deploy_unit /\
    label_flow_own_ok deploy_unit.cu_context /\
    (!fn inst. MEM fn deploy_unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
               ~MEM (Label "code_end") inst.inst_operands) /\
    EVERY (\ds. EVERY (\di. case di of DataBytes _ => T | DataLabel _ => F)
                      ds.ds_items) deploy_unit.cu_data_segment /\
    ((?fn inst. MEM fn deploy_unit.cu_context.ctx_functions /\
                MEM inst (fn_insts fn) /\
                MEM (Label "runtime_begin") inst.inst_operands) ==>
     EXISTS (\ds. ds.ds_label = "runtime_begin") deploy_unit.cu_data_segment) /\
    codegen_assembly rpolicy deploy_out.po_unit = SOME prog /\
    generate_context_plan deploy_out.po_unit.cu_context = SOME cplan /\
    fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
    vs0.vs_code = assemble prog' ++ vs0.vs_data_section /\
    codegen_asm_entry_rel_reloc (lo_reloc prog prog') cplan prog vs0
      (entry_asm_state vs0 (shadow_head es)) /\
    asm_frame_rel prog' vs0.vs_data_section (shadow_head es)
      (entry_asm_state vs0 (shadow_head es)) (shadow_head es)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all checked_lower_vyper_deploy_unit_source_shape_mods >> strip_tac >>
  drule lower_vyper_deploy_unit_raw_shape_mods >> strip_tac >>
  `deploy_unit.cu_data_segment =
      [<|ds_label := "runtime_begin"; ds_items := [DataBytes runtime_bc]|>]` by
    (drule_then ACCEPT_TAC lower_vyper_deploy_unit_runtime_data_mods) >>
  `!fn inst. MEM fn deploy_unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
     source_inst_ok ({"code_end"},T) inst` by
    (rpt strip_tac >>
     mp_tac (Q.INST [`unit` |-> `deploy_unit`, `rpolicy` |-> `rpolicy`,
                    `mods` |-> `mods`, `exps` |-> `exps`, `bytes` |-> `runtime_bc`,
                    `fn` |-> `fn`, `inst` |-> `inst`,
                    `checks` |-> `({"code_end"},T)`]
       lower_vyper_deploy_unit_label_checks_mods) >>
     simp[]) >>
  drule_all source_own_flow >> strip_tac >>
  `assemble prog' <> []` by
    (qspecl_then [`fin`, `rpolicy`, `deploy_out.po_unit`, `prog`, `prog'`]
       mp_tac e2eCorrectnessTheory.finalized_assembly_nonempty >>
     asm_rewrite_tac[]) >>
  qspecl_then [`mods`, `exps`, `prog`, `prog'`, `am`, `tx`, `es`, `cplan`, `vs0`]
    mp_tac opt_deploy_asm_rels_own_mods >>
  impl_tac >- asm_rewrite_tac[] >>
  strip_tac >> asm_rewrite_tac[] >> simp[]
QED
