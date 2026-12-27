(*
 * Step 5 of the asm optimizer proof: the assembly codegen emits is
 * label_disciplined (asmSymSem) from codegen's entry state, the premise
 * the asm finalizer contract and the forward bridge need.
 *
 * The entry is stated over a Venom state vs and an assembly state as
 * (codegenEntrySim's codegen_asm_entry_rel), not over an EVM frame: codegen_entry_asm_sim's
 * initial_ctx_rel ties the frame's code to assemble prog and its oracle
 * lists to vs at once, while the optimized program's run needs prog's
 * code and labels with another frame's oracle lists.  initial_ctx_rel
 * gives codegen_asm_entry_rel for entry_asm_state.
 *
 * The premises are codegen_entry_asm_sim's, the label-flow facts of the
 * unit (no CODESIZE; code_end pointers only copied or read by CODECOPY;
 * their offsets below 2^255; a byte-only data segment; INVOKE targets in
 * the context), every data label of the program in env with its bytes
 * from the code (asm_data_env_ok; asm_data_env gives one), and a run that
 * ends (Halt or Abort).  The symbolic run then ends with it
 * (symFnStep's sym_fn_sims_all), so it never misuses a label at any fuel
 * (finalizerContract's sym_terminal_disciplined).
 *
 * TOP-LEVEL:
 *   codegen_entry_asm_sim_state   - codegen_entry_asm_sim from it
 *   codegen_label_disciplined     - the program is label_disciplined from it
 *)
Theory codegenLabelDisciplined
Ancestors
  codegenSymbolicTerminalOwn codegenEntryFacts codegenEntrySymbolicOwn
  symFnStep symFnSimSpec codegenAsmStaticWf codegenSymRel codegenEntrySim
  codegenEntryRel asmSymBridge asmSymSem asmSymOwnStep fnSimSpec frameRel
  contextCodegenRel codegenRel unitShapeDefs o2UnitShapeDefs codegenSymO2Mode
  venomExecSemantics venomState
  venomInst fcgDefs fcgAnalysisProps fcgPostorder fnPlanPlaceDfsBlock
  venomExecProps venomRetProps rich_list stackPlanGen fragExec finalizerContract
  codeJumpMap

val _ = Parse.hide "cp";

(* Entry states with labels interpreted by the supplied offset map. *)
Definition codegen_asm_entry_rel_reloc_def:
  codegen_asm_entry_rel_reloc lo cp prog vs as <=>
    as.as_pc = 0 /\ as.as_stack = [] /\
    ~vs.vs_halted /\
    vs.vs_vars = FEMPTY /\ vs.vs_params = [] /\
    n2w cp.cp_initial_fmp = vs.vs_initial_fmp /\
    (!l. FLOOKUP vs.vs_labels l =
         OPTION_MAP n2w (FLOOKUP lo l)) /\
    context_memory_rel cp vs.vs_memory as.as_memory /\
    shared_state_rel vs as
End

Theorem codegen_asm_entry_sym_init:
  !cp prog vs as env.
    codegen_asm_entry_rel cp prog vs as /\ asm_data_env_ok prog env vs.vs_code ==>
    asm_sym_rel prog env as (sym_init as) /\
    (sym_init as).sym_stack = [] /\
    (sym_init as).sym_mem_labels = FEMPTY
Proof
  rpt gen_tac >> strip_tac >>
  gvs[codegen_asm_entry_rel_def, shared_state_rel_def] >>
  simp[asm_sym_rel_init, sym_init_def]
QED

Theorem codegen_entry_layout:
  !cp rpolicy unit prog fe rest as vs.
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\
    unit.cu_context.ctx_functions = fe :: rest /\
    codegen_asm_entry_rel cp prog vs as ==>
    ?r rs. cp.cp_regions = r :: rs /\
      asm_block_at prog as.as_pc (execute_plan cp.cp_initial_fmp r.sr_plan)
Proof
  rpt gen_tac >> strip_tac >> gvs[codegen_asm_entry_rel_def] >>
  metis_tac[codegen_entry_layout_fields]
QED

Theorem codegen_entry_blocks_sim_at:
  !sh lo o2pc fuel cp rpolicy unit prog Inv vs as fe tail lbl.
    code_jump_map_ok prog lo o2pc /\
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok_at sh unit /\
    codegen_context_obligations Inv unit.cu_context cp /\
    codegen_asm_entry_rel_reloc lo cp prog vs as /\
    unit.cu_context.ctx_functions = fe :: tail /\
    unit.cu_context.ctx_entry = SOME fe.fn_name /\
    get_params (HD fe.fn_blocks).bb_instructions = [] /\
    fn_entry_label fe = SOME lbl /\ reachability_closed Inv unit.cu_context /\
    fn_entry_inv Inv unit.cu_context fe
      (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) ==>
    (!vs'. run_blocks fuel unit.cu_context fe
      (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) = Halt vs' ==>
      ?n as'. asm_steps lo o2pc prog n as = AsmHalt as' /\ venom_asm_terminal_rel vs' as') /\
    (!a vs'. run_blocks fuel unit.cu_context fe
      (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) = Abort a vs' ==>
      ?n as'. ((a = Revert_abort /\ asm_steps lo o2pc prog n as = AsmRevert as') \/
        (a = ExHalt_abort /\ asm_steps lo o2pc prog n as = AsmFault as')) /\ venom_asm_terminal_rel vs' as')
Proof
  rpt gen_tac >> rewrite_tac[codegen_asm_entry_rel_reloc_def] >> strip_tac >>
  `?r rs. cp.cp_regions = r :: rs /\
    asm_block_at prog as.as_pc (execute_plan cp.cp_initial_fmp r.sr_plan)`
    by metis_tac[codegen_entry_layout_fields] >>
  `fn_entry_state_rel cp fe
    (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) as 0w []`
    by metis_tac[codegen_entry_fn_state_rel_fields] >>
  `MEM fe.fn_name (fcg_analyze unit.cu_context).fcg_reachable`
    by (irule codegen_entry_reachable >> fs[codegen_context_obligations_def]) >>
  mp_tac codegen_invoke_targets_retpc_at >> (impl_tac >- simp[]) >> strip_tac >>
  mp_tac (Q.SPECL [`sh`, `fuel`, `rpolicy`, `unit`, `cp`, `prog`,
    `unit.cu_context`, `lo`, `o2pc`, `0`, `r`, `fe`,
    `vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>`,
    `as`, `Inv`, `0w`, `0`, `[]`] venomToAsmPropsTheory.gen_fn_simulation_reloc) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    simp[fn_has_retpc_def]) >>
  simp[]
QED

Theorem codegen_entry_blocks_sim:
  !fuel cp rpolicy unit prog Inv vs as fe tail lbl.
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok unit /\
    codegen_context_obligations Inv unit.cu_context cp /\
    codegen_asm_entry_rel cp prog vs as /\
    unit.cu_context.ctx_functions = fe :: tail /\
    get_params (HD fe.fn_blocks).bb_instructions = [] /\
    fn_entry_label fe = SOME lbl /\ reachability_closed Inv unit.cu_context /\
    fn_entry_inv Inv unit.cu_context fe
      (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) ==>
    (!vs'. run_blocks fuel unit.cu_context fe
      (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) = Halt vs' ==>
      ?n as'. asm_steps (SND (compute_label_offsets prog))
        (build_offset_to_pc prog) prog n as = AsmHalt as' /\ venom_asm_terminal_rel vs' as') /\
    (!a vs'. run_blocks fuel unit.cu_context fe
      (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) = Abort a vs' ==>
      ?n as'. ((a = Revert_abort /\ asm_steps (SND (compute_label_offsets prog))
        (build_offset_to_pc prog) prog n as = AsmRevert as') \/
        (a = ExHalt_abort /\ asm_steps (SND (compute_label_offsets prog))
        (build_offset_to_pc prog) prog n as = AsmFault as')) /\ venom_asm_terminal_rel vs' as')
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`ShapeO1`, `SND (compute_label_offsets prog)`,
    `build_offset_to_pc prog`, `fuel`, `cp`, `rpolicy`, `unit`, `prog`,
    `Inv`, `vs`, `as`, `fe`, `tail`, `lbl`] codegen_entry_blocks_sim_at) >>
  `unit.cu_context.ctx_entry = SOME fe.fn_name`
    by fs[unit_shape_ok_def, entry_fn_first_def] >>
  `asm_symbols_ok prog` by metis_tac[codegen_assembly_symbols_ok] >>
  fs[codegen_asm_entry_rel_def, codegen_asm_entry_rel_reloc_def,
     code_jump_map_ok_at_assembly_offsets]
QED

Theorem codegen_entry_asm_sim_state:
  !fuel rpolicy unit cp prog Inv vs as.
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\
    unit_shape_ok unit /\
    codegen_context_obligations Inv unit.cu_context cp /\
    codegen_reachability_package Inv unit.cu_context vs /\
    codegen_asm_entry_rel cp prog vs as
    ==>
    (!ret vs'. run_context fuel unit.cu_context vs <> IntRet ret vs') /\
    (!vs'. run_context fuel unit.cu_context vs = Halt vs' ==>
       ?n as'. asm_steps (SND (compute_label_offsets prog))
                 (build_offset_to_pc prog) prog n as = AsmHalt as' /\
               venom_asm_terminal_rel vs' as') /\
    (!a vs'. run_context fuel unit.cu_context vs = Abort a vs' ==>
       ?n as'.
         ((a = Revert_abort /\
           asm_steps (SND (compute_label_offsets prog))
             (build_offset_to_pc prog) prog n as = AsmRevert as') \/
          (a = ExHalt_abort /\
           asm_steps (SND (compute_label_offsets prog))
             (build_offset_to_pc prog) prog n as = AsmFault as')) /\
         venom_asm_terminal_rel vs' as')
Proof
  rpt gen_tac >> strip_tac >>
  drule_all codegen_entry_selection >> strip_tac >>
  `lookup_function fe.fn_name unit.cu_context.ctx_functions = SOME fe`
    by simp[lookup_function_def, listTheory.FIND_thm] >>
  `EVERY (\inst. ~MEM inst.inst_opcode [RET; RETFMP; DRET]) (fn_insts fe)`
    by metis_tac[codegen_entry_no_returns] >>
  conj_tac
  >- (rpt gen_tac >> irule run_context_not_int_ret >> rpt strip_tac >> gvs[]) >>
  `run_context fuel unit.cu_context vs = run_blocks fuel unit.cu_context fe
    (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)`
    by metis_tac[run_context_run_blocks] >>
  drule_all codegen_entry_blocks_sim >> disch_then (qspec_then `fuel` mp_tac) >> simp[]
QED

(* General symbolic simulation over agreeing code labels and fixed code bytes. *)
Theorem codegen_label_disciplined_mode_at:
  !sh o2pc allow_own lo own fuel rpolicy unit cp prog Inv vs as env.
    code_jump_map_ok prog lo o2pc /\
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\
    unit_shape_ok_at sh unit /\
    codegen_context_obligations Inv unit.cu_context cp /\
    codegen_reachability_package Inv unit.cu_context vs /\
    codegen_asm_entry_rel_reloc lo cp prog vs as /\
    focus_s7_symbolic_context_own_at sh allow_own unit prog /\
    code_end_offset_ok_at sh Inv unit.cu_context /\
    (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
    asm_data_env_lo_ok lo prog env own /\
    vs.vs_code = own /\
    (sh = ShapeO2 ==> sym_table_lo_ok lo prog env) /\
    ((?vs'. run_context fuel unit.cu_context vs = Halt vs') \/
     (?a vs'. run_context fuel unit.cu_context vs = Abort a vs'))
    ==>
    (if sh = ShapeO2 then label_disciplined_own_tbl env own prog as
     else if allow_own then label_disciplined_own env own prog as
     else label_disciplined env prog as) \/
    (?a vs'. run_context fuel unit.cu_context vs = Abort a vs' /\
      sym_decode_abort_at sh allow_own lo o2pc prog env own
        unit.cu_context as (sym_init as) a vs')
Proof
  rpt gen_tac >> rewrite_tac[codegen_asm_entry_rel_reloc_def] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `sym_fn_sim_at_own sh allow_own fuel` by simp[sym_fn_sims_all_own_at] >>
  drule_all codegen_entry_terminal_own_conditional_at >>
  disch_then (DISJ_CASES_THEN2 (qx_choose_then `n` assume_tac) assume_tac)
  >- (disj1_tac >>
      mp_tac (Q.SPECL [`sh`, `allow_own`, `prog`, `env`, `own`, `n`, `as`]
        sym_steps_mode_terminal_disciplined_at) >>
      Cases_on `sh` >> gvs[focus_s7_symbolic_context_own_at_def]) >>
  disj2_tac >> first_assum ACCEPT_TAC
QED

Theorem codegen_label_disciplined_mode:
  !allow_own lo own fuel rpolicy unit cp prog Inv vs as env.
    code_labels_agree prog lo /\
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\
    unit_shape_ok unit /\
    codegen_context_obligations Inv unit.cu_context cp /\
    codegen_reachability_package Inv unit.cu_context vs /\
    codegen_asm_entry_rel_reloc lo cp prog vs as /\
    (if allow_own then label_flow_own_ok unit.cu_context else label_flow_ok unit.cu_context) /\ code_end_offset_ok Inv unit.cu_context /\
    sym_unit_static_ok unit /\
    (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
    asm_data_env_lo_ok lo prog env own /\
    vs.vs_code = own /\
    ((?vs'. run_context fuel unit.cu_context vs = Halt vs') \/
     (?a vs'. run_context fuel unit.cu_context vs = Abort a vs'))
    ==>
    (if allow_own then label_disciplined_own env own prog as
     else label_disciplined env prog as) \/
    (?a vs'. run_context fuel unit.cu_context vs = Abort a vs' /\
      sym_decode_abort allow_own lo (build_offset_to_pc prog) prog env own
        unit.cu_context as (sym_init as) a vs')
Proof
  rpt gen_tac >> strip_tac >>
  `asm_static_wf prog`
    by metis_tac[codegen_context_obligations_def, codegen_asm_static_wf] >>
  `code_jump_map_ok prog lo (build_offset_to_pc prog)`
    by (irule asmSymBridgeTheory.code_jump_map_ok_at_static_wf >>
        fs[fnPlanPlaceRevertPostambleTheory.code_labels_agree_def]) >>
  mp_tac (Q.SPECL [`ShapeO1`, `build_offset_to_pc prog`, `allow_own`, `lo`,
    `own`, `fuel`, `rpolicy`, `unit`, `cp`, `prog`, `Inv`, `vs`, `as`, `env`]
    codegen_label_disciplined_mode_at) >>
  simp[focus_s7_symbolic_context_own_at_def]
QED

Theorem codegen_label_disciplined:
  !fuel rpolicy unit cp prog Inv vs as env.
    generate_context_plan unit.cu_context = SOME cp /\
    codegen_assembly rpolicy unit = SOME prog /\
    unit_shape_ok unit /\
    codegen_context_obligations Inv unit.cu_context cp /\
    codegen_reachability_package Inv unit.cu_context vs /\
    codegen_asm_entry_rel cp prog vs as /\
    label_flow_ok unit.cu_context /\ code_end_offset_ok Inv unit.cu_context /\
    sym_unit_static_ok unit /\
    (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
    asm_data_env_ok prog env vs.vs_code /\
    ((?vs'. run_context fuel unit.cu_context vs = Halt vs') \/
     (?a vs'. run_context fuel unit.cu_context vs = Abort a vs'))
    ==>
    label_disciplined env prog as \/
    (?a vs'. run_context fuel unit.cu_context vs = Abort a vs' /\
      sym_decode_abort F (SND (compute_label_offsets prog)) (build_offset_to_pc prog)
        prog env [] unit.cu_context as (sym_init as) a vs')
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `asm_static_wf prog`
    by metis_tac[codegen_context_obligations_def, codegen_asm_static_wf] >>
  qspec_then `F` (MATCH_MP_TAC o SRULE [codegen_asm_entry_rel_reloc_def, sym_decode_abort_canonical])
    codegen_label_disciplined_mode >>
  metis_tac[codegen_asm_entry_rel_def, asm_data_env_lo_ok_canonical,
            fnPlanPlaceRevertPostambleTheory.code_labels_agree_refl]
QED
